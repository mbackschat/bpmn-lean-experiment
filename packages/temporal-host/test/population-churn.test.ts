/**
 * A population read while its chains go on: a scan takes time, one Query after another, and between any two of them a
 * chain may leave its registry shard, return, or both. The compiled scan Activities read real registry shards through a
 * stand-in for the Temporal client, whose hook moves chains before or after a chosen Query. A scan must keep at most one
 * answer of a chain and find every chain that waited from its begin to its end; a second answer of one chain gave one
 * occurrence two turns, or made one receiver of a Message look like two. The last tests let the real kernel take the
 * turns. What only a server shows, how Queries and Updates interleave during a shard's or an ingress's own
 * Continue-As-New, the hosted tests own.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { nothingBeside } from "./fixtures/scanned-population.ts";
import { MockActivityEnvironment } from "@temporalio/testing";
import { defaultBounds, type FanOutMachine, type Program, type State } from "@bpmn-lean/kernel";

import type { ClosingAnswer } from "../src/population-closing.ts";
import type { PopulationChain } from "../src/population-memory.ts";
import type { ScanAction, ScanReaders } from "../src/population-history.ts";
import type { ScanAnswer, ScanCursor, ScanPage } from "../src/population-scan.ts";
import type { SnapshotCursor, SnapshotPage } from "../src/population-snapshot.ts";
import type { JsonValue, Wire } from "../src/port.ts";
import { boundarySequence, signalThrower } from "./fixtures/boundary-sequence.ts";
import { queryClient } from "./fixtures/query-service.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { createPopulationActivities } = await load("population-activities") as typeof import("../src/population-activities.ts");
const registry = await load("population-registry") as typeof import("../src/population-registry.ts");
const address = await load("population-address") as typeof import("../src/population-address.ts");
const scan = await load("population-scan") as typeof import("../src/population-scan.ts");
const history = await load("population-history") as typeof import("../src/population-history.ts");
const { canonicalBytes, chainCapacity } = await load("capacity") as typeof import("../src/capacity.ts");
const { noShards } = await load("population-shards") as typeof import("../src/population-shards.ts");
const population = await load("population") as typeof import("../src/population.ts");
const { admittingPort } = await load("admitting-port") as typeof import("../src/admitting-port.ts");
const { kernelPort } = await load("kernel-port") as typeof import("../src/kernel-port.ts");
const { populationPort } = await load("population-port") as typeof import("../src/population-port.ts");
const { MemoryPopulation, heldChains } = await load("population-memory") as typeof import("../src/population-memory.ts");
const { createMemoryProcessHost } = await load("memory-host") as typeof import("../src/memory-host.ts");

/** The bits of registry shards that are all open. */
const openShards = noShards.registry.replace(/./gu, "_");

type Shard = import("../src/population-registry.ts").RegistryShardState;
/** Called around every Query: `query` its name, `id` the Workflow it asks. */
type Hook = (when: "before" | "after", query: string, id: string) => void;

/** The scan Activities over `answer`, each Query between two calls of `hook`. */
function activities(answer: (id: string, query: string, args: readonly never[]) => unknown, hook: () => Hook): ScanReaders {
  const client = queryClient(async (id, name, args) => {
    hook()("before", name, id);
    const answered = answer(id, name, args as readonly never[]);
    hook()("after", name, id);
    return answered;
  });
  const { askReceivers, readSnapshot, findFirstReceiver } = createPopulationActivities(() => 0);
  return {
    page: (action, from) => new MockActivityEnvironment(undefined, { client }).run(askReceivers, { population: "P", action, from, openShards, silent: [] }) as Promise<ScanPage>,
    snapshot: (action, from, want) =>
      new MockActivityEnvironment(undefined, { client }).run(readSnapshot, { population: "P", action, from, want, openShards }) as Promise<SnapshotPage>,
    closing: (request) => new MockActivityEnvironment(undefined, { client }).run(findFirstReceiver, { ...request, openShards }) as Promise<ClosingAnswer>,
  };
}
const shardOf = new Map(Array.from({ length: registry.registryCapacity.shards }, (_, shard) => [address.registryShardWorkflowId("P", shard), shard] as const));
/** A registry shard's answer to its lookup Queries. */
const lookedUp = (state: Shard, query: string, args: readonly never[]): unknown => query === "registryLookup"
  ? registry.shardLookup(state, ...args as unknown as [never, never]) : registry.shardIdentityLookup(state, ...args as unknown as [never, never, never]);

interface Chain {
  readonly workflowId: string;
  readonly instanceId: string;
  readonly shard: number;
}

/** `chains` that wait on Signal `S` and Message `M`, each at one occurrence at a time, its element `width` bytes wide. */
function waitingChains(chains: readonly Chain[], width = 0) {
  const states: Shard[] = Array.from({ length: registry.registryCapacity.shards }, () => registry.emptyShard);
  const byId = new Map(chains.map((chain): [string, Chain & { occurrence: number; revision: number; waiting: boolean }] =>
    [chain.workflowId, { ...chain, occurrence: 0, revision: 0, waiting: false }]));
  const register = (id: string, waiting: boolean): void => {
    const chain = byId.get(id)!;
    chain.revision += 1;
    chain.waiting = waiting;
    if (waiting) chain.occurrence += 1;
    const [next, { verdict }] = registry.shardRegister({ population: "P", shard: chain.shard }, states[chain.shard]!, address.keyedRegistration({
      workflowId: id, processInstanceId: chain.instanceId, deploymentId: 1, revision: chain.revision,
      addresses: waiting ? [{ signal: { name: "S" } }, { message: { channel: { name: "M" } } }] : [] }), true, "host.population.registrationCapacity", population.populationCapacity.addressKeys);
    assert.equal(verdict.kind, "current");
    states[chain.shard] = next;
  };
  for (const { workflowId } of chains) register(workflowId, true);
  const world = {
    states,
    hook: (() => undefined) as Hook,
    leave: (id: string) => { register(id, false); },
    arrive: (id: string) => { register(id, true); },
    /** The chain's wait closes and its next one opens: it leaves its shard and returns. */
    move: (id: string) => { register(id, false); register(id, true); },
    waiting: (id: string) => byId.get(id)!.waiting,
    occurrence: (id: string) => byId.get(id)!.occurrence,
  };
  const readers = activities((id, query, args) => {
    const shard = shardOf.get(id);
    if (shard !== undefined) return lookedUp(states[shard]!, query, args);
    const { instanceId, waiting, occurrence } = byId.get(id)!;
    const ref = { processInstanceId: instanceId, elementId: `${String(occurrence)}:${"x".repeat(width)}`, activation: 1 };
    return query === "messageReceivers" ? { kind: "receivers", receivers: scan.packReceivers(waiting ? [[ref, null]] : []) }
      : { instanceId, receivers: scan.packReceivers(waiting ? [ref] : []), refusesVariables: false };
  }, () => world.hook);
  return Object.assign(world, { readers });
}
type World = ReturnType<typeof waitingChains>;

const signal = { name: "S" };
const bySignal = { lookup: { kind: "signal", address: signal }, deployments: [], address: signal, variables: [], emitter: null } as const;
/** The three reads of a population: whole for a Signal or a Message, and in the kernel's order for a cascade. */
const reads: Readonly<Record<string, ScanAction>> = {
  signal: { kind: "scanSignal", ...bySignal },
  message: { kind: "scanMessage", lookup: { kind: "message", name: null, channel: { name: "M" }, deployments: null }, publication: null },
  snapshot: { kind: "scanSnapshot", ...bySignal, reach: 1_000 },
} as never;
const pageOf = ({ readers }: World, action: ScanAction, from: ScanCursor | SnapshotCursor | null): Promise<ScanPage | SnapshotPage> =>
  action.kind === "scanSnapshot" ? readers.snapshot(action, from as SnapshotCursor | null, 1_001) : readers.page(action, from as ScanCursor | null);

/** The chains `answer` holds, each with the occurrence it answered. */
const answered = (answer: ScanAnswer): readonly (readonly [workflowId: string, occurrence: number])[] => {
  if (answer.kind !== "signalScan" && answer.kind !== "messageScan") throw new TypeError("a population read answers chains");
  return answer.chains.map((chain) => [chain.workflowId, Number.parseInt((JSON.stringify(chain).match(/"elementId":"(\d+):/u) ?? [])[1]!, 10)] as const);
};
const ids = (answer: ScanAnswer): readonly string[] => answered(answer).map(([id]) => id);
const lastOf = (page: ScanPage | SnapshotPage): string => ids(scan.unpackScanAnswer(page.answer)).at(-1)!;

/** Reads `action` page after page as the ingress does; `ended` runs after each page and may answer the page to keep. */
async function whole(world: World, action: ScanAction, ended: (page: ScanPage | SnapshotPage, from: ScanCursor | SnapshotCursor | null) =>
  void | Promise<ScanPage | SnapshotPage | void> = () => undefined): Promise<Readonly<{ answer: ScanAnswer; pages: number }>> {
  const pages: ScanAnswer[] = [];
  let from: ScanCursor | SnapshotCursor | null = null;
  do {
    const read: ScanPage | SnapshotPage = await pageOf(world, action, from);
    const page: ScanPage | SnapshotPage = await ended(read, from) ?? read;
    pages.push(scan.unpackScanAnswer(page.answer));
    assert.ok(pages.length < 100, "the pages end");
    from = page.next;
  } while (from !== null);
  return { answer: scan.joinScanAnswers(pages), pages: pages.length };
}

const named = (index: number): string => `W${String(index).padStart(3, "0")}`;
/** `count` chains in shard 7, their Workflow IDs and identities in one order. */
const inOneShard = (count: number): Chain[] => Array.from({ length: count }, (_, index) => ({ workflowId: named(index), instanceId: `i-${named(index)}`, shard: 7 }));
const once = (answer: ScanAnswer): string => [...ids(answer)].sort().join(" ");
const every = (count: number): string => Array.from({ length: count }, (_, index) => named(index)).join(" ");

/** Moves `id` once, at the first Query the hook sees that `at` picks. */
function movingAt(world: World, id: string, at: (when: string, query: string, asked: string) => boolean): () => boolean {
  let moved = false;
  world.hook = (when, query, asked) => {
    if (moved || !at(when, query, asked)) return;
    moved = true;
    world.move(id);
  };
  return () => moved;
}

for (const [name, action] of Object.entries(reads)) {
  for (const when of ["before", "after"]) {
    test(`${name}: a chain that moves ${when} its own Query, at an Activity page's end, is answered once`, async () => {
      // About 150 KB an answer, so a page holds six chains.
      const chains = inOneShard(20);
      const last = lastOf(await pageOf(waitingChains(chains, 150_000), action, null));
      const world = waitingChains(chains, 150_000);
      const moved = movingAt(world, last, (at, _query, asked) => at === when && asked === last);
      const { answer, pages } = await whole(world, action);
      assert.ok(moved() && pages >= 3, `${String(pages)} pages`);
      assert.equal(once(answer), every(20));
    });
    if (action.kind === "scanSnapshot") continue;
    test(`${name}: a chain that moves ${when} its own Query, at a lookup page's end, is answered once`, async (context) => {
      // A whole lookup page would end the Activity's page with it (`scanPageWorkflows`).
      const { pageEntries } = registry.registryCapacity;
      Object.assign(registry.registryCapacity, { pageEntries: 100 });
      context.after(() => Object.assign(registry.registryCapacity, { pageEntries }));
      const world = waitingChains(inOneShard(200));
      const last = named(registry.registryCapacity.pageEntries - 1);
      const moved = movingAt(world, last, (at, _query, asked) => at === when && asked === last);
      const { answer, pages } = await whole(world, action);
      assert.ok(moved());
      assert.equal(pages, 1, "the lookup's page ends inside one Activity page");
      assert.equal(once(answer), every(200));
    });
  }

  test(`${name}: a page whose response was lost and that is read again after its last chain moved keeps one answer a chain`, async () => {
    const world = waitingChains(inOneShard(30), 150_000);
    const { answer } = await whole(world, action, async (first, from) => {
      world.move(lastOf(first));
      const second = await pageOf(world, action, from);
      world.move(lastOf(second));
      return second;
    });
    assert.equal(once(answer), every(30));
  });

  test(`${name}: a shard that continues as new between two pages, its last chain moving, keeps one answer a chain`, async () => {
    const world = waitingChains(inOneShard(30), 150_000);
    const { answer } = await whole(world, action, (page) => {
      world.states[7] = JSON.parse(JSON.stringify(world.states[7])) as Shard;
      world.move(lastOf(page));
    });
    assert.equal(once(answer), every(30));
  });

  // A snapshot goes on by identity, so a chain that returns pages later stands before its cursor whatever its place in the shard.
  if (action.kind !== "scanSnapshot") test(`${name}: a chain that withdraws before its own Query has no answer, and one that answered has no second when it waits again`, async () => {
    const world = waitingChains(inOneShard(30), 150_000);
    let gone = false;
    world.hook = (when, _query, asked) => {
      if (gone || when !== "before" || asked !== named(1)) return;
      gone = true;
      world.leave(asked);
    };
    let left: string | null = null;
    let pages = 0;
    const { answer } = await whole(world, action, (page) => {
      pages += 1;
      if (pages === 1) world.leave(left = lastOf(page));
      if (pages === 2) world.arrive(left!);
    });
    assert.equal(once(answer), every(30).replace(`${named(1)} `, ""));
    assert.equal(answered(answer).find(([id]) => id === left)?.[1], 1, "its answer is the occurrence it withdrew, which its turn skips");
  });

  test(`${name}: an ingress that rolls over inside a scan answers from the next Run's read alone, one answer a chain`, async () => {
    const world = waitingChains(inOneShard(30), 150_000);
    const readers: ScanReaders = {
      page: async (request, from) => { const page = await world.readers.page(request, from); world.move(lastOf(page)); return page; },
      snapshot: async (request, from, want) => { const page = await world.readers.snapshot(request, from, want); world.move(lastOf(page)); return page; },
      closing: () => assert.fail("a Run that rolls over closes no cascade"),
    };
    let rooms = 0;
    const first = await history.budgetedScan("P", action, { ...nothingBeside, room: () => { rooms += 1; return rooms <= 3; }, mayRoll: () => true, ahead: () => [] }, readers);
    assert.equal(first, null, "the first Run asks to roll over after two pages");
    const begun = new Map(inOneShard(30).map(({ workflowId }) => [workflowId, world.occurrence(workflowId)] as const));
    const next = await history.budgetedScan("P", action, { ...nothingBeside, room: () => true, mayRoll: () => false, ahead: () => [] }, readers) as ScanAnswer;
    assert.equal(once(next), every(30));
    assert.ok(answered(next).every(([id, occurrence]) => occurrence >= begun.get(id)!), "no answer the first Run read is among them");
  });

  test(`${name}: under random churn before every Query no chain is answered twice and none that waited throughout is missed`, async () => {
    for (let seed = 1; seed <= 12; seed += 1) {
      const next = random(seed);
      // Few identities, so that many chains share one, over three shards; every third chain stays.
      const chains = Array.from({ length: 60 }, (_, index) => ({ workflowId: named(index), instanceId: ["a", "b", "ab"][Math.floor(next() * 3)]!,
        shard: [3, 7, 200][Math.floor(next() * 3)]! }));
      const world = waitingChains(chains, 100_000);
      world.hook = (when, query) => {
        // Every shard is asked at each page's begin; the empty ones move nothing.
        if (when !== "before" || (query.startsWith("registry") && next() > 0.02)) return;
        const id = named(Math.floor(next() * 60));
        if (Number(id.slice(1)) % 3 === 0) return;
        if (!world.waiting(id)) world.arrive(id);
        else if (next() < 0.7) world.move(id);
        else world.leave(id);
      };
      const found = ids((await whole(world, action)).answer);
      assert.equal(new Set(found).size, found.length, `seed ${String(seed)}: a chain twice`);
      const missed = chains.filter(({ workflowId }, index) => index % 3 === 0 && !found.includes(workflowId)).map(({ workflowId }) => workflowId);
      assert.deepEqual(missed, [], `seed ${String(seed)}`);
    }
  });

  // The host allows an empty Workflow ID, so no cursor may use it to say "before the first" or "past every tie".
  test(`${name}: a chain of the empty Workflow ID is answered once on a shard before, at and after the cursor's`, async () => {
    for (const shard of [3, 7, 200]) {
      // One identity for all, so every page of a snapshot ends among ties.
      const chains = [{ workflowId: "", instanceId: "same", shard }, ...[3, 7, 200].flatMap((other) => Array.from({ length: 7 }, (_, index) =>
        ({ workflowId: `${String(other)}-${String(index)}`, instanceId: "same", shard: other })))];
      const { answer, pages } = await whole(waitingChains(chains, 300_000), action);
      assert.ok(pages >= 7, `${String(pages)} pages`);
      assert.equal(once(answer), chains.map(({ workflowId }) => workflowId).sort().join(" "), `in shard ${String(shard)}`);
    }
  });

  test(`${name}: a page at the longest identity and Workflow ID the host admits stays within the envelope around its entries`, async () => {
    // A control character takes six bytes of canonical JSON, the most a UTF-8 byte takes; Temporal admits a Workflow ID of 1,000 bytes.
    const longest = (index: number, bytes: number) => String.fromCharCode(1 + index).repeat(bytes);
    const chains = Array.from({ length: 4 }, (_, index) =>
      ({ workflowId: longest(index, 1_000), instanceId: longest(index, defaultBounds.instanceIdentityBytes), shard: 200 }));
    let widest = 0;
    await whole(waitingChains(chains, 600_000), action, (page) => {
      if (page.next === null || !("chains" in page.answer)) return;
      const entries = page.answer.chains.reduce((total, entry, index) => total + canonicalBytes(entry) + (index > 0 ? 1 : 0), 0);
      widest = Math.max(widest, canonicalBytes(page) - entries);
    });
    assert.ok(widest > 6_000 && widest <= scan.scanPageEnvelopeBytes, `${String(widest)} B around the entries, ${String(scan.scanPageEnvelopeBytes)} allowed`);
  });
}

/** A deterministic generator, so a failing run can be repeated from its seed. */
function random(seed: number): () => number {
  let state = seed >>> 0;
  return () => {
    state = (state + 0x6d2b79f5) >>> 0;
    let mixed = Math.imul(state ^ (state >>> 15), 1 | state);
    mixed = (mixed + Math.imul(mixed ^ (mixed >>> 7), 61 | mixed)) ^ mixed;
    return ((mixed ^ (mixed >>> 14)) >>> 0) / 4_294_967_296;
  };
}

const { takeAnswer } = await import(new URL("../dist/population-record.js", import.meta.url).href) as
  typeof import("../src/population-record.ts");

const config = { scheduling: "external", historyEventBudget: null } as never;
const frame = { population: "P", config, rolloverEvents: null, continuationBytes: chainCapacity.continuationBytes,
  historyBytes: history.historyBudget.bytes, queryBytes: chainCapacity.queryBytes };
const str = (value: string): JsonValue => ({ kind: "string", value });

/**
 * A memory population of kernel chains, all in registry shard 7 under their instance identities, whose scans the real
 * Activities read, so a chain may take an input of its own between two Queries of a scan.
 */
async function kernelPopulation(wire: JsonValue) {
  const chains = new Map<string, PopulationChain<Program, State>>();
  const memory = new MemoryPopulation<Program, State, FanOutMachine>(populationPort, kernelPort.hostView, 1_000, heldChains(chains), frame, undefined, () => 7);
  const drivable = memory as unknown as { perform: (action: unknown, atMs: number) => import("../src/population.ts").Answer };
  const programs = new Map<number, Program>();
  const deploy = (json: JsonValue): number => {
    const program = kernelPort.decodeProgram(json);
    assert.equal(admittingPort.admit(program), null);
    const deployed = memory.deploy(`d${String(programs.size)}`, "digest", program, 1);
    if (!("deploymentId" in deployed)) throw new Error("the deployment was refused");
    programs.set(deployed.deploymentId, program);
    return deployed.deploymentId;
  };
  let inputs = 0;
  const input = (id: string, deploymentId: number, stimulus: Readonly<Record<string, JsonValue>>): void => {
    const commandId = `i${String(inputs += 1)}`;
    const program = programs.get(deploymentId)!;
    const stepped = kernelPort.step(program, chains.get(id)?.state ?? null, kernelPort.decodeStimulus({ ...stimulus, commandId, at: 1 }).input);
    if (!stepped.committed) throw new Error(`${id}: ${stepped.code}`);
    chains.set(id, { deploymentId, program, state: stepped.state });
    memory.committed(id, deploymentId, program, stepped.state, commandId);
  };
  const world = { hook: (() => undefined) as Hook };
  const readers = activities((id, query, args) => {
    const shard = shardOf.get(id);
    if (shard !== undefined) return lookedUp(memory.shards[shard]!, query, args);
    const { program, state } = chains.get(id)!;
    const [question] = args as unknown as [Record<string, never>];
    return query === "messageReceivers" ? scan.packMessageScan(populationPort.messageReceivers(program, state, question as never))
      : { instanceId: populationPort.instanceIdOf(state), refusesVariables: populationPort.refusesSignalVariables(program),
        receivers: scan.packReceivers(populationPort.signalReceivers(program, state, question["address"]!, question["emitter"]!) as readonly JsonValue[]) };
  }, () => world.hook);
  const run = async (): Promise<void> => {
    for (;;) {
      const [state, action] = population.advance(populationPort, frame, memory.ingress, 1);
      memory.ingress = state;
      if (action === null) return;
      const given = action.kind === "scanSignal" || action.kind === "scanSnapshot" || action.kind === "scanMessage"
        ? await history.budgetedScan("P", { ...action, deployments: [] } as ScanAction, { ...nothingBeside, room: () => true, mayRoll: () => false, ahead: () => [] }, readers) : drivable.perform(action, 1);
      memory.ingress = population.answer(populationPort, frame, memory.ingress, given!, 1_000);
    }
  };
  const deployed = deploy(wire);
  const complete = (id: string, elementId: string, deploymentId = deployed): void => { input(id, deploymentId, { kind: "command",
    occurrence: { processInstanceId: id, elementId, activation: 1 }, action: { kind: "completeUserTask", values: [] } }); };
  const start = (id: string, variables: JsonValue = [], deploymentId = deployed): void => { input(id, deploymentId, { kind: "start", instanceId: id, variables }); };
  return Object.assign(world, {
    deploy, start, complete, run,
    command: async (kind: string, command: Readonly<Record<string, JsonValue>>): Promise<{ kind: string; outcome?: string; code?: string; entries: Wire[] }> => {
      const enqueued = population.enqueueCommand(frame, memory.ingress, "c", kind, { kind, commandId: "c", ...command }, "d", []);
      if ("refused" in enqueued) throw new Error(enqueued.refused);
      memory.ingress = enqueued.state;
      await run();
      const [state, answer] = takeAnswer(memory.ingress, enqueued.ticket!)!;
      memory.ingress = state;
      return (answer as unknown as { resolution: never }).resolution;
    },
    /** The User Tasks open in chain `id`, each as often as it is open. */
    open: (id: string): readonly string[] => {
      const { program, state } = chains.get(id)!;
      return (kernelPort.hostView(program, state).openWaits as unknown as readonly { readonly id: { readonly elementId: string } }[])
        .map(({ id: { elementId } }) => elementId).filter((element) => /^(On.*|H\d|U)$/u.test(element)).sort();
    },
  });
}

const tasks = (name: string) => [["H1", [name]], ["U", []], ["H2", [name]]] as const;
/** Lets chain `id` leave its first wait and reach its next the first time `at` picks a Query. */
function handingOver(world: Awaited<ReturnType<typeof kernelPopulation>>, id: string, at: Hook extends (...args: infer A) => void ? (...args: A) => boolean : never): void {
  let moved = false;
  world.hook = (when, query, asked) => {
    if (moved || !at(when, query, asked)) return;
    moved = true;
    world.complete(id, "H1");
    world.complete(id, "U");
  };
}

test("one thrown Signal fires a non-interrupting boundary once while its chain moves on to it", async () => {
  const world = await kernelPopulation(await boundarySequence("signal", false, ...tasks("S")));
  const thrower = world.deploy(await signalThrower("S"));
  for (let index = 0; index < 20; index += 1) world.start(named(index));
  world.start("Thrower", [], thrower);
  // The first lookup answers 16 chains; the last of them reaches H2 before the shard is asked for the next.
  let lookups = 0;
  handingOver(world, named(15), (when, query, asked) => when === "before" && query === "registryIdentityLookup" && shardOf.get(asked) === 7 && (lookups += 1) === 2);
  world.complete("Thrower", "Before", thrower);
  await world.run();
  assert.deepEqual(world.open(named(15)), ["H2", "OnH2S"], "the occurrence it waited at when asked fired once");
  assert.deepEqual([world.open(named(14)), world.open(named(19))], [["H1", "OnH1S"], ["H1", "OnH1S"]]);
});

test("a broadcast skips the occurrence a chain answered and left, and gives the chain's next one no turn", async () => {
  const world = await kernelPopulation(await boundarySequence("signal", true, ...tasks("S")));
  for (let index = 0; index < 260; index += 1) world.start(named(index));
  handingOver(world, named(255), (when, _query, asked) => when === "after" && asked === named(255));
  const { kind, entries } = await world.command("broadcast", { address: signal, variables: [] });
  const of = (entries as unknown as { kind: string; target?: { processInstanceId?: string } }[]).filter((entry) => entry.target?.processInstanceId === named(255));
  assert.deepEqual([kind, entries.length, of.map((entry) => entry.kind)], ["fanOut", 260, ["skipped"]]);
  assert.deepEqual(world.open(named(255)), ["H2"]);
});

test("a Message one chain matches commits to it while it moves, never ambiguous against itself", async () => {
  const world = await kernelPopulation(await boundarySequence("message", true, ...tasks("M")));
  for (let index = 0; index < 260; index += 1) world.start(named(index), [{ name: "key", value: str(index === 255 ? "yes" : "no") }]);
  handingOver(world, named(255), (when, _query, asked) => when === "before" && asked === named(255));
  const { kind } = await world.command("publish", { address: { channel: { kind: "directMessage", messageId: "M" } }, variables: [], mode: "executionsOnly",
    criteria: [{ target: { kind: "processVariable", name: "key" }, expected: str("yes") }] });
  assert.equal(kind, "committed");
  assert.deepEqual(world.open(named(255)), ["OnH2M"]);
});

test("a Message reaches a chain the memory host holds under the empty Workflow ID", async () => {
  const program = await boundarySequence("message", true, ...tasks("M"));
  const host = createMemoryProcessHost({ taskQueue: "q" });
  const deployed = await host.createPopulation("P", config).registerDeployment({ deploymentRequestId: "d", label: null, digest: "d", program } as never);
  assert.ok("deploymentId" in deployed);
  const started = await host.start({ workflowId: "", program, config, population: { population: "P", deploymentId: deployed.deploymentId },
    start: { kind: "start", commandId: "s", instanceId: "I", at: 1, variables: [] } });
  assert.equal(started.outcome, "committed");
  const answer = await host.population("P", config).command("publish", { kind: "publish", commandId: "c", mode: "executionsOnly", criteria: [], variables: [],
    address: { channel: { kind: "directMessage", messageId: "M" } } } as never) as unknown as { readonly resolution: { readonly kind: string } };
  assert.equal(answer.resolution.kind, "committed");
});
