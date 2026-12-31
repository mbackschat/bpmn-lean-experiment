/**
 * A scan's page over several attempts of its Activity ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)):
 * one Worker that caches none of the Workflows answers one Query after another, and the page needs more time than an
 * attempt has. The time here is the test's, so nothing waits.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { compareStrings } from "@bpmn-lean/kernel";
import { ApplicationFailure } from "@temporalio/activity";
import { ServiceError, type Client } from "@temporalio/client";
import { MockActivityEnvironment } from "@temporalio/testing";

import { queryClient } from "./fixtures/query-service.ts";
import { chainId, identity, openShards, population, populationClient, signal } from "./fixtures/scanned-population.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { createPopulationActivities } = await load("population-activities") as typeof import("../src/population-activities.ts");
const { snapshotPage } = await load("population-snapshot") as typeof import("../src/population-snapshot.ts");
const { scanPageBytes, scanPageEnvelopeBytes, scanPageWorkflows } = await load("population-scan") as typeof import("../src/population-scan.ts");
const { silentIn } = await load("silent-places") as typeof import("../src/silent-places.ts");
const { awaitedLimitMs } = await load("population-silent") as typeof import("../src/population-silent.ts");
const { RebuildGate } = await load("rebuild-gate") as typeof import("../src/rebuild-gate.ts");
const registry = await load("population-registry") as typeof import("../src/population-registry.ts");
const { canonicalJson } = await load("canonical-json") as typeof import("../src/canonical-json.ts");
const { canonicalBytes } = await load("capacity") as typeof import("../src/capacity.ts");

/** An ingress Activity's own minute, the native client's limit of a call (`OTHER_CALL_TIMEOUT`, Core of SDK 1.27.0), and how often it sends a heartbeat (`defaultHeartbeatThrottleInterval`). */
const [attemptMs, callMs, heartbeatMs] = [60_000, 30_000, 30_000];

/** What the server's clock shows as a page begins, later than any test sets it back. */
const startedAtMs = 86_400_000;

type Name = "askReceivers" | "readSnapshot" | "findFirstReceiver";

interface Slow {
  readonly client: Client;
  /** What the Query of the Workflow takes the Worker. */
  readonly takes: (workflowId: string, query: string) => number;
  /** The attempts whose Worker is lost after so many milliseconds, by their number from 1. */
  readonly lost?: Readonly<Record<number, number>>;
  /** The details the first attempt finds. */
  readonly left?: unknown;
  readonly most?: number;
  /** Whether each attempt ends at the first place it can leave, whatever its Queries took. */
  readonly endsEverywhere?: boolean;
  /** Whether the Worker takes the last of the Queries it has first. */
  readonly backwards?: boolean;
  /** The Workflows that give no answer of any kind until the call ends, while the Worker goes on with the others. */
  readonly hangs?: (workflowId: string) => boolean;
  /**
   * That the Worker holds no instance in memory and has one thread: each Query of one replays it for `ms`, one after the other
   * and on after the call ended, and one of the `broken` fails at the end of its replay. A Query whose call ended before its
   * turn is not taken any more, and tells so by `code`.
   */
  readonly cold?: { readonly ms: number; readonly broken: ReadonlySet<string>; readonly code: number };
  /** The failure of a Query, by its number from 1 over all attempts. */
  readonly fails?: (workflowId: string, number: number) => Error | null;
  /** What the server waits before the attempt after one that failed or ran out of time; one that handed its page on names its own pause. */
  readonly pauseMs?: number;
  /** When the server's clock is set back, and by how much: an attempt is told its time by that clock. */
  readonly setBack?: { readonly afterMs: number; readonly byMs: number };
  /** Told what the server holds of the heartbeats, each time that changed. */
  readonly shows?: (held: unknown, atMs: number) => void;
  /** The rest of the request. */
  readonly silent?: import("../src/population-silent.ts").Silent;
}

/** The gRPC statuses of a call whose time is over: that of Core's transport, and the server's. */
const [cancelled, deadlineExceeded] = [1, 4];
const deadline = (code = cancelled): Error => new ServiceError("Failed to query Workflow", { cause: Object.assign(new Error("deadline"), { code, details: "Timeout expired", metadata: { get: () => [] } }) });

const encoded = (details: unknown): unknown => details === undefined ? undefined : JSON.parse(JSON.stringify(details));

/** The answer of the Activity `name` to `request` once an attempt has it, and what the attempts did. */
async function answered(name: Name, request: unknown, { client, takes, lost = {}, left, most = 40, endsEverywhere = false, backwards = false, hangs = () => false, cold, fails = () => null, pauseMs = 0, setBack, shows = () => undefined, silent = { silent: [] } }: Slow) {
  let now = 0;
  const asked: string[] = [];
  const ends: string[] = [];
  let [widest, numbered, busyUntil] = [0, 0, 0];
  const stack: (() => void)[] = [];
  const logged: { readonly message: string; readonly about: Readonly<Record<string, unknown>> }[] = [];
  const quiet = (): void => undefined;
  const logger = { log: quiet, trace: quiet, debug: quiet, info: quiet, error: quiet, warn: (message: string, about = {}): void => { logged.push({ message, about }); } };
  // The details the server holds.
  let held = left;
  for (let attempt = 1; attempt <= most; attempt += 1) {
    const begun = now;
    const limit = begun + Math.min(attemptMs, lost[attempt] ?? Infinity);
    let worker = Promise.resolve();
    let [sent, last]: [number, unknown] = [-Infinity, held];
    const slow = queryClient(async (workflowId, query, args) => {
      const from = now;
      const number = numbered += 1;
      if (hangs(workflowId)) {
        asked.push(workflowId);
        await new Promise(setImmediate);
        now = Math.max(now, from + callMs);
        throw deadline();
      }
      if (cold !== undefined && query === "signalReceivers") {
        const [turn, over] = [Math.max(busyUntil, from), from + callMs];
        if (turn < over) busyUntil = turn + cold.ms;
        const inTime = turn + cold.ms <= over;
        asked.push(workflowId);
        await new Promise(setImmediate);
        now = Math.max(now, Math.min(turn + cold.ms, over));
        if (!inTime) throw deadline(cold.code);
        if (cold.broken.has(workflowId)) throw failure(3, noReplay);
        return client.workflow.getHandle(workflowId).query({ name: query } as never, ...args as []);
      }
      if (backwards) {
        await new Promise<void>((answer) => {
          stack.push(() => { now += takes(workflowId, query); answer(); });
          // Once all of a group stand there, as they are asked without a pause.
          setImmediate(() => { stack.pop()!(); });
        });
      } else {
        const turn = worker.then(() => { now += takes(workflowId, query); });
        worker = turn;
        await turn;
      }
      const failed = fails(workflowId, number);
      if (failed !== null) throw failed;
      if (now - from > callMs) throw deadline();
      asked.push(workflowId);
      return client.workflow.getHandle(workflowId).query({ name: query } as never, ...args as []);
    });
    const environment = new MockActivityEnvironment({ attempt, currentAttemptScheduledTimestampMs: startedAtMs + begun - (setBack !== undefined && begun >= setBack.afterMs ? setBack.byMs : 0), startToCloseTimeoutMs: attemptMs, ...(held === undefined ? {} : { heartbeatDetails: held }) }, { client: slow, logger });
    environment.on("heartbeat", (details: unknown) => {
      // Encoded only once the attempt ended: the SDK encodes a heartbeat after the one before it, while the Activity goes on.
      last = details;
      widest = Math.max(widest, canonicalBytes(details));
      if (now > limit || now - sent < heartbeatMs) return;
      [sent, held] = [now, last];
      shows(encoded(held), startedAtMs + now);
    });
    let looks = 0;
    const clock = endsEverywhere ? () => looks++ === 0 ? 0 : attemptMs : () => now;
    const result = await environment.run(createPopulationActivities(clock)[name] as (given: unknown) => Promise<unknown>, { ...request as object, openShards, ...silent }).then(
      (value) => ({ value }), (error: unknown) => ({ error }));
    [held, last] = [encoded(held), encoded(last)];
    if (now > limit) {
      // The server ended the attempt, or its Worker is gone: nobody hears its answer, and the server knows what was sent.
      ends.push(lost[attempt] === undefined ? "timed out" : "lost");
      now = limit + pauseMs;
      continue;
    }
    if ("value" in result) return { answer: JSON.parse(JSON.stringify(result.value)) as unknown, asked, ends, widest, attempts: attempt, took: now, logged };
    const { error } = result;
    assert.ok(!(error instanceof ApplicationFailure) || error.nonRetryable !== true, String(error));
    ends.push(error instanceof ApplicationFailure ? error.type ?? "" : String((error as Error).message));
    // A failure carries the last details whatever was sent of them (Core of SDK 1.27.0, `fail_activity_task`).
    held = last;
    shows(held, startedAtMs + now);
    now += error instanceof ApplicationFailure && error.type === "PageContinues" ? 100 : pauseMs;
  }
  return assert.fail(`no answer in ${String(most)} attempts: ${[...new Set(ends)].join(", ")}`);
}

const [chains, deployments] = [200, 40];
const starting = new Set([39]);
const waiting = (index: number): boolean => index % 7 !== 0;
const everyDeployment = Array.from({ length: deployments }, (_, index) => index + 1);
const nobody = { lookup: { kind: "signal", address: { name: "nobody" } }, address: { name: "nobody" }, variables: [], emitter: null } as const;
const sent = { ...nobody, lookup: { kind: "signal", address: signal }, address: signal } as const;
const requests: readonly (readonly [Name, unknown])[] = [
  ["askReceivers", { population, action: { kind: "scanSignal", ...sent, deployments: everyDeployment }, from: null }],
  ["readSnapshot", { population, action: { kind: "scanSnapshot", ...sent, deployments: everyDeployment, reach: 99 }, from: null, want: 100 }],
  ["findFirstReceiver", { population, deployments: everyDeployment.slice(0, 5), signals: [nobody, nobody, sent] }],
];
/** Compared as text: the deep-equality budget refuses values this large (ENGINEERING-POLICY.md). */
const same = (answer: unknown, expected: unknown, message = "the same page"): void => {
  const [found, wanted] = [canonicalJson(answer), canonicalJson(expected)];
  assert.equal(found === wanted, true, `${message}: ${String(found.length)} characters instead of ${String(wanted.length)}`);
};
const world = () => populationClient(chains, deployments, starting, { silent: (index) => !waiting(index), lost: (deploymentId) => deploymentId === 3 });
const quick = () => 0;

for (const [name, request] of requests) {
  const whole = answered(name, request, { client: world(), takes: quick });

  test(`${name}: shards that take 908 ms each are asked over several attempts, none of them ended by its time, and answer as in one`, async () => {
    const { answer, asked, ends, attempts, took } = await answered(name, request, { client: world(), takes: () => 908 });
    const { answer: expected, asked: needed } = await whole;
    same(answer, expected);
    assert.ok(attempts > 1);
    assert.deepEqual([...new Set(ends)], ["PageContinues"]);
    // A shard is looked up again where the next attempt goes on in it.
    assert.ok(asked.length <= needed.length + attempts, `${String(asked.length)} Queries of ${String(needed.length)} in ${String(attempts)} attempts`);
    assert.ok(took < 2 * needed.length * 908, String(took));
  });

  test(`${name}: attempts whose Worker is lost give back the work of half a minute at most, and the answer stays the same`, async () => {
    const { answer, ends } = await answered(name, request, { client: world(), takes: () => 908, lost: { 1: 20_000, 2: 29_000, 4: 10_000, 5: 25_000 } });
    same(answer, (await whole).answer);
    assert.ok(ends.filter((end) => end === "lost").length >= 3, ends.join());
  });

  test(`${name}: an attempt that finds a place it cannot read begins its page again`, async () => {
    for (const left of [null, "place", 7, [], {}, { at: null }, { passed: 0 }, { runId: "run", page: "AAAA" },
      { at: { shard: "x", after: null, deployment: 0 }, chains: [], starts: [], asked: 0 },
      { at: { shard: 256, after: null, deployment: 0 }, chains: [null], starts: [7], asked: 3 },
      { at: { kind: "starts", index: 0 }, answer: { kind: "signalScan", chains: [], starts: [] }, asked: null, merge: null },
      { at: null, answer: { kind: "signalScan", chains: [{}], starts: [] }, asked: 0, merge: { shards: 0, least: [], open: [], cut: false } },
      { at: null, answer: { kind: "signalScan", chains: [], starts: [] }, asked: 0, merge: { shards: 256, least: [{}], open: [], cut: false } },
      { at: null, answer: { kind: "signalScan", chains: [], starts: [] }, asked: 0, merge: { shards: 256, least: [null], open: [], cut: false } },
      { passed: 9, from: null, asked: {}, lost: null, page: null }]) {
      const { answer } = await answered(name, request, { client: world(), takes: quick, left, most: 3 });
      same(answer, (await whole).answer, JSON.stringify(left));
    }
  });
}

/** The first chain of each registry shard, among the first `most`. */
function oneInEachShard(most: number): ReadonlySet<number> {
  const byShard = new Map<number, number>();
  for (let index = 0; index < most; index += 1) {
    const shard = registry.registryShardOf(chainId(index), registry.registryCapacity.shards);
    if (!byShard.has(shard)) byShard.set(shard, index);
  }
  assert.equal(byShard.size, registry.registryCapacity.shards);
  return new Set(byShard.values());
}

const matching = oneInEachShard(4_000);
const signalled = (starts: readonly number[]) => ({ population, action: { kind: "scanSignal", ...sent, deployments: starts }, from: null });

test("a page that asks its last Workflow as its attempt ends is the page of an unhurried attempt, and no further one follows", async () => {
  const client = populationClient(4_000, 0, new Set(), { registered: (index) => matching.has(index) });
  const { answer: whole } = await answered("askReceivers", signalled([]), { client, takes: quick });
  assert.equal((whole as { readonly next: unknown }).next, null);
  // 256 shards of one chain each: 30.08 s, half a second into the attempt's second half.
  const { answer, ends } = await answered("askReceivers", signalled([]), { client, takes: (_workflowId, query) => query === "registryLookup" ? 1 : 116.5 });
  assert.deepEqual(ends, ["PageContinues"]);
  same(answer, whole);
});

// Every place an attempt can leave is one the next goes on from as if nothing had happened.
for (const [name, chainCount, starts, options] of [
  ["one chain in each shard, the page's count reached at the last", 4_000, [], { registered: (index: number) => matching.has(index) }],
  ["one chain in each shard and deployments after a page full by its count", 4_000, [1, 2, 3], { registered: (index: number) => matching.has(index) }],
  ["fewer chains and deployments up to the page's count", 200, Array.from({ length: 56 }, (_, index) => index + 1), {}],
  ["fewer chains and deployments past the page's count", 200, Array.from({ length: 60 }, (_, index) => index + 1), {}],
  ["more chains than a page asks", 300, [], {}],
] as const) {
  for (const activity of ["askReceivers", "readSnapshot"] as const) {
    test(`${activity}, ${name}: attempts that end at every place they can leave answer the same page`, async () => {
      const client = populationClient(chainCount, starts.length, new Set(starts), options);
      const request = activity === "askReceivers" ? signalled(starts)
        : { population, action: { ...signalled(starts).action, kind: "scanSnapshot", reach: 999 }, from: null, want: 1_000 };
      const { answer: whole } = await answered(activity, request, { client, takes: quick });
      const { answer, ends } = await answered(activity, request, { client, takes: quick, endsEverywhere: true, most: 1_000 });
      same(answer, whole);
      assert.ok(ends.length > 16 && ends.every((end) => end === "PageContinues"), String(ends.length));
    });
  }
}

// More of them side by side would pass the time a call has.
for (const [name, chainCount, deploymentCount] of [["chains", 200, 0], ["deployments", 0, 200]] as const) {
  test(`${name} that take 1.5 s each, many from one lookup, are asked over several attempts too`, async () => {
    const shards = registry.registryCapacity.shards;
    Object.assign(registry.registryCapacity, { shards: 2 });
    try {
      const starts = Array.from({ length: deploymentCount }, (_, index) => index + 1);
      const client = populationClient(chainCount, deploymentCount, new Set(starts));
      for (const [activity, request] of requests.slice(0, 2)) {
        const { action, ...rest } = request as { readonly action: object };
        const { answer, ends } = await answered(activity, { ...rest, action: { ...action, deployments: starts, reach: 300 }, want: 301 },
          { client, takes: (_workflowId, query) => query === "signalReceivers" || query === "startReceivers" ? 1_500 : 5 });
        const { answer: found } = answer as { readonly answer: { readonly chains: readonly { readonly workflowId: string }[]; readonly starts: readonly { readonly deploymentId: number }[] } };
        assert.deepEqual(found.chains.map(({ workflowId }) => workflowId).sort(), Array.from({ length: chainCount }, (_, index) => chainId(index)).sort());
        assert.deepEqual(found.starts.map(({ deploymentId }) => deploymentId), starts);
        assert.ok(ends.length > 4 && ends.every((end) => end === "PageContinues"), ends.join());
      }
    } finally {
      Object.assign(registry.registryCapacity, { shards });
    }
  });
}

const queryFailed = "Failed to query Workflow";
/** What ends a round of a look in which nobody failed whom this attempt asked itself. */
const askedBefore = " did not answer: an attempt before this one asked it";
const failure = (code: number, details: string): Error => new ServiceError(queryFailed, { cause: Object.assign(new Error(details), { code, details, metadata: { get: () => [] } }) });
const slowLookups = (_workflowId: string, query: string): number => query === "registryIdentityLookup" || query === "registryLookup" ? 2_000 : 1;

// Sixteen of them side by side pass the 30 s a call has, so the last of every group fails.
for (const backwards of [false, true]) {
  const order = backwards ? "its last question first" : "its questions in their order";
  test(`lookups of 2 s each, of which a Worker that answers ${order} never answers a whole group in time, are all answered`, async () => {
    for (const [name, request] of requests) {
      const { answer, ends } = await answered(name, request, { client: world(), takes: slowLookups, backwards, most: 900 });
      same(answer, (await answered(name, request, { client: world(), takes: quick })).answer);
      assert.deepEqual([...new Set(ends)], ["PageContinues"], name);
    }
  });
}

test("no step puts more than sixteen Queries at once, whatever a page asks", async () => {
  const starts = Array.from({ length: 40 }, (_, index) => index + 1);
  const pages = [...requests, ...[{ kind: "scanMessageStarts", deployments: starts, message: { name: "M" } }, { kind: "scanConditionalStarts", deployments: starts }]
    .map((action) => ["askReceivers", { population, action, from: null }] as const)];
  const inner = populationClient(chains, 40, new Set(starts));
  for (const [name, request] of pages) {
    let [open, most] = [0, 0];
    const client = queryClient(async (workflowId, query, args) => {
      most = Math.max(most, open += 1);
      await new Promise(setImmediate);
      open -= 1;
      return inner.workflow.getHandle(workflowId).query({ name: query } as never, ...args as []);
    });
    await new MockActivityEnvironment({ startToCloseTimeoutMs: attemptMs }, { client }).run(createPopulationActivities(() => 0)[name] as (given: unknown) => Promise<unknown>, { ...request as object, openShards, silent: [] });
    assert.equal(most, 16, `${name} ${String((request as { readonly action?: { readonly kind: string } }).action?.kind)}`);
  }
});

test("deployments whose two Queries take 1.5 s each are all answered, of either kind of start", async () => {
  const starts = Array.from({ length: 40 }, (_, index) => index + 1);
  for (const action of [{ kind: "scanMessageStarts", deployments: starts, message: { name: "M" } }, { kind: "scanConditionalStarts", deployments: starts }]) {
    for (const backwards of [false, true]) {
      const { answer, ends } = await answered("askReceivers", { population, action, from: null }, { client: populationClient(0, 40), takes: () => 1_500, backwards, most: 100 });
      assert.deepEqual((answer as { readonly answer: { readonly starts: readonly { readonly deploymentId: number }[] } }).answer.starts.map(({ deploymentId }) => deploymentId), starts);
      assert.deepEqual([...new Set(ends)], ["PageContinues"], action.kind);
    }
  }
});

test("a Query that fails now and then costs a page nothing that was answered before it", async () => {
  for (const [name, request] of requests) {
    const { asked: needed, answer: whole } = await answered(name, request, { client: world(), takes: quick });
    const { answer, asked, ends } = await answered(name, request, { client: world(), takes: quick, fails: (_workflowId, number) => number % 23 === 0 ? failure(14, "unavailable") : null });
    same(answer, whole);
    // The rest of a group is asked again behind the one that failed.
    assert.ok(asked.length <= 2.2 * needed.length, `${name}: ${String(asked.length)} Queries of ${String(needed.length)}`);
    assert.ok(ends.length < 30 && ends.every((end) => end === queryFailed || end === "NoAnswer" || end.endsWith(askedBefore)), `${name}: ${String(ends)}`);
  }
});

// For INVALID_ARGUMENT, a Query handler's failure included, the SDK's client throws `QueryNotRegisteredError` (`_queryWorkflowHandler`,
// client 1.27.0), whose code nobody reads; an Update or a start so refused fails for good.
test("a Query its Workflow refuses is asked again without end, and those before it only once", async () => {
  const refused = chainId(100);
  const asked: string[] = [];
  await assert.rejects(answered("askReceivers", requests[0]![1], { client: world(), takes: quick, most: 20, fails: (workflowId) => {
    asked.push(workflowId);
    return workflowId === refused ? failure(3, "too long") : null;
  } }), /no answer in 20 attempts/u);
  assert.ok(asked.filter((workflowId) => workflowId === refused).length >= 20, "each attempt asks it");
  const before = asked.slice(0, asked.indexOf(refused) - 16);
  assert.ok(before.length > 0 && before.every((workflowId) => asked.filter((each) => each === workflowId).length === 1), "all but the refused one's own group");
});

/** How the message begins that a client hears of an instance whose replay fails (Server 1.31.2, `silent/silent-query.temporal-test.ts` on GitHub, 2026-12-31). */
const noReplay = "[TMPRL1100] Nondeterminism error: ";

test("an instance whose replay fails did not answer, by that very error, which the look keeps and an operator reads", async () => {
  const notes: unknown[] = [];
  const client = queryClient(async (workflowId, query, args) => {
    if (workflowId === chainId(100)) throw failure(3, noReplay);
    return world().workflow.getHandle(workflowId).query({ name: query } as never, ...args as []);
  });
  const environment = new MockActivityEnvironment({ startToCloseTimeoutMs: attemptMs }, { client });
  environment.on("heartbeat", (details: unknown) => { notes.push(details); });
  await assert.rejects(environment.run(createPopulationActivities(() => 0).askReceivers as (given: unknown) => Promise<unknown>, { ...requests[0]![1] as object, openShards, silent: [] }),
    (error: unknown) => error instanceof ApplicationFailure && error.type === "NoAnswer" && error.nonRetryable !== true &&
      error.cause instanceof Error && error.cause.name === "QueryNotRegisteredError" && error.cause.message.includes(noReplay) && error.message.startsWith(chainId(100)) && error.message.includes(noReplay));
  assert.equal((notes.at(-1) as { readonly silence?: { readonly workflowId: string } }).silence?.workflowId, chainId(100));
});

/** A snapshot of all that wait, and the chains of the whole one in its order, by number. */
const everybody = { ...requests[1]![1] as object, want: 1_000 };
const inOrder = Array.from({ length: chains }, (_, index) => index).filter(waiting).sort((one, other) => compareStrings(identity(one), identity(other)));
const snapshotOf = (answer: unknown) => {
  const { chains: found, passedOver } = (answer as import("../src/population-snapshot.ts").SnapshotPage).answer;
  return { found: found.map(({ instanceId }) => Number.parseInt(instanceId!, 10)), passedOver };
};

/** How an instance does not answer: at once, or only by the end of the call. */
const silences: readonly (readonly [string, Pick<Slow, "takes" | "fails">])[] = [
  ["fails at once", { takes: quick, fails: (workflowId) => workflowId === chainId(100) ? failure(3, "the Workflow Task failed") : null }],
  ["never comes", { takes: (workflowId) => workflowId === chainId(100) ? callMs + 1_000 : 1 }],
];
for (const [how, silent] of silences) {
  test(`a command's page ends at an instance whose answer ${how} ten minutes after it was found, and a cascade's asks on`, async () => {
    const { answer, asked, took, attempts } = await answered("askReceivers", requests[0]![1], { client: world(), ...silent, pauseMs: 60_000 });
    const { unanswered } = answer as import("../src/population-contract.ts").ReceiverUnanswered;
    assert.equal(unanswered, chainId(100));
    assert.ok(took >= 10 * 60_000 && took <= 15 * 60_000, `${String(took)} ms, ${String(attempts)} attempts`);
    const instances = asked.filter((workflowId) => !workflowId.startsWith("bpmn-registry-"));
    assert.ok(instances.filter((workflowId, index) => instances.indexOf(workflowId) !== index).length <= 2 * 16, "only the group it stood in is asked again");
    const { answer: snapshot, took: waited } = await answered("readSnapshot", everybody, { client: world(), ...silent, pauseMs: 60_000 });
    assert.deepEqual(snapshotOf(snapshot), { found: inOrder.filter((index) => index !== 100), passedOver: { count: 1, workflowId: chainId(100), instanceId: identity(100) } });
    assert.ok(waited >= 10 * 60_000 && waited <= 15 * 60_000, `${String(waited)} ms`);
    const { action: { address, lookup, variables, emitter }, ...rest } = requests[0]![1] as { readonly action: typeof sent };
    const { answer: closing } = await answered("findFirstReceiver", { ...rest, deployments: [], signals: [nobody, { address, lookup, variables, emitter }] },
      { client: world(), pauseMs: 60_000, ...inOrder[0] === 100 ? silent : { takes: quick, fails: (workflowId) => workflowId === chainId(inOrder[0]!) ? failure(3, "the Workflow Task failed") : null } });
    const { passed, first, passedOver } = closing as import("../src/population-closing.ts").ClosingAnswer;
    assert.deepEqual([passed, snapshotOf({ answer: first }).found, passedOver], [1, [inOrder[1]], { count: 1, workflowId: chainId(inOrder[0]!), instanceId: identity(inOrder[0]!) }]);
  });
}

// More than eighty of them take a round of the look longer than three minutes, half a minute for each sixteen.
for (const [silentOnes, lately, atLeast, atMost] of [[1, 0, 10, 13], [100, 0, 10, 25], [1, 1, 1, 3], [2, 1, 10, 14], [16, 1, 10, 18], [16, 16, 1, 7], [100, 100, 10, 12]] as const) {
  test(`a thrown Signal passes over ${String(silentOnes)} instances that never answer${lately > 0 ? `, once ${String(lately)} were passed over lately` : ""}, and reaches everybody else in the kernel's order`, async () => {
    const broken = new Set([...inOrder].sort((one, other) => one - other).slice(0, silentOnes));
    const hanging = new Set([...broken].map(chainId));
    const { answer, took } = await answered("readSnapshot", everybody, { client: world(), takes: quick, hangs: (workflowId) => hanging.has(workflowId), pauseMs: 60_000, most: 300,
      silent: { silent: [], ...lately > 0 ? { lately } : {} } });
    const { found, passedOver } = snapshotOf(answer);
    assert.deepEqual(found, inOrder.filter((index) => !broken.has(index)));
    assert.equal(passedOver?.count, silentOnes);
    assert.ok(took >= atLeast * 60_000 && took <= atMost * 60_000, `${String(took / 60_000)} minutes`);
  });
}

test("an instance that stands in this Worker's line is waited for longer than other silent ones, by a Signal for half an hour and by a command for ten minutes, and heard once its turn came", async () => {
  /** Each look, how many Queries of the instance are in vain, each of a minute and a half, and the minutes after which the look goes on without it, `null` where it is heard. */
  for (const [name, request, vain, ends] of [["readSnapshot", everybody, 12, null], ["readSnapshot", everybody, Infinity, [30, 36]],
    ["askReceivers", requests[0]![1], 4, null], ["askReceivers", requests[0]![1], Infinity, [10, 14]]] as const) {
    const stopping = new AbortController();
    const gate = new RebuildGate(stopping.signal, () => undefined);
    const [first, later] = [chainId(inOrder[0]!), chainId(100)];
    const taskMs = 1_800_000;
    const leave = await gate.enter({ workflowId: first, runId: "first", taskMs, attempt: async () => null });
    try {
      const turn = gate.enter({ workflowId: later, runId: "later", taskMs, attempt: async () => null });
      let asked = 0;
      const { answer, took } = await answered(name, request, { client: world(), takes: quick, hangs: (workflowId) => workflowId === later && (asked += 1) <= vain, pauseMs: 60_000, most: 300, silent: { silent: [], lately: 5 } });
      const minutes = took / 60_000;
      // One that stands nowhere would be left out after two vain Queries, since others were lately.
      if (ends === null) assert.ok(minutes > (vain - 1) * 1.5, `${name}: ${String(minutes)} minutes`);
      else assert.ok(minutes >= ends[0] && minutes <= ends[1], `${name}: ${String(minutes)} minutes`);
      if (name === "readSnapshot") {
        assert.deepEqual([snapshotOf(answer).found, snapshotOf(answer).passedOver?.workflowId], ends === null ? [inOrder, undefined] : [inOrder.filter((index) => index !== 100), later]);
        const { awaitedMs = 0 } = answer as import("../src/population-snapshot.ts").SnapshotPage;
        assert.ok(ends === null ? awaitedMs > 0 && awaitedMs < awaitedLimitMs : awaitedMs >= awaitedLimitMs, `${String(awaitedMs)} ms, which the next page is told`);
      } else assert.equal((answer as { readonly unanswered?: string }).unanswered, ends === null ? undefined : later);
      leave(true);
      (await turn)(true);
    } finally {
      stopping.abort();
      leave(false);
    }
  }
});

/** The lines of the Worker's log on instances passed over, each with what tells the instance, or how many it stands for. */
const linesOf = (logged: Awaited<ReturnType<typeof answered>>["logged"]) => logged.filter(({ message }) => message.includes("passed over")).map(({ about }) => about);

test("the Worker's log names each instance a thrown Signal passed over, at most ten at a time, and counts the others", async () => {
  for (const silentOnes of [0, 1, 10, 11, 150]) {
    const broken = new Set(inOrder.slice(0, silentOnes).map(chainId));
    const { logged, answer } = await answered("readSnapshot", everybody, { client: world(), takes: quick, hangs: (workflowId) => broken.has(workflowId), pauseMs: 60_000, most: 300 });
    const lines = linesOf(logged);
    const named = lines.flatMap(({ silentWorkflow }) => silentWorkflow === undefined ? [] : [silentWorkflow]);
    const others = lines.reduce((total, { others: more = 0 }) => total + (more as number), 0);
    assert.deepEqual([named.length, new Set(named).size, named.every((workflowId) => broken.has(workflowId as string))], [Math.min(silentOnes, 10), named.length, true]);
    assert.equal(named.length + others, silentOnes);
    assert.equal(snapshotOf(answer).passedOver?.count ?? 0, silentOnes);
    assert.ok(lines.length <= 11);
    if (silentOnes !== 1) continue;
    // The SDK adds what tells the Activity.
    const { silentWorkflow, processInstanceId } = lines[0]!;
    assert.deepEqual([silentWorkflow, processInstanceId], [chainId(inOrder[0]!), identity(inOrder[0]!)]);
  }
});

test("an instance of which the server takes no further Query, since it holds one for a Task under way, is not named by that, and gets the Signal once it answers", async () => {
  const slow = chainId(inOrder[0]!);
  const named = new Set<string>();
  let refusals = 0;
  const { answer } = await answered("readSnapshot", everybody, { client: world(), takes: quick, pauseMs: 60_000, most: 300,
    fails: (workflowId) => workflowId === slow && (refusals += 1) <= 2 ? failure(8, "consistent query buffer is full") : null,
    shows: (held, atMs) => { const { workflowId } = silentIn("readSnapshot", held, atMs) ?? {}; if (workflowId !== undefined && refusals < 2) named.add(workflowId); } });
  assert.ok(refusals > 2, "it was asked again");
  assert.deepEqual([[...named], snapshotOf(answer)], [[], { found: inOrder, passedOver: undefined }]);
});

test("no line of the Worker's log holds the name of the Signal, which an expression can make of an instance's data", async () => {
  const address = { name: "Order-Anna Smith" };
  const broken = new Set(inOrder.slice(0, 12).map(chainId));
  const { logged } = await answered("readSnapshot", { ...everybody, action: { ...(requests[1]![1] as { readonly action: object }).action, address } }, { client: world(), takes: quick, hangs: (workflowId) => broken.has(workflowId), pauseMs: 60_000, most: 300 });
  assert.equal(linesOf(logged).length, 11);
  assert.doesNotMatch(JSON.stringify(logged), /Anna/u);
});

for (const seconds of [2, 4]) {
  test(`while a Worker with an empty memory replays 200 healthy instances for ${String(seconds)} s each, none is named as silent, and none is passed over`, async () => {
    for (const [name, request] of [["readSnapshot", everybody], ["askReceivers", requests[0]![1]]] as const) {
      const named = new Set<string>();
      const { answer, took } = await answered(name, request, { client: world(), takes: quick, cold: { ms: seconds * 1_000, broken: new Set(), code: cancelled }, pauseMs: 1_000, most: 2_000,
        shows: (held, atMs) => { const { workflowId } = silentIn(name, held, atMs) ?? {}; if (workflowId !== undefined) named.add(workflowId); } });
      assert.ok(took > 2 * 60_000, "longer than until an operator hears of a silent one");
      assert.deepEqual([[...named], (answer as { readonly answer: { readonly passedOver?: unknown } }).answer.passedOver], [[], undefined], name);
    }
  });
}

test("the heartbeats of a look tell who failed by itself, or ran out of time again, also while the next attempt still asks, and not once nobody asked for an hour", async () => {
  // By how many attempts an instance has to have failed to be named: only a second silence counts for a command, and for a Signal's look a call that merely ran out.
  for (const [name, request, fails, failures] of [["askReceivers", requests[0]![1], failure(3, noReplay), 2], ["askReceivers", requests[0]![1], deadline(), 2],
    ["readSnapshot", everybody, failure(3, noReplay), 1], ["readSnapshot", everybody, deadline(), 2],
    ["findFirstReceiver", requests[2]![1], failure(3, noReplay), 1], ["findFirstReceiver", requests[2]![1], deadline(), 2]] as const) {
    let held: unknown;
    /** What the server shows as each attempt asks the first instance, at once and an hour later. */
    const shown: (readonly [string | undefined, string | undefined])[] = [];
    for (const attempt of [1, 2, 3]) {
      const attemptAtMs = startedAtMs + attempt * 1_000;
      const environment = new MockActivityEnvironment({ attempt, currentAttemptScheduledTimestampMs: attemptAtMs, startToCloseTimeoutMs: attemptMs, ...(held === undefined ? {} : { heartbeatDetails: held }) }, {
        client: queryClient(async (workflowId, query, args) => {
          if (query !== "signalReceivers") return world().workflow.getHandle(workflowId).query({ name: query } as never, ...args as []);
          if (shown.length < attempt) shown.push([silentIn(name, held, attemptAtMs)?.workflowId, silentIn(name, held, attemptAtMs + 3_600_000)?.workflowId]);
          throw fails;
        }),
      });
      environment.on("heartbeat", (details: unknown) => { held = encoded(details); });
      await assert.rejects(environment.run(createPopulationActivities(() => 0)[name] as (given: unknown) => Promise<unknown>, { ...request as object, openShards, silent: [] }));
    }
    assert.deepEqual(shown.map(([silent, later]) => [Array.from({ length: chains }, (_, index) => chainId(index)).includes(silent ?? ""), later]),
      [0, 1, 2].map((before) => [before >= failures, undefined]), `${name} after ${fails.message}`);
  }
});

test("a clock set back by an hour begins the ten minutes anew, for a look and for a command, and adds no hour to them", async () => {
  for (const [name, request] of [["readSnapshot", everybody], ["askReceivers", requests[0]![1]]] as const) {
    const { took } = await answered(name, request, { client: world(), ...silences[0]![1], pauseMs: 60_000, most: 200, setBack: { afterMs: 5 * 60_000, byMs: 3_600_000 } });
    assert.ok(took >= 15 * 60_000 && took <= 20 * 60_000, `${name}: ${String(took / 60_000)} minutes`);
  }
});

/** Every chain, in the order in which a look asks them. */
const all = Array.from({ length: chains }, (_, index) => index).sort((one, other) => compareStrings(identity(one), identity(other)));
/**
 * Healthy instances beside those whose replay fails, one Worker for all of them. A broken one replays anew at each Query and
 * takes the time from the calls behind it, which then only run out. By a group's failures alone 2, 12, 35 and 14 healthy
 * ones of these cases were passed over, as many with an earlier silence as without (2026-12-31).
 */
for (const [mixture, isBroken, seconds, atMost] of [
  ["a hundred", (place: number) => place % 2 === 0, 3, 25], ["a hundred", (place: number) => place % 2 === 0, 5, 35], ["a hundred", (place: number) => place % 2 === 0, 8, 65],
  ["fifteen", (place: number) => place % 13 === 0 && place < 195, 8, 50],
] as const) {
  for (const [lately, code] of [[false, cancelled], [true, deadlineExceeded]] as const) {
    test(`a thrown Signal passes over ${mixture} of 200 instances whose replay fails after ${String(seconds)} s${lately ? ", once as many were passed over" : ""}, and over no healthy one`, async () => {
      const broken = new Set(all.filter((_index, place) => isBroken(place)));
      const { answer, took } = await answered("readSnapshot", { population, action: { kind: "scanSnapshot", ...sent, deployments: [], reach: 999 }, from: null, want: 1_000 },
        { client: populationClient(chains, 0), takes: quick, cold: { ms: seconds * 1_000, broken: new Set([...broken].map(chainId)), code }, pauseMs: 60_000, most: 2_000, silent: { silent: [], ...lately ? { lately: broken.size } : {} } });
      const { found, passedOver } = snapshotOf(answer);
      assert.deepEqual([all.filter((index) => !broken.has(index) && !found.includes(index)), found.length, passedOver?.count], [[], chains - broken.size, broken.size]);
      assert.ok(took <= atMost * 60_000, `${String(took / 60_000)} minutes`);
    });
  }
}

test("a command's page ends in time at an instance that never answers, also where a hundred do not", async () => {
  const { answer, took } = await answered("askReceivers", requests[0]![1], { client: world(), takes: quick, hangs: (workflowId) => !workflowId.startsWith("bpmn-registry-"), pauseMs: 60_000 });
  assert.equal(typeof (answer as import("../src/population-contract.ts").ReceiverUnanswered).unanswered, "string");
  assert.ok(took >= 10 * 60_000 && took <= 15 * 60_000, String(took));
});

test("an attempt that a failure ends leaves the place after the answers before it", async () => {
  const [name, request] = requests[0]!;
  const { asked: needed } = await answered(name, request, { client: world(), takes: quick });
  const { asked, ends } = await answered(name, request, { client: world(), takes: () => 1, fails: (_workflowId, number) => number === 200 || number === 216 ? failure(14, "unavailable") : null });
  assert.ok(ends.length <= 2, ends.join());
  assert.ok(asked.length <= needed.length + 16, `${String(asked.length)} Queries of ${String(needed.length)}`);
});

type Entry = readonly [workflowId: string, instanceId: string];
type Place = import("../src/population-snapshot.ts").SnapshotPlace;
type Cursor = import("../src/population-snapshot.ts").SnapshotCursor;

/** A snapshot of `shards`, each a list of chains, read to its end by pages, each attempt taking `steps` steps, or all without a number; every `faulty`th question fails. */
async function inPages(shards: readonly (readonly Entry[])[], answers: (workflowId: string) => number, steps: number | null, faulty = Infinity) {
  const count = { lookups: 0, attempts: 0, widest: 0 };
  const sorted = shards.map((chains) => [...chains].sort((left, right) => compareStrings(left[1], right[1]) || compareStrings(left[0], right[0])));
  const fault = new Error("a passing fault");
  let questions = 0;
  const faultless = async <A>(answer: () => A): Promise<A> => {
    questions += 1;
    if (questions % faulty === 0) throw fault;
    return answer();
  };
  const read: import("../src/population-snapshot.ts").SnapshotReaders = {
    shards: shards.length,
    lookup: (shard, after, limit) => faultless(() => {
      count.lookups += 1;
      const past = sorted[shard]!.filter(([workflowId, instanceId]) => {
        if (after === null) return true;
        const order = compareStrings(instanceId, after.instanceId);
        return order > 0 || (order === 0 && (after.ties.kind === "none" || (after.ties.kind === "through" && compareStrings(workflowId, after.ties.workflowId) > 0)));
      });
      return { chains: past.slice(0, limit), more: past.length > limit };
    }),
    chain: (workflowId) => faultless(() => {
      const width = answers(workflowId);
      return width === 0 ? null : { workflowId, instanceId: "i", refusesVariables: false, receivers: { count: 1, wide: "x".repeat(width) } } as never;
    }),
    deployment: async () => null,
    ranOut: () => false,
    awaits: () => false,
    passesOver: () => undefined,
  };
  const pages: (readonly [string, unknown])[] = [];
  for (let from: Cursor | null = null, first = true; first || from !== null; first = false) {
    let left: Place | null = null;
    for (;;) {
      count.attempts += 1;
      const stopped = new Error("the attempt ends");
      let taken = 0;
      try {
        const page: import("../src/population-snapshot.ts").SnapshotPage = await snapshotPage(read, [1, 2, 3], from, 9_999, { left, note: (place) => { left = place; }, leave: (place) => {
          count.widest = Math.max(count.widest, canonicalBytes(place));
          left = place;
          taken += 1;
          if (taken === steps) throw stopped;
        } });
        pages.push([page.answer.chains.map((chain) => chain.workflowId).join(), [page.next, page.answer.lost]]);
        from = page.next;
        break;
      } catch (error) {
        if (error !== stopped && error !== fault && !(error as Error).message.endsWith(askedBefore)) throw error;
        left = JSON.parse(JSON.stringify(left)) as Place;
      }
    }
    assert.ok(pages.length < 100 && count.attempts < 5_000, "the pages end");
  }
  return { pages, ...count };
}

const inShards = (count: number, shardOf: (index: number) => number, entry: (index: number) => Entry): Entry[][] => {
  const shards = Array.from({ length: count }, (): Entry[] => []);
  return shards.map((_, shard) => Array.from({ length: 700 }, (__, index) => index).filter((index) => shardOf(index) === shard).map(entry));
};
const scattered = (index: number): string => String((index * 7_919) % 700).padStart(4, "0");
/** An identity and a Workflow ID at the kernel's and Temporal's bounds, whose every character JSON writes in six bytes. */
const widest = (index: number, bytes: number): string => scattered(index).padEnd(bytes, "\u0001");

for (const [name, shards, answers] of [
  ["spread over the shards", inShards(40, (index) => index % 40, (index) => [`w${String(index)}`, scattered(index)]), () => 1],
  ["all in one shard", inShards(40, () => 17, (index) => [`w${String(index)}`, scattered(index)]), (id: string) => id.endsWith("3") ? 1 : 0],
  ["of equal identities in several shards", inShards(40, (index) => index % 3, (index) => [`w${String(index)}`, String(index % 5)]), () => 1],
  ["whose identities are as wide as any", inShards(40, (index) => index % 40, (index) => [widest(index, 1_000), widest(index, 1_024)]), () => 1],
  ["whose answers fill the page", inShards(40, (index) => index % 40, (index) => [`w${String(index)}`, scattered(index)]), () => 9_000],
  ["whose identities and answers are as wide as any", inShards(40, (index) => index % 40, (index) => [widest(index, 1_000), widest(index, 1_024)]), () => 30_000],
  // What a full merge drops for its bytes and a later shard's narrow chain that would still fit beside those it holds.
  ["of wide identities in the first shards and of narrow ones in the later", inShards(40, (index) => index % 40, (index) =>
    [`w${String(index)}`, widest(index, index % 40 < 16 ? 1_024 : 4)]), () => 1],
] as const) {
  test(`chains ${name}: a snapshot's pages hold the same and end at the same places, however often the attempts end`, async () => {
    const whole = await inPages(shards, answers, null);
    const order = shards.flatMap((chains, shard) => chains.map(([workflowId, instanceId]) => ({ workflowId, instanceId, shard })))
      .sort((left, right) => compareStrings(left.instanceId, right.instanceId) || left.shard - right.shard || compareStrings(left.workflowId, right.workflowId))
      .filter(({ workflowId }) => answers(workflowId) > 0).map(({ workflowId }) => workflowId).join();
    assert.equal(whole.pages.map(([held]) => held).filter((held) => held !== "").join() === order, true, "in the kernel's order");
    for (const steps of [1, 2, 7]) {
      const cut = await inPages(shards, answers, steps);
      assert.equal(JSON.stringify(cut.pages) === JSON.stringify(whole.pages), true, `every ${String(steps)} steps`);
      const failing = await inPages(shards, answers, steps, 7);
      assert.equal(JSON.stringify(failing.pages) === JSON.stringify(whole.pages), true, `every ${String(steps)} steps, each seventh question failing`);
      assert.ok(cut.attempts > cut.pages.length);
      // Temporal takes 2 MB in one payload.
      assert.ok(cut.widest <= scanPageBytes + scanPageEnvelopeBytes + 524_288 + 32_768 && cut.widest < 0.9 * 2_000_000, `${String(cut.widest)} B`);
    }
  });
}

test("a merge full by its bytes holds no narrow chain that comes after one it dropped", async () => {
  // Sixteen shards of twelve chains, too wide to hold them all, and one narrow chain in the seventeenth, among the last of them.
  const wide = (index: number): string => String(index).padStart(4, "0").padEnd(1_024, "\u0001");
  const shards = [...Array.from({ length: 16 }, (_, shard) => Array.from({ length: 12 }, (__, chain): Entry => [`w${String(shard + 16 * chain)}`, wide(shard + 16 * chain)])),
    [["narrow", "0150"] as const]];
  const { pages } = await inPages(shards, () => 1, null);
  assert.equal(pages.map(([held]) => held).join(), [...Array.from({ length: 150 }, (_, index) => `w${String(index)}`), "narrow",
    ...Array.from({ length: 42 }, (_, index) => `w${String(150 + index)}`)].join());
});

test("a snapshot's page asks each shard once and few of them for more, wherever its chains stand", async () => {
  const spread = await inPages(Array.from({ length: 256 }, (_, shard) => Array.from({ length: 32 }, (__, index): Entry =>
    [`w${String(shard)}-${String(index)}`, String((shard * 7_919 + index * 104_729) % 100_003).padStart(6, "0")])), () => 1, null);
  // The deployments end the last page of the 8,192 chains, or have one of their own.
  assert.ok(spread.pages.length <= 8_192 / scanPageWorkflows + 1);
  assert.ok(spread.lookups <= 1.15 * 256 * spread.pages.length, `${String(spread.lookups)} lookups in ${String(spread.pages.length)} pages`);
  const together = await inPages(inShards(256, () => 200, (index) => [`w${String(index)}`, scattered(index)]), () => 1, null);
  assert.ok(together.lookups <= (256 + 17) * together.pages.length, `${String(together.lookups)} lookups in ${String(together.pages.length)} pages`);
});
