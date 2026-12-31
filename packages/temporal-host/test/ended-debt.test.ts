/**
 * An instance that ended or halted before the population ingress settled every Signal it threw (`workflow-host.ts`, the end
 * drain). Its Workflow keeps their payload until then: it continues as new like any other Run, as often as it takes, and
 * only after it took something from outside; it carries its halt and what it owes within the Continue-As-New row; and
 * nobody learns from an answer that the Workflow still runs. The compiled Workflow and client run on the real kernel over
 * the stand-in for Temporal (`temporal-stand-in.ts`). The host does not yet tell a late call of an earlier Run or life from
 * a current one, so no test here says what such a call does.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { CommandResult, HostSnapshot, ProcessResult } from "../src/host-contract.ts";
import type { EmitRequest, EmitVerdict, Told } from "../src/population-contract.ts";
import type { PackedMessageScan } from "../src/population-scan.ts";
import type { JsonValue, ReachOutcome } from "../src/port.ts";
import type { RunProcessArgs } from "../src/protocol.ts";
import type { PublicationPage } from "../src/publication.ts";
import { boundarySequence, boundarySequenceThrowing, signalThrowerTwice, wireProgram } from "./fixtures/boundary-sequence.ts";
import { pad, padLengths, sizingVariables } from "./fixtures/capacity-journey.ts";
import { flows, service, user } from "./fixtures/service-tasks.ts";
import { TemporalStandIn, inOrder } from "./temporal-stand-in.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { timersPerRun } = await load("emit-offers") as typeof import("../src/emit-offers.ts");
const { createRunProcess } = await load("workflow-host") as typeof import("../src/workflow-host.ts");
const { kernelPort } = await load("kernel-port") as typeof import("../src/kernel-port.ts");
const { populationPort } = await load("population-port") as typeof import("../src/population-port.ts");
const { inputUpdateId } = await load("population-address") as typeof import("../src/population-address.ts");
const { Scheduling } = await load("protocol") as typeof import("../src/protocol.ts");
const { ProcessClient } = await load("client") as typeof import("../src/client.ts");
const { distinctAddresses } = await load("population-registry") as typeof import("../src/population-registry.ts");
const { unpackScanAnswer } = await load("population-scan") as typeof import("../src/population-scan.ts");
const { canonicalBytes, chainCapacity } = await load("capacity") as typeof import("../src/capacity.ts");
const { InputOrigin, continuationBytes, haltReserveBytes, judgeCommitted, noCarry, successorCarry } = await load("chain-candidate") as typeof import("../src/chain-candidate.ts");
const { initialCursor, openLog } = await load("publication") as typeof import("../src/publication.ts");
const { inputIdPrefix, inputLedgerReserve, inputLedgerReserveBytes } = await load("input-ledger") as typeof import("../src/input-ledger.ts");

type Continued = Extract<RunProcessArgs, { readonly kind: "continue" }>;
const startOf = (program: JsonValue, scheduling = "external", variables: readonly JsonValue[] = []): RunProcessArgs => ({
  kind: "start", program, config: { scheduling, historyEventBudget: null },
  population: { population: "P", deploymentId: 1 },
  start: { kind: "start", commandId: "start", instanceId: "I", ...scheduling === "external" ? { at: 1 } : {}, variables },
} as unknown as RunProcessArgs);
const completing = (elementId: string, values: readonly JsonValue[] = [], at: number | null = 1): JsonValue => ({ kind: "command", commandId: `complete-${elementId}`,
  ...at === null ? {} : { at }, occurrence: { processInstanceId: "I", elementId, activation: 1 }, action: { kind: "completeUserTask", values: [...values] } });

/** The chain of `args`, whose ingress refuses what `ingress` says and answers each offer with its verdict, `null` for none yet. */
async function open(args: RunProcessArgs, limit = 5_000) {
  /** With a `run` it defers every offer as that Run of an ingress without room does. */
  const ingress: { refuses: string | null; run: string | null; verdict: EmitVerdict | null; suggests: boolean; loses: string | null } =
    { refuses: null, run: null, verdict: { kind: "deferred", run: "X" }, suggests: false, loses: null };
  const offers: number[] = [];
  /** The ingress Run each offer names, at which others of the chain wait. */
  const behind: (string | null)[] = [];
  const waiting: ((verdict: EmitVerdict) => void)[] = [];
  const temporal = new TemporalStandIn({
    workflows: { runProcess: createRunProcess(kernelPort, populationPort) },
    activities: {
      executeEffect: () => new Promise(() => undefined),
      registerPopulation: async () => ingress.refuses === null ? { kind: "current" } : { kind: "refused", code: ingress.refuses },
      offerEmit: ({ reference, behind: at }: EmitRequest) => {
        offers.push(reference.revision);
        behind.push(at);
        if (ingress.run !== null) return Promise.resolve(at === null || at === ingress.run ? { kind: "deferred", run: ingress.run } : { kind: "earlierFirst" });
        return ingress.verdict === null ? new Promise((answer) => { waiting.push(answer); }) : Promise.resolve(ingress.verdict);
      },
    },
    scheduler: {
      ...inOrder, suggests: () => ingress.suggests,
      loses: ({ label }) => {
        const lost = ingress.loses !== null && label.startsWith("answer of") && label.includes(ingress.loses);
        if (lost) ingress.loses = null;
        return lost;
      },
    },
  });
  temporal.begin("runProcess", { workflowId: "W", args: [args] }, null);
  const quiet = async (): Promise<void> => { await temporal.settle(undefined, { patient: false, limit }); };
  await quiet();
  const send = async <T>(call: () => Promise<T>): Promise<{ answered: T | Error | null }> => {
    const sent: { answered: T | Error | null } = { answered: null };
    void temporal.as("a client", call).then((value) => { sent.answered = value; }, (error: unknown) => { sent.answered = error as Error; });
    await quiet();
    return sent;
  };
  const client = new ProcessClient(temporal.client(), "q");
  const paged = <T>(query: string): T => JSON.parse((temporal.peek("W", query, 0) as { readonly text: string }).text) as T;
  return {
    temporal, ingress, offers, behind, quiet, client, send,
    /** Answers every offer under way. */
    answerOffers: async (verdict: EmitVerdict): Promise<void> => { for (const answer of waiting.splice(0)) answer(verdict); await quiet(); },
    /** The ingress dealt with the Signals of the commit at `revision`. */
    settled: (revision: number | undefined) => send(() => temporal.client().workflow.getHandle("W").signal("emitSettled", revision)),
    /** Sends an Update of the ingress's, or a `settle`. */
    update: <T = unknown>(name: string, ...given: readonly unknown[]) =>
      send(() => temporal.client().workflow.getHandle("W").executeUpdate(name, { args: given as [unknown] }) as Promise<T>),
    /** The ingress's Run ends: it hands the first emit back, which its next Run defers as well. */
    handBack: async (): Promise<void> => {
      ingress.verdict = { kind: "deferred", run: "Y" };
      await send(() => temporal.client().workflow.getHandle("W").executeUpdate("emitWake", { args: [{ run: "X", revisions: offers.slice(0, 1) }] }));
    },
    /** Sends a command under the name of its content, as the engine API does. */
    command: (stimulus: JsonValue) => send(() => client.command("W", stimulus, inputUpdateId("command", stimulus))),
    snapshot: () => paged<HostSnapshot>("hostView"),
    runs: (): number => temporal.run("W")!.ordinal,
    args: (): Continued => temporal.run("W")!.args as Continued,
    result: (): ProcessResult | null => {
      const { closed, taskFailure } = temporal.run("W")!;
      assert.equal(taskFailure, null, "no Workflow Task fails");
      return closed === null ? null : "error" in closed ? assert.fail(String(closed.error)) : closed.value as ProcessResult;
    },
  };
}
const outcome = (sent: { readonly answered: unknown }): string | null => (sent.answered as CommandResult | null)?.outcome ?? null;
const closed = { outcome: "rejected", code: "workflow-closed", revision: null };

/** An instance that threw a Signal and completed, its hand-off deferred. */
async function ended() {
  const run = await open(startOf(await boundarySequenceThrowing("Z", ["B", ["M"]])));
  const thrower = await run.command(completing("B"));
  assert.equal(outcome(thrower), "committed");
  return { ...run, thrower };
}
/** An instance that threw a Signal and then halted on a refused registration, its hand-off deferred. */
async function halted() {
  const run = await open(startOf(await boundarySequenceThrowing("Z", ["B", []], ["H1", []], ["H2", ["M"]])));
  await run.command(completing("B"));
  run.ingress.refuses = "host.population.refused";
  assert.equal(outcome(await run.command(completing("H1"))), "committed");
  assert.equal(run.snapshot().halt?.code, "host.population.refused");
  return run;
}

/** An instance whose first Signal's hand-off is deferred and that waits for its next task. */
async function waiting() {
  const run = await open(startOf(await signalThrowerTwice("Z")));
  assert.equal(outcome(await run.command(completing("T1"))), "committed");
  return run;
}

test("an ended instance stays until its hand-off is settled, since only it holds the Signals the ingress accepted by reference", async () => {
  const run = await open(startOf(await boundarySequenceThrowing("Z", ["B", []])));
  run.ingress.verdict = { kind: "accepted" };
  assert.equal(outcome(await run.command(completing("B"))), "committed", "the caller waits for the acceptance alone");
  assert.equal(run.result(), null, "nobody has read its Signals yet");
  assert.deepEqual(run.snapshot().owed, { signals: 1, sinceRevision: run.offers[0] });
  await run.settled(run.offers[0]);
  assert.deepEqual(run.result(), { kind: "ended", status: "completed", revision: run.offers[0] });
  assert.equal(run.snapshot().owed, null);
});

test("a cancelled instance still delivers the Signals it threw before, and its operator is told the first answer meanwhile and after", async () => {
  const run = await waiting();
  const cancelling: JsonValue = { kind: "cancelInstance", commandId: "cancel", at: 1, processInstanceId: "I", externallyTerminated: true };
  const cancelled = await run.command(cancelling);
  assert.equal(outcome(cancelled), "committed");
  assert.deepEqual([run.snapshot().view?.status, run.snapshot().owed?.signals, run.result()], ["cancelled", 1, null], "it throws none itself");
  assert.deepEqual((await run.command({ ...cancelling as Record<string, JsonValue>, commandId: "another" })).answered, closed);
  await run.handBack();
  await run.settled(run.offers[0]);
  assert.deepEqual(run.result(), { kind: "ended", status: "cancelled", revision: (cancelled.answered as CommandResult).revision });
  assert.deepEqual((await run.command(cancelling)).answered, cancelled.answered);
});

test("a chain continues as new as often as its inputs ask for", async () => {
  const tasks = Array.from({ length: 140 }, (_, index) => `T${String(index)}`);
  const run = await open({ ...startOf(await boundarySequence("message", true, ...tasks.map((id) => [id, []] as const))), population: null } as RunProcessArgs);
  run.ingress.suggests = true;
  for (const id of tasks.slice(0, -1)) assert.equal(outcome(await run.command(completing(id))), "committed", `${id} in Run ${String(run.runs())}`);
  assert.deepEqual([run.runs() > 129, run.snapshot().halt, run.result()], [true, null, null]);
});

test("an ended instance that owes its Signals continues as new once it is told to, and never again before it took something", async () => {
  const run = await ended();
  run.ingress.suggests = true;
  await run.quiet();
  assert.equal(run.runs(), 1);
  await run.handBack();
  assert.deepEqual([run.runs(), run.snapshot().view?.status, run.snapshot().owed?.signals], [2, "completed", 1],
    "the next Run offered its Signals again and stays, though it is told to end as well");
  await run.quiet();
  assert.equal(run.runs(), 2);
  assert.deepEqual((await run.command(completing("B"))).answered, run.thrower.answered, "it remembers its inputs");
  assert.deepEqual((run.temporal.peek("W", "publication", 0, 100) as PublicationPage).kind, "gap", "the pages went with the Run that published them");
  await run.settled(run.offers[0]);
  assert.equal(run.result()?.kind, "ended");
});

test("a halted instance that owes its Signals carries its halt into the next Run, at the server's Update limit too", async () => {
  const run = await halted();
  const halt = run.snapshot().halt;
  for (let sent = 0; sent < chainCapacity.updatesPerRun && run.runs() === 1; sent += 1) await run.update("settle");
  assert.deepEqual([run.runs(), run.snapshot().halt, run.snapshot().owed?.signals, run.result()], [2, halt, 1, null]);
  assert.deepEqual((await run.command(completing("H2"))).answered, closed);
  await run.settled(run.offers[0]);
  assert.deepEqual(run.result(), { kind: "halted", halt, revision: run.snapshot().revision });
});

for (const [name, over] of [["ended", ended], ["halted", halted], ["open", waiting]] as const) {
  test(`an ${name} instance beyond every budget continues as new once for what it took, not again for offering the same Signals`, async () => {
    const seed = await over();
    seed.ingress.suggests = true;
    await seed.handBack();
    assert.equal(seed.runs(), 2);
    // An event budget of 1 is passed by a Run's own first task, and nothing is sent to it.
    const idle = await open({ ...seed.args(), config: { ...seed.args().config, historyEventBudget: 1 } });
    const offered = (count: number) => idle.temporal.settle(() => idle.offers.length === count, { limit: 5_000 });
    assert.ok(await offered(timersPerRun));
    assert.equal(idle.runs(), 1, "it offers what it carries and stays");
    await idle.update("settle");
    assert.deepEqual([idle.runs(), idle.offers.length], [2, timersPerRun + 1], "a repeat of its caller is progress");
    // The Timer's offer is the Run's last, and the next Run begins with one.
    assert.ok(await offered(2 * timersPerRun + 3));
    assert.equal(idle.runs(), 3, "so many Timers are progress too, or their history would grow without end");
  });
}

/** The Events at which Temporal ends a Workflow (`limit.historyCount.error`). */
const fatalEvents = 51_200;

/**
 * The next Run of `seed`, a waiting instance with one deferred Signal, as it would be with as many as fit into what a Run
 * may carry, each of the fewest bytes, so that no instance ever holds more.
 */
async function crammed(seed: Awaited<ReturnType<typeof waiting>>) {
  seed.ingress.suggests = true;
  await seed.handBack();
  const args = seed.args();
  const [least] = args.carry.emits;
  const numbered = (index: number) => ({ ...least!, commandId: "c", revision: index + 1 });
  const free = chainCapacity.continuationBytes - canonicalBytes({ ...args, carry: { ...args.carry, emits: [] } });
  const emits: ReturnType<typeof numbered>[] = [];
  for (let bytes = 0; ;) {
    const next = numbered(emits.length);
    bytes += canonicalBytes(next) + 1;
    if (bytes > free) break;
    emits.push(next);
  }
  return { emits, args: { ...args, cursor: { ...args.cursor, revision: Math.max(args.cursor.revision, emits.length) }, carry: { ...args.carry, emits } } as RunProcessArgs };
}

for (const [how, changes] of [["stays", false], ["is another at each Timer, and none of them tells", true]] as const) {
  test(`an instance with the most deferred Signals it can hold stays well below Temporal's bound of Events, whether the ingress Run ${how}`, async (context) => {
    const { args, emits } = await crammed(await waiting());
    const run = await open(args, 50_000);
    run.ingress.run = "X";
    let [most, seen] = [0, run.temporal.now];
    const began = run.temporal.now;
    let ingressRun = 0;
    await run.temporal.settle(() => {
      const { info } = run.temporal.run("W")!;
      most = Math.max(most, info.historyLength);
      if (changes && run.temporal.now - seen >= 60_000) {
        ingressRun += 1;
        run.ingress.run = String(ingressRun);
      }
      seen = run.temporal.now;
      return run.runs() === 3 || most >= fatalEvents;
    }, { limit: 100_000 });
    const hours = (run.temporal.now - began) / 3_600_000;
    context.diagnostic(`${String(emits.length)} deferred Signals: at most ${String(most)} Events in a Run, two of which took ${hours.toFixed(1)} hours`);
    assert.ok(most < 0.7 * fatalEvents, String(most));
    assert.ok(changes || hours > 24, "an ingress Run that stays is no reason to end one");
    assert.equal(run.args().carry.emits.length, emits.length, "none is lost");
  });
}

test("a Run that service work keeps open for months offers its deferred Signals ever more rarely, and stays below Temporal's bound of Events", async () => {
  const program = await wireProgram("message", [], [`<bpmn:parallelGateway id="Fork"/><bpmn:endEvent id="End2"/>`, service("S"),
    `<bpmn:intermediateThrowEvent id="Throw"><bpmn:signalEventDefinition id="ThrowD" signalRef="Z"/></bpmn:intermediateThrowEvent>`, user("U"),
    flows(["Start", "Fork"], ["Fork", "S"], ["S", "End"], ["Fork", "Throw"], ["Throw", "U"], ["U", "End2"])].join(""), "Z");
  const run = await open(startOf(program, "durable"));
  assert.equal(run.offers.length, 1);
  const until = run.temporal.now + 100 * 24 * 3_600_000;
  await run.temporal.settle(() => run.temporal.now >= until || run.temporal.run("W")!.info.historyLength >= fatalEvents, { limit: 500_000 });
  assert.ok(run.temporal.now >= until, `${String(run.temporal.run("W")!.info.historyLength)} Events`);
  assert.equal(run.runs(), 1);
});

test("a Run told to end first starts the work its state waits for, though an Update reached it before", async () => {
  const program = await wireProgram("message", [], [user("B"), service("S"), flows(["Start", "B"], ["B", "S"], ["S", "End"])].join(""));
  const begun: string[] = [];
  const temporal = new TemporalStandIn({
    workflows: { runProcess: createRunProcess(kernelPort, populationPort) },
    activities: { executeEffect: async () => { begun.push("S"); return { kind: "success", outputs: [] }; } },
    // A repeat made as a Run begins is there before the Run's first task.
    scheduler: { ...inOrder, suggests: () => true, pick: (moves) => {
      const repeat = moves.findIndex(({ label }) => label.startsWith("settle"));
      return repeat === -1 ? inOrder.pick(moves) : repeat;
    } },
  });
  temporal.begin("runProcess", { workflowId: "W", args: [{ ...startOf(program, "durable"), population: null }] }, null);
  await temporal.settle(undefined, { patient: false });
  const sent = temporal.client().workflow.getHandle("W");
  void temporal.as("a client", () => sent.executeUpdate("command", { args: [completing("B", [], null)] }));
  let ordinal = 0;
  const reached = await temporal.settle(() => {
    const run = temporal.run("W")!;
    if (run.ordinal > ordinal && run.status === "RUNNING") {
      ordinal = run.ordinal;
      void temporal.as("a client", () => sent.executeUpdate("settle", { args: [] })).catch(() => undefined);
    }
    return run.status === "COMPLETED" || ordinal > 20;
  }, { patient: false });
  assert.deepEqual([reached, temporal.run("W")!.status, begun], [true, "COMPLETED", ["S"]]);
});

for (const [name, over, kind] of [["ended", ended, "ended"], ["halted", halted, "halted"]] as const) {
  test(`an ${name} instance whose Signals the ingress accepted keeps their payload over a rollover until they are settled`, async () => {
    const run = await over();
    run.ingress.verdict = { kind: "accepted" };
    await run.update("emitWake", { run: "X", revisions: run.offers.slice(0, 1) });
    assert.deepEqual(run.snapshot().owed, { signals: 1, sinceRevision: run.offers[0] });
    run.ingress.suggests = true;
    await run.update("settle");
    assert.deepEqual([run.runs(), run.args().carry.emits.map(({ accepted }) => accepted), run.offers.length, run.result()], [2, [true], 2, null],
      "carried as accepted, so it is not offered again");
    const { text } = run.temporal.peek("W", "pendingIntents", run.offers[0], 0) as { readonly text: string };
    assert.deepEqual(JSON.parse(text), run.args().carry.emits[0]?.held, "the next Run answers what it was given");
    const { instanceId, intents } = JSON.parse(text) as { readonly instanceId: string; readonly intents: readonly { readonly address: JsonValue; readonly origin: JsonValue }[] };
    assert.deepEqual([instanceId, intents.map(({ address, origin }) => [address, origin])],
      ["I", [[{ tag: "named", name: "Z" }, { processInstanceId: "I", element: "Throw", activation: 1 }]]]);
    await run.settled(run.offers[0]);
    assert.equal(run.result()?.kind, kind);
  });
}

test("an ended instance that owes one accepted and one deferred Signal stays for both, in either order of settling", async () => {
  for (const first of [0, 1]) {
    const run = await open(startOf(await signalThrowerTwice("Z")));
    run.ingress.verdict = { kind: "accepted" };
    await run.command(completing("T1"));
    run.ingress.verdict = { kind: "deferred", run: "X" };
    await run.command(completing("T2"));
    const [accepted, deferred] = [run.offers[0]!, run.offers[1]!];
    assert.deepEqual(run.snapshot().owed, { signals: 2, sinceRevision: accepted });
    run.ingress.suggests = true;
    await run.update("settle");
    assert.deepEqual([run.runs(), run.offers.slice(2)], [2, [deferred]], "only the deferred one is offered again");
    const order = first === 0 ? [accepted, deferred] : [deferred, accepted];
    run.ingress.suggests = false;
    await run.settled(order[0]);
    assert.deepEqual([run.result(), run.snapshot().owed], [null, { signals: 1, sinceRevision: order[1] }]);
    await run.settled(order[1]);
    assert.equal(run.result()?.kind, "ended");
  }
});

for (const [name, over] of [["ended", ended], ["halted", halted], ["running", waiting]] as const) {
  test(`an ${name} instance that no wake reached offers its deferred Signals again by itself, ever later, until they are accepted`, async () => {
    const run = await over();
    const { temporal, offers, ingress } = run;
    const [owed] = offers;
    const pauses: number[] = [];
    for (let before = temporal.now; pauses.length < 5; before = temporal.now) {
      const { length } = offers;
      assert.ok(await temporal.settle(() => offers.length > length, { limit: 5_000 }));
      pauses.push(Math.round((temporal.now - before) / 60_000));
    }
    assert.deepEqual([pauses, new Set(offers)], [[1, 2, 4, 5, 5], new Set([owed])]);
    ingress.verdict = { kind: "accepted" };
    await temporal.settle(undefined, { limit: 5_000 });
    assert.equal(offers.length, 7);
    assert.equal(temporal.sleeping("W"), 0, "no Timer runs for an accepted one");
  });
}

test("a Signal thrown after the ingress went on without a wake is not taken before the deferred one", async () => {
  const run = await waiting();
  const [first] = run.offers;
  run.ingress.verdict = null;
  const thrown = await run.command(completing("T2"));
  const second = run.offers[1]!;
  // The next Run of the ingress knows nothing of the first.
  await run.answerOffers({ kind: "earlierFirst" });
  await run.answerOffers({ kind: "accepted" });
  assert.equal(thrown.answered, null);
  await run.answerOffers({ kind: "accepted" });
  assert.deepEqual([run.offers, run.behind], [[first, second, first, second], [null, "X", null, null]]);
  assert.equal(outcome(thrown), "committed");
});

test("a Signal thrown while an offer is under way waits behind those a wake hands back meanwhile", async () => {
  const run = await waiting();
  const [first] = run.offers;
  run.ingress.verdict = null;
  await run.command(completing("T2"));
  await run.update("emitWake", { run: "X", revisions: [first] });
  await run.answerOffers({ kind: "earlierFirst" });
  const second = run.offers[1]!;
  await run.answerOffers({ kind: "deferred", run: "Y" });
  await run.answerOffers({ kind: "deferred", run: "Y" });
  assert.deepEqual([run.offers, run.behind], [[first, second, first, second], [null, "X", null, "Y"]]);
});

test("an offer without an answer holds an ended Run past its triggers, and the answer lets it continue as new", async () => {
  const run = await ended();
  run.ingress.verdict = null;
  run.ingress.suggests = true;
  await run.update("emitWake", { run: "X", revisions: run.offers.slice(0, 1) });
  assert.deepEqual([run.runs(), run.offers.length], [1, 2], "an Activity crosses no Run");
  run.ingress.verdict = { kind: "deferred", run: "Y" };
  await run.answerOffers({ kind: "deferred", run: "Y" });
  assert.deepEqual([run.runs(), run.offers.length, run.result()], [2, 3, null]);
});

test("a hand-off whose acceptance was lost is offered again, and one settled meanwhile lets the instance close", async () => {
  const run = await ended();
  run.ingress.verdict = { kind: "accepted" };
  run.ingress.loses = "offerEmit";
  await run.update("emitWake", { run: "X", revisions: run.offers.slice(0, 1) });
  await run.temporal.settle();
  assert.equal(run.ingress.loses, null, "one answer was lost");
  assert.deepEqual([run.offers.length, run.result(), run.snapshot().owed?.signals], [3, null, 1]);
  const settled = await ended();
  settled.ingress.verdict = null;
  await settled.update("emitWake", { run: "X", revisions: settled.offers.slice(0, 1) });
  await settled.settled(settled.offers[0]);
  assert.equal(settled.result(), null, "the offer is still under way");
  await settled.answerOffers({ kind: "accepted" });
  assert.equal(settled.result()?.kind, "ended");
});

for (const [name, over] of [["ended", ended], ["halted", halted]] as const) {
  test(`an ${name} instance that owes its Signals answers a new input as a closed one does`, async () => {
    const run = await over();
    assert.deepEqual((await run.command(completing("H2"))).answered, closed);
    assert.deepEqual((await run.send(() => run.client.deliver("W", { kind: "deliver", commandId: "d", at: 1,
      occurrence: { processInstanceId: "I", elementId: "BM", activation: 1 }, trigger: { kind: "message", channel: { kind: "directMessage", messageId: "M" } } }))).answered, closed);
  });
}

test("a full ended instance tells a new input that it is closed, and one it remembers that its answer is owed", async () => {
  const run = await open(startOf(await boundarySequenceThrowing("Z", ["B", []])));
  run.ingress.verdict = null;
  const senders = [await run.command(completing("B"))];
  for (let index = 1; index < chainCapacity.updatesInFlight; index += 1) senders.push(await run.update("settle"));
  assert.deepEqual(senders.map(({ answered }) => answered), senders.map(() => null), "every place is taken");
  assert.deepEqual((await run.command(completing("H2"))).answered, closed);
  await run.answerOffers({ kind: "accepted" });
  assert.equal(outcome(senders[0]!), "committed");
});

test("an ended instance whose places are all taken still knows an input an earlier Run took, and answers it once one is free", async () => {
  const run = await ended();
  run.ingress.suggests = true;
  await run.handBack();
  run.ingress.suggests = false;
  assert.equal(run.runs(), 2);
  run.ingress.verdict = null;
  await run.update("emitWake", { run: "Y", revisions: run.offers.slice(0, 1) });
  const senders = [];
  for (let index = 0; index < chainCapacity.updatesInFlight; index += 1) senders.push(await run.update("settle"));
  assert.deepEqual(senders.map(({ answered }) => answered), senders.map(() => null), "every place is taken");
  const { answered } = await run.command(completing("B"));
  assert.ok(answered instanceof Error, JSON.stringify(answered));
  assert.match(answered.message, /committed/u);
  assert.deepEqual((await run.command(completing("H2"))).answered, closed, "one it never took is none of its inputs");
  run.ingress.verdict = { kind: "deferred", run: "Z" };
  await run.answerOffers(run.ingress.verdict);
  assert.deepEqual((await run.command(completing("B"))).answered, run.thrower.answered);
});

for (const [name, over] of [["ended", ended], ["halted", halted]] as const) {
  for (const verdict of [{ kind: "accepted" }, { kind: "deferred", run: "Y" }] as const) {
    test(`an ${name} instance whose ingress is lost once it ${verdict.kind} the hand-off keeps its debt and stands still`, async () => {
      const run = await over();
      run.ingress.verdict = verdict;
      run.ingress.suggests = true;
      await run.update("emitWake", { run: "X", revisions: run.offers.slice(0, 1) });
      const before = [run.runs(), run.offers.length, run.snapshot()];
      assert.deepEqual([run.runs(), run.snapshot().owed], [2, { signals: 1, sinceRevision: run.offers[0] }]);
      run.ingress.verdict = null;
      // Whatever a clock could still bring about happens here.
      await run.temporal.settle();
      const [runs, offers, snapshot] = before as [number, number, HostSnapshot];
      const again = verdict.kind === "deferred" ? 1 : 0;
      assert.deepEqual([run.runs(), run.offers.length, run.snapshot()], [runs, offers + again, snapshot], "no Run, one unanswered offer at most and no loss without the ingress");
      assert.equal(run.result(), null);
    });
  }
}

test("a Message on its way to an instance that ended meanwhile finds it gone, whether its Workflow still runs or not", async () => {
  const run = await open(startOf(await boundarySequenceThrowing("Z", ["B", ["M"]])));
  const { command } = populationPort.decodeCommand("publish", { kind: "publish", commandId: "m", address: { name: "M" }, criteria: [], variables: [], mode: "any" });
  const scanned = (): number => {
    const scan = run.temporal.peek("W", "messageReceivers", populationPort.publication(command)) as PackedMessageScan;
    const answer = unpackScanAnswer({ kind: "messageScan", chains: [{ workflowId: "W", scan }] });
    const [chain] = answer.kind === "messageScan" ? answer.chains : [];
    return chain?.scan.kind === "receivers" ? chain.scan.receivers.length : assert.fail(answer.kind);
  };
  assert.equal(scanned(), 1);
  const program = kernelPort.decodeProgram(run.args().program);
  const state = kernelPort.decodeState(program, JSON.parse((run.temporal.peek("W", "state", 0) as { readonly text: string }).text) as JsonValue);
  const found = populationPort.messageReceivers(program, state, populationPort.publication(command));
  assert.ok(found.kind === "receivers" && found.receivers.length === 1);
  const [target, channel] = found.receivers[0]!;
  const delivery = { deliveryId: "m#1", delivery: populationPort.messageDelivery(command, target, channel) };
  await run.command(completing("B"));
  assert.deepEqual((await run.update<Told<ReachOutcome>>("populationDeliver", delivery)).answered, { outcome: { kind: "skipped" }, handOver: null });
  assert.equal(scanned(), 0);
});

// The ingress repeats a delivery whose answer it never received, and goes on with the Signals that the answer names.
for (const population of [{ population: "P", deploymentId: 1 }, null]) {
  test(`a delivery sent again to a later Run is answered as at first, with the Signal it threw, in ${population === null ? "no" : "a"} population`, async () => {
    const program = await wireProgram("message", ["M"], `<bpmn:intermediateCatchEvent id="Catch"><bpmn:messageEventDefinition id="CatchD" messageRef="M"/></bpmn:intermediateCatchEvent>
      <bpmn:intermediateThrowEvent id="Throw"><bpmn:signalEventDefinition id="ThrowD" signalRef="Z"/></bpmn:intermediateThrowEvent>${user("B")}${flows(["Start", "Catch"], ["Catch", "Throw"], ["Throw", "B"], ["B", "End"])}`, "Z");
    const run = await open({ ...startOf(program), population } as RunProcessArgs);
    const { command } = populationPort.decodeCommand("publish", { kind: "publish", commandId: "m", address: { name: "M" }, criteria: [], variables: [], mode: "any" });
    const decoded = kernelPort.decodeProgram(program);
    const state = kernelPort.decodeState(decoded, JSON.parse((run.temporal.peek("W", "state", 0) as { readonly text: string }).text) as JsonValue);
    const found = populationPort.messageReceivers(decoded, state, populationPort.publication(command));
    assert.ok(found.kind === "receivers" && found.receivers.length === 1);
    const [target, channel] = found.receivers[0]!;
    const delivery = { deliveryId: "m#1", performing: null, delivery: populationPort.messageDelivery(command, target, channel) };
    const deliver = async () => ((await run.update<Told<ReachOutcome>>("populationDeliver", delivery)).answered as Told<ReachOutcome>).outcome;
    const first = await deliver();
    assert.ok(first.kind === "committed" && first.intents.length === 1, JSON.stringify(first));
    const step = populationPort.populationReach(decoded, state, delivery.delivery, 1);
    assert.ok(step.kind === "committed");
    const judged = (origin: Parameters<typeof judgeCommitted>[3]) => {
      const candidate = judgeCommitted({ port: kernelPort, populationPort, program: decoded, programBytes: 1, config: { scheduling: Scheduling.External, historyEventBudget: null }, population },
        openLog(initialCursor), noCarry, origin, "m#1", step.state, kernelPort.hostView(decoded, step.state));
      return candidate.committed ? { answer: candidate.answer, start: candidate.carry.startOutcome, deliveries: candidate.carry.deliveries } : assert.fail(candidate.code);
    };
    assert.deepEqual(judged({ kind: InputOrigin.PopulationStart }), { answer: first, start: first, deliveries: [] });
    assert.deepEqual(judged({ kind: InputOrigin.Delivery, deliveryId: "m#1" }), { answer: first, start: null, deliveries: [["m#1", first]] });
    run.ingress.suggests = true;
    await run.update("settle");
    assert.equal(run.runs(), 2);
    assert.deepEqual(run.args().carry.deliveries, [["m#1", first]]);
    assert.deepEqual(await deliver(), first);
  });
}

test("a halt's texts share the room there is: what one leaves the other takes, and a cut one says so", () => {
  const frame = { port: kernelPort, program: null as never, programBytes: 1_000, population: { population: "P", deploymentId: 1 },
    config: { scheduling: "external", historyEventBudget: null } } as unknown as Parameters<typeof successorCarry>[0];
  const cursor = { revision: 1, sourceTypes: [] };
  const carry = { registeredAddresses: [], deliveries: [], emits: [], startOutcome: null };
  const holds = { issued: 0, keys: "00000000", open: [], line: [] };
  /** The halt a successor carries beside the largest state an admission takes. */
  const carried = (commandId: string, code: string) => {
    const others = continuationBytes(frame, 0, cursor, { ...carry, inputs: [] }, canonicalBytes(holds));
    const stateBytes = chainCapacity.continuationBytes - inputLedgerReserveBytes - haltReserveBytes - others;
    const { halt } = successorCarry(frame, stateBytes, cursor, carry, holds, { commandId, outcome: "rejected", code }, []);
    // The admission counted the `null` in the halt's place as well.
    const unused = haltReserveBytes + canonicalBytes(null) - canonicalBytes(halt);
    assert.ok(halt !== null && unused >= 0, `${String(-unused)} bytes too many`);
    return { ...halt, unused };
  };
  const long = "x".repeat(8_000);
  const cut = /^x+… \[cut\]$/u;
  const longName = carried(long, "refused");
  assert.deepEqual([longName.code, longName.unused], ["refused", 0]);
  assert.match(longName.commandId, cut);
  const longCode = carried("complete-B", long);
  assert.deepEqual([longCode.commandId, longCode.unused], ["complete-B", 0]);
  assert.match(longCode.code, cut);
  const both = carried(long, long);
  assert.equal(both.unused, 0);
  assert.match(both.commandId, cut);
  assert.match(both.code, cut);
  assert.ok(Math.abs(both.commandId.length - both.code.length) <= 1, "each has half");
  const whole = carried("x".repeat(2_000), "y".repeat(2_000));
  assert.deepEqual([whole.commandId.length, whole.code.length], [2_000, 2_000], "what fits is not cut");
});

test("the largest carry an admission allows, with the longest halt, failed deliveries and a full input ledger, stays within 448 KiB", async () => {
  const steps = ["Start", "B", "Throw", "Fill0", "Fill1", "Fill2", "Fill3", "Fill4", "Held", "Script", "End"];
  const modelOf = (padding: number): Promise<JsonValue> => wireProgram("message", ["M"], [
    ...["B", "Fill0", "Fill1", "Fill2", "Fill3", "Fill4", "Held"].map(user),
    `<bpmn:intermediateThrowEvent id="Throw"><bpmn:signalEventDefinition id="ThrowD" signalRef="Z"/></bpmn:intermediateThrowEvent>`,
    `<bpmn:boundaryEvent id="Told" attachedToRef="Held"><bpmn:messageEventDefinition id="ToldD" messageRef="M"/></bpmn:boundaryEvent><bpmn:endEvent id="ToldE"/>`,
    `<bpmn:scriptTask id="Script" scriptFormat="javascript"><bpmn:script>${"p".repeat(1 + padding)}</bpmn:script></bpmn:scriptTask>`,
    flows(...steps.slice(1).map((id, index) => [steps[index]!, id] as const), ["Told", "ToldE"])].join(""), "Z");
  const program = await modelOf(chainCapacity.programBytes - canonicalBytes(await modelOf(0)));
  assert.equal(canonicalBytes(program), chainCapacity.programBytes);
  const seed = await open(startOf(program));
  seed.ingress.suggests = true;
  await seed.update("settle");
  const inputs = Array.from({ length: 1_024 }, (_, index) => [`${inputIdPrefix}${String(index).padStart(64, "0")}`, Number.MAX_SAFE_INTEGER] as const);
  const begun = { ...seed.args(), carry: { ...seed.args().carry, inputs } } as RunProcessArgs;
  const last = (characters: number): JsonValue => completing("Fill4", [{ name: "last", value: pad(padLengths(characters), "last") }]);
  /** The chain with every input before the last one committed. */
  const filled = async () => {
    const run = await open(begun);
    assert.equal(outcome(await run.command(completing("B"))), "committed");
    for (const index of [0, 1, 2, 3]) {
      assert.equal(outcome(await run.command(completing(`Fill${String(index)}`,
        [...sizingVariables(["a", "b", "c"].map((name) => `${name}${String(index)}`), 15_000), ...sizingVariables([`d${String(index)}`], 12_000)]))), "committed");
    }
    return run;
  };
  type Filled = Awaited<ReturnType<typeof filled>>;
  /** Commits `last`, whose new wait the registry refuses with `refusal`, which halts the chain, and tells it to continue as new. */
  const rolled = async (run: Filled, characters: number, refusal: string): Promise<Continued> => {
    run.ingress.refuses = refusal;
    assert.equal(outcome(await run.command(last(characters))), "committed");
    assert.equal(run.snapshot().halt?.code, refusal);
    run.ingress.suggests = true;
    await run.handBack();
    assert.equal(run.runs(), 2);
    return run.args();
  };
  const measured = await filled();
  const before = await rolled(measured, 200, "refused");
  // Admission counts the addresses the instance would register, which the halted one withdrew.
  const judged = canonicalBytes({ ...before, halt: null, holds: { issued: Number.MAX_SAFE_INTEGER, keys: "00000000", open: [], line: [] },
    carry: { ...before.carry, registeredAddresses: distinctAddresses(measured.snapshot().view?.addresses ?? []), inputs: [] } });
  const fits = 200 + chainCapacity.continuationBytes - inputLedgerReserveBytes - haltReserveBytes - judged;

  const widest = await filled();
  // A delivery that commits nothing leaves an answer nobody judged: 40 of them are 40 KB, and refuse no later input.
  const oversized = "o".repeat(chainCapacity.stimulusBytes);
  const delivered = Array.from({ length: 40 }, (_, index) => `${String(index)}#`.padEnd(1_000, "d"));
  for (const deliveryId of delivered) {
    assert.equal(((await widest.update<Told<ReachOutcome>>("populationDeliver", { deliveryId, delivery: oversized })).answered as Told<ReachOutcome>).outcome.kind, "failed");
  }
  assert.deepEqual((await widest.command(last(fits + 1))).answered, { outcome: "rejected", code: "host.capacity.continuation", revision: null });
  // A control character takes six bytes in JSON, so these are 96 KiB of the argument.
  const after = await rolled(widest, fits, "\u0001".repeat(16_384));
  const size = canonicalBytes(after);
  assert.ok(size <= chainCapacity.continuationBytes, `${String(size)} bytes`);
  assert.ok(size > chainCapacity.continuationBytes - 1_024, `${String(size)} bytes use the room there is`);
  assert.deepEqual(after.carry.emits, before.carry.emits, "the Signals it owes, whole");
  assert.ok(after.carry.inputs.length >= inputLedgerReserve, "the newest inputs");
  assert.match(after.halt?.code ?? "", /^\u0001{600,}… \[cut\]$/u, "as much of the halt as its reserve holds");
  assert.equal(after.halt?.commandId, "host:population");
});
