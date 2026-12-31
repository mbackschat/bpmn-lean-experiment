/**
 * The registration barrier (`workflow-host.ts`, `answeredOnce`): a caller's input is answered only once the registry
 * acknowledged exactly the addresses then due, no registration is outstanding and the ingress answered every hand-off. While one is, the registry holds the
 * value before it or its own, whatever the chain's state has become, so a population command sent after the answer could
 * miss a wait the caller saw open. The population's own Updates wait for none of it: they hand the registration over
 * (`Told`), and the ingress makes it before it goes on. The compiled Workflow runs on the real kernel over the stand-in for Temporal
 * (`temporal-stand-in.ts`), its registrations go to a real registry shard, and each test decides when a registration is
 * applied and when its answer arrives. What a test sends between two calls of `settle` is one activation.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { Context } from "@temporalio/activity";
import { ActivityFailure, ApplicationFailure } from "@temporalio/workflow";

import type { JsonValue } from "../src/port.ts";
import type { ProcessResult, RunProcessArgs } from "../src/protocol.ts";
import { boundarySequence, boundarySequenceThrowing, returning, type Tasks } from "./fixtures/boundary-sequence.ts";
import { receiver } from "./fixtures/closed-receiver.ts";
import { TemporalStandIn } from "./temporal-stand-in.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { createRunProcess } = await load("workflow-host") as typeof import("../src/workflow-host.ts");
const { kernelPort } = await load("kernel-port") as typeof import("../src/kernel-port.ts");
const { populationPort } = await load("population-port") as typeof import("../src/population-port.ts");
const registry = await load("population-registry") as typeof import("../src/population-registry.ts");
const { inputUpdateId, keyedLookup, keyedRegistration } = await load("population-address") as typeof import("../src/population-address.ts");
const { expandStrings } = await load("wire-codec") as typeof import("../src/wire-codec.ts");
const { populationCapacity } = await load("population") as typeof import("../src/population.ts");
const { registrationCapacityCode } = await load("population-registration") as typeof import("../src/population-registration.ts");

const sequence = (...tasks: Tasks): Promise<JsonValue> => boundarySequence("message", true, ...tasks);
const workflowId = "W";
/** The registry shard the chain registers in, and what becomes of a registration there. */
function shard() {
  let state = registry.emptyShard;
  return {
    /** Applies the registration and returns the shard's verdict; `keyRoom` 0 refuses an addition. */
    apply: ({ request }: OpenActivity, keyRoom: number = populationCapacity.addressKeys): import("../src/population-registry.ts").RegistrationVerdict => {
      const { registration } = request as import("../src/population-contract.ts").RegistrationRequest;
      const keyed = keyedRegistration({ ...registration, addresses: expandStrings(registration.addresses) as unknown as import("../src/population-registry.ts").WaitAddress[] });
      const [next, { verdict }] = registry.shardRegister({ population: "P", shard: 0 }, state, keyed, true, registrationCapacityCode, keyRoom);
      state = next;
      return verdict;
    },
    /** Applies what the answer to a population Update handed over, as the ingress does with it. */
    collect({ answered }: { readonly answered: unknown }): void {
      const { handOver } = answered as Answered;
      assert.ok(handOver !== null);
      this.apply({ request: handOver } as OpenActivity);
    },
    /** Which Messages of `names` a lookup finds the chain by. */
    finds: (...names: readonly string[]): readonly string[] => names.filter((name) =>
      registry.shardLookupAll(state, keyedLookup({ kind: "message", name: null, channel: { kind: "directMessage", messageId: name }, deployments: null })).includes(workflowId)),
  };
}

const startOf = (program: JsonValue): RunProcessArgs => ({
  kind: "start", program, config: { scheduling: "external", historyEventBudget: null },
  population: { population: "P", deploymentId: 1 }, start: { kind: "start", commandId: "start", instanceId: "I", at: 1, variables: [] },
} as RunProcessArgs);

/** An Activity the chain scheduled and the test has not answered yet. */
interface OpenActivity {
  readonly name: string;
  readonly request: unknown;
  /** How long Temporal waits for an attempt of it before it makes the next. */
  readonly attemptMs: number;
  readonly answer: (result: unknown) => void;
  readonly fail: (error: Error) => void;
}

/** The chain started with `args`, whose Activities the test answers. */
function hold(args: RunProcessArgs) {
  const activities: OpenActivity[] = [];
  const asked = (name: string) => (request: never): Promise<unknown> => new Promise((resolve, reject) => {
    const closing = <T>(settle: (value: T) => void) => (value: T): void => {
      activities.splice(activities.indexOf(open), 1);
      settle(value);
    };
    const open: OpenActivity = { name, request, attemptMs: Context.current().info.startToCloseTimeoutMs, answer: closing(resolve), fail: closing(reject) };
    activities.push(open);
  });
  const temporal = new TemporalStandIn({
    workflows: { runProcess: createRunProcess(kernelPort, populationPort) },
    activities: { registerPopulation: asked("registerPopulation"), offerEmit: asked("offerEmit") },
  });
  const run = temporal.begin("runProcess", { workflowId, args: [args] }, null);
  const chain = temporal.client().workflow.getHandle(workflowId);
  const sending = (name: string, given: readonly unknown[], updateId?: string): { answered: unknown } => {
    const sent: { answered: unknown } = { answered: null };
    const settled = (value: unknown): void => { sent.answered = value; };
    void temporal.as(name, () => chain.executeUpdate(name, { args: given as [unknown], ...updateId === undefined ? {} : { updateId } })).then(settled, settled);
    return sent;
  };
  return {
    run, temporal, activities,
    /** Everything that needs no time: a chain whose hand-off is deferred offers it again whenever some passed. */
    settle: async (): Promise<void> => { await temporal.settle(undefined, { patient: false }); },
    /** How the first Run closed, `null` while it runs or once it continued as new. */
    ended: () => run.closed === null ? null : "error" in run.closed ? run.closed.error : run.closed.value as ProcessResult,
    /** The argument the next Run started with, `null` before there is one. */
    continued: () => temporal.run(workflowId) === run ? null : temporal.run(workflowId)!.args as RunProcessArgs,
    signal: (name: string, given: unknown): void => { void temporal.as("the ingress", () => temporal.client().workflow.getHandle(workflowId).signal(name, given)); },
    /** Sends an Update; `answered` holds its answer, or the error it ended with. */
    update: (name: string, ...given: unknown[]): { answered: unknown } => sending(name, given),
    /** Sends a command under the name of its content, as the engine API does. */
    named: (stimulus: JsonValue): { answered: unknown } => sending("command", [stimulus], inputUpdateId("command", stimulus)),
  };
}
const completing = (elementId: string, at = 1): JsonValue => ({ kind: "command", commandId: `complete-${elementId}`, at,
  occurrence: { processInstanceId: "I", elementId, activation: 1 }, action: { kind: "completeUserTask", values: [] } });
const outcome = (sent: { readonly answered: unknown }): string | null => (sent.answered as { readonly outcome: string } | null)?.outcome ?? null;
const only = (run: ReturnType<typeof hold>): OpenActivity => {
  assert.deepEqual(run.activities.map(({ name }) => name), ["registerPopulation"], "one registration is outstanding");
  return run.activities[0]!;
};

/** A Run whose start registered the first task's addresses. */
async function registered(program: JsonValue) {
  const run = hold(startOf(program));
  const held = shard();
  await run.settle();
  only(run).answer(held.apply(only(run)));
  await run.settle();
  return { run, held };
}

test("an input that makes the last acknowledged addresses due again waits for the registration under way and for its own", async () => {
  const { run, held } = await registered(await sequence(["H1", ["M"]], ["U", []], ["H2", ["M"]]));
  const leaving = run.update("command", completing("H1"));
  await run.settle();
  const removal = only(run);
  assert.equal(held.apply(removal).kind, "current", "the shard applied the removal, and its answer is on its way, or retried");
  const returning = run.update("command", completing("U"));
  await run.settle();
  assert.deepEqual([held.finds("M"), outcome(leaving), outcome(returning)], [[], null, null], "no caller is answered while no lookup finds H2's wait");
  removal.answer({ kind: "current" });
  await run.settle();
  assert.deepEqual([outcome(leaving), outcome(returning)], [null, null], "nor before the registry acknowledged what is due now");
  only(run).answer(held.apply(only(run)));
  await run.settle();
  assert.deepEqual([held.finds("M"), outcome(leaving), outcome(returning)], [["M"], "committed", "committed"]);
  assert.equal(run.activities.length, 0);
});

test("a start's caller waits for the start's registration under way, though a later input leaves no address due", async () => {
  const run = hold(startOf(await sequence(["H1", ["M"]], ["U", []])));
  const held = shard();
  const settle = run.update("settle");
  await run.settle();
  const first = only(run);
  held.apply(first);
  const leaving = run.update("command", completing("H1"));
  await run.settle();
  assert.deepEqual([held.finds("M"), settle.answered, leaving.answered], [["M"], null, null], "the registry holds an address no longer due");
  first.answer({ kind: "current" });
  await run.settle();
  only(run).answer(held.apply(only(run)));
  await run.settle();
  assert.deepEqual([held.finds("M"), typeof settle.answered, outcome(leaving)], [[], "number", "committed"]);
});

test("a cancellation that comes before its start is confirmed ends the instance, and both callers are told of their commits once nothing is registered", async () => {
  const run = hold(startOf(await sequence(["H1", ["M"]])));
  const held = shard();
  const settle = run.update("settle");
  await run.settle();
  const first = only(run);
  const cancelled = run.named({ kind: "cancelInstance", commandId: "cancel", at: 1, processInstanceId: "I", externallyTerminated: true });
  await run.settle();
  assert.deepEqual([settle.answered, cancelled.answered], [null, null]);
  first.answer(held.apply(first, 0));
  await run.settle();
  assert.deepEqual([held.finds("M"), typeof settle.answered, outcome(cancelled)], [[], "number", "committed"]);
  assert.deepEqual(run.ended(), { kind: "ended", status: "cancelled", revision: (cancelled.answered as { readonly revision: number }).revision },
    "a refusal that comes after the end halts nothing");
});

test("the input that ends the instance is answered once the registry holds the chain no more", async () => {
  const { run, held } = await registered(await sequence(["H1", ["M"]]));
  const ending = run.update("command", completing("H1"));
  await run.settle();
  assert.deepEqual([held.finds("M"), outcome(ending), run.ended()], [["M"], null, null]);
  only(run).answer(held.apply(only(run)));
  await run.settle();
  assert.deepEqual([held.finds("M"), outcome(ending), (run.ended() as { kind: string }).kind], [[], "committed", "ended"]);
});

test("a refused registration halts the chain and withdraws the addresses registered before it, before its caller is answered", async () => {
  const { run, held } = await registered(await sequence(["H1", ["M"]], ["H2", ["M", "N"]]));
  const moving = run.update("command", completing("H1"));
  await run.settle();
  const refused = held.apply(only(run), 0);
  assert.deepEqual(refused, { kind: "refused", code: registry.addressKeyCapacityCode });
  only(run).answer(refused);
  await run.settle();
  assert.deepEqual([held.finds("M", "N"), outcome(moving)], [["M"], null], "the shard keeps the registration the refused one would have replaced");
  only(run).answer(held.apply(only(run)));
  await run.settle();
  assert.deepEqual([held.finds("M", "N"), outcome(moving)], [[], "committed"]);
  assert.deepEqual((run.ended() as { halt: unknown }).halt, { commandId: "host:population", outcome: "unsupported", code: registry.addressKeyCapacityCode });
});

// A new instance under the identity of an earlier one that ended outside the engine, whose entry stands at a later revision: the shard
// keeps that entry, and no command would find the new one's wait.
test("an instance whose waits the registry does not take for an entry another left halts, and one that keeps no wait goes on", async () => {
  const code = registry.registrationSupersededCode;
  const { run } = await registered(await sequence(["H1", ["M"]], ["H2", ["N"]]));
  const moving = run.update("command", completing("H1"));
  await run.settle();
  only(run).answer({ kind: "superseded" });
  await run.settle();
  // Its withdrawal is as old.
  only(run).answer({ kind: "superseded" });
  await run.settle();
  assert.equal(outcome(moving), "committed");
  assert.deepEqual((run.ended() as { halt: unknown } | null)?.halt, { commandId: "host:population", outcome: "unsupported", code });

  const leaving = await registered(await sequence(["H", ["M"]], ["U", []]));
  const left = leaving.run.update("command", completing("H"));
  await leaving.run.settle();
  only(leaving.run).answer({ kind: "superseded" });
  await leaving.run.settle();
  assert.deepEqual([outcome(left), leaving.run.ended()], ["committed", null], "it has nothing a command could miss");
  const last = leaving.run.update("command", completing("U"));
  await leaving.run.settle();
  assert.deepEqual([outcome(last), (leaving.run.ended() as { kind: string } | null)?.kind], ["committed", "ended"]);
});

test("a registration that fails for good fails the Run, and no caller is told that its input is registered", async () => {
  const { run } = await registered(await sequence(["H1", ["M"]], ["U", []], ["H2", ["M"]]));
  const sent = [run.update("command", completing("H1"))];
  await run.settle();
  sent.push(run.update("command", completing("U")));
  await run.settle();
  // The SDK fails the Run on an Activity's failure, where a plain error would only fail its Workflow Task, to be retried.
  const refused = ApplicationFailure.nonRetryable("the service refused the request as invalid");
  only(run).fail(refused);
  await run.settle();
  const failure = run.ended();
  assert.ok(failure instanceof ActivityFailure);
  assert.deepEqual([failure.cause, ...sent.map(outcome)], [refused, null, null]);
});

/** The delivery of the Message `name` to the one wait of `run`'s instance for it. */
function messageTo(run: ReturnType<typeof hold>, program: JsonValue, name: string): JsonValue {
  const decoded = kernelPort.decodeProgram(program);
  const { text } = run.temporal.peek(workflowId, "state", 0) as { readonly text: string };
  const { command } = populationPort.decodeCommand("publish", { kind: "publish", commandId: name, address: { name }, criteria: [], variables: [], mode: "any" });
  const found = populationPort.messageReceivers(decoded, kernelPort.decodeState(decoded, JSON.parse(text) as JsonValue), populationPort.publication(command));
  assert.ok(found.kind === "receivers" && found.receivers.length === 1);
  return { reach: `reach of ${name}`, deliveryId: `${name}#1`, delivery: populationPort.messageDelivery(command, ...found.receivers[0]!) } as JsonValue;
}
type Answered = import("../src/population-contract.ts").Told<{ readonly kind: string }>;
/** Each answer's outcome and how many addresses it hands over, `null` where it hands no registration over. */
const handsOver = ({ answered }: { readonly answered: unknown }): unknown => {
  const told = answered as Answered | null;
  return told === null ? null : [told.outcome.kind, told.handOver === null ? null : (expandStrings(told.handOver.registration.addresses) as readonly unknown[]).length];
};

test("a delivery is answered in the Workflow Task that commits it, whatever registration is under way, and a caller is not", async () => {
  const { run, held } = await registered(receiver);
  const first = run.update("populationDeliver", messageTo(run, receiver, "N"));
  await run.settle();
  assert.deepEqual(handsOver(first), ["committed", 1]);
  const underWay = only(run);
  const settle = run.update("settle");
  const second = run.update("populationDeliver", messageTo(run, receiver, "Q"));
  await run.settle();
  assert.deepEqual([handsOver(second), settle.answered], [["committed", 0], null]);
  assert.equal(only(run), underWay, "one registration is made at a time");
  underWay.answer(held.apply(underWay));
  await run.settle();
  assert.deepEqual([held.finds("Q"), settle.answered], [["Q"], null], "the registry holds an address no longer due");
  const last = only(run);
  assert.deepEqual([underWay, last].map(({ request }) => (request as import("../src/population-contract.ts").RegistrationRequest).reach), ["reach of N", "reach of Q"]);
  last.answer(held.apply(last));
  await run.settle();
  assert.deepEqual([held.finds("Q"), typeof settle.answered], [[], "number"]);
});

test("a delivery to a Run told to end is answered in the Workflow Task that commits it, and the Run ends once it registered", async () => {
  const { run, held } = await registered(receiver);
  run.run.info.continueAsNewSuggested = true;
  const delivery = messageTo(run, receiver, "N");
  const answered = run.update("populationDeliver", delivery);
  await run.settle();
  assert.deepEqual([handsOver(answered), run.continued()], [["committed", 1], null]);
  only(run).answer(held.apply(only(run)));
  await run.settle();
  assert.equal(run.continued()?.kind, "continue");
  const again = run.update("populationDeliver", delivery);
  await run.settle();
  assert.deepEqual([handsOver(again), run.activities.length], [["committed", null], 0], "the next Run owes nothing");
});

/** The chain of `returning`, whose task `Before` a caller completes: its Activities under way are that step's. */
async function atU() {
  const program = await returning();
  const [run, held] = [hold(startOf(program)), shard()];
  await run.settle();
  const before = run.update("command", completing("Before"));
  await run.settle();
  return { program, run, held, before };
}

test("waits that a caller's input brings back as they stood are registered again once an answer handed others over", async () => {
  const { program, run, held, before } = await atU();
  only(run).answer(held.apply(only(run)));
  await run.settle();
  assert.deepEqual([run.activities.map(({ name }) => name), held.finds("M")], [["offerEmit"], ["M"]]);
  const delivered = run.update("populationDeliver", messageTo(run, program, "M"));
  await run.settle();
  assert.deepEqual(handsOver(delivered), ["committed", 0], "V holds no wait");
  const back = run.update("command", completing("V", Date.now()));
  await run.settle();
  held.collect(delivered);
  assert.deepEqual(held.finds("M"), []);
  run.activities[0]!.answer({ kind: "accepted" });
  await run.settle();
  assert.deepEqual([outcome(before), outcome(back)], [null, null], "the registry holds what the answer handed over");
  only(run).answer(held.apply(only(run)));
  await run.settle();
  assert.deepEqual([outcome(before), outcome(back), held.finds("M")], ["committed", "committed", ["M"]]);
});

test("the answer to a registration under way does not stand for the waits an answer handed over since", async () => {
  const { program, run, held, before } = await atU();
  const first = only(run);
  const delivered = run.update("populationDeliver", messageTo(run, program, "M"));
  const back = run.update("command", completing("V", Date.now()));
  await run.settle();
  assert.deepEqual(handsOver(delivered), ["committed", 0]);
  const verdict = held.apply(first);
  held.collect(delivered);
  first.answer(verdict);
  await run.settle();
  assert.equal(outcome(back), null);
  only(run).answer(held.apply(only(run)));
  await run.settle();
  run.activities[0]!.answer({ kind: "accepted" });
  await run.settle();
  assert.deepEqual([outcome(before), outcome(back), held.finds("M")], ["committed", "committed", ["M"]]);
});

test("an attempt to register or to offer a Signal is given up after a minute", async () => {
  const start = startOf(await boundarySequenceThrowing("S", ["H1", ["M"]], ["H2", ["M"]]));
  const run = hold(start);
  const held = shard();
  await run.settle();
  run.update("command", completing("H1"));
  const seen = new Set<string>();
  for (let left = 5; run.activities.length > 0 && left > 0; left -= 1) {
    const activity = run.activities[0]!;
    seen.add(`${activity.name} ${String(activity.attemptMs)}`);
    activity.answer(activity.name === "offerEmit" ? "taken" : held.apply(activity));
    await run.settle();
  }
  assert.deepEqual([...seen].sort(), ["offerEmit 60000", "registerPopulation 60000"]);
});

test("a Run continues as new only with a registration the registry acknowledged, which its successor takes as held", async () => {
  const { run, held } = await registered(await sequence(["H1", ["M"]], ["U", []], ["H2", ["M"]], ["H3", ["N"]]));
  run.run.info.continueAsNewSuggested = true;
  const leaving = run.update("command", completing("H1"));
  await run.settle();
  const removal = only(run);
  held.apply(removal);
  const returning = run.update("command", completing("U"));
  await run.settle();
  assert.deepEqual([run.continued(), outcome(leaving), outcome(returning)], [null, null, null], "the drain waits for the registration under way");
  removal.answer({ kind: "current" });
  await run.settle();
  assert.equal(run.continued(), null, "and for the one due after it");
  only(run).answer(held.apply(only(run)));
  await run.settle();
  assert.deepEqual([held.finds("M"), outcome(leaving), outcome(returning)], [["M"], "committed", "committed"]);
  const next = run.continued();
  assert.ok(next?.kind === "continue");
  assert.deepEqual(next.carry.registeredAddresses, [{ message: { channel: { kind: "directMessage", messageId: "M" }, name: "M" } }]);
  assert.equal(run.activities.length, 0, "the successor registers nothing again");
  const onward = run.update("command", completing("H2"));
  await run.settle();
  assert.equal(outcome(onward), null);
  only(run).answer(held.apply(only(run)));
  await run.settle();
  assert.deepEqual([held.finds("M", "N"), outcome(onward)], [["N"], "committed"]);
});

/** A Run whose first task's completion threw a Signal that is on offer to the ingress, and the callers waiting on it. */
async function offering() {
  const run = hold(startOf(await boundarySequenceThrowing("Z", ["B", []], ["H1", []], ["H2", ["M"]])));
  const held = shard();
  await run.settle();
  const thrower = run.update("command", completing("B"));
  await run.settle();
  const settle = run.update("settle");
  await run.settle();
  assert.deepEqual([run.activities.map(({ name }) => name), outcome(thrower), settle.answered], [["offerEmit"], null, null]);
  /** Registers the wait the second input opened; only then is anyone answered. */
  const answersOnlyOnceRegistered = async (opening: { readonly answered: unknown }): Promise<void> => {
    assert.deepEqual([held.finds("M"), outcome(thrower), settle.answered, outcome(opening)], [[], null, null, null],
      "no caller is answered while the registry lacks H2's wait");
    only(run).answer(held.apply(only(run)));
    await run.settle();
    assert.deepEqual([held.finds("M"), outcome(thrower), outcome(opening)], [["M"], "committed", "committed"]);
    assert.equal(settle.answered, (opening.answered as { readonly revision: number }).revision, "a settle's revision is the registered one");
  };
  return { run, answersOnlyOnceRegistered };
}

test("callers waiting for a hand-off's answer wait for the registration of a wait opened meanwhile too", async () => {
  const { run, answersOnlyOnceRegistered } = await offering();
  const opening = run.update("command", completing("H1"));
  await run.settle();
  run.activities[0]!.answer({ kind: "accepted" });
  await run.settle();
  await answersOnlyOnceRegistered(opening);
});

test("callers woken by one job of an activation wait on when its next job opens a wait", async () => {
  const { run, answersOnlyOnceRegistered } = await offering();
  // The ingress settles the hand-off before the offer's own answer arrives: nothing is owed until the next job commits.
  const offer = run.activities[0]!;
  run.signal("emitSettled", (offer.request as import("../src/population-contract.ts").EmitRequest).reference.revision);
  const opening = run.update("command", completing("H1"));
  await run.settle();
  offer.answer({ kind: "accepted" });
  await run.settle();
  await answersOnlyOnceRegistered(opening);
});

test("the first offer of Signals in the Run that threw them holds them, and no later offer or Run repeats them", async () => {
  const run = hold(startOf(await boundarySequenceThrowing("Z", ["B", []], ["U", []], ["H1", []], ["H2", ["M"]])));
  await run.settle();
  run.named(completing("B"));
  await run.settle();
  const offer = () => {
    const [activity] = run.activities;
    assert.equal(activity?.name, "offerEmit");
    return activity.request as import("../src/population-contract.ts").EmitRequest;
  };
  const first = offer();
  assert.equal(first.told?.intents.length, first.reference.count);
  run.activities[0]!.answer({ kind: "deferred", run: "X" });
  await run.settle();
  run.update("emitWake", { run: "X", revisions: [first.reference.revision] });
  await run.settle();
  assert.deepEqual([offer().reference, offer().told], [first.reference, null], "offered again");
  run.run.info.continueAsNewSuggested = true;
  run.activities[0]!.answer({ kind: "deferred", run: "Y" });
  await run.settle();
  assert.equal(run.continued()?.kind, "continue");
  assert.deepEqual([offer().reference, offer().told], [first.reference, null], "the next Run was handed them");
});

test("an input sent again to the next Run waits like the first, and is answered so though the chain halted", async () => {
  const run = hold(startOf(await boundarySequenceThrowing("Z", ["B", []], ["U", []], ["H1", []], ["H2", ["M"]])));
  await run.settle();
  run.run.info.continueAsNewSuggested = true;
  const first = [run.named(completing("B"))];
  await run.settle();
  first.push(run.named(completing("U")));
  await run.settle();
  run.activities[0]!.answer({ kind: "deferred", run: "X" });
  await run.settle();
  assert.deepEqual(first.map(outcome), ["committed", "committed"]);
  assert.equal(run.continued()?.kind, "continue");
  const offered = run.activities[0]!;
  assert.equal(offered.name, "offerEmit", "the next Run offers the deferred Signals again");
  const repeat = run.named(completing("B"));
  await run.settle();
  assert.equal(repeat.answered, null, "a population command sent after the answer would overtake them");
  offered.answer({ kind: "deferred", run: "X" });
  await run.settle();
  assert.deepEqual(repeat.answered, first[0]!.answered);

  const opening = run.named(completing("H1"));
  await run.settle();
  only(run).answer({ kind: "refused", code: "host.population.refused" });
  await run.settle();
  assert.equal(outcome(opening), "committed");
  const [again, other] = [run.named(completing("U")), run.named(completing("H2"))];
  await run.settle();
  assert.deepEqual(again.answered, first[1]!.answered);
  assert.match(String((other.answered as Error).cause), /workflow-closed/u, "any other input is refused");
});
