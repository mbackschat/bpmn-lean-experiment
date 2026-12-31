/**
 * A held step in the Workflow (`held-steps.ts`): an arrival that cannot commit rests under a number while its instance goes
 * on, a release uses its permission in the turn that takes it, and neither a drain, a lagging clock, an outstanding
 * registration nor a Run without a first task makes the released work run twice or wait again.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { HandlerRequest } from "../src/handler-contract.ts";
import type { CommandResult, HeldStep, HoldRelease, HostConfig, HostSnapshot } from "../src/host-contract.ts";
import type { EffectResult, JsonValue } from "../src/port.ts";
import { wireProgram } from "./fixtures/boundary-sequence.ts";
import { failingJob, flows, model, readyPresent, retryBeside, service, timer, user } from "./fixtures/service-tasks.ts";
import { TemporalStandIn, inOrder } from "./temporal-stand-in.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { createRunProcess } = await load("workflow-host") as typeof import("../src/workflow-host.ts");
const { createHostActivities } = await load("activities") as typeof import("../src/activities.ts");
const { kernelPort } = await load("kernel-port") as typeof import("../src/kernel-port.ts");
const { populationPort } = await load("population-port") as typeof import("../src/population-port.ts");
const { hostWork } = await load("host-machine") as typeof import("../src/host-machine.ts");
const { ProcessClient } = await load("client") as typeof import("../src/client.ts");

const minute = 60_000;
const hour = 60 * minute;
const success = { kind: "success", outputs: [] } as unknown as EffectResult;
const technicalFailure = { kind: "technicalFailure" } as unknown as EffectResult;
const unreadable = { kind: "success", outputs: "no list" } as unknown as EffectResult;

type Sent<A> = { answer: A | null };

/** The code a validator refused an Update with. */
const refusalOf = (error: unknown): string => String((error as { readonly cause?: { readonly message?: string } }).cause?.message ?? error);

async function chain(program: JsonValue, slow: (nth: number) => EffectResult | Promise<EffectResult>,
  registerPopulation: (() => Promise<{ readonly kind: "current" }>) | null = null) {
  const held = { behind: 0, rolls: false, first: null as RegExp | null };
  const calls: { readonly key: string; readonly at: number }[] = [];
  const temporal: TemporalStandIn = new TemporalStandIn({
    workflows: { runProcess: createRunProcess(kernelPort, populationPort) },
    activities: { ...createHostActivities({ scriptTimeoutMs: 1_000, handlerTimeoutMs: 24 * 60 * minute, effects: (request: HandlerRequest, { idempotencyKey }) => {
      if (request.occurrence.elementId === "Quick") return Promise.resolve(success);
      calls.push({ key: idempotencyKey, at: temporal.now });
      return Promise.resolve(slow(calls.length));
    } }), ...(registerPopulation === null ? {} : { registerPopulation }) },
    scheduler: { ...inOrder, suggests: () => held.rolls, pick: (open) => {
      const { first } = held;
      const preferred = first === null ? -1 : open.findIndex(({ label }) => first.test(label));
      return preferred < 0 ? inOrder.pick(open) : preferred;
    } },
    clock: () => temporal.now - held.behind,
  });
  const client = new ProcessClient(temporal.client(), "q");
  const send = <A = CommandResult>(call: () => Promise<A>): Sent<A> => {
    const sent: Sent<A> = { answer: null };
    void temporal.as("a client", call).then((value) => { sent.answer = value; }, (error: unknown) => { sent.answer = { refused: refusalOf(error) } as A; });
    return sent;
  };
  const quiet = (): Promise<boolean> => temporal.settle(undefined, { patient: false });
  const snapshot = (): HostSnapshot => JSON.parse((temporal.peek("W", "hostView", 0) as { readonly text: string }).text) as HostSnapshot;
  const holds = (): readonly HeldStep[] => {
    assert.equal(temporal.run("W")!.taskFailure, null, "no Workflow Task fails");
    return snapshot().holds;
  };
  const config: HostConfig = { scheduling: "durable" as HostConfig["scheduling"], historyEventBudget: null };
  const started = send(() => client.start({ workflowId: "W", program, config, ...(registerPopulation === null ? {} : { population: { population: "P", deploymentId: 1 } }),
    start: { kind: "start", commandId: "start", instanceId: "W", variables: [] } }));
  await quiet();
  assert.equal(started.answer?.outcome, "committed", started.answer?.code ?? "no answer");
  return {
    temporal, held, calls, quiet, snapshot, holds,
    complete: (elementId: string) => send(() => client.command("W", { kind: "command", commandId: `complete ${elementId}`,
      occurrence: { processInstanceId: "W", elementId, activation: 1 }, action: { kind: "completeUserTask", values: [] } })),
    cancel: () => send(() => client.command("W", { kind: "cancelInstance", commandId: "cancel", processInstanceId: "W", externallyTerminated: true })),
    /** Releases `step` as the person `commandId` does; the same twice is one Update sent again. `over` replaces what it names. */
    release: (step: HeldStep, commandId = "release", over: Partial<HoldRelease> = {}) => send(() => {
      const release: HoldRelease = { life: temporal.run("W")!.info.firstExecutionRunId, number: step.number, occurrence: step.occurrence, commandId, ...over };
      return client.release("W", release, Infinity);
    }),
    /** The key of the work `step` asks for. */
    keyOf: (step: HeldStep): string => hostWork(snapshot().view!.openWaits.find(({ id }) => id.elementId === step.occurrence.elementId)!)!.key,
    runs: (): number => temporal.run("W")!.ordinal,
    /** How often each Run scheduled the effect `key`. */
    schedules: (key: string): readonly number[] => temporal.executions.get("W")!.map(({ scheduled }) =>
      scheduled.filter(([, [request]]) => (request as { readonly key?: string }).key === key).length),
    pass: async (ms: number): Promise<void> => {
      let over = false;
      temporal.after(ms, "the test", "the test waited", () => { over = true; });
      assert.ok(await temporal.settle(() => over));
      await quiet();
    },
  };
}

/** `Slow` failed once, was due again a minute later and answered then what the kernel cannot read. */
async function heldSlow(third: () => EffectResult | Promise<EffectResult>, deadline: string | null = null) {
  const run = await chain(await retryBeside("PT1M", deadline), (nth) => nth === 1 ? technicalFailure : nth === 2 ? unreadable : third());
  await run.pass(minute);
  const [step, ...others] = run.holds();
  assert.ok(step !== undefined && others.length === 0, "the delayed run is held");
  assert.deepEqual([step.number, step.reason, step.received, step.occurrence.elementId, run.calls.length, run.snapshot().halt],
    [1, "answerUnreadable", "answer", "Slow", 2, null]);
  return { run, step, key: run.keyOf(step) };
}

/** What `sent` is answered without time passing. */
async function answerOf<A>(run: { readonly quiet: () => Promise<boolean> }, sent: Sent<A>): Promise<A | null> {
  await run.quiet();
  return sent.answer;
}

function gate(): { readonly passed: Promise<EffectResult>; readonly open: () => void } {
  const { promise, resolve } = Promise.withResolvers<EffectResult>();
  return { passed: promise, open: () => { resolve(success); } };
}

test("a hold crosses into the next Run, where a release that came before its first task starts the delayed effect at once though the clock reads less than its due time", async () => {
  const { run, step, key } = await heldSlow(() => success);
  run.held.behind = 5 * minute;
  run.held.rolls = true;
  run.complete("U");
  assert.ok(await run.temporal.settle(() => run.runs() === 2, { patient: false }), "a hold does not keep the Run");
  run.held.rolls = false;
  // The client asks which Run is current before it sends the release.
  run.held.first = /describe W|releaseHold/u;
  const sent = run.release(step);
  assert.ok(await run.temporal.settle(() => run.temporal.run("W")!.updates.size === 1, { patient: false }));
  assert.equal(run.temporal.run("W")!.begun, false, "the release waits for the Run's first task");
  run.held.first = null;
  const at = run.temporal.now;
  await run.quiet();
  assert.equal(sent.answer?.kind, "released");
  assert.deepEqual([run.calls.length, run.calls[2]?.at], [3, at], "it does not wait for its delay again");
  assert.deepEqual([run.calls[1]!.key === run.calls[2]!.key, run.calls[0]!.key === run.calls[1]!.key], [true, false]);
  assert.deepEqual([run.schedules(key), run.holds()], [[1, 1], []]);
  await run.pass(hour);
  assert.equal(run.calls.length, 3);
});

test("a hold rests: no plan starts it, whatever commits beside it", async () => {
  const { run, step, key } = await heldSlow(() => success);
  run.complete("U");
  await run.pass(hour);
  assert.deepEqual([run.calls.length, run.holds().map(({ number }) => number), run.temporal.sleeping("W")], [2, [1], 0]);
  assert.deepEqual(run.schedules(key), [1]);
});

test("a Run told to continue as new waits for a released effect, whose Update answered long before, and the next Run answers its repeat the same", async () => {
  const third = gate();
  const { run, step, key } = await heldSlow(() => third.passed);
  const first = run.release(step);
  await run.quiet();
  assert.deepEqual([first.answer?.kind, run.calls.length], ["released", 3]);
  run.held.rolls = true;
  const [late, sibling] = [run.release(step, "another"), run.complete("U")];
  await run.quiet();
  assert.deepEqual([late.answer, sibling.answer?.outcome], [{ kind: "over", commandId: "another" }, "committed"]);
  assert.equal(run.runs(), 1, "the drain waits for the released effect");
  third.open();
  assert.ok(await run.temporal.settle(() => run.runs() === 2, { patient: false }));
  run.held.rolls = false;
  await run.quiet();
  const again = run.release(step);
  await run.quiet();
  assert.ok(first.answer?.kind === "released" && (sibling.answer?.revision ?? 0) > first.answer.revision, "the publication went on in between");
  assert.deepEqual(again.answer, first.answer);
  assert.deepEqual([run.schedules(key), run.calls.length], [[2, 0], 3]);
});

test("a deadline withdraws a released effect, and the draining Run then continues as new without it", async () => {
  const third = gate();
  const { run, step, key } = await heldSlow(() => third.passed, "PT3M");
  run.release(step);
  await run.quiet();
  run.held.rolls = true;
  await run.pass(3 * minute);
  assert.equal(run.runs(), 2);
  run.held.rolls = false;
  third.open();
  await run.pass(hour);
  assert.deepEqual([run.schedules(key), run.calls.length, run.holds()], [[2, 0], 3, []]);
  assert.ok(!run.snapshot().view!.openWaits.some(({ id }) => id.elementId === "Slow"));
});

test("a cancellation ends an instance with a held step, before its release or while the released work runs", async () => {
  const third = gate();
  const [before, after] = [await heldSlow(() => success), await heldSlow(() => third.passed)];
  assert.equal((await answerOf(before.run, before.run.cancel()))?.outcome, "committed");
  assert.deepEqual([before.run.snapshot().view?.status, before.run.holds()], ["cancelled", []]);
  assert.deepEqual(await answerOf(before.run, before.run.release(before.step)), { kind: "refused", code: "workflow-closed" });
  assert.equal(before.run.calls.length, 2, "no attempt follows");

  assert.equal((await answerOf(after.run, after.run.release(after.step)))?.kind, "released");
  assert.equal((await answerOf(after.run, after.run.cancel()))?.outcome, "committed");
  third.open();
  await after.run.pass(hour);
  assert.deepEqual([after.run.snapshot().view?.status, after.run.calls.length, after.run.temporal.sleeping("W")], ["cancelled", 3, 0]);
});

test("a job released while a sibling's registration is outstanding is judged once and held under the next number", async () => {
  const boundary = (task: string, name: string): string => `<bpmn:userTask id="${task}"/><bpmn:boundaryEvent id="${task}${name}" attachedToRef="${task}">
    <bpmn:messageEventDefinition id="${task}${name}D" messageRef="${name}"/></bpmn:boundaryEvent><bpmn:endEvent id="${task}${name}E"/>`;
  const program = await wireProgram("message", ["Ma", "Mb"], `<bpmn:parallelGateway id="Split"/>${boundary("U", "Ma")}${boundary("V", "Mb")}
    <bpmn:userTask id="T"/><bpmn:endEvent id="Last"/>${failingJob(null, readyPresent)}${
    flows(["Start", "Split"], ["Split", "Check"], ["Split", "U"], ["U", "V"], ["V", "T"], ["T", "Last"], ["UMa", "UMaE"], ["VMb", "VMbE"])}`, null, { profile: "bpmn-2.0.2" });
  const registration = gate();
  let asked = 0;
  const run = await chain(program, () => success, async () => {
    asked += 1;
    if (asked > 1) await registration.passed;
    return { kind: "current" };
  });
  await run.pass(minute);
  const [step] = run.holds();
  assert.deepEqual([step?.number, step?.reason, step?.received, step?.occurrence.role, run.snapshot().halt], [1, "stepFailed", "none", "job", null]);
  const key = run.keyOf(step!);
  const sibling = run.complete("U");
  await run.quiet();
  const before = run.snapshot().revision;
  const [first, second] = [run.release(step!), run.release(step!, "another")];
  await run.quiet();
  assert.deepEqual([sibling.answer, asked], [null, 2], "the registration is outstanding");
  assert.deepEqual([first.answer, second.answer], [{ kind: "released", commandId: "release", revision: before }, { kind: "over", commandId: "another" }],
    "a release waits for no registration, and one that is refused again advances no publication");
  run.complete("V");
  await run.quiet();
  registration.open();
  await run.pass(hour);
  assert.deepEqual([run.holds().map((held) => [held.number, run.keyOf(held)]), run.temporal.sleeping("W")], [[[2, key]], 0]);
  assert.ok(run.snapshot().view!.openWaits.some(({ id }) => id.elementId === "T"), "the sibling went on");
});

test("an answer the host cannot commit holds its step alone, whatever is wrong with it, and an interrupted step loses its hold", async () => {
  const text = (length: number) => ({ kind: "success", outputs: [{ name: "report", value: { kind: "string", value: "x".repeat(length) } }] }) as unknown as EffectResult;
  // The value domain takes Strings of up to 8,192 bytes (`Bounds.textBytes`).
  for (const [answer, reason, received] of [[unreadable, "answerUnreadable", "answer"], [text(9_000), "answerRefused", "answer"], [text(70_000), "answerTooLarge", "answer"]] as const) {
    const run = await chain(await model(service("S"), user("V"), user("Late"), `<bpmn:parallelGateway id="Split"/>`, user("Beside"), `<bpmn:endEvent id="E2"/><bpmn:endEvent id="E3"/>`,
      `<bpmn:boundaryEvent id="Deadline" attachedToRef="S">${timer("PT1H")}</bpmn:boundaryEvent>`,
      flows(["Start", "Split"], ["Split", "S"], ["Split", "Beside"], ["Beside", "E3"], ["S", "V"], ["V", "End"], ["Deadline", "Late"], ["Late", "E2"])), () => answer);
    assert.deepEqual(run.holds().map((held) => [held.number, held.reason, held.received]), [[1, reason, received]]);
    const beside = run.complete("Beside");
    await run.quiet();
    assert.deepEqual([beside.answer?.outcome, run.holds().length], ["committed", 1], reason);
    await run.pass(hour);
    assert.deepEqual([run.holds(), run.snapshot().view!.openWaits.map(({ id }) => id.elementId), run.calls.length], [[], ["Late"], 1], "the deadline took the step and its hold");
  }
});

test("a release that names another life, number or step changes nothing, and one that is none is refused", async () => {
  const { run, step, key } = await heldSlow(() => success);
  const wrong: readonly Partial<HoldRelease>[] = [{ life: "another" }, { number: 2 }, { occurrence: { ...step.occurrence, elementId: "U" } }];
  for (const [index, over] of wrong.entries()) {
    const sent = run.release(step, `wrong ${String(index)}`, over);
    await run.quiet();
    assert.deepEqual(sent.answer, { kind: "over", commandId: `wrong ${String(index)}` });
  }
  const none = run.release(step, "none", { number: "1" as unknown as number });
  await run.quiet();
  assert.deepEqual(none.answer, { kind: "refused", code: "malformed-release" });
  assert.deepEqual([run.holds(), run.schedules(key), run.calls.length], [[step], [1], 2]);
});

test("a release nested past the codec's depth is refused, and its instance goes on", async () => {
  const { run, step, key } = await heldSlow(() => success);
  // Few enough bytes for an Update, too many levels for `canonicalJson`. The client could not even name it, so it comes past the client.
  const nested = JSON.parse(`${'{"a":'.repeat(9_000)}0${"}".repeat(9_000)}`) as HeldStep["occurrence"];
  const release: HoldRelease = { life: run.temporal.run("W")!.info.firstExecutionRunId, number: step.number, occurrence: nested, commandId: "deep" };
  const refused = run.temporal.as("another client", () => run.temporal.client().workflow.getHandle("W").executeUpdate("releaseHold", { args: [release], updateId: "deep" }))
    .then(() => null, refusalOf);
  await run.quiet();
  assert.deepEqual([run.holds(), run.schedules(key), run.calls.length], [[step], [1], 2]);
  assert.equal(await refused, "malformed-release");
  const levels = run.release(step, "201 levels", { occurrence: JSON.parse(`${"[".repeat(201)}${"]".repeat(201)}`) as HeldStep["occurrence"] });
  await run.quiet();
  assert.deepEqual(levels.answer, { kind: "refused", code: "malformed-release" });
});

test("a step that fails the same way again is held under the next number, which later Runs count on from", async () => {
  const { run, step } = await heldSlow(() => unreadable);
  run.release(step);
  await run.quiet();
  assert.deepEqual([run.holds().map(({ number }) => number), run.calls.length], [[2], 3]);
  run.held.rolls = true;
  run.complete("U");
  assert.ok(await run.temporal.settle(() => run.runs() === 2, { patient: false }));
  run.held.rolls = false;
  await run.quiet();
  const [second] = run.holds();
  const again = run.release(step, "the first number again");
  run.release(second!, "the second");
  await run.quiet();
  assert.deepEqual([again.answer?.kind, run.holds().map(({ number }) => number), run.calls.length], ["over", [3], 4]);
});
