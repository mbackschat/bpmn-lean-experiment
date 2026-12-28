/**
 * What the host itself brings a chain, over the compiled Workflow, Activities and client on the stand-in for Temporal
 * (`temporal-stand-in.ts`). A wait for a retry's due time is no work under way, so a Run that must continue as new does
 * not wait for it, and the retry runs once, at the time first set. The host's instant is never before the state's logical
 * time, whatever clock a Run is served by; and an arrival is dropped only when its wait is gone, any other the kernel
 * refuses holding its step, whose code the log names. The job of an asynchronous continuation is a Timer to the host, due at the
 * time its wait publishes. A handler's answer the kernel cannot read ends in its Activity, whose failure
 * for good is an arrival like the others, as is an unusable answer that something outside completed the Activity with. A due time only delays a start: work under way stays the host's though the
 * clock reads less than that time again.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { ApplicationFailure } from "@temporalio/activity";

import type { HandlerRequest } from "../src/handler-contract.ts";
import type { CommandResult, HoldRelease, HostConfig, HostSnapshot, ProcessResult } from "../src/host-contract.ts";
import type { ReleaseAnswer } from "../src/process-port.ts";
import type { EffectResult, JsonValue, OccurrenceId } from "../src/port.ts";
import { wireProgram } from "./fixtures/boundary-sequence.ts";
import { effectOf, firesAt } from "./fixtures/host-views.ts";
import { asyncAfter, asyncBefore, failingJob, flows, instances, model, readyPresent, retried, retryBeside, service, timer, user } from "./fixtures/service-tasks.ts";
import { TemporalStandIn, inOrder, type Scheduler } from "./temporal-stand-in.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { createRunProcess } = await load("workflow-host") as typeof import("../src/workflow-host.ts");
const { createHostActivities } = await load("activities") as typeof import("../src/activities.ts");
const { kernelPort } = await load("kernel-port") as typeof import("../src/kernel-port.ts");
const { populationPort } = await load("population-port") as typeof import("../src/population-port.ts");
const { ProcessClient } = await load("client") as typeof import("../src/client.ts");
const { createMemoryProcessHost } = await load("memory-host") as typeof import("../src/memory-host.ts");

const minute = 60_000;
const hour = 60 * minute;
const success: EffectResult = { kind: "success", outputs: [] } as unknown as EffectResult;
const text = (name: string, value: string): JsonValue => ({ name, value: { kind: "string", value } });
const technicalFailure = { kind: "technicalFailure" } as unknown as EffectResult;

interface Begun {
  readonly element: string;
  readonly key: string;
  readonly at: number;
}

/**
 * One instance `W` of `program` on durable scheduling. `handle` answers its effects; `behind` is how far the clock the
 * Workflow and its Activities read lags the server's; once `rolls` is set, every task says to continue as new. With
 * `ingress`, `W` belongs to a population whose ingress answers a registration and an emit as it does.
 */
async function chain(program: JsonValue, handle: (request: HandlerRequest, nth: number) => EffectResult | Promise<EffectResult>, pick: Scheduler["pick"] = inOrder.pick,
  ingress: { readonly registerPopulation: () => Promise<{ readonly kind: "current" }>; readonly emitPopulation?: () => Promise<{ readonly kind: "accepted" }> } | null = null) {
  const held = { behind: 0, rolls: false };
  const begun: Begun[] = [];
  const temporal: TemporalStandIn = new TemporalStandIn({
    workflows: { runProcess: createRunProcess(kernelPort, populationPort) },
    activities: { ...createHostActivities({ scriptTimeoutMs: 1_000, effects: async (request, { idempotencyKey }) => {
      begun.push({ element: request.occurrence.elementId, key: idempotencyKey, at: temporal.now });
      return handle(request, begun.filter(({ element }) => element === request.occurrence.elementId).length);
    } }), ...ingress },
    scheduler: { ...inOrder, pick, suggests: () => held.rolls },
    clock: () => temporal.now - held.behind,
  });
  const client = new ProcessClient(temporal.client(), "q");
  /** Sends `call`; `answer` is its answer, once it has one. */
  const send = (call: () => Promise<CommandResult>): { answer: CommandResult | null } => {
    const sent: { answer: CommandResult | null } = { answer: null };
    void temporal.as("a client", call).then((value) => { sent.answer = value; });
    return sent;
  };
  const complete = (elementId: string, activation = 1) => send(() => client.command("W", { kind: "command", commandId: `complete ${elementId} ${String(activation)}`,
    occurrence: { processInstanceId: "W", elementId, activation }, action: { kind: "completeUserTask", values: [] } }));
  /** Ends the instance, as an operator does. */
  const cancel = () => send(() => client.command("W", { kind: "cancelInstance", commandId: "cancel", processInstanceId: "W", externallyTerminated: true }));
  /** Retries the incident `generation` of `occurrence` once, as a person does. */
  const retry = (occurrence: OccurrenceId, generation: number) => send(() => client.command("W",
    { kind: "command", commandId: `retry ${String(generation)}`, occurrence, action: { kind: "retryIncident", generation } } as unknown as JsonValue));
  /** Sets the variable `ready` to true at `occurrence`. */
  const makeReady = (occurrence: OccurrenceId) => send(() => client.command("W", { kind: "command", commandId: "ready", occurrence,
    action: { kind: "setVariables", values: [{ name: "ready", value: { kind: "boolean", value: true } }] } } as unknown as JsonValue));
  /** Gives `release` as a person does, whose answer comes without time passing. */
  const release = async (given: HoldRelease): Promise<ReleaseAnswer> => {
    const answer = temporal.as("a client", () => client.release("W", given, Infinity));
    await quiet();
    return answer;
  };
  const snapshot = (): HostSnapshot | null => {
    const page = temporal.peek("W", "hostView", 0) as { readonly text: string } | undefined;
    return page === undefined ? null : JSON.parse(page.text) as HostSnapshot;
  };
  const config: HostConfig = { scheduling: "durable" as HostConfig["scheduling"], effectStartToCloseMs: minute, historyEventBudget: null };
  const started = send(() => client.start({ workflowId: "W", program, config, ...(ingress === null ? {} : { population: { population: "P", deploymentId: 1 } }), start: { kind: "start", commandId: "start", instanceId: "W", variables: [] } }));
  /** Lets everything happen that needs no time to pass. */
  const quiet = (): Promise<boolean> => temporal.settle(undefined, { patient: false });
  await quiet();
  assert.equal(started.answer?.outcome, "committed", started.answer?.code ?? "no answer");
  return {
    temporal, held, begun, complete, cancel, retry, makeReady, release, quiet, snapshot,
    /** The elements whose waits are open. */
    waits: (): readonly string[] => (snapshot()?.view?.openWaits ?? []).map(({ id }) => id.elementId),
    runs: (): number => temporal.run("W")!.ordinal,
    /** Tells the Run to continue as new and lets it, as long as that needs no time to pass. */
    rollOver: async (): Promise<void> => {
      const next = temporal.run("W")!.ordinal + 1;
      held.rolls = true;
      const rolled = await temporal.settle(() => temporal.run("W")!.ordinal === next, { patient: false });
      held.rolls = false;
      assert.ok(rolled, "the Run continues as new");
    },
    /** Lets `ms` of the server's time pass. */
    pass: async (ms: number): Promise<void> => {
      const until = temporal.now + ms;
      let over = false;
      temporal.after(ms, "the test", "the test waited", () => { over = true; });
      assert.ok(await temporal.settle(() => over));
      assert.equal(temporal.now, until);
      await quiet();
    },
    /** What the Workflow returned, `null` while it runs. */
    result: (): ProcessResult | null => {
      const { closed, taskFailure } = temporal.run("W")!;
      assert.equal(taskFailure, null, "no Workflow Task fails");
      return closed === null ? null : "error" in closed ? assert.fail(String(closed.error)) : closed.value as ProcessResult;
    },
  };
}

const failsFirst = (element: string) => ({ occurrence }: HandlerRequest, nth: number): EffectResult =>
  occurrence.elementId === element && nth === 1 ? technicalFailure : success;

test("a Run that must continue as new does not wait for a retry's due time, which the next Run keeps", async () => {
  const run = await chain(await retryBeside("PT8H"), failsFirst("Slow"));
  const failedAt = run.begun[0]!.at;
  await run.pass(hour);
  const completed = run.complete("U");
  await run.rollOver();
  await run.quiet();
  assert.equal(completed.answer?.outcome, "committed");
  assert.deepEqual([run.runs(), run.begun.map(({ element }) => element), [...run.waits()].sort()], [2, ["Slow", "Quick"], ["Slow", "V"]],
    "Quick runs in the next Run while Slow still waits for its time");
  await run.pass(8 * hour);
  assert.deepEqual(run.begun.filter(({ element }) => element === "Slow").map(({ at }) => at - failedAt), [0, 8 * hour], "one more run, at the time first set");
  assert.notEqual(run.begun[0]!.key, run.begun.at(-1)!.key, "each run has a key of its own");
  run.complete("V");
  await run.quiet();
  assert.equal(run.result()?.kind, "ended");
});

test("a due time that comes while the Run drains starts nothing there, and the next Run starts the retry once", async () => {
  let release = (): void => undefined;
  const run = await chain(await retryBeside("PT1M"), async (request, nth) => {
    if (request.occurrence.elementId === "Quick") await new Promise<void>((resolve) => { release = resolve; });
    return failsFirst("Slow")(request, nth);
  });
  run.complete("U");
  await run.quiet();
  run.held.rolls = true;
  await run.pass(5 * minute);
  assert.deepEqual([run.runs(), run.begun.map(({ element }) => element)], [1, ["Slow", "Quick"]], "Quick is under way, so the Run stays, and Slow does not begin");
  release();
  await run.quiet();
  assert.deepEqual([run.begun.map(({ element }) => element), run.waits()], [["Slow", "Quick", "Slow"], ["V"]]);
  assert.ok(run.runs() > 1);
});

test("a retry whose Activity is interrupted while it waits for its due time never runs, in the same Run or the next", async () => {
  const bounded = await retryBeside("PT8H", "PT2H");
  for (const rolls of [false, true]) {
    const run = await chain(bounded, failsFirst("Slow"));
    run.complete("U");
    if (rolls) await run.rollOver();
    await run.pass(3 * hour);
    assert.deepEqual(run.waits(), ["V"], "the boundary Timer ended Slow");
    await run.pass(10 * hour);
    assert.deepEqual([run.begun.map(({ element }) => element), run.runs() > 1], [["Slow", "Quick"], rolls]);
  }
});

const wait = <T>(ms: number, value: T): Promise<T> => new Promise((done) => { setTimeout(() => { done(value); }, ms); });
const slowRuns = (run: Awaited<ReturnType<typeof chain>>): number => run.begun.filter(({ element }) => element === "Slow").length;

for (const drains of [false, true]) {
  test(`a retry under way ${drains ? "while the Run drains " : ""}is started once though the clock moves back before its due time as another input commits`, async () => {
    const run = await chain(await retryBeside("PT1M"), (request, nth) =>
      request.occurrence.elementId !== "Slow" ? success : nth === 1 ? technicalFailure : wait(minute, success));
    assert.ok(await run.temporal.settle(() => slowRuns(run) === 2));
    run.held.behind = run.temporal.now - effectOf(run.snapshot()!.view!.openWaits.find(({ id }) => id.elementId === "Slow"))!.dueMs! + 1;
    run.held.rolls = drains;
    const completed = run.complete("U");
    await run.quiet();
    run.held.behind = 0;
    assert.equal(completed.answer?.outcome, "committed");
    await run.pass(10_000);
    assert.equal(run.runs(), 1, "the Run stays with the work under way");
    await run.pass(5 * minute);
    run.held.rolls = false;
    await run.quiet();
    assert.deepEqual([slowRuns(run), run.waits(), run.runs() > 1], [2, ["V"], drains]);
  });
}

test("a retry whose answer is queued is started once though the clock moves back before its due time and the answer waits longer", async () => {
  // The Signal's hand-off lasts while the retry answers and M1 commits; the registration of the wait for M2 lasts past the due time.
  const slow = { registration: 0 };
  const program = await wireProgram("message", ["M1", "M2"], [`<bpmn:parallelGateway id="Split"/><bpmn:parallelGateway id="Join"/>`, user("U"), retried("Slow", "PT1M"),
    `<bpmn:intermediateThrowEvent id="Throw"><bpmn:signalEventDefinition signalRef="Thrown"/></bpmn:intermediateThrowEvent>`,
    ...["M1", "M2"].map((name) => `<bpmn:intermediateCatchEvent id="Wait${name}"><bpmn:messageEventDefinition messageRef="${name}"/></bpmn:intermediateCatchEvent>`),
    flows(["Start", "Split"], ["Split", "Slow"], ["Split", "U"], ["U", "Throw"], ["Throw", "WaitM1"], ["WaitM1", "WaitM2"], ["WaitM2", "Join"], ["Slow", "Join"], ["Join", "End"])].join(""), "Thrown");
  const run = await chain(program, (_, nth) => nth === 1 ? technicalFailure : wait(100, success), inOrder.pick,
    { registerPopulation: () => wait(slow.registration, { kind: "current" }), emitPopulation: () => wait(200, { kind: "accepted" }) });
  assert.ok(await run.temporal.settle(() => slowRuns(run) === 2));
  const due = effectOf(run.snapshot()!.view!.openWaits.find(({ id }) => id.elementId === "Slow"))!.dueMs!;
  run.complete("U");
  await run.pass(150);
  slow.registration = minute;
  run.held.behind = run.temporal.now - due + 100;
  deliver(run, program, "M1");
  await run.pass(5 * minute);
  assert.deepEqual([slowRuns(run), run.waits(), run.snapshot()!.halt], [2, ["WaitM2"], null]);
});

for (const [name, sibling, drains] of [["", false, false], [" and another input committed meanwhile", true, false], [", another input committed meanwhile and the Run drains", true, true]] as const) {
  test(`a retry's answer that comes while the clock reads less than its due time${name} is applied`, async () => {
    const run = await chain(await retryBeside("PT8S"), (request, nth) =>
      request.occurrence.elementId !== "Slow" ? success : nth === 1 ? technicalFailure : wait(5_000, success));
    assert.ok(await run.temporal.settle(() => slowRuns(run) === 2));
    run.held.behind = minute;
    run.held.rolls = drains;
    if (sibling) {
      const completed = run.complete("U");
      await run.quiet();
      assert.equal(completed.answer?.outcome, "committed");
    }
    await run.pass(10_000);
    run.held.rolls = false;
    await run.quiet();
    assert.deepEqual([run.snapshot()?.halt, slowRuns(run), [...run.waits()], run.runs() > 1], [null, 2, sibling ? ["V"] : ["U"], drains]);
  });
}

test("a retry's answer that waits in the queue while the clock reads less than its due time is applied", async () => {
  // The Signal's hand-off lasts while the retry answers, and nothing was committed since its due time.
  const program = await wireProgram("message", [], [`<bpmn:parallelGateway id="Split"/><bpmn:parallelGateway id="Join"/>`, user("U"), user("V"), retried("Slow", "PT1M"),
    `<bpmn:intermediateThrowEvent id="Throw"><bpmn:signalEventDefinition signalRef="Thrown"/></bpmn:intermediateThrowEvent>`,
    flows(["Start", "Split"], ["Split", "Slow"], ["Split", "U"], ["U", "Throw"], ["Throw", "V"], ["V", "Join"], ["Slow", "Join"], ["Join", "End"])].join(""), "Thrown");
  const run = await chain(program, (_, nth) => nth === 1 ? technicalFailure : wait(100, success), inOrder.pick,
    { registerPopulation: () => Promise.resolve({ kind: "current" }), emitPopulation: () => wait(200, { kind: "accepted" }) });
  assert.ok(await run.temporal.settle(() => slowRuns(run) === 2));
  run.held.behind = 1_000;
  run.complete("U");
  await run.pass(150);
  assert.deepEqual([...run.waits()].sort(), ["Slow", "V"], "the answer waits behind the hand-off");
  await run.pass(100);
  assert.deepEqual([run.snapshot()?.halt, slowRuns(run), run.waits()], [null, 2, ["V"]]);
});

/** `W` past its User Task `U`, in a Run whose clock is 20 ms behind the time its state was committed at. */
async function behindItsState(program: JsonValue, handle: () => EffectResult = () => success) {
  const run = await chain(program, handle);
  await run.pass(minute);
  run.complete("U");
  await run.rollOver();
  run.held.behind = 20;
  await run.quiet();
  return run;
}

test("an effect's result reaches a state whose logical time the next Run's clock has not reached", async () => {
  const run = await behindItsState(await model(user("U"), service("S"), user("V"), flows(["Start", "U"], ["U", "S"], ["S", "V"], ["V", "End"])));
  assert.deepEqual([run.begun.length, run.waits()], [1, ["V"]]);
});

test("a caller's input reaches a state whose logical time the next Run's clock has not reached", async () => {
  const run = await behindItsState(await model(user("U"), user("V"), flows(["Start", "U"], ["U", "V"], ["V", "End"])));
  const completed = run.complete("V");
  await run.quiet();
  assert.deepEqual([completed.answer?.outcome, run.result()?.kind], ["committed", "ended"]);
});

/** Hands `run` of `program` the Message `name` as its population's ingress does. */
function deliver(run: Awaited<ReturnType<typeof chain>>, program: JsonValue, name: string): void {
  const { command } = populationPort.decodeCommand("publish", { kind: "publish", commandId: name, address: { name }, criteria: [], variables: [], mode: "any" });
  const decoded = kernelPort.decodeProgram(program);
  const state = JSON.parse((run.temporal.peek("W", "state", 0) as { readonly text: string }).text) as JsonValue;
  const scan = populationPort.messageReceivers(decoded, kernelPort.decodeState(decoded, state), populationPort.publication(command));
  assert.ok(scan.kind === "receivers" && scan.receivers.length === 1);
  const [target, channel] = scan.receivers[0]!;
  void run.temporal.as("the ingress", () => run.temporal.client().workflow.getHandle("W").executeUpdate("populationDeliver",
    { args: [{ deliveryId: `${name}#1`, delivery: populationPort.messageDelivery(command, target, channel) }] }));
}

test("a population's delivery reaches a state whose logical time the next Run's clock has not reached", async () => {
  const program = await wireProgram("message", ["M"], `${user("U")}<bpmn:intermediateCatchEvent id="Wait"><bpmn:messageEventDefinition messageRef="M"/></bpmn:intermediateCatchEvent>${
    user("V")}${flows(["Start", "U"], ["U", "Wait"], ["Wait", "V"], ["V", "End"])}`);
  const run = await behindItsState(program);
  deliver(run, program, "M");
  await run.quiet();
  assert.deepEqual(run.waits(), ["V"]);
});

test("a Timer that fires while the clock has not reached its deadline still fires", async () => {
  const run = await chain(await model(`<bpmn:intermediateCatchEvent id="Wait">${timer("PT1M")}</bpmn:intermediateCatchEvent>`, user("V"),
    flows(["Start", "Wait"], ["Wait", "V"], ["V", "End"])), () => success);
  run.held.behind = 5;
  await run.pass(2 * minute);
  assert.deepEqual(run.waits(), ["V"]);
});

test("a result the kernel rejects while its wait is open holds its step, never silently, and calls its handler no more", async () => {
  // The value domain takes Strings of up to 1,024 bytes (`Bounds.textBytes`).
  const tooLong = { kind: "success", outputs: [text("report", "x".repeat(2_000))] } as unknown as EffectResult;
  const run = await chain(await model(service("S"), user("V"), flows(["Start", "S"], ["S", "V"], ["V", "End"])), () => tooLong);
  await run.pass(hour);
  assert.deepEqual([run.result(), run.waits(), run.begun.length, run.snapshot()!.halt], [null, ["S"], 1, null]);
  assert.deepEqual(run.snapshot()!.holds.map(({ reason, received }) => [reason, received]), [["answerRefused", "answer"]]);
});

/** `S`, under a deadline of a minute that leads to `Late`. */
const bounded = (): Promise<JsonValue> => model(service("S"), user("V"), user("Late"),
  `<bpmn:boundaryEvent id="Deadline" attachedToRef="S">${timer("PT1M")}</bpmn:boundaryEvent><bpmn:endEvent id="E2"/>`,
  flows(["Start", "S"], ["S", "V"], ["V", "End"], ["Deadline", "Late"], ["Late", "E2"]));
const answers = (result: EffectResult, ms: number) => async (): Promise<EffectResult> => {
  await new Promise((answer) => { setTimeout(answer, ms); });
  return result;
};
const unreadable = { kind: "success", outputs: [text("a", "1"), text("a", "2")] } as unknown as EffectResult;

/** `W` of `program`, whose effect answers `result` after a minute: that answer and all that comes with it make one task. */
async function inOneTask(program: JsonValue, result: EffectResult, beside: (run: Awaited<ReturnType<typeof chain>>) => boolean) {
  let gathers = false;
  const run = await chain(program, answers(result, minute),
    (open) => gathers ? Math.max(0, open.findIndex(({ label }) => !label.startsWith("task "))) : inOrder.pick(open));
  gathers = true;
  assert.ok(await run.temporal.settle(() => beside(run) && run.temporal.history.some((label) => label.startsWith("answer of executeEffect"))));
  assert.equal(run.temporal.now - run.begun[0]!.at, minute);
  gathers = false;
  await run.quiet();
  return run;
}

for (const [name, result] of [["result", success], ["failure for good", unreadable]] as const) {
  test(`an effect's ${name} whose wait a Timer of the same task closed is dropped, and the instance goes on`, async () => {
    const run = await inOneTask(await bounded(), result, () => true);
    assert.deepEqual([run.waits(), run.snapshot()!.halt, run.result()], [["Late"], null, null]);
  });
}

test("an effect's failure for good in the task of the completion that ends the instance leaves it completed", async () => {
  const program = await model(`<bpmn:parallelGateway id="Split"/><bpmn:endEvent id="Stop"><bpmn:terminateEventDefinition/></bpmn:endEvent>`, user("U"), service("S"),
    flows(["Start", "Split"], ["Split", "U"], ["Split", "S"], ["S", "End"], ["U", "Stop"]));
  let completed: { readonly answer: CommandResult | null } | null = null;
  const run = await inOneTask(program, unreadable, (open) => {
    if (completed === null && open.begun.length > 0 && open.temporal.now >= open.begun[0]!.at + minute) completed = open.complete("U");
    return open.temporal.history.some((label) => label.startsWith("command W"));
  });
  const result = run.result();
  assert.ok(result?.kind === "ended", `the instance ${JSON.stringify(result)}`);
  assert.equal(result.status, "completed");
});

for (const [name, result] of [["result", success], ["failure for good", unreadable]] as const) {
  test(`an effect's ${name} in the task of the cancellation of its instance is dropped`, async () => {
    let cancelled: { readonly answer: CommandResult | null } | null = null;
    const run = await inOneTask(await bounded(), result, (open) => {
      if (cancelled === null && open.begun.length > 0 && open.temporal.now >= open.begun[0]!.at + minute) cancelled = open.cancel();
      return open.temporal.history.some((label) => label.startsWith("command W"));
    });
    const ended = run.result();
    assert.ok(ended?.kind === "ended", `the instance ${JSON.stringify(ended)}`);
    assert.deepEqual([ended.status, (cancelled as { readonly answer: CommandResult | null } | null)?.answer?.outcome, run.snapshot()?.holds], ["cancelled", "committed", []]);
  });
}

test("a cancellation withdraws the Activity, the Timers and the retry's wait, and one that comes after the last answer finds the instance ended", async () => {
  const program = await retryBeside("PT1M", "PT3M");
  const run = await chain(program, failsFirst("Slow"));
  run.complete("U");
  await run.pass(1_000);
  assert.ok(run.temporal.sleeping("W") > 0);
  const cancelled = run.cancel();
  await run.quiet();
  assert.equal(cancelled.answer?.outcome, "committed");
  const effects = run.begun.length;
  await run.pass(hour);
  assert.deepEqual([run.begun.length, run.temporal.sleeping("W"), run.result()?.kind, run.snapshot()?.view?.status], [effects, 0, "ended", "cancelled"]);
  const over = await chain(await model(service("S"), flows(["Start", "S"], ["S", "End"])), () => success);
  const late = over.cancel();
  await over.quiet();
  assert.deepEqual([late.answer?.code, over.snapshot()?.view?.status], ["workflow-closed", "completed"]);
});

test("an effect's failure for good waits its turn behind a Timer while a registration is slow", async () => {
  const program = await wireProgram("message", ["M"], [`<bpmn:parallelGateway id="Split"/><bpmn:endEvent id="E2"/><bpmn:endEvent id="E3"/>`, user("U"), user("Late"), service("S"),
    `<bpmn:intermediateCatchEvent id="Wait"><bpmn:messageEventDefinition messageRef="M"/></bpmn:intermediateCatchEvent>`,
    `<bpmn:boundaryEvent id="Deadline" attachedToRef="S">${timer("PT30S")}</bpmn:boundaryEvent>`,
    flows(["Start", "Split"], ["Split", "U"], ["U", "Wait"], ["Wait", "End"], ["Split", "S"], ["S", "E2"], ["Deadline", "Late"], ["Late", "E3"])].join(""));
  const run = await chain(program, answers(unreadable, 40_000), inOrder.pick,
    { registerPopulation: () => new Promise((answer) => { setTimeout(() => { answer({ kind: "current" }); }, 20_000); }) });
  await run.pass(25_000);
  run.complete("U");
  await run.pass(minute);
  assert.deepEqual([[...run.waits()].sort(), run.snapshot()!.halt, run.result()], [["Late", "Wait"], null, null]);
});

test("a Timer whose failed runs opened its incident is no arrival's wait, so the instance goes on beside it", async () => {
  const refused = (id: string, target: string): string =>
    `<bpmn:sequenceFlow id="${id}" sourceRef="Route" targetRef="${target}"><bpmn:conditionExpression>\${false}</bpmn:conditionExpression></bpmn:sequenceFlow>`;
  const run = await chain(await model(`<bpmn:parallelGateway id="Split"/><bpmn:exclusiveGateway id="Route"/><bpmn:endEvent id="E1"/><bpmn:endEvent id="E2"/>`,
    `<bpmn:intermediateCatchEvent id="Wait">${timer("PT1M")}</bpmn:intermediateCatchEvent>`, user("U"), user("V"), refused("G1", "E1"), refused("G2", "E2"),
    flows(["Start", "Split"], ["Split", "Wait"], ["Split", "U"], ["U", "V"], ["V", "End"], ["Wait", "Route"])), () => success);
  await run.pass(hour);
  assert.deepEqual(run.snapshot()!.view!.openWaits.map(({ id, incident }) => [id.elementId, incident?.generation ?? null]).sort(), [["U", null], ["Wait", 1]]);
  const completed = run.complete("U");
  await run.quiet();
  assert.deepEqual([completed.answer?.outcome, run.snapshot()!.halt], ["committed", null]);
});

const answersOf = (kind: string, more: Readonly<Record<string, unknown>>): EffectResult => ({ kind, ...more }) as unknown as EffectResult;
const sized = (length: number): EffectResult => answersOf("success", { outputs: [text("report", "x".repeat(length))] });
const jobThatFails = async (): Promise<JsonValue> => wireProgram("message", [], `${failingJob(null, readyPresent)}${flows(["Start", "Check"])}`, null, { profile: "bpmn-2.0.2" });

for (const [what, made, answer] of [
  ["an unreadable answer", null, unreadable],
  ["an answer outside the value domain", null, sized(2_000)],
  ["an answer over the bound", null, sized(70_000)],
  ["a job whose run fails", jobThatFails, success],
] as const) {
  test(`the memory host holds a step on ${what} as the Workflow does, and gives its release the same receipt`, async () => {
    const program = await (made ?? (() => model(service("S"), user("V"), flows(["Start", "S"], ["S", "V"], ["V", "End"]))))();
    const run = await chain(program, (_request, nth) => nth === 1 ? answer : success);
    let heldAt: number | null = null;
    const host = createMemoryProcessHost({ taskQueue: "q", now: () => heldAt ?? run.temporal.now });
    await host.start({ workflowId: "W", program, config: { scheduling: "durable" as HostConfig["scheduling"], effectStartToCloseMs: minute, historyEventBudget: null },
      start: { kind: "start", commandId: "start", instanceId: "W", variables: [] } });
    await run.pass(minute);
    heldAt = run.snapshot()!.holds[0]!.atMs;
    const both = async () => [run.snapshot()!, await host.hostView("W")] as const;
    const agree = async (): Promise<HostSnapshot["holds"]> => {
      const [workflow, memory] = await both();
      assert.deepEqual([memory.holds, memory.view, memory.revision, memory.halt], [workflow.holds, workflow.view, workflow.revision, null]);
      return workflow.holds;
    };
    const [wait] = (await host.hostView("W")).view!.openWaits;
    const arrives = (outcome: EffectResult) => host.arrive("W", { commandId: "the test's own", occurrence: wait!.id,
      ...(made === null ? { kind: "effectResult", outcome } : { kind: "timerFire", logicalTimeMs: firesAt(wait)! }) } as unknown as JsonValue);
    await arrives(answer);
    const [step, ...others] = await agree();
    assert.deepEqual([step?.number, others], [1, []]);
    await assert.rejects(arrives(success), /held/u, "nothing of a held step is under way that could arrive");
    heldAt = null;
    const receipts = [];
    for (const [index, { firstRunId }] of (await both()).entries()) {
      const release = { life: firstRunId, number: 1, occurrence: step!.occurrence, commandId: "release" };
      receipts.push(await (index === 0 ? run.release(release) : host.release("W", release, Infinity)));
      receipts.push(await (index === 0 ? run.release({ ...release, commandId: "later" }) : host.release("W", { ...release, commandId: "later" }, Infinity)));
    }
    assert.deepEqual(receipts.slice(2), receipts.slice(0, 2));
    assert.deepEqual(receipts.map(({ kind }) => kind), ["released", "over", "released", "over"]);
    if (made === null) await arrives(success);
    assert.deepEqual((await agree()).map(({ number }) => number), made === null ? [] : [2]);
  });
}

test("a hold is logged once, with the refusal's code where it is the host's or the kernel's and no word of a handler", async () => {
  const program = await model(service("S"), user("V"), flows(["Start", "S"], ["S", "V"], ["V", "End"]));
  const secret = "the handler's own words";
  for (const [run, element, reason, received, code] of [
    [await chain(await jobThatFails(), () => success), "Check", "stepFailed", "none", /^[a-z-]+$/u],
    [await chain(program, () => sized(2_000)), "S", "answerRefused", "answer", /^value-outside-domain$/u],
    [await chain(program, () => answersOf("unsupported", { code: secret })), "S", "answerRefused", "answer", null],
    [await chain(program, () => { throw ApplicationFailure.nonRetryable(secret, secret); }), "S", "stepFailed", "failure", null],
  ] as const) {
    await run.pass(minute);
    assert.ok(!JSON.stringify(run.temporal.logged).includes(secret));
    const [{ attributes, ...line }, ...more] = run.temporal.logged as [(typeof run.temporal.logged)[number]];
    const { code: logged = null, ...rest } = attributes;
    assert.deepEqual([line, rest, more], [{ message: "a step is held" }, { number: 1, element, reason, received }, []]);
    if (code === null) assert.equal(logged, null);
    else assert.match(String(logged), code);
  }
});

const scriptTask = `<bpmn:scriptTask id="S" scriptFormat="javascript"><bpmn:script>1</bpmn:script></bpmn:scriptTask>`;
const mapped = service("S").replace("/>", `><bpmn:extensionElements><camunda:inputOutput><camunda:outputParameter name="first">\${a}</camunda:outputParameter>
  <camunda:outputParameter name="second">\${b}</camunda:outputParameter></camunda:inputOutput></bpmn:extensionElements></bpmn:serviceTask>`);
const unordered = answersOf("success", { outputs: [text("b", "2"), text("a", "1")] });
for (const [what, step, activity, good] of [["a handler", mapped, "executeEffect", unordered], ["a Script", scriptTask, "evaluateScript", success]] as const) {
  test(`an answer that something outside gives in place of ${what} holds the step alone when the kernel cannot use it, and is taken when it can`, async () => {
    const run = await chain(await model(`<bpmn:parallelGateway id="Split"/><bpmn:endEvent id="E2"/>`, user("U"), step, user("V"), user("W"),
      flows(["Start", "U"], ["U", "Split"], ["Split", "S"], ["Split", "V"], ["S", "End"], ["V", "W"], ["W", "E2"])), () => new Promise(() => undefined));
    // No Worker evaluates the Script, so each of its attempts stays for the answer from outside, as the handler's do.
    run.temporal.stopPolling("q");
    run.complete("U");
    await run.quiet();
    const reasons = [];
    for (const answer of [undefined, null, "done", [], { kind: "done" }, { kind: "success" }, unreadable, new Uint8Array(100_000), sized(70_000)]) {
      run.temporal.completeActivity("W", activity, answer);
      await run.quiet();
      run.result();
      const { holds: [hold, ...others], halt, firstRunId } = run.snapshot()!;
      assert.deepEqual([hold?.occurrence.elementId, others, halt], ["S", [], null]);
      reasons.push([hold!.number, hold!.reason, hold!.received]);
      assert.equal((await run.release({ life: firstRunId, number: hold!.number, occurrence: hold!.occurrence, commandId: "release" })).kind, "released");
      if (hold!.number === 1) run.complete("V");
      await run.quiet();
      assert.deepEqual([...run.waits()].sort(), ["S", "W"], "the other path goes on");
    }
    assert.deepEqual(reasons, [...Array.from({ length: 8 }, (_, index) => [index + 1, "answerUnreadable", "answer"]), [9, "answerTooLarge", "answer"]]);
    run.temporal.completeActivity("W", activity, good);
    await run.quiet();
    assert.deepEqual([run.waits(), run.snapshot()!.holds], [["W"], []]);
    assert.ok(!run.begun.some(({ element }) => element !== "S"));
  });
}

const throwing = (): never => { throw new Error("the service is away"); };
const callsByKey = ({ begun }: Awaited<ReturnType<typeof chain>>): readonly number[] => [...Map.groupBy(begun, ({ key }) => key).values()].map(({ length }) => length);

test("the kernel sees a handler's errors as one failure for each five: three runs of its job open the incident, whose retry has five more", async () => {
  const run = await chain(await model(service("S"), flows(["Start", "S"], ["S", "End"])), throwing);
  const begunAt = run.temporal.now;
  await run.pass(44_000);
  assert.deepEqual(run.snapshot()!.view!.openWaits.map(({ incident }) => incident ?? null), [null]);
  await run.pass(1_000);
  assert.deepEqual([callsByKey(run), run.begun.at(-1)!.at - begunAt], [[5, 5, 5], 45_000]);
  const [wait] = run.snapshot()!.view!.openWaits;
  assert.deepEqual([wait!.incident?.generation, run.snapshot()!.holds], [1, []]);
  run.retry(wait!.id, 1);
  await run.pass(hour);
  assert.deepEqual(callsByKey(run), [5, 5, 5, 5]);
  assert.equal(run.snapshot()!.view!.openWaits[0]!.incident?.generation, 2);
});

test("four errors of a handler stay between it and Temporal, and a Run that must continue as new waits for its answer", async () => {
  const run = await chain(await model(service("S"), user("V"), flows(["Start", "S"], ["S", "V"], ["V", "End"])), (_request, nth) => nth < 5 ? throwing() : success);
  const { revision } = run.snapshot()!;
  run.held.rolls = true;
  await run.pass(14_000);
  assert.deepEqual([run.snapshot()!.revision, run.runs(), run.begun.length], [revision, 1, 4]);
  await run.pass(minute);
  assert.deepEqual([callsByKey(run), run.waits(), run.snapshot()!.holds], [[5], ["V"], []]);
  assert.ok(run.runs() > 1);
});

test("without incidents a handler's fifth error holds its step, and a release permits five more under the same key", async () => {
  const program = await wireProgram("message", [], `${service("S")}${flows(["Start", "S"], ["S", "End"])}`, null, { profile: "bpmn-2.0.2" });
  const run = await chain(program, throwing);
  await run.pass(hour);
  const { holds: [step], firstRunId } = run.snapshot()!;
  assert.deepEqual([step?.reason, step?.received, callsByKey(run)], ["answerRefused", "failure", [5]]);
  assert.equal((await run.release({ life: firstRunId, number: 1, occurrence: step!.occurrence, commandId: "again" })).kind, "released");
  await run.pass(hour);
  assert.deepEqual([run.snapshot()!.holds.map(({ number }) => number), callsByKey(run)], [[2], [10]]);
});

const readableAnswers = { "a success": success, "a business failure without a message": { kind: "businessFailure", code: "x", message: null, outputs: [] } as unknown as EffectResult };
for (const [name, answer] of Object.entries(readableAnswers)) {
  test(`the memory host commits ${name} and a due Timer as the Workflow does, under the Workflow's own command identifiers`, async () => {
    const program = await model(service("S"), user("V"), user("Caught"), `<bpmn:boundaryEvent id="Any" attachedToRef="S"><bpmn:errorEventDefinition/></bpmn:boundaryEvent>`,
      `<bpmn:intermediateCatchEvent id="Wait">${timer("PT1M")}</bpmn:intermediateCatchEvent><bpmn:endEvent id="E2"/>`,
      flows(["Start", "Wait"], ["Wait", "S"], ["S", "V"], ["V", "End"], ["Any", "Caught"], ["Caught", "E2"]));
    const run = await chain(program, () => answer);
    const host = createMemoryProcessHost({ taskQueue: "q", now: () => run.temporal.now });
    await host.start({ workflowId: "W", program, config: { scheduling: "durable" as HostConfig["scheduling"], effectStartToCloseMs: minute, historyEventBudget: null },
      start: { kind: "start", commandId: "start", instanceId: "W", variables: [] } });
    const [due] = run.snapshot()!.view!.openWaits;
    await run.pass(minute);
    const waited = (elementId: string) => ({ commandId: "the test's own", occurrence: { processInstanceId: "W", elementId, activation: 1 } });
    assert.equal((await host.arrive("W", { ...waited("Wait"), kind: "timerFire", logicalTimeMs: firesAt(due)! })).outcome, "committed");
    assert.equal((await host.arrive("W", { ...waited("S"), kind: "effectResult", outcome: answer as unknown as JsonValue })).outcome, "committed");
    assert.deepEqual(await host.publication("W", 0), JSON.parse(JSON.stringify(run.temporal.peek("W", "publication", 0, 100))));
    assert.deepEqual((await host.hostView("W")).view, run.snapshot()!.view);
  });
}

const line = flows(["Start", "T"], ["T", "V"], ["V", "End"]);
const split = `<bpmn:parallelGateway id="Split"/>`;
for (const [where, parts, tasks] of [
  ["before a User Task", [asyncBefore(user("T")), user("V"), line], ["T"]],
  ["after a User Task", [asyncAfter(user("T")), user("V"), line], ["T"]],
  ["after a User Task without an outgoing flow", [asyncAfter(user("T")), split, user("V"), flows(["Start", "Split"], ["Split", "T"], ["Split", "V"], ["V", "End"])], ["T"]],
  ["before a Gateway", [asyncBefore(`<bpmn:exclusiveGateway id="T"/>`), user("V"), line], []],
  ["before each instance of a loop", [instances("T", 2, "asyncBefore"), user("V"), line], ["T", "T"]],
  ["after each instance of a loop", [instances("T", 2, "asyncAfter"), user("V"), line], ["T", "T"]],
] as const) {
  test(`the job ${where} runs without a caller, and the instance goes on`, async () => {
    const run = await chain(await model(...parts), () => success);
    for (const [index, task] of tasks.entries()) {
      await run.pass(minute);
      run.complete(task, index + 1);
      await run.quiet();
    }
    await run.pass(minute);
    assert.deepEqual([run.waits(), run.snapshot()!.halt], [["V"], null]);
  });
}

test("a job due after the Run ends is fired once by a later Run, at the time its retry cycle set, until its incident opens", async () => {
  const run = await chain(await model(split, user("U"), user("V"), `<bpmn:endEvent id="Done"/>`, failingJob("R2/PT1H"),
    flows(["Start", "Split"], ["Split", "Check"], ["Split", "U"], ["U", "V"], ["V", "Done"])), () => success);
  const wait = () => run.snapshot()!.view!.openWaits.find(({ id }) => id.elementId === "Check")!;
  const stood = run.temporal.now;
  await run.pass(minute);
  const due = firesAt(wait())!;
  assert.ok(due >= stood + hour && due < stood + hour + minute, "the first run failed at once");
  run.complete("U");
  await run.rollOver();
  await run.pass(hour);
  assert.deepEqual([run.runs(), firesAt(wait()), wait().incident], [2, undefined, { generation: 1, cancellable: true }]);
  const revision = run.snapshot()!.revision;
  await run.pass(10 * hour);
  assert.equal(run.snapshot()!.revision, revision, "nothing fires a job whose incident is open");
  const retried = run.retry(wait().id, 1);
  await run.quiet();
  assert.equal(retried.answer?.outcome, "committed");
  await run.pass(2 * hour);
  assert.deepEqual([wait().incident?.generation, run.snapshot()!.halt], [2, null], "the person's retry ran once and failed again");
  const ready = run.makeReady(wait().id);
  await run.quiet();
  assert.equal(ready.answer?.outcome, "committed", ready.answer?.code ?? "no answer");
  run.retry(wait().id, 2);
  await run.pass(2 * hour);
  assert.deepEqual([run.waits(), run.snapshot()!.halt], [["V"], null], "the repaired job's run goes on");
});

test("a called definition's job keeps its due time across a rollover and is fired by nothing while its incident is open, until its repaired run goes on", async () => {
  const child = failingJob("R2/PT30S").replaceAll('"End"', '"Left"');
  const run = await chain(await wireProgram("message", [], `${split}<bpmn:callActivity id="Call" calledElement="Child"/><bpmn:endEvent id="Done"/>${user("U")}${user("V")}${
    flows(["Start", "Split"], ["Split", "Call"], ["Split", "U"], ["U", "Done"], ["Call", "V"], ["V", "End"])}`, null,
    { beside: `<bpmn:process id="Child" isExecutable="true" camunda:historyTimeToLive="P1D"><bpmn:startEvent id="Begin"/>${child}<bpmn:endEvent id="Left"/><bpmn:sequenceFlow id="Go" sourceRef="Begin" targetRef="Check"/></bpmn:process>` }), () => success);
  const job = () => run.snapshot()!.view!.openWaits.find(({ id }) => id.elementId === "Check")!;
  await run.pass(1_000);
  const due = firesAt(job())!;
  assert.deepEqual([job().id.role, due > run.temporal.now], ["job", true], "the first run failed");
  run.complete("U");
  await run.rollOver();
  await run.quiet();
  assert.deepEqual([run.runs(), firesAt(job())], [2, due]);
  await run.pass(due - run.temporal.now + 1);
  const opened = run.snapshot()!.revision;
  await run.pass(minute);
  assert.deepEqual([firesAt(job()), job().incident?.generation, run.snapshot()!.revision], [undefined, 1, opened]);
  run.retry(job().id, 1);
  await run.pass(minute);
  assert.equal(job().incident?.generation, 2, "the retry is one run, which failed");
  run.makeReady(job().id);
  await run.quiet();
  run.retry(job().id, 2);
  await run.pass(minute);
  assert.deepEqual([run.waits(), run.snapshot()!.halt], [["V"], null]);
});

test("the 32 failed effects that wait for their next runs sleep beside 64 Timers, and every one of them goes on", async () => {
  const [effects, timers] = [Array.from({ length: 32 }, (_, index) => `S${String(index)}`), Array.from({ length: 64 }, (_, index) => `T${String(index)}`)];
  const runs = new Map<string, number>();
  const run = await chain(await model(split, `<bpmn:parallelGateway id="Then"/><bpmn:parallelGateway id="Join"/>`, user("U"), user("V"), ...effects.map((id) => retried(id, "PT1H")),
    ...timers.map((id) => `<bpmn:intermediateCatchEvent id="${id}">${timer("PT1H")}</bpmn:intermediateCatchEvent>`),
    flows(["Start", "Split"], ["Split", "U"], ["U", "Then"], ...effects.flatMap((id) => [["Split", id], [id, "Join"]] as const),
      ...timers.flatMap((id) => [["Then", id], [id, "Join"]] as const), ["Join", "V"], ["V", "End"])), ({ occurrence: { elementId } }) => {
    runs.set(elementId, (runs.get(elementId) ?? 0) + 1);
    return runs.get(elementId) === 1 ? technicalFailure : success;
  });
  assert.equal(run.temporal.sleeping("W"), 32);
  const completed = run.complete("U");
  await run.quiet();
  assert.deepEqual([completed.answer?.outcome, run.temporal.sleeping("W")], ["committed", 96], "the delayed runs count as Activities, not towards the 64");
  await run.pass(2 * hour);
  assert.deepEqual([run.waits(), run.snapshot()!.halt, new Set(runs.values())], [["V"], null, new Set([2])]);
});

test("a job's failed run without a retry cycle is due again at once, so three runs open its incident", async () => {
  const run = await chain(await model(failingJob(null), flows(["Start", "Check"])), () => success);
  const before = run.snapshot()!.revision;
  await run.pass(minute);
  const { view, revision, halt } = run.snapshot()!;
  assert.deepEqual([view!.openWaits.map(({ incident }) => incident?.generation), revision > before, halt], [[1], true, null]);
});

test("jobs queued together with one due time run in the order they were queued", async () => {
  const run = await chain(await model(split, ...["C", "A", "B"].map((id) => asyncBefore(user(id))), user("V"),
    flows(["Start", "Split"], ["Split", "C"], ["Split", "A"], ["Split", "B"], ["Split", "V"], ["V", "End"])), () => success);
  await run.pass(minute);
  const page = run.temporal.peek("W", "publication", 0, 100) as { readonly execution: readonly { readonly commandId: string }[] };
  assert.deepEqual(page.execution.map(({ commandId }) => /^host:timer:\["W","(\w)"/u.exec(commandId)?.[1]).filter((id) => id !== undefined), ["C", "A", "B"]);
});

test("under a profile without incidents a job whose run fails is held, as a Timer whose firing fails is", async () => {
  const failing = failingJob(null, readyPresent);
  const program = (parts: string): Promise<JsonValue> => wireProgram("message", [], parts, null, { profile: "bpmn-2.0.2" });
  const job = await chain(await program(`${failing}${flows(["Start", "Check"])}`), () => success);
  const fired = await chain(await program(`<bpmn:intermediateCatchEvent id="Wait">${timer("PT1S")}</bpmn:intermediateCatchEvent>${
    failing.replace(' camunda:asyncBefore="true"', "")}${flows(["Start", "Wait"], ["Wait", "Check"])}`), () => success);
  for (const run of [job, fired]) {
    await run.pass(minute);
    assert.deepEqual([run.result(), run.snapshot()!.halt, run.temporal.sleeping("W")], [null, null, 0]);
    assert.deepEqual(run.snapshot()!.holds.map(({ reason, received }) => [reason, received]), [["stepFailed", "none"]]);
  }
});
