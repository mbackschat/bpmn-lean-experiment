/**
 * What the host itself brings a chain, over the compiled Workflow, Activities and client on the stand-in for Temporal
 * (`temporal-stand-in.ts`). A wait for a retry's due time is no work under way, so a Run that must continue as new does
 * not wait for it, and the retry runs once, at the time first set. The host's instant is never before the state's logical
 * time, whatever clock a Run is served by; and an arrival is dropped only when its wait is gone, any other the kernel
 * refuses halting the instance with its code. A handler's answer the kernel cannot read ends in its Activity, whose failure
 * for good is an arrival like the others.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { HandlerRequest } from "../src/activities.ts";
import type { CommandResult, HostConfig, HostSnapshot, ProcessResult } from "../src/host-contract.ts";
import type { EffectResult, JsonValue } from "../src/port.ts";
import { wireProgram } from "./fixtures/boundary-sequence.ts";
import { flows, model, retryBeside, service, timer, user } from "./fixtures/service-tasks.ts";
import { TemporalStandIn, inOrder, type Scheduler } from "./temporal-stand-in.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { createRunProcess } = await load("workflow-host") as typeof import("../src/workflow-host.ts");
const { createHostActivities } = await load("activities") as typeof import("../src/activities.ts");
const { kernelPort } = await load("kernel-port") as typeof import("../src/kernel-port.ts");
const { populationPort } = await load("population-port") as typeof import("../src/population-port.ts");
const { ProcessClient } = await load("client") as typeof import("../src/client.ts");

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
 * `registering`, `W` belongs to a population whose ingress answers a registration as it does.
 */
async function chain(program: JsonValue, handle: (request: HandlerRequest, nth: number) => EffectResult | Promise<EffectResult>, pick: Scheduler["pick"] = inOrder.pick,
  registering: (() => Promise<{ readonly kind: "current" }>) | null = null) {
  const held = { behind: 0, rolls: false };
  const begun: Begun[] = [];
  const temporal: TemporalStandIn = new TemporalStandIn({
    workflows: { runProcess: createRunProcess(kernelPort, populationPort) },
    activities: { ...createHostActivities({ scriptTimeoutMs: 1_000, effects: async (request, { idempotencyKey }) => {
      begun.push({ element: request.occurrence.elementId, key: idempotencyKey, at: temporal.now });
      return handle(request, begun.filter(({ element }) => element === request.occurrence.elementId).length);
    } }), ...(registering === null ? {} : { registerPopulation: registering }) },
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
  const complete = (elementId: string) => send(() => client.command("W", { kind: "command", commandId: `complete ${elementId}`,
    occurrence: { processInstanceId: "W", elementId, activation: 1 }, action: { kind: "completeUserTask", values: [] } }));
  const snapshot = (): HostSnapshot | null => {
    const page = temporal.peek("W", "hostView", 0) as { readonly text: string } | undefined;
    return page === undefined ? null : JSON.parse(page.text) as HostSnapshot;
  };
  const config: HostConfig = { scheduling: "durable" as HostConfig["scheduling"], effectStartToCloseMs: minute, historyEventBudget: null };
  const started = send(() => client.start({ workflowId: "W", program, config, ...(registering === null ? {} : { population: { population: "P", deploymentId: 1 } }), start: { kind: "start", commandId: "start", instanceId: "W", variables: [] } }));
  /** Lets everything happen that needs no time to pass. */
  const quiet = (): Promise<boolean> => temporal.settle(undefined, { patient: false });
  await quiet();
  assert.equal(started.answer?.outcome, "committed");
  return {
    temporal, held, begun, complete, quiet, snapshot,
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

test("a population's delivery reaches a state whose logical time the next Run's clock has not reached", async () => {
  const program = await wireProgram("message", ["M"], `${user("U")}<bpmn:intermediateCatchEvent id="Wait"><bpmn:messageEventDefinition messageRef="M"/></bpmn:intermediateCatchEvent>${
    user("V")}${flows(["Start", "U"], ["U", "Wait"], ["Wait", "V"], ["V", "End"])}`);
  const run = await behindItsState(program);
  const { command } = populationPort.decodeCommand("publish", { kind: "publish", commandId: "m", address: { name: "M" }, criteria: [], variables: [], mode: "any" });
  const decoded = kernelPort.decodeProgram(program);
  const state = JSON.parse((run.temporal.peek("W", "state", 0) as { readonly text: string }).text) as JsonValue;
  const scan = populationPort.messageReceivers(decoded, kernelPort.decodeState(decoded, state), populationPort.publication(command));
  assert.ok(scan.kind === "receivers" && scan.receivers.length === 1);
  const [target, channel] = scan.receivers[0]!;
  void run.temporal.as("the ingress", () => run.temporal.client().workflow.getHandle("W").executeUpdate("populationDeliver",
    { args: [{ deliveryId: "m#1", delivery: populationPort.messageDelivery(command, target, channel) }] }));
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

test("a result the kernel rejects while its wait is open halts the instance with the kernel's code, never silently", async () => {
  // The value domain takes Strings of up to 1,024 bytes (`Bounds.textBytes`).
  const tooLong = { kind: "success", outputs: [text("report", "x".repeat(2_000))] } as unknown as EffectResult;
  const run = await chain(await model(service("S"), user("V"), flows(["Start", "S"], ["S", "V"], ["V", "End"])), () => tooLong);
  const result = run.result();
  assert.ok(result?.kind === "halted", `the instance stands at ${run.waits().join()}`);
  assert.deepEqual([result.halt.commandId, result.halt.outcome, result.halt.code], [`host:effect:${JSON.stringify(["W", "S", 1, 0, null])}`, "rejected", "value-outside-domain"]);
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

test("an effect's failure for good waits its turn behind a Timer while a registration is slow", async () => {
  const program = await wireProgram("message", ["M"], [`<bpmn:parallelGateway id="Split"/><bpmn:endEvent id="E2"/><bpmn:endEvent id="E3"/>`, user("U"), user("Late"), service("S"),
    `<bpmn:intermediateCatchEvent id="Wait"><bpmn:messageEventDefinition messageRef="M"/></bpmn:intermediateCatchEvent>`,
    `<bpmn:boundaryEvent id="Deadline" attachedToRef="S">${timer("PT30S")}</bpmn:boundaryEvent>`,
    flows(["Start", "Split"], ["Split", "U"], ["U", "Wait"], ["Wait", "End"], ["Split", "S"], ["S", "E2"], ["Deadline", "Late"], ["Late", "E3"])].join(""));
  const run = await chain(program, answers(unreadable, 40_000), inOrder.pick, () => new Promise((answer) => { setTimeout(() => { answer({ kind: "current" }); }, 20_000); }));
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

test("a handler's result the kernel cannot read ends its Activity for good, and the instance halts with the reason", async () => {
  const run = await chain(await model(service("S"), user("V"), flows(["Start", "S"], ["S", "V"], ["V", "End"])), () => unreadable);
  const result = run.result();
  assert.ok(result?.kind === "halted");
  assert.equal(result.halt.outcome, "hostFailure");
  assert.match(result.halt.code, /^malformed-effect-result: /u);
});
