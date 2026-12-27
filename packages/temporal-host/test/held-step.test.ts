/**
 * The spike of a held step on the stand-in: a refused arrival rests under a number, a release uses its permission in the
 * turn that takes it, and neither a drain, a lagging clock, an outstanding registration nor a Run without a first task
 * makes the released work run twice or wait again.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { HandlerRequest } from "../src/activities.ts";
import type { CommandResult, HeldStep, HoldRelease, HostConfig, HostSnapshot } from "../src/host-contract.ts";
import type { EffectResult, JsonValue } from "../src/port.ts";
import { wireProgram } from "./fixtures/boundary-sequence.ts";
import { failingJob, flows, readyPresent, retryBeside } from "./fixtures/service-tasks.ts";
import { TemporalStandIn, inOrder } from "./temporal-stand-in.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { createRunProcess } = await load("workflow-host") as typeof import("../src/workflow-host.ts");
const { createHostActivities } = await load("activities") as typeof import("../src/activities.ts");
const { kernelPort } = await load("kernel-port") as typeof import("../src/kernel-port.ts");
const { populationPort } = await load("population-port") as typeof import("../src/population-port.ts");
const { ProcessClient } = await load("client") as typeof import("../src/client.ts");

const minute = 60_000;
const hour = 60 * minute;
const success = { kind: "success", outputs: [] } as unknown as EffectResult;
const technicalFailure = { kind: "technicalFailure" } as unknown as EffectResult;
const unreadable = { kind: "success", outputs: "no list" } as unknown as EffectResult;

type Sent = { answer: CommandResult | null };

async function chain(program: JsonValue, slow: (nth: number) => EffectResult | Promise<EffectResult>,
  registerPopulation: (() => Promise<{ readonly kind: "current" }>) | null = null) {
  const held = { behind: 0, rolls: false, first: "" };
  const calls: { readonly key: string; readonly at: number }[] = [];
  const temporal: TemporalStandIn = new TemporalStandIn({
    workflows: { runProcess: createRunProcess(kernelPort, populationPort) },
    activities: { ...createHostActivities({ scriptTimeoutMs: 1_000, effects: (request: HandlerRequest, { idempotencyKey }) => {
      if (request.occurrence.elementId !== "Slow") return Promise.resolve(success);
      calls.push({ key: idempotencyKey, at: temporal.now });
      return Promise.resolve(slow(calls.length));
    } }), ...(registerPopulation === null ? {} : { registerPopulation }) },
    scheduler: { ...inOrder, suggests: () => held.rolls, pick: (open) => {
      const preferred = held.first === "" ? -1 : open.findIndex(({ label }) => label.startsWith(held.first));
      return preferred < 0 ? inOrder.pick(open) : preferred;
    } },
    clock: () => temporal.now - held.behind,
  });
  const client = new ProcessClient(temporal.client(), "q");
  const send = (call: () => Promise<unknown>): Sent => {
    const sent: Sent = { answer: null };
    void temporal.as("a client", call).then((value) => { sent.answer = value as CommandResult; });
    return sent;
  };
  const quiet = (): Promise<boolean> => temporal.settle(undefined, { patient: false });
  const snapshot = (): HostSnapshot => JSON.parse((temporal.peek("W", "hostView", 0) as { readonly text: string }).text) as HostSnapshot;
  const holds = (): readonly HeldStep[] => {
    assert.equal(temporal.run("W")!.taskFailure, null, "no Workflow Task fails");
    return snapshot().holds ?? [];
  };
  const config: HostConfig = { scheduling: "durable" as HostConfig["scheduling"], effectStartToCloseMs: minute, historyEventBudget: null };
  const started = send(() => client.start({ workflowId: "W", program, config, ...(registerPopulation === null ? {} : { population: { population: "P", deploymentId: 1 } }),
    start: { kind: "start", commandId: "start", instanceId: "W", variables: [] } }));
  await quiet();
  assert.equal(started.answer?.outcome, "committed", started.answer?.code ?? "no answer");
  return {
    temporal, held, calls, quiet, snapshot, holds,
    complete: (elementId: string) => send(() => client.command("W", { kind: "command", commandId: `complete ${elementId}`,
      occurrence: { processInstanceId: "W", elementId, activation: 1 }, action: { kind: "completeUserTask", values: [] } })),
    /** Releases `step` as the person `commandId` does; the same twice is one Update sent again. */
    release: (step: HeldStep, commandId = "release") => send(() => {
      const release: HoldRelease = { firstRunId: temporal.run("W")!.info.firstExecutionRunId, number: step.number, occurrence: step.occurrence, commandId };
      return temporal.client().workflow.getHandle("W").executeUpdate("releaseHold", { args: [release], updateId: `input-sha256:${commandId}` });
    }),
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
  assert.deepEqual([step.number, step.work, run.calls.length, run.snapshot().halt], [1, "effect", 2, null]);
  return { run, step };
}

function gate(): { readonly passed: Promise<EffectResult>; readonly open: () => void } {
  const { promise, resolve } = Promise.withResolvers<EffectResult>();
  return { passed: promise, open: () => { resolve(success); } };
}

test("a hold crosses into the next Run, where a release that came before its first task starts the delayed effect at once though the clock reads less than its due time", async () => {
  const { run, step } = await heldSlow(() => success);
  run.held.behind = 5 * minute;
  run.held.rolls = true;
  run.complete("U");
  assert.ok(await run.temporal.settle(() => run.runs() === 2, { patient: false }), "a hold does not keep the Run");
  run.held.rolls = false;
  run.held.first = "releaseHold";
  const sent = run.release(step);
  assert.ok(await run.temporal.settle(() => run.temporal.run("W")!.updates.size === 1, { patient: false }));
  assert.equal(run.temporal.run("W")!.begun, false, "the release waits for the Run's first task");
  run.held.first = "";
  const at = run.temporal.now;
  await run.quiet();
  assert.equal(sent.answer?.outcome, "committed");
  assert.deepEqual([run.calls.length, run.calls[2]?.at], [3, at], "it does not wait for its delay again");
  assert.deepEqual([run.calls[1]!.key === run.calls[2]!.key, run.calls[0]!.key === run.calls[1]!.key], [true, false]);
  assert.deepEqual([run.schedules(step.key), run.holds()], [[1, 1], []]);
  await run.pass(hour);
  assert.equal(run.calls.length, 3);
});

test("a hold rests: no plan starts it, whatever commits beside it", async () => {
  const { run, step } = await heldSlow(() => success);
  run.complete("U");
  await run.pass(hour);
  assert.deepEqual([run.calls.length, run.holds().map(({ number }) => number), run.temporal.sleeping("W")], [2, [1], 0]);
  assert.deepEqual(run.schedules(step.key), [1]);
});

test("a Run told to continue as new waits for a released effect, whose Update answered long before, and the next Run answers its repeat the same", async () => {
  const third = gate();
  const { run, step } = await heldSlow(() => third.passed);
  const first = run.release(step);
  await run.quiet();
  assert.deepEqual([first.answer?.outcome, run.calls.length], ["committed", 3]);
  run.held.rolls = true;
  const [late, sibling] = [run.release(step, "another"), run.complete("U")];
  await run.quiet();
  assert.deepEqual([late.answer?.outcome, late.answer?.code, sibling.answer?.outcome], ["rejected", "hold-over", "committed"]);
  assert.equal(run.runs(), 1, "the drain waits for the released effect");
  third.open();
  assert.ok(await run.temporal.settle(() => run.runs() === 2, { patient: false }));
  run.held.rolls = false;
  await run.quiet();
  const again = run.release(step);
  await run.quiet();
  assert.ok((sibling.answer?.revision ?? 0) > (first.answer?.revision ?? 0), "the publication went on in between");
  assert.deepEqual(again.answer, first.answer);
  assert.deepEqual([run.schedules(step.key), run.calls.length], [[2, 0], 3]);
});

test("a deadline withdraws a released effect, and the draining Run then continues as new without it", async () => {
  const third = gate();
  const { run, step } = await heldSlow(() => third.passed, "PT3M");
  run.release(step);
  await run.quiet();
  run.held.rolls = true;
  await run.pass(3 * minute);
  assert.equal(run.runs(), 2);
  run.held.rolls = false;
  third.open();
  await run.pass(hour);
  assert.deepEqual([run.schedules(step.key), run.calls.length, run.holds()], [[2, 0], 3, []]);
  assert.ok(!run.snapshot().view!.openWaits.some(({ id }) => id.elementId === "Slow"));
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
  assert.deepEqual([step?.number, step?.work, run.snapshot().halt], [1, "timer", null]);
  const sibling = run.complete("U");
  await run.quiet();
  const before = run.snapshot().revision;
  const [first, second] = [run.release(step!), run.release(step!, "another")];
  await run.quiet();
  assert.deepEqual([sibling.answer, asked], [null, 2], "the registration is outstanding");
  assert.deepEqual([first.answer, second.answer?.code], [{ outcome: "committed", code: null, revision: before }, "hold-over"],
    "a release waits for no registration, and one that is refused again advances no publication");
  run.complete("V");
  await run.quiet();
  registration.open();
  await run.pass(hour);
  assert.deepEqual([run.holds().map(({ number, key }) => [number, key]), run.temporal.sleeping("W")], [[[2, step!.key]], 0]);
  assert.ok(run.snapshot().view!.openWaits.some(({ id }) => id.elementId === "T"), "the sibling went on");
});
