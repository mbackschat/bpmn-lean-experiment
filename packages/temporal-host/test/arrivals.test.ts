/**
 * What the host itself brings a chain, over the compiled Workflow, Activities and client on the stand-in for Temporal
 * (`temporal-stand-in.ts`). A wait for a retry's due time is no work under way, so a Run that must continue as new does
 * not wait for it, and the retry runs once, at the time first set.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { EffectRequest } from "../src/host-machine.ts";
import type { CommandResult, HostConfig, HostSnapshot, ProcessResult } from "../src/host-contract.ts";
import type { EffectResult, JsonValue } from "../src/port.ts";
import { retryBeside } from "./fixtures/service-tasks.ts";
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
const technicalFailure = { kind: "technicalFailure" } as unknown as EffectResult;

interface Begun {
  readonly element: string;
  readonly key: string;
  readonly at: number;
}

/**
 * One instance `W` of `program` on durable scheduling. `handle` answers its effects; `behind` is how far the clock the
 * Workflow and its Activities read lags the server's; once `rolls` is set, every task says to continue as new.
 */
async function chain(program: JsonValue, handle: (request: EffectRequest, nth: number) => EffectResult | Promise<EffectResult>, pick: Scheduler["pick"] = inOrder.pick) {
  const held = { behind: 0, rolls: false };
  const begun: Begun[] = [];
  const temporal: TemporalStandIn = new TemporalStandIn({
    workflows: { runProcess: createRunProcess(kernelPort, populationPort) },
    activities: { ...createHostActivities({ scriptTimeoutMs: 1_000, effects: async (request) => {
      begun.push({ element: request.occurrence.elementId, key: request.key, at: temporal.now });
      return handle(request, begun.filter(({ element }) => element === request.occurrence.elementId).length);
    } }) },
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
  const started = send(() => client.start({ workflowId: "W", program, config, start: { kind: "start", commandId: "start", instanceId: "W", variables: [] } }));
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

const failsFirst = (element: string) => ({ occurrence }: EffectRequest, nth: number): EffectResult =>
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
