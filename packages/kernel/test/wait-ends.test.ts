/**
 * How a wait ends, as the host view states it (`Kernel.Closing`): the one source a host arms, starts and awaits work by. One
 * instance holds a wait of every kind; each piece of work the host does then fails until its incident opens, whose wait a
 * command ends, so it names no work. Each run goes through lean-paired.ts, so the Lean kernel answers it too.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, runStimuli } from "./lean-paired.ts";

import {
  activity, base, catchEvent, condition, duration, end, flow, gateway, message, model, serviceWork, simpleBoolean, start, userWork, wired, withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const never = simpleBoolean(false);
const unmet = { condition: { payload: { ...((condition().condition as Json).payload as Json), condition: never } } };
const id = (elementId: string, role?: string): Json => ({ processInstanceId: "I", elementId, activation: 1, ...(role === undefined ? {} : { role }) });
const timer = id("Timer"), job = id("Job", "job"), effect = id("Effect");

/** `Start`, then at once a User Task, a Message, a condition that holds never, a Timer, a job and an effect; the Timer's and the job's run fail. */
const waits = (): Json => wired(model([
  start("Start"), gateway("Split", "parallel"), activity("Task", userWork()), catchEvent("Message", message()), catchEvent("Condition", unmet),
  catchEvent("Timer", duration("PT2S")), activity("Check", "none"), activity("Job", "none", { asyncBefore: true }), activity("Effect", serviceWork()),
  ...["E1", "E2", "E3", "E4", "E5", "E6", "E7", "E8"].map((name) => end(name)),
], [
  flow("f0", "Start", "Split"),
  ...["Task", "Message", "Condition", "Timer", "Job", "Effect"].map((name) => flow(`to${name}`, "Split", name)),
  flow("f1", "Task", "E1"), flow("f2", "Message", "E2"), flow("f3", "Condition", "E3"), flow("f4", "Effect", "E4"), flow("f5", "Timer", "Check"),
  flow("f6", "Check", "E5", never), flow("f7", "Check", "E6", never), flow("f8", "Job", "E7", never), flow("f9", "Job", "E8", never),
])(withOptions(base(), { continuationFailure: "incident", technicalFailure: "incident" })));

const ends = (stimuli: readonly Json[]): ReadonlyArray<Readonly<Record<string, unknown>>> => {
  const decoded = decodeProgram(waits());
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const run = runStimuli(decoded.value, [{ kind: "start", commandId: "start", instanceId: "I", variables: [] }, ...stimuli]) as Json;
  return (run.hostViews as Json[]).map((view) =>
    Object.fromEntries((view.openWaits as Json[]).map((wait) => [(wait.id as Json).elementId as string, wait.ends])));
};

const fired = (commandId: string, occurrence: Json, atMs: number): Json => ({ kind: "timerFire", commandId, occurrence, logicalTimeMs: atMs, at: atMs });
const failed = (commandId: string): Json => ({ kind: "effectResult", commandId, occurrence: effect, outcome: { kind: "technicalFailure" } });
const command = { by: "caller", input: "command" };

test("a wait states how it ends: by a write, by a caller's input, or by the host's own work, when it is due and which attempt it is", () => {
  const [open] = ends([]);
  assert.deepEqual(open, {
    Task: command,
    Message: { by: "caller", input: "deliver" },
    Condition: { by: "write" },
    Timer: { by: "host", input: "timerFire", dueMs: 2000, failures: 0, retries: null },
    Job: { by: "host", input: "timerFire", dueMs: 0, failures: 0, retries: null },
    Effect: { by: "host", input: "effectResult", effect: { protocol: "http", operation: "get", arguments: [], failures: 0, retries: null, dueMs: null } },
  });
});

test("a failed run leaves the next attempt, and the last one a wait that asks the host for nothing until a command retries it", () => {
  for (const [name, occurrence, fail] of [
    ["Timer", timer, (nth: number) => fired(`t${nth}`, timer, 2000)], ["Job", job, (nth: number) => fired(`j${nth}`, job, 0)], ["Effect", effect, (nth: number) => failed(`e${nth}`)],
  ] as const) {
    const retry = { kind: "command", commandId: "retry", occurrence, action: { kind: "retryIncident", generation: 1 } };
    const views = ends([fail(1), fail(2), fail(3), retry]).map((view) => view[name] as Json);
    const attempt = (closing: Json): unknown[] => { const work = (closing.effect ?? closing) as Json; return [closing.by, work.failures, work.retries]; };
    assert.deepEqual(views.map(attempt), [["host", 0, null], ["host", 0, 2], ["host", 0, 1], ["caller", undefined, undefined], ["host", 1, 1]], name);
    assert.deepEqual(views[3], command, name);
  }
});
