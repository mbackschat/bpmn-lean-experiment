/**
 * A Timer firing whose closure cannot go on reads `ContinuationFailure`: rolled back with the state before it under
 * `rolledBack`, the Timer still open at its deadline (PC-TIMER-03), and under `incident` a failure of the Timer's job,
 * which CIB runs the firing in (CIB-EXT-0026): the input commits the job's lowered retries, the Timer stays open at its
 * deadline, and its third failure opens its incident in place of its firing. A cycle's failed Timer arms its next
 * occurrence at once and never again (`RepeatingFailedJobListener`). The witnesses reach the failure through a Task none
 * of whose conditioned outgoing flows holds until `go` is set (CIB-INT-0012).
 */
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

import { decodeProgram, runScenario } from "./lean-paired.ts";

import { activity, boundary, cycle, userWork } from "./admission-refusal-support.ts";

type Json = Record<string, unknown>;

const slice = JSON.parse(readFileSync(new URL("./fixtures/simple-boolean.program.json", import.meta.url), "utf8")) as Json;

const header = (id: string, sourceType: string): Json => ({ id, origin: { definition: null, sourceId: id }, sourceType, parent: null });
const eventEnvelope: Json = { asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], inputs: [], outputs: [], priorities: { job: null, task: null }, listeners: [] };
const end = (id: string, incoming: string): Json => ({
  event: { header: header(id, "endEvent"), payload: { role: { throw: { record: "none" } }, placement: "finish", incoming: [incoming], outgoing: [], alternativeThrows: [], definitionRefs: [], envelope: eventEnvelope } },
});
const start = (outgoing: string): Json => ({
  start: { header: header("Start", "startEvent"), payload: { subscription: null, outgoing: [outgoing], initiator: null, form: { key: null, fields: [], ref: null }, envelope: eventEnvelope } },
});
const flow = (id: string, source: string, target: string, condition: Json | null = null): Json => ({ id, source, target, condition, immediate: true, listeners: [] });

/** `Check`, a work-less Task that leaves to `End_Go` once `go` is set and never to `End_Never`. */
const check = (incoming: string): Json[] => [
  {
    activity: {
      header: header("Check", "task"),
      payload: {
        work: "none",
        envelope: {
          incoming: [incoming], outgoing: ["To_Go", "To_Never"], inputs: [], outputs: [], boundaries: [], multiInstance: null,
          compensationHandlers: [], compensationAssociations: [], forCompensation: false, defaultFlow: null, asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], standardLoop: null, priorities: { job: null, task: null }, listeners: [],
        },
      },
    },
  },
  end("End_Go", "To_Go"),
  end("End_Never", "To_Never"),
];
const checkFlows = [
  flow("To_Go", "Check", "End_Go", { simpleBoolean: { body: { isPresent: { name: "go" } } } }),
  flow("To_Never", "Check", "End_Never", { simpleBoolean: { body: { literal: { value: false } } } }),
];

/** Under `continuationFailure`, with the incident's process cancellation and the CIB write that creates `go`. */
const options = (continuationFailure: string): Json =>
  ({ ...(slice.options as Json), branchSchedule: "declarationDepthFirst", continuationFailure, incidentProcessCancellation: true, undeclaredWrite: "atInstanceRoot" });

/** `Start → Timer → Check`, an intermediate catch Timer due after two seconds. */
const single = (continuationFailure: string): Json => ({
  ...slice,
  options: options(continuationFailure),
  elements: [
    start("To_Timer"),
    {
      event: {
        header: header("Timer", "intermediateCatchEvent"),
        payload: {
          role: { catch: { subscription: { trigger: { timer: { payload: { schedule: { duration: { value: { literal: { value: "PT2S" } } } }, exclusive: null } } }, outputs: [], alternatives: [], parallelMultiple: false, definitionRefs: [], dataOutputs: [] } } },
          placement: "intermediate", incoming: ["To_Timer"], outgoing: ["To_Check"], alternativeThrows: [], definitionRefs: [], envelope: eventEnvelope,
        },
      },
    },
    ...check("To_Check"),
  ],
  flows: [flow("To_Timer", "Start", "Timer"), flow("To_Check", "Timer", "Check"), ...checkFlows],
});

/** `Start → Review → End`, the User Task `Review` carrying the non-interrupting boundary `Cycle` (`R3/PT10S`) to `Check`. */
const cyclic = (): Json => ({
  ...slice,
  options: options("incident"),
  elements: [
    start("To_Review"),
    activity("Review", userWork(), { incoming: ["To_Review"], outgoing: ["To_End"], boundaries: [boundary("Cycle", cycle("R3/PT10S"), { interrupting: false, outgoing: ["To_Check"] })] }),
    end("End", "To_End"),
    ...check("To_Check"),
  ],
  flows: [flow("To_Review", "Start", "Review"), flow("To_End", "Review", "End"), flow("To_Check", "Cycle", "Check"), ...checkFlows],
});

const instance = "I";
const at = (elementId: string, activation: number): Json => ({ processInstanceId: instance, elementId, activation });
const fire = (commandId: string, occurrence: Json, logicalTimeMs: number, at = logicalTimeMs): Json =>
  ({ kind: "timerFire", commandId, occurrence, logicalTimeMs, at });
const command = (commandId: string, occurrence: Json, action: Json): Json => ({ kind: "command", commandId, occurrence, action });
const setGo = (occurrence: Json): Json =>
  command("set-go", occurrence, { kind: "setVariables", values: [{ name: "go", value: { kind: "boolean", value: true } }] });

/** Each command's outcome and, after it, the open waits of `element` as the host view publishes them. */
function journey(program: Json, element: string, stimuli: readonly Json[]): Array<[string, unknown, Json[]]> {
  const decoded = decodeProgram(program);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const begin = { kind: "start", commandId: "start", instanceId: instance, variables: [] };
  const trace = (runScenario(program, { kind: "scenario", id: "timer-job-failure", stimuli: [begin, ...stimuli] }) as { trace: Json[] }).trace;
  const rows: Array<[string, unknown, Json[]]> = [];
  for (const [index, entry] of trace.entries()) {
    if (entry["kind"] !== "command" || entry["commandId"] === "start") continue;
    const state = trace[index + 1];
    const waits = state?.["kind"] === "state" ? (state["openWaits"] as Json[]) : [];
    const outcome = entry["code"] === undefined ? entry["outcome"] : `${entry["outcome"] as string} ${entry["code"] as string}`;
    rows.push([entry["commandId"] as string, outcome, waits.filter((wait) => (wait["id"] as Json)["elementId"] === element)]);
  }
  return rows;
}

const detailOf = (wait: Json | undefined): Json => (wait?.["detail"] ?? {}) as Json;

test("a Timer firing whose closure cannot go on rolls back under ContinuationFailure.rolledBack", () => {
  const rows = journey(single("rolledBack"), "Timer", [fire("fire-1", at("Timer", 1), 2000)]);
  assert.deepEqual(rows.map(([id, outcome, waits]) => [id, outcome, waits.map((wait) => detailOf(wait)["kind"])]),
    [["fire-1", "rolledBack activity-no-outgoing-flow", ["timer"]]]);
});

test("a failing Timer fails its job, whose third failure opens the Timer's incident in place of its firing", () => {
  const timer = at("Timer", 1);
  const rows = journey(single("incident"), "Timer", [
    fire("fire-1", timer, 2000), fire("fire-2", timer, 2000), fire("fire-3", timer, 2000), fire("fire-4", timer, 2000),
  ]);
  assert.deepEqual(rows.map(([id, outcome, waits]) => [id, outcome, waits.map((wait) => [detailOf(wait)["kind"], wait["input"]])]), [
    ["fire-1", "committed", [["timer", "timerFire"]]],
    ["fire-2", "committed", [["timer", "timerFire"]]],
    ["fire-3", "committed", [["incident", "command"]]],
    // CIB-LIM-0133: the Timer exists, so its firing is refused as a held job's is, never as an unknown Timer.
    ["fire-4", "rejected job-retries-exhausted", [["incident", "command"]]],
  ]);
  assert.deepEqual(rows[0]![2][0], { id: timer, definition: null, input: "timerFire", detail: { kind: "timer", deadlineMs: 2000, recurrence: null } });
  assert.deepEqual(rows[2]![2][0], {
    id: timer, definition: null, input: "command",
    detail: { kind: "incident", timer: { deadlineMs: 2000, recurrence: null }, generation: 1, cancellable: true },
  });
});

test("a retry of a Timer's incident resolves it for one more firing, whose failure opens the next generation", () => {
  const timer = at("Timer", 1);
  const rows = journey(single("incident"), "Timer", [
    fire("fire-1", timer, 2000), fire("fire-2", timer, 2000), fire("fire-3", timer, 2000),
    command("stale", timer, { kind: "retryIncident", generation: 2 }),
    command("retry", timer, { kind: "retryIncident", generation: 1 }), fire("fire-4", timer, 2000),
  ]);
  assert.deepEqual(rows.slice(3).map(([id, outcome, waits]) => [id, outcome, detailOf(waits[0])["kind"], detailOf(waits[0])["generation"]]), [
    ["stale", "rejected incident-generation-stale", "incident", 1],
    ["retry", "committed", "timer", undefined],
    ["fire-4", "committed", "incident", 2],
  ]);
});

test("a failed Timer that later fires without failure completes as a Timer does", () => {
  const timer = at("Timer", 1);
  const rows = journey(single("incident"), "Timer", [fire("fire-1", timer, 2000), setGo(timer), fire("fire-2", timer, 2000)]);
  assert.deepEqual(rows.map(([id, outcome, waits]) => [id, outcome, waits.length]), [
    ["fire-1", "committed", 1], ["set-go", "committed", 1], ["fire-2", "committed", 0],
  ]);
});

test("a cycle Timer's failure arms its next occurrence at once, and no later firing of the failed Timer arms another", () => {
  const rows = journey(cyclic(), "Cycle", [
    fire("first-fails", at("Cycle", 1), 10_000),
    fire("first-fails-again", at("Cycle", 1), 10_000),
    fire("second-fails", at("Cycle", 2), 20_000),
    setGo(at("Review", 1)),
    fire("first-fires", at("Cycle", 1), 10_000, 20_000),
    fire("second-fires", at("Cycle", 2), 20_000),
    fire("third-fires", at("Cycle", 3), 30_000),
  ]);
  const timers = (waits: Json[]): Array<[unknown, unknown, unknown]> => waits.map((wait) => {
    const detail = detailOf(wait);
    return [(wait["id"] as Json)["activation"], detail["deadlineMs"], (detail["recurrence"] as Json | null)?.["remaining"]];
  });
  assert.deepEqual(rows.map(([id, outcome, waits]) => [id, outcome, timers(waits)]), [
    ["first-fails", "committed", [[1, 10_000, 3], [2, 20_000, 2]]],
    ["first-fails-again", "committed", [[1, 10_000, 3], [2, 20_000, 2]]],
    ["second-fails", "committed", [[1, 10_000, 3], [2, 20_000, 2], [3, 30_000, 1]]],
    ["set-go", "committed", [[1, 10_000, 3], [2, 20_000, 2], [3, 30_000, 1]]],
    ["first-fires", "committed", [[2, 20_000, 2], [3, 30_000, 1]]],
    ["second-fires", "committed", [[3, 30_000, 1]]],
    ["third-fires", "committed", []],
  ]);
});
