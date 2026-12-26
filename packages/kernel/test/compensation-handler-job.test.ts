/**
 * R-07: a Compensation Event Sub-Process marked `asyncBefore` stands its job in its handler context, where CIB's
 * compensating execution waits before the Event Sub-Process's scope exists (`CompensationEventHandler.java:70-71`,
 * `PvmAtomicOperationActivityStartCreateScope.java:30`), on an anchor on the handler's job counter there
 * (`openHandlerJob`). The handler begins only when that job runs, and the throw that compensates waits for it. Each run
 * goes through lean-paired.ts, so the Lean kernel answers it too.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admit, decodeProgram, hostView, valuesOf } from "./lean-paired.ts";
import type { Outcome, Program } from "@bpmn-lean/kernel";

import {
  activity, boundary, compensationTrigger, computed, duration, end, eventSubProcess, flow, replace, scope, start, text, variable, wired, withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { chain, compensateAll, committedState, complete, drive, driveFrom, instance, parts, throwing, userTask } from "./compensation-support.ts";

/**
 * `S -> O -> E`, `O` an embedded Sub-Process `OS -> P -> OC -> OE` with an interrupting Timer boundary `BT` leaving to
 * `X`, where `OC` compensates every record and `P` runs `T` and holds the Compensation Event Sub-Process `K` marked
 * `asyncBefore`, its handler, whose body is `body` (a User Task `KT` by default).
 */
function program(
  body: Json[] = [userTask("KT", null, "K")], bodyFlows: Json[] = [flow("k0", "KS", "KT"), flow("k1", "KT", "KE")], options: Json = {},
  handlerEnvelope: Json = {},
): Json {
  return withOptions(chain([scope("O", "embedded", {}, { boundaries: [boundary("BT", duration("PT1S"))] })], "none", parts({
    elements: [
      start("OS", null, [], "O"), scope("P", "embedded", {}, { compensationHandlers: ["K"] }, "O"), throwing("OC", compensateAll, "O"),
      end("OE", "none", "O"),
      start("PS", null, [], "P"), userTask("T", null, "P"), end("PE", "none", "P"),
      scope("K", eventSubProcess(compensationTrigger, false), {}, { asyncBefore: true, ...handlerEnvelope }, "P"), start("KS", compensationTrigger, [], "K"),
      ...body, end("KE", "none", "K"), end("X"),
    ],
    flows: [
      flow("o0", "OS", "P"), flow("o1", "P", "OC"), flow("o2", "OC", "OE"), flow("p0", "PS", "T"), flow("p1", "T", "PE"),
      flow("x0", "BT", "X"), ...bodyFlows,
    ],
  })), options);
}

/**
 * `program()` with `K`'s start, in its Event Sub-Process kind and in its start Event `KS`, a `PT1H` Timer; `P` still lists
 * `K`.
 */
function timerStarted(): Json {
  const json = program();
  return wired(replace(replace(json, "K", scope("K", eventSubProcess(duration("PT1H"), false), {}, { asyncBefore: true }, "P")),
    "KS", start("KS", duration("PT1H"), [], "K")));
}

const fire = (activation = 1): Json =>
  ({ kind: "timerFire", logicalTimeMs: 0, occurrence: { processInstanceId: instance, elementId: "K", activation, role: "job" } });

function decoded(json: Json): Program {
  const read = decodeProgram(json);
  assert.ok(read.ok, read.ok ? "" : read.refusal);
  return read.value;
}

/** The open waits but the Timer boundary's, as element, role and kind, and the instance's status. */
function observed(json: Json, outcome: Outcome) {
  const state = committedState(outcome);
  const waits = [...hostView(decoded(json), state).openWaits].filter((wait) => wait.id.element !== "BT")
    .map((wait) => [wait.id.element, wait.id.role ?? "element", wait.view.job === null ? "task" : "job"]);
  return { waits, status: state.status };
}

test("a compensation Event Sub-Process marked asyncBefore stands its job, and its handler begins only when the job runs", () => {
  const json = program();
  assert.equal(admit(decoded(json)), null);
  assert.deepEqual(observed(json, drive(json, complete("T"))), { waits: [["K", "job", "job"]], status: "running" });
  assert.deepEqual(observed(json, drive(json, complete("T"), fire())), { waits: [["KT", "element", "task"]], status: "running" });
  assert.deepEqual(observed(json, drive(json, complete("T"), fire(), complete("KT"))), { waits: [], status: "completed" });
});

test("a handler list naming an Event Sub-Process whose start is not a Compensation start is refused, R-07's admitted", () => {
  // BPMN 2.0.2 §10.7.1 and §13.5.5: only a Compensation Event Sub-Process is the Event Sub-Process form of a handler.
  assert.equal(admit(decoded(program())), null);
  assert.equal(admit(decoded(timerStarted())), "compensation.handlerEventSubProcessStart");
});

test("the handler's job withdraws with the Sub-Process an interrupting boundary leaves, before its handler begins", () => {
  const json = program();
  const interrupted = drive(json, complete("T"), { kind: "timerFire", logicalTimeMs: 1000, occurrence: { processInstanceId: instance, elementId: "BT", activation: 1 } });
  assert.deepEqual(observed(json, interrupted), { waits: [], status: "completed" });
});

test("a handler whose run cannot go on fails its job, which keeps waiting with fewer retries", () => {
  // `KC` leaves only by flows whose conditions never hold, so the handler's begin in the job's run cannot go on.
  const never: Json = { simpleBoolean: { body: { literal: { value: false } } } };
  const json = program([activity("KC", "none", {}, "K"), end("KN", "none", "K")],
    [flow("k0", "KS", "KC"), flow("k1", "KC", "KE", never), flow("k2", "KC", "KN", never)], { continuationFailure: "incident" });
  assert.equal(admit(decoded(json)), null);
  const once = committedState(drive(json, complete("T"), fire()));
  const job = [...hostView(decoded(json), once).openWaits].find((wait) => wait.id.element === "K");
  assert.equal(job?.view.job?.retries, 2);
});

test("the handler's job takes its Event Sub-Process's priority as it is created, evaluated in its context (R-43)", () => {
  // Admission refuses every priority (`job.priority`), so the decoded program runs unadmitted; the priority is stored,
  // never published, so it is read off the state.
  const prioritized = (job: Json): Json => program(undefined, undefined, {}, { priorities: { job, task: null } });
  const stored = (outcome: Outcome): unknown[] => valuesOf(committedState(outcome).openItems).filter((item) => item.element === "K")
    .map((item) => (item.kind as unknown as { detail: { priority?: string } }).detail.priority ?? null);
  const p = (value: Json): Json[] => [{ name: "p", value }];
  assert.deepEqual(stored(drive(prioritized(text("6")), complete("T"))), ["6"]);
  assert.deepEqual(stored(driveFrom(prioritized(computed(variable("p"))), p({ kind: "integer", value: 11 }), complete("T"))), ["11"]);
  const failed = driveFrom(prioritized(computed(variable("p"))), p({ kind: "string", value: "11" }), complete("T"));
  assert.deepEqual(failed.ok ? "committed" : failed.failure, { tag: "rolledBack", code: "job-priority-type" });
  assert.deepEqual(stored(drive(program(), complete("T"))), [null]);
});
