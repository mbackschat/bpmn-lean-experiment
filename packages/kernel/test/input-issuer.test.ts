/**
 * The issuing user an input may carry (`Issuer`): the user and groups a CIB call is authenticated as
 * (`IdentityService#setAuthentication`), absent for an unauthenticated call. `step` rejects one on a Timer firing or an
 * effect result, which CIB runs in a job or in the command that reached the effect, one naming CIB's reserved
 * identifier `*` (`EnsureUtil.java:339-345`), and one outside the value bounds. An effect and a thrown Signal's intent
 * record the issuer of the unit that opened or threw them, none behind the effect's own `asyncBefore`; behind an
 * earlier Activity's `asyncBefore` the job's run opens it, which carries none.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admit, decodeProgram, step, stimulusFromJson, valuesOf } from "./lean-paired.ts";
import type { Outcome, Program, State } from "@bpmn-lean/kernel";

import {
  activity, append, base, catchEvent, duration, flow, loop, replace, serviceWork, signalThrow, throwing, userWork, wired,
  withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

function admitted(json: Json): Program {
  const program = decodeProgram(wired(json));
  assert.ok(program.ok, program.ok ? "" : program.refusal);
  assert.equal(admit(program.value), null);
  return program.value;
}

function run(program: Program, state: State | null, stimulus: Json): Outcome {
  const input = stimulusFromJson(stimulus);
  assert.ok(input.ok, input.ok ? "" : input.refusal);
  return step(program, state, input.value[1]);
}

function committed(outcome: Outcome): State {
  assert.ok(outcome.ok, JSON.stringify(outcome));
  return outcome.value;
}

const failure = (outcome: Outcome): unknown => (outcome.ok ? "committed" : outcome.failure);

const alice: Json = { userId: "alice", groupIds: ["clerks"] };
const startAs = (issuer: Json | null = null): Json =>
  ({ kind: "start", commandId: "start", instanceId: "I", variables: [], ...(issuer === null ? {} : { issuer }) });
const at = (elementId: string): Json => ({ processInstanceId: "I", elementId, activation: 1 });

/**
 * `S -> T -> E` with `T` a Service Task, `asyncBefore` when `marked`, then under `declarationDepthFirst`: the standards
 * schedule refuses an effect host's mark (`job.asynchronous.effectHost`).
 */
const service = (marked = false): Program => {
  const program = replace(base(), "T", activity("T", serviceWork(), { asyncBefore: marked }));
  return admitted(marked ? withOptions(program, { branchSchedule: "declarationDepthFirst" }) : program);
};

/**
 * `S -> T -> E` with `T` a parallel Multi-Instance Service Task, one instance per item, whose body is `asyncBefore`, under
 * `declarationDepthFirst`: the standards schedule refuses the body's mark (DC8).
 */
const bodyMarked = admitted(withOptions(replace(base(), "T", activity("T", serviceWork(), {
  asyncBefore: true,
  multiInstance: loop({ outputDataItem: null }),
})), { branchSchedule: "declarationDepthFirst" }));
/** A start whose two `items` give `bodyMarked` its two instances. */
const startItems = (issuer: Json | null = null): Json =>
  ({ ...startAs(issuer), variables: [{ name: "items", value: { kind: "stringList", value: ["a", "b"] } }] });
/** `S -> A -> T -> E`: the abstract Task `A` is `asyncBefore`, and `T` a Service Task behind it. */
const behindBoundary = admitted({
  ...append(replace(base(), "T", activity("T", serviceWork())), activity("A", "manual", { asyncBefore: true })),
  flows: [flow("f0", "S", "A"), flow("f1", "A", "T"), flow("f2", "T", "E")],
});

/** `S -> T -> C -> E`: a User Task, then a two-second Timer catch. */
const timed = admitted({
  ...append(replace(base(), "T", activity("T", userWork())), catchEvent("C", duration("PT2S"))),
  flows: [flow("f1", "S", "T"), flow("f2", "T", "C"), flow("f3", "C", "E")],
});

/** `S -> Th -> T -> E`: `Th` throws a Signal to the population, and `T` is a User Task. */
const thrown = admitted({
  ...append(replace(base(), "T", activity("T", userWork())), throwing("Th", signalThrow)),
  flows: [flow("f0", "S", "Th"), flow("f1", "Th", "T"), flow("f2", "T", "E")],
});

/** `S -> T -> Th -> E`: `T` is a Service Task, and `Th` throws a Signal to the population behind its result. */
const thrownBehindEffect = admitted({
  ...append(replace(base(), "T", activity("T", serviceWork())), throwing("Th", signalThrow)),
  flows: [flow("f0", "S", "T"), flow("f1", "T", "Th"), flow("f2", "Th", "E")],
});

const effectDetails = (state: State): unknown[] =>
  valuesOf(state.openItems).flatMap((item) => (item.kind.tag === "effect" ? [item.kind.detail.issuer] : []));

test("a stimulus's issuer decodes strictly, its groups absent, empty or listed", () => {
  const decoded = stimulusFromJson(startAs({ userId: "alice" }));
  assert.ok(decoded.ok);
  assert.deepEqual(decoded.value[1].payload.issuer, { userId: "alice", groupIds: null });
  const empty = stimulusFromJson(startAs({ userId: "alice", groupIds: [] }));
  assert.ok(empty.ok);
  assert.deepEqual(empty.value[1].payload.issuer, { userId: "alice", groupIds: [] });
  assert.equal(stimulusFromJson(startAs({ userId: "alice", tenantIds: [] })).ok, false);
  assert.equal(stimulusFromJson(startAs({ groupIds: [] })).ok, false);
  const absent = stimulusFromJson(startAs());
  assert.ok(absent.ok);
  assert.equal(absent.value[1].payload.issuer, null);
});

test("an issuer on a Timer firing or an effect result is not admitted", () => {
  const waiting = committed(run(timed, null, startAs()));
  const done = committed(run(timed, waiting, {
    kind: "command", commandId: "complete", occurrence: at("T"), action: { kind: "completeUserTask", values: [] }, issuer: alice,
  }));
  const firing = { kind: "timerFire", commandId: "fire", occurrence: at("C"), logicalTimeMs: 2000 };
  assert.deepEqual(failure(run(timed, done, { ...firing, issuer: alice })), { tag: "rejected", code: "issuer-not-admitted" });
  assert.equal(failure(run(timed, done, firing)), "committed");

  const opened = committed(run(service(), null, startAs()));
  const result = { kind: "effectResult", commandId: "result", occurrence: at("T"), outcome: { kind: "success", outputs: [] } };
  assert.deepEqual(failure(run(service(), opened, { ...result, issuer: alice })), { tag: "rejected", code: "issuer-not-admitted" });
  assert.equal(failure(run(service(), opened, result)), "committed");
});

test("an issuer naming the reserved identifier * is rejected, as its user or as one of its groups", () => {
  assert.deepEqual(failure(run(service(), null, startAs({ userId: "*" }))), { tag: "rejected", code: "issuer-reserved-id" });
  assert.deepEqual(failure(run(service(), null, startAs({ userId: "alice", groupIds: ["clerks", "*"] }))),
    { tag: "rejected", code: "issuer-reserved-id" });
  assert.equal(failure(run(service(), null, startAs({ userId: "a*", groupIds: ["**"] }))), "committed");
});

test("an issuer outside the value bounds is rejected whole", () => {
  const long = "x".repeat(1025);
  assert.deepEqual(failure(run(service(), null, startAs({ userId: long }))), { tag: "rejected", code: "issuer-outside-domain" });
  assert.deepEqual(failure(run(service(), null, startAs({ userId: "alice", groupIds: [long] }))),
    { tag: "rejected", code: "issuer-outside-domain" });
  const many = Array.from({ length: 33 }, (_, index) => `g${index}`);
  assert.deepEqual(failure(run(service(), null, startAs({ userId: "alice", groupIds: many }))),
    { tag: "rejected", code: "issuer-outside-domain" });
  assert.equal(failure(run(service(), null, startAs({ userId: "x".repeat(1024), groupIds: many.slice(1) }))), "committed");
});

test("an effect records the issuer of the input that opened it, none behind its own asyncBefore", () => {
  assert.deepEqual(effectDetails(committed(run(service(), null, startAs(alice)))), [{ userId: "alice", groupIds: ["clerks"] }]);
  assert.deepEqual(effectDetails(committed(run(service(), null, startAs()))), [null]);
  assert.deepEqual(effectDetails(committed(run(service(true), null, startAs(alice)))), [null]);
});

test("an effect behind an earlier Activity's asyncBefore is opened by the job's run, which records no issuer", () => {
  const started = committed(run(behindBoundary, null, startAs(alice)));
  assert.deepEqual(effectDetails(started), []);
  const job = { kind: "timerFire", commandId: "job", logicalTimeMs: 0, occurrence: { ...at("A"), role: "job" } };
  assert.deepEqual(effectDetails(committed(run(behindBoundary, started, job))), [null]);
});

test("a thrown Signal's intent carries the thrower's issuer", () => {
  assert.deepEqual(committed(run(thrown, null, startAs(alice))).intents.map((intent) => intent.issuer),
    [{ userId: "alice", groupIds: ["clerks"] }]);
  assert.deepEqual(committed(run(thrown, null, startAs())).intents.map((intent) => intent.issuer), [null]);
});

test("a Signal thrown behind an effect's result carries no issuer, whoever began the instance", () => {
  const result = { kind: "effectResult", commandId: "result", occurrence: at("T"), outcome: { kind: "success", outputs: [] } };
  const started = committed(run(thrownBehindEffect, null, startAs(alice)));
  assert.deepEqual(effectDetails(started), [{ userId: "alice", groupIds: ["clerks"] }]);
  // CIB-LIM-0220: CIB throws it as the user whose command ran the Service Task.
  assert.deepEqual(committed(run(thrownBehindEffect, started, result)).intents.map((intent) => intent.issuer), [null]);
});

test("an instance of an asyncBefore Multi-Instance body records no issuer, as CIB's body job runs it unauthenticated", () => {
  // The body's job stands at the arrival; its run, an input without an issuer, begins the instances.
  const bodyJob: Json = { kind: "timerFire", commandId: "body-job", logicalTimeMs: 0,
    occurrence: { processInstanceId: "I", elementId: "T", activation: 1, role: "job" } };
  const ran = (issuer: Json | null): State => committed(run(bodyMarked, committed(run(bodyMarked, null, startItems(issuer))), bodyJob));
  assert.deepEqual(effectDetails(ran(alice)), [null, null]);
  assert.deepEqual(effectDetails(ran(null)), [null, null]);
});
