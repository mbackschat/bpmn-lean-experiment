/**
 * The Task fields JUEL level (EXPRESSION-SEMANTICS-SPEC "Task fields level"): under `Evaluator.juel` a User Task's name,
 * dates, priority, assignee and candidates are evaluated when the task opens, after its input mappings and in its own
 * scope, in CIB's order and with CIB's result rules (`TaskDecorator#decorate`). The oracle is the CIB answer of each
 * `scenarios/open-rows/human-task-field-expressions` witness this file names; where the kernel declares a restriction
 * (`unsupported`) the witness pins what CIB does instead. Under `TaskDescription.published` (CIB-EXT-0050) the joined
 * documentation is one more such field, read after the name; its witnesses are the `description-*` probes of A2's U5b.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admit, decodeProgram, hostViewJson, runScenario, step, stimulusFromJson, valuesOf } from "./lean-paired.ts";

import { activity, base, computed, juel, mapping, task, text, userWork, variable, wired, withOptions } from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const string = (value: string): Json => ({ kind: "string", value });

/** The profile selection that publishes a User Task's documentation as its description (CIB-EXT-0050). */
const published = { taskDescription: "published" };

/** `Start → T → End` with `T`'s fields under JUEL and `options`. */
const program = (fields: Json, env: Json = {}, options: Json = {}): Json =>
  wired(withOptions(task(activity("T", userWork(fields), env))(base()), { evaluator: "juel", ...options }));

/** What starting an instance of `Start → T → End` with `variables` answers: `T`'s published detail, or the failure. */
function opened(fields: Json, variables: ReadonlyArray<readonly [string, Json]>, env: Json = {}, options: Json = {}): Json {
  const decoded = decodeProgram(program(fields, env, options));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  assert.equal(admit(decoded.value), null);
  const stimulus = stimulusFromJson({
    commandId: "start", kind: "start", instanceId: "I", variables: variables.map(([name, value]) => ({ name, value })),
  });
  assert.ok(stimulus.ok);
  const started = step(decoded.value, null, stimulus.value[1]);
  if (!started.ok) return { failure: JSON.parse(JSON.stringify(started.failure)) as Json };
  const [item] = valuesOf(started.value.openItems);
  return (item!.kind as unknown as { detail: Json }).detail;
}

const failure = (tag: string, code: string): Json => ({ failure: { tag, code } });

/** `Review ${caseId}`, a composite JUEL text. */
const reviewCase = computed(juel({ text: { value: "Review " } }, { identifier: { name: "caseId" } }, { composite: { parts: [0, 1] } }));

test("an assignee expression reads a task input parameter in the task's own scope (assignee-local-input)", () => {
  const detail = opened({ assignee: computed(variable("reviewer")) }, [["requester", string("ada")]],
    { inputs: [mapping("reviewer", variable("requester"))] });
  assert.equal(detail.assignee, "ada");
});

test("a candidate expression yielding null rolls back the input that opened the task (candidate-null)", () => {
  assert.deepEqual(opened({ candidateUsers: [computed(variable("reviewers"))] }, [["reviewers", { kind: "null" }]]),
    failure("rolledBack", "task-candidate-type"));
});

test("a candidate expression yielding a List adds each member, after the literal entry before it (candidate-list)", () => {
  const detail = opened({ candidateGroups: [text("audit"), computed(variable("groups"))] },
    [["groups", { kind: "stringList", value: ["finance", "legal"] }]]);
  assert.deepEqual(detail.candidateGroups, ["audit", "finance", "legal"]);
});

test("an assignee expression yielding an Integer rolls back (assignee-integer)", () => {
  assert.deepEqual(opened({ assignee: computed(variable("rank")) }, [["rank", { kind: "integer", value: 7 }]]),
    failure("rolledBack", "task-assignee-type"));
});

test("a priority outside a Java int is unsupported, where CIB wraps it to -1294967296 (priority-long)", () => {
  assert.deepEqual(opened({ priority: computed(variable("weight")) }, [["weight", { kind: "integer", value: 3000000000 }]]),
    failure("unsupported", "task-priority-range"));
  assert.deepEqual(opened({ priority: computed(variable("weight")) }, [["weight", { kind: "integer", value: -2147483649 }]]),
    failure("unsupported", "task-priority-range"));
});

test("a negative Integer is a priority, as CIB sets any int (TaskDecorator.java:134)", () => {
  const detail = opened({ priority: computed(variable("weight")) }, [["weight", { kind: "integer", value: -5 }]]) as { priority: number };
  assert.equal(detail.priority, -5);
});

test("a due date expression yielding a duration is unsupported, where CIB counts it from its clock (due-date-duration)", () => {
  assert.deepEqual(opened({ dueDate: computed(variable("term")) }, [["term", string("P1D")]]), failure("unsupported", "task-date-text"));
});

test("each field is evaluated with CIB's result rule: a composite name, a split candidate String, an instant, a parsed priority (fields-composite)", () => {
  const detail = opened({
    name: computed(juel({ text: { value: "Review " } }, { identifier: { name: "caseId" } }, { composite: { parts: [0, 1] } })),
    candidateUsers: [computed(variable("team"))], followUpDate: computed(variable("followUp")), priority: computed(variable("rank")),
  }, [["caseId", string("C-7")], ["followUp", string("2026-12-24T00:00:00Z")], ["rank", string("042")], ["team", string("amy , bo,cy")]]);
  assert.deepEqual([detail.name, detail.candidateUsers, detail.followUpDate, detail.priority],
    ["Review C-7", ["amy", "bo", "cy"], "2026-12-24T00:00:00Z", 42]);
});

test("a candidate String is split by CIB's regex: other whitespace stays, trailing empty entries drop, an empty one inside is unsupported", () => {
  assert.deepEqual(opened({ candidateUsers: [computed(variable("team"))] }, [["team", string(" amy\t,bo,,")]]).candidateUsers,
    [" amy", "bo"]);
  assert.deepEqual(opened({ candidateUsers: [computed(variable("team"))] }, [["team", string("amy, ,bo")]]),
    failure("unsupported", "task-candidate-empty"));
});

test("a candidate List member that is no String rolls back", () => {
  assert.deepEqual(opened({ candidateUsers: [computed(variable("team"))] },
    [["team", { kind: "list", value: [string("amy"), { kind: "integer", value: 3 }] }]]), failure("rolledBack", "task-candidate-type"));
});

test("a priority String is read by Integer.parseInt: a `+` sign is unsupported as for a literal, a non-number rolls back", () => {
  assert.deepEqual(opened({ priority: computed(variable("rank")) }, [["rank", string("+5")]]), failure("unsupported", "task-priority-sign"));
  assert.deepEqual(opened({ priority: computed(variable("rank")) }, [["rank", string("high")]]), failure("rolledBack", "task-priority-text"));
  assert.deepEqual(opened({ priority: computed(variable("rank")) }, [["rank", { kind: "null" }]]), failure("unsupported", "task-priority-default"));
});

test("a null name, assignee or date leaves the field unset; a Boolean date rolls back", () => {
  const detail = opened({ name: computed(variable("none")), assignee: computed(variable("none")), dueDate: computed(variable("none")) },
    [["none", { kind: "null" }]]);
  assert.deepEqual([detail.name, detail.assignee, detail.dueDate], [null, null, null]);
  assert.deepEqual(opened({ dueDate: computed(variable("due")) }, [["due", { kind: "boolean", value: true }]]),
    failure("rolledBack", "task-date-type"));
});

test("fields are read in CIB's order: a failing name stops before a failing assignee", () => {
  assert.deepEqual(opened({ name: computed(variable("count")), assignee: computed(variable("count")) }, [["count", { kind: "integer", value: 1 }]]),
    failure("rolledBack", "task-name-type"));
});

test("an expression naming an unknown variable rolls back", () => {
  assert.deepEqual(opened({ assignee: computed(variable("missing")) }, []), failure("rolledBack", "unknown-variable"));
});

test("a literal description is published as written (description-literal)", () => {
  assert.equal(opened({ description: text("Review the claim.") }, [], {}, published).description, "Review the claim.");
});

test("a description expression is evaluated in the task's own scope (description-expression)", () => {
  const detail = opened({ description: reviewCase }, [["requested", string("C-7")]],
    { inputs: [mapping("caseId", variable("requested"))] }, published);
  assert.equal(detail.description, "Review C-7");
});

test("a description expression yielding null leaves the description unset (description-null)", () => {
  assert.equal(opened({ description: computed(variable("none")) }, [["none", { kind: "null" }]], {}, published).description, null);
});

test("a description expression yielding an Integer rolls back (description-integer)", () => {
  assert.deepEqual(opened({ description: computed(variable("count")) }, [["count", { kind: "integer", value: 3 }]], {}, published),
    failure("rolledBack", "task-description-type"));
});

test("an informational description is never read, so an expression naming no variable opens the task undescribed", () => {
  assert.equal(opened({ description: computed(variable("missing")) }, []).description, null);
});

test("the description is read after the name and before the due date", () => {
  const count: readonly [string, Json] = ["count", { kind: "integer", value: 1 }];
  assert.deepEqual(opened({ name: computed(variable("count")), description: computed(variable("count")) }, [count], {}, published),
    failure("rolledBack", "task-name-type"));
  assert.deepEqual(opened({ description: computed(variable("count")), dueDate: computed(variable("count")) }, [count], {}, published),
    failure("rolledBack", "task-description-type"));
});

/** `T`'s open wait in the canonical result and in the host view once the instance started. */
function publishedWait(fields: Json): Readonly<{ detail: Json; view: Json }> {
  const stimuli = [{ kind: "start", commandId: "start", instanceId: "I", variables: [] }];
  const { trace } = runScenario(program(fields, {}, published), { kind: "scenario", id: "described", profile: "p", stimuli }) as
    { trace: Json[] };
  const [wait] = trace.find((entry) => entry["kind"] === "state")!["openWaits"] as Json[];
  const decoded = decodeProgram(program(fields, {}, published));
  assert.ok(decoded.ok);
  const stimulus = stimulusFromJson(stimuli[0]);
  assert.ok(stimulus.ok);
  const started = step(decoded.value, null, stimulus.value[1]);
  assert.ok(started.ok);
  const [viewed] = (hostViewJson(decoded.value, started.value) as { openWaits: Json[] }).openWaits;
  return { detail: wait!["detail"] as Json, view: viewed!["userTask"] as Json };
}

test("a task's description is published in its canonical detail and host view, and an undescribed task publishes no member", () => {
  const described = publishedWait({ name: text("Review"), description: text("Review the claim.") });
  assert.equal(described.detail["description"], "Review the claim.");
  assert.deepEqual(described.view, { name: "Review", description: "Review the claim.", inputs: [] });
  const undescribed = publishedWait({ name: text("Review") });
  assert.equal("description" in undescribed.detail, false);
  assert.deepEqual(undescribed.view, { name: "Review", inputs: [] });
});
