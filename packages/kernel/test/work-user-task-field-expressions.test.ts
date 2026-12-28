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

/**
 * What starting an instance of `Start → T → End` with `variables` at logical time `at` answers: `T`'s published detail,
 * the failure, or the code that refuses the deployment.
 */
function opened(fields: Json, variables: ReadonlyArray<readonly [string, Json]>, env: Json = {}, options: Json = {}, at = 0): Json {
  const decoded = decodeProgram(program(fields, env, options));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const refused = admit(decoded.value);
  if (refused !== null) return { failure: { refused } };
  const stimulus = stimulusFromJson({
    commandId: "start", kind: "start", instanceId: "I", at, variables: variables.map(([name, value]) => ({ name, value })),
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

const epoch = 0;
const leapDay = Date.UTC(2024, 1, 29);
const january31 = Date.UTC(2026, 0, 31, 12);

/**
 * Date texts with the instant a task that opens at `now` publishes. The first group is what CIB answers in
 * `literal-date-texts` and `due-date-duration`, the second what it is predicted to answer in the `due-date-*` schedules;
 * the rest follow from Joda's fields being added one by one from the largest, each step of months clamping its own day.
 */
const dates: ReadonlyArray<readonly [now: number, text: string, published: string]> = [
  [epoch, "P1D", "1970-01-02T00:00:00Z"],
  [epoch, "P7D", "1970-01-08T00:00:00Z"],
  [epoch, "PT30M", "1970-01-01T00:30:00Z"],
  [epoch, "P1M", "1970-02-01T00:00:00Z"],
  [epoch, "P1Y2M3W4DT5H6M7.008S", "1971-03-26T05:06:07.008Z"],
  [epoch, "2026-12-28T10:00:00+02:00", "2026-12-28T08:00:00Z"],
  [epoch, "2026-12-28T10:00:00.250Z", "2026-12-28T10:00:00.250Z"],

  [epoch, "P1W2D", "1970-01-10T00:00:00Z"],
  [epoch, "P-1D", "1969-12-31T00:00:00Z"],
  [leapDay, "P1Y1M", "2025-03-28T00:00:00Z"],

  [january31, "P1M", "2026-02-28T12:00:00Z"],
  [january31, "P-2M", "2025-11-30T12:00:00Z"],
  [january31, "P1M-1D", "2026-02-27T12:00:00Z"],
  [1234, "PT0.5S", "1970-01-01T00:00:01.734Z"],
  [epoch, "P-1969Y", "0001-01-01T00:00:00Z"],
  [epoch, "PT2147483647S", "2038-01-19T03:14:07Z"],
  [epoch, "1969-12-31T23:59:59Z", "1969-12-31T23:59:59Z"],
  [epoch, "0001-01-01T00:00:00Z", "0001-01-01T00:00:00Z"],
  [epoch, "9999-12-31T23:59:59.999Z", "9999-12-31T23:59:59.999Z"],
  [epoch, "2026-12-28t10:00:00.500z", "2026-12-28T10:00:00.500Z"],
  [epoch, "2026-12-28T10:00:00.5Z", "2026-12-28T10:00:00.500Z"],
];

/** Texts no due date reads, whether CIB reads them (no zone, a comma) or refuses them. */
const unreadDates = ["", "P", "PT", "P1DT", "1D", "-P1D", "P+1D", "P1.5D", "P2D1W", "P1H", "PT1S2.5S", "PT.5S", "PT1.S", "PT1.0005S", "PT-1.5S", "PT1,5S",
  "P99999999999D", "2026-12-28", "2026-12-28T10:00:00", "2026-12-28T10:00Z", "2026-02-29T00:00:00Z", "2026-12-28T24:00:00Z", "0000-01-01T00:00:00Z",
  "2026-12-28T10:00:00.0001Z", "2026-12-28T10:00:00+24:00", "PT2147483648S", "0001-01-01T00:00:00+00:01", "9999-12-31T23:59:59-00:01", "tomorrow"];

/** `value` as each of the two dates, as a literal and as a computed text. */
const asDate = (value: string): readonly Json[] =>
  [{ dueDate: text(value) }, { followUpDate: text(value) }, { dueDate: computed(variable("term")) }, { followUpDate: computed(variable("term")) }];

test("a due and a follow-up date publish the instant their text names or counts from the opening, literal and computed alike", () => {
  for (const [now, value, published] of dates) {
    for (const fields of asDate(value)) {
      const detail = opened(fields, [["term", string(value)]], {}, {}, now);
      assert.deepEqual(detail.failure ?? [detail.dueDate, detail.followUpDate], "dueDate" in fields ? [published, null] : [null, published], value);
    }
  }
});

test("a period that leaves the years 1 to 9999 is unsupported when the task opens", () => {
  for (const value of ["P-1970Y", "P8030Y", "P9000Y-108000M", "P-719163D"]) {
    for (const fields of asDate(value)) assert.deepEqual(opened(fields, [["term", string(value)]]), failure("unsupported", "task-date-text"), value);
  }
});

test("a date text the kernel does not read is unsupported when computed and refused at deployment as a literal", () => {
  for (const value of unreadDates) {
    assert.deepEqual(opened({ dueDate: computed(variable("term")) }, [["term", string(value)]]), failure("unsupported", "task-date-text"), value);
    assert.deepEqual(opened({ dueDate: text(value) }, []), { failure: { refused: "work.user.dueDate" } }, value);
    assert.deepEqual(opened({ followUpDate: text(value) }, []), { failure: { refused: "work.user.followUpDate" } }, value);
  }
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
