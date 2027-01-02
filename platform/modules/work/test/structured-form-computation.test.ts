import assert from "node:assert/strict";
import test from "node:test";

import type {
  HumanTaskDefinitionV1,
  PublicStructuredFormFieldValueV1,
  StructuredWorkCompletionRequestV1,
} from "@bpmn-lean/platform-contracts";

import {
  computeStructuredFormCompletion as computeCompletion,
  projectStructuredCurrentFieldValues,
} from "@bpmn-lean/platform-work";

const { formValueVersion } =
  await import(new URL("../dist/engine-form-value.js", import.meta.url).href) as typeof import("../src/engine-form-value.ts");
const { repeatsStructuredCompletion } =
  await import(new URL("../dist/structured-form-computation.js", import.meta.url).href) as typeof import("../src/structured-form-computation.ts");

/** The completion `request` asks for, sent under an identifier as the page forms them. */
const computeStructuredFormCompletion = (task: HumanTaskDefinitionV1, current: readonly PublicStructuredFormFieldValueV1[], asked: StructuredWorkCompletionRequestV1) =>
  computeCompletion(task, current, asked, "00000000-0000-4000-8000-000000000000");

const taskId = {
  processInstanceId: "expense-1",
  elementId: "ReviewExpense",
  activation: 1,
};

test("current compatible values win, defaults fill absence, and every visible field is emitted", () => {
  const task = definition([
    textField("currentText", "default text"),
    textField("defaultText", "default text"),
    booleanField("optionalBoolean", null),
    integerField("defaultInteger", 7),
    multipleChoiceField("flags", ["low"]),
  ]);
  const current = currentFields(task, {
    currentText: { kind: "string", value: "current text" },
  });
  assert.deepEqual(computeStructuredFormCompletion(
    task,
    current,
    request("approve", {}),
  ), {
    kind: "accepted",
    resolutionActionId: "approve",
    submittedKeys: [],
    submittedValues: [{
      key: "currentText",
      value: { kind: "string", value: "current text" },
    }, {
      key: "defaultInteger",
      value: { kind: "integer", value: 7 },
    }, {
      key: "defaultText",
      value: { kind: "string", value: "default text" },
    }, {
      key: "flags",
      value: { kind: "stringList", value: ["low"] },
    }, {
      key: "optionalBoolean",
      value: { kind: "null" },
    }, {
      key: "resolution",
      value: { kind: "string", value: "approved" },
    }],
  });
});

test("a field hidden for the chosen action keeps its item's value, which the engine reads and not this patch", () => {
  const task = definition([
    { ...integerField("approvedAmount", 7), visibleForActions: ["approve"] },
    { ...textField("resolutionReason", "default text"), visibleForActions: ["abort"] },
  ]);
  const current = currentFields(task, {
    resolutionReason: { kind: "string", value: "current text" },
  });
  assert.deepEqual(computeStructuredFormCompletion(
    task,
    current,
    request("approve", {}),
  ), {
    kind: "accepted",
    resolutionActionId: "approve",
    submittedKeys: [],
    submittedValues: [{
      key: "approvedAmount",
      value: { kind: "integer", value: 7 },
    }, {
      key: "resolution",
      value: { kind: "string", value: "approved" },
    }, {
      key: "resolutionReason",
      value: { kind: "kept" },
    }],
  });
});

test("orders action, unknown, hidden, and required issues without leaking values", () => {
  const task = definition([{
    ...textField("resolutionReason", null),
    visibleForActions: ["abort"],
    requiredForActions: ["abort"],
  }]);
  const current = currentFields(task, {});
  assert.deepEqual(computeStructuredFormCompletion(
    task,
    current,
    request("approve", { resolutionReason: "secret", unknown: "secret" }),
  ), {
    kind: "formValidationFailed",
    issues: [{ code: "unknownField", target: { kind: "field", key: "unknown" } }, {
      code: "hiddenField",
      target: { kind: "field", key: "resolutionReason" },
    }],
  });
  assert.deepEqual(computeStructuredFormCompletion(
    task,
    current,
    request("abort", {}),
  ), {
    kind: "formValidationFailed",
    issues: [{
      code: "requiredFieldMissing",
      target: { kind: "field", key: "resolutionReason" },
    }],
  });
  assert.deepEqual(computeStructuredFormCompletion(
    task,
    current,
    request("unknown", {}),
  ), {
    kind: "formValidationFailed",
    issues: [{
      code: "unknownResolutionAction",
      target: { kind: "resolutionAction" },
    }],
  });
});

test("required visible fields require submission even when current or default values are non-null", () => {
  const task = definition([{
    ...booleanField("confirmed", true),
    requiredForActions: ["approve"],
  }]);
  for (const currentValue of [
    { kind: "absent" } as const,
    { kind: "boolean", value: false } as const,
  ]) {
    assert.deepEqual(computeStructuredFormCompletion(
      task,
      [{ key: "confirmed", currentValue, compatibility: "compatible" }],
      request("approve", {}),
    ), {
      kind: "formValidationFailed",
      issues: [{
        code: "requiredFieldMissing",
        target: { kind: "field", key: "confirmed" },
      }],
    });
  }
});

test("validates every selected kind and canonicalizes multiple-choice permutations", () => {
  const task = definition([
    textField("text", null),
    booleanField("boolean", null),
    integerField("integer", null),
    dateField("date"),
    singleChoiceField("single"),
    multipleChoiceField("multiple", null),
  ]);
  const current = currentFields(task, {});
  const accepted = computeStructuredFormCompletion(task, current, request("approve", {
    text: "ok",
    boolean: false,
    integer: 8,
    date: "2024-02-29",
    single: "low",
    multiple: ["low", "high"],
  }));
  assert.equal(accepted.kind, "accepted");
  assert.deepEqual(
    accepted.kind === "accepted"
      ? accepted.submittedValues.find(({ key }) => key === "multiple")
      : null,
    { key: "multiple", value: { kind: "stringList", value: ["high", "low"] } },
  );

  const cases = [{ key: "text", value: 1, code: "wrongValueKind" },
    { key: "boolean", value: "false", code: "wrongValueKind" },
    { key: "integer", value: -1, code: "valueOutOfRange" },
    { key: "date", value: "2023-02-29", code: "invalidCalendarDate" },
    { key: "single", value: "unknown", code: "invalidOption" },
    { key: "multiple", value: ["high", "high"], code: "duplicateSelection" }] as const;
  for (const example of cases) {
    assert.deepEqual(
      computeStructuredFormCompletion(
        task,
        current,
        request("approve", { [example.key]: example.value }),
      ),
      {
        kind: "formValidationFailed",
        issues: [{ code: example.code, target: { kind: "field", key: example.key } }],
      },
      example.key,
    );
  }
});

test("a value that does not fit its field is replaced, removed or left, and a field the action requires asks for an entry", () => {
  for (const currentValue of [{ kind: "string", value: "5" }, { kind: "unsupported" }] as const) {
    const current = [{ key: "amount", currentValue, compatibility: "incompatible" }] as const;
    const submitted = (requiredForActions: string[], fields: Readonly<Record<string, unknown>>, action = "approve") => {
      const task = definition([{ ...integerField("amount", null), visibleForActions: ["approve"], requiredForActions }]);
      const result = computeStructuredFormCompletion(task, current, request(action, fields));
      return result.kind === "accepted" ? result.submittedValues.find(({ key }) => key === "amount")?.value : result.issues;
    };
    assert.deepEqual(submitted([], { amount: 5 }), { kind: "integer", value: 5 });
    assert.deepEqual(submitted([], { amount: null }), { kind: "null" });
    assert.deepEqual(submitted([], {}), { kind: "kept" });
    assert.deepEqual(submitted([], {}, "abort"), { kind: "kept" });
    assert.deepEqual(submitted(["approve"], { amount: 5 }), { kind: "integer", value: 5 });
    const issue = (code: string) => [{ code, target: { kind: "field", key: "amount" } }];
    assert.deepEqual(submitted(["approve"], {}), issue("requiredFieldMissing"));
    assert.deepEqual(submitted(["approve"], { amount: null }), issue("requiredFieldNull"));
  }
});

test("a current Integer outside its field's range fails that field until the request supplies one inside it", () => {
  const task = definition([integerField("amount", null)]);
  for (const value of [101, -3]) {
    const current = projectStructuredCurrentFieldValues(task, [{ name: "amount", value: { kind: "integer", value } }])!;
    assert.deepEqual(current, [{ key: "amount", currentValue: { kind: "integer", value }, compatibility: "compatible" }]);
    for (const fields of [{}, { amount: value }]) {
      assert.deepEqual(computeStructuredFormCompletion(task, current, request("approve", fields)), {
        kind: "formValidationFailed",
        issues: [{ code: "valueOutOfRange", target: { kind: "field", key: "amount" } }],
      });
    }
    assert.equal(computeStructuredFormCompletion(task, current, request("approve", { amount: 5 })).kind, "accepted");
  }
});

test("a field whose minimum lies below zero takes a negative Integer, kept, submitted or by default", () => {
  const amount = { ...integerField("amount", -7), minimum: -10 };
  const task = definition([amount]);
  const held = projectStructuredCurrentFieldValues(task, [{ name: "amount", value: { kind: "integer", value: -3 } }])!;
  for (const [current, fields, value] of [[held, {}, -3], [held, { amount: -10 }, -10], [currentFields(task, {}), {}, -7]] as const) {
    const result = computeStructuredFormCompletion(task, current, request("approve", fields));
    assert.deepEqual(result.kind === "accepted" ? result.submittedValues.find(({ key }) => key === "amount") : result,
      { key: "amount", value: { kind: "integer", value } });
  }
  assert.equal(computeStructuredFormCompletion(task, held, request("approve", { amount: -11 })).kind, "formValidationFailed");
});

test("a text takes what the engine stores and no byte more, though the form allows more characters", () => {
  const task = definition([{ ...textField("reason", null), maxLength: 8_192 }]);
  const submit = (reason: string) => computeStructuredFormCompletion(task, currentFields(task, {}), request("approve", { reason }));
  for (const fitting of ["a".repeat(8_192), "ä".repeat(4_096), "😀".repeat(2_048)]) assert.equal(submit(fitting).kind, "accepted");
  for (const tooLong of ["a".repeat(8_193), "ä".repeat(4_097), "😀".repeat(2_049), "a".repeat(20_000)]) {
    assert.deepEqual(submit(tooLong), {
      kind: "formValidationFailed",
      issues: [{ code: "valueTooLarge", target: { kind: "field", key: "reason" } }],
    });
  }
});

test("a text longer than its field allows is out of range as long as the engine could store it", () => {
  const task = definition([textField("reference", null)]);
  assert.deepEqual(computeStructuredFormCompletion(task, currentFields(task, {}), request("approve", { reference: "a".repeat(101) })), {
    kind: "formValidationFailed",
    issues: [{ code: "valueOutOfRange", target: { kind: "field", key: "reference" } }],
  });
});

test("reports an overflow of the canonical patch as a whole-form issue", () => {
  // Eight full fields pass the 65,536 bytes, while seven are taken.
  const keys = Array.from({ length: 8 }, (_, index) => `large${String(index)}`);
  const task = definition(keys.map((key) => ({ ...textField(key, null), maxLength: 8_192 })));
  const submit = (filled: number) => computeStructuredFormCompletion(task, currentFields(task, {}),
    request("approve", Object.fromEntries(keys.slice(0, filled).map((key) => [key, "a".repeat(8_192)]))));
  assert.equal(submit(7).kind, "accepted");
  assert.deepEqual(submit(8), {
    kind: "formValidationFailed",
    issues: [{ code: "computedPatchTooLarge", target: { kind: "form" }, excessCharacters: 1_637 }],
  });
});

test("no completion is accepted that the engine refuses for its size, and without as many characters as it is told to lose it is accepted", () => {
  const keys = Array.from({ length: 8 }, (_, index) => `large${String(index)}`);
  const task = definition(keys.map((key) => ({ ...textField(key, null), maxLength: 8_192 })));
  const current = currentFields(task, {});
  for (const actionId of ["00000000-0000-4000-8000-000000000000", "a".repeat(1_024), "\u0001".repeat(1_024)]) {
    for (const [letter, full] of [["a", 8_192], ["ä", 4_096], ["€", 2_730], ["😀", 2_048], ["\n", 4_096]] as const) {
      const submit = (first: number) => computeCompletion(task, current,
        request("approve", Object.fromEntries(keys.map((key, index) => [key, letter.repeat(index === 0 ? first : full)]))), actionId);
      const over = submit(full);
      assert.ok(over.kind === "formValidationFailed");
      const fits = full - (over.issues[0].excessCharacters ?? 0);
      assert.equal(submit(fits + 1).kind, "formValidationFailed", "not one more is asked for than has to go");
      const taken = submit(fits);
      assert.ok(taken.kind === "accepted");
      // As the engine counts it (`completeWork`): 65,536 bytes for the whole command.
      const command = { kind: "command", commandId: actionId, occurrence: taskId,
        action: { kind: "completeUserTask", values: taken.submittedValues.map(({ key, value }) => ({ name: key, value })) } };
      assert.ok(Buffer.byteLength(JSON.stringify(command)) <= 65_536);
    }
  }
});

test("one text whose written form is too long is told how much of it has to go", () => {
  const task = definition([{ ...textField("lines", null), maxLength: 8_192 }]);
  const submit = (lines: number) => computeStructuredFormCompletion(task, currentFields(task, {}), request("approve", { lines: "\n".repeat(lines) }));
  const over = submit(8_192);
  assert.ok(over.kind === "formValidationFailed" && over.issues[0].code === "computedPatchTooLarge");
  const fits = 8_192 - (over.issues[0].excessCharacters ?? 0);
  assert.deepEqual([submit(fits).kind, submit(fits + 1).kind], ["accepted", "formValidationFailed"]);
});

for (const stored of [8, 16, 31]) {
  test(`a form that shows ${String(stored)} full stored texts is completed with one new word, however its caller names them`, () => {
    const { task, current, texts } = fullForm(stored);
    for (const fields of [{ agreed: "yes" }, { ...texts, agreed: "yes" }]) {
      const result = computeStructuredFormCompletion(task, current, { ...request("approve", fields), shownVersions: versionsOf(current) });
      assert.ok(result.kind === "accepted", JSON.stringify(result).slice(0, 200));
      const kept = result.submittedValues.filter(({ value }) => value.kind === "kept").length;
      assert.equal(kept, stored - 7, "what fits is sent as it was shown");
      assert.deepEqual(result.submittedValues.find(({ key }) => key === "agreed")?.value, { kind: "string", value: "yes" });
      assert.deepEqual(result.submittedKeys, Object.keys(fields).toSorted());
    }
  });
}

test("the longest unchanged texts are kept first, and none before the completion would be too long", () => {
  const lengths = [8_192, 100, 8_100, 8_192, 8_192, 8_192, 8_192, 8_192, 8_000];
  const { task, current } = fullForm(lengths.length, (index) => "a".repeat(lengths[index]!));
  const keptOf = (fields: Readonly<Record<string, unknown>>) => {
    const result = computeStructuredFormCompletion(task, current, request("approve", fields));
    assert.ok(result.kind === "accepted", JSON.stringify(result).slice(0, 200));
    return result.submittedValues.flatMap(({ key, value }) => value.kind === "kept" ? [key] : []);
  };
  assert.deepEqual(keptOf({}), ["text00"]);
  assert.deepEqual(keptOf({ text00: "", text03: "" }), [], "with two of them erased the rest fits");
});

test("a text its caller names without having been shown the form is never taken for unchanged", () => {
  const { task, current, texts } = fullForm(8);
  assert.deepEqual(computeStructuredFormCompletion(task, current, request("approve", texts)), {
    kind: "formValidationFailed", issues: [{ code: "computedPatchTooLarge", target: { kind: "form" }, excessCharacters: 1_678 }],
  });
  assert.equal(computeStructuredFormCompletion(task, current, request("approve", {})).kind, "accepted", "one it leaves out has the stored value");
});

test("texts that a person entered are never kept, so eight full ones of their own are too long beside any stored ones", () => {
  const { task, current } = fullForm(16);
  const own = (count: number) => computeStructuredFormCompletion(task, current, { ...request("approve",
    Object.fromEntries(current.slice(0, count).map(({ key }) => [key, "b".repeat(8_192)]))), shownVersions: versionsOf(current) });
  assert.equal(own(7).kind, "accepted");
  assert.deepEqual(own(8), { kind: "formValidationFailed", issues: [{ code: "computedPatchTooLarge", target: { kind: "form" }, excessCharacters: 2_006 }] });
});

test("a caller that was shown a required field's stored value may leave the field out, but not one that shows a default or nothing", () => {
  const task = definition([{ ...textField("reason", "proposed"), requiredForActions: ["approve"] }]);
  for (const [value, kind] of [[{ kind: "string", value: "stored" }, "accepted"], [undefined, "formValidationFailed"], [{ kind: "null" }, "formValidationFailed"]] as const) {
    const current = currentFields(task, value === undefined ? {} : { reason: value });
    const result = computeStructuredFormCompletion(task, current, { ...request("approve", {}), shownVersions: versionsOf(current) });
    assert.equal(result.kind, kind, JSON.stringify([value, result]));
  }
});

// Before a completion was judged by what the engine takes, one of up to 65,536 bytes of values was stored, which its repeat still names.
test("a required field left out whose proposed value nothing stores is told as changed to whoever names what they were shown", () => {
  const issuesOf = (defaultValue: string | null, value: PublicStructuredFormFieldValueV1["currentValue"], isShown: boolean) => {
    const task = definition([{ ...textField("reason", defaultValue), requiredForActions: ["approve"] }]);
    const current = [{ key: "reason", currentValue: value, compatibility: "compatible" as const }];
    const result = computeStructuredFormCompletion(task, current,
      { ...request("approve", {}), ...(isShown ? { shownVersions: [formValueVersion(value, null, defaultValue)] } : {}) });
    return result.kind === "accepted" ? [] : result.issues.map(({ code }) => code);
  };
  // One version stands for the proposed value and for the same value stored, so the one stored at opening may be gone.
  assert.deepEqual(issuesOf("proposed", { kind: "absent" }, true), ["currentValueChanged"]);
  assert.deepEqual(issuesOf("proposed", { kind: "absent" }, false), ["requiredFieldMissing"]);
  assert.deepEqual(issuesOf("proposed", { kind: "null" }, true), ["requiredFieldMissing"]);
  assert.deepEqual(issuesOf(null, { kind: "absent" }, true), ["requiredFieldMissing"]);
  assert.deepEqual(issuesOf("proposed", { kind: "string", value: "proposed" }, true), []);
});

test("a repeat of a stored completion that would not be accepted now is the same request", () => {
  const { task, current, texts } = fullForm(8, () => "a");
  const fields = Object.fromEntries(Object.keys(texts).map((key) => [key, "b".repeat(8_070)]));
  const asked = { ...request("approve", fields), shownVersions: versionsOf(current) };
  assert.equal(computeStructuredFormCompletion(task, current, asked).kind, "formValidationFailed");
  const stored = { submittedKeys: Object.keys(fields), submittedValues: [{ key: "agreed", value: { kind: "null" } },
    { key: "resolution", value: { kind: "string", value: "approved" } }, ...Object.entries(fields).map(([key, value]) => ({ key, value: { kind: "string" as const, value } }))] } as const;
  const bytes = JSON.stringify(stored.submittedValues).length;
  assert.ok(bytes > 64_600 && bytes <= 65_536, String(bytes));
  assert.equal(repeatsStructuredCompletion(task, stored, asked), true);
  assert.equal(repeatsStructuredCompletion(task, stored, { ...asked, fields: { ...fields, text00: "c" } }), false);
});

/** A form of `stored` text fields that show full stored texts, and one blank field `agreed`. */
function fullForm(stored: number, textOf: (index: number) => string = () => "a".repeat(8_192)) {
  const keys = Array.from({ length: stored }, (_, index) => `text${String(index).padStart(2, "0")}`);
  const task = definition([...keys.map((key) => ({ ...textField(key, null), maxLength: 8_192 })), textField("agreed", null)]);
  const texts = Object.fromEntries(keys.map((key, index) => [key, textOf(index)]));
  return { task, texts, current: currentFields(task, Object.fromEntries(keys.map((key) => [key, { kind: "string" as const, value: texts[key]! }]))) };
}

const versionsOf = (current: readonly PublicStructuredFormFieldValueV1[]) => current.map(({ currentValue }) => formValueVersion(currentValue, null));

function definition(
  fields: HumanTaskDefinitionV1["form"]["fields"],
): HumanTaskDefinitionV1 {
  return {
    elementId: taskId.elementId,
    description: "Review the expense exception.",
    worklistPriority: 80,
    form: {
      schemaVersion: "bpmn-lean-structured-form/v1",
      fields,
      actions: [{
        id: "approve",
        label: "Approve",
        intent: "primary",
        resolutionValue: "approved",
      }, {
        id: "abort",
        label: "Abort",
        intent: "destructive",
        resolutionValue: "aborted",
      }],
      resolutionVariable: "resolution",
    },
  };
}

function textField(key: string, defaultValue: string | null) {
  return {
    key,
    label: key,
    helpText: null,
    defaultValue,
    visibleForActions: "all" as const,
    requiredForActions: [],
    kind: "text" as const,
    multiline: false,
    minLength: 0,
    maxLength: 100,
  };
}

function booleanField(key: string, defaultValue: boolean | null) {
  return {
    key,
    label: key,
    helpText: null,
    defaultValue,
    visibleForActions: "all" as const,
    requiredForActions: [],
    kind: "boolean" as const,
  };
}

function integerField(key: string, defaultValue: number | null) {
  return {
    key,
    label: key,
    helpText: null,
    defaultValue,
    visibleForActions: "all" as const,
    requiredForActions: [],
    kind: "integer" as const,
    minimum: 0,
    maximum: 100,
  };
}

function dateField(key: string) {
  return {
    key,
    label: key,
    helpText: null,
    defaultValue: null,
    visibleForActions: "all" as const,
    requiredForActions: [],
    kind: "date" as const,
  };
}

function singleChoiceField(key: string) {
  return {
    key,
    label: key,
    helpText: null,
    defaultValue: null,
    visibleForActions: "all" as const,
    requiredForActions: [],
    kind: "singleChoice" as const,
    options: [{ value: "high", label: "High" }, { value: "low", label: "Low" }],
  };
}

function multipleChoiceField(key: string, defaultValue: readonly string[] | null) {
  return {
    key,
    label: key,
    helpText: null,
    defaultValue,
    visibleForActions: "all" as const,
    requiredForActions: [],
    kind: "multipleChoice" as const,
    options: [{ value: "high", label: "High" }, { value: "low", label: "Low" }],
    maxItems: 2,
  };
}

function currentFields(
  task: HumanTaskDefinitionV1,
  current: Readonly<Record<string, Exclude<PublicStructuredFormFieldValueV1["currentValue"], { kind: "absent" }>>>,
): readonly PublicStructuredFormFieldValueV1[] {
  return task.form.fields.map(({ key }) => ({
    key,
    currentValue: current[key] ?? { kind: "absent" },
    compatibility: "compatible",
  }));
}

function request(
  resolutionActionId: string,
  fields: Readonly<Record<string, unknown>>,
): StructuredWorkCompletionRequestV1 {
  return {
    schemaVersion: "bpmn-lean-structured-work-completion/v1",
    taskId,
    expectedClaimGeneration: 1,
    resolutionActionId,
    fields,
  };
}
