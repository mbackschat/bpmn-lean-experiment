import assert from "node:assert/strict";
import test from "node:test";

import type {
  HumanTaskDefinitionV1,
  PublicStructuredFormFieldValueV1,
  StructuredWorkCompletionRequestV1,
} from "@bpmn-lean/platform-contracts";

import {
  computeStructuredFormCompletion,
  projectStructuredCurrentFieldValues,
} from "@bpmn-lean/platform-work";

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
  const task = definition([{ ...textField("reason", null), maxLength: 2_048 }]);
  const submit = (reason: string) => computeStructuredFormCompletion(task, currentFields(task, {}), request("approve", { reason }));
  for (const fitting of ["a".repeat(1_024), "ä".repeat(512), "😀".repeat(256)]) assert.equal(submit(fitting).kind, "accepted");
  for (const tooLong of ["a".repeat(1_025), "ä".repeat(513), "😀".repeat(257), "a".repeat(2_000)]) {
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

test("an action whose own value the engine cannot store is refused at the action, before anything is sent", () => {
  const task = definition([textField("reference", null)]);
  const [approve, abort] = task.form.actions;
  const long = { ...task, form: { ...task.form, actions: [{ ...approve!, resolutionValue: "a".repeat(1_025) }, abort!] } } as HumanTaskDefinitionV1;
  assert.deepEqual(computeStructuredFormCompletion(long, currentFields(long, {}), request("approve", {})), {
    kind: "formValidationFailed",
    issues: [{ code: "valueTooLarge", target: { kind: "resolutionAction" } }],
  });
  assert.equal(computeStructuredFormCompletion(long, currentFields(long, {}), request("abort", {})).kind, "accepted");
});

test("reports an overflow of the canonical patch as a whole-form issue", () => {
  // Each control character takes six bytes of canonical JSON, so twelve full fields pass 65,536.
  const keys = Array.from({ length: 12 }, (_, index) => `large${String(index)}`);
  const task = definition(keys.map((key) => ({ ...textField(key, null), maxLength: 1_024 })));
  const result = computeStructuredFormCompletion(
    task,
    currentFields(task, {}),
    request("approve", Object.fromEntries(keys.map((key) => [key, "\u0001".repeat(1_024)]))),
  );
  assert.deepEqual(result, {
    kind: "formValidationFailed",
    issues: [{ code: "computedPatchTooLarge", target: { kind: "form" } }],
  });
});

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
