import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import { FormValidationIssueCode } from "@bpmn-lean/platform-contracts";
import type {
  FormValidationIssue,
  PublicFormValue,
  PublicStructuredTaskFormV1,
} from "@bpmn-lean/platform-contracts";
import { createElement } from "react";
import type { ComponentType } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

const dependencies = [
  "react/jsx-runtime",
  "react",
  "@bpmn-lean/platform-ui-kit",
] as const;
const built = await build({
  configFile: false,
  logLevel: "silent",
  build: {
    minify: false,
    ssr: fileURLToPath(new URL("../src/structured-work-form.tsx", import.meta.url)),
    target: "esnext",
    write: false,
    rollupOptions: {
      external: (id) => dependencies.includes(id as typeof dependencies[number]),
    },
  },
});
if (Array.isArray(built) || !("output" in built)) {
  throw new Error("Unexpected structured Work form build result.");
}
const chunk = built.output.find((entry) => entry.type === "chunk");
if (chunk === undefined) throw new Error("Structured Work form test bundle is missing.");
let runnable = chunk.code;
for (const dependency of dependencies) {
  runnable = runnable.replaceAll(`'${dependency}'`, JSON.stringify(import.meta.resolve(dependency)));
  runnable = runnable.replaceAll(`"${dependency}"`, JSON.stringify(import.meta.resolve(dependency)));
}
const module = await import(
  `data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`
) as Readonly<{
  StructuredWorkForm: ComponentType<Readonly<{
    form: PublicStructuredTaskFormV1;
    isDisabled?: boolean;
    issues: readonly FormValidationIssue[];
    onSubmit: (submission: Readonly<{
      resolutionActionId: string;
      fields: Readonly<Record<string, unknown>>;
    }>) => void;
  }>>;
  initialStructuredFormDraft: (
    form: PublicStructuredTaskFormV1,
  ) => Readonly<Record<string, unknown>>;
  prepareStructuredFormSubmission: (
    form: PublicStructuredTaskFormV1,
    resolutionActionId: string,
    draft: Readonly<Record<string, unknown>>,
  ) =>
    | Readonly<{
        kind: "accepted";
        submission: Readonly<{
          resolutionActionId: string;
          fields: Readonly<Record<string, unknown>>;
        }>;
      }>
    | Readonly<{ kind: "rejected"; issues: readonly FormValidationIssue[] }>;
  structuredFormStateKey: (form: PublicStructuredTaskFormV1) => string;
  visibleStructuredFields: (
    form: PublicStructuredTaskFormV1,
    resolutionActionId: string,
  ) => PublicStructuredTaskFormV1["taskDefinition"]["form"]["fields"];
}>;

const form = structuredForm();

test("uses current values before defaults without collapsing Boolean false", () => {
  const draft = module.initialStructuredFormDraft(form);

  assert.equal(draft.notifySubmitter, false);
  assert.deepEqual(draft.riskFlags, []);
  assert.equal(draft.approvedAmount, null);
});

test("reveals and requires resolution reason only for the matching action", () => {
  assert.deepEqual(
    module.visibleStructuredFields(form, "approve").map(({ key }) => key),
    ["requestReference", "expenseDate", "approvedAmount", "costCenter", "riskFlags", "notifySubmitter"],
  );
  assert.deepEqual(
    module.visibleStructuredFields(form, "abort").map(({ key }) => key),
    ["requestReference", "expenseDate", "costCenter", "riskFlags", "notifySubmitter", "resolutionReason"],
  );

  const rejected = module.prepareStructuredFormSubmission(form, "abort", {
    ...module.initialStructuredFormDraft(form),
    requestReference: "EXP-17",
    expenseDate: "2026-08-16",
    resolutionReason: null,
  });
  assert.equal(rejected.kind, "rejected");
  if (rejected.kind === "rejected") {
    assert.deepEqual(rejected.issues, [{
      code: "requiredFieldNull",
      target: { kind: "field", key: "resolutionReason" },
    }]);
  }
});

test("canonicalizes multiple-choice selections into catalog order and preserves empty arrays", () => {
  const accepted = module.prepareStructuredFormSubmission(form, "approve", {
    ...module.initialStructuredFormDraft(form),
    requestReference: "EXP-17",
    expenseDate: "2026-08-16",
    costCenter: "engineering",
    riskFlags: ["receipt", "duplicate"],
  });
  assert.equal(accepted.kind, "accepted");
  if (accepted.kind === "accepted") {
    assert.deepEqual(accepted.submission.fields.riskFlags, ["duplicate", "receipt"]);
  }

  const empty = module.prepareStructuredFormSubmission(form, "approve", {
    ...module.initialStructuredFormDraft(form),
    requestReference: "EXP-17",
    expenseDate: "2026-08-16",
    costCenter: "engineering",
    riskFlags: [],
  });
  assert.equal(empty.kind, "accepted");
  if (empty.kind === "accepted") assert.deepEqual(empty.submission.fields.riskFlags, []);
});

test("submits every catalog key as a field of its own, also one that names a member of Object.prototype", () => {
  for (const key of ["__proto__", "constructor", "toString", "hasOwnProperty"]) {
    const renamed: PublicStructuredTaskFormV1 = {
      ...form,
      taskDefinition: {
        ...form.taskDefinition,
        form: {
          ...form.taskDefinition.form,
          fields: form.taskDefinition.form.fields.map((field) => field.kind === "integer" ? { ...field, key } : field),
        },
      },
      fields: form.fields.map((field) => field.key === "approvedAmount" ? { key, currentValue: { kind: "integer", value: 7 }, compatibility: "compatible" } : field),
    };
    const draft = module.initialStructuredFormDraft(renamed);
    assert.equal(Object.getOwnPropertyDescriptor(draft, key)?.value, 7, key);
    const result = module.prepareStructuredFormSubmission(renamed, "approve", {
      ...draft, requestReference: "EXP-17", expenseDate: "2026-08-16", costCenter: "engineering",
    });
    assert.ok(result.kind === "accepted", key);
    assert.equal(Object.getOwnPropertyDescriptor(result.submission.fields, key)?.value, 7, key);
    assert.match(JSON.stringify(result.submission.fields), new RegExp(`"${key}":7`, "u"));
  }
});

test("answers an integer below the field's minimum as out of range, as the server does, and never as another type", () => {
  for (const approvedAmount of ["-5", -5, "1000001"]) {
    assert.deepEqual(module.prepareStructuredFormSubmission(form, "approve", {
      ...module.initialStructuredFormDraft(form),
      requestReference: "EXP-17",
      expenseDate: "2026-08-16",
      costCenter: "engineering",
      approvedAmount,
    }), {
      kind: "rejected",
      issues: [{ code: "valueOutOfRange", target: { kind: "field", key: "approvedAmount" } }],
    }, JSON.stringify(approvedAmount));
  }
});

test("a field whose minimum lies below zero shows, takes and submits a negative Integer", () => {
  const signed = withAmount({ minimum: -10 }, -3);
  const draft = { ...module.initialStructuredFormDraft(signed), requestReference: "EXP-17", expenseDate: "2026-08-16", costCenter: "engineering" };
  for (const [approvedAmount, value] of [[-3, -3], ["-10", -10]] as const) {
    const result = module.prepareStructuredFormSubmission(signed, "approve", { ...draft, approvedAmount });
    assert.equal(result.kind === "accepted" ? result.submission.fields.approvedAmount : result, value);
  }
  const input = (of: PublicStructuredTaskFormV1) => renderToStaticMarkup(createElement(module.StructuredWorkForm, {
    form: of, issues: [], onSubmit: () => undefined,
  })).match(/<input[^>]*name="approvedAmount"[^>]*>/u)?.[0] ?? "";
  assert.match(input(signed), /value="-3"/u);
  assert.match(input(signed), /min="-10"/u);
  assert.doesNotMatch(input(signed), /inputMode="numeric"/iu, "the numeric keypad of a telephone may have no minus sign");
  assert.match(input(form), /inputMode="numeric"/iu);
});

test("a current Integer below the field's minimum leaves the form open and the field says its range", () => {
  const outside = withAmount({}, -3);
  const issue = { code: "valueOutOfRange", target: { kind: "field", key: "approvedAmount" } } as const;
  assert.deepEqual(module.prepareStructuredFormSubmission(outside, "approve", {
    ...module.initialStructuredFormDraft(outside), requestReference: "EXP-17", expenseDate: "2026-08-16", costCenter: "engineering",
  }), { kind: "rejected", issues: [issue] });
  const html = renderToStaticMarkup(createElement(module.StructuredWorkForm, { form: outside, issues: [issue], onSubmit: () => undefined }));
  assert.match(html, /Enter a whole number from 0 to 1000000\./u);
  assert.doesNotMatch(html, /unavailable/u);
});

test("a text field says how much still fits, by its own maximum or by what the engine stores, and never cuts a text silently", () => {
  assert.match(reasonField(""), /<p[^>]*>Room for 1,024 more characters, fewer with letters such as ä or é and with symbols\.<\/p>/u);
  assert.match(reasonField("a".repeat(1_023)), />Room for 1 more character, fewer/u);
  assert.match(reasonField("", 200), />Room for 200 more characters\.</u, "a number no letter can lower stands alone");
  assert.match(reasonField("a".repeat(1_024)), />Room for 0 more characters\.</u);
  assert.doesNotMatch(reasonField(""), /maxlength/iu);
  const [, described] = /<textarea[^>]*aria-describedby="([^"]+)"/u.exec(reasonField("")) ?? [];
  assert.ok(described?.split(" ").some((id) => reasonField("").includes(`id="${id}">Room for`)), "the note belongs to its field");
});

test("a text above what the engine stores is told at the field while one types, is not submitted, and names what to do", () => {
  for (const [value, excess] of [["a".repeat(1_025), "1 character"], ["ä".repeat(513), "1 character"], ["a".repeat(2_000), "976 characters"]] as const) {
    const html = reasonField(value);
    assert.match(html, new RegExp(`Too long by ${excess}\\. Shorten the text\\.`, "u"));
    assert.match(html, /<textarea[^>]*aria-invalid="true"/u);
    const prepared = module.prepareStructuredFormSubmission(form, "abort", {
      ...module.initialStructuredFormDraft(form), requestReference: "EXP-17", expenseDate: "2026-08-16", resolutionReason: value,
    });
    assert.deepEqual(prepared, { kind: "rejected", issues: [{ code: "valueTooLarge", target: { kind: "field", key: "resolutionReason" } }] });
    const refused = reasonField(value, 2_048, [{ code: "valueTooLarge", target: { kind: "field", key: "resolutionReason" } }]);
    assert.equal(refused.match(new RegExp(`Too long by ${excess}`, "gu"))?.length, 2, "in the summary and at the field");
  }
  const fits = module.prepareStructuredFormSubmission(form, "abort", {
    ...module.initialStructuredFormDraft(form), requestReference: "EXP-17", expenseDate: "2026-08-16", resolutionReason: "a".repeat(1_024),
  });
  assert.equal(fits.kind, "accepted");
});

test("a text outside its field's own bounds says by how much", () => {
  const issues = [{ code: "valueOutOfRange", target: { kind: "field", key: "resolutionReason" } }] as const;
  assert.match(reasonField("a".repeat(203), 200, issues), /Too long by 3 characters\. Shorten the text\./u);
  assert.match(reasonField("", 200, issues), /Enter at least 1 character\./u);
});

test("an action whose own value the engine cannot store says that no entry helps", () => {
  const { taskDefinition } = form;
  const [approve, ...others] = taskDefinition.form.actions;
  const broken = { ...form, taskDefinition: { ...taskDefinition, form: { ...taskDefinition.form, actions: [{ ...approve!, resolutionValue: "a".repeat(1_025) }, ...others] } } } as unknown as PublicStructuredTaskFormV1;
  const result = module.prepareStructuredFormSubmission(broken, "approve", module.initialStructuredFormDraft(broken));
  assert.deepEqual(result, { kind: "rejected", issues: [{ code: "valueTooLarge", target: { kind: "resolutionAction" } }] });
  const issues: readonly FormValidationIssue[] = [{ code: FormValidationIssueCode.ValueTooLarge, target: { kind: "resolutionAction" } }];
  const html = renderToStaticMarkup(createElement(module.StructuredWorkForm, { form: broken, issues, onSubmit: () => undefined }));
  assert.match(html, /This choice cannot be submitted, whatever you enter: its own value in the process model is longer than the engine can store\./u);
});

test("renders every field kind and ordered action without leaking server details", () => {
  const html = renderToStaticMarkup(createElement(module.StructuredWorkForm, {
    form,
    issues: [{ code: "requiredFieldMissing", target: { kind: "field", key: "requestReference" } }],
    onSubmit: () => undefined,
  }));

  for (const label of [
    "Request reference",
    "Expense date",
    "Approved amount",
    "Cost center",
    "Risk flags",
    "Notify submitter",
  ]) {
    assert.match(html, new RegExp(label, "u"));
  }
  assert.match(html, /Approve/u);
  assert.match(html, /Request changes/u);
  assert.match(html, /Abort/u);
  assert.match(html, /data-validation-target="requestReference"/u);
  assert.doesNotMatch(html, /zod|stack|workflow|task queue|event history/iu);
});

test("keeps the server's field issues in sight while the form waits for the task to be read again", () => {
  const html = renderToStaticMarkup(createElement(module.StructuredWorkForm, {
    form,
    isDisabled: true,
    issues: [{ code: "requiredFieldMissing", target: { kind: "field", key: "requestReference" } }],
    onSubmit: () => undefined,
  }));
  assert.match(html, /role="alert"[^>]*><p>Check the highlighted form input\.<\/p>/u);
  assert.match(html, /aria-invalid="true"/u);
  const buttons = html.match(/<button\b[^>]*>/gu) ?? [];
  assert.ok(buttons.length > 0 && buttons.every((button) => button.includes(' disabled=""')));
});

/** The form with `currentValue`, which its field `key` cannot show. */
function withIncompatible(key: string, currentValue: PublicFormValue): PublicStructuredTaskFormV1 {
  return { ...form, fields: form.fields.map((field) => field.key === key ? { key, currentValue, compatibility: "incompatible" } : field) };
}

function rendered(of: PublicStructuredTaskFormV1): Readonly<{ html: string; disabled: readonly string[] }> {
  const html = renderToStaticMarkup(createElement(module.StructuredWorkForm, { form: of, issues: [], onSubmit: () => undefined }));
  const disabled = [...html.matchAll(/<button\b([^>]*)>([^<]*)/gu)].filter(([, attributes]) => attributes!.includes(' disabled=""')).map(([, , label]) => label!);
  return { html, disabled };
}

for (const currentValue of [{ kind: "string", value: "false" }, { kind: "unsupported" }] as const) {
  test(`a ${currentValue.kind} value that a field of every action cannot show makes the form unavailable`, () => {
    const { html } = rendered(withIncompatible("notifySubmitter", currentValue));
    assert.equal(/<(?:input|textarea|select|button)\b/u.test(html), false, "no control and no action is offered");
    assert.match(html, /role="alert"[^]*unavailable[^]*Notify submitter/u);
  });
}

for (const currentValue of [{ kind: "boolean", value: false }, { kind: "unsupported" }] as const) {
  test(`a ${currentValue.kind} value that a field cannot show leaves the actions that hide the field`, () => {
    const reason = withIncompatible("resolutionReason", currentValue);
    const { html, disabled } = rendered(reason);
    assert.deepEqual(disabled, ["Request changes", "Abort"]);
    assert.match(html, /role="note"[^]*Request changes[^]*Resolution reason[^]*Abort[^]*Resolution reason/u);
    const draft = { ...module.initialStructuredFormDraft(reason), requestReference: "EXP-17", expenseDate: "2026-08-16", costCenter: "engineering" };
    const approved = module.prepareStructuredFormSubmission(reason, "approve", draft);
    assert.ok(approved.kind === "accepted" && !Object.hasOwn(approved.submission.fields, "resolutionReason"), JSON.stringify(approved));
    assert.deepEqual(module.prepareStructuredFormSubmission(reason, "abort", { ...draft, resolutionReason: "Duplicate" }), {
      kind: "rejected", issues: [{ code: "currentValueIncompatible", target: { kind: "field", key: "resolutionReason" } }],
    });
  });
}

test("the form opens with an action that can be taken, never with a field that cannot be shown", () => {
  const { html, disabled } = rendered(withIncompatible("approvedAmount", { kind: "unsupported" }));
  assert.deepEqual(disabled, ["Approve"]);
  assert.doesNotMatch(html, /name="approvedAmount"/u);
  assert.match(html, /name="resolutionReason"/u);
});

test("changes the state key when exact task or catalog identity changes", () => {
  const key = module.structuredFormStateKey(form);
  assert.notEqual(key, module.structuredFormStateKey({
    ...form,
    taskDefinition: { ...form.taskDefinition, elementId: "OtherTask" },
  }));
  assert.notEqual(key, module.structuredFormStateKey({
    ...form,
    catalogIdentity: { ...form.catalogIdentity, sourceSha256: "b".repeat(64) },
  }));
});

/** The rendered form whose *Resolution reason*, shown for every action, starts with `value`. */
function reasonField(value: string, maxLength = 2_048, issues: readonly FormValidationIssue[] = []): string {
  const { taskDefinition } = form;
  const fields = taskDefinition.form.fields.map((field) =>
    field.kind === "text" && field.key === "resolutionReason" ? { ...field, visibleForActions: "all" as const, defaultValue: value, maxLength } : field);
  const started = { ...form, taskDefinition: { ...taskDefinition, form: { ...taskDefinition.form, fields } } } as PublicStructuredTaskFormV1;
  const html = renderToStaticMarkup(createElement(module.StructuredWorkForm, { form: started, issues, onSubmit: () => undefined }));
  return html.slice(0, html.indexOf('data-validation-target="requestReference"')) + html.slice(html.indexOf('data-validation-target="resolutionReason"'));
}

/** The form with `bounds` on its *Approved amount* field and `value` as the field's current value. */
function withAmount(bounds: Readonly<{ minimum?: number }>, value: number): PublicStructuredTaskFormV1 {
  const { taskDefinition } = form;
  return {
    ...form,
    taskDefinition: {
      ...taskDefinition,
      form: {
        ...taskDefinition.form,
        fields: taskDefinition.form.fields.map((field) => field.kind === "integer" ? { ...field, ...bounds } : field),
      },
    },
    fields: form.fields.map((field) => field.key === "approvedAmount" ? current("approvedAmount", { kind: "integer", value }) : field),
  };
}

function structuredForm(): PublicStructuredTaskFormV1 {
  return {
    schemaVersion: "bpmn-lean-structured-task-form/v1",
    catalogIdentity: {
      processId: "Process_ExpenseExceptionReview",
      version: 1,
      sourceSha256: "a".repeat(64),
      semanticProfile: "bpmn-2.0.2",
    },
    taskDefinition: {
      elementId: "ReviewException",
      description: "Review the expense exception and choose a resolution.",
      worklistPriority: 80,
      form: {
        schemaVersion: "bpmn-lean-structured-form/v1",
        resolutionVariable: "resolution",
        fields: [
          text("requestReference", "Request reference", "all", ["approve", "request-changes", "abort"], false),
          { ...base("date", "expenseDate", "Expense date", "all", ["approve", "request-changes", "abort"]), defaultValue: null },
          { ...base("integer", "approvedAmount", "Approved amount", ["approve"], []), helpText: "Whole currency units", defaultValue: null, minimum: 0, maximum: 1_000_000 },
          { ...base("singleChoice", "costCenter", "Cost center", "all", ["approve", "request-changes"]), defaultValue: null, options: [{ value: "engineering", label: "Engineering" }, { value: "sales", label: "Sales" }] },
          { ...base("multipleChoice", "riskFlags", "Risk flags", "all", []), defaultValue: [], options: [{ value: "duplicate", label: "Possible duplicate" }, { value: "policy", label: "Policy exception" }, { value: "receipt", label: "Missing receipt" }], maxItems: 3 },
          { ...base("boolean", "notifySubmitter", "Notify submitter", "all", []), defaultValue: true },
          text("resolutionReason", "Resolution reason", ["request-changes", "abort"], ["request-changes", "abort"], true),
        ],
        actions: [
          { id: "approve", label: "Approve", intent: "primary", resolutionValue: "approved" },
          { id: "request-changes", label: "Request changes", intent: "neutral", resolutionValue: "changes-requested" },
          { id: "abort", label: "Abort", intent: "destructive", resolutionValue: "aborted" },
        ],
      },
    },
    fields: [
      current("requestReference", { kind: "absent" }),
      current("expenseDate", { kind: "absent" }),
      current("approvedAmount", { kind: "null" }),
      current("costCenter", { kind: "absent" }),
      current("riskFlags", { kind: "absent" }),
      current("notifySubmitter", { kind: "boolean", value: false }),
      current("resolutionReason", { kind: "absent" }),
    ],
  };
}

function base<
  const Kind extends "boolean" | "integer" | "date" | "singleChoice" | "multipleChoice",
>(
  kind: Kind,
  key: string,
  label: string,
  visibleForActions: "all" | string[],
  requiredForActions: string[],
) {
  return { kind, key, label, helpText: null, visibleForActions, requiredForActions } as const;
}

function text(
  key: string,
  label: string,
  visibleForActions: "all" | string[],
  requiredForActions: string[],
  multiline: boolean,
) {
  return {
    kind: "text" as const,
    key,
    label,
    helpText: null,
    defaultValue: null,
    visibleForActions,
    requiredForActions,
    multiline,
    minLength: 1,
    maxLength: 2048,
  };
}

function current(
  key: string,
  currentValue: PublicStructuredTaskFormV1["fields"][number]["currentValue"],
) {
  return { key, currentValue, compatibility: "compatible" as const };
}
