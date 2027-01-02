import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import type {
  FormValidationIssue,
  PublicFormValue,
  PublicStructuredTaskFormV1,
} from "@bpmn-lean/platform-contracts";
import { createElement, isValidElement } from "react";
import type { ComponentProps, ComponentType, ReactElement, ReactNode } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

import { pageOf } from "./hook-page.ts";
import { clickButton } from "./shared-button.ts";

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

test("a form of 32 full texts reaches the server with what the person entered, whether or not the action requires them", () => {
  const stored = "a".repeat(8_192);
  const text = form.taskDefinition.form.fields.find(({ kind }) => kind === "text")!;
  const keys = Array.from({ length: 32 }, (_, index) => `text${String(index).padStart(2, "0")}`);
  for (const requiredForActions of [[], ["approve"]]) {
    const long = {
      ...form, valueVersions: keys.map(() => "v".repeat(22)),
      taskDefinition: { ...form.taskDefinition, form: { ...form.taskDefinition.form,
        fields: keys.map((key) => ({ ...text, key, visibleForActions: "all", requiredForActions, minLength: 0, maxLength: 8_192 })) } },
      fields: keys.map((key) => ({ key, currentValue: { kind: "string", value: stored }, compatibility: "compatible" })),
    } as unknown as PublicStructuredTaskFormV1;
    const draft = module.initialStructuredFormDraft(long);
    const sent = (entries: Readonly<Record<string, unknown>>) => {
      const result = module.prepareStructuredFormSubmission(long, "approve", { ...draft, ...entries });
      assert.ok(result.kind === "accepted");
      return result.submission.fields;
    };
    assert.deepEqual(sent({ text31: "yes" }), { text31: "yes" });
    assert.deepEqual(Object.keys(sent({ text30: "b".repeat(8_192), text31: "" })), ["text30", "text31"], "an entry and an erased text are sent");
    const few = { ...long, taskDefinition: { ...long.taskDefinition, form: { ...long.taskDefinition.form, fields: long.taskDefinition.form.fields.slice(0, 7) } }, fields: long.fields.slice(0, 7) };
    const all = module.prepareStructuredFormSubmission(few, "approve", module.initialStructuredFormDraft(few));
    assert.equal(all.kind === "accepted" && Object.keys(all.submission.fields).length, 7, "a form that fits sends all it shows");
  }
});

test("a long form whose shown text is only a proposal by now goes through after the task was read again", () => {
  const proposal = "a".repeat(8_192);
  const text = form.taskDefinition.form.fields.find(({ kind }) => kind === "text")!;
  const keys = Array.from({ length: 9 }, (_, index) => `text${String(index)}`);
  const holding = (first: PublicFormValue) => ({
    ...form, valueVersions: keys.map(() => "v".repeat(22)),
    taskDefinition: { ...form.taskDefinition, form: { ...form.taskDefinition.form,
      fields: keys.map((key, index) => ({ ...text, key, defaultValue: index === 0 ? proposal : null, visibleForActions: "all", requiredForActions: ["approve"], minLength: 0, maxLength: 8_192 })) } },
    fields: keys.map((key, index) => ({ key, currentValue: index === 0 ? first : { kind: "string", value: proposal }, compatibility: "compatible" })),
  }) as unknown as PublicStructuredTaskFormV1;
  const page = opened(holding({ kind: "string", value: proposal }));
  page.press("Approve");
  page.read(holding({ kind: "absent" }), [{ code: "currentValueChanged", target: { kind: "field", key: "text0" } }]);
  assert.match(page.html, /was changed while you had this form open, and is now again as you opened it\. Submit again\./u);
  page.press("Approve");
  assert.deepEqual(page.sent.map(({ fields }) => Object.keys(fields)), [[], ["text0"]]);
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

/** The largest maximum a field can declare (`human-task-catalog-decoders.ts`), so that what the engine stores is the limit met. */
const widestMaximum = 8_192;

test("a text field says how much still fits, by its own maximum or by what the engine stores, and never cuts a text silently", () => {
  assert.match(reasonField(""), /<p[^>]*>Room for 8,192 more characters, fewer with letters such as ä or é and with symbols\.<\/p>/u);
  assert.match(reasonField("a".repeat(8_191)), />Room for 1 more character, fewer/u);
  assert.match(reasonField("", 2_048), />Room for 2,048 more characters\.</u, "the example form's own maximum, which the engine stores in any letters");
  assert.match(reasonField("a".repeat(8_193), 2_048), /Too long by 6,145 characters\. Shorten the text\./u, "the lower maximum counts");
  assert.match(reasonField("", 200), />Room for 200 more characters\.</u, "a number no letter can lower stands alone");
  assert.match(reasonField("a".repeat(8_192)), />Room for 0 more characters\.</u);
  assert.doesNotMatch(reasonField(""), /maxlength/iu);
  const [, described] = /<textarea[^>]*aria-describedby="([^"]+)"/u.exec(reasonField("")) ?? [];
  assert.ok(described?.split(" ").some((id) => reasonField("").includes(`id="${id}">Room for`)), "the note belongs to its field");
});

test("a text above what the engine stores is told at the field while one types, is not submitted, and names what to do", () => {
  const roomy = withReason(null, widestMaximum);
  for (const [value, excess] of [["a".repeat(8_193), "1 character"], ["ä".repeat(4_097), "1 character"], ["a".repeat(9_000), "808 characters"]] as const) {
    const html = reasonField(value);
    assert.match(html, new RegExp(`Too long by ${excess}\\. Shorten the text\\.`, "u"));
    assert.match(html, /<textarea[^>]*aria-invalid="true"/u);
    const prepared = module.prepareStructuredFormSubmission(roomy, "abort", {
      ...module.initialStructuredFormDraft(roomy), requestReference: "EXP-17", expenseDate: "2026-08-16", resolutionReason: value,
    });
    assert.deepEqual(prepared, { kind: "rejected", issues: [{ code: "valueTooLarge", target: { kind: "field", key: "resolutionReason" } }] });
    const refused = reasonField(value, widestMaximum, [{ code: "valueTooLarge", target: { kind: "field", key: "resolutionReason" } }]);
    assert.equal(refused.match(new RegExp(`Too long by ${excess}`, "gu"))?.length, 2, "in the summary and at the field");
  }
  const fits = module.prepareStructuredFormSubmission(roomy, "abort", {
    ...module.initialStructuredFormDraft(roomy), requestReference: "EXP-17", expenseDate: "2026-08-16", resolutionReason: "a".repeat(8_192),
  });
  assert.equal(fits.kind, "accepted");
});

test("a text outside its field's own bounds says by how much", () => {
  const issues = [{ code: "valueOutOfRange", target: { kind: "field", key: "resolutionReason" } }] as const;
  assert.match(reasonField("a".repeat(203), 200, issues), /Too long by 3 characters\. Shorten the text\./u);
  assert.match(reasonField("", 200, issues), /Enter at least 1 character\./u);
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

test("new texts that are too long altogether are told with the number of characters", () => {
  const html = renderToStaticMarkup(createElement(module.StructuredWorkForm, {
    form, issues: [{ code: "computedPatchTooLarge", target: { kind: "form" }, excessCharacters: 1_637 }], onSubmit: () => undefined,
  }));
  assert.match(html, /The new texts of this form are too long altogether, by about 1,637 characters\. Shorten the longest of them;/u);
});

/** The form with `currentValue`, which its field `key` cannot show. */
function withMisfit(key: string, currentValue: PublicFormValue): PublicStructuredTaskFormV1 {
  return { ...form, fields: form.fields.map((field) => field.key === key ? { key, currentValue, compatibility: "incompatible" } : field) };
}

/** The open form with everything a person can do to it; `read` gives it the task as it was read again. */
function opened(of: PublicStructuredTaskFormV1) {
  let [shown, issues, isDisabled] = [of, [] as readonly FormValidationIssue[], false];
  const sent: { resolutionActionId: string; fields: Readonly<Record<string, unknown>> }[] = [];
  const Form = module.StructuredWorkForm as (props: ComponentProps<typeof module.StructuredWorkForm>) => ReactNode;
  const page = pageOf(() => Form({ form: shown, issues, isDisabled, onSubmit: (submission) => { sent.push(submission); } }));
  const props = (isMeant: (props: ElementProps) => boolean) => elements(page.result).find(isMeant) ?? assert.fail("no such control is shown");
  return {
    sent,
    get html() { return renderToStaticMarkup(createElement("div", null, page.result)); },
    read: (next: PublicStructuredTaskFormV1, refusal: readonly FormValidationIssue[] = issues) => {
      [issues, isDisabled] = [refusal, refusal !== issues];
      page.draw();
      [shown, isDisabled] = [next, false];
      page.draw();
      // What an effect of the first drawing changed.
      page.draw();
    },
    enter: (key: string, value: unknown) => { props(({ field, onChange }) => field?.key === key && onChange !== undefined).onChange!(value); page.draw(); },
    /** Takes the stored value in place of the entry that would replace it, at the first field that offers it. */
    keep: (detail = 1) => { clickDrawn(elementIn(page.result, ({ onKeep }) => onKeep !== undefined), () => true, detail); page.draw(); },
    /** Presses a button that a note beside a field draws itself; `detail` 2 is the second of a pair. */
    choose: (label: string, detail = 1) => {
      clickDrawn(elementIn(page.result, ({ reason }) => reason !== undefined), ({ children }) => children === label, detail);
      page.draw();
    },
    /** Puts characters into a field that the browser cannot read as its kind of value, and so reports as empty. */
    garble: (key: string) => {
      const wrapper = props((candidate) => candidate["data-validation-target"] === key);
      wrapper.ref!({ querySelector: () => ({ focus: () => undefined, validity: { badInput: true } }), matches: () => false });
    },
    /** A mouse click at this moment; `detail` 2 is the second of a pair. */
    press: (label: string, detail = 1) => {
      clickButton(props((candidate) => candidate.children === label && candidate.onPress !== undefined), { detail, timeStamp: performance.now(), nativeEvent: { pointerType: "mouse" } });
      page.draw();
    },
  };
}

type ElementProps = Readonly<{ children?: ReactNode; entry?: unknown; reason?: string; "data-validation-target"?: string; onKeep?: () => void; ref?: (element: unknown) => void; field?: { key: string }; onChange?: (value: unknown) => void; onPress?: () => void }>;

/** The first element of a form whose props are meant. */
function elementIn(node: ReactNode, isMeant: (props: ElementProps) => boolean): ReactElement<ElementProps> | undefined {
  if (Array.isArray(node)) return node.map((child) => elementIn(child, isMeant)).find((found) => found !== undefined);
  if (!isValidElement<ElementProps>(node)) return undefined;
  return isMeant(node.props) ? node : elementIn(node.props.children, isMeant);
}

/** A mouse click on a button that a component of the form draws itself; `detail` 2 is the second of a pair. */
function clickDrawn(part: ReactElement<ElementProps> | undefined, isMeant: (props: ElementProps) => boolean, detail: number): void {
  const { type, props } = part ?? assert.fail("no such part is shown");
  const button = elements((type as (own: ElementProps) => ReactNode)(props)).find((drawn) => drawn.onPress !== undefined && isMeant(drawn));
  clickButton(button ?? assert.fail("no such button is shown"), { detail, timeStamp: performance.now(), nativeEvent: { pointerType: "mouse" } });
}

/** The props of every element that a form returned, without drawing the components among them. */
function elements(node: ReactNode): readonly ElementProps[] {
  if (Array.isArray(node)) return node.flatMap(elements);
  if (!isValidElement<ElementProps>(node)) return [];
  return [node.props, ...elements(node.props.children)];
}

const complete = { requestReference: { kind: "string", value: "EXP-17" }, expenseDate: { kind: "string", value: "2026-08-16" }, costCenter: { kind: "string", value: "sales" } } as const;

/** The form with these stored values and one version for each. */
function storing(values: Readonly<Record<string, PublicFormValue>>): PublicStructuredTaskFormV1 {
  const fields = form.fields.map((field) => current(field.key, { ...complete, ...values }[field.key] ?? field.currentValue));
  return { ...form, fields, valueVersions: fields.map(({ currentValue }) => JSON.stringify(currentValue)) };
}

const amount = (value: number) => storing({ approvedAmount: { kind: "integer", value } });
const changedAmount = { code: "currentValueChanged", target: { kind: "field", key: "approvedAmount" } } as const;

test("a value left alone that another step changed is followed, told with what it was, and submitted only by a second press", () => {
  for (const refusal of [undefined, [changedAmount]]) {
    const page = opened(amount(500));
    page.read(amount(5_000), refusal);
    assert.match(page.html, /When you opened it: 500\. Stored now: 5,000\./u);
    assert.match(page.html, /name="approvedAmount"[^>]*value="5000"|value="5000"[^>]*name="approvedAmount"/u);
    page.press("Approve");
    // The server's stop was the first one, and the values were in sight since then.
    if (refusal === undefined) {
      assert.equal(page.sent.length, 0);
      assert.match(page.html, /role="alert"[^]*Approved amount was changed while you had this form open/u);
      page.press("Approve");
    }
    assert.deepEqual(page.sent.map(({ fields }) => fields.approvedAmount), [5_000]);
  }
});

test("the second click of a quick pair submits nothing, as where the first click opened the task and put an action under it", () => {
  const page = opened(amount(500));
  page.press("Approve", 2);
  assert.equal(page.sent.length, 0);
  page.press("Approve");
  assert.equal(page.sent.length, 1);
});

test("an entered value stays when the stored one changes, and both stored values are told before it replaces them", () => {
  const page = opened(amount(500));
  page.enter("approvedAmount", "700");
  page.read(amount(5_000));
  assert.match(page.html, /When you opened it: 500\. Stored now: 5,000\.[^]*Submitting replaces 5,000 with 700\.[^]*>Keep 5,000</u);
  page.press("Approve");
  assert.equal(page.sent.length, 0);
  page.press("Approve");
  assert.deepEqual(page.sent.map(({ fields }) => fields.approvedAmount), [700]);
});

test("entries stay while the task cannot be read, and the same press submits them once it was read again", () => {
  const page = opened(amount(500));
  page.enter("approvedAmount", "700");
  page.press("Approve");
  page.read(amount(500), []);
  page.press("Approve");
  assert.deepEqual(page.sent.map(({ fields }) => fields.approvedAmount), [700, 700]);
});

test("a value that changes again between the first stop and the second press stops once more", () => {
  for (const refusal of [undefined, [changedAmount]]) {
    for (const entered of [undefined, "700"]) {
      const page = opened(amount(500));
      if (entered !== undefined) page.enter("approvedAmount", entered);
      page.read(amount(5_000), refusal);
      if (refusal === undefined) page.press("Approve");
      page.read(amount(6_000));
      page.press("Approve");
      assert.equal(page.sent.length, 0, "the person was told of 5,000 and not of 6,000");
      assert.match(page.html, /When you opened it: 500\. Stored now: 6,000\./u);
      page.press("Approve");
      assert.deepEqual(page.sent.map(({ fields }) => fields.approvedAmount), [entered === undefined ? 6_000 : 700]);
    }
  }
});

test("a value that was changed and changed back holds nobody up, and says so with the value in between", () => {
  for (const refusal of [undefined, [changedAmount]]) {
    const page = opened(amount(500));
    page.read(amount(5_000), refusal);
    if (refusal === undefined) page.press("Approve");
    page.read(amount(500));
    assert.match(page.html, /Changed while you had this form open to 5,000, and back to 500\./u);
    assert.doesNotMatch(page.html, /Compare the values/u);
    page.press("Approve");
    assert.deepEqual(page.sent.map(({ fields }) => fields.approvedAmount), [500]);
    page.read(amount(5_000));
    page.press("Approve");
    assert.equal(page.sent.length, 1, "the same change once more is news again");
  }
});

test("a value that is back before the page has read it again is told as such", () => {
  const page = opened(amount(500));
  page.read(amount(500), [changedAmount]);
  assert.match(page.html, /was changed while you had this form open, and is now again as you opened it\. Submit again\./u);
  page.press("Approve");
  assert.equal(page.sent.length, 1);
});

test("two values that read alike are shown where they differ, or with the reason why no difference is seen", () => {
  const between = (from: PublicFormValue, to: PublicFormValue, key = "requestReference") => {
    const page = opened(storing({ [key]: from }));
    page.read(storing({ [key]: to }));
    const [, before, now, remark] = /When you opened it: ([^<]*)\. Stored now: ([^<]*”)\.([^<]*)</u.exec(page.html) ?? assert.fail(page.html);
    return { before, now, remark: remark!.trim() };
  };
  const text = (value: string): PublicFormValue => ({ kind: "string", value });
  const alike = "a".repeat(300);
  const long = between(text(`${alike}pay 500`), text(`${alike}pay 5000`));
  assert.ok(long.before!.endsWith("aapay 500”") && long.now!.endsWith("aapay 5000”"), JSON.stringify(long));
  assert.equal(long.remark, "Both begin alike and are shown from shortly before their first difference.");
  assert.equal(between(text(alike), text(`${alike}!`)).now!.endsWith("a!”"), true, "one is the beginning of the other");
  assert.equal(between(text("two words"), text("two  words")).remark, "They differ only in spaces, line breaks or characters that look alike.");
  assert.equal(between(text("a\nb"), text("a b")).remark, "They differ only in spaces, line breaks or characters that look alike.");
  assert.equal(between(text("low"), text("high")).remark, "");
});

test("two choices with one label are told apart by their own values, and no entry is called what is stored", () => {
  const named = (value: string) => {
    const of = storing({ costCenter: { kind: "string", value } });
    const fields = of.taskDefinition.form.fields.map((field) => field.kind === "singleChoice" ? { ...field, options: field.options.map((option) => ({ ...option, label: "Office" })) } : field);
    return { ...of, taskDefinition: { ...of.taskDefinition, form: { ...of.taskDefinition.form, fields } } } as PublicStructuredTaskFormV1;
  };
  const page = opened(named("sales"));
  page.enter("costCenter", "sales");
  page.read(named("engineering"));
  assert.match(page.html, /When you opened it: “sales”\. Stored now: “engineering”\. Both have the same label/u);
  assert.match(page.html, /Submitting replaces what is stored now with your entry\./u);
});

/** An amount that the form cannot show, in the version with this name. */
const hidden = (version: string): PublicStructuredTaskFormV1 => {
  const of = storing({});
  return { ...of, fields: of.fields.map((field) => field.key === "approvedAmount" ? { ...field, currentValue: { kind: "unsupported" as const }, compatibility: "incompatible" as const } : field),
    valueVersions: of.valueVersions.map((held, index) => of.fields[index]!.key === "approvedAmount" ? version : held) };
};

test("a change between two values that no form can show is submitted only after a choice at the field", () => {
  for (const [entered, label, submitted] of [
    [undefined, "Keep what is stored now", "left out"], [undefined, "Remove the stored value", null], ["7", "Replace what is stored now with my entry", 7],
  ] as const) {
    const page = opened(hidden("1"));
    if (entered !== undefined) page.enter("approvedAmount", entered);
    page.read(hidden("2"));
    page.press("Approve");
    page.press("Approve");
    assert.equal(page.sent.length, 0, "a second press is no comparison");
    assert.match(page.html, /role="alert"[^]*this form can show neither value\. Choose at the field/u);
    page.choose(label);
    page.press("Approve");
    assert.deepEqual(page.sent.map(({ fields }) => Object.hasOwn(fields, "approvedAmount") ? fields.approvedAmount : "left out"), [submitted]);
  }
});

test("a double click on a choice at such a field does not go on to remove what is stored", () => {
  for (const [entered, label, submitted] of [[undefined, "Keep what is stored now", "left out"], ["7", "Replace what is stored now with my entry", 7]] as const) {
    const page = opened(hidden("1"));
    if (entered !== undefined) page.enter("approvedAmount", entered);
    page.read(hidden("2"));
    // The stop that tells of the change, before the choice.
    page.press("Approve");
    page.choose(label);
    // The button that removes the stored value now stands where the one just pressed was.
    page.choose("Remove the stored value", 2);
    page.press("Approve");
    assert.deepEqual(page.sent.map(({ fields }) => Object.hasOwn(fields, "approvedAmount") ? fields.approvedAmount : "left out"), [submitted]);
    page.choose("Remove the stored value");
    page.press("Approve");
    assert.equal(page.sent.at(-1)!.fields.approvedAmount, null, "a single click counts");
  }
});

test("a double click on one Keep takes no entry from the next field, which the page may have moved under the pointer", () => {
  const holding = (amountNow: number, reference: string) => storing({ approvedAmount: { kind: "integer", value: amountNow }, requestReference: { kind: "string", value: reference } });
  const page = opened(holding(500, "EXP-17"));
  page.enter("requestReference", "EXP-18");
  page.enter("approvedAmount", "700");
  page.read(holding(5_000, "EXP-99"));
  // The stop that tells of both changes, before the choices.
  page.press("Approve");
  page.keep();
  page.keep(2);
  page.press("Approve");
  assert.deepEqual(page.sent.map(({ fields }) => [fields.requestReference, fields.approvedAmount]), [["EXP-99", 700]]);
});

test("a press that brings a field into sight submits nothing, and the next one submits what was seen", () => {
  const of = optional({ resolutionReason: { visibleForActions: ["request-changes"], defaultValue: "as agreed" } }, { resolutionReason: { kind: "absent" } });
  const page = opened(of);
  assert.doesNotMatch(page.html, /as agreed/u);
  page.press("Request changes");
  assert.equal(page.sent.length, 0);
  assert.match(page.html, /role="status">Nothing was submitted yet\. Request changes also covers: Resolution reason\. Look at what is there, then choose Request changes again\./u);
  assert.match(page.html, /as agreed/u);
  assert.doesNotMatch(page.html, /role="alert"/u);
  page.press("Request changes");
  assert.deepEqual(page.sent.map(({ fields }) => fields.resolutionReason), ["as agreed"]);
  const back = opened(of);
  back.press("Request changes");
  back.press("Approve");
  assert.equal(back.sent.length, 1, "all that Approve covers was in sight at opening");
});

test("a person whose entry meets a changed value can take the stored one, and long texts are not cut into the choice", () => {
  const page = opened(amount(500));
  page.enter("approvedAmount", "700");
  page.read(amount(5_000));
  page.keep();
  assert.doesNotMatch(page.html, /Submitting replaces/u);
  page.press("Approve");
  page.press("Approve");
  assert.deepEqual(page.sent.map(({ fields }) => fields.approvedAmount), [5_000]);

  const reference = (value: string) => storing({ requestReference: { kind: "string", value } });
  const long = opened(reference("a".repeat(100)));
  long.enter("requestReference", `${"a".repeat(100)}c`);
  long.read(reference(`${"a".repeat(100)}b`));
  assert.match(long.html, /Submitting replaces what is stored now with your entry\.[^]*>Keep what is stored now</u);
});

test("the form says what it does about changes, whatever is entered", () => {
  assert.ok(opened(form).html.includes("If something this action asks you to decide on or replace has changed, we show you before you proceed."));
});

/** The complete form with other field definitions, every field optional. */
function optional(changes: Readonly<Record<string, object>>, values: Readonly<Record<string, PublicFormValue>> = {}): PublicStructuredTaskFormV1 {
  const of = storing({ expenseDate: { kind: "null" }, ...values });
  const fields = of.taskDefinition.form.fields.map((field) => ({ ...field, requiredForActions: [], visibleForActions: "all", ...changes[field.key] }));
  return { ...of, taskDefinition: { ...of.taskDefinition, form: { ...of.taskDefinition.form, fields } } } as unknown as PublicStructuredTaskFormV1;
}

test("an optional text, number or date that is entered and then erased is blank again", () => {
  for (const [key, entry] of [["resolutionReason", "Duplicate"], ["approvedAmount", "7"], ["expenseDate", "2026-08-16"]] as const) {
    const page = opened(optional({}));
    page.press("Approve");
    page.enter(key, entry);
    page.enter(key, "");
    page.press("Approve");
    assert.equal(page.sent.length, 2, page.html);
    assert.equal(page.sent[1]!.fields[key], null, key);
    assert.deepEqual(page.sent[1], page.sent[0], "as if nothing had been entered");
  }
  const stored = opened(optional({}, { approvedAmount: { kind: "integer", value: 500 } }));
  stored.enter("approvedAmount", "");
  stored.press("Approve");
  assert.equal(stored.sent[0]?.fields.approvedAmount, null, "an erased value is removed");
});

test("an erased text stays an empty text only where the field takes one and something was stored", () => {
  for (const [value, submitted] of [[{ kind: "null" }, null], [{ kind: "string", value: "Duplicate" }, ""]] as const) {
    const page = opened(optional({ resolutionReason: { minLength: 0 } }, { resolutionReason: value }));
    page.enter("resolutionReason", "Other");
    page.enter("resolutionReason", "");
    page.press("Approve");
    assert.equal(page.sent[0]?.fields.resolutionReason, submitted);
  }
});

test("an erased entry of a field the action requires is refused", () => {
  const page = opened(storing({}));
  page.enter("requestReference", "");
  page.press("Approve");
  assert.equal(page.sent.length, 0);
  assert.match(page.html, /Enter at least 1 character\./u);
});

test("characters that are no number or no complete date are never taken for a blank field", () => {
  for (const [key, told] of [["approvedAmount", /Enter a whole number from 0 to 1000000\./u], ["expenseDate", /Enter a valid calendar date\./u]] as const) {
    const page = opened(optional({}));
    page.garble(key);
    page.press("Approve");
    assert.equal(page.sent.length, 0);
    assert.match(page.html, told);
  }
});

test("each further change stops once more, a change back is none, and one of a field the action hides stops nothing", () => {
  const page = opened(amount(500));
  page.read(amount(5_000), [changedAmount]);
  page.read(amount(6_000));
  page.press("Approve");
  assert.equal(page.sent.length, 0);
  page.press("Request changes");
  assert.equal(page.sent.length, 0, "the reason is missing");
  page.enter("resolutionReason", "Too high");
  page.read(amount(7_000));
  page.press("Request changes");
  assert.deepEqual(page.sent, [{ resolutionActionId: "request-changes", fields: {
    requestReference: "EXP-17", expenseDate: "2026-08-16", costCenter: "sales", riskFlags: [], notifySubmitter: false, resolutionReason: "Too high",
  } }]);
  const back = opened(amount(500));
  back.read(amount(5_000));
  back.read(amount(500));
  assert.doesNotMatch(back.html, /When you opened it/u);
  back.press("Approve");
  assert.equal(back.sent.length, 1);
});

test("each action says which fields it does not change", () => {
  const { html } = opened(form);
  assert.match(html, /Approve – Not changed by this choice: Resolution reason</u);
  assert.match(html, /Abort – Not changed by this choice: Approved amount</u);
});

test("a stored value that does not fit is told beside its empty field and stays, is replaced or is removed", () => {
  for (const [value, told] of [
    [{ kind: "string", value: "500" }, "“500”, which is not a whole number"], [{ kind: "unsupported" }, "a value that a form cannot show"],
  ] as const) {
    const filled = storing({});
    const of = { ...filled, fields: filled.fields.map((field) => field.key === "approvedAmount" ? { ...field, currentValue: value, compatibility: "incompatible" as const } : field) };
    const page = opened(of);
    assert.ok(page.html.includes(`Stored here: ${told}. If you enter nothing, it stays.`), page.html);
    page.press("Approve");
    page.enter("approvedAmount", "5");
    page.press("Approve");
    page.enter("approvedAmount", "");
    page.press("Approve");
    assert.match(page.html, />Remove the stored value</u);
    page.enter("approvedAmount", null);
    page.press("Approve");
    assert.deepEqual(page.sent.map(({ fields: submitted }) => Object.hasOwn(submitted, "approvedAmount") ? submitted.approvedAmount : "left out"), ["left out", 5, "left out", null]);
  }
});

test("a stored value that does not fit a field the action requires asks for an entry", () => {
  const misfit = withMisfit("resolutionReason", { kind: "boolean", value: false });
  const draft = { ...module.initialStructuredFormDraft(misfit), requestReference: "EXP-17", expenseDate: "2026-08-16", costCenter: "engineering" };
  assert.deepEqual(module.prepareStructuredFormSubmission(misfit, "abort", draft), {
    kind: "rejected", issues: [{ code: "requiredFieldMissing", target: { kind: "field", key: "resolutionReason" } }],
  });
  const replaced = module.prepareStructuredFormSubmission(misfit, "abort", { ...draft, resolutionReason: "Duplicate" });
  assert.equal(replaced.kind === "accepted" ? replaced.submission.fields.resolutionReason : replaced, "Duplicate");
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

/** The form with its *Resolution reason* shown for every action, starting with `value` and at most `maxLength` characters long. */
function withReason(value: string | null, maxLength: number): PublicStructuredTaskFormV1 {
  const { taskDefinition } = form;
  const fields = taskDefinition.form.fields.map((field) =>
    field.kind === "text" && field.key === "resolutionReason" ? { ...field, visibleForActions: "all" as const, defaultValue: value, maxLength } : field);
  return { ...form, taskDefinition: { ...taskDefinition, form: { ...taskDefinition.form, fields } } } as PublicStructuredTaskFormV1;
}

/** The *Resolution reason* of the rendered `withReason`, whose own maximum is by default the largest one. */
function reasonField(value: string, maxLength = widestMaximum, issues: readonly FormValidationIssue[] = []): string {
  const html = renderToStaticMarkup(createElement(module.StructuredWorkForm, { form: withReason(value, maxLength), issues, onSubmit: () => undefined }));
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
    valueVersions: ["1", "2", "3", "4", "5", "6", "7"],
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
