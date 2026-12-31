import { z } from "zod";

import {
  charactersToShorten,
  engineValueMaximumBytes,
  FormValidationIssueCode,
  textFieldRoom,
  workCompletionCanonicalJsonByteLength,
  workCompletionPatchByteLimit,
} from "@bpmn-lean/platform-contracts";
import type {
  FormValidationIssue,
  HumanTaskDefinitionV1,
  PublicFormValue,
  PublicStructuredFormFieldValueV1,
  StructuredFieldV1,
  StructuredWorkCompletionRequestV1,
} from "@bpmn-lean/platform-contracts";

import { formValueVersion, publicFormValueOf } from "./engine-form-value.js";
import type { WorkKeptValue } from "./work-contracts.js";

export type ComputedWorkSubmittedValue = Exclude<
  PublicFormValue,
  Readonly<{ kind: "absent" | "unsupported" }>
>;

export type ComputedWorkSubmittedBinding = Readonly<{
  key: string;
  value: ComputedWorkSubmittedValue | WorkKeptValue;
}>;

export type StructuredFormComputationResult =
  | Readonly<{
      kind: "accepted";
      resolutionActionId: string;
      /** The fields the request named, in canonical order. */
      submittedKeys: string[];
      submittedValues: readonly ComputedWorkSubmittedBinding[];
    }>
  | Readonly<{
      kind: "formValidationFailed";
      issues: readonly [FormValidationIssue, ...FormValidationIssue[]];
    }>;

const bindingByteLimit = 20_480;
const requestCandidateByteLimit = 131_072;
/** At least what the engine counts of a completion beside its values, its task and its identifier: the names of the members. */
const commandByteReserve = 1_024;
const calendarDate = /^(\d{4})-(\d{2})-(\d{2})$/u;

/**
 * The sole server authority for Product 2 action selection, field validation,
 * default/current resolution, multiple-choice normalization, and patch bounds. A request that names what it was shown
 * was compared with `currentFields` before ({@link changedSinceShown}). `actionId` is what the engine is sent it under.
 */
export function computeStructuredFormCompletion(
  taskDefinition: HumanTaskDefinitionV1,
  currentFields: readonly PublicStructuredFormFieldValueV1[],
  request: StructuredWorkCompletionRequestV1,
  actionId: string,
): StructuredFormComputationResult {
  const room = workCompletionPatchByteLimit - commandByteReserve - [request.taskId, actionId].reduce((sum, part) => sum + workCompletionCanonicalJsonByteLength(part), 0);
  return completionOf(taskDefinition, currentFields, request, { room });
}

/**
 * Whether `request` asks for what an earlier one with the same identifier was accepted for, whatever is stored by now. A
 * field that was kept has no value here, so the repeat has to leave it out as well or name the value it says it was shown.
 */
export function repeatsStructuredCompletion(
  taskDefinition: HumanTaskDefinitionV1,
  { submittedKeys, submittedValues }: Readonly<{ submittedKeys: readonly string[]; submittedValues: readonly ComputedWorkSubmittedBinding[] }>,
  request: StructuredWorkCompletionRequestV1,
): boolean {
  const fieldKeys = new Set(taskDefinition.form.fields.map(({ key }) => key));
  const kept = new Set(submittedValues.filter(({ value }) => value.kind === "kept").map(({ key }) => key));
  const sent = projectStructuredCurrentFieldValues(taskDefinition,
    submittedValues.filter(({ key }) => fieldKeys.has(key) && !kept.has(key)).map(({ key, value }) => ({ name: key, value })));
  if (sent === null) return false;
  const computation = completionOf(taskDefinition, sent, request, { kept });
  // The stored values stand in for the fields the repeat leaves out, so the values alone cannot tell that it does.
  return computation.kind === "accepted" && JSON.stringify(computation.submittedValues) === JSON.stringify(submittedValues) &&
    JSON.stringify(computation.submittedKeys) === JSON.stringify(submittedKeys);
}

/**
 * The completion `request` asks for: a first one within the `room` that the engine leaves its values, or the repeat of an
 * accepted one, which `kept` those fields. Only the first decides what is kept, since a repeat sees what was sent and not what
 * was stored, and only the first is judged by the room, since an earlier version accepted more.
 */
function completionOf(
  taskDefinition: HumanTaskDefinitionV1,
  currentFields: readonly PublicStructuredFormFieldValueV1[],
  request: StructuredWorkCompletionRequestV1,
  as: Readonly<{ room: number }> | Readonly<{ kept: ReadonlySet<string> }>,
): StructuredFormComputationResult {
  const keptBefore = "kept" in as ? as.kept : null;
  const action = taskDefinition.form.actions.find(
    ({ id }) => id === request.resolutionActionId,
  );
  if (action === undefined) {
    return rejected([issue(
      FormValidationIssueCode.UnknownResolutionAction,
      { kind: "resolutionAction" },
    )]);
  }
  const fieldsByKey = new Map(taskDefinition.form.fields.map((field) => [field.key, field]));
  const currentByKey = new Map(currentFields.map((field) => [field.key, field]));
  const issues: FormValidationIssue[] = [];
  const submittedKeys = Object.keys(request.fields).toSorted(compareScalarStrings);
  for (const key of submittedKeys) {
    if (!fieldsByKey.has(key)) {
      issues.push(issue(FormValidationIssueCode.UnknownField, { kind: "field", key }));
    }
  }
  for (const field of taskDefinition.form.fields) {
    if (Object.hasOwn(request.fields, field.key) && !isVisible(field, action.id)) {
      const key = field.key;
      issues.push(issue(FormValidationIssueCode.HiddenField, { kind: "field", key }));
    }
  }

  const submittedValues: ComputedWorkSubmittedBinding[] = [];
  // The fields whose stored value the completion writes again.
  const unchanged = new Set<string>();
  for (const [index, field] of taskDefinition.form.fields.entries()) {
    // The completion must name the task's whole OutputSet (docs/kernel/semantics/DATA-SEMANTICS-SPEC.md), so a field
    // hidden for this action cannot be left out. The engine reads its value as it completes the task: one sent from
    // here would undo what another branch wrote in between. The field shows nothing, so a value it could not show is kept too.
    if (!isVisible(field, action.id)) {
      submittedValues.push({ key: field.key, value: { kind: "kept" } });
      continue;
    }
    const current = currentByKey.get(field.key)?.currentValue;
    if (current === undefined) throw new TypeError("a form field has no current value");
    const supplied = Object.hasOwn(request.fields, field.key);
    if (keptBefore?.has(field.key) === true && (!supplied || namesWhatItWasShown(field, index, request))) {
      submittedValues.push({ key: field.key, value: { kind: "kept" } });
      continue;
    }
    // Whoever names what they were shown answers for a stored value without repeating it, as a form does that shows it.
    const isShown = request.shownVersions !== undefined && hasStoredValue(field, current);
    if (!supplied && !isShown && field.requiredForActions.includes(action.id)) {
      // A proposed value and the same value stored have one version, so the one shown may have been stored and is gone since.
      const mayBeGone = request.shownVersions !== undefined && current.kind === "absent" && field.defaultValue !== null;
      issues.push(issue(
        mayBeGone ? FormValidationIssueCode.CurrentValueChanged : FormValidationIssueCode.RequiredFieldMissing,
        { kind: "field", key: field.key },
      ));
      continue;
    }
    let raw: unknown;
    if (supplied) {
      raw = request.fields[field.key];
    } else if (current.kind === "unsupported" || !isCurrentValueCompatible(field, current)) {
      // The person was told of a value that does not fit the field, and entered nothing: it stays.
      submittedValues.push({ key: field.key, value: { kind: "kept" } });
      continue;
    } else {
      raw = effectiveExistingValue(field, current);
    }
    if (raw === null || raw === undefined) {
      if (field.requiredForActions.includes(action.id)) {
        issues.push(issue(
          FormValidationIssueCode.RequiredFieldNull,
          { kind: "field", key: field.key },
        ));
      } else {
        submittedValues.push({ key: field.key, value: { kind: "null" } });
      }
      continue;
    }
    const parsed = schemaFor(field).safeParse(raw);
    if (!parsed.success) {
      issues.push(issue(classifyInvalidValue(field, raw), { kind: "field", key: field.key }));
      continue;
    }
    const value = tagValue(field, parsed.data);
    submittedValues.push({ key: field.key, value });
    if (hasStoredValue(field, current) && (!supplied || (isShown && JSON.stringify(value) === JSON.stringify(current)))) unchanged.add(field.key);
  }
  if (issues.length > 0) return rejected(issues);

  submittedValues.push({
    key: taskDefinition.form.resolutionVariable,
    value: { kind: "string", value: action.resolutionValue },
  });
  submittedValues.sort((left, right) => compareScalarStrings(left.key, right.key));
  const room = "room" in as ? as.room : workCompletionPatchByteLimit;
  if ("room" in as) keepLongest(submittedValues, unchanged, room);
  if (exceedsCanonicalCeiling(submittedValues, request) || workCompletionCanonicalJsonByteLength(submittedValues) > room) {
    return rejected([{
      code: FormValidationIssueCode.ComputedPatchTooLarge,
      target: { kind: "form" },
      excessCharacters: excessOf(submittedValues.filter(({ key }) => key !== taskDefinition.form.resolutionVariable), workCompletionCanonicalJsonByteLength(submittedValues) - room),
    }]);
  }
  return {
    kind: "accepted",
    resolutionActionId: action.id,
    submittedKeys,
    submittedValues,
  };
}

/**
 * Sends `kept` for the longest of the `unchanged` fields until `submittedValues` takes `room` bytes: texts that stand in
 * the instance already must not stop a person who added a word. The engine then reads such a value as it completes the
 * task, so a change between the comparison with what was shown and that step stays, which the person did not see. Hence
 * only a completion that would be too long pays that price.
 */
function keepLongest(submittedValues: ComputedWorkSubmittedBinding[], unchanged: ReadonlySet<string>, room: number): void {
  let bytes = workCompletionCanonicalJsonByteLength(submittedValues);
  const kept = { kind: "kept" } as const;
  const candidates = submittedValues.flatMap(({ key, value }, index) => unchanged.has(key)
    ? [{ index, saved: workCompletionCanonicalJsonByteLength(value) - workCompletionCanonicalJsonByteLength(kept) }] : [])
    .toSorted((left, right) => right.saved - left.saved || left.index - right.index);
  for (const { index, saved } of candidates) {
    if (bytes <= room || saved <= 0) return;
    submittedValues[index] = { key: submittedValues[index]!.key, value: kept };
    bytes -= saved;
  }
}

/** How many characters the texts of `values` have to lose, each what it is over its own limit and all of them `over` bytes. */
function excessOf(values: readonly ComputedWorkSubmittedBinding[], over: number): number {
  const texts = values.flatMap(({ value }) => value.kind === "string" ? [value] : []);
  const alone = texts.reduce((sum, text) => sum + charactersToShorten([text.value], workCompletionCanonicalJsonByteLength(text) - engineValueMaximumBytes), 0);
  return Math.max(1, alone, charactersToShorten(texts.map(({ value }) => value), over));
}

/** Whether `request` gives `field` the very value it says the form showed there. */
function namesWhatItWasShown(field: StructuredFieldV1, index: number, { fields, shownVersions }: StructuredWorkCompletionRequestV1): boolean {
  const parsed = schemaFor(field).safeParse(fields[field.key]);
  return parsed.success && shownVersions?.[index] === formValueVersion(tagValue(field, parsed.data), null);
}

/** Whether the instance holds a value that `field` shows, which is neither its default nor a blank. */
function hasStoredValue(field: StructuredFieldV1, current: PublicFormValue): boolean {
  return current.kind !== "absent" && current.kind !== "null" && isCurrentValueCompatible(field, current);
}

/**
 * The fields that the chosen action shows and whose stored value is not the one of the form the request was made from. The person
 * answered for what was shown, so such a completion is stopped whether or not they touched the field: a value they left
 * alone would undo the other change, and one they entered would replace a value they never saw.
 */
export function changedSinceShown(
  { form }: HumanTaskDefinitionV1,
  valueVersions: readonly string[],
  { resolutionActionId, shownVersions }: StructuredWorkCompletionRequestV1,
): FormValidationIssue[] {
  if (shownVersions === undefined) return [];
  return form.fields
    .filter((field, index) => isVisible(field, resolutionActionId) && shownVersions[index] !== valueVersions[index])
    .map(({ key }) => issue(FormValidationIssueCode.CurrentValueChanged, { kind: "field", key }));
}

/** As {@link readStructuredCurrentFieldValues}, or `null` for bindings that do not fit the form. */
export function projectStructuredCurrentFieldValues(
  taskDefinition: HumanTaskDefinitionV1,
  inputVariables: readonly unknown[],
): readonly PublicStructuredFormFieldValueV1[] | null {
  try {
    return readStructuredCurrentFieldValues(taskDefinition, inputVariables);
  } catch {
    return null;
  }
}

/** Projects exact engine bindings into one catalog-ordered current-value record per field; throws where one does not fit. */
export function readStructuredCurrentFieldValues(
  taskDefinition: HumanTaskDefinitionV1,
  inputVariables: readonly unknown[],
): readonly PublicStructuredFormFieldValueV1[] {
  const catalogKeys = new Set(taskDefinition.form.fields.map(({ key }) => key));
  const values = new Map<string, PublicFormValue>();
  for (const variable of inputVariables) {
    if (!isExactRecord(variable, ["name", "value"]) ||
        typeof variable.name !== "string" ||
        !catalogKeys.has(variable.name) ||
        values.has(variable.name)) {
      throw new TypeError("an input variable is no single field of the form");
    }
    values.set(variable.name, publicFormValueOf(variable.value));
  }
  return taskDefinition.form.fields.map((field) => {
    const currentValue = values.get(field.key) ?? { kind: "absent" as const };
    return {
      key: field.key,
      currentValue,
      compatibility: isCurrentValueCompatible(field, currentValue)
        ? "compatible"
        : "incompatible",
    };
  });
}

/**
 * Whether the form can show `value` in `field`. An Integer outside the field's range is compatible: unless the request
 * replaces it, the completion refuses that field with `valueOutOfRange`.
 */
export function isCurrentValueCompatible(
  field: StructuredFieldV1,
  value: PublicFormValue,
): boolean {
  if (value.kind === "absent" || value.kind === "null") return true;
  if (value.kind === "unsupported") return false;
  if (field.kind === "integer") return value.kind === "integer";
  const raw = untagValue(value);
  const parsed = schemaFor(field).safeParse(raw);
  if (!parsed.success) return false;
  return field.kind !== "multipleChoice" ||
    (value.kind === "stringList" && followsOptionOrder(
      field.options.map(({ value: option }) => option),
      value.value,
    ));
}

function schemaFor(field: StructuredFieldV1): z.ZodType {
  const wireString = z.string().refine(
    (value) => value.isWellFormed() && textFieldRoom(value) >= 0,
  );
  switch (field.kind) {
    case "text":
      return wireString.refine((value) => [...value].length >= field.minLength && textFieldRoom(value, field.maxLength) >= 0);
    case "boolean":
      return z.boolean();
    case "integer":
      return z.number().refine((value) =>
        Number.isSafeInteger(value) && value >= field.minimum &&
        value <= field.maximum && !Object.is(value, -0)
      );
    case "date":
      return wireString.refine(isCalendarDate);
    case "singleChoice": {
      const options = new Set(field.options.map(({ value }) => value));
      return wireString.refine((value) => options.has(value));
    }
    case "multipleChoice": {
      const options = new Set(field.options.map(({ value }) => value));
      return z.array(wireString).max(field.maxItems).superRefine((values, context) => {
        if (new Set(values).size !== values.length || values.some((value) => !options.has(value))) {
          context.addIssue({ code: "custom", message: "invalid multiple-choice selection" });
        }
      });
    }
  }
}

function effectiveExistingValue(
  field: StructuredFieldV1,
  currentValue: Exclude<PublicFormValue, Readonly<{ kind: "unsupported" }>>,
): unknown {
  return currentValue.kind === "absent"
    ? field.defaultValue
    : untagValue(currentValue);
}

function tagValue(field: StructuredFieldV1, value: unknown): ComputedWorkSubmittedValue {
  switch (field.kind) {
    case "text":
    case "date":
    case "singleChoice": {
      if (typeof value !== "string") throw new TypeError("validated string field changed kind");
      return { kind: "string", value };
    }
    case "boolean": {
      if (typeof value !== "boolean") throw new TypeError("validated Boolean field changed kind");
      return { kind: "boolean", value };
    }
    case "integer": {
      if (typeof value !== "number") throw new TypeError("validated integer field changed kind");
      return { kind: "integer", value };
    }
    case "multipleChoice": {
      if (!Array.isArray(value) || value.some((item) => typeof item !== "string")) {
        throw new TypeError("validated multiple-choice field changed kind");
      }
      const selected = new Set<string>(value);
      return {
        kind: "stringList",
        value: field.options.flatMap(({ value: option }) => selected.has(option) ? [option] : []),
      };
    }
  }
}

function classifyInvalidValue(
  field: StructuredFieldV1,
  value: unknown,
): FormValidationIssue["code"] {
  switch (field.kind) {
    case "text":
      if (typeof value !== "string") return FormValidationIssueCode.WrongValueKind;
      return !value.isWellFormed() || textFieldRoom(value) < 0
        ? FormValidationIssueCode.ValueTooLarge
        : FormValidationIssueCode.ValueOutOfRange;
    case "boolean":
      return FormValidationIssueCode.WrongValueKind;
    case "integer":
      return typeof value === "number"
        ? FormValidationIssueCode.ValueOutOfRange
        : FormValidationIssueCode.WrongValueKind;
    case "date":
      return typeof value === "string"
        ? FormValidationIssueCode.InvalidCalendarDate
        : FormValidationIssueCode.WrongValueKind;
    case "singleChoice":
      return typeof value === "string"
        ? FormValidationIssueCode.InvalidOption
        : FormValidationIssueCode.WrongValueKind;
    case "multipleChoice":
      if (!Array.isArray(value) || value.some((item) => typeof item !== "string")) {
        return FormValidationIssueCode.WrongValueKind;
      }
      if (new Set(value).size !== value.length) {
        return FormValidationIssueCode.DuplicateSelection;
      }
      return value.length > field.maxItems
        ? FormValidationIssueCode.ValueOutOfRange
        : FormValidationIssueCode.InvalidOption;
  }
}

function exceedsCanonicalCeiling(
  submittedValues: readonly ComputedWorkSubmittedBinding[],
  request: StructuredWorkCompletionRequestV1,
): boolean {
  try {
    if (submittedValues.some(({ value }) =>
      workCompletionCanonicalJsonByteLength(value) > engineValueMaximumBytes
    )) return true;
    if (submittedValues.some((binding) =>
      workCompletionCanonicalJsonByteLength(binding) > bindingByteLimit
    )) return true;
    if (workCompletionCanonicalJsonByteLength(submittedValues) > workCompletionPatchByteLimit) return true;
    return workCompletionCanonicalJsonByteLength({
      taskId: request.taskId,
      expectedClaimGeneration: request.expectedClaimGeneration,
      submittedValues,
    }) > requestCandidateByteLimit;
  } catch {
    return true;
  }
}

function untagValue(value: ComputedWorkSubmittedValue): unknown {
  return value.kind === "null" ? null : value.value;
}

function isVisible(field: StructuredFieldV1, actionId: string): boolean {
  return field.visibleForActions === "all" || field.visibleForActions.includes(actionId);
}

function issue(
  code: FormValidationIssue["code"],
  target: FormValidationIssue["target"],
): FormValidationIssue {
  return { code, target };
}

export function rejected(
  issues: readonly FormValidationIssue[],
): Extract<StructuredFormComputationResult, { kind: "formValidationFailed" }> {
  const [first, ...rest] = issues;
  if (first === undefined) throw new TypeError("form validation rejection requires an issue");
  return { kind: "formValidationFailed", issues: [first, ...rest] };
}

function followsOptionOrder(options: readonly string[], selected: readonly string[]): boolean {
  const order = new Map(options.map((value, index) => [value, index]));
  return selected.every((value, index) =>
    index === 0 || (order.get(selected[index - 1]!) ?? -1) < (order.get(value) ?? -1)
  );
}

function isCalendarDate(value: string): boolean {
  const match = calendarDate.exec(value);
  if (match === null) return false;
  const year = Number(match[1]);
  const month = Number(match[2]);
  const day = Number(match[3]);
  const days = [31, isLeapYear(year) ? 29 : 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31];
  return month >= 1 && month <= 12 && day >= 1 && day <= (days[month - 1] ?? 0);
}

function isLeapYear(year: number): boolean {
  return year % 4 === 0 && (year % 100 !== 0 || year % 400 === 0);
}

function compareScalarStrings(left: string, right: string): number {
  const a = [...left];
  const b = [...right];
  for (let index = 0; index < Math.min(a.length, b.length); index += 1) {
    const difference = Number(a[index]?.codePointAt(0)) - Number(b[index]?.codePointAt(0));
    if (difference !== 0) return difference;
  }
  return a.length - b.length;
}

function isExactRecord(
  value: unknown,
  keys: readonly string[],
): value is Record<string, unknown> {
  return isRecord(value) && hasExactKeys(value, keys);
}

function isRecord(value: unknown): value is Record<string, unknown> {
  return typeof value === "object" && value !== null && !Array.isArray(value);
}

function hasExactKeys(value: Record<string, unknown>, expected: readonly string[]): boolean {
  const keys = Object.keys(value).sort();
  return keys.length === expected.length &&
    [...expected].sort().every((key, index) => keys[index] === key);
}
