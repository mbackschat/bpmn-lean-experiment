import {
  BooleanChoice,
  Button,
  ButtonVariant,
  MultipleChoice,
  SingleChoice,
  TextField,
} from "@bpmn-lean/platform-ui-kit";
import { useEffect, useMemo, useRef, useState } from "react";

import {
  FormValidationIssueCode,
  textFieldRoom,
} from "@bpmn-lean/platform-contracts";
import type {
  FormValidationIssue,
  PublicFormValue,
  PublicStructuredTaskFormV1,
  StructuredFieldV1,
} from "@bpmn-lean/platform-contracts";

import { ChangedValueNote, changedValueMessage, storedValueText, useStoredValues } from "./stored-value.tsx";
import styles from "./work-inbox.module.css";
import type { StructuredCompletionSubmission } from "./work-completion-operation";
import { tooLongMessage, WorkTextField } from "./work-text-field.tsx";
export { structuredFormStateKey } from "./structured-form-state-key.ts";

export type StructuredWorkFormProps = Readonly<{
  form: PublicStructuredTaskFormV1;
  isDisabled?: boolean;
  issues: readonly FormValidationIssue[];
  onSubmit: (submission: StructuredCompletionSubmission) => void;
}>;

/** Product 2 form renderer. Server validation remains authoritative. */
export function StructuredWorkForm({
  form,
  isDisabled = false,
  issues,
  onSubmit,
}: StructuredWorkFormProps) {
  const { actions } = form.taskDefinition.form;
  const [selectedActionId, setSelectedActionId] = useState(actions[0]!.id);
  // Only what the person entered or chose to remove: every other field follows the stored value as the task is read again.
  const [entries, setEntries] = useState<Readonly<Record<string, unknown>>>({});
  const draft = useMemo(() => Object.freeze({ ...initialStructuredFormDraft(form), ...entries }), [form, entries]);
  const stored = useStoredValues(form, issues, isDisabled);
  // `null` while the last answer to a submission is the server's, whose issues are then the ones to show.
  const [clientIssues, setClientIssues] = useState<readonly FormValidationIssue[] | null>(null);
  const targetRefs = useRef(new Map<string, HTMLDivElement>());
  const actionTargetRef = useRef<HTMLDivElement>(null);
  const formTargetRef = useRef<HTMLDivElement>(null);
  const effectiveIssues = clientIssues ?? issues;
  const visibleFields = useMemo(
    () => visibleStructuredFields(form, selectedActionId),
    [form, selectedActionId],
  );

  // A disabled input takes no focus, so the first issue gets it when the form opens again.
  useEffect(() => {
    const firstIssue = effectiveIssues[0];
    if (firstIssue === undefined || isDisabled) return;
    const target = issueTargetElement(firstIssue, targetRefs.current, actionTargetRef.current, formTargetRef.current);
    const focusTarget = target?.matches("input, textarea, button, [tabindex]")
      ? target
      : target?.querySelector<HTMLElement>("input, textarea, button, [tabindex]");
    focusTarget?.focus();
  }, [effectiveIssues, isDisabled]);

  const setValue = (key: string, value: unknown): void => {
    // The computed key defines a member, so a field named `__proto__` is one like any other.
    setEntries((current) => Object.freeze({ ...current, [key]: structuredClone(value) }));
    setClientIssues((current) => current === null ? null : []);
  };
  const submit = (resolutionActionId: string): void => {
    setSelectedActionId(resolutionActionId);
    const changed = stored.stopForChanges(visibleStructuredFields(form, resolutionActionId).map(({ key }) => key));
    const result = changed.length > 0 ? rejected(changed) : prepareStructuredFormSubmission(form, resolutionActionId, draft);
    switch (result.kind) {
      case "accepted":
        setClientIssues(null);
        onSubmit(result.submission);
        return;
      case "rejected":
        setClientIssues(result.issues);
        return;
    }
  };

  return (
    <div className={styles.structuredForm!}>
      <p className={styles.taskDescription}>{form.taskDefinition.description}</p>
      {effectiveIssues.length === 0 ? null : (
        <div ref={formTargetRef} className={styles.formIssues!} role="alert" tabIndex={-1}>
          <p>Check the highlighted form input.</p>
          <ul>
            {effectiveIssues.map((issue, index) => (
              <li key={`${issue.code}-${issueTargetKey(issue)}-${index}`}>
                {issueMessage(issue, form, draft)}
              </li>
            ))}
          </ul>
        </div>
      )}
      <div className={styles.structuredFields!}>
        {visibleFields.map((field) => {
          const fieldIssues = effectiveIssues.filter((issue) =>
            issue.target.kind === "field" && issue.target.key === field.key
          );
          const errorMessage = fieldIssues[0] === undefined
            ? undefined
            : issueMessage(fieldIssues[0], form, draft);
          const required = field.requiredForActions.includes(selectedActionId);
          const value = draft[field.key];
          const current = form.fields.find(({ key }) => key === field.key)!;
          const changedFrom = stored.changedFrom(field.key);
          return (
            <div
              key={field.key}
              ref={(element) => {
                if (element === null) targetRefs.current.delete(field.key);
                else targetRefs.current.set(field.key, element);
              }}
              className={styles.structuredField!}
              data-validation-target={field.key}
            >
              <StructuredFieldControl
                field={field}
                value={value}
                isDisabled={isDisabled}
                isInvalid={fieldIssues.length > 0}
                isRequired={required}
                {...(errorMessage === undefined ? {} : { errorMessage })}
                onChange={(next) => setValue(field.key, next)}
              />
              {changedFrom === undefined ? null : (
                <ChangedValueNote
                  field={field}
                  from={changedFrom}
                  to={current.currentValue}
                  isEntered={current.compatibility === "compatible" ? entries[field.key] !== undefined : !isLeftAlone(entries[field.key])}
                />
              )}
              {current.compatibility === "compatible" ? null : (
                <MisfitNote
                  field={field}
                  currentValue={current.currentValue}
                  entry={entries[field.key]}
                  isDisabled={isDisabled}
                  isRequired={required}
                  onChange={(next) => setValue(field.key, next)}
                />
              )}
              {field.helpText === null ? null : <p className={styles.helpText!}>{field.helpText}</p>}
            </div>
          );
        })}
      </div>
      <div ref={actionTargetRef} className={styles.resolutionActions!} data-validation-target="resolutionAction">
        {actions.map((action) => (
          <Button
            key={action.id}
            type="button"
            variant={buttonVariant(action.intent)}
            isDisabled={isDisabled}
            onPress={() => submit(action.id)}
          >
            {action.label}
          </Button>
        ))}
      </div>
      {actions.map((action) => {
        const visible = visibleStructuredFields(form, action.id);
        const hidden = form.taskDefinition.form.fields.filter((field) => !visible.includes(field)).map(({ label }) => label);
        return hidden.length === 0 ? null : (
          <p key={action.id} className={styles.helpText!}>
            {action.label} – Not changed by this choice: {new Intl.ListFormat("en").format(hidden)}
          </p>
        );
      })}
    </div>
  );
}

/** Beside a field that cannot show what is stored: the value, why it does not fit, and what becomes of it. */
function MisfitNote({ field, currentValue, entry, isDisabled, isRequired, onChange }: Readonly<{
  field: StructuredFieldV1;
  currentValue: PublicFormValue;
  entry: unknown;
  isDisabled: boolean;
  isRequired: boolean;
  onChange: (value: unknown) => void;
}>) {
  const isRemoved = entry === null && !isRequired;
  const outcome = isRemoved ? "It is removed if you submit."
    : entry !== null && !isLeftAlone(entry) ? "Your entry replaces it if you submit."
    : isRequired ? "Enter a value."
    : "If you enter nothing, it stays.";
  return (
    <div role="note">
      <p className={styles.helpText!}>Stored here: {storedValueText(currentValue, field)}{misfitReason(field, currentValue)} {outcome}</p>
      {isRequired ? null : (
        <Button variant={ButtonVariant.Secondary} isDisabled={isDisabled} onPress={() => onChange(isRemoved ? undefined : null)}>
          {isRemoved ? "Keep the stored value" : "Remove the stored value"}
        </Button>
      )}
    </div>
  );
}

function misfitReason(field: StructuredFieldV1, value: PublicFormValue): string {
  if (value.kind === "unsupported") return ".";
  switch (field.kind) {
    case "text":
      return value.kind === "string" ? `. ${validationIssueMessage(FormValidationIssueCode.ValueOutOfRange)}` : ", which is not a text.";
    case "boolean":
      return ", which is neither true nor false.";
    case "integer":
      return ", which is not a whole number.";
    case "date":
      return ", which is not a calendar date.";
    case "singleChoice":
      return ", which is not offered here.";
    case "multipleChoice":
      return ", which does not fit the choices here.";
  }
}

/** Whether nothing was entered in a field, or what was entered is gone again. */
function isLeftAlone(entry: unknown): boolean {
  return entry === undefined || entry === "" || (Array.isArray(entry) && entry.length === 0);
}

type StructuredFieldControlProps = Readonly<{
  field: StructuredFieldV1;
  value: unknown;
  isDisabled: boolean;
  isInvalid: boolean;
  isRequired: boolean;
  errorMessage?: string;
  onChange: (value: unknown) => void;
}>;

function StructuredFieldControl({
  field,
  value,
  isDisabled,
  isInvalid,
  isRequired,
  errorMessage,
  onChange,
}: StructuredFieldControlProps) {
  const common = {
    isDisabled,
    isInvalid,
    isRequired,
    ...(errorMessage === undefined ? {} : { errorMessage }),
  };
  switch (field.kind) {
    case "text":
      return (
        <WorkTextField
          {...common}
          label={field.label}
          name={field.key}
          value={typeof value === "string" ? value : ""}
          maxLength={field.maxLength}
          multiline={field.multiline}
          onChange={onChange}
        />
      );
    case "boolean":
      return (
        <BooleanChoice
          {...common}
          label={field.label}
          name={field.key}
          value={typeof value === "boolean" ? value : null}
          onChange={onChange}
        />
      );
    case "integer":
      return (
        <TextField
          {...common}
          label={field.label}
          name={field.key}
          type="number"
          inputProps={{
            // Safari's numeric keypad has no minus sign.
            ...(field.minimum < 0 ? {} : { inputMode: "numeric" as const }),
            min: field.minimum,
            max: field.maximum,
            step: 1,
          }}
          value={typeof value === "number" || typeof value === "string" ? String(value) : ""}
          onChange={onChange}
        />
      );
    case "date":
      return (
        <TextField
          {...common}
          label={field.label}
          name={field.key}
          type="date"
          value={typeof value === "string" ? value : ""}
          onChange={onChange}
        />
      );
    case "singleChoice":
      return (
        <SingleChoice
          {...common}
          label={field.label}
          name={field.key}
          options={field.options}
          value={typeof value === "string" ? value : null}
          onChange={onChange}
        />
      );
    case "multipleChoice":
      return (
        <MultipleChoice
          {...common}
          label={field.label}
          name={field.key}
          options={field.options}
          value={isStringArray(value) ? value : []}
          onChange={onChange}
        />
      );
  }
}

/** What each field shows before anything is entered. One that cannot show its stored value has no member. */
export function initialStructuredFormDraft(
  form: PublicStructuredTaskFormV1,
): Readonly<Record<string, unknown>> {
  // `Object.fromEntries` defines each key, so a field named `__proto__` is one like any other.
  return Object.freeze(Object.fromEntries(form.taskDefinition.form.fields.flatMap((field, index) => {
    const { compatibility, currentValue } = form.fields[index]!;
    return compatibility === "incompatible" ? [] : [[field.key, initialFieldValue(currentValue, field.defaultValue)] as const];
  })));
}

export function visibleStructuredFields(
  form: PublicStructuredTaskFormV1,
  resolutionActionId: string,
): PublicStructuredTaskFormV1["taskDefinition"]["form"]["fields"] {
  return form.taskDefinition.form.fields.filter((field) =>
    field.visibleForActions === "all" || field.visibleForActions.includes(resolutionActionId)
  );
}

export function prepareStructuredFormSubmission(
  form: PublicStructuredTaskFormV1,
  resolutionActionId: string,
  draft: Readonly<Record<string, unknown>>,
):
  | Readonly<{ kind: "accepted"; submission: StructuredCompletionSubmission }>
  | Readonly<{ kind: "rejected"; issues: readonly FormValidationIssue[] }> {
  const action = form.taskDefinition.form.actions.find(({ id }) => id === resolutionActionId);
  if (action === undefined) return rejected([issue(FormValidationIssueCode.UnknownResolutionAction, { kind: "resolutionAction" })]);
  if (textFieldRoom(action.resolutionValue) < 0) return rejected([issue(FormValidationIssueCode.ValueTooLarge, { kind: "resolutionAction" })]);
  const issues: FormValidationIssue[] = [];
  const fields: (readonly [string, unknown])[] = [];
  form.taskDefinition.form.fields.forEach((field, index) => {
    if (!isVisible(field, resolutionActionId)) return;
    // Left out, a stored value that does not fit its field stays.
    if (form.fields[index]!.compatibility === "incompatible" && isLeftAlone(draft[field.key]) &&
        !field.requiredForActions.includes(resolutionActionId)) return;
    const result = normalizeDraftField(field, draft[field.key], resolutionActionId);
    switch (result.kind) {
      case "accepted":
        fields.push([field.key, result.value]);
        return;
      case "rejected":
        issues.push(issue(result.code, { kind: "field", key: field.key }));
        return;
    }
  });
  if (issues.length > 0) return rejected(issues);
  return Object.freeze({
    kind: "accepted" as const,
    submission: Object.freeze({
      resolutionActionId,
      fields: Object.freeze(structuredClone(Object.fromEntries(fields))),
    }),
  });
}

type NormalizedField =
  | Readonly<{ kind: "accepted"; value: unknown }>
  | Readonly<{ kind: "rejected"; code: FormValidationIssueCode }>;

function normalizeDraftField(
  field: StructuredFieldV1,
  raw: unknown,
  actionId: string,
): NormalizedField {
  const required = field.requiredForActions.includes(actionId);
  if (raw === undefined) {
    return required
      ? invalidField(FormValidationIssueCode.RequiredFieldMissing)
      : acceptedField(null);
  }
  if (raw === null) {
    return required
      ? invalidField(FormValidationIssueCode.RequiredFieldNull)
      : acceptedField(null);
  }
  switch (field.kind) {
    case "text":
      if (typeof raw !== "string") return invalidField(FormValidationIssueCode.WrongValueKind);
      if (textFieldRoom(raw) < 0) return invalidField(FormValidationIssueCode.ValueTooLarge);
      if (!raw.isWellFormed() || scalarLength(raw) < field.minLength || scalarLength(raw) > field.maxLength) {
        return invalidField(FormValidationIssueCode.ValueOutOfRange);
      }
      return acceptedField(raw);
    case "boolean":
      return typeof raw === "boolean"
        ? acceptedField(raw)
        : invalidField(FormValidationIssueCode.WrongValueKind);
    case "integer": {
      const value = parseSafeInteger(raw);
      if (value === undefined) return invalidField(FormValidationIssueCode.WrongValueKind);
      return value < field.minimum || value > field.maximum
        ? invalidField(FormValidationIssueCode.ValueOutOfRange)
        : acceptedField(value);
    }
    case "date":
      if (typeof raw !== "string") return invalidField(FormValidationIssueCode.WrongValueKind);
      return isCalendarDate(raw)
        ? acceptedField(raw)
        : invalidField(FormValidationIssueCode.InvalidCalendarDate);
    case "singleChoice":
      if (typeof raw !== "string") return invalidField(FormValidationIssueCode.WrongValueKind);
      return field.options.some(({ value }) => value === raw)
        ? acceptedField(raw)
        : invalidField(FormValidationIssueCode.InvalidOption);
    case "multipleChoice": {
      if (!isStringArray(raw)) return invalidField(FormValidationIssueCode.WrongValueKind);
      if (new Set(raw).size !== raw.length) {
        return invalidField(FormValidationIssueCode.DuplicateSelection);
      }
      if (raw.length > field.maxItems || raw.some((value) => !field.options.some((option) => option.value === value))) {
        return invalidField(FormValidationIssueCode.InvalidOption);
      }
      const selected = new Set(raw);
      return acceptedField(field.options.map(({ value }) => value).filter((value) => selected.has(value)));
    }
  }
}

function initialFieldValue(
  current: PublicFormValue,
  defaultValue: StructuredFieldV1["defaultValue"],
): unknown {
  switch (current.kind) {
    case "absent":
      return structuredClone(defaultValue);
    case "null":
    case "unsupported":
      return null;
    case "string":
    case "boolean":
    case "integer":
      return current.value;
    case "stringList":
      return [...current.value];
  }
}

function isVisible(field: StructuredFieldV1, actionId: string): boolean {
  return field.visibleForActions === "all" || field.visibleForActions.includes(actionId);
}

function issue(
  code: FormValidationIssueCode,
  target: FormValidationIssue["target"],
): FormValidationIssue {
  return Object.freeze({ code, target: Object.freeze(target) });
}

function rejected(
  issues: readonly FormValidationIssue[],
): Readonly<{ kind: "rejected"; issues: readonly FormValidationIssue[] }> {
  return Object.freeze({ kind: "rejected", issues: Object.freeze([...issues]) });
}

function acceptedField(value: unknown): NormalizedField {
  return Object.freeze({ kind: "accepted", value: structuredClone(value) });
}

function invalidField(code: FormValidationIssueCode): NormalizedField {
  return Object.freeze({ kind: "rejected", code });
}

function parseSafeInteger(value: unknown): number | undefined {
  if (typeof value === "number") {
    return Number.isSafeInteger(value) && !Object.is(value, -0) ? value : undefined;
  }
  if (typeof value !== "string" || !/^(?:0|-?[1-9][0-9]*)$/u.test(value)) return undefined;
  const parsed = Number(value);
  return Number.isSafeInteger(parsed) ? parsed : undefined;
}

function isStringArray(value: unknown): value is string[] {
  return Array.isArray(value) && value.every((entry) => typeof entry === "string");
}

function isCalendarDate(value: string): boolean {
  const match = /^(\d{4})-(\d{2})-(\d{2})$/u.exec(value);
  if (match === null) return false;
  const year = Number(match[1]);
  const month = Number(match[2]);
  const day = Number(match[3]);
  const days = [31, leapYear(year) ? 29 : 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31];
  return month >= 1 && month <= 12 && day >= 1 && day <= (days[month - 1] ?? 0);
}

function leapYear(year: number): boolean {
  return year % 4 === 0 && (year % 100 !== 0 || year % 400 === 0);
}

function scalarLength(value: string): number {
  return [...value].length;
}

function buttonVariant(intent: "primary" | "neutral" | "destructive"): ButtonVariant {
  switch (intent) {
    case "primary":
      return ButtonVariant.Primary;
    case "neutral":
      return ButtonVariant.Secondary;
    case "destructive":
      return ButtonVariant.Danger;
  }
}

function issueTargetElement(
  issue: FormValidationIssue,
  fieldTargets: ReadonlyMap<string, HTMLDivElement>,
  actionTarget: HTMLDivElement | null,
  formTarget: HTMLDivElement | null,
): HTMLDivElement | null {
  switch (issue.target.kind) {
    case "field":
      return fieldTargets.get(issue.target.key) ?? formTarget;
    case "resolutionAction":
      return actionTarget ?? formTarget;
    case "form":
      return formTarget;
  }
}

function issueTargetKey(issue: FormValidationIssue): string {
  switch (issue.target.kind) {
    case "field":
      return issue.target.key;
    case "resolutionAction":
      return "resolutionAction";
    case "form":
      return "form";
  }
}

function issueMessage(issue: FormValidationIssue, form: PublicStructuredTaskFormV1, draft: Readonly<Record<string, unknown>>): string {
  const { code, target } = issue;
  if (target.kind === "resolutionAction" && code === FormValidationIssueCode.ValueTooLarge) {
    return "This choice cannot be submitted, whatever you enter: its own value in the process model is longer than the engine can store. Tell whoever maintains the model.";
  }
  const field = target.kind === "field" ? form.taskDefinition.form.fields.find(({ key }) => key === target.key) : undefined;
  if (field !== undefined && code === FormValidationIssueCode.CurrentValueChanged) return changedValueMessage(field.label);
  const isRange = code === FormValidationIssueCode.ValueOutOfRange;
  if (field?.kind === "integer" && isRange) return `Enter a whole number from ${field.minimum} to ${field.maximum}.`;
  const text = field?.kind === "text" ? draft[field.key] : undefined;
  if (field?.kind === "text" && typeof text === "string" && (isRange || code === FormValidationIssueCode.ValueTooLarge)) {
    const room = textFieldRoom(text, field.maxLength);
    if (room < 0) return tooLongMessage(room);
    if (scalarLength(text) < field.minLength) return `Enter at least ${field.minLength} ${field.minLength === 1 ? "character" : "characters"}.`;
  }
  return validationIssueMessage(code);
}

function validationIssueMessage(code: FormValidationIssueCode): string {
  switch (code) {
    case FormValidationIssueCode.UnknownResolutionAction:
      return "Choose an available resolution action.";
    case FormValidationIssueCode.UnknownField:
      return "The form contains an unknown field.";
    case FormValidationIssueCode.HiddenField:
      return "A hidden field must not be submitted.";
    case FormValidationIssueCode.RequiredFieldMissing:
      return "Enter a value for this required field.";
    case FormValidationIssueCode.RequiredFieldNull:
      return "Choose a value for this required field.";
    case FormValidationIssueCode.CurrentValueChanged:
      return "A stored value was changed while you had this form open.";
    case FormValidationIssueCode.WrongValueKind:
      return "Enter a value of the required type.";
    case FormValidationIssueCode.ValueOutOfRange:
      return "Enter a value within the allowed range.";
    case FormValidationIssueCode.InvalidCalendarDate:
      return "Enter a valid calendar date.";
    case FormValidationIssueCode.InvalidOption:
      return "Choose only an available option.";
    case FormValidationIssueCode.DuplicateSelection:
      return "Choose each option at most once.";
    case FormValidationIssueCode.ValueTooLarge:
      return "The text is too long. Shorten it.";
    case FormValidationIssueCode.ComputedPatchTooLarge:
      return "All entries together are too long. Shorten the longest texts.";
  }
}
