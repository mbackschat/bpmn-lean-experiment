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
  workCompletionPatchByteLimit,
} from "@bpmn-lean/platform-contracts";
import type {
  FormValidationIssue,
  PublicFormValue,
  PublicStructuredTaskFormV1,
  StructuredFieldV1,
} from "@bpmn-lean/platform-contracts";

import { characters } from "./character-count.ts";
import {
  ChangedValueNote,
  changedValueMessage,
  changedValuesRule,
  isLeftAlone,
  MisfitNote,
  ReplacementChoice,
  useStoredValues,
} from "./stored-value.tsx";
import type { StoredChange } from "./stored-value.tsx";
import styles from "./work-inbox.module.css";
import type { StructuredCompletionSubmission } from "./work-completion-operation";
import { tooLongMessage, WorkTextField } from "./work-text-field.tsx";
import { takesClick } from "./takes-click.ts";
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
  const initial = useMemo(() => initialStructuredFormDraft(form), [form]);
  const draft = useMemo(() => Object.freeze({ ...initial, ...entries }), [initial, entries]);
  const stored = useStoredValues(form, issues, isDisabled);
  // `null` while the last answer to a submission is the server's, whose issues are then the ones to show.
  const [clientIssues, setClientIssues] = useState<readonly FormValidationIssue[] | null>(null);
  // A field that no chosen action has shown yet was never in sight, so the press that brings it there submits nothing.
  const [shownActionIds, setShownActionIds] = useState<readonly string[]>([actions[0]!.id]);
  const [broughtIntoSight, setBroughtIntoSight] = useState<Readonly<{ action: string; fields: readonly StructuredFieldV1[] }> | null>(null);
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
    focusInput(target);
  }, [effectiveIssues, isDisabled]);

  useEffect(() => {
    const first = broughtIntoSight?.fields[0];
    if (first !== undefined) focusInput(targetRefs.current.get(first.key));
  }, [broughtIntoSight]);

  const setValue = (key: string, value: unknown): void => {
    // The computed key defines a member, so a field named `__proto__` is one like any other.
    setEntries(({ [key]: _replaced, ...others }) => Object.freeze(value === undefined ? others : { ...others, [key]: structuredClone(value) }));
    setClientIssues((current) => current === null ? null : []);
    stored.decide(key);
  };
  const submit = (resolutionActionId: string): void => {
    setSelectedActionId(resolutionActionId);
    setShownActionIds((current) => current.includes(resolutionActionId) ? current : [...current, resolutionActionId]);
    setBroughtIntoSight(null);
    const visible = visibleStructuredFields(form, resolutionActionId);
    const changed = stored.stopForChanges(visible.map(({ key }) => key));
    const unreadable = visible.filter(({ key }) => holdsUnreadableInput(targetRefs.current.get(key))).map(({ key, kind }) =>
      issue(kind === "date" ? FormValidationIssueCode.InvalidCalendarDate : FormValidationIssueCode.WrongValueKind, { kind: "field", key }));
    const stops = changed.length > 0 ? changed : unreadable;
    const result = stops.length > 0 ? rejected(stops) : prepareStructuredFormSubmission(form, resolutionActionId, draft);
    switch (result.kind) {
      case "accepted": {
        const seen = shownActionIds.flatMap((id) => visibleStructuredFields(form, id));
        const unseen = visible.filter((field) => !seen.includes(field));
        if (unseen.length > 0) {
          setClientIssues([]);
          setBroughtIntoSight({ action: actions.find(({ id }) => id === resolutionActionId)!.label, fields: unseen });
          return;
        }
        setClientIssues(null);
        onSubmit(result.submission);
        return;
      }
      case "rejected":
        setClientIssues(result.issues);
        return;
    }
  };

  const messageOf = (issue: FormValidationIssue): string => issueMessage(issue, form, draft, stored.changeOf, !isDisabled);

  return (
    <div className={styles.structuredForm!}>
      <p className={styles.taskDescription}>{form.taskDefinition.description}</p>
      {effectiveIssues.length === 0 ? null : (
        <div ref={formTargetRef} className={styles.formIssues!} role="alert" tabIndex={-1}>
          <p>Check the highlighted form input.</p>
          <ul>
            {effectiveIssues.map((issue, index) => (
              <li key={`${issue.code}-${issueTargetKey(issue)}-${index}`}>
                {messageOf(issue)}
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
            : messageOf(fieldIssues[0]);
          const required = field.requiredForActions.includes(selectedActionId);
          const value = draft[field.key];
          const current = form.fields.find(({ key }) => key === field.key)!;
          const change = stored.changeOf(field.key);
          const submitted = submittedEntry(field, initial[field.key], value, selectedActionId);
          const normalized = normalizeDraftField(field, submitted, selectedActionId);
          // As it would be submitted, so that "0700" reads as the number it becomes.
          const entry = normalized.kind === "accepted" ? normalized.value : submitted;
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
              {change === undefined ? null : (
                <ChangedValueNote change={change}>
                  {change.kind === "undone" || current.compatibility === "incompatible" || entries[field.key] === undefined ? null : (
                    <ReplacementChoice entry={entry} field={field} isDisabled={isDisabled} onKeep={() => setValue(field.key, undefined)} stored={current.currentValue} />
                  )}
                </ChangedValueNote>
              )}
              {current.compatibility === "compatible" ? null : (
                <MisfitNote
                  change={change}
                  entry={entries[field.key]}
                  field={field}
                  isDisabled={isDisabled}
                  isRequired={required}
                  normalizedEntry={entry}
                  onChange={(next) => setValue(field.key, next)}
                  reason={misfitReason(field, current.currentValue)}
                  stored={current.currentValue}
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
            onClick={(click) => { if (takesClick(click)) submit(action.id); }}
          >
            {action.label}
          </Button>
        ))}
      </div>
      {broughtIntoSight === null ? null : (
        <p role="status">
          Nothing was submitted yet. {broughtIntoSight.action} also covers: {new Intl.ListFormat("en").format(broughtIntoSight.fields.map(({ label }) => label))}. Look at what is there, then choose {broughtIntoSight.action} again.
        </p>
      )}
      <p className={styles.helpText!}>{changedValuesRule}</p>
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
  const initial = initialStructuredFormDraft(form);
  const issues: FormValidationIssue[] = [];
  const fields: (readonly [string, unknown])[] = [];
  const unchanged = new Set<string>();
  form.taskDefinition.form.fields.forEach((field, index) => {
    if (!isVisible(field, resolutionActionId)) return;
    // Left out, a stored value that does not fit its field stays.
    if (form.fields[index]!.compatibility === "incompatible" && isLeftAlone(draft[field.key]) &&
        !field.requiredForActions.includes(resolutionActionId)) return;
    const result = normalizeDraftField(field, submittedEntry(field, initial[field.key], draft[field.key], resolutionActionId), resolutionActionId);
    switch (result.kind) {
      case "accepted":
        fields.push([field.key, result.value]);
        if (isStoredValue(form.fields[index]!.currentValue, result.value)) unchanged.add(field.key);
        return;
      case "rejected":
        issues.push(issue(result.code, { kind: "field", key: field.key }));
        return;
    }
  });
  if (issues.length > 0) return rejected(issues);
  // The request has a limit of its own. Beyond what one completion writes, the server takes a shown value that is left out as it is stored.
  const isLong = new TextEncoder().encode(JSON.stringify(Object.fromEntries(fields))).length > workCompletionPatchByteLimit;
  const sent = isLong ? fields.filter(([key]) => !unchanged.has(key)) : fields;
  return Object.freeze({
    kind: "accepted" as const,
    submission: Object.freeze({
      resolutionActionId,
      fields: Object.freeze(structuredClone(Object.fromEntries(sent))),
    }),
  });
}

/** Whether a field submits the very value that is stored, which is neither a default nor a blank. */
function isStoredValue(current: PublicFormValue, submitted: unknown): boolean {
  return "value" in current && JSON.stringify(current.value) === JSON.stringify(submitted);
}

/**
 * What a field submits for `entry`. Emptied where the action does not require it, a field is blank again: it has no value,
 * unless something is stored and an empty text or an empty choice is a value of its own there.
 */
function submittedEntry(field: StructuredFieldV1, initial: unknown, entry: unknown, actionId: string): unknown {
  if (!isLeftAlone(entry) || field.requiredForActions.includes(actionId)) return entry;
  const isValue = entry !== "" || (field.kind === "text" && field.minLength === 0);
  return isValue && initial !== null && initial !== undefined ? entry : null;
}

/** Whether a control holds characters that are no number or no complete date, which the browser reports as an empty value. */
function holdsUnreadableInput(target: HTMLElement | undefined): boolean {
  return target?.querySelector("input")?.validity.badInput === true;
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

function focusInput(target: HTMLElement | null | undefined): void {
  const inputs = "input, textarea, button, [tabindex]";
  (target?.matches(inputs) ? target : target?.querySelector<HTMLElement>(inputs))?.focus();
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

function issueMessage(
  issue: FormValidationIssue,
  form: PublicStructuredTaskFormV1,
  draft: Readonly<Record<string, unknown>>,
  changeOf: (key: string) => StoredChange | undefined,
  isRead: boolean,
): string {
  const { code, target } = issue;
  const field = target.kind === "field" ? form.taskDefinition.form.fields.find(({ key }) => key === target.key) : undefined;
  if (issue.excessCharacters !== undefined) {
    return `The new texts of this form are too long altogether, by about ${characters(issue.excessCharacters)}. Shorten the longest of them; what was stored before and you left as it is does not count.`;
  }
  if (field !== undefined && code === FormValidationIssueCode.CurrentValueChanged) return changedValueMessage(field.label, changeOf(field.key), isRead);
  const isRange = code === FormValidationIssueCode.ValueOutOfRange;
  if (field?.kind === "integer" && (isRange || code === FormValidationIssueCode.WrongValueKind)) return `Enter a whole number from ${field.minimum} to ${field.maximum}.`;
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
      return "The new texts of this form are too long altogether. Shorten the longest of them.";
  }
}
