import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";
import { useEffect, useState } from "react";
import type { ReactNode } from "react";

import { FormValidationIssueCode } from "@bpmn-lean/platform-contracts";
import type {
  FormValidationIssue,
  PublicFormValue,
  PublicTaskForm,
  StructuredFieldV1,
} from "@bpmn-lean/platform-contracts";

import styles from "./work-inbox.module.css";

type ShownForm = NonNullable<PublicTaskForm>;

/** How the stored value of a field differs from the one it had when the form was opened. */
export type StoredChange =
  | Readonly<{ kind: "changed"; from: string; to: string; remark: string | null }>
  /** This form can show neither value, so the person says at the field what becomes of the one stored now. */
  | Readonly<{ kind: "notShown"; isDecided: boolean }>
  /** Another value stood there in between, and the first one is back. */
  | Readonly<{ kind: "undone"; between: string; to: string }>;

export type StoredValues = Readonly<{
  /** `undefined` while the field holds what it held at opening and no other value was seen in between. */
  changeOf: (key: string) => StoredChange | undefined;
  /** The fields among `keys` that hold up a submission: a change the person was not yet stopped for, from now on told, and one still to be decided. */
  stopForChanges: (keys: readonly string[]) => readonly FormValidationIssue[];
  /** Says that the person chose at the field what becomes of the value stored now. */
  decide: (key: string) => void;
}>;

type Mark = Readonly<{
  /** The version the person was last stopped for, at first the one of the opening. */
  told: string;
  decided: string | null;
  /** The last value read that is not the one of the opening. */
  between: PublicFormValue | null;
}>;

/**
 * Follows the stored values under a form that stays open while its task is read again, on its own or after a refusal.
 * Whoever submits is stopped once for each change in a field they see, by this page or by the server, whichever knows
 * of it first; the versions sent are those of the form now shown, so without this a change read in between would pass.
 */
export function useStoredValues(form: ShownForm, issues: readonly FormValidationIssue[], isDisabled: boolean): StoredValues {
  const [opened] = useState(form);
  const [marks, setMarks] = useState<readonly Mark[]>(() => form.valueVersions.map((told) => ({ told, decided: null, between: null })));
  const mark = (part: "told" | "decided", keys: readonly string[]): void => {
    setMarks((current) => current.map((mark, index) => keys.includes(form.fields[index]!.key) ? { ...mark, [part]: form.valueVersions[index]! } : mark));
  };
  const isAsOpened = (index: number): boolean => form.valueVersions[index] === opened.valueVersions[index];
  // Back at the value of the opening, the person knows it, and the next change is news even if it was told before.
  useEffect(() => {
    setMarks((current) => current.map((mark, index) =>
      isAsOpened(index) ? { ...mark, told: opened.valueVersions[index]!, decided: null } : { ...mark, between: form.fields[index]!.currentValue }));
  }, [form]);
  // The server's stop names the fields, and what is stored in them arrives with the reading that opens the form again. A
  // later reading is news of its own, so `form` is no dependency.
  useEffect(() => {
    if (isDisabled) return;
    const changed = issues.flatMap(({ code, target }) =>
      code === FormValidationIssueCode.CurrentValueChanged && target.kind === "field" ? [target.key] : []);
    if (changed.length > 0) mark("told", changed);
  }, [issues, isDisabled]);
  const changeOf = (key: string): StoredChange | undefined => {
    const index = form.fields.findIndex((field) => field.key === key);
    const [now, before] = [form.fields[index], opened.fields[index]];
    if (now === undefined || before === undefined) return undefined;
    const field = "schemaVersion" in form ? form.taskDefinition.form.fields.find((candidate) => candidate.key === key) : undefined;
    const { between, decided } = marks[index]!;
    if (isAsOpened(index)) {
      return between === null ? undefined
        : { kind: "undone", between: storedValueText(between, field), to: storedValueText(now.currentValue, field) };
    }
    if (before.currentValue.kind === "unsupported" && now.currentValue.kind === "unsupported") {
      return { kind: "notShown", isDecided: decided === form.valueVersions[index] };
    }
    return { kind: "changed", ...comparedTexts(before.currentValue, now.currentValue, field) };
  };
  return {
    changeOf,
    decide: (key) => { mark("decided", [key]); },
    stopForChanges: (keys) => {
      const changed = form.fields.filter(({ key }, index) => {
        if (!keys.includes(key) || isAsOpened(index)) return false;
        const change = changeOf(key);
        return form.valueVersions[index] !== marks[index]!.told || (change?.kind === "notShown" && !change.isDecided);
      }).map(({ key }) => key);
      if (changed.length > 0) mark("told", changed);
      return changed.map((key) => ({ code: FormValidationIssueCode.CurrentValueChanged, target: { kind: "field", key } }));
    },
  };
}

/** Where the form explains itself: what a person can rely on whatever they enter. */
export const changedValuesRule = "If something this action asks you to decide on or replace has changed, we show you before you proceed.";

/** Beside a field whose stored value changed while the form was open: what was shown and what is stored. */
export function ChangedValueNote({ change, children }: Readonly<{ change: StoredChange; children?: ReactNode }>) {
  return (
    <div role="note">
      <p className={styles.helpText!}>{changeText(change)}</p>
      {children}
    </div>
  );
}

function changeText(change: StoredChange): string {
  switch (change.kind) {
    case "changed":
      return `Changed while you had this form open. When you opened it: ${change.from}. Stored now: ${change.to}.${change.remark === null ? "" : ` ${change.remark}`}`;
    case "notShown":
      return "Changed while you had this form open. This form can show neither the value it opened with nor the one stored now, so you cannot compare them here.";
    case "undone":
      return readsAs(change.between) === readsAs(change.to) ? "Changed while you had this form open, and changed back."
        : `Changed while you had this form open to ${change.between}, and back to ${change.to}.`;
  }
}

/** The choice of a person whose own entry meets a value that was changed meanwhile, named by both values. */
export function ReplacementChoice({ entry, field, isDisabled, onKeep, stored }: Readonly<{
  entry: unknown;
  field?: StructuredFieldV1;
  isDisabled: boolean;
  onKeep: () => void;
  stored: PublicFormValue;
}>) {
  const storedText = storedValueText(stored, field);
  return (
    <>
      <p className={styles.helpText!}>{replacementText(stored, entry, field)}</p>
      {/* Not `everyPress`: a choice takes what is told away from the page, which can move the next field's button under the pointer. */}
      <Button variant={ButtonVariant.Secondary} isDisabled={isDisabled} onPress={onKeep}>
        {storedText !== nothing && isShort(storedText) ? `Keep ${storedText}` : keepStored}
      </Button>
    </>
  );
}

/** Beside a field that cannot show what is stored: the value, why it does not fit, and what becomes of it. */
export function MisfitNote({ change, entry, field, isDisabled, isRequired, normalizedEntry, onChange, reason, stored }: Readonly<{
  change: StoredChange | undefined;
  entry: unknown;
  field?: StructuredFieldV1;
  isDisabled: boolean;
  isRequired: boolean;
  /** What `entry` is submitted as. */
  normalizedEntry: unknown;
  /** Takes the choice, `undefined` to leave the stored value and `null` to remove it. */
  onChange: (value: unknown) => void;
  reason: string;
  stored: PublicFormValue;
}>) {
  const isRemoved = entry === null && !isRequired;
  const isReplaced = entry !== null && !isLeftAlone(entry);
  const outcome = isRemoved ? "It is removed if you submit."
    : isReplaced ? replacementText(stored, normalizedEntry, field)
    : isRequired ? "Enter a value."
    : "If you enter nothing, it stays.";
  const isUndecided = change?.kind === "notShown" && !change.isDecided;
  const choices: readonly (readonly [label: string, value: unknown])[] = [
    ...(isUndecided && isReplaced ? [["Replace what is stored now with my entry", entry] as const] : []),
    ...(isRequired ? [] : isUndecided ? [[keepStored, undefined], [removeStored, null]] as const
      : [isRemoved ? ["Keep the stored value", undefined] as const : [removeStored, null] as const]),
  ];
  return (
    <div role="note">
      <p className={styles.helpText!}>Stored here: {storedValueText(stored, field)}{reason} {outcome}</p>
      {/* Not `everyPress`: after a choice, "Remove the stored value" stands where the pressed button was. */}
      {choices.map(([label, value]) => (
        <Button key={label} variant={ButtonVariant.Secondary} isDisabled={isDisabled} onPress={() => onChange(value)}>{label}</Button>
      ))}
    </div>
  );
}

/** Whether nothing was entered in a field, or what was entered is gone again. */
export function isLeftAlone(entry: unknown): boolean {
  return entry === undefined || entry === "" || (Array.isArray(entry) && entry.length === 0);
}

const nothing = "nothing";
const keepStored = "Keep what is stored now";
const removeStored = "Remove the stored value";

function replacementText(stored: PublicFormValue, entry: unknown, field?: StructuredFieldV1): string {
  const [from, to] = [storedValueText(stored, field), enteredText(entry, field)];
  if (stored.kind !== "unsupported" && JSON.stringify(rawValue(stored, field)) === JSON.stringify(entry)) return "Your entry is what is stored now.";
  // Two long texts may differ only where a sentence would cut them, and two choices may have one label.
  if (!isShort(from) || !isShort(to) || readsAs(from) === readsAs(to)) return "Submitting replaces what is stored now with your entry.";
  if (from === nothing) return `Submitting stores ${to}.`;
  return to === nothing ? `Submitting removes ${from}.` : `Submitting replaces ${from} with ${to}.`;
}

/** Two stored values in words that differ, or with the reason why they read alike. */
function comparedTexts(before: PublicFormValue, now: PublicFormValue, field?: StructuredFieldV1): Readonly<{ from: string; to: string; remark: string | null }> {
  const [from, to] = [storedValueText(before, field), storedValueText(now, field)];
  if (readsAs(from) !== readsAs(to)) return { from, to, remark: null };
  const [first, second] = [rawValue(before, field), rawValue(now, field)];
  if (Array.isArray(first) !== Array.isArray(second)) return { from, to, remark: "One is a single text and the other a list with only that text." };
  const [left, right] = [[...rawText(first)], [...rawText(second)]];
  const differs = left.findIndex((character, index) => character !== right[index]);
  const difference = differs < 0 ? left.length : differs;
  const start = difference < 160 ? 0 : difference - 40;
  const [leftPart, rightPart] = [quoted(left, start), quoted(right, start)];
  return {
    from: leftPart, to: rightPart,
    remark: readsAs(leftPart) === readsAs(rightPart) ? "They differ only in spaces, line breaks or characters that look alike."
      : start > 0 ? "Both begin alike and are shown from shortly before their first difference."
      : "Both have the same label, so their own values stand here.",
  };
}

/** What a person can tell a text by: a page runs spaces and line breaks together, and some characters have no look of their own. */
function readsAs(text: string): string {
  return text.normalize("NFKC").replace(/[\s\p{Cc}\p{Cf}]/gu, "");
}

function rawValue(value: PublicFormValue, field?: StructuredFieldV1): unknown {
  return value.kind === "absent" ? field?.defaultValue ?? null : "value" in value ? value.value : null;
}

function rawText(value: unknown): string {
  return Array.isArray(value) ? new Intl.ListFormat("en").format(value.map((item) => `“${String(item)}”`)) : String(value);
}

function quoted(characters: readonly string[], start = 0): string {
  return `“${start > 0 ? "…" : ""}${characters.slice(start, start + 200).join("")}${characters.length > start + 200 ? "…" : ""}”`;
}

function isShort(text: string): boolean {
  return [...text].length <= 60;
}

/** What the page says at a field that was changed under the person; `isRead` once the task was read again after the server's stop. */
export function changedValueMessage(label: string, change: StoredChange | undefined, isRead: boolean): string {
  const changed = `${label} was changed while you had this form open`;
  switch (change?.kind) {
    case "changed":
      return `${changed}. Compare the values, then submit again.`;
    case "notShown":
      return `${changed}, and this form can show neither value. Choose at the field what becomes of the one stored now, then submit again.`;
    case "undone":
    case undefined:
      return isRead ? `${changed}, and is now again as you opened it. Submit again.` : `${changed}.`;
  }
}

/** A stored value in the words of its field: a choice by its label, and a long text by its beginning. */
export function storedValueText(value: PublicFormValue, field?: StructuredFieldV1): string {
  switch (value.kind) {
    case "absent":
      return enteredText(field?.defaultValue ?? null, field);
    case "null":
      return nothing;
    case "unsupported":
      return "a value that a form cannot show";
    case "string":
    case "boolean":
    case "integer":
    case "stringList":
      return enteredText(value.value, field);
  }
}

/** As {@link storedValueText}, for a value that a person entered or a form proposes; a number is one, not its characters. */
export function enteredText(value: unknown, field?: StructuredFieldV1): string {
  if (typeof value === "boolean") return value ? "True" : "False";
  if (typeof value === "number") return value.toLocaleString("en-US");
  if (Array.isArray(value)) {
    return value.length === 0 ? "no choice" : new Intl.ListFormat("en").format(value.map((item) => enteredText(item, field)));
  }
  if (typeof value !== "string") return nothing;
  if (value === "") return "an empty text";
  const label = field !== undefined && "options" in field ? field.options.find((option) => option.value === value)?.label : undefined;
  return quoted([...(label ?? value)]);
}
