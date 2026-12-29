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

export type StoredValues = Readonly<{
  /** The value the field had when the form was opened, or `undefined` while the same one is stored. */
  changedFrom: (key: string) => PublicFormValue | undefined;
  /** The fields among `keys` with a change the person was not yet stopped for; from now on they were. */
  stopForChanges: (keys: readonly string[]) => readonly FormValidationIssue[];
}>;

/**
 * Follows the stored values under a form that stays open while its task is read again, on its own or after a refusal.
 * Whoever submits is stopped once for each change in a field they see, by this page or by the server, whichever knows
 * of it first; the versions sent are those of the form now shown, so without this a change read in between would pass.
 */
export function useStoredValues(form: ShownForm, issues: readonly FormValidationIssue[], isDisabled: boolean): StoredValues {
  const [opened] = useState(form);
  const [told, setTold] = useState<readonly string[]>(form.valueVersions);
  const tell = (keys: readonly string[]): void => {
    setTold((current) => form.valueVersions.map((version, index) => keys.includes(form.fields[index]!.key) ? version : current[index]!));
  };
  // The server's stop names the fields, and what is stored in them arrives with the reading that opens the form again. A
  // later reading is news of its own, so `form` is no dependency.
  useEffect(() => {
    if (isDisabled) return;
    const changed = issues.flatMap(({ code, target }) =>
      code === FormValidationIssueCode.CurrentValueChanged && target.kind === "field" ? [target.key] : []);
    if (changed.length > 0) tell(changed);
  }, [issues, isDisabled]);
  return {
    changedFrom: (key) => {
      const index = form.fields.findIndex((field) => field.key === key);
      return form.valueVersions[index] === opened.valueVersions[index] ? undefined : opened.fields[index]?.currentValue;
    },
    stopForChanges: (keys) => {
      const changed = form.fields
        .filter((field, index) => keys.includes(field.key) && form.valueVersions[index] !== told[index])
        .map(({ key }) => key);
      if (changed.length > 0) tell(changed);
      return changed.map((key) => ({ code: FormValidationIssueCode.CurrentValueChanged, target: { kind: "field", key } }));
    },
  };
}

/** Where the form explains itself: what a person can rely on whatever they enter. */
export const changedValuesRule = "If something this action asks you to decide on or replace has changed, we show you before you proceed.";

/** Beside a field whose stored value changed while the form was open: what was shown and what is stored. */
export function ChangedValueNote({ children, from, to }: Readonly<{ children?: ReactNode; from: string; to: string }>) {
  return (
    <div role="note">
      <p className={styles.helpText!}>Changed while you had this form open. When you opened it: {from}. Stored now: {to}.</p>
      {children}
    </div>
  );
}

/** The choice of a person whose own entry meets a value that was changed meanwhile, named by both values. */
export function ReplacementChoice({ entry, isDisabled, onKeep, stored }: Readonly<{
  entry: string;
  isDisabled: boolean;
  onKeep: () => void;
  stored: string;
}>) {
  return (
    <>
      <p className={styles.helpText!}>{replacementText(stored, entry)}</p>
      <Button variant={ButtonVariant.Secondary} isDisabled={isDisabled} onPress={onKeep}>
        {stored !== nothing && isShort(stored) ? `Keep ${stored}` : "Keep what is stored now"}
      </Button>
    </>
  );
}

/** Beside a field that cannot show what is stored: the value, why it does not fit, and what becomes of it. */
export function MisfitNote({ entry, entryText, isDisabled, isRequired, onChange, reason, stored }: Readonly<{
  entry: unknown;
  entryText: string;
  isDisabled: boolean;
  isRequired: boolean;
  onChange: (value: null | undefined) => void;
  reason: string;
  stored: string;
}>) {
  const isRemoved = entry === null && !isRequired;
  const outcome = isRemoved ? "It is removed if you submit."
    : entry !== null && !isLeftAlone(entry) ? replacementText(stored, entryText)
    : isRequired ? "Enter a value."
    : "If you enter nothing, it stays.";
  return (
    <div role="note">
      <p className={styles.helpText!}>Stored here: {stored}{reason} {outcome}</p>
      {isRequired ? null : (
        <Button variant={ButtonVariant.Secondary} isDisabled={isDisabled} onPress={() => onChange(isRemoved ? undefined : null)}>
          {isRemoved ? "Keep the stored value" : "Remove the stored value"}
        </Button>
      )}
    </div>
  );
}

/** Whether nothing was entered in a field, or what was entered is gone again. */
export function isLeftAlone(entry: unknown): boolean {
  return entry === undefined || entry === "" || (Array.isArray(entry) && entry.length === 0);
}

const nothing = "nothing";

function replacementText(stored: string, entry: string): string {
  // Two long texts may differ only where a sentence would cut them.
  if (!isShort(stored) || !isShort(entry)) return "Submitting replaces what is stored now with your entry.";
  if (stored === entry) return "Your entry is what is stored now.";
  if (stored === nothing) return `Submitting stores ${entry}.`;
  return entry === nothing ? `Submitting removes ${stored}.` : `Submitting replaces ${stored} with ${entry}.`;
}

function isShort(text: string): boolean {
  return [...text].length <= 60;
}

/** What the page says at a field whose stored value changed under the person. */
export function changedValueMessage(label: string): string {
  return `${label} was changed while you had this form open. Compare the values, then submit again.`;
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
  const characters = [...(label ?? value)];
  return `“${characters.length > 200 ? `${characters.slice(0, 200).join("")}…` : characters.join("")}”`;
}
