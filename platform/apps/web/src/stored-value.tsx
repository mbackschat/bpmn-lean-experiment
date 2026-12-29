import { useEffect, useState } from "react";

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

/** Beside a field whose stored value changed while the form was open: what was shown, what is stored and what submitting does. */
export function ChangedValueNote({ field, from, isEntered, to }: Readonly<{
  field?: StructuredFieldV1;
  from: PublicFormValue;
  isEntered: boolean;
  to: PublicFormValue;
}>) {
  return (
    <p className={styles.helpText} role="note">
      Changed while you had this form open. When you opened it: {storedValueText(from, field)}. Stored now: {storedValueText(to, field)}.
      {isEntered ? " Your entry replaces it if you submit." : ""}
    </p>
  );
}

/** What the page says at a field whose stored value changed under the person. */
export function changedValueMessage(label: string): string {
  return `${label} was changed while you had this form open. Compare the values, then submit again.`;
}

/** A stored value in the words of its field: a choice by its label, and a long text by its beginning. */
export function storedValueText(value: PublicFormValue, field?: StructuredFieldV1): string {
  switch (value.kind) {
    case "absent":
      return field === undefined || field.defaultValue === null ? "nothing" : enteredText(field.defaultValue, field);
    case "null":
      return "nothing";
    case "unsupported":
      return "a value that a form cannot show";
    case "string":
    case "boolean":
    case "integer":
    case "stringList":
      return enteredText(value.value, field);
  }
}

function enteredText(value: string | boolean | number | readonly string[], field: StructuredFieldV1 | undefined): string {
  if (typeof value === "boolean") return value ? "True" : "False";
  if (typeof value === "number") return String(value);
  if (typeof value !== "string") {
    return value.length === 0 ? "no choice" : new Intl.ListFormat("en").format(value.map((item) => enteredText(item, field)));
  }
  if (value === "") return "an empty text";
  const label = field !== undefined && "options" in field ? field.options.find((option) => option.value === value)?.label : undefined;
  const characters = [...(label ?? value)];
  return `“${characters.length > 200 ? `${characters.slice(0, 200).join("")}…` : characters.join("")}”`;
}
