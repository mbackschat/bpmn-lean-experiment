import { Button, ButtonVariant } from "@bpmn-lean/platform-ui-kit";
import { useRef } from "react";

import { entryKinds } from "./message-entries.ts";
import type { EntryKind, ValueEntry } from "./message-entries.ts";
import styles from "./messages-panel.module.css";

/** Named values that a person adds one by one, each with its kind, since a number and a text with the same digits are not the same value. */
export function MessageValues({ title, help, add, entries, isDisabled, onChange }: Readonly<{
  title: string;
  help: string;
  /** What the button that adds one says, which no other button of the form may say. */
  add: string;
  entries: readonly ValueEntry[];
  isDisabled: boolean;
  onChange: (entries: readonly ValueEntry[]) => void;
}>) {
  const nextId = useRef(0);
  const addButton = useRef<HTMLButtonElement>(null);
  const change = (id: number, changed: Partial<ValueEntry>): void => { onChange(entries.map((entry) => entry.id === id ? { ...entry, ...changed } : entry)); };
  return (
    <div className={styles.values}>
      <h3>{title}</h3>
      <p>{help}</p>
      {entries.map(({ id, name, kind, value }, index) => (
        <fieldset key={id} className={styles.value} disabled={isDisabled}>
          <legend>{title}: value {index + 1}</legend>
          <label>Name<input autoFocus type="text" value={name} onChange={(event) => { change(id, { name: event.currentTarget.value }); }} /></label>
          <label>
            Kind
            <select value={kind} onChange={(event) => { change(id, { kind: event.currentTarget.value as EntryKind, value: "" }); }}>
              {Object.entries(entryKinds).map(([each, label]) => <option key={each} value={each}>{label}</option>)}
            </select>
          </label>
          <ValueField kind={kind} value={value} onChange={(next) => { change(id, { value: next }); }} />
          <Button variant={ButtonVariant.Secondary} isDisabled={isDisabled} aria-label={`Remove value ${String(index + 1)} of: ${title}`} onPress={() => {
            onChange(entries.filter((entry) => entry.id !== id));
            addButton.current?.focus();
          }}>Remove</Button>
        </fieldset>
      ))}
      <Button everyPress ref={addButton} variant={ButtonVariant.Secondary} isDisabled={isDisabled} onPress={() => {
        nextId.current += 1;
        onChange([...entries, { id: nextId.current, name: "", kind: "string", value: "" }]);
      }}>{add}</Button>
    </div>
  );
}

function ValueField({ kind, value, onChange }: Readonly<{ kind: EntryKind; value: string; onChange: (value: string) => void }>) {
  switch (kind) {
    case "string":
      return <label>Value<input type="text" value={value} onChange={(event) => { onChange(event.currentTarget.value); }} /></label>;
    case "integer":
      return <label>Value<input type="text" inputMode="numeric" value={value} onChange={(event) => { onChange(event.currentTarget.value); }} /></label>;
    case "boolean":
      return (
        <label>
          Value
          <select value={value} onChange={(event) => { onChange(event.currentTarget.value); }}>
            <option value="">Choose…</option>
            <option value="yes">Yes</option>
            <option value="no">No</option>
          </select>
        </label>
      );
    case "null":
      return <p>The name is there and has no value.</p>;
  }
}
