import { TextAreaField, TextField } from "@bpmn-lean/platform-ui-kit";
import { useId } from "react";

import { textFieldRoom } from "@bpmn-lean/platform-contracts";

import styles from "./work-inbox.module.css";

export type WorkTextFieldProps = Readonly<{
  errorMessage?: string;
  isDisabled: boolean;
  isInvalid?: boolean;
  isRequired?: boolean;
  label: string;
  /** The most characters the form allows; the engine's own limit holds beside it and alone. */
  maxLength?: number;
  multiline?: boolean;
  name: string;
  onChange: (value: string) => void;
  value: string;
}>;

/**
 * A text of a task's form that says while one types how much still fits. It sets no `maxLength` on the input: the browser
 * would count other units than the form and the engine, and cut a pasted text without a word.
 */
export function WorkTextField({ errorMessage, isInvalid = false, maxLength, multiline = false, value, ...props }: WorkTextFieldProps) {
  const noteId = useId();
  const room = textFieldRoom(value, maxLength);
  const told = errorMessage ?? (room < 0 ? tooLongMessage(room) : undefined);
  const Field = multiline ? TextAreaField : TextField;
  return (
    <>
      <Field
        {...props}
        aria-describedby={noteId}
        isInvalid={isInvalid || room < 0}
        value={value}
        {...(told === undefined ? {} : { errorMessage: told })}
      />
      <p className={styles.helpText} id={noteId}>{room < 0 ? null : roomNote(value, room, maxLength)}</p>
    </>
  );
}

/** What a person has to do about a text that is `-room` characters too long. */
export function tooLongMessage(room: number): string {
  return `Too long by ${characters(-room)}. Shorten the text.`;
}

function roomNote(value: string, room: number, maxLength = Number.POSITIVE_INFINITY): string {
  // Where even the widest characters fit up to the form's own maximum, the number is exact.
  const exact = textFieldRoom(value + "😀".repeat(room), maxLength) >= 0;
  return `Room for ${characters(room, "more ")}${exact ? "" : ", fewer with letters such as ä or é and with symbols"}.`;
}

function characters(count: number, more = ""): string {
  return `${count.toLocaleString("en-US")} ${more}${count === 1 ? "character" : "characters"}`;
}
