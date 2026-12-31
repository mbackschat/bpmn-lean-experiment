/** What is wrong with the value by which a Message finds its instance, in the words that every refusal for it shares. */
export type KeyReason = "keyMissing" | "keyEmpty" | "keyNotText";

const faults: Readonly<Record<KeyReason, string>> = {
  keyMissing: "that value is missing",
  keyEmpty: "that value is empty",
  keyNotText: "that value is not a text, but for example a number",
};

/** Follows the subject and "would". It names no variable, since the engine names none and not everybody may read them. */
export function waitWithoutKey(reason: KeyReason): string {
  return `wait for a Message that finds it by a value, such as an order number, and ${faults[reason]}.`;
}

/** What has to change in the model when nobody can enter the value. */
export const keyBeforeWait = "that the model has to set this value, as a text, before the Process waits for the Message";
