import { requireObject } from "./decoder-primitives.js";

/**
 * What an entry of a list says of itself alone: `mayBeOver` is present exactly when an action was committed for its Process instance after the
 * list read that instance. Completing one task can end the ones beside it, and only the engine knows whether it did, so the entry
 * stays until the next reading. One that is read by itself, or stored, never has it.
 */
export type LaterActionMark = Readonly<{ mayBeOver?: true }>;

/** Decodes an entry of a list, whose own decoder refuses the mark. */
export function decodeListEntry<Entry extends object>(
  value: unknown,
  label: string,
  decode: (value: unknown, label: string) => Entry,
): Entry & LaterActionMark {
  requireObject(value, label);
  if (!Object.hasOwn(value, "mayBeOver")) return decode(value, label);
  const { mayBeOver, ...entry } = value as Readonly<Record<string, unknown>>;
  if (mayBeOver !== true) throw new TypeError(`${label}.mayBeOver must be true where it is present`);
  return { ...decode(entry, label), mayBeOver };
}
