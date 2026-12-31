/**
 * What the engine stores in one value of a Process. The kernel's `Bounds` own these figures, which no lower layer hands up
 * to a browser; a guard (`scripts/kernel-guards-bounds.ts`) compares them, and the whole platform reads them here.
 */
export const engineTextMaximumBytes = 8_192;
export const engineListMaximumMembers = 32;
export const engineValueMaximumBytes = 16_384;

/**
 * The body limit of a request that carries one text of a Process: three bytes for each byte of the longest text, and 4,096
 * for the rest of the request. A client that writes JSON in ASCII alone sends a letter such as ä, two bytes in the engine,
 * as the six of an escape, and every other character that a person writes in at most as many for each of its bytes.
 */
export const singleTextBodyByteLimit = 3 * engineTextMaximumBytes + 4_096;

/** The UTF-8 size of `value`, where a surrogate without its other half counts as the replacement character it would become. */
export function utf8ByteLength(value: string): number {
  let bytes = 0;
  for (const character of value) bytes += characterBytes(character);
  return bytes;
}

/**
 * How many more characters fit after `value` in a text field of at most `maxLength`: as many as that when each is one byte,
 * fewer otherwise. Below zero, so many characters at the end of `value` have to go.
 */
export function textFieldRoom(value: string, maxLength = Number.POSITIVE_INFINITY): number {
  let characters = 0;
  let bytes = 0;
  let fitting = 0;
  for (const character of value) {
    characters += 1;
    bytes += characterBytes(character);
    if (characters <= maxLength && bytes <= engineTextMaximumBytes) fitting = characters;
  }
  return fitting < characters ? fitting - characters : Math.min(maxLength - characters, engineTextMaximumBytes - bytes);
}

function characterBytes(character: string): number {
  const codePoint = character.codePointAt(0) ?? 0;
  if (codePoint <= 0x7f) return 1;
  if (codePoint <= 0x7ff) return 2;
  return codePoint <= 0xffff ? 3 : 4;
}
