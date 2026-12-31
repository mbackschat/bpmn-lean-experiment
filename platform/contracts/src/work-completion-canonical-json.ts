import { serializeCanonicalJsonValue } from "./canonical-json.js";

/** Exact shared canonical-byte measure for Product 2 completion candidates. */
export function workCompletionCanonicalJsonByteLength(value: unknown): number {
  return serializeCanonicalJsonValue(value).length;
}

/**
 * How many characters have to go for `texts` to take `bytes` bytes less in canonical JSON: from the end of the longest one,
 * then of the next; all of them where that is not enough.
 */
export function charactersToShorten(texts: readonly string[], bytes: number): number {
  let characters = 0;
  let left = bytes;
  const longestFirst = texts.map((text) => ({ text, size: workCompletionCanonicalJsonByteLength(text) })).toSorted((one, other) => other.size - one.size);
  for (const { text } of longestFirst) {
    for (const character of [...text].toReversed()) {
      if (left <= 0) return characters;
      left -= workCompletionCanonicalJsonByteLength(character) - 2;
      characters += 1;
    }
  }
  return characters;
}
