const decoder = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });

/**
 * The text a `bytea` column stores as UTF-8, exactly, so that two stored identities never read as one. A U+FEFF at its
 * beginning is a character of it: only the encoding declaration of an XML document gives those bytes another meaning, and a
 * `TextDecoder` drops them unless told so. Malformed UTF-8 throws a `TypeError`.
 */
export function decodeExactText(bytes: Uint8Array): string {
  return decoder.decode(bytes);
}
