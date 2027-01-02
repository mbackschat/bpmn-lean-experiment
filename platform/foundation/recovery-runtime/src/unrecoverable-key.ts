import { createHash } from "node:crypto";

/** No UTF-8 text contains this byte, so no key of a sound row begins with it; a stored key that does names no lease. */
export const unrecoverableKeyMark = 0xff;

/** Why an item with such a key is given up. */
export const unrecoverableKeyReason = "unrecoverableKey";

/**
 * The lease key of a row whose own key names no lease, because it cannot be read, is longer than a lease key may be or
 * begins as this one does. It lets the row take its turn, fail for good by itself (`RecoveryLoop`) and be found again by
 * the SHA-256 digests of its key's columns, where dropping it would hide it and throwing would stop its whole family.
 */
export function unrecoverableKey(columns: readonly unknown[]): Uint8Array {
  const digests = columns.map((value) =>
    createHash("sha256").update(value instanceof Uint8Array ? value : String(value)).digest("hex"));
  return Buffer.concat([Buffer.of(unrecoverableKeyMark), Buffer.from(JSON.stringify({ sha256: digests }), "utf8")]);
}

export function isUnrecoverableKey(key: Uint8Array): boolean {
  return key[0] === unrecoverableKeyMark;
}
