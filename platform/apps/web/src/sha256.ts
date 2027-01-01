/**
 * The SHA-256 of `bytes` in lowercase hexadecimal digits. Browsers compute it only in a
 * [secure context](https://developer.mozilla.org/en-US/docs/Web/API/Crypto/subtle), and elsewhere the failure is shown to a person as it is.
 */
export async function sha256(bytes: Uint8Array<ArrayBuffer>): Promise<string> {
  // Its type promises it everywhere.
  const { subtle } = globalThis.crypto as Partial<typeof globalThis.crypto>;
  if (subtle === undefined) {
    throw new Error("Your browser allows this only on a page opened with https, or as localhost on the computer that runs the platform.");
  }
  return Array.from(new Uint8Array(await subtle.digest("SHA-256", bytes)), (byte) => byte.toString(16).padStart(2, "0")).join("");
}
