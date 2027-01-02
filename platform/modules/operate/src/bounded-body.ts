/** Reads a request's body up to `limit` bytes. What is thrown for an invalid or a longer one is the caller's, which answers it. */
export async function readBoundedBody(request: Request, limit: number, refused: Readonly<{ invalid: () => Error; tooLarge: () => Error }>): Promise<Uint8Array> {
  const claimed = request.headers.get("content-length");
  if (claimed !== null) {
    if (!/^[0-9]+$/u.test(claimed)) throw refused.invalid();
    const length = Number(claimed);
    if (!Number.isSafeInteger(length)) throw refused.invalid();
    if (length > limit) throw refused.tooLarge();
  }
  if (request.body === null) return new Uint8Array();
  const reader = request.body.getReader();
  const chunks: Uint8Array[] = [];
  let length = 0;
  while (true) {
    const next = await reader.read();
    if (next.done) break;
    if (next.value.byteLength > limit - length) {
      await reader.cancel().catch(() => undefined);
      throw refused.tooLarge();
    }
    chunks.push(next.value);
    length += next.value.byteLength;
  }
  const bytes = new Uint8Array(length);
  let offset = 0;
  for (const chunk of chunks) {
    bytes.set(chunk, offset);
    offset += chunk.byteLength;
  }
  return bytes;
}
