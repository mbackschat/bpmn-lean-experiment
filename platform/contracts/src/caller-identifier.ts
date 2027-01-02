import { utf8ByteLength } from "./engine-value-bounds.js";

/**
 * The most UTF-8 bytes of the identifier a caller chooses for its request, as many as the engine takes for a command's: the
 * platform sends some as they are, and what it stores under one has to fit them all.
 */
export const CallerIdentifierByteLimit = 1_024;

/** A caller's identifier over the limit; its message is a sentence for the caller. */
export class CallerIdentifierTooLongError extends TypeError {
  constructor(name: string, bytes: number) {
    super(`The ${name} takes ${bytes.toLocaleString("en-US")} bytes in UTF-8, and at most ${CallerIdentifierByteLimit.toLocaleString("en-US")} are taken. This request did nothing: send it again under a shorter one.`);
    this.name = "CallerIdentifierTooLongError";
  }
}

/** `value` where the limit allows it; `name` is what the request calls it. */
export function withinIdentifierLimit(value: string, name: string): string {
  const bytes = utf8ByteLength(value);
  if (bytes > CallerIdentifierByteLimit) throw new CallerIdentifierTooLongError(name, bytes);
  return value;
}
