/**
 * A caller's audit cursor that names no ordinal.
 *
 * The public grammar of a cursor is wider than the ordinals it can name, so a search service still finds bad ones after
 * the request was read. The type tells them from a repository's `TypeError`, which is not the caller's.
 */
export class InvalidAuditCursorError extends TypeError {
  constructor(message: string) {
    super(message);
    this.name = "InvalidAuditCursorError";
  }
}

/** The one order that a request names. Without it a page runs in insertion order, the oldest event first. */
export type AuditOrder = "newestFirst";

export function decodeAuditOrder(value: unknown, label: string): AuditOrder {
  if (value !== "newestFirst") throw new TypeError(`${label} is not public`);
  return value;
}
