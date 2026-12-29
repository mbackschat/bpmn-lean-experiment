import { InvalidAuditCursorError } from "@bpmn-lean/platform-contracts";
import type { AuditOrder } from "@bpmn-lean/platform-contracts";

const cursorPattern = /^v1\.[A-Za-z0-9_-]+$/u;
const canonicalPositiveInteger = /^[1-9][0-9]*$/u;

/** Encodes the insertion ordinal of a page's last event, privately with the order in which that page was read. */
export function encodeAuditCursor(ordinal: number, order: AuditOrder | undefined): string {
  if (!Number.isSafeInteger(ordinal) || ordinal <= 0) {
    throw new TypeError("audit ordinal must be a positive safe integer");
  }
  return `v1.${Buffer.from(`${orderMark(order)}${ordinal}`, "utf8").toString("base64url")}`;
}

/** Decodes only the canonical cursor of a page read in `order`: in the other order it would skip or repeat events unnoticed. */
export function decodeAuditCursor(cursor: string, order: AuditOrder | undefined): number {
  if (!cursorPattern.test(cursor)) {
    throw new InvalidAuditCursorError("audit cursor must be a nonempty unpadded v1 base64url cursor");
  }
  const encoded = cursor.slice(3);
  const decoded = Buffer.from(encoded, "base64url").toString("utf8");
  const mark = orderMark(order);
  const position = decoded.slice(mark.length);
  if (
    Buffer.from(decoded, "utf8").toString("base64url") !== encoded ||
    !decoded.startsWith(mark) ||
    !canonicalPositiveInteger.test(position)
  ) {
    throw new InvalidAuditCursorError("audit cursor payload is invalid for the order of the request");
  }
  const ordinal = Number(position);
  if (!Number.isSafeInteger(ordinal)) {
    throw new InvalidAuditCursorError("audit cursor ordinal must be a safe integer");
  }
  return ordinal;
}

/** The insertion order has no mark, so that no cursor of a named order is one of its ordinals. */
function orderMark(order: AuditOrder | undefined): string {
  return order === undefined ? "" : `${order}:`;
}
