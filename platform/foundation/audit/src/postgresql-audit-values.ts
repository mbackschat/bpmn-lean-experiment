import { decodeExactText } from "@bpmn-lean/platform-postgresql-runtime/exact-text";

export function encodeAuditText(value: unknown, label: string): Buffer {
  if (
    typeof value !== "string" ||
    value.length === 0 ||
    !value.isWellFormed()
  ) {
    throw new TypeError(`${label} must be nonempty well-formed Unicode`);
  }
  return Buffer.from(value, "utf8");
}

export function decodeAuditText(value: unknown, label: string): string {
  if (!(value instanceof Uint8Array) || value.byteLength === 0) {
    throw new TypeError(`${label} must be nonempty bytea`);
  }
  const decoded = decodeExactText(value);
  if (!decoded.isWellFormed()) {
    throw new TypeError(`${label} must contain well-formed UTF-8`);
  }
  return decoded;
}

export function decodeAuditInteger(
  value: unknown,
  label: string,
  minimum = 0,
): number {
  const decoded = typeof value === "string" && /^(?:0|[1-9][0-9]*)$/u.test(value)
    ? Number(value)
    : value;
  if (
    typeof decoded !== "number" ||
    !Number.isSafeInteger(decoded) ||
    decoded < minimum
  ) {
    throw new TypeError(`${label} must be a safe integer at least ${minimum}`);
  }
  return decoded;
}

export function requireAuditOrdinal(value: unknown, label: string): number {
  return decodeAuditInteger(value, label, 1);
}

/** `rows` by their `ordinal`, null for one that stands there twice: the key forbids that, so the table or its index is damaged, and nobody can say which row was stored. */
export function rowsByOrdinal<Row extends Readonly<{ ordinal?: unknown }>>(rows: readonly Row[], label: string): ReadonlyMap<number, Row | null> {
  const found = new Map<number, Row | null>();
  for (const row of rows) {
    const ordinal = requireAuditOrdinal(row.ordinal, label);
    found.set(ordinal, found.has(ordinal) ? null : row);
  }
  return found;
}

export function requireAuditLimits(limits: Readonly<{
  maxEvents: number;
  maxStoredBytes: number;
}>): void {
  requireAuditOrdinal(limits.maxEvents, "maxEvents");
  requireAuditOrdinal(limits.maxStoredBytes, "maxStoredBytes");
}

export function equalAuditBytes(left: unknown, right: Buffer): boolean {
  return left instanceof Uint8Array && Buffer.from(left).equals(right);
}

/**
 * A number with which a statement bounds the entries that it reads. It stands in a query of its own, so that PostgreSQL does not know it while it
 * plans: to estimate a range that ends in the last fiftieth of the entries, or in the first hundredth, it reads the last or first one, and where
 * that one cannot be read it refuses every such statement, whatever it asks for (`ineq_histogram_selectivity`, PostgreSQL 18).
 */
export const boundSql = (parameter: string): string => `(SELECT ${parameter}::bigint)`;

/** Identity columns are bytea; the action kind is text, and so is what is searched for in the event. */
export function numberedParameters(values: unknown[]): (value: string | number, column: string | null) => string {
  return (value, column) => {
    values.push(typeof value === "string" && column !== null && column !== "action_kind" ? encodeAuditText(value, column) : value);
    return `$${values.length}`;
  };
}
