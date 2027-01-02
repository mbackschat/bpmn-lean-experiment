import {
  DiagnosedFailure,
  FailureDiagnosis,
  UndecodableValueError,
  decodePublicProcessInstanceIdentity,
  parseStoredJson,
} from "@bpmn-lean/platform-contracts";
import type { DeployedDefinitionVersion, PublicProcessInstanceIdentity } from "@bpmn-lean/platform-contracts";
import type { PostgresqlRow } from "@bpmn-lean/platform-postgresql-runtime";
import { decodeExactText } from "@bpmn-lean/platform-postgresql-runtime/exact-text";

import { ProcessInstanceStoredValueError } from "./contracts.js";

/** What `decode` makes of a stored value. Only a value that cannot be read is told as one: a mistake in a decoder stays the failure it is. */
export function storedValue<Value>(decode: () => Value): Value {
  try {
    return decode();
  } catch (error: unknown) {
    throw error instanceof UndecodableValueError ? new ProcessInstanceStoredValueError(error) : error;
  }
}

/** Whether `error` tells of damage in what is stored of an instance, and of no mistake in the program. */
export function isStoredInstanceDamage(error: unknown): boolean {
  return error instanceof ProcessInstanceStoredValueError || error instanceof UndecodableValueError;
}

/** What the log tells of an instance that a list goes on without: `damage` where its record is known to be damaged, and otherwise a mistake in the program. */
export function leftOutInstance(damage: FailureDiagnosis, processInstanceId: string, cause: unknown): DiagnosedFailure {
  return new DiagnosedFailure(isStoredInstanceDamage(cause) ? damage : FailureDiagnosis.RecordNotUnderstood, { processInstanceId, cause });
}

/** Produces the closed defensive public value used at every Operate boundary. */
export function snapshotProcessInstanceIdentity(
  value: unknown,
): PublicProcessInstanceIdentity {
  return decodePublicProcessInstanceIdentity(value);
}

/** Canonicalizes the closed public value into deterministic JSON key order. */
export function encodeProcessInstanceIdentity(
  value: unknown,
): string {
  return JSON.stringify(snapshotProcessInstanceIdentity(value));
}

/** Decodes only canonical JSON for the closed public Process-instance value. */
export function decodeStoredProcessInstanceIdentity(
  encoded: string,
): PublicProcessInstanceIdentity {
  const parsed = parseStoredJson(encoded, "stored Process-instance identity");
  const decoded = snapshotProcessInstanceIdentity(parsed);
  if (JSON.stringify(decoded) !== encoded) {
    throw new UndecodableValueError("stored Process-instance identity is not canonical JSON");
  }
  return decoded;
}

/** Encodes well-formed Unicode as bytea so PostgreSQL preserves U+0000 exactly. */
export function encodePostgresqlByteText(value: string): Buffer {
  if (typeof value !== "string" || !value.isWellFormed()) {
    throw new TypeError("PostgreSQL exact text must be well-formed Unicode");
  }
  return Buffer.from(value, "utf8");
}

/** Decodes an exact UTF-8 bytea field and optionally refuses the empty value. */
export function requirePostgresqlByteText(
  row: PostgresqlRow,
  field: string,
  nonempty = true,
): string {
  const value = row[field];
  if (!(value instanceof Uint8Array)) {
    throw new UndecodableValueError(`PostgreSQL stored value has invalid ${field}`);
  }
  let decoded: string;
  try {
    decoded = decodeExactText(value);
  } catch (error: unknown) {
    throw new UndecodableValueError(`PostgreSQL stored value has invalid ${field}`, {
      cause: error,
    });
  }
  if (!decoded.isWellFormed() || (nonempty && decoded.length === 0)) {
    throw new UndecodableValueError(`PostgreSQL stored value has invalid ${field}`);
  }
  return decoded;
}

/** Rejects PostgreSQL bigint values that cannot cross the TypeScript boundary exactly. */
export function requirePostgresqlSafeInteger(
  row: PostgresqlRow,
  field: string,
  minimum = 0,
): number {
  const value = row[field];
  const decoded = typeof value === "string" && /^(?:0|[1-9][0-9]*)$/u.test(value)
    ? Number(value)
    : typeof value === "bigint" ? Number(value) : value;
  if (
    typeof decoded !== "number" ||
    !Number.isSafeInteger(decoded) ||
    decoded < minimum
  ) {
    throw new UndecodableValueError(`PostgreSQL stored value has invalid ${field}`);
  }
  return decoded;
}

/** Requires a PostgreSQL text column without interpreting it as an identity. */
export function requirePostgresqlString(
  row: PostgresqlRow,
  field: string,
  nonempty = true,
): string {
  const value = row[field];
  if (
    typeof value !== "string" ||
    !value.isWellFormed() ||
    (nonempty && value.length === 0)
  ) {
    throw new UndecodableValueError(`PostgreSQL stored value has invalid ${field}`);
  }
  return value;
}

/** The instances that the start of the local server holds back, and why: nobody can say that their record is the one of their confirmed start, although it can be read. */
export type InstancesHeldBack = Readonly<{
  refusal(processInstanceId: string): Readonly<{ cause: unknown }> | undefined;
  /** All of them, with the versions that the confirmed start and the records of each name. */
  all(): Iterable<Readonly<{ processInstanceId: string; cause: unknown; versions: readonly DeployedDefinitionVersion[] }>>;
}>;

/** Shared mode holds none back: its records are written with the start. */
export const nobodyHeldBack: InstancesHeldBack = { refusal: () => undefined, all: () => [] };

export function requireNotHeldBack(heldBack: InstancesHeldBack, processInstanceId: string): void {
  const refusal = heldBack.refusal(processInstanceId);
  if (refusal !== undefined) throw refusal.cause;
}
