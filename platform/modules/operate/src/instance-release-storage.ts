import type { InstanceReleaseAudit, PublicInstanceRelease } from "@bpmn-lean/platform-contracts";
import { decodeUnknownInstanceCause, DiagnosedFailure, FailureDiagnosis, parseStoredJson, UndecodableValueError } from "@bpmn-lean/platform-contracts";

import type { FoundProcessInstance } from "./contracts.js";
import type { InstanceEndReading, UnknownInstanceReading, UnknownInstancesReading } from "./instance-release.js";
import { decodeStoredProcessInstanceIdentity } from "./process-instance-values.js";

type Row = Readonly<Record<string, unknown>>;

/** What a store's row says of an instance. One that is ended or known has no time that says since when it is missing. */
export function heldKind(
  { isReleased, hasStoredEnd, unknownSinceEpochMs, lastReadAtEpochMs }:
    Readonly<{ isReleased: boolean; hasStoredEnd: boolean; unknownSinceEpochMs: number | null; lastReadAtEpochMs: number | null }>,
): InstanceEndReading {
  if (isReleased) return { kind: "released" };
  if (hasStoredEnd) return { kind: "ended" };
  return unknownSinceEpochMs === null ? { kind: "known" } : { kind: "unknown", unknownSinceEpochMs, lastReadAtEpochMs };
}

/** The instances of `rows`. One row that is damaged leaves out only its own, so that the others can still be released. */
export function readUnknownInstances(rows: readonly Readonly<{ processInstanceId: string; row: Row }>[]): Pick<UnknownInstancesReading, "instances" | "unreadable"> {
  const instances: UnknownInstanceReading[] = [];
  const unreadable: DiagnosedFailure[] = [];
  for (const { processInstanceId, row } of rows) {
    try {
      instances.push(readUnknownInstance(row));
    } catch (cause: unknown) {
      unreadable.push(new DiagnosedFailure(FailureDiagnosis.InstanceIdentityUnreadable, { processInstanceId, cause }));
    }
  }
  return { instances, unreadable };
}

function readUnknownInstance(row: Row): UnknownInstanceReading {
  return {
    instance: decodeStoredProcessInstanceIdentity(text(row.public_identity_json)),
    unknownSinceEpochMs: whole(row.unknown_since_epoch_ms), lastReadAtEpochMs: wholeOrNull(row.last_read_at_epoch_ms),
  };
}

export function readReleaseRow(row: Row): PublicInstanceRelease {
  return { ...readRelease(row), instances: whole(row.instances) };
}

export function readReleaseAudit(row: Row): InstanceReleaseAudit {
  return { ...readRelease(row), cause: decodeUnknownInstanceCause(row.cause, "the stored cause of a release") };
}

function readRelease(row: Row): Omit<PublicInstanceRelease, "instances"> {
  return {
    releaseId: text(row.release_id), actorId: text(row.actor_id), recordedAt: new Date(whole(row.recorded_at_epoch_ms)).toISOString(),
    temporalPutBack: row.temporal_put_back === true || row.temporal_put_back === 1,
  };
}

/** The times of an instance's release from the JSON list both stores tell them in, `null` where nobody released it. */
export function readReleasedAt(encoded: unknown): FoundProcessInstance["released"] {
  if (encoded === null) return null;
  const [recordedAt, lastReadAt] = parseStoredJson(text(encoded), "a stored release") as readonly unknown[];
  return { recordedAtEpochMs: whole(recordedAt), lastReadAtEpochMs: wholeOrNull(lastReadAt) };
}

export function wholeOrNull(value: unknown): number | null {
  return value === null ? null : whole(value);
}

/** PostgreSQL tells a bigint as text. */
export function whole(value: unknown): number {
  const number = typeof value === "string" ? Number(value) : value;
  if (typeof number !== "number" || !Number.isSafeInteger(number) || number < 0) throw new UndecodableValueError("a stored release has a value that is no whole number");
  return number;
}

function text(value: unknown): string {
  if (typeof value !== "string" || value.length === 0) throw new TypeError("a stored release has a value that is no text");
  return value;
}
