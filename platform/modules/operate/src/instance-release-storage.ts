import type { InstanceReleaseAudit, PublicInstanceRelease } from "@bpmn-lean/platform-contracts";
import { DamagedEntryKind, decodePublicInstanceRelease, decodeUnknownInstanceCause, DiagnosedFailure, FailureDiagnosis, parseStoredJson, UndecodableValueError } from "@bpmn-lean/platform-contracts";

import { ProcessInstanceStoredValueError } from "./contracts.js";
import type { FoundProcessInstance } from "./contracts.js";
import type { OperateProcessRegistration } from "./incident-contracts.js";
import type { InstanceEndReading, UnknownInstanceReading, UnknownInstancesReading } from "./instance-release.js";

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

/**
 * What a release takes over of an instance from the store's row. Its reader refuses an instance that the sums of its version hold by step
 * counts nobody can read: it could not be taken out of them, and they would count it twice for good. They hold none whose end is not stored,
 * so that takes two contradictions at once.
 */
export type HeldRegistration = Readonly<{ registration: OperateProcessRegistration; headRevision: number }>;

/** How an instance stands, and what a release takes over of one that is unknown. */
export type HeldInstance = Readonly<{ reading: InstanceEndReading; held: HeldRegistration | null }>;

/** One whose record is damaged is told as that, so that a release that names it can be refused with its name. What it became stays told where it is known. */
export function heldInstance(kind: () => InstanceEndReading, readHeld: () => HeldRegistration): HeldInstance {
  try {
    const reading = kind();
    return { reading, held: reading.kind === "unknown" ? readHeld() : null };
  } catch (cause: unknown) {
    if (!isDamage(cause)) throw cause;
    return { reading: { kind: "unreadable" }, held: null };
  }
}

/** The instances of a release that nothing refuses. */
export function unknownInstances(rows: Iterable<HeldInstance>): (HeldRegistration & Readonly<{ reading: Extract<InstanceEndReading, { kind: "unknown" }> }>)[] {
  return [...rows].map(({ reading, held }) => {
    if (reading.kind !== "unknown" || held === null) throw new Error("a release goes on with an instance that is not unknown");
    return { ...held, reading };
  });
}

function isDamage(cause: unknown): boolean {
  return cause instanceof ProcessInstanceStoredValueError || cause instanceof UndecodableValueError;
}

/**
 * The instances of `rows`, each judged by the decoder `readHeld` that a release reads it with. What a release could not read would keep all
 * that are named beside it from being released, so it leaves out only its own instance here.
 */
export function readUnknownInstances<Stored extends Row>(
  rows: readonly Readonly<{ processInstanceId: string; row: Stored }>[], readHeld: (row: Stored) => HeldRegistration,
): Pick<UnknownInstancesReading, "instances" | "unreadable"> {
  const instances: UnknownInstanceReading[] = [];
  const unreadable: DiagnosedFailure[] = [];
  for (const { processInstanceId, row } of rows) {
    try {
      instances.push({
        instance: readHeld(row).registration.instance,
        unknownSinceEpochMs: time(row.unknown_since_epoch_ms), lastReadAtEpochMs: row.last_read_at_epoch_ms === null ? null : time(row.last_read_at_epoch_ms),
      });
    } catch (cause: unknown) {
      if (!isDamage(cause)) throw cause;
      unreadable.push(new DiagnosedFailure(FailureDiagnosis.InstanceIdentityUnreadable, { processInstanceId, cause }));
    }
  }
  return { instances, unreadable };
}

/** The releases of `rows` as `read` gives them. A damaged one is left out and told, since a release that took place must not look as if it never had. */
export function readReleases<Stored extends Row>(rows: readonly Stored[], read: (row: Stored) => PublicInstanceRelease): Pick<UnknownInstancesReading, "releases" | "unreadableReleases"> {
  const releases: PublicInstanceRelease[] = [];
  const unreadableReleases: DiagnosedFailure[] = [];
  for (const row of rows) {
    try {
      releases.push(read(row));
    } catch (cause: unknown) {
      if (!(cause instanceof UndecodableValueError)) throw cause;
      const { release_id: releaseId } = row;
      unreadableReleases.push(new DiagnosedFailure(FailureDiagnosis.InstanceReleaseDamaged, {
        entry: { kind: DamagedEntryKind.InstanceRelease, ...(typeof releaseId === "string" ? { releaseId } : {}) }, cause,
      }));
    }
  }
  return { releases, unreadableReleases };
}

export function readReleaseRow(row: Row): PublicInstanceRelease {
  return decodePublicInstanceRelease({ ...readRelease(row), instances: whole(row.instances) }, "a stored release");
}

export function readReleaseAudit(row: Row): InstanceReleaseAudit {
  return { ...readRelease(row), cause: decodeUnknownInstanceCause(row.cause, "the stored cause of a release") };
}

function readRelease(row: Row): Omit<PublicInstanceRelease, "instances"> {
  return {
    releaseId: text(row.release_id), actorId: text(row.actor_id), recordedAt: new Date(time(row.recorded_at_epoch_ms)).toISOString(),
    temporalPutBack: row.temporal_put_back === true || row.temporal_put_back === 1,
  };
}

/** The times of an instance's release from the JSON list both stores tell them in, `null` where nobody released it. */
export function readReleasedAt(encoded: unknown): FoundProcessInstance["released"] {
  if (encoded === null) return null;
  const [recordedAt, lastReadAt] = parseStoredJson(text(encoded), "a stored release") as readonly unknown[];
  return { recordedAtEpochMs: time(recordedAt), lastReadAtEpochMs: lastReadAt === null ? null : time(lastReadAt) };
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

/** A time that an answer can tell, which ends with the year 9999. */
function time(value: unknown): number {
  const epochMs = whole(value);
  if (epochMs > Date.UTC(9999, 11, 31, 23, 59, 59, 999)) throw new UndecodableValueError("a stored release has a time that is no date");
  return epochMs;
}

function text(value: unknown): string {
  if (typeof value !== "string" || value.length === 0) throw new UndecodableValueError("a stored release has a value that is no text");
  return value;
}
