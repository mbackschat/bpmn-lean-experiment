import { Buffer } from "node:buffer";

import { FailureDiagnosis, decodeProcessStop, decodePublicProcessInstanceIdentity, maximumNamedStoppedInstances, parseStoredJson } from "@bpmn-lean/platform-contracts";
import type { DiagnosedFailure, PublicStoppedInstance } from "@bpmn-lean/platform-contracts";

import { time } from "./instance-release-storage.js";
import { leftOutInstance, nobodyHeldBack, requireNotHeldBack } from "./process-instance-values.js";
import type { StoppedInstancesReading } from "./stopped-instances-http-routes.js";

/** One stopped instance as either database gives it. */
export type StoppedInstanceRow = Readonly<{ processInstanceId: string; identityJson: unknown; stopped: unknown; stopReason: unknown; noticedAtEpochMs: unknown }>;

/** Where an answer ended: the instance named last, by when its stop was noticed and then by its identity. */
export type StoppedInstancesPosition = Readonly<{ noticedAtEpochMs: number; processInstanceId: string }>;

/** A cursor that no answer of the stopped instances gave. */
export class StoppedInstancesCursorError extends TypeError {
  constructor(options?: ErrorOptions) {
    super("the cursor names no position among the stopped instances", options);
    this.name = "StoppedInstancesCursorError";
  }
}

export function stoppedInstancesPosition(cursor: string): StoppedInstancesPosition {
  let value: unknown;
  try {
    value = JSON.parse(new TextDecoder("utf-8", { fatal: true }).decode(Buffer.from(cursor.slice("v1.".length), "base64url")));
  } catch (error: unknown) {
    throw new StoppedInstancesCursorError({ cause: error });
  }
  if (!Array.isArray(value) || value.length !== 2) throw new StoppedInstancesCursorError();
  const [noticedAtEpochMs, processInstanceId] = value as readonly unknown[];
  if (typeof noticedAtEpochMs !== "number" || !Number.isSafeInteger(noticedAtEpochMs) || noticedAtEpochMs < 0
    || typeof processInstanceId !== "string" || processInstanceId.length === 0 || !processInstanceId.isWellFormed()) throw new StoppedInstancesCursorError();
  const position = { noticedAtEpochMs, processInstanceId };
  if (cursorOf(position) !== cursor) throw new StoppedInstancesCursorError();
  return position;
}

function cursorOf({ noticedAtEpochMs, processInstanceId }: StoppedInstancesPosition): string {
  return `v1.${Buffer.from(JSON.stringify([noticedAtEpochMs, processInstanceId])).toString("base64url")}`;
}

/** The answer of `count` stopped instances and `rows`, which holds one more than an answer names where there is one. A row that cannot be read leaves out only its own. */
export function stoppedInstancesPage(count: number, rows: readonly StoppedInstanceRow[], heldBack = nobodyHeldBack): StoppedInstancesReading {
  const page = rows.slice(0, maximumNamedStoppedInstances);
  const last = page.map(placeOf).findLast((place) => place !== null) ?? null;
  const named: PublicStoppedInstance[] = [];
  const damaged: DiagnosedFailure[] = [];
  for (const row of page) {
    try {
      requireNotHeldBack(heldBack, row.processInstanceId);
      named.push(storedStoppedInstance(row));
    } catch (cause: unknown) {
      damaged.push(leftOutInstance(FailureDiagnosis.InstanceRecordDamaged, row.processInstanceId, cause));
    }
  }
  return { count, named, ...damaged.length === 0 ? {} : { damaged }, nextCursor: last === null || rows.length === page.length ? null : cursorOf(last) };
}

/** Where the next answer can go on behind `row`, `null` where its stored time is none; the next answer then counts that row again. */
function placeOf({ noticedAtEpochMs, processInstanceId }: StoppedInstanceRow): StoppedInstancesPosition | null {
  const epochMs = Number(noticedAtEpochMs);
  return Number.isSafeInteger(epochMs) && epochMs >= 0 && processInstanceId.length > 0 ? { noticedAtEpochMs: epochMs, processInstanceId } : null;
}

function storedStoppedInstance({ identityJson, stopped, stopReason, noticedAtEpochMs }: StoppedInstanceRow): PublicStoppedInstance {
  const how = decodeProcessStop(stopped, stopReason ?? undefined, "stored stopped instance");
  return {
    instance: decodePublicProcessInstanceIdentity(parseStoredJson(identityJson, "stored stopped instance"), "stored stopped instance.instance"),
    stopped: how.stopped, stopReason: how.stopReason ?? null, noticedAt: new Date(time(noticedAtEpochMs)).toISOString(),
  };
}
