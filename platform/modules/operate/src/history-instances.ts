import { FailureDiagnosis, UndecodableValueError, parseStoredJson } from "@bpmn-lean/platform-contracts";
import type { DiagnosedFailure, PublicHistoryInstances, PublicProcessInstanceIdentity } from "@bpmn-lean/platform-contracts";

import { decodeStoredProcessInstanceIdentity, leftOutInstance, nobodyHeldBack, requireNotHeldBack } from "./process-instance-values.js";

/** How many instances the store counted, the ones it names of them, and one failure for each that would stand among these and cannot be read. */
export type HistoryInstancesReading = Readonly<{ count: number; first: readonly PublicProcessInstanceIdentity[]; damaged?: readonly DiagnosedFailure[] }>;

/** One instance by the store's own key, with the stored identity, or nothing where the record is missing. */
export type HistoryInstanceRow = Readonly<{ processInstanceId: string; identityJson: unknown }>;

/** The first of `count` instances. A record that cannot be read leaves out only its own instance. */
export function readHistoryInstances(count: number, rows: readonly HistoryInstanceRow[], heldBack = nobodyHeldBack): HistoryInstancesReading {
  const first: PublicProcessInstanceIdentity[] = [];
  const damaged: DiagnosedFailure[] = [];
  for (const { processInstanceId, identityJson } of rows) {
    try {
      requireNotHeldBack(heldBack, processInstanceId);
      if (typeof identityJson !== "string") throw new UndecodableValueError("an instance has no stored identity");
      const instance = decodeStoredProcessInstanceIdentity(identityJson);
      if (instance.processInstanceId !== processInstanceId) throw new UndecodableValueError("the stored identity is that of another instance");
      first.push(instance);
    } catch (cause: unknown) {
      damaged.push(leftOutInstance(FailureDiagnosis.InstanceRecordDamaged, processInstanceId, cause));
    }
  }
  return { count, first, ...damaged.length === 0 ? {} : { damaged } };
}

/** What a page is told of `reading`, whose damaged instances are only counted there and are each told to `reportDamaged`. */
export function publicHistoryInstances({ count, first, damaged = [] }: HistoryInstancesReading, reportDamaged: (failure: DiagnosedFailure) => void): PublicHistoryInstances {
  for (const failure of damaged) reportDamaged(failure);
  return { count, first, ...damaged.length === 0 ? {} : { unnamed: damaged.length } };
}

/** One element of the array that `readNamedInstances` takes, over the row `listed` that names an instance and its record `process`. */
export function namedInstanceSql(listed: string, process: string): string {
  return `jsonb_build_object('process_instance_id', encode(${listed}.process_instance_id, 'hex'), 'public_identity_json', ${process}.public_identity_json)::text`;
}

export function readNamedInstances(encoded: unknown): readonly HistoryInstanceRow[] {
  if (!Array.isArray(encoded)) throw new TypeError("a list of instances is no list");
  return encoded.map((one: unknown) => {
    const { process_instance_id: key, public_identity_json: identityJson } = parseStoredJson(one, "a listed instance") as Readonly<Record<string, unknown>>;
    return { processInstanceId: Buffer.from(String(key), "hex").toString("utf8"), identityJson };
  });
}
