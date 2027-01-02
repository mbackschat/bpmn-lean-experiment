import { ArtifactPutStatus } from "@bpmn-lean/platform-artifact-store";
import { SqliteDefinitionScheduleRepository } from "@bpmn-lean/platform-definitions";
import type { DefinitionMetadata, DefinitionScheduleReference, DefinitionScheduleState } from "@bpmn-lean/platform-definitions";
import type { PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { registerScheduleCancellationContract } from "./support/definition-schedule-cancellation-contract.ts";
import { judgedIn } from "./support/judged-row.ts";
import { recoverScheduleThroughWorker } from "./support/definition-schedule-engine-change-contract.ts";
import type { EngineChangeScheduleStore } from "./support/definition-schedule-engine-change-contract.ts";

type Open = Parameters<typeof registerScheduleCancellationContract>[1];

const open = (recovery: (store: Omit<EngineChangeScheduleStore, "recover" | "close">) => EngineChangeScheduleStore["recover"]): Open =>
  async (metadata, bytes) => {
    const definition: DefinitionMetadata = { ...structuredClone(metadata), version: 1 };
    const schedules = new SqliteDefinitionScheduleRepository(":memory:");
    const store = {
      definition,
      definitions: {
        allocateNext: async () => { throw new Error("deployment is outside this fixture"); },
        listLatest: async () => [definition],
        decisionFiles: async () => [], decisionsElsewhere: async () => [], listVersions: async () => [definition],
        get: async () => structuredClone(definition),
      },
      artifacts: { put: async () => ({ status: ArtifactPutStatus.Stored }), get: async () => Uint8Array.from(bytes) },
      schedules,
    };
    return { ...store, recover: recovery(store), close: async () => schedules.close() };
  };

registerScheduleCancellationContract("the local platform", open(() => async (service) => {
  const failures: unknown[] = [];
  await service.reconcileAll({ reportFailure: (error) => failures.push(error) });
  return failures;
}));

registerScheduleCancellationContract("the shared worker over a local row", open(({ schedules, artifacts, definition }) =>
  async (_service, host, steps) => {
    const reference = { processId: definition.processId, version: definition.version, scheduleId: "s" };
    return await recoverScheduleThroughWorker(rowRuntime(schedules, reference), artifacts, host, reference, steps);
  }));

/** The PostgreSQL runtime of the worker's step: its queries about one schedule go to the local store, and the instance it confirms is kept here. */
function rowRuntime(schedules: EngineChangeScheduleStore["schedules"], reference: DefinitionScheduleReference): PostgresqlRuntime {
  const bytes = (value: string | null) => value === null ? null : Buffer.from(value, "utf8");
  const rows = (...found: PostgresqlRow[]) => ({ rowCount: found.length, rows: found });
  let confirmed: PostgresqlRow | undefined;
  const session = {
    query: async ({ text, values = [] }: { text: string; values?: readonly unknown[] }) => {
      if (/^\s*UPDATE bpmn_platform\.definition_schedules/u.test(text)) {
        const [state, cleanupComplete, cancellationOrigin, locator, refusalCode] =
          values as readonly [DefinitionScheduleState, boolean, "creatingHost" | "scheduled" | null, Buffer | null, string | null];
        const updated = await schedules.compareAndSet(await judgedIn(values[8] as DefinitionScheduleState, schedules.get(reference)),
          { state, cleanupComplete, cancellationOrigin, processLocator: locator?.toString("utf8") ?? null, refusalCode });
        return updated === null ? rows() : { rowCount: 1, rows: [] };
      }
      if (/^\s*INSERT INTO bpmn_platform\.confirmed_process_instances/u.test(text)) {
        const [process_instance_id, public_instance_json, work_locator, starter_kind, started_by] = values;
        confirmed ??= {
          process_instance_id, public_instance_json, work_locator, direct_intent_json: null, direct_start_command: null,
          state: "confirmed", operate_pending: true, work_pending: true, starter_kind, started_by,
        };
        return rows();
      }
      if (/bpmn_platform\.confirmed_process_instances/u.test(text)) return confirmed === undefined ? rows() : rows(confirmed);
      if (!/^\s*SELECT \* FROM bpmn_platform\.definition_schedules/u.test(text)) throw new Error(`unexpected query ${text}`);
      const record = await schedules.get(reference);
      if (record === null) return rows();
      const { source, startCapabilities, semanticProfile, processId, version } = record.definition;
      return rows({
        process_id: bytes(processId), version, schedule_id: bytes(record.reference.scheduleId),
        source_kind: source.kind, source_id: bytes(source.id), source_sha256: source.sha256, source_byte_length: source.byteLength,
        source_declared_encoding: bytes(source.declaredEncoding), source_decoded_as: source.decodedAs,
        source_overlay_id: null, source_overlay_sha256: null, semantic_profile: bytes(semanticProfile),
        start_capabilities_json: JSON.stringify(startCapabilities),
        timer_start_event_id: bytes(record.timerStart.startEventId), timer_duration_ms: record.timerStart.durationMs,
        due_at: record.dueAt, process_instance_id: bytes(record.identity.processInstanceId),
        host_schedule_id: bytes(record.identity.hostScheduleId), state: record.state, cleanup_complete: record.cleanupComplete,
        cancellation_origin: record.cancellationOrigin, process_locator: bytes(record.processLocator), refusal_code: record.refusalCode,
      });
    },
  };
  return { ...session, transaction: async (run: (own: typeof session) => Promise<unknown>) => await run(session) } as never;
}
