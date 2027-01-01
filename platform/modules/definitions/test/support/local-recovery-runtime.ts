/** The recovery worker's steps over the local rows, so that they run in process: the queries each issues, answered by a store. */
import type { PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import {
  PostgresqlDefinitionsRecoveryIntermediateResult,
  PostgresqlDefinitionsRecoveryStepKind,
} from "@bpmn-lean/platform-definitions";
import type {
  ConfirmedProcessInstanceRecord,
  ConfirmedProcessInstanceRepository,
  MessageStartPublicationRepository,
  MessageStartPublicationState,
  PostgresqlDirectStartRecoveryStep,
} from "@bpmn-lean/platform-definitions";

import { judgedIn } from "./judged-row.ts";

/** The PostgreSQL runtime of the worker's step, answering its queries about one publication from the local store. */
export function rowRuntime(publications: MessageStartPublicationRepository, publicationId: string): PostgresqlRuntime {
  const bytes = (value: string) => Buffer.from(value, "utf8");
  const rows = (...found: PostgresqlRow[]) => ({ rowCount: found.length, rows: found });
  let confirmed: PostgresqlRow | null = null;
  const session = {
    query: async ({ text, values = [] }: { text: string; values?: readonly unknown[] }) => {
      if (/^\s*INSERT INTO bpmn_platform\.confirmed_process_instances/u.test(text)) {
        confirmed ??= {
          process_instance_id: values[0], public_instance_json: values[1], work_locator: values[2], direct_intent_json: null,
          direct_start_command: null, state: "confirmed", operate_pending: true, work_pending: true, starter_kind: values[3], started_by: values[4],
        };
        return rows();
      }
      if (/FROM bpmn_platform\.confirmed_process_instances/u.test(text)) return confirmed === null ? rows() : rows(confirmed);
      if (/SET confirmation_stored = true/u.test(text)) return rows();
      if (/^\s*UPDATE bpmn_platform\.message_start_publications/u.test(text)) {
        const [next, , expected] = values as readonly [MessageStartPublicationState, unknown, MessageStartPublicationState];
        const judged = await judgedIn(expected, publications.get(publicationId));
        const { startedBy: _starter, state: _state, ...nobodyKnown } = judged;
        const updated = values[3] === true ? await publications.takeOver(judged, nobodyKnown) : await publications.compareAndSet(judged, next);
        return updated === null ? rows() : { rowCount: 1, rows: [] };
      }
      if (!/^\s*SELECT \* FROM bpmn_platform\.message_start_publications/u.test(text)) throw new Error(`unexpected query ${text}`);
      const record = await publications.get(publicationId);
      if (record === null) return rows();
      const { source, startCapabilities, semanticProfile, processId, version } = record.definition;
      const { startEventId, channel } = record.messageStart;
      return rows({
        publication_id: bytes(record.publicationId), process_id: bytes(processId), version,
        source_kind: source.kind, source_id: bytes(source.id), source_sha256: source.sha256, source_byte_length: source.byteLength,
        source_declared_encoding: source.declaredEncoding === null ? null : bytes(source.declaredEncoding), source_decoded_as: source.decodedAs, source_overlay_id: null, source_overlay_sha256: null,
        semantic_profile: bytes(semanticProfile), start_capabilities_json: JSON.stringify(startCapabilities),
        message_start_event_id: bytes(startEventId), message_interface_id: channel.kind === "operationMessage" ? bytes(channel.interfaceId) : null,
        message_interface_operation_id: channel.kind === "operationMessage" ? bytes(channel.interfaceOperationId) : null, message_id: bytes(channel.messageId),
        process_instance_id: bytes(record.identity.processInstanceId), command_id: bytes(record.identity.commandId),
        workflow_id: bytes(record.identity.workflowId), intent_protocol: bytes(record.intent.protocol),
        intent_sha256: record.intent.intentSha256, state: record.state,
        business_key: record.businessKey === undefined ? null : bytes(record.businessKey), started_by: record.startedBy === undefined ? null : bytes(record.startedBy),
      });
    },
  };
  return { ...session, transaction: async (run: (own: typeof session) => Promise<unknown>) => await run(session) } as never;
}

/**
 * The recovery worker's reads and fenced compare-and-set over local rows: the SELECT the step reads a row with
 * and the UPDATE its transition applies, as `applyConfirmedRecoveryState` issues them.
 */
export function recoveryRuntime(repository: ConfirmedProcessInstanceRepository): PostgresqlRuntime {
  const decoder = new TextDecoder();
  return {
    query: async ({ text, values }: { text: string; values: readonly unknown[] }) => {
      if (/^\s*SELECT \* FROM bpmn_platform\.confirmed_process_instances/u.test(text)) {
        const record = await repository.get(decoder.decode(values[0] as Uint8Array));
        return record === null ? { rowCount: 0, rows: [] } : { rowCount: 1, rows: [{
          process_instance_id: Buffer.from(record.instance.processInstanceId),
          public_instance_json: JSON.stringify(record.instance),
          work_locator: Buffer.from(record.locator),
          direct_intent_json: JSON.stringify(record.intent),
          direct_start_command: record.startCommandBytes === null ? null : Buffer.from(record.startCommandBytes),
          state: record.state,
          operate_pending: record.operatePending,
          work_pending: record.workPending,
          starter_kind: record.starter === undefined ? null : record.starter.person === null ? "nobody" : "person",
          started_by: record.starter === undefined || record.starter.person === null ? null : Buffer.from(record.starter.person),
        }] };
      }
      if (/^\s*UPDATE bpmn_platform\.confirmed_process_instances/u.test(text)) {
        const judged = await judgedIn(values[2] as ConfirmedProcessInstanceRecord["state"], repository.get(decoder.decode(values[1] as Uint8Array)));
        const { starter: _starter, ...nobodyKnown } = judged;
        const updated = values[3] === true
          ? await repository.takeOver(judged, nobodyKnown)
          : await repository.compareAndSetState(judged, values[0] as ConfirmedProcessInstanceRecord["state"]);
        return { rowCount: updated === null ? 0 : 1, rows: [] };
      }
      throw new Error(`the witness runtime does not answer ${text}`);
    },
  } as never;
}

/** One recovery-worker pass over the direct start `processInstanceId`, which must end in `expected`. */
export async function runRecoveryStep(
  step: PostgresqlDirectStartRecoveryStep,
  repository: ConfirmedProcessInstanceRepository,
  processInstanceId: string,
  expected: PostgresqlDefinitionsRecoveryStepKind = PostgresqlDefinitionsRecoveryStepKind.Complete,
): Promise<void> {
  await workerPass(step, recoveryRuntime(repository), processInstanceId, expected);
}

/**
 * One recovery-worker pass over the row `id`, its intermediates applied while owned as `handleDefinitionsRecoveryStep`
 * does; the pass must end in `expected`, and what it has to write is applied.
 */
export async function workerPass(
  step: Pick<PostgresqlDirectStartRecoveryStep, "prepare">,
  session: PostgresqlRuntime,
  id: string,
  expected: PostgresqlDefinitionsRecoveryStepKind,
): Promise<void> {
  let result = await step.prepare(new TextEncoder().encode(JSON.stringify([id])));
  while (result.kind === PostgresqlDefinitionsRecoveryStepKind.Intermediate) {
    if (await result.applyWhileOwned(session) !== PostgresqlDefinitionsRecoveryIntermediateResult.Applied) return;
    result = await result.continue();
  }
  if (result.kind !== expected) {
    throw new Error(`the recovery step answered ${result.kind}`);
  }
  if ("apply" in result) await result.apply(session);
}
