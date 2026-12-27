import { ArtifactPutStatus } from "@bpmn-lean/platform-artifact-store";
import type { PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { SqliteMessageStartPublicationRepository } from "@bpmn-lean/platform-definitions";
import type { DefinitionMetadata, MessageStartPublicationState } from "@bpmn-lean/platform-definitions";

import { recoverThroughWorker, registerMessageStartSentRowsContract } from "./support/message-start-sent-rows-contract.ts";
import type { MessageStartRowStore } from "./support/message-start-sent-rows-contract.ts";

const definition: DefinitionMetadata = {
  processId: "Process_Message",
  version: 1,
  source: { kind: "bpmnSource", id: "message-source", sha256: "a".repeat(64), byteLength: 22, declaredEncoding: null, decodedAs: "UTF-8" },
  semanticProfile: "message-start-profile",
  startCapabilities: {
    messageStarts: [{
      startEventId: "MessageStart",
      channel: { kind: "operationMessage", interfaceId: "Orders", interfaceOperationId: "SubmitOrder", messageId: "OrderSubmitted" },
    }],
    timerStarts: [],
  },
  sourceOverlay: null,
};

const store = (
  publications: SqliteMessageStartPublicationRepository,
  recover: MessageStartRowStore["recover"],
): MessageStartRowStore => ({
  definition,
  definitions: {
    allocateNext: async () => definition,
    listLatest: async () => [definition],
    listVersions: async () => [definition],
    get: async () => structuredClone(definition),
  },
  artifacts: { put: async () => ({ status: ArtifactPutStatus.Stored }), get: async () => new Uint8Array(definition.source.byteLength) },
  publications,
  recover,
  close: async () => publications.close(),
});

registerMessageStartSentRowsContract("the local platform", async () =>
  store(new SqliteMessageStartPublicationRepository(":memory:"),
    async (publicationId, _reader, service) => await service.reconcilePublication(publicationId)));

registerMessageStartSentRowsContract("the shared worker over a local row", async () => {
  const publications = new SqliteMessageStartPublicationRepository(":memory:");
  const local = store(publications, async (publicationId, reader) =>
    await recoverThroughWorker(rowRuntime(publications, publicationId), local.artifacts, publicationId, reader));
  return local;
});

/** The PostgreSQL runtime of the worker's step, answering its queries about one publication from the local store. */
function rowRuntime(publications: SqliteMessageStartPublicationRepository, publicationId: string): PostgresqlRuntime {
  const bytes = (value: string) => Buffer.from(value, "utf8");
  const rows = (...found: PostgresqlRow[]) => ({ rowCount: found.length, rows: found });
  let confirmed: PostgresqlRow | null = null;
  const session = {
    query: async ({ text, values = [] }: { text: string; values?: readonly unknown[] }) => {
      if (/^\s*INSERT INTO bpmn_platform\.confirmed_process_instances/u.test(text)) {
        confirmed ??= {
          process_instance_id: values[0], public_instance_json: values[1], work_locator: values[2], direct_intent_json: null,
          direct_start_command: null, state: "confirmed", operate_pending: true, work_pending: true,
        };
        return rows();
      }
      if (/FROM bpmn_platform\.confirmed_process_instances/u.test(text)) return confirmed === null ? rows() : rows(confirmed);
      if (/^\s*UPDATE bpmn_platform\.message_start_publications/u.test(text)) {
        const [next, , expected] = values as readonly [MessageStartPublicationState, unknown, MessageStartPublicationState];
        return await publications.compareAndSet(publicationId, expected, next) === null ? rows() : { rowCount: 1, rows: [] };
      }
      if (!/^\s*SELECT \* FROM bpmn_platform\.message_start_publications/u.test(text)) throw new Error(`unexpected query ${text}`);
      const record = await publications.get(publicationId);
      if (record === null) return rows();
      const { source, startCapabilities, semanticProfile, processId, version } = record.definition;
      const { startEventId, channel } = record.messageStart;
      return rows({
        publication_id: bytes(record.publicationId), process_id: bytes(processId), version,
        source_kind: source.kind, source_id: bytes(source.id), source_sha256: source.sha256, source_byte_length: source.byteLength,
        source_declared_encoding: null, source_decoded_as: source.decodedAs, source_overlay_id: null, source_overlay_sha256: null,
        semantic_profile: bytes(semanticProfile), start_capabilities_json: JSON.stringify(startCapabilities),
        message_start_event_id: bytes(startEventId), message_interface_id: bytes(channel.interfaceId),
        message_interface_operation_id: bytes(channel.interfaceOperationId), message_id: bytes(channel.messageId),
        process_instance_id: bytes(record.identity.processInstanceId), command_id: bytes(record.identity.commandId),
        workflow_id: bytes(record.identity.workflowId), intent_protocol: bytes(record.intent.protocol),
        intent_sha256: record.intent.intentSha256, state: record.state,
      });
    },
  };
  return { ...session, transaction: async (run: (own: typeof session) => Promise<unknown>) => await run(session) } as never;
}
