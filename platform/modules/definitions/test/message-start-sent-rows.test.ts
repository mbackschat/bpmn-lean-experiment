import { ArtifactPutStatus } from "@bpmn-lean/platform-artifact-store";
import { SqliteMessageStartPublicationRepository } from "@bpmn-lean/platform-definitions";
import type { DefinitionMetadata } from "@bpmn-lean/platform-definitions";

import { rowRuntime } from "./support/local-recovery-runtime.ts";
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
    allocateNext: async () => ({ ...definition, version: definition.version + 1 }),
    listLatest: async () => [definition],
    decisionFiles: async () => [], decisionsElsewhere: async () => [], listVersions: async () => [definition],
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
