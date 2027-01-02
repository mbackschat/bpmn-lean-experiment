import assert from "node:assert/strict";
import { test } from "node:test";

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

test("the shared worker stores who sent a Message start with its instance, and that it is not known where the row does not tell", async () => {
  for (const [startedBy, stored] of [["anna", ["person", "anna"]], [undefined, [null, null]]] as const) {
    const publications = new SqliteMessageStartPublicationRepository(":memory:");
    try {
      const local = store(publications, async () => undefined);
      const { record } = await publications.reserve({
        publicationId: "one", definition, messageStart: definition.startCapabilities.messageStarts[0]!, ...(startedBy === undefined ? {} : { startedBy }),
        identity: { processInstanceId: "instance:one", commandId: "command:one", workflowId: "workflow:one" }, intent: { protocol: "message-start-v1", intentSha256: "1".repeat(64) },
      });
      await publications.compareAndSet(record, "starting");
      const runtime = rowRuntime(publications, "one");
      await recoverThroughWorker(runtime, local.artifacts, "one", {
        definitions: local.definitions,
        host: { prepare: async () => assert.fail("prepares nothing"), ready: async () => assert.fail("sends nothing"), describe: async () => ({ status: "matching" }) },
        identities: { processInstanceId: (id) => `instance:${id}`, commandId: (id) => `command:${id}`, workflowId: () => "workflow:one" },
      });
      const { rows: [row] } = await runtime.query({ text: "SELECT * FROM bpmn_platform.confirmed_process_instances" });
      assert.deepEqual([row?.starter_kind, row?.started_by === null ? null : String(row?.started_by)], stored);
    } finally {
      publications.close();
    }
  }
});
