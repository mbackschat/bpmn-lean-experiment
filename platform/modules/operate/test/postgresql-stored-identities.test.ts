import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeOperateRecoveryCandidateKey, PostgresqlProcessInstanceRepository } from "@bpmn-lean/platform-operate";

const definition = {
  processId: "\uFEFFProcess",
  version: 1,
  source: {
    kind: "bpmnSource", id: "source", sha256: "a".repeat(64), byteLength: 22, declaredEncoding: null, decodedAs: "UTF-8",
  },
  semanticProfile: "profile",
  startCapabilities: { messageStarts: [], timerStarts: [] },
  sourceOverlay: null,
} as const;

for (const [place, id] of [["first", "\uFEFFx"], ["in the middle", "x\uFEFFy"], ["alone", "\uFEFF"]] as const) {
  test(`a registered instance whose identity has U+FEFF ${place} is read under that identity`, async () => {
    const rows = [{
      ordinal: "1", process_instance_id: Buffer.from(id), process_id: Buffer.from(definition.processId), definition_version: "1",
      source_sha256: definition.source.sha256, public_identity_json: JSON.stringify({ processInstanceId: id, definition }),
      process_locator: Buffer.from("locator"), observation: "active", population_ordinal: "1",
    }];
    const repository = new PostgresqlProcessInstanceRepository({ query: async () => ({ rowCount: 1, rows }) } as never);
    assert.equal((await repository.getRegistration(id))?.instance.processInstanceId, id);
    assert.equal(decodeOperateRecoveryCandidateKey(Buffer.from(id)), id);
  });
}
