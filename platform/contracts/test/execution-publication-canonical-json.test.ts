import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import test from "node:test";

import { serializeExecutionPublicationExport } from "@bpmn-lean/platform-contracts";

import {
  completedState,
  executionPublicationExport,
  instanceFailure,
  publicationIdentity,
} from "./execution-publication-fixture.ts";

test("emits fixed canonical bytes and SHA without whitespace or a trailing newline", () => {
  const bytes = serializeExecutionPublicationExport(
    executionPublicationExport(),
    publicationIdentity,
  );
  const text = new TextDecoder().decode(bytes);
  const fixedByteOracle = String.raw`{"batches":[{"commandId":"start-publication","fromRevision":0,"throughRevision":3,"transitions":[{"element":"StartEvent_1","revision":1,"role":{"input":"start","kind":"input"},"sourceType":"startEvent"},{"element":"UserTask_Review","revision":2,"role":{"flow":"Flow_Start","kind":"arrive"},"sourceType":"userTask"},{"element":null,"revision":3,"role":{"kind":"idle"},"sourceType":null}]}],"current":{"revision":3,"state":{"instanceId":"process-instance-1","kind":"state","logicalTimeMs":0,"openWaits":[{"definition":null,"detail":{"assignee":null,"candidateGroups":["reviewers"],"candidateUsers":[],"dueDate":null,"followUpDate":null,"formFields":[],"formKey":null,"inputs":[],"kind":"userTask","name":"Review","priority":null},"id":{"activation":1,"elementId":"UserTask_Review","processInstanceId":"process-instance-1"},"input":"command"}],"scopes":[],"status":"running","variables":[{"name":"alpha","value":{"kind":"boolean","value":true}},{"name":"control\u0001","value":{"kind":"string","value":"line\n\"🚀\\"}}]}},"definition":{"profile":"cib-seven-2.2.0:publication-test","ref":{"definitionKey":"PublicationProcess","sha256":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa","version":7},"sourceOverlay":null},"format":"bpmn-lean.execution-publication","gaps":[],"headRevision":3,"processInstanceId":"process-instance-1"}`;
  assert.equal(text, fixedByteOracle);
  assert.equal(
    createHash("sha256").update(bytes).digest("hex"),
    "cda4f161536e1810f101fae2a5d6209444251dfb91a8949960331d6d9154055f",
  );
});

test("refuses to emit bytes for another identity or a retired format", () => {
  const publication = executionPublicationExport();
  const other = { ...publicationIdentity, processInstanceId: "other-instance" };
  assert.throws(() => serializeExecutionPublicationExport(publication, other), /Process-instance identity/u);
  assert.throws(
    () => serializeExecutionPublicationExport({ ...publication, format: "bpmn-lean.execution-publication.v1" }, publicationIdentity),
    /unknown format/u,
  );
});

test("preserves the exact failure bytes of a failed state", () => {
  const publication = {
    ...executionPublicationExport(),
    current: { revision: 3, state: { ...completedState, status: "failed", failure: instanceFailure } },
  };
  const bytes = serializeExecutionPublicationExport(publication, publicationIdentity);
  const exactFailure = '"failure":{"code":"serviceFailure","message":"","occurrence":{"activation":1,"elementId":"ServiceTask_Charge","processInstanceId":"process-instance-1"},"related":[]}';
  assert.ok(new TextDecoder().decode(bytes).includes(exactFailure));
});
