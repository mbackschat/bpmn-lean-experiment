import assert from "node:assert/strict";
import test from "node:test";

import {
  decodeProcessInstanceSearchPage,
  decodeProcessInstanceSearchRequest,
  matchProcessInstancesPath,
  processInstancesPath,
} from "@bpmn-lean/platform-contracts";
import type {
  DeployedDefinitionVersion,
  ProcessInstanceSearchPage,
  ProcessInstanceSearchRequest,
  PublicProcessInstanceIdentity,
} from "@bpmn-lean/platform-contracts";

const messageStart = {
  startEventId: "MessageStart_1",
  channel: {
    kind: "operationMessage",
    interfaceId: "OrderInterface",
    interfaceOperationId: "submitOrder",
    messageId: "OrderSubmitted",
  },
} as const;

const definition = {
  processId: "order/process alpha",
  version: 2,
  source: {
    kind: "bpmnSource",
    id: "message-start.bpmn",
    sha256: "e".repeat(64),
    byteLength: 2048,
    declaredEncoding: "UTF-8",
    decodedAs: "UTF-8",
  },
  semanticProfile: "cib-seven-2.2.0:message-start",
  startCapabilities: {
    messageStarts: [messageStart],
    timerStarts: [{ startEventId: "TimerStart_1", durationMs: 1000 }],
  },
  sourceOverlay: null,
} as const satisfies DeployedDefinitionVersion;

const instance = {
  processInstanceId: "process-instance/42",
  definition,
} as const satisfies PublicProcessInstanceIdentity;

test("decodes a closed page while preserving identity multiplicity and order", () => {
  const changedOperation = {
    ...instance,
    processInstanceId: "process-instance/41",
    definition: {
      ...definition,
      startCapabilities: {
        ...definition.startCapabilities,
        messageStarts: [{
          ...messageStart,
          channel: {
            ...messageStart.channel,
            interfaceOperationId: "cancelOrder",
          },
        }],
      },
    },
  } as const satisfies PublicProcessInstanceIdentity;
  const input = {
    instances: [instance, instance, changedOperation],
    takenUp: [changedOperation.processInstanceId],
    released: [{ processInstanceId: instance.processInstanceId, releasedAt: "2026-12-28T10:00:00.000Z", lastReadAt: null }], nextCursor: "v1.NDE",
  } as const satisfies ProcessInstanceSearchPage;

  const decoded = decodeProcessInstanceSearchPage(input);

  assert.deepEqual(decoded, input);
  assert.notStrictEqual(decoded, input);
  assert.notStrictEqual(decoded.instances, input.instances);
  assert.notStrictEqual(decoded.instances[0], input.instances[0]);
  assert.equal(decoded.instances.length, 3);
  assert.deepEqual(decoded.instances[2]?.definition.startCapabilities, input.instances[2].definition.startCapabilities);
});

test("a page counts the instances whose record is damaged only where there are any", () => {
  const page = { instances: [], takenUp: [], released: [], nextCursor: "v1.NDE" };
  assert.deepEqual(decodeProcessInstanceSearchPage({ ...page, unnamed: 2 }), { ...page, unnamed: 2 });
  for (const unnamed of [0, -1, 1.5, "1", null]) assert.throws(() => decodeProcessInstanceSearchPage({ ...page, unnamed }), /unnamed/u);
});

test("a page names business keys only for whom it has the member, each instance once", () => {
  const page = { instances: [instance], takenUp: [], released: [], nextCursor: null };
  const { processInstanceId } = instance;
  for (const businessKeys of [
    [],
    [{ processInstanceId, businessKey: "4711" }],
    [{ processInstanceId, called: { processId: "Items", businessKey: "4711-2" } }],
    [{ processInstanceId, businessKey: "4711", called: { processId: "Items", businessKey: "4711-2" } }],
  ]) {
    assert.deepEqual(decodeProcessInstanceSearchPage({ ...page, businessKeys }), { ...page, businessKeys });
  }
  assert.equal(Object.hasOwn(decodeProcessInstanceSearchPage(page), "businessKeys"), false);
  for (const businessKeys of [
    null,
    [{ processInstanceId }],
    [{ processInstanceId, businessKey: "" }],
    [{ processInstanceId: "another", businessKey: "4711" }],
    [{ processInstanceId, businessKey: "4711" }, { processInstanceId, businessKey: "4711" }],
    [{ processInstanceId, businessKey: "4711", called: { processId: "Items", businessKey: "4711-2", processInstanceId: "called" } }],
  ]) {
    assert.throws(() => decodeProcessInstanceSearchPage({ ...page, businessKeys }), TypeError, JSON.stringify(businessKeys));
  }
});

test("a page tells who started its instances only for whom it has the member, and a person, nobody and not known apart", () => {
  const other = { ...instance, processInstanceId: "process-instance/41" };
  const page = { instances: [instance, other], takenUp: [], released: [], nextCursor: null };
  const { processInstanceId } = instance;
  for (const startedBy of [
    [],
    [{ processInstanceId, person: "anna, clerk \u{1F680}" }],
    [{ processInstanceId: other.processInstanceId, person: null }, { processInstanceId, person: "anna" }],
  ]) {
    assert.deepEqual(decodeProcessInstanceSearchPage({ ...page, startedBy }), { ...page, startedBy });
  }
  assert.equal(Object.hasOwn(decodeProcessInstanceSearchPage(page), "startedBy"), false);
  for (const startedBy of [
    null,
    [{ processInstanceId }],
    [{ processInstanceId, person: "" }],
    [{ processInstanceId, person: undefined }],
    [{ processInstanceId: "another", person: "anna" }],
    [{ processInstanceId, person: "anna" }, { processInstanceId, person: null }],
    [{ processInstanceId, person: "anna", groups: [] }],
  ]) {
    assert.throws(() => decodeProcessInstanceSearchPage({ ...page, startedBy }), TypeError, JSON.stringify(startedBy));
  }
});

test("a filter for a business key travels exactly, and one longer than any key is refused in words", () => {
  for (const businessKey of ["4711", " A&B=ü/\u{1F680}? ", "x".repeat(1_024), "\u{1F680}".repeat(256)]) {
    const path = processInstancesPath({ businessKey });
    assert.deepEqual(matchProcessInstancesPath(path), { businessKey, limit: 50 });
  }
  const refused = { name: "TypeError", message: "A business key has 1 to 1024 bytes in UTF-8, so no process instance has this one." };
  for (const businessKey of ["", "x".repeat(1_025), `${"\u{1F680}".repeat(256)}x`, "\ud800", 4711]) {
    assert.throws(() => decodeProcessInstanceSearchRequest({ businessKey }), refused);
  }
  assert.throws(() => matchProcessInstancesPath("/api/v1/process-instances?businessKey=A&businessKey=B"), /repeats businessKey/u);
});

test("rejects private fields recursively instead of stripping them", () => {
  const privatePages = [
    { instances: [{ ...instance, workflowId: "private-workflow" }], takenUp: [], released: [], nextCursor: null },
    {
      instances: [{
        ...instance,
        definition: { ...definition, firstExecutionRunId: "private-run" },
      }],
      takenUp: [], released: [], nextCursor: null,
    },
    {
      instances: [{
        ...instance,
        definition: {
          ...definition,
          startCapabilities: {
            ...definition.startCapabilities,
            messageStarts: [{
              ...messageStart,
              channel: { ...messageStart.channel, taskQueue: "private" },
            }],
          },
        },
      }],
      takenUp: [], released: [], nextCursor: null,
    },
    { instances: [instance], takenUp: [], released: [], nextCursor: null, ordinal: 42 },
  ];

  for (const privatePage of privatePages) {
    assert.throws(
      () => decodeProcessInstanceSearchPage(privatePage),
      /must contain exactly its public fields/u,
    );
  }
});

test("rejects missing, malformed, unsafe, and unknown page fields", () => {
  const malformedPages = [
    { value: { takenUp: [], released: [], nextCursor: null }, message: /search page must contain exactly/u },
    { value: { instances: {}, takenUp: [], released: [], nextCursor: null }, message: /instances must be an array/u },
    ...[["another"], [instance.processInstanceId, instance.processInstanceId], [1], {}, null].map((takenUp) =>
      ({ value: { instances: [instance], takenUp, released: [], nextCursor: null }, message: /takenUp must name instances of the page, each once/u })),
    ...[["another"], [instance.processInstanceId, instance.processInstanceId]].map((ids) => ({
      value: { instances: [instance], takenUp: [], released: ids.map((processInstanceId) => ({ processInstanceId, releasedAt: "2026-12-28T10:00:00.000Z", lastReadAt: null })), nextCursor: null },
      message: /released must name instances of the page, each once/u,
    })),
    {
      value: { instances: [instance], takenUp: [], released: [{ processInstanceId: instance.processInstanceId, releasedAt: "2026-12-28T10:00:00.000Z", lastReadAt: null, actorId: "operator" }], nextCursor: null },
      message: /released\[0\] must contain exactly/u,
    },
    {
      value: { instances: [instance], takenUp: [], released: [], nextCursor: "ordinal:42" },
      message: /nextCursor must be an opaque versioned cursor/u,
    },
    {
      value: { instances: [instance], takenUp: [], released: [], nextCursor: "v1.padding=" },
      message: /nextCursor must be an opaque versioned cursor/u,
    },
    {
      value: { instances: new Array<unknown>(1), takenUp: [], released: [], nextCursor: null },
      message: /instances\[0\] must be an object/u,
    },
  ];

  for (const { value, message } of malformedPages) {
    assert.throws(() => decodeProcessInstanceSearchPage(value), message);
  }
});

test("decodes only the exact optional search filters", () => {
  const request = {
    processInstanceId: "process-instance/42",
    processId: "order/process alpha",
    version: 2,
    sourceSha256: "e".repeat(64),
    cursor: "v1.NDE",
    limit: 100,
  } as const satisfies ProcessInstanceSearchRequest;

  assert.deepEqual(decodeProcessInstanceSearchRequest(request), request);
  assert.deepEqual(decodeProcessInstanceSearchRequest({}), {});
  assert.throws(
    () => decodeProcessInstanceSearchRequest({ ...request, status: "running" }),
    /search request contains an unknown field/u,
  );
  assert.throws(
    () => decodeProcessInstanceSearchRequest({ ...request, processId: "" }),
    /processId must not be empty/u,
  );
  assert.throws(
    () => decodeProcessInstanceSearchRequest({ ...request, version: 0 }),
    /version must be a positive safe integer/u,
  );
  assert.throws(
    () => decodeProcessInstanceSearchRequest({ ...request, sourceSha256: "E".repeat(64) }),
    /sourceSha256 must be a lowercase SHA-256 digest/u,
  );
  assert.throws(
    () => decodeProcessInstanceSearchRequest({ ...request, limit: 101 }),
    /limit must be an integer from 1 through 100/u,
  );
});

test("builds and matches the strict global search route", () => {
  const request = {
    processInstanceId: "process-instance/42",
    processId: "order/process alpha",
    version: 2,
    sourceSha256: "e".repeat(64),
    cursor: "v1.NDE",
    limit: 25,
  } as const satisfies ProcessInstanceSearchRequest;
  const path = processInstancesPath(request);

  assert.equal(
    path,
    `/api/v1/process-instances?processInstanceId=process-instance%2F42&processId=order%2Fprocess%20alpha&version=2&sourceSha256=${"e".repeat(64)}&cursor=v1.NDE&limit=25`,
  );
  assert.deepEqual(matchProcessInstancesPath(path), request);
  assert.equal(processInstancesPath(), "/api/v1/process-instances");
  assert.deepEqual(matchProcessInstancesPath("/api/v1/process-instances"), {
    limit: 50,
  });
  assert.equal(matchProcessInstancesPath("/api/v1/process-instances/"), null);
  assert.equal(matchProcessInstancesPath("/api/v1/definitions"), null);
});

test("rejects duplicate, unknown, malformed, and noncanonical query values", () => {
  const malformed = [
    "/api/v1/process-instances?processId=orders&processId=returns",
    "/api/v1/process-instances?processId=orders&process%49d=returns",
    "/api/v1/process-instances?status=running",
    "/api/v1/process-instances?processId=%E0%A4%A",
    "/api/v1/process-instances?version=02",
    "/api/v1/process-instances?version=9007199254740992",
    "/api/v1/process-instances?sourceSha256=ABC123",
    "/api/v1/process-instances?cursor=v1.padding%3D",
    "/api/v1/process-instances?limit=0",
    "/api/v1/process-instances?limit=101",
    "/api/v1/process-instances?",
  ];

  for (const path of malformed) {
    assert.throws(() => matchProcessInstancesPath(path), TypeError);
  }
});
