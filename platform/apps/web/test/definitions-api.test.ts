import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { test } from "node:test";

import {
  ProcessInstanceStartStatus,
  PublicApiErrorCode,
} from "@bpmn-lean/platform-contracts";

import {
  DefinitionApiClient,
  DefinitionApiError,
  DefinitionProtocolError,
} from "../src/definitions-api.ts";

const encoder = new TextEncoder();

function sha256(bytes: Uint8Array): string {
  return createHash("sha256").update(bytes).digest("hex");
}

function deployedResult(bytes: Uint8Array) {
  return {
    status: "deployed",
    definition: {
      processId: "Process_Upload",
      version: 2,
      source: {
        kind: "bpmnSource",
        id: "upload & review.bpmn",
        sha256: sha256(bytes),
        byteLength: bytes.byteLength,
        declaredEncoding: null,
        decodedAs: "UTF-8",
      },
      semanticProfile: "profile/portable",
      sourceOverlay: null,
      startCapabilities: {
        messageStarts: [],
        timerStarts: [{ startEventId: "TimerStart_PT1S", durationMs: 1_000 }],
      },
    },
    notices: [{ code: "reader.dataArrowIgnored", element: "Task_Review", detail: "DataObjectReference_1" }],
    historyDays: { kind: "none" },
    timerStart: null,
  } as const;
}

function jsonResponse(status: number, value: unknown): Response {
  return new Response(JSON.stringify(value), {
    status,
    headers: { "content-type": "application/json; charset=utf-8" },
  });
}

test("encodes deployment metadata and snapshots exact bytes before fetch can yield", async () => {
  const original = encoder.encode("<definitions id=\"original\"/>");
  const expectedBytes = original.slice();
  const release = Promise.withResolvers<void>();
  let capturedUrl: string | undefined;
  let capturedInit: RequestInit | undefined;
  const fetcher: typeof fetch = async (input, init) => {
    capturedUrl = String(input);
    capturedInit = init;
    await release.promise;
    return jsonResponse(201, deployedResult(expectedBytes));
  };
  const client = new DefinitionApiClient("https://platform.test/base/", fetcher);

  const pending = client.deploy({
    bytes: original,
    sourceId: "upload & review.bpmn",
    semanticProfile: "profile/portable",
  });
  original.fill(120);
  release.resolve();

  assert.deepEqual(await pending, deployedResult(expectedBytes));
  assert.equal(
    capturedUrl,
    "https://platform.test/api/v1/definitions?sourceId=upload+%26+review.bpmn&semanticProfile=profile%2Fportable",
  );
  assert.equal(capturedInit?.method, "POST");
  assert.deepEqual(
    new Uint8Array(await new Response(capturedInit?.body).arrayBuffer()),
    expectedBytes,
  );
  assert.equal(new Headers(capturedInit?.headers).get("content-type"), "application/bpmn+xml");
});

test("names the version to restore in the query alone, and reads the lost versions", async () => {
  const bytes = encoder.encode("<definitions/>");
  const lost = { versions: [{ processId: "P", version: 2, deployment: 4, sourceSha256: "a".repeat(64), semanticProfile: "p", sourceOverlayId: null, decisionFiles: [], current: false }], unreadableDeployments: [7] };
  const asked: string[] = [];
  const client = new DefinitionApiClient("https://platform.test", async (input, init) => {
    asked.push(String(input));
    return init?.method === "POST" ? jsonResponse(201, deployedResult(bytes)) : jsonResponse(200, lost);
  });
  await client.deploy({ bytes, sourceId: "s", semanticProfile: "p", asVersion: 2 });
  assert.deepEqual(await client.listLostVersions(), lost);
  assert.deepEqual(asked, ["https://platform.test/api/v1/definitions?sourceId=s&semanticProfile=p&asVersion=2", "https://platform.test/api/v1/definitions/lost-versions"]);
});

test("captures an explicit overlay triple in native multipart without rewriting its bytes", async () => {
  const bytes = encoder.encode("<definitions id=\"overlay\"/>");
  const overlayBytes = encoder.encode('{ "id": "not-the-selected-id", "spacing": [ 1, 2 ] }\n');
  const expectedOverlayBytes = overlayBytes.slice();
  const overlay = { id: "literal overlay 🚀", sha256: sha256(overlayBytes), bytes: overlayBytes };
  const expectedOverlay = { id: overlay.id, sha256: overlay.sha256 };
  const input = { bytes, sourceId: "explicit.bpmn", semanticProfile: "explicit-profile", sourceOverlay: overlay };
  const release = Promise.withResolvers<void>();
  let captured: RequestInit | undefined;
  const client = new DefinitionApiClient("https://platform.test/", async (_url, init) => {
    captured = init;
    await release.promise;
    return jsonResponse(201, {
      ...deployedResult(bytes),
      definition: { ...deployedResult(bytes).definition, sourceOverlay: expectedOverlay },
    });
  });

  const pending = client.deploy(input);
  overlayBytes.fill(0);
  overlay.id = "changed";
  overlay.sha256 = "f".repeat(64);
  release.resolve();
  await pending;

  assert.ok(captured?.body instanceof FormData);
  assert.equal(new Headers(captured.headers).get("content-type"), null);
  assert.deepEqual([...captured.body.keys()], ["bpmn", "sourceOverlay", "sourceOverlayId", "sourceOverlaySha256"]);
  const id = captured.body.get("sourceOverlayId");
  assert.ok(id instanceof File);
  assert.equal(id.type, "text/plain");
  assert.equal(new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(await id.arrayBuffer()), expectedOverlay.id);
  assert.equal(captured.body.get("sourceOverlaySha256"), expectedOverlay.sha256);
  const uploaded = captured.body.get("sourceOverlay");
  assert.ok(uploaded instanceof File);
  assert.equal(uploaded.type, "application/json");
  assert.deepEqual(new Uint8Array(await uploaded.arrayBuffer()), expectedOverlayBytes);
  const bpmn = captured.body.get("bpmn");
  assert.ok(bpmn instanceof File);
  assert.equal(bpmn.type, "application/bpmn+xml");
  assert.deepEqual(new Uint8Array(await bpmn.arrayBuffer()), bytes);
});

test("sends the choice for the timer as a part, and the file alone without one", async () => {
  const bytes = encoder.encode("<definitions/>");
  const bodies: unknown[] = [];
  const client = new DefinitionApiClient("https://platform.test/", async (_url, init) => {
    bodies.push(init?.body);
    return jsonResponse(201, deployedResult(bytes));
  });
  await client.deploy({ bytes, sourceId: "s", semanticProfile: "p", timerStart: "held" });
  await client.deploy({ bytes, sourceId: "s", semanticProfile: "p" });
  const [chosen, plain] = bodies;
  assert.ok(chosen instanceof FormData);
  assert.deepEqual([[...chosen.keys()], chosen.get("timerStart")], [["bpmn", "timerStart"], "held"]);
  assert.deepEqual(plain, bytes);
});

test("sends each DMN file as a part of its own, and reads a version's files only as that version's", async () => {
  const bytes = encoder.encode("<definitions/>");
  const decisionFiles = [{ name: "b \u{1f680}.dmn", bytes: encoder.encode("<b/>") }, { name: "a.dmn", bytes: encoder.encode("<a/>") }];
  const { definition } = deployedResult(bytes);
  let received: FormData | undefined;
  let answered = { processId: definition.processId, version: definition.version as number, files: [] };
  const client = new DefinitionApiClient("https://platform.test/", async (url, init) => {
    if (init?.method !== "POST") return jsonResponse(200, answered);
    received = await new Request(String(url), init).formData();
    return jsonResponse(201, deployedResult(bytes));
  });
  await client.deploy({ bytes, sourceId: "p.bpmn", semanticProfile: "profile", decisionFiles });
  assert.deepEqual([...received!.keys()], ["bpmn", "dmn", "dmn"]);
  assert.deepEqual(await Promise.all(received!.getAll("dmn").map(async (part) =>
    part instanceof File ? { name: part.name, bytes: new Uint8Array(await part.arrayBuffer()) } : part)), decisionFiles);
  assert.deepEqual(await client.listDecisionFiles(definition), answered);
  answered = { ...answered, version: definition.version + 1 };
  await assert.rejects(client.listDecisionFiles(definition), DefinitionProtocolError);
});

test("reads one DMN file whole through the page's own requests, and takes no other page for it", async () => {
  const file = { processId: "Process/A", version: 2, name: "rate 1.dmn", byteLength: 4, sha256: sha256(encoder.encode("<a/>")) };
  const xml = (text: string) => () => new Response(text, { headers: { "content-type": "application/xml" } });
  let answer = xml("<a/>");
  const asked: string[] = [];
  const client = new DefinitionApiClient("https://platform.test/", async (url) => { asked.push(String(url)); return answer(); });
  const read = await client.getDecisionFile(file);
  assert.deepEqual([read.type, await read.text()], ["application/xml", "<a/>"]);
  assert.deepEqual(asked, ["https://platform.test/api/v1/definitions/Process%2FA/versions/2/decision-files/rate%201.dmn"]);
  for (const other of [xml("<a"), xml("<b/>")]) {
    answer = other;
    await assert.rejects(client.getDecisionFile(file), DefinitionProtocolError);
  }
  answer = () => new Response("Who are you?", { headers: { "content-type": "text/html" } });
  await assert.rejects(client.getDecisionFile(file), DefinitionProtocolError);
  answer = () => jsonResponse(404, { error: { code: "notFound", message: "The definition version has no DMN file of this name." } });
  await assert.rejects(client.getDecisionFile(file), { name: "DefinitionApiError", message: "The definition version has no DMN file of this name." });
});

test("takes a deployed file by its bytes, whatever a proxy that compresses made of its ETag", async () => {
  const bytes = encoder.encode("<a/>");
  const { definition } = deployedResult(bytes);
  const file = { processId: definition.processId, version: definition.version, name: "rate.dmn", byteLength: bytes.byteLength, sha256: sha256(bytes) };
  for (const etag of [`W/"sha256-${file.sha256}"`, `"sha256-${file.sha256}-gzip"`, null]) {
    const client = new DefinitionApiClient("https://platform.test/", async () =>
      new Response(bytes, { headers: { "content-type": "application/xml", ...(etag === null ? {} : { etag }) } }));
    assert.deepEqual(await client.getSource(definition), bytes);
    assert.equal(await (await client.getDecisionFile(file)).text(), "<a/>");
  }
});

test("reads a version's notices only as that version's, and those nobody can tell as none told", async () => {
  const { definition } = deployedResult(encoder.encode("<definitions/>"));
  const requested: string[] = [];
  let answered = { processId: definition.processId, version: definition.version as number, notices: [{ code: "c", element: "E", detail: "d" }] as unknown, historyDays: { kind: "none" } };
  const client = new DefinitionApiClient("https://platform.test/", async (url) => { requested.push(String(url)); return jsonResponse(200, answered); });
  assert.deepEqual(await client.getNotices(definition), answered);
  assert.match(requested[0]!, /\/versions\/\d+\/notices$/u);
  answered = { ...answered, notices: null };
  assert.deepEqual(await client.getNotices(definition), answered);
  answered = { ...answered, version: definition.version + 1 };
  await assert.rejects(client.getNotices(definition), DefinitionProtocolError);
});

test("reads what a version calls and who calls it only as that version's", async () => {
  const { definition } = deployedResult(encoder.encode("<definitions/>"));
  const version = (number: number) => ({ processId: "Check", version: number, upload: null });
  const steps = { listed: [{ processId: "Order", file: "Order" }], more: 3, cycle: { processId: "Check", file: "Order", calledFrom: "Check" } };
  const changes = { listed: [{ processId: "Check", from: [1], to: [] }], more: 0 };
  const callersInForce = { listed: [{ caller: version(4), path: [version(1)], available: null, changes, steps }], total: 51, behind: 2, nextCursor: "v1.next" };
  const answer = {
    processId: definition.processId, version: definition.version as number, state: "registered", waitsFor: null, refusal: { code: "x", evidence: null }, pendingCallers: { listed: [{ processId: "Shop", version: 2 }], more: 1 },
    areProcessesKnown: false, numbers: [{ processId: "Order", version: 1, newest: 2 }],
    calls: { listed: [{ caller: version(9), path: [version(1)], available: 2 }], more: 1, changes, steps },
    callersInForce,
    olderCallers: { listed: [{ caller: version(3), called: [version(1)] }], more: 0 },
  };
  let sent: unknown = answer;
  const requested: string[] = [];
  const client = new DefinitionApiClient("https://platform.test/", async (url) => { requested.push(String(url)); return jsonResponse(200, sent); });
  assert.deepEqual(await client.getCalls(definition), answer);
  assert.match(requested[0]!, /\/versions\/\d+\/calls$/u);
  for (const wrong of [
    { ...answer, version: answer.version + 1 }, { ...answer, state: "other" }, { ...answer, deployment: 7 },
    { ...answer, calls: { ...answer.calls, more: -1 } }, { ...answer, calls: { ...answer.calls, listed: [{ caller: version(9), path: [], available: null }] } },
    { ...answer, callersInForce: { ...callersInForce, nextCursor: "next" } }, { ...answer, refusal: { code: "x" } },
  ]) {
    sent = wrong;
    await assert.rejects(client.getCalls(definition), DefinitionProtocolError);
  }
  sent = { ...answer, calls: null, waitsFor: { processId: "Check", file: "Check", version: null } };
  assert.deepEqual(await client.getCalls(definition), sent);
  sent = { processId: definition.processId, version: definition.version, callersInForce };
  assert.deepEqual(await client.getCallers(definition, "v1.a_-"), sent);
  assert.match(requested.at(-1)!, /\/versions\/\d+\/calls\/callers-in-force\?cursor=v1\.a_-$/u);
  sent = { ...sent as object, version: definition.version + 1 };
  await assert.rejects(client.getCallers(definition, "v1.a"), DefinitionProtocolError);
});

test("reads the version whose file brought a called process only as the answer to that question", async () => {
  const { definition } = deployedResult(encoder.encode("<definitions/>"));
  const called = { processId: "Inner step/1", version: 7, sourceSha256: definition.source.sha256 };
  let sent: unknown = { called, definition };
  const requested: string[] = [];
  const client = new DefinitionApiClient("https://platform.test/", async (url) => { requested.push(String(url)); return jsonResponse(200, sent); });
  assert.deepEqual(await client.getCalledDefinition({ processId: "Order", version: 3 }, called), definition);
  assert.equal(requested[0], `https://platform.test/api/v1/definitions/Order/versions/3/calls/Inner%20step%2F1/7/${called.sourceSha256}`);
  sent = { called, definition: null };
  assert.equal(await client.getCalledDefinition({ processId: "Order", version: 3 }, called), null);
  for (const wrong of [
    { called: { ...called, version: 8 }, definition }, { called: { ...called, processId: "Other" }, definition: null },
    { called, definition: { ...definition, source: { ...definition.source, sha256: "e".repeat(64) } } }, { called }, { called, definition, file: 1 },
  ]) {
    sent = wrong;
    await assert.rejects(client.getCalledDefinition({ processId: "Order", version: 3 }, called), DefinitionProtocolError);
  }
});

for (const [name, id] of [["bare LF", "literal\nID"], ["bare CR", "literal\rID"], ["paired CRLF", "literal\r\nID"]] as const) {
  test(`serialized deployment preserves an overlay ID containing ${name}`, async () => {
    const bytes = encoder.encode("<definitions>literal\r\nID</definitions>");
    const sourceOverlay = { id, sha256: "a".repeat(64), bytes: encoder.encode("{}") };
    let received: FormData | undefined;
    const client = new DefinitionApiClient("https://platform.test/", async (url, init) => {
      received = await new Request(String(url), init).formData();
      return jsonResponse(201, {
        ...deployedResult(bytes),
        definition: { ...deployedResult(bytes).definition, sourceOverlay: { id, sha256: sourceOverlay.sha256 } },
      });
    });
    await client.deploy({ bytes, sourceId: "literal.bpmn", semanticProfile: "profile", sourceOverlay });
    const transmittedId = received?.get("sourceOverlayId");
    assert.ok(transmittedId instanceof File);
    assert.equal(transmittedId.type, "text/plain");
    assert.equal(new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(await transmittedId.arrayBuffer()), id);
    assert.equal(received?.get("sourceOverlaySha256"), sourceOverlay.sha256);
    const bpmn = received?.get("bpmn");
    const overlay = received?.get("sourceOverlay");
    assert.ok(bpmn instanceof File);
    assert.ok(overlay instanceof File);
    assert.deepEqual(new Uint8Array(await bpmn.arrayBuffer()), bytes);
    assert.deepEqual(new Uint8Array(await overlay.arrayBuffer()), sourceOverlay.bytes);
  });
}

test("refuses invalid explicit overlay selections before sending a deployment", async () => {
  let requests = 0;
  const client = new DefinitionApiClient("https://platform.test/", async () => {
    requests += 1;
    return jsonResponse(201, deployedResult(encoder.encode("<definitions/>")));
  });
  const valid = { id: "literal", sha256: "a".repeat(64), bytes: encoder.encode("{}") };
  for (const sourceOverlay of [
    { ...valid, id: "" },
    { ...valid, id: "\ud800" },
    { ...valid, id: "🚀".repeat(257) },
    { ...valid, sha256: "A".repeat(64) },
    { ...valid, bytes: new Uint8Array() },
    { ...valid, bytes: new Uint8Array(65_537) },
  ]) {
    await assert.rejects(client.deploy({
      bytes: encoder.encode("<definitions/>"), sourceId: "literal.bpmn", semanticProfile: "profile", sourceOverlay,
    }), TypeError);
  }
  assert.equal(requests, 0);
});

test("retains the browser receiver when using the ambient fetch implementation", async () => {
  const originalFetch = globalThis.fetch;
  const bytes = encoder.encode("<definitions id=\"receiver\"/>");
  const responses = [
    jsonResponse(200, { definitions: [] }),
    jsonResponse(201, deployedResult(bytes)),
  ];
  globalThis.fetch = async function browserFetch(this: typeof globalThis): Promise<Response> {
    assert.equal(this, globalThis);
    const response = responses.shift();
    assert.ok(response);
    return response;
  } as typeof fetch;

  try {
    const client = new DefinitionApiClient("https://platform.test/");
    assert.deepEqual(await client.listDefinitions(), { definitions: [] });
    assert.deepEqual(
      await client.deploy({ bytes, sourceId: "receiver.bpmn", semanticProfile: "profile" }),
      deployedResult(bytes),
    );
  } finally {
    globalThis.fetch = originalFetch;
  }
});

test("uses public routes and rejects source bytes that drift from deployed identity", async () => {
  const exactBytes = encoder.encode("<definitions id=\"exact\"/>");
  const deployed = deployedResult(exactBytes).definition;
  const calls: string[] = [];
  const responses = [
    jsonResponse(200, { definitions: [deployed] }),
    jsonResponse(200, { processId: deployed.processId, versions: [deployed] }),
    new Response(exactBytes, {
      status: 200,
      headers: {
        "content-type": "application/xml",
        etag: `"sha256-${deployed.source.sha256}"`,
      },
    }),
  ];
  const fetcher: typeof fetch = async (input) => {
    calls.push(String(input));
    const response = responses.shift();
    assert.ok(response);
    return response;
  };
  const client = new DefinitionApiClient("https://platform.test/", fetcher);

  assert.deepEqual(await client.listDefinitions(), { definitions: [deployed] });
  assert.deepEqual(await client.listVersions(deployed.processId), {
    processId: deployed.processId,
    versions: [deployed],
  });
  assert.deepEqual(await client.getSource(deployed), exactBytes);
  assert.deepEqual(calls, [
    "https://platform.test/api/v1/definitions",
    "https://platform.test/api/v1/definitions/Process_Upload/versions",
    "https://platform.test/api/v1/definitions/Process_Upload/versions/2/source",
  ]);

  const corruptClient = new DefinitionApiClient(
    "https://platform.test/",
    async () => new Response(encoder.encode("different"), {
      status: 200,
      headers: {
        "content-type": "application/xml",
        etag: `"sha256-${deployed.source.sha256}"`,
      },
    }),
  );
  await assert.rejects(
    corruptClient.getSource(deployed),
    (error: unknown) => error instanceof DefinitionProtocolError && /byte length/u.test(error.message),
  );
});

test("starts the selected exact version and rejects response identity drift", async () => {
  const bytes = encoder.encode("<definitions id=\"start\"/>");
  const definition = structuredClone(deployedResult(bytes).definition);
  const expectedDefinition = structuredClone(definition);
  const release = Promise.withResolvers<void>();
  let capturedUrl: string | undefined;
  let capturedInit: RequestInit | undefined;
  const fetcher: typeof fetch = async (input, init) => {
    capturedUrl = String(input);
    capturedInit = init;
    await release.promise;
    return jsonResponse(201, {
      status: ProcessInstanceStartStatus.Started,
      contentCompared: true,
      instance: {
        processInstanceId: "instance/start-001",
        definition: expectedDefinition,
      },
    });
  };
  const client = new DefinitionApiClient("https://platform.test/ignored/", fetcher);
  const command = {
    initialVariables: [{
      name: "DataObject_InputItems",
      value: { kind: "stringList" as const, value: ["contract", "invoice", "receipt"] },
    }],
  };

  const pending = client.start(definition, "start/one", command);
  Object.assign(definition, { processId: "Process_Mutated", version: 99 });
  Object.assign(definition.source, { sha256: "f".repeat(64) });
  command.initialVariables[0]!.value.value[0] = "mutated";
  release.resolve();

  assert.deepEqual(await pending, {
    status: ProcessInstanceStartStatus.Started,
    contentCompared: true,
    instance: {
      processInstanceId: "instance/start-001",
      definition: expectedDefinition,
    },
  });
  assert.equal(
    capturedUrl,
    "https://platform.test/api/v1/definitions/Process_Upload/versions/2/starts/start%2Fone",
  );
  assert.equal(capturedInit?.method, "PUT");
  assert.equal(new Headers(capturedInit?.headers).get("accept"), "application/json");
  assert.equal(new Headers(capturedInit?.headers).get("content-type"), "application/json");
  assert.equal(
    new TextDecoder().decode(new Uint8Array(capturedInit?.body as ArrayBuffer)),
    '{"initialVariables":[{"name":"DataObject_InputItems","value":{"kind":"stringList","value":["contract","invoice","receipt"]}}]}',
  );

  const driftedClient = new DefinitionApiClient(
    "https://platform.test/",
    async () => jsonResponse(201, {
      status: ProcessInstanceStartStatus.Started,
      contentCompared: true,
      instance: {
        processInstanceId: "instance/start-002",
        definition: { ...expectedDefinition, version: 3 },
      },
    }),
  );
  await assert.rejects(
    driftedClient.start(expectedDefinition, "start/one", { initialVariables: [] }),
    (error: unknown) =>
      error instanceof DefinitionProtocolError && /requested definition identity/u.test(error.message),
  );

  const capabilityDriftClient = new DefinitionApiClient(
    "https://platform.test/",
    async () => jsonResponse(201, {
      status: ProcessInstanceStartStatus.Started,
      contentCompared: true,
      instance: {
        processInstanceId: "instance/start-003",
        definition: {
          ...expectedDefinition,
          startCapabilities: {
            messageStarts: [],
            timerStarts: [{ startEventId: "TimerStart_Drift", durationMs: 1_000 }],
          },
        },
      },
    }),
  );
  await assert.rejects(
    capabilityDriftClient.start(expectedDefinition, "start/one", { initialVariables: [] }),
    (error: unknown) =>
      error instanceof DefinitionProtocolError && /requested definition identity/u.test(error.message),
  );

  const messageDefinition = {
    ...expectedDefinition,
    startCapabilities: {
      messageStarts: [{
        startEventId: "MessageStart_OrderReceived",
        channel: {
          kind: "operationMessage",
          interfaceId: "Orders",
          interfaceOperationId: "receiveOrder",
          messageId: "OrderReceived",
        },
      }],
      timerStarts: expectedDefinition.startCapabilities.timerStarts,
    },
  } as const;
  const messageOperationDriftClient = new DefinitionApiClient(
    "https://platform.test/",
    async () => jsonResponse(201, {
      status: ProcessInstanceStartStatus.Started,
      contentCompared: true,
      instance: {
        processInstanceId: "instance/start-004",
        definition: {
          ...messageDefinition,
          startCapabilities: {
            ...messageDefinition.startCapabilities,
            messageStarts: [{
              ...messageDefinition.startCapabilities.messageStarts[0],
              channel: {
                ...messageDefinition.startCapabilities.messageStarts[0].channel,
                interfaceOperationId: "receiveChangedOrder",
              },
            }],
          },
        },
      },
    }),
  );
  await assert.rejects(
    messageOperationDriftClient.start(messageDefinition, "start/one", { initialVariables: [] }),
    (error: unknown) =>
      error instanceof DefinitionProtocolError && /requested definition identity/u.test(error.message),
  );
});

test("accepts closed start rejection and rejects private or status-inconsistent results", async () => {
  const bytes = encoder.encode("<definitions id=\"rejected-start\"/>");
  const definition = deployedResult(bytes).definition;
  const rejection = {
    status: ProcessInstanceStartStatus.Rejected,
    definition,
    failure: {
      code: "unsupportedStart",
      evidence: "The exact stored definition cannot be started.",
    },
  } as const;
  const rejectedClient = new DefinitionApiClient(
    "https://platform.test/",
    async () => jsonResponse(422, rejection),
  );
  assert.deepEqual(
    await rejectedClient.start(definition, "start/one", { initialVariables: [] }),
    rejection,
  );

  const repeated = { status: ProcessInstanceStartStatus.Started, contentCompared: true, instance: { processInstanceId: "instance/start-001", definition } };
  assert.deepEqual(
    await new DefinitionApiClient("https://platform.test/", async () => jsonResponse(200, repeated)).start(definition, "start/one", { initialVariables: [] }),
    repeated,
  );

  for (const [status, value] of [
    [200, rejection],
    [201, rejection],
    [422, {
      status: ProcessInstanceStartStatus.Started,
      contentCompared: true,
      instance: { processInstanceId: "instance/status-drift", definition },
    }],
    [201, {
      status: ProcessInstanceStartStatus.Started,
      contentCompared: true,
      instance: {
        processInstanceId: "instance/private-field",
        definition,
        workflowHandle: { workflowId: "private" },
      },
    }],
  ] as const) {
    const client = new DefinitionApiClient(
      "https://platform.test/",
      async () => jsonResponse(status, value),
    );
    await assert.rejects(
      client.start(definition, "start/one", { initialVariables: [] }),
      DefinitionProtocolError,
    );
  }
});

test("binds Start to the retained overlay digest even when its literal ID agrees", async () => {
  const bytes = encoder.encode("<definitions id=\"overlay-start\"/>");
  const definition = {
    ...deployedResult(bytes).definition,
    sourceOverlay: { id: "literal-policy", sha256: "a".repeat(64) },
  };
  const client = new DefinitionApiClient("https://platform.test/", async () => jsonResponse(201, {
    status: ProcessInstanceStartStatus.Started,
    contentCompared: true,
    instance: {
      processInstanceId: "overlay-instance",
      definition: { ...definition, sourceOverlay: { ...definition.sourceOverlay, sha256: "b".repeat(64) } },
    },
  }));
  await assert.rejects(client.start(definition, "start/one", { initialVariables: [] }), DefinitionProtocolError);
});

test("rejects private response fields and preserves closed public API errors", async () => {
  const bytes = encoder.encode("<definitions/>");
  const leaked = {
    ...deployedResult(bytes),
    definition: {
      ...deployedResult(bytes).definition,
      semanticProcess: { operations: [] },
    },
  };
  const malformedClient = new DefinitionApiClient(
    "https://platform.test/",
    async () => jsonResponse(201, leaked),
  );
  await assert.rejects(
    malformedClient.deploy({ bytes, sourceId: "source", semanticProfile: "profile" }),
    DefinitionProtocolError,
  );

  const missingClient = new DefinitionApiClient(
    "https://platform.test/",
    async () => jsonResponse(404, {
      error: {
        code: PublicApiErrorCode.NotFound,
        message: "The definition version was not found.",
      },
    }),
  );
  await assert.rejects(
    missingClient.getSource(deployedResult(bytes).definition),
    (error: unknown) =>
      error instanceof DefinitionApiError &&
      error.code === PublicApiErrorCode.NotFound &&
      error.status === 404,
  );
});
