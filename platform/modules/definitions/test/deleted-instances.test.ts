/**
 * What becomes of a start whose instance was deleted with its ended history. Only the note of it is left, and the engine has forgotten the
 * instance, so a start that did not ask the note would begin a second one. The note is read by the repository of the shared store, and every
 * start goes through the real gateway to an engine in process.
 */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import { ArtifactPutStatus } from "@bpmn-lean/platform-artifact-store";
import { definitionVersionStartPath, InstanceDeletedError, messageStartPublicationPath } from "@bpmn-lean/platform-contracts";
import {
  BpmnDefinitionMessageStartGateway,
  BpmnEngineGateway,
  DefinitionCompilationStatus,
  gatewayContext,
  messageStartPublicationCommandId,
  messageStartPublicationProcessInstanceId,
  messageStartPublicationWorkflowId,
} from "@bpmn-lean/platform-engine-gateway";
import { createMemoryEngineHostRuntime } from "@bpmn-lean/platform-engine-gateway/testing";
import {
  ConfirmedProcessInstancePublicationService,
  DefinitionHttpRoutes,
  DefinitionStartService,
  MessageStartPublicationHttpRoutes,
  MessageStartPublicationService,
  PostgresqlConfirmedProcessInstanceRepository,
  PostgresqlMessageStartPublicationRepository,
  SqliteMessageStartPublicationRepository,
} from "@bpmn-lean/platform-definitions";
import type { DefinitionDeploymentService, DefinitionMetadata, DefinitionRepository } from "@bpmn-lean/platform-definitions";

import { ByteKeyedPostgresql } from "./support/byte-keyed-postgresql.ts";

const taskQueue = "deleted-instances";
const deletedAt = Date.UTC(2027, 4, 3, 23, 59);
const gone = { status: 410, code: "instanceDeleted", message: /on 2027-05-03 \(UTC\)\..*90 days.*(?:Nothing|No other one) was started.*a new/u };

/** An engine that knows nothing of earlier instances, as after the retention period of Temporal, before the same stored rows each time. */
async function platform(model: string) {
  const bytes = new Uint8Array(await readFile(new URL(`../../../../scenarios/${model}/process.bpmn`, import.meta.url)));
  const database = new ByteKeyedPostgresql();
  const rows = new PostgresqlConfirmedProcessInstanceRepository(database.runtime);
  const delivered: string[] = [];
  const confirmed = new ConfirmedProcessInstancePublicationService({
    reportFailure: () => undefined, repository: rows,
    operate: { recordConfirmedProcessInstance: async ({ instance }) => { delivered.push(instance.processInstanceId); } },
    work: { recordConfirmedProcessInstance: async () => undefined },
  });
  let engine = await forgetfulEngine(bytes);
  let publications = new SqliteMessageStartPublicationRepository(":memory:");
  const { definition } = engine;
  const definitions: DefinitionRepository = {
    allocateNext: async () => { throw new Error("deployment is outside this fixture"); },
    listLatest: async () => [], decisionFiles: async () => [], decisionsElsewhere: async () => [], listVersions: async () => [], get: async () => structuredClone(definition),
  };
  const artifacts = { put: async () => ({ status: ArtifactPutStatus.Stored }), get: async () => bytes };
  const send = async (routes: Readonly<{ handle(request: Request): Promise<Response | null> }>, path: string, body?: unknown) => {
    const answer = await routes.handle(new Request(`http://test${path}`, body === undefined ? {} : {
      method: "PUT", headers: { "content-type": "application/json" }, body: JSON.stringify(body),
    })) ?? assert.fail("no route");
    return { status: answer.status, body: await answer.json() as { error?: { code: string; message: string } } };
  };
  const messageRoutes = (person: string) => new MessageStartPublicationHttpRoutes(new MessageStartPublicationService({
    reportFailure: () => undefined, artifacts, definitions, publications, confirmedInstances: confirmed,
    host: new BpmnDefinitionMessageStartGateway(gatewayContext({ maxSourceBytes: 1_048_576 }, engine.host, () => [])),
    identities: {
      processInstanceId: messageStartPublicationProcessInstanceId, commandId: messageStartPublicationCommandId,
      workflowId: (id) => messageStartPublicationWorkflowId(taskQueue, id),
    },
    locators: { canonicalLocator: (id) => `locator:${id}` },
  }), ({ error }) => { throw error; }, () => person);
  return {
    delivered, confirmed, rows, definition,
    startDirect: async (person: string, text: string) => await send(new DefinitionHttpRoutes(
      {} as DefinitionDeploymentService, new DefinitionStartService(engine.gateway, artifacts, definitions, () => "instance", confirmed),
      { operator: () => null, actorId: () => person, maxSourceBytes: 1_048_576, reportInternalFailure: ({ error }) => { throw error; } },
    ), definitionVersionStartPath(definition.processId, 1, "start"), { initialVariables: [{ name: "text", value: { kind: "string", value: text } }] }),
    publish: async (person: string, businessKey: string) => await send(messageRoutes(person), messageStartPublicationPath("publication"),
      { definition: { processId: definition.processId, version: 1 }, messageStart: definition.startCapabilities.messageStarts[0], businessKey }),
    look: async () => await send(messageRoutes("anna"), messageStartPublicationPath("publication")),
    /** What the decision writes into the one note, and what clearing empties later. */
    note: (isCleared: boolean) => {
      const [row] = database.rows("confirmed_process_instances");
      assert.ok(row !== undefined);
      Object.assign(row, { state: "deleted", deleted_at_epoch_ms: String(deletedAt), deleted_after_days: 90 });
      if (isCleared) Object.assign(row, { direct_intent_json: null, direct_start_command: null, starter_kind: null, started_by: null });
      delivered.length = 0;
    },
    removeNote: () => { database.empty("confirmed_process_instances"); },
    forget: async () => { engine = await forgetfulEngine(bytes); },
    losePublications: () => { publications = new SqliteMessageStartPublicationRepository(":memory:"); },
    instances: async () => (await engine.host.processes.instancesSince(taskQueue, null, null)).chains.length,
  };
}

async function forgetfulEngine(bytes: Uint8Array) {
  const host = createMemoryEngineHostRuntime({ taskQueue, now: () => 1_000 }).host;
  const gateway = new BpmnEngineGateway({ host, maxSourceBytes: 1_048_576, profileRelations: () => [] });
  const compiled = await gateway.compileDefinition({ bytes, resources: [], sourceId: "source", expectedSha256: undefined, semanticProfile: taskQueue });
  if (compiled.status !== DefinitionCompilationStatus.Accepted) throw new Error(JSON.stringify(compiled.diagnostics));
  const { processId } = compiled.definition;
  await gateway.registerDefinitionVersion({ bytes, resources: [], sourceId: "source", expectedSha256: compiled.source.sha256, semanticProfile: taskQueue, expectedProcessId: processId, version: 1 });
  const definition: DefinitionMetadata = { processId, version: 1, source: compiled.source, semanticProfile: taskQueue, startCapabilities: compiled.startCapabilities, sourceOverlay: null };
  return { host, gateway, definition };
}

function assertGone({ status, body }: Awaited<ReturnType<Awaited<ReturnType<typeof platform>>["look"]>>): void {
  assert.deepEqual([status, body.error?.code], [gone.status, gone.code], JSON.stringify(body));
  assert.match(body.error!.message, gone.message);
}

test("a Message start that hung until the instance of an equal one was cleared stores nothing of it", async () => {
  const database = new ByteKeyedPostgresql();
  const [rows, publications] = [new PostgresqlConfirmedProcessInstanceRepository(database.runtime), new PostgresqlMessageStartPublicationRepository(database.runtime)];
  const definition: DefinitionMetadata = {
    processId: "Process", version: 1, source: { kind: "bpmnSource", id: "source", sha256: "a".repeat(64), byteLength: 22, declaredEncoding: null, decodedAs: "UTF-8" },
    semanticProfile: "profile", startCapabilities: { messageStarts: [], timerStarts: [] }, sourceOverlay: null,
  };
  await rows.reserveDirect({
    instance: { processInstanceId: "instance", definition }, locator: "locator", intent: { protocol: "direct-start-v1", intentSha256: "2".repeat(64) },
    startCommandBytes: new TextEncoder().encode('{"initialVariables":[]}'),
  });
  Object.assign(database.rows("confirmed_process_instances")[0]!, {
    state: "deleted", deleted_at_epoch_ms: String(deletedAt), deleted_after_days: 90, direct_intent_json: null, direct_start_command: null, starter_kind: null, started_by: null,
  });
  await assert.rejects(publications.reserve({
    publicationId: "publication", definition, messageStart: { startEventId: "MessageStart", channel: { kind: "directMessage", messageId: "Ordered" } }, startedBy: "anna",
    identity: { processInstanceId: "instance", commandId: "command", workflowId: "workflow" }, intent: { protocol: "message-start-v1", intentSha256: "1".repeat(64) },
  }), InstanceDeletedError);
  assert.deepEqual(database.rows("message_start_publications"), []);
});

for (const isCleared of [false, true]) {
  const when = isCleared ? "after its data was cleared" : "before its data is cleared";

  test(`a start with the ID of a deleted instance is told since when it is gone and begins no second one, ${when}`, async () => {
    const { startDirect, note, forget, instances, delivered } = await platform("user-task-preserved-notation");
    assert.equal((await startDirect("anna", "a")).status, 201);
    note(isCleared);
    await forget();
    for (const [person, text] of [["anna", "a"], ["anna", "b"], ["bruno", "a"]] as const) assertGone(await startDirect(person, text));
    assert.deepEqual([await instances(), delivered], [0, []]);
  });

  test(`a Message that is published again under the ID of a deleted instance begins no second one, ${when}`, async () => {
    const { publish, look, note, forget, losePublications, instances, delivered } = await platform("message-start-event");
    assert.equal((await publish("anna", "4711")).status, 201);
    note(isCleared);
    await forget();
    // Clearing takes the publication itself, and without the note the repeat would be a first one.
    if (isCleared) losePublications();
    for (const [person, key] of [["anna", "4711"], ["anna", "4712"], ["bruno", "4711"]] as const) assertGone(await publish(person, key));
    assertGone(await look());
    assert.deepEqual([await instances(), delivered], [0, []]);
  });

  test(`a deleted instance counts as confirmed and is delivered to no list, ${when}`, async () => {
    const { startDirect, confirmed, rows, note, delivered } = await platform("user-task-preserved-notation");
    await startDirect("anna", "a");
    const { instance, locator, intent } = (await rows.get("instance"))!;
    note(isCleared);
    assert.equal(await confirmed.isConfirmed("instance"), true);
    assert.equal(await confirmed.takeUp({ instance, locator }, intent, false), true);
    await confirmed.reconcileDelivery("instance");
    assert.deepEqual(delivered, []);
  });
}

test("once the note of a deleted instance is gone, the same start and the same Message begin a new instance, which is delivered to both lists", async () => {
  const direct = await platform("user-task-preserved-notation");
  await direct.startDirect("anna", "a");
  direct.note(true);
  await direct.forget();
  assertGone(await direct.startDirect("anna", "a"));
  direct.removeNote();
  assert.equal((await direct.startDirect("bruno", "b")).status, 201);
  assert.deepEqual([await direct.instances(), direct.delivered, (await direct.rows.get("instance"))?.deletion], [1, ["instance"], undefined]);
  const message = await platform("message-start-event");
  await message.publish("anna", "4711");
  message.note(true);
  await message.forget();
  message.losePublications();
  assertGone(await message.look());
  message.removeNote();
  assert.equal((await message.look()).status, 404);
  assert.equal((await message.publish("anna", "4711")).status, 201);
  assert.deepEqual([await message.instances(), message.delivered.length], [1, 1]);
});

test("a planned start whose instance was deleted is confirmed again without an error and delivered to no list", async () => {
  const { confirmed, rows, note, delivered, definition } = await platform("user-task-preserved-notation");
  const publication = {
    instance: { processInstanceId: "planned", definition },
    locator: "locator",
  };
  await confirmed.publishConfirmed(publication, { person: null });
  assert.deepEqual(delivered, ["planned"]);
  note(true);
  assert.equal((await confirmed.publishConfirmed(publication, { person: null })).processInstanceId, "planned");
  assert.deepEqual([delivered, (await rows.get("planned"))?.deletion], [[], { deletedAtEpochMs: deletedAt, days: 90 }]);
});
