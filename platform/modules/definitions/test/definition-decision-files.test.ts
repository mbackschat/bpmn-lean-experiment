/**
 * The DMN files of a version, from its deployment to every start of it. The engine runs in process behind the real gateway
 * and refuses a version that comes without its files, so an operation that forgets them fails here.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  BpmnDefinitionCorrelatedMessageGateway,
  BpmnDefinitionMessageStartGateway,
  BpmnDefinitionScheduleGateway,
  definitionScheduleHostId,
  messageStartPublicationCommandId,
  messageStartPublicationProcessInstanceId,
  messageStartPublicationWorkflowId,
} from "@bpmn-lean/platform-engine-gateway";
import {
  DefinitionArtifactIntegrityError,
  DefinitionCorrelatedMessageService,
  DefinitionDeploymentService,
  DefinitionDeploymentStatus,
  DefinitionEngineRegistrationError,
  DefinitionScheduleService,
  MessageStartPublicationService,
  PostgresqlDefinitionsRecoveryStepKind,
  PostgresqlDirectStartRecoveryStep,
  PostgresqlMessageStartRecoveryStep,
  SqliteDefinitionScheduleRepository,
  SqliteMessageStartPublicationRepository,
  storedVersionRegistration,
} from "@bpmn-lean/platform-definitions";

import type { DefinitionReference } from "@bpmn-lean/platform-definitions";

import { byMessage, byTimer, decisionPlatform, files, profile, ruleProcess, sha256, table, text } from "./support/decision-file-platform.ts";
import { recoveryRuntime, rowRuntime, workerPass } from "./support/local-recovery-runtime.ts";

test("a version keeps its files with their digests and decisions, and a changed table is a new version", async () => {
  const { content, definitions, deploy } = decisionPlatform();
  const first = await deploy(ruleProcess("P"));
  assert.equal(first.status, DefinitionDeploymentStatus.Deployed, JSON.stringify(first));
  const changed = [{ name: "rate.dmn", bytes: table("6") }];
  assert.equal((await deploy(ruleProcess("P"), changed)).definition?.version, 2);
  const stored = (name: string, bytes: Uint8Array, decision: string) => ({ name, sha256: sha256(bytes), byteLength: bytes.byteLength, decisions: [decision] });
  assert.deepEqual(await definitions.decisionFiles({ processId: "P", version: 1 }), [
    stored("a-second.dmn", files[1].bytes, "discount"), stored("rate.dmn", files[0].bytes, "rate"),
  ]);
  assert.deepEqual(await definitions.decisionFiles({ processId: "P", version: 2 }), [stored("rate.dmn", changed[0]!.bytes, "rate")]);
  for (const { bytes } of files) assert.deepEqual(content.get(sha256(bytes)), bytes);
});

test("a refused deployment stores neither the source nor a file", async () => {
  const { content, definitions, deploy } = decisionPlatform();
  const refused = await deploy(ruleProcess("P"), [files[1]]);
  assert.equal(refused.status, DefinitionDeploymentStatus.Rejected);
  assert.deepEqual([content.size, await definitions.listVersions("P")], [0, []]);
});

test("a direct start and its recovery send the version's own files", async () => {
  const { deploy, starts, instances } = decisionPlatform();
  await deploy(ruleProcess("P"));
  await deploy(ruleProcess("P"), [{ name: "rate.dmn", bytes: table("6") }]);
  for (const version of [1, 2]) {
    assert.equal((await starts.start({ processId: "P", version, startId: "a" }, { initialVariables: [] })).status, "started");
  }
  instances.dies = true;
  await assert.rejects(starts.start({ processId: "P", version: 1, startId: "left" }, { initialVariables: [] }), /the server died/u);
  const left = JSON.stringify(["P", 1, "left"]);
  assert.equal((await instances.get(left))?.state, "reserved");
  const runtime = recoveryRuntime(instances);
  await workerPass(new PostgresqlDirectStartRecoveryStep({ runtime, host: starts.directStartRecoveryHost() }), runtime, left,
    PostgresqlDefinitionsRecoveryStepKind.Complete);
  assert.equal((await instances.get(left))?.state, "confirmed");
});

test("a Message start and its recovery by the worker send the version's files", async () => {
  const { deploy, host, artifacts, definitions, context, confirmed } = decisionPlatform();
  const deployed = await deploy(byMessage);
  const messageStart = deployed.definition?.startCapabilities.messageStarts[0] ?? assert.fail(JSON.stringify(deployed));
  /** The server dies between the row and the dispatch, so only the row tells what to start. */
  class Rows extends SqliteMessageStartPublicationRepository {
    dies = false;
    override async reserve(...reservation: Parameters<SqliteMessageStartPublicationRepository["reserve"]>) {
      const reserved = await super.reserve(...reservation);
      if (this.dies) throw new Error("the server died");
      return reserved;
    }
  }
  const rows = new Rows(":memory:");
  const reader = {
    artifacts, definitions, host: new BpmnDefinitionMessageStartGateway(context),
    identities: {
      processInstanceId: messageStartPublicationProcessInstanceId, commandId: messageStartPublicationCommandId,
      workflowId: (instance: string) => messageStartPublicationWorkflowId(host.population.population, instance),
    },
    locators: { canonicalLocator: (instance: string) => `locator:${instance}` },
  };
  const service = new MessageStartPublicationService({ reportFailure: () => undefined, ...reader, publications: rows, confirmedInstances: confirmed });
  const request = { definition: { processId: "ByMessage", version: 1 }, messageStart };
  assert.equal((await service.put("sent", request)).publication.status, "accepted");
  rows.dies = true;
  await assert.rejects(service.put("left", request), /the server died/u);
  assert.equal((await rows.get("left"))?.state, "reserved");
  const runtime = rowRuntime(rows, "left");
  await workerPass(new PostgresqlMessageStartRecoveryStep({ runtime, ...reader }), runtime, "left", PostgresqlDefinitionsRecoveryStepKind.Complete);
  assert.equal((await rows.get("left"))?.state, "accepted");
});

test("a schedule's occurrences and a version's correlated Messages are read with its files", async () => {
  const { deploy, artifacts, definitions, context, confirmed } = decisionPlatform();
  await deploy(byTimer);
  const schedules = new DefinitionScheduleService({
    reportFailure: () => undefined, artifacts, definitions, schedules: new SqliteDefinitionScheduleRepository(":memory:"),
    host: new BpmnDefinitionScheduleGateway(context), identities: { hostScheduleId: definitionScheduleHostId }, now: () => 1_000,
    confirmedInstances: confirmed, locators: { canonicalLocator: (instance) => `locator:${instance}` },
  });
  const listed = await schedules.occurrences({ processId: "ByTimer", version: 1 }, null, 1);
  assert.equal(listed.occurrences.length, 1);
  const messages = new DefinitionCorrelatedMessageService({ repository: definitions, artifacts, host: new BpmnDefinitionCorrelatedMessageGateway(context) });
  assert.deepEqual((await messages.describe({ processId: "ByTimer", version: 1 }))?.messages, []);
});

test("a version left without an answer of the engine registers later with its files", async () => {
  const { engine, artifacts, definitions, deployment } = decisionPlatform();
  const silent = new DefinitionDeploymentService({
    compileDefinition: (request) => engine.compileDefinition(request), registerDefinitionVersion: async () => { throw new Error("no answer"); },
    registeredVersions: (sendBeforeEpochMs) => engine.registeredVersions(sendBeforeEpochMs),
  }, artifacts, definitions);
  await assert.rejects(silent.deploy({ bytes: ruleProcess("P"), decisionFiles: files, sourceId: "s", semanticProfile: profile.id, expectedSha256: undefined }), /no answer/u);
  assert.equal((await definitions.listPendingEngineRegistrations()).length, 1);
  const failures: unknown[] = [];
  await deployment.reconcileAll({ reportFailure: (error) => { failures.push(error); } });
  assert.deepEqual([failures, await definitions.listPendingEngineRegistrations(), (await definitions.listVersions("P")).length], [[], [], 1]);
});

test("a lost version sent with another table is refused by the engine only where nobody can read which version it was, and tells the version so", async () => {
  const before = decisionPlatform();
  await before.deploy(ruleProcess("P"));
  const restored = decisionPlatform(before.host);
  const { labelled } = before.host.population;
  before.host.population.labelled = async () => null;
  await assert.rejects(restored.deploy(ruleProcess("P"), [{ name: "rate.dmn", bytes: table("6") }]), DefinitionEngineRegistrationError);
  before.host.population.labelled = labelled;
  assert.equal((await storedVersionRegistration(restored.definitions, "P", 1))?.registration, "refused");
  const again = decisionPlatform(before.host);
  assert.equal((await again.deploy(ruleProcess("P"))).status, DefinitionDeploymentStatus.Deployed);
  assert.equal((await storedVersionRegistration(again.definitions, "P", 1))?.registration, "registered");
  assert.equal(await storedVersionRegistration(again.definitions, "P", 2), null);
});

test("a version is told although another one of its process cannot be read", async () => {
  const { definitions, deploy } = decisionPlatform();
  await deploy(ruleProcess("P"));
  const one = {
    get: async (reference: DefinitionReference) => reference.version === 1 ? await definitions.get(reference) : assert.fail("another version was read"),
    engineRegistration: async (reference: DefinitionReference) => await definitions.engineRegistration(reference),
    listVersions: async () => assert.fail("every version was read"),
  };
  assert.equal((await storedVersionRegistration(one, "P", 1))?.registration, "registered");
});

test("a missing or changed file stops a start before anything is sent", async () => {
  for (const damage of [
    (content: Map<string, Uint8Array>) => content.delete(sha256(files[0].bytes)),
    (content: Map<string, Uint8Array>) => content.set(sha256(files[0].bytes), table("6")),
    (content: Map<string, Uint8Array>) => content.set(sha256(files[0].bytes), text("short")),
  ]) {
    const { content, deploy, starts, instances } = decisionPlatform();
    await deploy(ruleProcess("P"));
    damage(content);
    await assert.rejects(starts.start({ processId: "P", version: 1, startId: "a" }, { initialVariables: [] }), DefinitionArtifactIntegrityError);
    assert.equal(await instances.get(JSON.stringify(["P", 1, "a"])), null);
  }
});
