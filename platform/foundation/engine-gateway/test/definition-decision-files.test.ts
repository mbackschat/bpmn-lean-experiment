/** A definition version's DMN files on their way to the engine: every operation that reads a stored version needs them. */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import {
  BpmnDefinitionCorrelatedMessageGateway,
  BpmnDefinitionMessageStartGateway,
  BpmnDefinitionScheduleGateway,
  BpmnEngineGateway,
  DefinitionCompilationStatus,
  DefinitionCorrelatedMessageCapabilityStatus,
  DefinitionMessageStartStatus,
  DefinitionRegistrationStatus,
  DefinitionStartStatus,
  type DefinitionResourceSelection,
} from "@bpmn-lean/platform-engine-gateway";

import { limits, register, scenarioBytes, sha256, testContext, testHost } from "./support.ts";

const { id: profile, bpmn } = JSON.parse(await readFile(new URL("../../../../profiles/cibseven-2.2.0/profile.json", import.meta.url), "utf8")) as
  Readonly<{ id: string; bpmn: Readonly<{ relationships: readonly string[] }> }>;
const decisionRelations = (profileId: string) => profileId === profile ? bpmn.relationships : null;

async function decisionFile(name: string): Promise<DefinitionResourceSelection> {
  const bytes = await scenarioBytes(`open-rows/decision-files/${name}`);
  return { name, bytes, sha256: await sha256(bytes) };
}

async function storedWithTable() {
  const host = testHost();
  const engine = new BpmnEngineGateway({ ...limits, host, profileRelations: decisionRelations });
  const bytes = await scenarioBytes("open-rows/decision-files/bonus.bpmn");
  const resources = [await decisionFile("two-other-decisions.dmn"), await decisionFile("first-table.dmn")];
  const compiled = await engine.compileDefinition({ bytes, resources, sourceId: "bonus", semanticProfile: profile, expectedSha256: undefined });
  if (compiled.status !== DefinitionCompilationStatus.Accepted) throw new Error(JSON.stringify(compiled.diagnostics));
  const version = { bytes, sourceId: "bonus", expectedSha256: compiled.source.sha256, semanticProfile: profile,
    expectedProcessId: compiled.definition.processId, version: 1 };
  const definition = { processId: compiled.definition.processId, version: 1, source: compiled.source, semanticProfile: profile,
    startCapabilities: compiled.startCapabilities };
  return { host, engine, compiled, version, definition, bytes, resources };
}

test("an accepted compilation names each file with its decisions, in the order of the names", async () => {
  const { compiled, resources } = await storedWithTable();
  assert.deepEqual(compiled.resources, [
    { name: "first-table.dmn", sha256: resources[1]?.sha256, decisions: ["customerBonus"] },
    { name: "two-other-decisions.dmn", sha256: resources[0]?.sha256, decisions: ["staffBonus", "supplierBonus"] },
  ]);
});

test("a version registers and starts with its files, and with none or others it does neither", async () => {
  const { engine, version, resources } = await storedWithTable();
  const start = { ...version, processInstanceId: "gold", initialVariables: [{ name: "customerClass", value: { kind: "string", value: "gold" } }] } as const;
  await register(engine, { ...version, resources });
  const other = [await decisionFile("second-table.dmn")];
  for (const wrong of [[], other]) {
    assert.equal((await engine.registerDefinitionVersion({ ...version, resources: wrong })).status, DefinitionRegistrationStatus.IntegrityFailure);
    assert.notEqual((await engine.startDefinitionVersion({ ...start, resources: wrong })).status, DefinitionStartStatus.Started);
  }
  assert.equal((await engine.startDefinitionVersion({ ...start, resources })).status, DefinitionStartStatus.Started);
});

test("Timer starts, Message starts and correlated Messages compile a stored version with its files", async () => {
  const { host, engine, version, definition, bytes, resources } = await storedWithTable();
  await register(engine, { ...version, resources });
  const context = testContext(host, decisionRelations);
  const schedules = new BpmnDefinitionScheduleGateway(context);
  assert.equal((await schedules.validateDefinition({ ...version, resources })).status, "accepted");
  assert.equal((await schedules.validateDefinition({ ...version, resources: [] })).status, "rejected");
  const occurrences = async (files: readonly DefinitionResourceSelection[]) => await schedules.occurrences({ bytes, resources: files, definition,
    timerStart: { startEventId: "none", durationMs: null }, from: new Date(2_000).toISOString(), limit: 1 });
  assert.deepEqual(await occurrences(resources), { kind: "integrityFailure", evidence: "The definition publishes no Timer start with the selected identity." });
  assert.notDeepEqual(await occurrences([]), await occurrences(resources));
  const messages = new BpmnDefinitionCorrelatedMessageGateway(context);
  assert.deepEqual(await messages.describe({ bytes, resources, definition }), { status: DefinitionCorrelatedMessageCapabilityStatus.Available, messages: [] });
  assert.equal((await messages.describe({ bytes, resources: [], definition })).status, DefinitionCorrelatedMessageCapabilityStatus.IntegrityFailure);
  const starts = new BpmnDefinitionMessageStartGateway(context);
  const prepare = async (files: readonly DefinitionResourceSelection[]) => (await starts.prepare({ bytes, resources: files, definition,
    messageStart: { startEventId: "none", channel: { kind: "operationMessage", interfaceId: "i", interfaceOperationId: "o", messageId: "m" } },
    processInstanceId: "p", commandId: "c", workflowId: "w" })).status;
  assert.equal(await prepare(resources), DefinitionMessageStartStatus.Rejected);
  assert.equal(await prepare([]), DefinitionMessageStartStatus.IntegrityFailure);
});
