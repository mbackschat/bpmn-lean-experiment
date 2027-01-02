/**
 * What the engine API answers when the admission of a program does not finish: a document is not accepted and not judged,
 * a stored version stays undecided, and what is asked of a stored version is judged by its registration alone.
 */
import assert from "node:assert/strict";
import { afterEach, mock, test } from "node:test";

import {
  EngineDefinitionCompilationStatus,
  EngineDefinitionStartStatus,
  EngineDeploymentStatus,
  EngineStartReadinessStatus,
  EngineTimerStartOccurrencesStatus,
  compileBpmnDefinition,
  compileDefinitionForDeployment,
  compileStoredBpmnDefinition,
  engineAdmissionNoVerdictCode,
  engineDefinitionNotDeployedCode,
  engineDefinitionMessageStartWorkflowId,
  engineProgramChangedCode,
  listEngineTimerStartOccurrences,
  prepareBpmnDefinitionVersionStart,
  readDefinitionNotices,
  readyBpmnDefinitionVersionStart,
  registerEngineDeployment,
  startBpmnDefinitionVersion,
} from "@bpmn-lean/engine-api";
import { AdmissionTookTooLong, admissionLimits, programAdmission } from "@bpmn-lean/temporal-host/admission";

import { deployed, limits, scenarioBytes, sha256, standardProfile, testHost, testPopulation } from "./support.ts";

const unfinished = new AdmissionTookTooLong(admissionLimits);
/** From now on no admission finishes, as for a program whose check takes too long. */
const noVerdicts = () => mock.method(programAdmission, "admit", async (...[, , report]: Parameters<typeof programAdmission.admit>) => {
  report(unfinished);
  return { unfinished };
});
afterEach(() => { mock.restoreAll(); });

const bytes = await scenarioBytes("user-task-preserved-notation/process.bpmn");
const document = { bytes, sourceId: "approval", profile: standardProfile, limits };
const first = await compileBpmnDefinition(document);
assert.ok(first.status === EngineDefinitionCompilationStatus.Accepted);
const processId = first.definition.ref.definitionKey;
const stored = { ...document, expectedSha256: await sha256(bytes), expectedProcessId: processId, version: 1 };

test("a document whose admission does not finish is not accepted, and its author reads that it was not judged", async () => {
  noVerdicts();
  const reported: unknown[] = [];
  const host = { ...testHost(), reportFailure: (error: unknown) => { reported.push(error); } };
  const result = await compileDefinitionForDeployment({ ...document, host });
  assert.ok(result.status === EngineDefinitionCompilationStatus.Rejected);
  assert.equal(result.complete, false);
  assert.deepEqual(result.diagnostics, [{ code: engineAdmissionNoVerdictCode, element: null, evidence:
    "The engine did not finish checking the model within 10 seconds, so it did not accept it. That is no judgement of the model. " +
    "The check takes long when many Sequence Flows run between the Gateways or Sub-Processes are nested deeply. " +
    "Simplify the model, or send the same one again after 10 minutes; until then it gets this answer." }]);
  assert.deepEqual(reported, [unfinished], "the host's owner is told why");
});

test("the notices of a source need no admission, so none is asked for and none keeps them back", async () => {
  const asked = noVerdicts();
  const read = await readDefinitionNotices(document);
  assert.ok("notices" in read);
  assert.deepEqual([read.notices, read.userTasks], [first.notices, first.userTasks], "what the accepted compilation tells");
  assert.equal(asked.mock.callCount(), 0);
});

test("a stored version whose admission does not finish stays undecided, and registers once one does", async () => {
  const host = testHost();
  const admitting = noVerdicts();
  const undecided = await registerEngineDeployment({ ...stored, host });
  assert.ok(undecided.status === EngineDeploymentStatus.Undecided, undecided.status);
  assert.equal(undecided.failure.code, engineAdmissionNoVerdictCode);
  admitting.mock.restore();
  assert.equal((await registerEngineDeployment({ ...stored, host })).status, EngineDeploymentStatus.Registered);
});

test("a registered version starts although its admission does not finish", async () => {
  const host = testHost();
  assert.equal((await registerEngineDeployment({ ...stored, host })).status, EngineDeploymentStatus.Registered);
  noVerdicts();
  const started = await startBpmnDefinitionVersion({ ...stored, host, processInstanceId: "instance-1", initialVariables: [] });
  assert.equal(started.status, EngineDefinitionStartStatus.Started);
});

test("a start of a version that is not registered stays undecided, and it is the registration that is missing", async () => {
  const host = testHost();
  const start = { ...stored, host, processInstanceId: "instance-1", initialVariables: [] };
  const prepared = await prepareBpmnDefinitionVersionStart(start);
  // The version is compiled as the platform stored it, but nothing registered it.
  assert.ok(prepared.status === EngineDefinitionStartStatus.Rejected);
  assert.equal((await registerEngineDeployment({ ...stored, host, version: 2 })).status, EngineDeploymentStatus.Registered);
  const admitted = await prepareBpmnDefinitionVersionStart({ ...start, version: 2 });
  assert.ok(admitted.status === EngineDefinitionStartStatus.Admitted);
  noVerdicts();
  const ready = await readyBpmnDefinitionVersionStart({ ...start, expectedIntent: admitted.intent, deployment: null });
  assert.ok(ready.status === EngineStartReadinessStatus.Undecided, ready.status);
  assert.equal(ready.failure.code, engineDefinitionNotDeployedCode);
  const again = await prepareBpmnDefinitionVersionStart(start);
  assert.ok(again.status === EngineDefinitionStartStatus.Rejected, again.status);
  assert.equal(again.failure.code, engineDefinitionNotDeployedCode);
  assert.equal(await host.processes.describe(engineDefinitionMessageStartWorkflowId(testPopulation, "instance-1")), null, "and nothing started");
});

test("a start of a version registered with another program names the remedy that helps, although no admission finishes", async () => {
  const host = testHost();
  await deployed({ ...stored, host });
  noVerdicts();
  const changed = { ...stored, host, profile: { ...standardProfile, relations: ["CIB-OP-0016"] }, processInstanceId: "instance-1", initialVariables: [] };
  const refused = await startBpmnDefinitionVersion(changed);
  assert.ok(refused.status === EngineDefinitionStartStatus.Rejected, refused.status);
  assert.equal(refused.failure.code, engineProgramChangedCode);
  assert.equal(await host.processes.describe(engineDefinitionMessageStartWorkflowId(testPopulation, "instance-1")), null);
});

test("a Timer start of a version that is not registered is refused as that, and its stored definition passes for no damaged one", async () => {
  const source = await scenarioBytes("timer-start-event/process.bpmn");
  const timed = { bytes: source, sourceId: "timed", profile: standardProfile, limits };
  const compiled = await compileBpmnDefinition(timed);
  assert.ok(compiled.status === EngineDefinitionCompilationStatus.Accepted);
  const [start] = compiled.capabilities.starts;
  assert.ok(start !== undefined && start.schedule !== null);
  noVerdicts();
  const host = testHost();
  assert.deepEqual(await compileStoredBpmnDefinition({ ...timed, host }), compiled);
  const listed = await listEngineTimerStartOccurrences({ ...timed, host, version: 1, expectedSha256: await sha256(source), expectedByteLength: source.byteLength,
    expectedProcessId: compiled.definition.ref.definitionKey, expectedStarts: compiled.capabilities.starts,
    timerStart: { startEventId: start.startEventId, schedule: start.schedule }, fromEpochMs: 0, limit: 1 });
  assert.ok(listed.status === EngineTimerStartOccurrencesStatus.Rejected, listed.status);
  assert.equal(listed.failure.code, engineDefinitionNotDeployedCode);
});
