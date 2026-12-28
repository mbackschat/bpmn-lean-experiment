/**
 * What the engine API answers when the admission of a program does not finish: a document is not accepted and not judged,
 * a stored version stays undecided, and one whose registered program is the very same starts all the same.
 */
import assert from "node:assert/strict";
import { afterEach, mock, test } from "node:test";

import {
  EngineDefinitionCompilationStatus,
  EngineDefinitionStartStatus,
  EngineDeploymentStatus,
  EngineStartReadinessStatus,
  compileBpmnDefinition,
  compileDefinitionForDeployment,
  compileStoredBpmnDefinition,
  engineAdmissionNoVerdictCode,
  prepareBpmnDefinitionVersionStart,
  readyBpmnDefinitionVersionStart,
  registerEngineDeployment,
  startBpmnDefinitionVersion,
} from "@bpmn-lean/engine-api";

import { limits, scenarioBytes, sha256, standardProfile, testHost } from "./support.ts";

const { AdmissionTookTooLong, admissionLimits, engineAdmission } =
  await import(new URL("../dist/admission-service.js", import.meta.url).href) as typeof import("../src/admission-service.ts");

const unfinished = new AdmissionTookTooLong(admissionLimits);
/** From now on no admission finishes, as for a program whose check takes too long. */
const noVerdicts = () => mock.method(engineAdmission, "admit", async (...[, , report]: Parameters<typeof engineAdmission.admit>) => {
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
  assert.equal((await compileStoredBpmnDefinition({ ...document, host, version: 1 })).status, EngineDefinitionCompilationStatus.Accepted);
});

test("without a registration of the same version and program, a start stays undecided", async () => {
  const host = testHost();
  const start = { ...stored, host, processInstanceId: "instance-1", initialVariables: [] };
  const prepared = await prepareBpmnDefinitionVersionStart(start);
  // The version is compiled as the platform stored it, but nothing registered it.
  assert.ok(prepared.status === EngineDefinitionStartStatus.Rejected);
  assert.equal((await registerEngineDeployment({ ...stored, host, version: 2 })).status, EngineDeploymentStatus.Registered);
  const admitted = await prepareBpmnDefinitionVersionStart({ ...start, version: 2 });
  assert.ok(admitted.status === EngineDefinitionStartStatus.Admitted);
  noVerdicts();
  const ready = await readyBpmnDefinitionVersionStart({ ...start, expectedIntent: admitted.intent });
  assert.ok(ready.status === EngineStartReadinessStatus.Undecided, ready.status);
  assert.equal(ready.failure.code, engineAdmissionNoVerdictCode);
});
