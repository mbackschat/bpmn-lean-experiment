/**
 * Product 2's answer for an Integer whose input names no Java class (CIB-LIM-0010, CIB-CFG-0009). No profile defaults a
 * class, since REST, a script or a form hands CIB an `Integer` where the CIB runner hands a `Long`, so a start whose JUEL
 * finds that Integer by Java `equals` stays `unsupported` (`juel.integerCarrier`) through the engine API, as the
 * classless `list-index-of-integer` witness does in the kernel; the same start naming `long` is decided as CIB decides it.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  EngineDefinitionStartStatus,
  EngineOpenWorkStatus,
  engineProcessLocatorForCanonicalProcess,
  observeOpenWork,
  startBpmnDefinitionVersion,
  type EngineBinding,
  type EngineIntegerCarrier,
} from "@bpmn-lean/engine-api";

import { cibProfile, deployed, limits, scenarioBytes, sha256, testHost, testPopulation } from "./support.ts";

const processInstanceId = "Probe_1";

async function start(carrier: EngineIntegerCarrier | null) {
  const host = testHost();
  const bytes = await scenarioBytes("open-rows/juel-core-table/limit-probes.bpmn");
  const request = await deployed({
    host, bytes, sourceId: "limit-probes", expectedSha256: await sha256(bytes), profile: await cibProfile(),
    expectedProcessId: "Process_LimitProbes", version: 1, processInstanceId, limits,
    // The task the probe selects reads `${nums.indexOf(3)}`: a literal `Long` against the start's Integer.
    initialVariables: [
      { name: "nums", value: { kind: "list", value: [{ kind: "integer", value: 3, ...(carrier === null ? {} : { carrier }) }] } },
      { name: "probe", value: { kind: "string", value: "list-index-of-integer" } },
    ] satisfies EngineBinding[],
  });
  return { host, result: await startBpmnDefinitionVersion(request) };
}

test("a classless Integer that Java equals must class is unsupported at a Product 2 start", async () => {
  const { result } = await start(null);
  assert.equal(result.status, EngineDefinitionStartStatus.Rejected);
  if (result.status === EngineDefinitionStartStatus.Rejected) assert.equal(result.failure.code, "juel.integerCarrier");
});

test("the same start naming the class `long` is decided: the literal finds the Integer at index 0", async () => {
  const { host, result } = await start("long");
  assert.equal(result.status, EngineDefinitionStartStatus.Started);
  const work = await observeOpenWork({
    host, locator: engineProcessLocatorForCanonicalProcess(testPopulation, processInstanceId), hostingProcessInstanceId: processInstanceId,
  });
  assert.equal(work.status, EngineOpenWorkStatus.Open);
  if (work.status !== EngineOpenWorkStatus.Open) return;
  assert.deepEqual(work.openUserTasks.map((task) => [task.id.elementId, task.detail.inputs]), [
    // `indexOf` answers a Java `Integer`, which the published input keeps as its class.
    ["UserTask_ListIndexOfInteger", [{ name: "value", value: { kind: "integer", value: 0, carrier: "integer" } }]],
  ]);
});
