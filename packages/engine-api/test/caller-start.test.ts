/**
 * Starts of a version whose Calls name processes of other deployments: each runs the program the version registered, with the called
 * process of then, whatever its document compiles to alone and whatever was deployed since.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  EngineDefinitionCompilationStatus, EngineDefinitionMessageStartStatus, EngineDefinitionScheduleStatus, EngineDefinitionStartStatus, EngineTimerStartOccurrencesStatus,
  compileStoredBpmnDefinition, createBpmnDefinitionSchedule, engineDefinitionMessageStartWorkflowId, engineDefinitionScheduleId, engineDeploymentScope, engineProcessWorkflowId,
  listEngineTimerStartOccurrences, prepareBpmnDefinitionMessageStart, prepareBpmnDefinitionVersionStart, startBpmnDefinitionMessageStart, startBpmnDefinitionVersion,
  EngineMessagePublicationMode, EnginePopulationCommandStatus, EnginePopulationResolutionKind, publishEngineMessage, startPreparedBpmnDefinitionVersion, type EngineDeploymentRequest, type EngineHost,
} from "@bpmn-lean/engine-api";
import { processInstanceWorkflowId } from "@bpmn-lean/temporal-host/host";

import { check, document, order, version } from "./caller-models.ts";
import { deployed, servesEverything, testHost, testPopulation } from "./support.ts";

const startOf = (request: EngineDeploymentRequest, processInstanceId = "I") => ({ ...request, processInstanceId, initialVariables: [] });
const codeOf = (answer: object): unknown => "failure" in answer ? (answer.failure as { readonly code: string }).code : answer;

/** The waits of the instance under `workflowId`, each with the version of the called process it stands in, `null` in its own. */
async function waits(host: EngineHost, workflowId: string): Promise<unknown[]> {
  const { view } = await host.processes.hostView(workflowId);
  return view!.openWaits.map(({ id, definition }) => {
    const called = definition as { readonly key: string; readonly version: number; readonly deployment: number } | undefined;
    return [id.elementId, called === undefined ? null : [called.key, called.version, called.deployment]];
  });
}

/** Completes the caller's own User Task of the instance under `workflowId`, after which the instance makes its Call. */
async function complete(host: EngineHost, workflowId: string): Promise<void> {
  const [own] = (await host.processes.hostView(workflowId)).view!.openWaits;
  const result = await host.processes.command(workflowId, { kind: "command", commandId: "complete", occurrence: { ...own!.id }, action: { kind: "completeUserTask", values: [] } });
  assert.equal(result.outcome, "committed", JSON.stringify(result));
}

/** A host with version 1 of the called process, then the caller, then version 2 of the called process. */
async function calledOnceMore(start: "none" | "timer" | "message", now?: () => number) {
  const host = testHost(undefined, now);
  await deployed(await check(host, 1));
  const request = await deployed(await version(host, "Order", 1, document("Order", { target: "t:Check" }, "T", start)));
  await deployed(await check(host, 2));
  return { host, request };
}

test("a direct start of a caller runs into the called process it was deployed with, and sent again it is the same start", async () => {
  const { host, request } = await calledOnceMore("none");
  const started = await startBpmnDefinitionVersion(startOf(request));
  assert.equal(started.status, EngineDefinitionStartStatus.Started, JSON.stringify(started));
  assert.deepEqual(await startBpmnDefinitionVersion(startOf(request)), { ...started, found: true });
  const workflowId = engineProcessWorkflowId(testPopulation, "I");
  assert.deepEqual(await waits(host, workflowId), [["T", null]]);
  await complete(host, workflowId);
  assert.deepEqual(await waits(host, workflowId), [["T1", ["Check", 1, 1]]]);
});

test("a prepared start of a caller keeps its intent while newer called processes are deployed", async () => {
  const { host, request } = await calledOnceMore("none");
  const prepared = await prepareBpmnDefinitionVersionStart(startOf(request));
  assert.ok(prepared.status === EngineDefinitionStartStatus.Admitted, JSON.stringify(prepared));
  await deployed(await check(host, 3));
  const started = await startPreparedBpmnDefinitionVersion({ ...startOf(request), expectedIntent: prepared.intent, deployment: prepared.deployment });
  assert.equal(started.status, EngineDefinitionStartStatus.Started, JSON.stringify(started));
});

test("a caller that is not registered, or whose registered program is lost, starts nothing and says so", async () => {
  const host = testHost();
  await deployed(await check(host, 1));
  const request = await order(host, 1);
  assert.equal(codeOf(await startBpmnDefinitionVersion(startOf(request))), "definition-not-deployed");
  await deployed(request);
  const lost = { ...host, population: { ...host.population, registered: async () => null } };
  assert.equal(codeOf(await startBpmnDefinitionVersion({ ...startOf(request), host: lost })), "host.population.deploymentLost");
  assert.equal(await host.processes.describe(engineProcessWorkflowId(testPopulation, "I")), null);
});

test("what only the called process needs from the host keeps its caller from starting where it is not served", async () => {
  const host = testHost();
  const waiting = new TextDecoder().decode(document("Check")).replace(`<userTask id="T"/>`,
    `<intermediateCatchEvent id="T"><timerEventDefinition><timeDuration>PT1H</timeDuration></timerEventDefinition></intermediateCatchEvent>`);
  await deployed(await version(host, "Check", 1, new TextEncoder().encode(waiting)));
  const request = await deployed(await order(host, 1));
  const unserving = { ...host, served: { ...servesEverything, timers: false } };
  assert.equal(codeOf(await startBpmnDefinitionVersion({ ...startOf(request), host: unserving })), "host.timers");
  assert.equal((await startBpmnDefinitionVersion(startOf(request))).status, EngineDefinitionStartStatus.Started);
});

/** What the platform reads of a stored caller: its own document's start Events. */
async function stored(request: EngineDeploymentRequest) {
  const compiled = await compileStoredBpmnDefinition(request);
  assert.ok(compiled.status === EngineDefinitionCompilationStatus.Accepted, JSON.stringify(compiled));
  const { starts } = compiled.capabilities;
  assert.equal(starts.length, 1);
  return { start: starts[0]!, expectedStarts: starts, expectedByteLength: request.bytes.byteLength };
}

test("a Message start of a caller runs into the called process it was deployed with", async () => {
  const { host, request } = await calledOnceMore("message");
  const { start, ...expected } = await stored(request);
  assert.ok(start.trigger.kind === "message");
  const workflowId = engineDefinitionMessageStartWorkflowId(testPopulation, "I");
  const selected = { ...request, ...expected, messageStart: { startEventId: start.startEventId, channel: start.trigger.channel },
    processInstanceId: "I", commandId: "publication", workflowId };
  const prepared = await prepareBpmnDefinitionMessageStart(selected);
  assert.ok(prepared.status === EngineDefinitionMessageStartStatus.Admitted, JSON.stringify(prepared));
  const deployment = await engineDeploymentScope(host, { ref: { definitionKey: "Order", version: 1, sha256: request.expectedSha256 }, profile: request.profile.id, sourceOverlay: null });
  assert.ok(!("code" in deployment));
  assert.deepEqual(await startBpmnDefinitionMessageStart({ ...selected, expectedIntent: prepared.intent, deployment }), { status: EngineDefinitionMessageStartStatus.Started });
  await complete(host, workflowId);
  assert.deepEqual(await waits(host, workflowId), [["T1", ["Check", 1, 1]]]);
});

test("a Message published to a version of a caller starts it into the called process it was deployed with", async () => {
  const { host, request } = await calledOnceMore("message");
  const { start } = await stored(request);
  assert.ok(start.trigger.kind === "message");
  const definition = { kind: "version", definition: { ref: { definitionKey: "Order", version: 1, sha256: request.expectedSha256 }, profile: request.profile.id, sourceOverlay: null } } as const;
  const answer = await publishEngineMessage({ host, commandId: "publication", message: { kind: "channel", channel: start.trigger.channel }, definition,
    criteria: [], payload: null, variables: [], businessKey: null, mode: EngineMessagePublicationMode.StartOnly });
  assert.ok(answer.status === EnginePopulationCommandStatus.Resolved && answer.result.resolution.kind === EnginePopulationResolutionKind.FanOut, JSON.stringify(answer));
  const [entry] = answer.result.resolution.entries;
  assert.ok(entry?.kind === "started", JSON.stringify(entry));
  assert.deepEqual([entry.deploymentId, entry.version], [2, 1]);
  const workflowId = processInstanceWorkflowId(testPopulation, entry.processInstanceId);
  await complete(host, workflowId);
  assert.deepEqual(await waits(host, workflowId), [["T1", ["Check", 1, 1]]]);
});

test("a caller's Timer start lists its occurrences, is scheduled and fires into the called process it was deployed with", async () => {
  let now = 1_000;
  const { host, request } = await calledOnceMore("timer", () => now);
  const { start, ...expected } = await stored(request);
  const selected = { ...request, ...expected, timerStart: { startEventId: start.startEventId, schedule: start.schedule! } };
  const listed = await listEngineTimerStartOccurrences({ ...selected, fromEpochMs: 0, limit: 3 });
  assert.ok(listed.status === EngineTimerStartOccurrencesStatus.Listed, JSON.stringify(listed));
  const [{ dueAtEpochMs, processInstanceId }] = listed.occurrences as readonly [{ dueAtEpochMs: number; processInstanceId: string }];
  assert.equal(listed.occurrences.length, 1);
  const scheduleId = engineDefinitionScheduleId({ processId: "Order", version: 1, scheduleId: "s" });
  assert.deepEqual(await createBpmnDefinitionSchedule({ ...selected, scheduleId, dueAtEpochMs }), { status: EngineDefinitionScheduleStatus.Pending, paused: false });
  now = dueAtEpochMs;
  await host.schedules.fire(scheduleId);
  const workflowId = processInstanceWorkflowId(testPopulation, processInstanceId);
  await complete(host, workflowId);
  assert.deepEqual(await waits(host, workflowId), [["T1", ["Check", 1, 1]]]);
});
