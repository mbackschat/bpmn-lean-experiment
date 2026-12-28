/**
 * Hosted witness that a model whose check takes 40 s of processor time holds up nobody: while the engine API judges it for
 * an upload and for a stored version, another model is deployed and a waiting instance gets its Message. The model gets the
 * documented answer, nothing of it is registered, and no Workflow Task of the population's ingress fails or runs out of time.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";

import {
  EngineDefinitionCompilationStatus,
  EngineDefinitionStartStatus,
  EngineDeploymentStatus,
  EngineMessagePublicationMode,
  EnginePopulationCommandStatus,
  EnginePopulationResolutionKind,
  compileDefinitionForDeployment,
  createEngineHostRuntime,
  engineAdmissionNoVerdictCode,
  publishEngineMessage,
  registerEngineDeployment,
  startBpmnDefinitionVersion,
  type EngineHostRuntime,
} from "@bpmn-lean/engine-api";
import { servesEverything } from "@bpmn-lean/engine-api/testing";
import { admissionLimits, programAdmission } from "@bpmn-lean/temporal-host/admission";
import { setUpEnginePopulation } from "@bpmn-lean/temporal-host/client";
import { chainHistories, createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";
import { createHostWorker } from "@bpmn-lean/temporal-host/worker";

import { meshedDocument } from "../../temporal-host/test/fixtures/programs.ts";
import { cibProfile, deployed, limits, scenarioBytes, sha256, standardProfile } from "./support.ts";

const { populationIngressWorkflowId } = await import(new URL("../../temporal-host/dist/population-address.js", import.meta.url).href) as
  typeof import("../../temporal-host/src/population-address.ts");

/** A request is answered within this time after the server took it (`platform/apps/server/README.md`). */
const requestMs = 30_000;

const taskQueue = `bpmn-lean-engine-api-slow-admission-${randomUUID()}`;

let environment: Awaited<ReturnType<typeof createCachedLocalEnvironment>>;
let worker: Awaited<ReturnType<typeof createHostWorker>>;
let running: Promise<void>;
let runtime: EngineHostRuntime;

before(async () => {
  environment = await createCachedLocalEnvironment({
    identity: "bpmn-lean-engine-api-slow-admission",
    downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)),
  });
  worker = await createHostWorker({ connection: environment.nativeConnection, taskQueue, scriptTimeoutMs: 1_000, effects: [] });
  running = worker.run();
  await setUpEnginePopulation(environment.client, taskQueue);
  runtime = createEngineHostRuntime({
    address: environment.address, tls: null, namespace: environment.namespace ?? "default", connectTimeoutMs: 10_000,
    served: servesEverything, taskQueue, reportFailure: () => undefined,
  });
}, { timeout: 60_000 });

after(async () => {
  await runtime.close();
  worker.shutdown();
  await running;
  await environment.teardown();
}, { timeout: 60_000 });

/** The document `bytes` holds, as the platform uploads it and as it registers the version it stored. */
async function version(bytes: Uint8Array, processId: string, profile: typeof standardProfile) {
  const document = { host: runtime.host, bytes, sourceId: processId, profile, limits: { ...limits, parserDeadlineMs: 5_000 } };
  return { document, stored: { ...document, expectedSha256: await sha256(bytes), expectedProcessId: processId, version: 1 } };
}

test("while a model is checked for as long as a check may take, another one is deployed and a waiting instance gets its Message", { timeout: 120_000 }, async (context) => {
  const profile = await cibProfile();
  const orders = await version(await scenarioBytes("open-rows/message-correlation-criteria/order-confirmation.bpmn"), "Process_OrderConfirmation", profile);
  const intake = await version(await scenarioBytes("open-rows/message-start-population/confirmation-intake.bpmn"), "Process_ConfirmationIntake", profile);
  const dense = await version(meshedDocument(28, "Dense"), "Dense", standardProfile);
  await deployed(orders.stored);
  const orderId = { kind: "string", value: "A-1" } as const;
  const started = await startBpmnDefinitionVersion({ ...orders.stored, processInstanceId: "order-a", initialVariables: [{ name: "orderId", value: orderId }] });
  assert.equal(started.status, EngineDefinitionStartStatus.Started);

  // Only a check under way can hold up another: until the dense model's has begun, the small one might be judged before it.
  const { promise: checking, resolve: began } = Promise.withResolvers<void>();
  const admit = programAdmission.admit.bind(programAdmission);
  context.mock.method(programAdmission, "admit", (...given: Parameters<typeof admit>) => {
    const verdict = admit(...given);
    if (JSON.stringify(given[0]).includes('"Dense"')) began();
    return verdict;
  });
  let denseAnswered = false;
  const timed = async <T>(what: string, work: () => Promise<T>) => {
    const from = performance.now();
    const answer = await work();
    const tookMs = Math.round(performance.now() - from);
    context.diagnostic(`${what}: ${String(tookMs)} ms`);
    return { answer, tookMs, meanwhile: !denseAnswered };
  };
  const denseAnswers = timed("the dense model's answers", () =>
    Promise.all([compileDefinitionForDeployment(dense.document), registerEngineDeployment(dense.stored)])).finally(() => { denseAnswered = true; });
  await Promise.race([checking, denseAnswers]);

  const [deployment, message] = await Promise.all([
    timed("the small model's deployment", async () => {
      assert.equal((await compileDefinitionForDeployment(intake.document)).status, EngineDefinitionCompilationStatus.Accepted);
      return (await registerEngineDeployment(intake.stored)).status;
    }),
    timed("the Message", () => publishEngineMessage({ host: runtime.host, commandId: randomUUID(), message: { kind: "name", name: "order-confirmed" },
      definition: null, criteria: [{ target: { kind: "processVariable", name: "orderId" }, expected: orderId }], payload: null, variables: [],
      businessKey: null, mode: EngineMessagePublicationMode.ExecutionsOnly })),
  ]);
  assert.equal(deployment.answer, EngineDeploymentStatus.Registered);
  assert.ok(message.answer.status === EnginePopulationCommandStatus.Resolved, message.answer.status);
  const { resolution } = message.answer.result;
  assert.ok(resolution.kind === EnginePopulationResolutionKind.Committed, resolution.kind);
  assert.equal(resolution.target.processInstanceId, "order-a");
  // The README promises that other requests are answered while a check runs, and a check runs for `runMs` at most.
  for (const { tookMs, meanwhile } of [deployment, message]) {
    assert.ok(meanwhile, "answered while the dense model was checked");
    assert.ok(tookMs < admissionLimits.runMs, `${String(tookMs)} ms`);
  }

  const { answer: [uploaded, registered], tookMs } = await denseAnswers;
  assert.ok(uploaded.status === EngineDefinitionCompilationStatus.Rejected, uploaded.status);
  assert.deepEqual(uploaded.diagnostics.map(({ code }) => code), [engineAdmissionNoVerdictCode]);
  assert.ok(registered.status === EngineDeploymentStatus.Undecided, registered.status);
  assert.equal(registered.failure.code, engineAdmissionNoVerdictCode);
  assert.ok(tookMs < requestMs, `${String(tookMs)} ms`);
  const deployments = await runtime.host.population.deployments();
  assert.equal(deployments.length, 2);
  assert.ok(!JSON.stringify(deployments).includes('"Dense"'), "nothing of the dense model is registered");

  const events = (await chainHistories(environment.client, populationIngressWorkflowId(taskQueue))).flatMap((history) => history.events);
  assert.ok(events.some((event) => event.workflowTaskCompletedEventAttributes != null));
  assert.deepEqual(events.flatMap(({ eventId, workflowTaskFailedEventAttributes: failed, workflowTaskTimedOutEventAttributes: timedOut }) =>
    failed == null && timedOut == null ? [] : [`${String(eventId)} ${failed?.failure?.message ?? "timed out"}`]), []);
});
