/**
 * A start that commits nothing because of what it carries: a value or a program the kernel's codec cannot read, a
 * program admission refuses, an input that is no start. Its caller is told so and its Run ends, over the compiled
 * Workflows, Activities and clients (`temporal-stand-in.ts`) as over the memory host. A Run that answered nobody would
 * hold its Workflow ID, and with it the ingress of a population whose own start derives that identity.
 */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import { WithStartWorkflowOperation, WorkflowFailedError, WorkflowNotFoundError } from "@temporalio/client";
import { kernelProfileOptions, readKernelProgram } from "@bpmn-lean/bpmn-source";

import type { CommandResult } from "../src/host-contract.ts";
import type { JsonValue } from "../src/port.ts";
import type { PopulationHost, ProcessHost } from "../src/process-port.ts";
import { TemporalStandIn } from "./temporal-stand-in.ts";
import { createdIngress } from "./fixtures/created-ingress.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const workflows = { ...await load("workflows") as object } as ConstructorParameters<typeof TemporalStandIn>[0]["workflows"];
const { createHostActivities } = await load("activities") as typeof import("../src/activities.ts");
const { PopulationClient, ProcessClient, processInstanceWorkflowId } = await load("client") as typeof import("../src/client.ts");
const { createMemoryProcessHost } = await load("memory-host") as typeof import("../src/memory-host.ts");
const { ChainState } = await load("process-port") as typeof import("../src/process-port.ts");
const { EffectResultKind } = await load("port") as typeof import("../src/port.ts");
const { populationStartedUpdate, RunKind, Scheduling } = await load("protocol") as typeof import("../src/protocol.ts");

const config = { scheduling: Scheduling.Durable, historyEventBudget: null };

async function programOf(bytes: Uint8Array): Promise<JsonValue> {
  const read = await readKernelProgram({ bytes, overlay: null, profile: "test-profile", limits: { maxBytes: 1_048_576, parserDeadlineMs: 5_000 } },
    kernelProfileOptions([]));
  if (read.kind !== "read") throw new Error(`reader refused ${read.code}`);
  return JSON.parse(JSON.stringify(read.program)) as JsonValue;
}
const readable = await programOf(await readFile(new URL("../../../scenarios/message-start-event/process.bpmn", import.meta.url)));
const waiting = await programOf(await readFile(new URL("../../../scenarios/user-task-preserved-notation/process.bpmn", import.meta.url)));
/** Admission refuses a Call nothing carries. */
const unadmitted = await programOf(new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?><bpmn:definitions
  xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:t"><bpmn:process id="Caller" isExecutable="true">
  <bpmn:startEvent id="S"/><bpmn:callActivity id="Call" calledElement="Nowhere"/><bpmn:endEvent id="E"/>
  <bpmn:sequenceFlow id="f" sourceRef="S" targetRef="Call"/><bpmn:sequenceFlow id="g" sourceRef="Call" targetRef="E"/></bpmn:process></bpmn:definitions>`));
const unreadable: JsonValue = { format: "none" };

const unreadableValue: JsonValue = { kind: "integer", value: "7" };
const starting = (variables: readonly JsonValue[]): JsonValue => ({ kind: "start", commandId: "start", instanceId: "I", variables: [...variables] });
const completing = (values: readonly JsonValue[]): JsonValue => ({ kind: "command", commandId: "complete",
  occurrence: { processInstanceId: "I", elementId: "T", activation: 1 }, action: { kind: "completeUserTask", values: [...values] } });
const refusedStarts = [
  { what: "a value the codec cannot read", program: readable, start: starting([{ name: "x", value: unreadableValue }]), outcome: "rejected", code: /^malformed-stimulus: .*Integer expected/u },
  { what: "a program the codec cannot read", program: unreadable, start: starting([]), outcome: "unsupported", code: /^malformed-program: /u },
  { what: "a program admission refuses", program: unadmitted, start: starting([]), outcome: "unsupported", code: /^work\.call\.calledProcessMissing$/u },
  { what: "an input that is no start", program: readable, start: completing([]), outcome: "rejected", code: /^wrong-update$/u },
] as const;

interface Hosts {
  readonly processes: ProcessHost;
  readonly population: PopulationHost;
  /** What a call answers; it throws when nothing is left to happen and the call is still open. */
  readonly ask: <T>(call: () => Promise<T>) => Promise<T>;
  readonly running: (workflowId: string) => Promise<boolean | undefined>;
}

function overTemporal(): Hosts & { readonly temporal: TemporalStandIn } {
  const temporal = new TemporalStandIn({ workflows, activities: createHostActivities({
    effects: async () => ({ kind: EffectResultKind.TechnicalFailure }), scriptTimeoutMs: 1_000,
  }) as unknown as ConstructorParameters<typeof TemporalStandIn>[0]["activities"] });
  createdIngress(temporal, config);
  let calls = 0;
  const ask = async <T>(call: () => Promise<T>): Promise<T> => {
    calls += 1;
    const answered = temporal.as(`client ${String(calls)}`, call);
    let done = false;
    void answered.then(() => { done = true; }, () => { done = true; });
    if (!await temporal.settle(() => done, { limit: 3_000 })) throw new Error("nothing is left to happen and the call has no answer");
    return answered;
  };
  return { temporal, ask, processes: new ProcessClient(temporal.client(), "q"), population: new PopulationClient(temporal.client(), "P", config),
    running: async (workflowId) => temporal.run(workflowId)?.status === "RUNNING" };
}

function inMemory(): Hosts {
  const processes = createMemoryProcessHost({ taskQueue: "q", now: () => 0 });
  return { processes, population: processes.createPopulation("P", config), ask: (call) => call(),
    running: async (workflowId) => (await processes.describe(workflowId))?.chain === ChainState.Running };
}

const hosts = [["over Temporal", overTemporal], ["in memory", inMemory]] as const;
const channel = { kind: "operationMessage", interfaceId: "Interface_ProcessMessages",
  interfaceOperationId: "Operation_ReceiveApprovalRequest", messageId: "Message_ApprovalRequest" };
const publication = (commandId: string) => ({ commandId, address: { channel }, criteria: [], variables: [], mode: "any" });
type Published = Readonly<{ resolution: JsonValue }>;

/** The identity the first deployment's Message start gives the instance `commandId` starts. */
async function startedBy(commandId: string): Promise<string> {
  const { population } = inMemory();
  await population.registerDeployment({ deploymentRequestId: "D", label: null, digest: "digest", program: readable });
  const { resolution } = await population.command("publish", publication(commandId)) as Published;
  const found = /"instanceId":"([^"]+)"/u.exec(JSON.stringify(resolution));
  if (found === null) throw new Error(`no instance started: ${JSON.stringify(resolution)}`);
  return found[1]!;
}

for (const { what, program, start, outcome, code } of refusedStarts) {
  for (const [where, host] of hosts) {
    test(`${what}: the direct start is refused, its Run ends and its Workflow ID stays taken, ${where}`, async () => {
      const { processes, ask, running } = host();
      const answer: CommandResult = await ask(() => processes.start({ workflowId: "W", program, config, start }));
      assert.deepEqual([answer.outcome, answer.revision], [outcome, null]);
      assert.match(answer.code ?? "", code);
      assert.equal(await running("W"), false);
      assert.deepEqual(await ask(() => processes.startVerdict("W")), answer, "whoever asks later is told the same");
      assert.deepEqual(await ask(() => processes.start({ workflowId: "W", program: readable, config, start: starting([]) })),
        { outcome: "rejected", code: "workflow-already-started", revision: null });
      assert.deepEqual(await ask(() => processes.command("W", completing([]))), { outcome: "rejected", code: "workflow-closed", revision: null });
      // A Run whose program is refused ends before it can answer for an instance; one whose start commits nothing answers that it has none.
      const read = ask(() => processes.hostView("W"));
      if (outcome === "unsupported") await assert.rejects(read);
      else assert.equal((await read).view, null);
    });

    test(`${what}: a population whose start derives the refused start's identity is told so and serves on, ${where}`, async () => {
      const { processes, population, ask } = host();
      await ask(() => population.registerDeployment({ deploymentRequestId: "D", label: null, digest: "digest", program: readable }));
      const identity = processInstanceWorkflowId("P", await startedBy("taken"));
      await ask(() => processes.start({ workflowId: identity, program, config, start }));
      const taken = await ask(() => population.command("publish", publication("taken"))) as Published;
      assert.match(JSON.stringify(taken.resolution), /host\.population\.instanceIdentityInUse/u);
      const next = await ask(() => population.command("publish", publication("next"))) as Published;
      assert.match(JSON.stringify(next.resolution), new RegExp(await startedBy("next"), "u"));
    });
  }
}

for (const [where, host] of hosts) {
  test(`a publication whose instance identity a refused start holds is answered so again, and its result is that answer, ${where}`, async () => {
    const { processes, population, ask } = host();
    await ask(() => population.registerDeployment({ deploymentRequestId: "D", label: null, digest: "digest", program: readable }));
    await ask(async () => processes.start({ workflowId: processInstanceWorkflowId("P", await startedBy("taken")), program: unreadable, config, start: starting([]) }));
    const first = await ask(() => population.command("publish", publication("taken")));
    assert.match(JSON.stringify(first), /host\.population\.instanceIdentityInUse/u);
    const again = await ask(() => population.command("publish", publication("taken")));
    assert.deepEqual((again as Published).resolution, (first as Published).resolution);
    assert.deepEqual(await ask(() => population.result("taken")), { kind: "settled", answer: first });
  });
}

test("the Run of a refused start is closed, so nobody ends it again, and one ended before it ran tells its start's caller", async () => {
  const { temporal, processes, ask } = overTemporal();
  await ask(() => processes.start({ workflowId: "W", program: unreadable, config, start: starting([]) }));
  assert.throws(() => { temporal.terminate("W"); }, WorkflowNotFoundError);
  assert.equal(temporal.run("W")?.status, "COMPLETED");
  let told: unknown;
  void temporal.as("a caller", () => processes.start({ workflowId: "V", program: unreadable, config, start: starting([]) })).catch((error: unknown) => { told = error; });
  assert.ok(await temporal.settle(() => temporal.run("V") !== undefined));
  temporal.terminate("V");
  assert.ok(await temporal.settle(() => told !== undefined, { limit: 3_000 }));
  assert.ok(told instanceof Error);
  await assert.rejects(ask(() => temporal.client().workflow.getHandle("V").result()), WorkflowFailedError);
});

for (const [where, host] of hosts) {
  test(`a later input whose value the codec cannot read is refused and the instance goes on, ${where}`, async () => {
    const { processes, ask, running } = host();
    assert.equal((await ask(() => processes.start({ workflowId: "W", program: waiting, config, start: starting([]) }))).outcome, "committed");
    const answer = await ask(() => processes.command("W", completing([{ name: "x", value: unreadableValue }])));
    assert.deepEqual([answer.outcome, answer.revision], ["rejected", null]);
    assert.match(answer.code ?? "", /^malformed-stimulus: .*Integer expected/u);
    assert.equal(await running("W"), true);
  });
}

for (const [where, host] of hosts) {
  test(`a population refuses a deployment and a command the codec cannot read, and serves on, ${where}`, async () => {
    const { population, ask } = host();
    const refusal = async (call: () => Promise<unknown>) => (await ask(call) as { readonly refused?: string }).refused ?? "";
    assert.match(await refusal(() => population.registerDeployment({ deploymentRequestId: "bad", label: null, digest: "bad", program: unreadable })), /^malformed-program: program: codec\.malformed/u);
    assert.deepEqual(await ask(() => population.registerDeployment({ deploymentRequestId: "D", label: null, digest: "digest", program: readable })).then((answer) =>
      "deploymentId" in answer ? answer.deploymentId : answer), 1, "the refused request took no ordinal");
    assert.match(await refusal(() => population.command("publish", { ...publication("bad"), variables: [{ name: "x", value: unreadableValue }] })), /^malformed-command: .*Integer expected/u);
    assert.match(JSON.stringify(await ask(() => population.command("publish", publication("next")))), new RegExp(await startedBy("next"), "u"));
  });
}

for (const [where, host] of hosts) {
  test(`a command with a number no value can hold is refused, whether its identifier is free, in flight or settled, ${where}`, async () => {
    const { population, ask } = host();
    await ask(() => population.registerDeployment({ deploymentRequestId: "D", label: null, digest: "digest", program: readable }));
    const outside = { kind: "double", bits: "9223372036854775808" };
    const sent = (commandId: string, over: Readonly<Record<string, JsonValue>>) =>
      population.command("publish", { ...publication(commandId), ...over }) as Promise<{ readonly refused?: string }>;
    const refusal = /^malformed-command: .*codec\.valueOutsideDomain/u;
    const outsideVariable = { variables: [{ name: "x", value: outside }] };
    assert.match((await ask(() => sent("next", outsideVariable))).refused ?? "", refusal);
    assert.match((await ask(() => sent("nobody", { address: { name: "unheard" }, payload: outside }))).refused ?? "", refusal);
    assert.deepEqual(await ask(() => population.result("next")), { kind: "unknown" });
    const [answered, beside] = await ask(() => Promise.all([sent("next", {}), sent("next", outsideVariable)]));
    assert.match(JSON.stringify(answered), new RegExp(await startedBy("next"), "u"));
    assert.match(beside.refused ?? "", refusal);
    const settled = await ask(() => population.result("next"));
    assert.match((await ask(() => sent("next", outsideVariable))).refused ?? "", refusal);
    assert.deepEqual(await ask(() => population.result("next")), settled);
  });
}

for (const [what, program, failure] of [["cannot read", unreadable, /malformed-program: .*codec\.malformed/u], ["refuses", unadmitted, /work\.call\.calledProcessMissing/u]] as const) {
  test(`a continued Run whose program this version ${what} keeps its instance: the Workflow Task fails until a version takes it`, async () => {
    const { temporal } = overTemporal();
    temporal.begin("runProcess", { workflowId: "W", args: [{ kind: RunKind.Continue, program, config, population: null, state: {},
      cursor: { revision: 1, sourceTypes: [] }, holds: { issued: 0, keys: "", open: [], line: [] }, halt: null,
      carry: { registeredAddresses: [], deliveries: [], emits: [], inputs: [], startOutcome: null } }] }, null);
    await temporal.settle();
    assert.equal(temporal.run("W")?.status, "RUNNING");
    assert.match(String(temporal.run("W")?.taskFailure), failure);
  });
}

for (const [what, program, code] of [["cannot read", unreadable, /^malformed-program: /u], ["refuses", unadmitted, /^work\.call\.calledProcessMissing$/u]] as const) {
  test(`a population start whose program the Run ${what} fails with the reason, asked again after its end too`, async () => {
    const { temporal, ask } = overTemporal();
    const client = temporal.client();
    // The arguments the `startPopulation` Activity sends.
    const started = () => client.workflow.executeUpdateWithStart(populationStartedUpdate, { startWorkflowOperation: new WithStartWorkflowOperation("runProcess", {
      workflowId: "W", taskQueue: "q", workflowIdConflictPolicy: "USE_EXISTING", workflowIdReusePolicy: "REJECT_DUPLICATE",
      args: [{ kind: RunKind.PopulationStart, program, config, population: { population: "P", deploymentId: 1 }, request: {} }],
    }) });
    const { outcome, handOver } = await ask(started) as unknown as Readonly<{ outcome: Readonly<{ kind: string; failure: Readonly<{ tag: string; code: string }> }>; handOver: unknown }>;
    assert.equal(handOver, null);
    assert.deepEqual([outcome.kind, outcome.failure.tag], ["failed", "unsupported"]);
    assert.match(outcome.failure.code, code);
    assert.equal(temporal.run("W")?.status, "COMPLETED");
    assert.deepEqual(JSON.parse((temporal.peek("W", "populationStartOutcome", 0) as { text: string }).text), outcome);
    assert.deepEqual(temporal.run("W")?.closed, { value: { kind: "refused", code: outcome.failure.code, populationStart: outcome } });
  });
}
