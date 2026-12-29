/** Repeated repairs of one failed step, through both local stores and the kernel, which opens a new incident generation at each failure. */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import { IncidentAuditEventFactory, SqliteIncidentAuditRepository } from "@bpmn-lean/platform-audit";
import { incidentAuditSubjectColumns } from "@bpmn-lean/platform-contracts";
import type { PublicProcessInstanceIdentity } from "@bpmn-lean/platform-contracts";
import {
  BpmnEngineGateway,
  BpmnProcessOperationsGateway,
  BpmnProcessWorkGateway,
  DefinitionRegistrationStatus,
  DefinitionStartStatus,
} from "@bpmn-lean/platform-engine-gateway";
import { createMemoryEngineHostRuntime } from "@bpmn-lean/platform-engine-gateway/testing";
import {
  IncidentActionAuditOutboxService,
  IncidentActionReconciliationService,
  IncidentAggregationService,
  IncidentMutationService,
  SqliteIncidentActionRepository,
  SqliteProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import type { IncidentActionRequest, IncidentOperationSubmission } from "@bpmn-lean/platform-operate";

const operator = { actorId: "operator" };
const processId = "Process_Repair";
const elementId = "ServiceTask_Record";
const semanticProfile = "test-incident";
/** A failed run opens an incident at once, which Retry or Cancel resolves, under the schedule admission needs beside it. */
const relations = ["CIB-EXT-0013", "CIB-OP-0009", "CIB-OP-0016"];
const source = new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn"
  id="Definitions_Repair" targetNamespace="https://bpmn-lean.local/platform/incident-generations">
  <bpmn:process id="${processId}" isExecutable="true">
    <bpmn:startEvent id="StartEvent_1"/>
    <bpmn:serviceTask id="${elementId}" implementation="urn:bpmn-lean:effect:probe-v1"
      camunda:delegateExpression="\${bpmnLeanEffectHandler}"/>
    <bpmn:endEvent id="EndEvent_1"/>
    <bpmn:sequenceFlow id="Flow_StartToService" sourceRef="StartEvent_1" targetRef="${elementId}"/>
    <bpmn:sequenceFlow id="Flow_ServiceToEnd" sourceRef="${elementId}" targetRef="EndEvent_1"/>
  </bpmn:process>
</bpmn:definitions>`);

type Submit = (request: IncidentOperationSubmission) => Promise<unknown>;

test("a step that fails again is repaired again and at last cancelled, each action recorded with its generation across restarts", async () => {
  await withPlatform(async (platform) => {
    await platform.fail();
    for (const generation of [1, 2]) {
      assert.deepEqual(await platform.openGenerations(), [generation]);
      assert.equal(await platform.act(`repair-${generation}`, retry(generation)), "committed");
      assert.deepEqual(await platform.openGenerations(), []);
      await platform.fail();
      platform.restart();
      await platform.recover();
    }
    assert.deepEqual(await platform.openGenerations(), [3]);
    assert.equal(await platform.act("give-up", cancel(3)), "committed");
    assert.deepEqual(await platform.openGenerations(), []);
    assert.deepEqual(await platform.recorded(), [
      ["repair-1", "retryIncident", 1, "reserved"],
      ["repair-1", "retryIncident", 1, "committed"],
      ["repair-2", "retryIncident", 2, "reserved"],
      ["repair-2", "retryIncident", 2, "committed"],
      ["give-up", "cancelIncidentProcess", 3, "reserved"],
      ["give-up", "cancelIncidentProcess", 3, "committed"],
    ]);
  });
});

test("an action whose generation is over is refused before anything is stored and never reaches the newer failure", async () => {
  await withPlatform(async (platform) => {
    await platform.fail();
    assert.equal(await platform.act("repair-1", retry(1)), "committed");
    assert.equal(await platform.act("late-while-repaired", retry(1)), "conflict");
    await platform.fail();
    assert.equal(await platform.act("late-retry", retry(1)), "conflict");
    assert.equal(await platform.act("late-cancel", cancel(1)), "conflict");
    assert.equal(await platform.act("too-early", retry(3)), "conflict");

    assert.equal(await platform.act("repair-1", retry(1)), "committed", "a repeat is told what became of the first repair");
    assert.equal(await platform.act("repair-1", retry(2)), "conflict", "one action ID names one generation");
    assert.deepEqual(platform.submitted, ["repair-1"]);
    assert.deepEqual(await platform.openGenerations(), [2]);
    assert.deepEqual((await platform.recorded()).map(([actionId]) => actionId), ["repair-1", "repair-1"]);
  });
});

for (const kind of ["retryIncident", "cancelIncidentProcess"] as const) {
  test(`of two operators on one generation the second ${kind} is rejected, also when the step has failed again before it arrives`, async () => {
    await withPlatform(async (platform) => {
      await platform.fail();
      const second = Promise.withResolvers<void>();
      const waiting = Promise.withResolvers<void>();
      platform.intercept(async (request, submit) => {
        if (request.stimulus.commandId === "second") {
          waiting.resolve();
          await second.promise;
        }
        return submit(request);
      });
      const late = platform.act("second", kind === "retryIncident" ? retry(1) : cancel(1), { actorId: "other-operator" });
      await waiting.promise;
      assert.equal(await platform.act("first", retry(1)), "committed");
      await platform.fail();
      second.resolve();
      assert.equal(await late, "rejected");
      assert.deepEqual(await platform.openGenerations(), [2]);
      assert.deepEqual(await platform.recorded(), [
        ["second", kind, 1, "reserved"],
        ["first", "retryIncident", 1, "reserved"],
        ["first", "retryIncident", 1, "committed"],
        ["second", kind, 1, "rejected"],
      ]);
    });
  });
}

test("a repair whose answer was lost is found again after two later failures", async () => {
  await withPlatform(async (platform) => {
    await platform.fail();
    platform.intercept(async (request, submit) => {
      await submit(request);
      throw new Error("the answer was lost");
    });
    assert.equal(await platform.act("repair-1", retry(1)), "indeterminate");
    platform.intercept((request, submit) => submit(request));
    await platform.fail();
    assert.equal(await platform.act("repair-2", retry(2)), "committed");
    await platform.fail();

    platform.restart();
    await platform.recover();
    assert.equal(await platform.act("repair-1", retry(1)), "committed");
    assert.deepEqual(await platform.openGenerations(), [3]);
    assert.deepEqual((await platform.recorded()).filter(([actionId]) => actionId === "repair-1"), [
      ["repair-1", "retryIncident", 1, "reserved"],
      ["repair-1", "retryIncident", 1, "indeterminate"],
      ["repair-1", "retryIncident", 1, "committed"],
    ]);
  });
});

test("a repair whose answer was lost and yielded in the engine's memory ends as unknown, and the step can be repaired under a new ID", async () => {
  await withPlatform(async (platform) => {
    await platform.fail();
    assert.equal(await platform.act("repair-1", retry(1)), "committed");
    await platform.fail();
    platform.intercept(async (request, submit) => {
      await submit(request);
      throw new Error("the answer was lost");
    });
    assert.equal(await platform.act("repair-2", retry(2)), "indeterminate");
    platform.intercept((request, submit) => submit(request));
    await platform.fail();
    // As many later inputs as the engine remembers of an instance.
    for (let generation = 3; generation < 3 + 1_024; generation += 1) {
      await platform.repairBesideProduct2(generation);
      await platform.fail();
    }

    platform.restart();
    await platform.recover();
    assert.equal(await platform.act("repair-2", retry(2)), "outcomeUnknown");
    assert.deepEqual(await platform.openGenerations(), [1_027]);
    assert.deepEqual((await platform.recorded()).filter(([actionId]) => actionId === "repair-2"), [
      ["repair-2", "retryIncident", 2, "reserved"],
      ["repair-2", "retryIncident", 2, "indeterminate"],
      ["repair-2", "retryIncident", 2, "outcomeUnknown"],
    ]);
    assert.equal(await platform.act("repair-1027", retry(1_027)), "committed");
  });
});

test("a repair that never reached the engine is not applied to the later failure when it is sent again", async () => {
  await withPlatform(async (platform) => {
    await platform.fail();
    platform.intercept(async () => { throw new Error("the engine was not reached"); });
    assert.equal(await platform.act("lost", retry(1)), "indeterminate");
    platform.intercept((request, submit) => submit(request));
    assert.equal(await platform.act("repair-1", retry(1), { actorId: "other-operator" }), "committed");
    await platform.fail();

    platform.restart();
    await platform.recover();
    assert.equal(await platform.act("lost", retry(1)), "outcomeUnknown", "nobody knows that it never arrived");
    assert.deepEqual(await platform.openGenerations(), [2]);
    assert.deepEqual(await platform.recorded(), [
      ["lost", "retryIncident", 1, "reserved"],
      ["lost", "retryIncident", 1, "indeterminate"],
      ["repair-1", "retryIncident", 1, "reserved"],
      ["repair-1", "retryIncident", 1, "committed"],
      ["lost", "retryIncident", 1, "outcomeUnknown"],
    ]);
  });
});

function retry(generation: number): IncidentActionRequest {
  return { kind: "retryIncident", incidentId: incidentId(generation) };
}

function cancel(generation: number): IncidentActionRequest {
  return { kind: "cancelIncidentProcess", processInstanceId: "repaired", incidentId: incidentId(generation) };
}

function incidentId(generation: number) {
  return { effectId: { processInstanceId: "repaired", elementId, activation: 1 }, generation };
}

async function withPlatform(run: (platform: Awaited<ReturnType<typeof startPlatform>>) => Promise<void>): Promise<void> {
  const directory = await mkdtemp(join(tmpdir(), "bpmn-lean-incident-generations-"));
  try {
    const platform = await startPlatform(directory);
    try {
      await run(platform);
    } finally {
      platform.close();
    }
  } finally {
    await rm(directory, { recursive: true });
  }
}

/** One started instance on the kernel in memory, and Product 2's incident services over their two database files. */
async function startPlatform(directory: string) {
  const { host } = createMemoryEngineHostRuntime({ taskQueue: "incident-generations", now: () => 1_000 });
  const sha256 = createHash("sha256").update(source).digest("hex");
  const definitions = new BpmnEngineGateway({
    maxSourceBytes: 1_048_576, parserDeadlineMs: 1_000, host, profileRelations: (id) => id === semanticProfile ? relations : null,
  });
  const version = { bytes: source, resources: [], sourceId: "repair", expectedSha256: sha256, semanticProfile, expectedProcessId: processId, version: 1 };
  assert.equal((await definitions.registerDefinitionVersion(version)).status, DefinitionRegistrationStatus.Registered);
  const started = await definitions.startDefinitionVersion({ ...version, processInstanceId: "repaired", initialVariables: [] });
  assert.equal(started.status, DefinitionStartStatus.Started);
  const locator = new BpmnProcessWorkGateway(host).canonicalLocator("repaired");

  const engine = new BpmnProcessOperationsGateway(host);
  const submitted: string[] = [];
  const submit: Submit = (request) => engine.submitIncidentOperation(request, Infinity);
  let intercepted: (request: IncidentOperationSubmission, submit: Submit) => Promise<unknown> = (request) => submit(request);
  const gateway = {
    observeIncidents: (request: Parameters<typeof engine.observeIncidents>[0]) => engine.observeIncidents(request),
    releaseHeldStep: async () => assert.fail("an incident is no held step"),
    cancelInstance: async () => assert.fail("an incident is not cancelled as an instance"),
    submitIncidentOperation: (request: IncidentOperationSubmission) => {
      submitted.push(request.stimulus.commandId);
      return intercepted(request, submit);
    },
  };
  let events = 0;
  let failures = 0;
  const open = () => {
    const processes = new SqliteProcessInstanceRepository(join(directory, "operate.sqlite"));
    const actions = new SqliteIncidentActionRepository(join(directory, "operate.sqlite"));
    const audit = new SqliteIncidentAuditRepository(join(directory, "audit.sqlite"));
    const outbox = new IncidentActionAuditOutboxService(actions, audit);
    const aggregation = new IncidentAggregationService({ repository: processes, gateway, hasUnrecordedInstances: async () => false, reportUnread: (failure) => assert.fail(failure) });
    const mutations = new IncidentMutationService({
      reportFailure: () => undefined,
      aggregation, repository: actions, gateway, outbox,
      auditEvents: new IncidentAuditEventFactory({
        generateId: () => `event-${events += 1}`,
        now: () => new Date("2026-12-27T00:00:00.000Z"),
      }),
    });
    return {
      processes, actions, audit, aggregation, mutations,
      reconciliation: new IncidentActionReconciliationService(actions, mutations, outbox),
      close: () => { for (const store of [processes, actions, audit]) store.close(); },
    };
  };
  let services = open();
  await services.processes.recordConfirmed({ instance: instance(sha256), locator });

  return {
    submitted,
    intercept: (next: typeof intercepted) => { intercepted = next; },
    /** The step's handler fails technically, which opens the next generation. */
    fail: async () => {
      const failure = await host.processes.arrive(decodeURIComponent(locator.slice("bpmn-process:".length)), {
        kind: "effectResult", commandId: `fail-${failures += 1}`, outcome: { kind: "technicalFailure" },
        occurrence: incidentId(1).effectId,
      });
      assert.equal(failure.outcome, "committed");
    },
    /** A Retry another client of the engine sends. */
    repairBesideProduct2: async (generation: number) => {
      const answer = await submit({
        locator, hostingProcessInstanceId: "repaired",
        stimulus: { kind: "retryIncident", commandId: `beside-${generation}`, incidentId: incidentId(generation) },
      });
      assert.equal((answer as { outcome?: unknown }).outcome, "committed");
    },
    act: async (actionId: string, interaction: IncidentActionRequest, actor = operator) => {
      const result = await services.mutations.submitAuthorized(actor, actionId, interaction);
      return result.kind === "result" ? result.result.state : result.kind;
    },
    openGenerations: async () =>
      (await services.aggregation.currentSnapshot()).incidents.map(({ incident }) => incident.id.generation),
    recorded: async () => {
      assert.deepEqual(await services.actions.listUndeliveredAuditEvents(), []);
      return (await services.audit.search({ limit: 100 }))
        .map(({ event }) => [event.actionId, event.actionKind, incidentAuditSubjectColumns(event).incident_generation, event.outcome]);
    },
    restart: () => {
      services.close();
      services = open();
    },
    recover: async () => {
      const reported: unknown[] = [];
      await services.reconciliation.reconcileAll({ reportFailure: (error) => { reported.push(error); } });
      assert.deepEqual(reported, []);
    },
    close: () => { services.close(); },
  };
}

function instance(sha256: string): PublicProcessInstanceIdentity {
  return {
    processInstanceId: "repaired",
    definition: {
      processId,
      version: 1,
      source: { kind: "bpmnSource", id: "repair", sha256, byteLength: source.byteLength, declaredEncoding: "UTF-8", decodedAs: "UTF-8" },
      semanticProfile,
      startCapabilities: { messageStarts: [], timerStarts: [] },
      sourceOverlay: null,
    },
  };
}
