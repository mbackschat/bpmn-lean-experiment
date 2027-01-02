/** Repeated repairs of one failed step, through both local stores and the kernel, which opens a new incident generation at each failure. */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { mkdtemp, readdir, readFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

import { IncidentAuditEventFactory, IncidentAuditSearchService, SqliteIncidentAuditRepository } from "@bpmn-lean/platform-audit";
import { decodePublicIncidentSnapshot, incidentAuditSubjectColumns, withoutPerson } from "@bpmn-lean/platform-contracts";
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
import { createStderrInternalFailureReporter } from "@bpmn-lean/platform-server";

const operator = { actorId: "operator" };
const processId = "Process_Repair";
const elementId = "ServiceTask_Record";
const semanticProfile = "test-incident";
/** A failed run opens an incident at once, which Retry or Cancel resolves, under the schedule admission needs beside it. */
const relations = ["CIB-EXT-0013", "CIB-OP-0009", "CIB-OP-0016"];
const model = (step: string) => new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn"
  id="Definitions_Repair" targetNamespace="https://bpmn-lean.local/platform/incident-generations">
  <bpmn:process id="${processId}" isExecutable="true">
    <bpmn:startEvent id="StartEvent_1"/>
    <bpmn:serviceTask id="${elementId}" implementation="urn:bpmn-lean:effect:probe-v1"
      camunda:delegateExpression="\${bpmnLeanEffectHandler}">${step}</bpmn:serviceTask>
    <bpmn:endEvent id="EndEvent_1"/>
    <bpmn:sequenceFlow id="Flow_StartToService" sourceRef="StartEvent_1" targetRef="${elementId}"/>
    <bpmn:sequenceFlow id="Flow_ServiceToEnd" sourceRef="${elementId}" targetRef="EndEvent_1"/>
  </bpmn:process>
</bpmn:definitions>`);

/** The step is given the variable, a text of the model and a number, by names and values that are easy to find again. */
const inputs = `<bpmn:extensionElements><camunda:inputOutput>
  <camunda:inputParameter name="secretCustomer">\${secretOrder}</camunda:inputParameter>
  <camunda:inputParameter name="secretNote">secret-in-the-model</camunda:inputParameter>
  <camunda:inputParameter name="secretThird">secret-third</camunda:inputParameter>
</camunda:inputOutput></bpmn:extensionElements>`;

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

test("while another program holds the history's file, an action waits for one delivery and a start for one, however many actions are open", async () => {
  await withPlatform(async (platform) => {
    await platform.fail();
    platform.holdHistory();
    platform.intercept(async () => { throw new Error("the answer was lost"); });
    for (const [index, actionId] of ["first", "second", "third"].entries()) {
      assert.equal(await platform.act(actionId, retry(1)), "indeterminate");
      assert.equal(platform.deliveries(), index + 1, actionId);
    }
    await platform.recover();
    assert.equal(platform.submitted.length, 6, "the start asks for all three again");
    assert.equal(platform.deliveries(), 4);

    platform.freeHistory();
    platform.intercept(async (request, submit) => await submit(request));
    assert.equal(await platform.act("first", retry(1)), "committed");
    assert.equal((await platform.recorded()).filter(([actionId]) => actionId === "first").length, 3, "nothing is lost");
  });
});

for (const kind of ["retryIncident", "cancelIncidentProcess"] as const) {
  test(`of two operators on one generation the second ${kind} is rejected, also when the step has failed again before it arrives`, async () => {
    await withPlatform(async (platform) => {
      await platform.fail();
      // Both are stored before either reaches the engine, the Retry first: none is taken once a cancellation is under way.
      const holds = (["first", "second"] as const).map((actionId) => ({ actionId, came: Promise.withResolvers<void>(), goes: Promise.withResolvers<void>() }));
      const [first, second] = holds as [typeof holds[number], typeof holds[number]];
      platform.intercept(async (request, submit) => {
        const held = holds.find(({ actionId }) => actionId === request.stimulus.commandId)!;
        held.came.resolve();
        await held.goes.promise;
        return submit(request);
      });
      const early = platform.act("first", retry(1));
      await first.came.promise;
      const late = platform.act("second", kind === "retryIncident" ? retry(1) : cancel(1), { actorId: "other-operator" });
      await second.came.promise;
      first.goes.resolve();
      assert.equal(await early, "committed");
      await platform.fail();
      second.goes.resolve();
      assert.equal(await late, "rejected");
      assert.deepEqual(await platform.openGenerations(), [2]);
      assert.deepEqual(await platform.recorded(), [
        ["first", "retryIncident", 1, "reserved"],
        ["second", kind, 1, "reserved"],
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

test("a step with input values is repaired and cancelled as any other, and neither a value nor a name of one gets out of the engine", async () => {
  for (const [last, interaction] of [["retry-2", retry(2)], ["cancel-2", cancel(2)]] as const) {
    await withPlatform(async (platform) => {
      const given = await platform.givenToStep();
      assert.equal(JSON.stringify(given).split("secret-in-the-start").length, 2);
      await platform.fail();
      const { incidents, unsupportedIncidents } = await platform.list();
      assert.deepEqual([incidents.map(({ incident }) => incident.effect.withheldInputs), unsupportedIncidents], [[3], undefined]);
      assert.deepEqual(incidents[0]?.availableInteractions, [retry(1), cancel(1)]);
      platform.intercept(async (request, submit) => {
        await submit(request);
        throw new Error("the answer was lost");
      });
      assert.equal(await platform.act("retry-1", retry(1)), "indeterminate");
      platform.intercept((request, submit) => submit(request));
      assert.deepEqual(await platform.givenToStep(), given, "a Retry sends the same values again");
      await platform.fail();
      assert.equal(await platform.act("retry-1", retry(1)), "committed");
      assert.equal(await platform.act(last, interaction), "committed");
      assert.deepEqual(await platform.openGenerations(), []);
      const recorded = await platform.recorded();
      assert.deepEqual(recorded.map(([, , , outcome]) => outcome), ["reserved", "indeterminate", "committed", "reserved", "committed"]);
      const stored = await platform.storedBytes();
      assert.ok(platform.lines.length > 0 && stored.filter((bytes) => bytes.includes(elementId)).length >= 2, "there is something to look through");
      for (const text of [JSON.stringify([incidents, recorded, platform.submitted]), ...platform.lines, ...stored]) assert.doesNotMatch(text, /secret/iu);
    }, inputs);
  }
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

async function withPlatform(run: (platform: Awaited<ReturnType<typeof startPlatform>>) => Promise<void>, step = ""): Promise<void> {
  const directory = await mkdtemp(join(tmpdir(), "bpmn-lean-incident-generations-"));
  try {
    const platform = await startPlatform(directory, model(step));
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
async function startPlatform(directory: string, source: Uint8Array) {
  const { host } = createMemoryEngineHostRuntime({ taskQueue: "incident-generations", now: () => 1_000 });
  const sha256 = createHash("sha256").update(source).digest("hex");
  const definitions = new BpmnEngineGateway({
    maxSourceBytes: 1_048_576, host, profileRelations: (id) => id === semanticProfile ? relations : null,
  });
  const version = { bytes: source, resources: [], sourceId: "repair", expectedSha256: sha256, semanticProfile, expectedProcessId: processId, version: 1 };
  assert.equal((await definitions.registerDefinitionVersion(version)).status, DefinitionRegistrationStatus.Registered);
  const started = await definitions.startDefinitionVersion({ ...version, processInstanceId: "repaired", initialVariables: [{ name: "secretOrder", value: { kind: "string", value: "secret-in-the-start" } }] });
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
  let deliveries = 0;
  let held: DatabaseSync | undefined;
  const lines: string[] = [];
  const log = createStderrInternalFailureReporter((line) => { lines.push(line); });
  const open = () => {
    const processes = new SqliteProcessInstanceRepository(join(directory, "operate.sqlite"));
    const actions = new SqliteIncidentActionRepository(join(directory, "operate.sqlite"));
    const audit = new SqliteIncidentAuditRepository(join(directory, "audit.sqlite"), 1);
    const outbox = new IncidentActionAuditOutboxService(actions, { record: async (item) => { deliveries += held === undefined ? 0 : 1; return await audit.record(item); } });
    const aggregation = new IncidentAggregationService({ repository: processes, gateway, hasUnrecordedInstances: async () => false, reportUnread: (failure) => assert.fail(failure) });
    const mutations = new IncidentMutationService({
      inPersonsTime: withoutPerson,
      reportFailure: (error) => { log({ route: "Incidents", method: "POST", path: "/api/v1/incidents", error }); },
      aggregation, repository: actions, gateway, outbox,
      auditEvents: new IncidentAuditEventFactory({
        generateId: () => `event-${events += 1}`,
        now: () => new Date("2026-12-27T00:00:00.000Z"),
      }),
    });
    return {
      processes, actions, audit, aggregation, mutations,
      reconciliation: new IncidentActionReconciliationService(actions, mutations),
      close: () => { for (const store of [processes, actions, audit]) store.close(); },
    };
  };
  let services = open();
  await services.processes.recordConfirmed({ instance: instance(sha256, source.byteLength), locator });

  const workflowId = decodeURIComponent(locator.slice("bpmn-process:".length));
  return {
    submitted,
    /** Another program writes into the history's file and does not end. */
    holdHistory: () => {
      held = new DatabaseSync(join(directory, "audit.sqlite"));
      held.exec("BEGIN IMMEDIATE");
    },
    freeHistory: () => {
      held?.close();
      held = undefined;
    },
    /** How often the platform tried to write into the held file. */
    deliveries: () => deliveries,
    /** What the platform's failure log was told. */
    lines,
    /** The arguments of the open step, as the engine hands them to its handler. */
    givenToStep: async () => {
      const { view } = await host.processes.hostView(workflowId);
      const ends = view?.openWaits[0]?.ends;
      assert.ok(ends?.by === "host" && ends.input === "effectResult");
      return ends.effect.arguments;
    },
    list: async () => decodePublicIncidentSnapshot(JSON.parse(JSON.stringify(await services.aggregation.currentSnapshot()))),
    /** Every file of the two stores, by its bytes. */
    storedBytes: async () => await Promise.all((await readdir(directory)).map(async (name) => (await readFile(join(directory, name))).toString("latin1"))),
    intercept: (next: typeof intercepted) => { intercepted = next; },
    /** The step's handler fails technically, which opens the next generation. */
    fail: async () => {
      const failure = await host.processes.arrive(workflowId, {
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
      return (await new IncidentAuditSearchService(services.audit).search({ limit: 100 })).events
        .map((event) => [event.actionId, event.actionKind, incidentAuditSubjectColumns(event).incident_generation, event.outcome]);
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
    close: () => {
      held?.close();
      services.close();
    },
  };
}

function instance(sha256: string, byteLength: number): PublicProcessInstanceIdentity {
  return {
    processInstanceId: "repaired",
    definition: {
      processId,
      version: 1,
      source: { kind: "bpmnSource", id: "repair", sha256, byteLength, declaredEncoding: "UTF-8", decodedAs: "UTF-8" },
      semanticProfile,
      startCapabilities: { messageStarts: [], timerStarts: [] },
      sourceOverlay: null,
    },
  };
}
