import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import { IncidentAuditEventFactory, SqliteIncidentAuditRepository } from "@bpmn-lean/platform-audit";
import type { PublicProcessInstanceIdentity } from "@bpmn-lean/platform-contracts";
import {
  IncidentActionAuditOutboxService,
  IncidentActionReconciliationService,
  IncidentAggregationService,
  IncidentMutationService,
  SqliteIncidentActionRepository,
  SqliteProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import type { IncidentActionRequest } from "@bpmn-lean/platform-operate";

const actor = { actorId: "operator" };

for (const kind of ["retryIncident", "cancelIncidentProcess"] as const) {
  test(`${kind} of an incident the audit cannot record leaves every other process working, a restart included`, async () => {
    const directory = await mkdtemp(join(tmpdir(), "bpmn-lean-incident-generation-"));
    const processes = new SqliteProcessInstanceRepository(join(directory, "operate.sqlite"));
    let services = open(directory, processes);
    try {
      for (const name of ["failed-again", "failed-once"]) {
        await processes.recordConfirmed({ instance: instance(name), locator: `bpmn-process-work-v1:${name}` });
      }
      assert.deepEqual(
        await services.mutations.submitAuthorized(actor, "second", request(kind, "failed-again")),
        { kind: "conflict" },
      );
      assert.equal(await services.actions.get("second"), null);
      assert.deepEqual(await services.actions.listUndeliveredAuditEvents(), []);
      assert.deepEqual(services.engineCalls, []);

      const other = await services.mutations.submitAuthorized(actor, "first", request(kind, "failed-once"));
      assert.equal(other.kind === "result" && other.result.state, "committed");
      services.close();

      services = open(directory, processes);
      const failures: unknown[] = [];
      await services.reconciliation.reconcileAll({ reportFailure: (error) => { failures.push(error); } });
      assert.deepEqual(failures, []);
      const { incidents } = await services.aggregation.currentSnapshot();
      assert.deepEqual(
        incidents.map(({ incident }) => [incident.id.effectId.processInstanceId, incident.id.generation]),
        [["failed-again", 2], ["failed-once", 1]],
      );
    } finally {
      services.close();
      processes.close();
      await rm(directory, { recursive: true });
    }
  });
}

function open(directory: string, processes: SqliteProcessInstanceRepository) {
  const actions = new SqliteIncidentActionRepository(join(directory, "operate.sqlite"));
  const audit = new SqliteIncidentAuditRepository(join(directory, "audit.sqlite"));
  const engineCalls: string[] = [];
  const gateway = {
    observeIncidents: async ({ hostingProcessInstanceId }: Readonly<{ hostingProcessInstanceId: string }>) => {
      engineCalls.push("observe");
      return { status: "observed", incidents: [published(hostingProcessInstanceId)], unsupportedIncidents: [] };
    },
    submitIncidentOperation: async ({ stimulus }: Readonly<{ stimulus: IncidentActionRequest & { commandId: string } }>) => {
      engineCalls.push(stimulus.kind);
      return { kind: "semantic", commandId: stimulus.commandId, outcome: "committed", code: null };
    },
  };
  const outbox = new IncidentActionAuditOutboxService(actions, audit);
  const aggregation = new IncidentAggregationService({ repository: processes, gateway });
  let events = 0;
  const mutations = new IncidentMutationService({
    aggregation,
    repository: actions,
    gateway,
    outbox,
    auditEvents: new IncidentAuditEventFactory({
      generateId: () => `event-${events += 1}`,
      now: () => new Date("2026-12-27T00:00:00.000Z"),
    }),
  });
  return {
    actions,
    aggregation,
    mutations,
    engineCalls,
    reconciliation: new IncidentActionReconciliationService(actions, mutations, outbox),
    close: () => {
      if (actions.isOpen) actions.close();
      if (audit.isOpen) audit.close();
    },
  };
}

function request(kind: IncidentActionRequest["kind"], processInstanceId: string): IncidentActionRequest {
  const found = published(processInstanceId).interactions.find((interaction) => interaction.kind === kind);
  assert.ok(found);
  return found;
}

/** What the engine publishes: a second generation once a Retry of the first has failed again. */
function published(processInstanceId: string) {
  const effectId = { processInstanceId, elementId: "ServiceTask", activation: 1 };
  const incidentId = { effectId, generation: processInstanceId === "failed-again" ? 2 : 1 };
  return {
    incident: {
      kind: "effectExecutionFailed",
      id: incidentId,
      effect: { id: effectId, descriptor: { protocol: "demo", operation: "invoke" }, arguments: [] },
    },
    interactions: [
      { kind: "retryIncident", incidentId },
      { kind: "cancelIncidentProcess", processInstanceId, incidentId },
    ] as const,
  };
}

function instance(processInstanceId: string): PublicProcessInstanceIdentity {
  return {
    processInstanceId,
    definition: {
      processId: "Process_Incident",
      version: 1,
      source: {
        kind: "bpmnSource",
        id: "source",
        sha256: "a".repeat(64),
        byteLength: 1,
        declaredEncoding: null,
        decodedAs: "UTF-8",
      },
      semanticProfile: "cibseven-incident",
      startCapabilities: { messageStarts: [], timerStarts: [] },
      sourceOverlay: null,
    },
  };
}
