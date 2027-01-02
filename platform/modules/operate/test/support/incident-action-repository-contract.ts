import assert from "node:assert/strict";
import { test } from "node:test";

import type {
  BoundHeldStepRelease,
  BoundIncident,
  BoundIncidentAction,
  BoundInstanceCancellation,
  EffectIncident,
  IncidentActionBinding,
  IncidentActionRepository,
  IncidentActionResult,
  IncidentAuditEvent,
  ProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import { incidentAuditSubjectColumns } from "@bpmn-lean/platform-contracts";
import { inLocalMode, printedBlocks, printedStatements } from "../../../../../scripts/backup-guide-commands.ts";
import { processPublication } from "./process-instance-repository-contract.ts";

export type IncidentRepositoryContractFixture = Readonly<{
  processes: ProcessInstanceRepository;
  incidents: IncidentActionRepository;
  /** The rows of one statement in the words of PostgreSQL. */
  ask: (statement: string) => Promise<readonly Readonly<Record<string, unknown>>[]>;
  dispose: () => Promise<void>;
}>;

export function incidentBinding(
  actionId: string,
  actorId = "operator-a",
  generation = 1,
): BoundIncidentAction {
  const publication = processPublication("incident-instance", "Incident_Process");
  const effectId = {
    processInstanceId: publication.instance.processInstanceId,
    elementId: "Service_Task",
    activation: 1,
  } as const;
  const incidentId = { effectId, generation };
  return {
    actionId,
    actorId,
    hostingInstance: publication.instance,
    locator: publication.locator,
    incident: {
      kind: "effectExecutionFailed",
      id: incidentId,
      effect: {
        id: effectId,
        descriptor: { protocol: "demo", operation: "invoke" },
        arguments: [],
      },
    },
    interaction: { kind: "retryIncident", incidentId },
  };
}

/** What an action on `incident` keeps of it. */
export function keptIncident({ id, effect: { id: effectId, descriptor } }: Pick<EffectIncident, "id" | "effect">): BoundIncident {
  return { kind: "effectExecutionFailed", id, effect: { id: effectId, descriptor, arguments: [] } };
}

/** The release of hold `number` of a job's step in an instance the hosting one called. */
export function heldStepBinding(actionId: string, number = 1, life = "life-1"): BoundHeldStepRelease {
  const { instance, locator } = processPublication("incident-instance", "Incident_Process");
  const occurrence = { processInstanceId: "called-instance", elementId: "Service_Task", activation: 2, role: "job" } as const;
  return { actionId, actorId: "operator-a", hostingInstance: instance, locator, interaction: { kind: "releaseHeldStep", heldStepId: { life, number, occurrence } } };
}

export function cancellationBinding(actionId: string): BoundInstanceCancellation {
  const { instance, locator } = processPublication("incident-instance", "Incident_Process");
  return { actionId, actorId: "operator-a", hostingInstance: instance, locator, interaction: { kind: "cancelInstance", processInstanceId: "incident-instance" } };
}

export function incidentAudit(
  binding: IncidentActionBinding,
  outcome: IncidentAuditEvent["outcome"],
  eventId = `event-${binding.actionId}-${outcome}`,
): IncidentAuditEvent {
  const milliseconds = {
    reserved: "001",
    committed: "002",
    rejected: "003",
    indeterminate: "004",
    outcomeUnknown: "005",
  }[outcome];
  const common = {
    eventId,
    actorId: binding.actorId,
    recordedAt: `2026-08-17T00:00:00.${milliseconds}Z`,
    hostingProcessInstanceId: binding.hostingInstance.processInstanceId,
    actionId: binding.actionId,
    outcome,
  };
  const { interaction } = binding;
  switch (interaction.kind) {
    case "retryIncident":
    case "cancelIncidentProcess":
      return { ...common, incidentId: interaction.incidentId, actionKind: interaction.kind };
    case "releaseHeldStep":
      return { ...common, heldStepId: interaction.heldStepId, actionKind: interaction.kind };
    case "cancelInstance":
      return { ...common, actionKind: interaction.kind };
  }
}

function outcome(binding: IncidentActionBinding, state: IncidentActionResult["state"]): IncidentActionResult {
  const { actionId, interaction } = binding;
  return state === "rejected"
    ? { state, actionId, interaction, engineResult: { kind: "processClosed", status: "failed" } }
    : { state, actionId, interaction };
}

export function registerIncidentActionRepositoryContract(
  label: string,
  create: () => Promise<IncidentRepositoryContractFixture>,
): void {
  test(`${label} retains a definite failed Process closure without inventing a committed action`, async () => {
    const fixture = await create();
    try {
      await fixture.processes.recordConfirmed(processPublication("incident-instance", "Incident_Process"));
      const binding = incidentBinding("failed-closure");
      await fixture.incidents.reserve(binding, incidentAudit(binding, "reserved"));
      await fixture.incidents.beginSubmission(binding.actionId, binding);
      const result = {
        state: "rejected", actionId: binding.actionId, interaction: binding.interaction,
        engineResult: { kind: "processClosed", status: "failed" },
      } as const;
      await fixture.incidents.recordOutcome(binding, result, incidentAudit(binding, "rejected"));
      assert.deepEqual((await fixture.incidents.get(binding.actionId))?.result, result);
      assert.equal((await fixture.incidents.recordOutcome(binding, result, incidentAudit(binding, "rejected"))).kind, "retained");
      assert.deepEqual((await fixture.incidents.listUndeliveredAuditEvents()).map(({ event }) => event.outcome), ["reserved", "rejected"]);
    } finally {
      await fixture.dispose();
    }
  });

  test(`${label} preserves reservation identity, authorization facts, and lifecycle CAS`, async () => {
    const fixture = await create();
    try {
      const publication = processPublication("incident-instance", "Incident_Process");
      await fixture.processes.recordConfirmed(publication);
      const binding = incidentBinding("action-1");
      const reserved = await fixture.incidents.reserve(
        binding,
        incidentAudit(binding, "reserved"),
      );
      assert.equal(reserved.kind, "reserved");
      assert.equal(
        (await fixture.incidents.reserve(
          binding,
          incidentAudit(binding, "reserved"),
        )).kind,
        "retained",
      );
      assert.equal(
        (await fixture.incidents.reserve(
          incidentBinding("action-1", "operator-b"),
          incidentAudit(incidentBinding("action-1", "operator-b"), "reserved"),
        )).kind,
        "forbidden",
      );
      assert.deepEqual(
        await fixture.incidents.beginSubmission("action-1", binding),
        { kind: "acquired", from: "reserved", action: { binding, state: "submitting", result: null } },
      );
      assert.equal(
        (await fixture.incidents.beginSubmission("action-1", binding)).kind,
        "retained",
      );
      const result = {
        state: "committed",
        actionId: binding.actionId,
        interaction: binding.interaction,
      } as const;
      assert.equal(
        (await fixture.incidents.recordOutcome(
          binding,
          result,
          incidentAudit(binding, "committed"),
        )).kind,
        "recorded",
      );
      assert.equal(
        (await fixture.incidents.recordOutcome(
          binding,
          result,
          incidentAudit(binding, "committed"),
        )).kind,
        "retained",
      );
      const secondBinding = incidentBinding("action-2");
      assert.equal(
        (await fixture.incidents.reserve(
          secondBinding,
          incidentAudit(secondBinding, "reserved"),
        )).kind,
        "reserved",
      );
      const pending = await fixture.incidents.listUndeliveredAuditEvents();
      assert.deepEqual(pending.map(({ ordinal }) => ordinal), [1, 2, 3]);
      assert.deepEqual(
        pending.map(({ event }) => event.outcome),
        ["reserved", "committed", "reserved"],
      );
      assert.deepEqual(
        (await fixture.incidents.listUndeliveredAuditEvents(2)).map(({ ordinal }) => ordinal),
        [1, 2],
      );
      await assert.rejects(fixture.incidents.listUndeliveredAuditEvents(1_001), RangeError);
      await fixture.incidents.acknowledgeAuditEvent(pending[0]!.event.eventId);
      assert.deepEqual(
        (await fixture.incidents.listUndeliveredAuditEvents())
          .map(({ event }) => event.outcome),
        ["committed", "reserved"],
      );
    } finally {
      await fixture.dispose();
    }
  });

  test(`${label} binds each action to the generation of its incident and queues their audit in order`, async () => {
    const fixture = await create();
    try {
      await fixture.processes.recordConfirmed(processPublication("incident-instance", "Incident_Process"));
      for (const generation of [1, 2, Number.MAX_SAFE_INTEGER]) {
        const binding = incidentBinding(`repair-${generation}`, "operator-a", generation);
        assert.equal((await fixture.incidents.reserve(binding, incidentAudit(binding, "reserved"))).kind, "reserved");
        assert.deepEqual((await fixture.incidents.get(binding.actionId))?.binding, binding);
      }
      const reused = incidentBinding("repair-1", "operator-a", 2);
      assert.deepEqual(await fixture.incidents.reserve(reused, incidentAudit(reused, "reserved")), { kind: "conflict" });
      assert.deepEqual(
        (await fixture.incidents.listUndeliveredAuditEvents()).map(({ ordinal, event }) => [ordinal, incidentAuditSubjectColumns(event).incident_generation]),
        [[1, 1], [2, 2], [3, Number.MAX_SAFE_INTEGER]],
      );
    } finally {
      await fixture.dispose();
    }
  });

  test(`${label} binds an action to the called instance of its incident beside the hosting one`, async () => {
    const fixture = await create();
    try {
      await fixture.processes.recordConfirmed(processPublication("incident-instance", "Incident_Process"));
      const own = incidentBinding("called-repair");
      const effectId = { ...own.incident.id.effectId, processInstanceId: "call:17:incident-instance:3:Pay:1" };
      const incidentId = { ...own.incident.id, effectId };
      const binding = { ...own, incident: { ...own.incident, id: incidentId, effect: { ...own.incident.effect, id: effectId } }, interaction: { kind: "retryIncident", incidentId } } as const;
      assert.equal((await fixture.incidents.reserve(binding, incidentAudit(binding, "reserved"))).kind, "reserved");
      assert.deepEqual((await fixture.incidents.get(binding.actionId))?.binding, binding);
      assert.deepEqual(await fixture.incidents.reserve(own, incidentAudit(own, "reserved")), { kind: "conflict" });
      const [event] = await fixture.incidents.listUndeliveredAuditEvents();
      assert.deepEqual(event?.event, incidentAudit(binding, "reserved"));
      assert.equal(event.event.hostingProcessInstanceId, "incident-instance");
    } finally {
      await fixture.dispose();
    }
  });

  test(`${label}: the printed queries name who cancelled an instance beside a damaged event, and the actions that are open before an update`, async () => {
    const fixture = await create();
    try {
      await fixture.processes.recordConfirmed(processPublication("incident-instance", "Incident_Process"));
      const cancelled = cancellationBinding("a cancellation");
      const waits = incidentBinding("b waits", "operator-b", 2);
      // The Retry first: none is taken while a cancellation has no final result.
      for (const binding of [waits, cancelled]) await fixture.incidents.reserve(binding, incidentAudit(binding, "reserved"));
      const [shownTo] = await printedStatements("Who acted on an instance");
      const [openTo, openInFile] = await printedBlocks(new URL("../../../../apps/postgresql-migrate/README.md", import.meta.url), "If you go on all the same", "sql");
      assert.equal(openInFile, inLocalMode(openTo!));
      const open = (actor: string, action_kind: string) => ({ instance: "incident-instance", action_kind, state: "reserved", actor });
      assert.deepEqual(await fixture.ask(openTo!), [open("operator-a", "cancelInstance"), open("operator-b", "retryIncident")]);

      await fixture.incidents.beginSubmission(cancelled.actionId, cancelled);
      const committed = incidentAudit(cancelled, "committed");
      await fixture.incidents.recordOutcome(cancelled, outcome(cancelled, "committed"), committed);
      await fixture.ask("UPDATE bpmn_platform.operate_incident_action_audit_outbox SET event_json = '{' WHERE action_outcome = 'reserved' AND action_id = convert_to('a cancellation', 'UTF8')");
      // A byte that is no text of its own, which must not end the whole answer.
      await fixture.ask("UPDATE bpmn_platform.operate_incident_actions SET actor_id = decode('\\377', 'escape') WHERE action_id = convert_to('b waits', 'UTF8')");
      const shown = await fixture.ask(shownTo!.replace("the ID of the instance", "incident-instance"));
      const first = ["a cancellation", "operator-a", "cancelInstance", "committed"];
      assert.deepEqual(shown.map(({ action, actor, action_kind, state }) => [action, actor, action_kind, state]), [["b waits", "\\377", "retryIncident", "reserved"], first, first]);
      assert.deepEqual([shown[1]!.event_json, JSON.parse(String(shown[2]!.event_json))], ["{", committed]);
      await fixture.ask("UPDATE bpmn_platform.operate_incident_actions SET actor_id = convert_to('operator-b', 'UTF8') WHERE action_id = convert_to('b waits', 'UTF8')");
      assert.deepEqual(await fixture.ask(openTo!), [open("operator-b", "retryIncident")]);
    } finally {
      await fixture.dispose();
    }
  });

  test(`${label} ends an action whose outcome nobody can tell any more as unknown, for good`, async () => {
    const fixture = await create();
    try {
      await fixture.processes.recordConfirmed(processPublication("incident-instance", "Incident_Process"));
      const binding = incidentBinding("unknown-repair", "operator-a", 2);
      const result = (state: "committed" | "indeterminate" | "outcomeUnknown") =>
        ({ state, actionId: binding.actionId, interaction: binding.interaction }) as const;
      const open = () => fixture.incidents.listReconciliableActionIds((error) => { throw error; });
      await fixture.incidents.reserve(binding, incidentAudit(binding, "reserved"));
      assert.deepEqual(await open(), [binding.actionId]);
      await fixture.incidents.beginSubmission(binding.actionId, binding);
      await fixture.incidents.recordOutcome(binding, result("indeterminate"), incidentAudit(binding, "indeterminate"));
      const again = await fixture.incidents.beginSubmission(binding.actionId, binding);
      assert.equal(again.kind === "acquired" && again.from, "indeterminate");
      const unknown = { binding, state: "outcomeUnknown", result: result("outcomeUnknown") } as const;
      assert.deepEqual(
        await fixture.incidents.recordOutcome(binding, unknown.result, incidentAudit(binding, "outcomeUnknown")),
        { kind: "recorded", action: unknown },
      );
      assert.deepEqual(await fixture.incidents.get(binding.actionId), unknown);
      assert.deepEqual(await fixture.incidents.beginSubmission(binding.actionId, binding), { kind: "retained", action: unknown });
      assert.deepEqual(
        await fixture.incidents.recordOutcome(binding, result("committed"), incidentAudit(binding, "committed")),
        { kind: "conflict" },
      );
      assert.deepEqual(await open(), []);
      assert.deepEqual(
        (await fixture.incidents.listUndeliveredAuditEvents()).map(({ event }) => [event.actionId, incidentAuditSubjectColumns(event).incident_generation, event.outcome]),
        ["reserved", "indeterminate", "outcomeUnknown"].map((outcome) => [binding.actionId, 2, outcome]),
      );
    } finally {
      await fixture.dispose();
    }
  });

  test(`${label} keeps a release whole with its hold, through a lost answer to each end it can have`, async () => {
    const fixture = await create();
    try {
      await fixture.processes.recordConfirmed(processPublication("incident-instance", "Incident_Process"));
      for (const [number, end] of [
        { state: "committed" },
        { state: "rejected", engineResult: { kind: "heldStepOver" } },
        { state: "outcomeUnknown" },
      ].entries()) {
        const binding = heldStepBinding(`release-${number}`, number + 1);
        const { actionId, interaction } = binding;
        const last = { ...end, actionId, interaction } as IncidentActionResult;
        await fixture.incidents.reserve(binding, incidentAudit(binding, "reserved"));
        for (const other of [heldStepBinding(actionId, number + 2), heldStepBinding(actionId, number + 1, "life-2"), incidentBinding(actionId)]) {
          assert.deepEqual(await fixture.incidents.reserve(other, incidentAudit(other, "reserved")), { kind: "conflict" });
        }
        await fixture.incidents.beginSubmission(actionId, binding);
        await fixture.incidents.recordOutcome(binding, outcome(binding, "indeterminate"), incidentAudit(binding, "indeterminate"));
        assert.equal((await fixture.incidents.beginSubmission(actionId, binding)).kind, "acquired");
        await fixture.incidents.recordOutcome(binding, last, incidentAudit(binding, last.state));
        assert.deepEqual(await fixture.incidents.get(actionId), { binding, state: last.state, result: last });
        assert.deepEqual(
          (await fixture.incidents.listUndeliveredAuditEvents()).map(({ event }) => event).filter((event) => event.actionId === actionId),
          (["reserved", "indeterminate", last.state] as const).map((state) => incidentAudit(binding, state)),
        );
      }
    } finally {
      await fixture.dispose();
    }
  });

  test(`${label} binds the cancellation of an instance, which names no step, and stores each end it has`, async () => {
    const fixture = await create();
    try {
      await fixture.processes.recordConfirmed(processPublication("incident-instance", "Incident_Process"));
      for (const [number, end] of [
        { state: "committed" },
        { state: "rejected", engineResult: { kind: "tooManyOpenSteps" } },
        { state: "outcomeUnknown" },
      ].entries()) {
        const binding = cancellationBinding(`cancellation-${number}`);
        const { actionId, interaction } = binding;
        const last = { ...end, actionId, interaction } as IncidentActionResult;
        assert.equal((await fixture.incidents.reserve(binding, incidentAudit(binding, "reserved"))).kind, "reserved");
        for (const other of [heldStepBinding(actionId), incidentBinding(actionId)]) {
          assert.deepEqual(await fixture.incidents.reserve(other, incidentAudit(other, "reserved")), { kind: "conflict" });
        }
        await fixture.incidents.beginSubmission(actionId, binding);
        await fixture.incidents.recordOutcome(binding, last, incidentAudit(binding, last.state));
        assert.deepEqual(await fixture.incidents.get(actionId), { binding, state: last.state, result: last });
        assert.deepEqual(
          (await fixture.incidents.listUndeliveredAuditEvents()).map(({ event }) => event).filter((event) => event.actionId === actionId),
          (["reserved", last.state] as const).map((state) => incidentAudit(binding, state)),
        );
      }
    } finally {
      await fixture.dispose();
    }
  });

  test(`${label} takes no new Retry or Release of an instance while a cancellation of it has no final result`, async () => {
    const fixture = await create();
    const reserve = (binding: IncidentActionBinding) => fixture.incidents.reserve(binding, incidentAudit(binding, "reserved"));
    const ofStep = (actionId: string): BoundIncidentAction => {
      const { interaction, ...rest } = incidentBinding(actionId);
      const { processInstanceId } = rest.hostingInstance;
      return { ...rest, interaction: { kind: "cancelIncidentProcess", processInstanceId, incidentId: interaction.incidentId } };
    };
    const elsewhere = processPublication("other-instance", "Incident_Process");
    try {
      await fixture.processes.recordConfirmed(processPublication("incident-instance", "Incident_Process"));
      await fixture.processes.recordConfirmed(elsewhere);
      const earlier = incidentBinding("retry-before");
      assert.equal((await reserve(earlier)).kind, "reserved");
      const ends: readonly (readonly [string, IncidentActionBinding, IncidentActionResult["state"]])[] = [
        ["instance", cancellationBinding("cancel-instance"), "rejected"],
        ["step", ofStep("cancel-step"), "rejected"],
        ["given up", cancellationBinding("cancel-given-up"), "outcomeUnknown"],
      ];
      for (const [name, cancel, end] of ends) {
        assert.equal((await reserve(cancel)).kind, "reserved", name);
        const declined = async (state: string) => {
          for (const later of [incidentBinding(`retry-${name}`), heldStepBinding(`release-${name}`)]) {
            assert.deepEqual(await reserve(later), { kind: "cancelUnderway", cancellations: [cancel.actionId] }, `${name} ${state}`);
            assert.equal(await fixture.incidents.get(later.actionId), null, "nothing of it is stored");
          }
        };
        await declined("reserved");
        await fixture.incidents.beginSubmission(cancel.actionId, cancel);
        await declined("submitting");
        await fixture.incidents.recordOutcome(cancel, outcome(cancel, "indeterminate"), incidentAudit(cancel, "indeterminate"));
        await declined("indeterminate");
        assert.equal((await reserve(earlier)).kind, "retained", "an action from before is asked for as always");
        assert.equal((await reserve(cancellationBinding(`second-${name}`))).kind, "reserved", "a cancellation is never declined");
        const second = cancellationBinding(`second-${name}`);
        await fixture.incidents.beginSubmission(second.actionId, second);
        await fixture.incidents.recordOutcome(second, outcome(second, "rejected"), incidentAudit(second, "rejected"));
        const other = { ...incidentBinding(`other-${name}`), hostingInstance: elsewhere.instance, locator: elsewhere.locator };
        assert.equal((await reserve(other)).kind, "reserved", "another instance is not concerned");
        await fixture.incidents.beginSubmission(cancel.actionId, cancel);
        await fixture.incidents.recordOutcome(cancel, outcome(cancel, end), incidentAudit(cancel, end));
        assert.equal((await reserve(incidentBinding(`retry-after-${name}`))).kind, "reserved", `after ${end} it is taken`);
      }
    } finally {
      await fixture.dispose();
    }
  });

  // Two servers may send one action: the second's answer was lost while the first still waited for its own.
  test(`${label} takes a success another sender's lost answer overtook, and no refusal`, async () => {
    const fixture = await create();
    try {
      await fixture.processes.recordConfirmed(processPublication("incident-instance", "Incident_Process"));
      for (const late of ["committed", "rejected", "outcomeUnknown"] as const) {
        const binding = incidentBinding(`overtaken-${late}`);
        const uncertain = outcome(binding, "indeterminate");
        await fixture.incidents.reserve(binding, incidentAudit(binding, "reserved"));
        await fixture.incidents.beginSubmission(binding.actionId, binding);
        await fixture.incidents.recordOutcome(binding, uncertain, incidentAudit(binding, "indeterminate"));
        const recorded = late === "committed";
        const action = { binding, state: recorded ? late : "indeterminate", result: recorded ? outcome(binding, late) : uncertain };
        assert.deepEqual(
          await fixture.incidents.recordOutcome(binding, outcome(binding, late), incidentAudit(binding, late)),
          { kind: recorded ? "recorded" : "retained", action },
        );
        assert.deepEqual(await fixture.incidents.get(binding.actionId), action);
        assert.deepEqual(
          (await fixture.incidents.listUndeliveredAuditEvents()).filter(({ event }) => event.actionId === binding.actionId).map(({ event }) => event.outcome),
          ["reserved", "indeterminate", ...recorded ? [late] : []],
        );
      }
    } finally {
      await fixture.dispose();
    }
  });

  test(`${label} keeps a known end when another sender learns less, and refuses a contradiction`, async () => {
    const fixture = await create();
    try {
      await fixture.processes.recordConfirmed(processPublication("incident-instance", "Incident_Process"));
      for (const [known, contradiction] of [["committed", "rejected"], ["rejected", "committed"]] as const) {
        const binding = incidentBinding(`known-${known}`);
        await fixture.incidents.reserve(binding, incidentAudit(binding, "reserved"));
        await fixture.incidents.beginSubmission(binding.actionId, binding);
        await fixture.incidents.recordOutcome(binding, outcome(binding, known), incidentAudit(binding, known));
        const action = { binding, state: known, result: outcome(binding, known) };
        for (const less of ["indeterminate", "outcomeUnknown"] as const) {
          assert.deepEqual(
            await fixture.incidents.recordOutcome(binding, outcome(binding, less), incidentAudit(binding, less)),
            { kind: "retained", action },
          );
        }
        assert.deepEqual(
          await fixture.incidents.recordOutcome(binding, outcome(binding, contradiction), incidentAudit(binding, contradiction)),
          { kind: "conflict" },
        );
        assert.deepEqual(await fixture.incidents.get(binding.actionId), action);
      }
    } finally {
      await fixture.dispose();
    }
  });

  test(`${label} rolls back a gap between action and audit publication`, async () => {
    const fixture = await create();
    try {
      const binding = incidentBinding("missing-registration");
      await assert.rejects(
        fixture.incidents.reserve(
          binding,
          incidentAudit(binding, "reserved"),
        ),
        { name: "OperateIncidentIntegrityError" },
      );
      assert.equal(await fixture.incidents.get(binding.actionId), null);
      assert.deepEqual(await fixture.incidents.listUndeliveredAuditEvents(), []);
    } finally {
      await fixture.dispose();
    }
  });
}
