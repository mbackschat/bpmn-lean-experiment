import { withoutPerson } from "@bpmn-lean/platform-contracts";
import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import type {
  PublicIncident,
  PublicProcessInstanceIdentity,
} from "@bpmn-lean/platform-contracts";
import {
  IncidentActionAuditOutboxService,
  IncidentMutationService,
  IncidentEntryNotFoundError,
  IncidentEntryNotRecordedYetError,
  IncidentSnapshotUnavailableError,
  PostgresqlIncidentLookup,
  SqliteIncidentActionRepository,
  SqliteProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import type {
  IncidentOperationSubmission,
  OperateProcessRegistration,
  PublishedInteraction,
  StoredIncidentSubject,
} from "@bpmn-lean/platform-operate";

import {
  PostgresqlIncidentMutationAggregation,
} from "@bpmn-lean/platform-operate";

import { keptIncident } from "./support/incident-action-repository-contract.ts";

test("prepares one exact shared incident action without fleet observation", async () => {
  await withActionRepository(async ({ actions, processes }) => {
    const owningId = "instance\u0000A";
    const otherId = "instance-B";
    const current = incident(owningId);
    let lookups = 0;
    const registrationLookups: string[] = [];
    const submissions: IncidentOperationSubmission[] = [];
    let fleetObservations = 0;
    const registrations = new Map<string, OperateProcessRegistration>([
      [owningId, registration(1, owningId, "locator\u0000A")],
      [otherId, registration(2, otherId, "locator-B")],
    ]);
    await processes.recordConfirmed({
      instance: instance(owningId),
      locator: "locator\u0000A",
    });
    await processes.recordConfirmed({
      instance: instance(otherId),
      locator: "locator-B",
    });
    const repository = {
      getRegistration: async (processInstanceId: string) => {
        registrationLookups.push(processInstanceId);
        return structuredClone(registrations.get(processInstanceId) ?? null);
      },
    };
    const gateway = {
      observeIncidents: async () => {
        fleetObservations += 1;
        throw new Error("fleet observation must remain unused");
      },
      submitIncidentOperation: async (request: IncidentOperationSubmission) => {
        submissions.push(structuredClone(request));
        return {
          kind: "semantic",
          commandId: request.stimulus.commandId,
          outcome: "committed",
          code: null,
        };
      },
      releaseHeldStep: async () => assert.fail("an incident is no held step"),
      cancelInstance: async () => assert.fail("an incident is not cancelled as an instance"),
    };
    const aggregation = new PostgresqlIncidentMutationAggregation({
      lookup: {
        find: async (interaction) => {
          lookups += 1;
          return stored(registrations.get(owningId)!, current, interaction);
        },
      },
      repository,
      gateway,
      maxAgeMs: 1_000,
      callersOf: () => assert.fail("a stored incident tells its instance"),
      withoutRecord: async () => assert.fail("a stored incident has an instance"),
    });
    const mutations = mutationService(aggregation, actions, gateway);

    const result = await mutations.submitAuthorized(
      { actorId: "operator" },
      "action-A",
      current.availableInteractions[0],
    );

    assert.equal(result.kind === "result" && result.result.state, "committed");
    assert.equal(lookups, 1);
    assert.deepEqual(registrationLookups, []);
    assert.equal(fleetObservations, 0);
    assert.deepEqual(submissions, [{
      locator: "locator\u0000A",
      hostingProcessInstanceId: owningId,
      stimulus: {
        kind: "retryIncident",
        commandId: "action-A",
        incidentId: current.incident.id,
      },
    }]);
    assert.equal((await actions.get("action-A"))?.binding.locator, "locator\u0000A");
  });
});

type Setup = Readonly<{
  /** The entry as it is stored; `old` says that it is older than permitted. */
  incident?: PublicIncident;
  old?: boolean;
  closed?: boolean;
  registered?: boolean;
  /** The instances through which `called` was called. */
  callers?: readonly string[];
  engine?: unknown;
  /** What the engine tells of an instance without a registration. */
  withoutRecord?: "none" | "running" | "unknown" | "tooEarly";
}>;

function finding({ incident: entry, old = false, closed = false, registered = true, callers = [], engine, withoutRecord }: Setup) {
  const asked: string[] = [];
  const askedFor: string[] = [];
  const hosting = { ...registration(1, "host", "locator"), observation: closed ? "closed" : "active" } as const;
  const aggregation = new PostgresqlIncidentMutationAggregation({
    lookup: {
      find: async (interaction) => entry === undefined ? null : { ...stored(hosting, entry, interaction), ...(old ? { observed: null } : {}) },
    },
    repository: { getRegistration: async (id) => registered && id === "host" ? hosting : null },
    gateway: { observeIncidents: async ({ hostingProcessInstanceId }) => { asked.push(hostingProcessInstanceId); return engine; } },
    maxAgeMs: 1_000,
    callersOf: (id) => id === "called" ? callers : [],
    withoutRecord: async (id) => { askedFor.push(id); return withoutRecord ?? assert.fail("the instance has a record"); },
  });
  return { aggregation, asked, askedFor };
}

const observed = (...incidents: PublicIncident[]) => ({
  status: "observed", unsupportedIncidents: [], heldSteps: [], untakenSteps: { known: true, untaken: [] },
  incidents: incidents.map(({ incident: one, availableInteractions }) => ({ incident: one, interactions: availableInteractions })),
});

test("a stored entry is enough for an action however old it is, and shown without asking only within the permitted age", async () => {
  const entry = incident("host");
  const [retry] = entry.availableInteractions;
  for (const old of [false, true]) {
    const { aggregation, asked } = finding({ incident: entry, old, engine: observed(entry) });
    assert.deepEqual((await aggregation.publishedSubject(retry))?.subject, { incident: keptIncident(entry.incident), interaction: retry });
    assert.deepEqual(asked, []);
    assert.deepEqual(await aggregation.findIncident(retry.incidentId), { value: entry, freshness: old ? null : { observedAfterEpochMs: 5, nowEpochMs: 6, maxAgeMs: 1_000 } });
    assert.deepEqual(asked, old ? ["host"] : []);
  }
  const gone = finding({ incident: entry, old: true, engine: observed() });
  assert.equal(await gone.aggregation.findIncident(retry.incidentId), null);
  const over = finding({ incident: entry, closed: true });
  assert.deepEqual([await over.aggregation.publishedSubject(retry), await over.aggregation.findIncident(retry.incidentId), over.asked], [null, null, []]);
});

test("an action the stored incident did not offer, and an entry that is not stored, are asked of the instance itself", async () => {
  const entry = incident("host");
  const [retry] = entry.availableInteractions;
  const cancel = { kind: "cancelIncidentProcess", processInstanceId: "host", incidentId: retry.incidentId } as const;
  const now: PublicIncident = { ...entry, availableInteractions: [retry, cancel] };
  assert.deepEqual((await finding({ incident: entry, engine: observed(now) }).aggregation.publishedSubject(cancel))?.subject, { incident: keptIncident(entry.incident), interaction: cancel });
  const { aggregation, asked } = finding({ engine: observed(entry) });
  assert.equal((await aggregation.publishedSubject(retry))?.registration.locator, "locator");
  assert.equal(await aggregation.publishedSubject(cancel), null);
  assert.deepEqual((await aggregation.findIncident(retry.incidentId))?.value, entry);
  assert.deepEqual(asked, ["host", "host", "host"]);
  for (const status of ["unknown", "unavailable"]) {
    await assert.rejects(finding({ engine: { status } }).aggregation.publishedSubject(retry), IncidentSnapshotUnavailableError);
    await assert.rejects(finding({ engine: { status } }).aggregation.findIncident(retry.incidentId), IncidentSnapshotUnavailableError);
  }
  assert.equal(await finding({ engine: { status: "closed" } }).aggregation.publishedSubject(retry), null);
});

test("an entry of a called instance that is not stored is asked of the one that hosts it, and nothing but its answer says that it is gone", async () => {
  const entry = incident("called");
  const [retry] = entry.availableInteractions;
  const callers = ["between", "host"];
  const { aggregation, asked } = finding({ callers, engine: observed(entry) });
  assert.equal((await aggregation.publishedSubject(retry))?.registration.instance.processInstanceId, "host");
  assert.deepEqual((await aggregation.findIncident(retry.incidentId))?.value.incident, entry.incident);
  assert.deepEqual(asked, ["host", "host"]);
  const release = { kind: "releaseHeldStep", heldStepId: { life: "life-1", number: 1, occurrence: retry.incidentId.effectId } } as const;
  for (const interaction of [retry, release]) {
    assert.equal(await finding({ callers, engine: observed() }).aggregation.publishedSubject(interaction), null);
  }
});

test("whether an instance without a record has an entry is told by the engine, which knows a called one by its outermost caller", async () => {
  const [retry] = incident("called").availableInteractions;
  const release = { kind: "releaseHeldStep", heldStepId: { life: "life-1", number: 1, occurrence: retry.incidentId.effectId } } as const;
  for (const [callers, named] of [[[], "called"], [["between", "host"], "host"]] as const) {
    const each = (withoutRecord: NonNullable<Setup["withoutRecord"]>) => {
      const { aggregation, asked, askedFor } = finding({ registered: false, callers, withoutRecord });
      return { asked, askedFor, answers: [() => aggregation.publishedSubject(retry), () => aggregation.publishedSubject(release), () => aggregation.findIncident(retry.incidentId)] };
    };
    const none = each("none");
    for (const answer of none.answers) assert.equal(await answer(), null, "mistyped, over or gone");
    assert.deepEqual([none.asked, none.askedFor], [[], [named, named, named]]);
    for (const answer of each("running").answers) await assert.rejects(answer(), IncidentEntryNotRecordedYetError);
    for (const [told, isTooEarly] of [["unknown", false], ["tooEarly", true]] as const) {
      for (const answer of each(told).answers) await assert.rejects(answer(), (error) => error instanceof IncidentEntryNotFoundError && error.isTooEarly === isTooEarly);
    }
  }
});

test("one stored entry is decoded alone, and damage in its row is told with its cause", async () => {
  const entry = incident("caller");
  const [retry] = entry.availableInteractions;
  const hosting = registration(4, "caller", "locator");
  const bytes = (text: string) => Buffer.from(text, "utf8");
  const process = {
    ordinal: "4", process_instance_id: bytes("caller"), process_id: bytes("Process_Incident"), definition_version: "1", source_sha256: "a".repeat(64),
    public_identity_json: JSON.stringify(hosting.instance), process_locator: bytes("locator"), observation: "active", observed_at_epoch_ms: 5, now_epoch_ms: 6, fresh: true,
  };
  const value: PublicIncident = { ...entry, hostingInstance: hosting.instance };
  const row = {
    ...process, incident_process_instance_id: bytes("caller"), incident_element_id: bytes("ServiceTask"), incident_activation: "1", incident_generation: "1",
    incident_json: JSON.stringify(value), held_steps_json: null,
  };
  const lookup = (rows: readonly object[]) => new PostgresqlIncidentLookup({ runtime: { query: async () => ({ rows }) } as never, maxAgeMs: 1 });
  assert.deepEqual(await lookup([row]).find(retry), { registration: hosting, subject: { incident: keptIncident(entry.incident), interaction: retry }, incident: value, observed: { atEpochMs: 5, nowEpochMs: 6 } });
  assert.equal((await lookup([{ ...row, fresh: false }]).find(retry))?.observed, null);
  assert.equal(await lookup([]).find(retry), null);
  for (const damaged of [[row, row], [{ ...row, incident_generation: "2" }], [{ ...row, incident_json: "{}" }], [{ ...row, public_identity_json: null }]]) {
    await assert.rejects(lookup(damaged).find(retry), (error: unknown) => error instanceof IncidentSnapshotUnavailableError && error.cause !== undefined);
  }
  const held = { id: { life: "life-1", number: 3, occurrence: { ...retry.incidentId.effectId, processInstanceId: "called" } }, heldAt: "2026-12-28T00:00:00.000Z", reason: "answerTooLarge", received: "answer" };
  const release = { kind: "releaseHeldStep", heldStepId: held.id } as const;
  const holds = { ...row, incident_process_instance_id: null, incident_element_id: null, incident_activation: null, incident_generation: null, incident_json: null };
  assert.deepEqual((await lookup([{ ...holds, held_steps_json: JSON.stringify([held]) }]).find(release))?.subject, { interaction: release });
});

/** What the lookup tells of `entry` for `interaction`, read at the instant 5. */
function stored(hosting: OperateProcessRegistration, entry: PublicIncident, interaction: PublishedInteraction): StoredIncidentSubject {
  const offered = entry.availableInteractions.some((candidate) => JSON.stringify(candidate) === JSON.stringify(interaction));
  return {
    registration: structuredClone(hosting),
    subject: offered && interaction.kind !== "releaseHeldStep" ? { incident: keptIncident(entry.incident), interaction } : null,
    incident: structuredClone(entry),
    observed: { atEpochMs: 5, nowEpochMs: 6 },
  };
}

function mutationService(
  aggregation: PostgresqlIncidentMutationAggregation,
  repository: SqliteIncidentActionRepository,
  gateway: Readonly<{
    submitIncidentOperation(request: IncidentOperationSubmission): Promise<unknown>;
    releaseHeldStep(): Promise<unknown>;
    cancelInstance(): Promise<unknown>;
  }>,
): IncidentMutationService {
  return new IncidentMutationService({
    inPersonsTime: withoutPerson,
    reportFailure: () => undefined,
    aggregation,
    repository,
    gateway: { observeIncidents: async () => assert.fail("no refusal here has to be explained"), ...gateway },
    outbox: new IncidentActionAuditOutboxService(repository, {
      record: async () => 1,
    }),
    auditEvents: {
      create: (seed) => ({
        ...structuredClone(seed),
        eventId: `event-${seed.actionId}-${seed.outcome}`,
        recordedAt: "2026-08-17T00:00:00.000Z",
      }),
    },
  });
}

function registration(
  ordinal: number,
  processInstanceId: string,
  locator: string,
): OperateProcessRegistration {
  return {
    ordinal,
    instance: instance(processInstanceId),
    locator,
    observation: "active",
  };
}

function incident(processInstanceId: string): PublicIncident {
  const effectId = {
    processInstanceId,
    elementId: "ServiceTask",
    activation: 1,
  } as const;
  const incidentId = { effectId, generation: 1 } as const;
  return {
    hostingInstance: instance(processInstanceId),
    incident: {
      kind: "effectExecutionFailed",
      id: incidentId,
      effect: {
        id: effectId,
        descriptor: { protocol: "demo", operation: "invoke" },
        withheldInputs: 0,
      },
    },
    availableInteractions: [{ kind: "retryIncident", incidentId }],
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

async function withActionRepository(
  run: (repositories: Readonly<{
    actions: SqliteIncidentActionRepository;
    processes: SqliteProcessInstanceRepository;
  }>) => Promise<void>,
): Promise<void> {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-pg-incident-mutation-"));
  const databaseFile = join(root, "operate.sqlite");
  const processes = new SqliteProcessInstanceRepository(databaseFile);
  const actions = new SqliteIncidentActionRepository(databaseFile);
  try {
    await run({ actions, processes });
  } finally {
    if (actions.isOpen) actions.close();
    if (processes.isOpen) processes.close();
    await rm(root, { recursive: true, force: true });
  }
}
