/** The cancellation of an instance as Operate records it: it asks no step, stands before it is sent, and says only what the answers prove. */
import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import {
  IncidentActionAuditOutboxService,
  IncidentAggregationService,
  IncidentMutationService,
  SqliteIncidentActionRepository,
  SqliteProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import type {
  AuthorizedIncidentActor,
  HeldStepRelease,
  IncidentActionRequest,
  IncidentAuditEvent,
  IncidentOperationSubmission,
  InstanceCancellation,
} from "@bpmn-lean/platform-operate";
import { decodeIncidentActionResult, withoutPerson } from "@bpmn-lean/platform-contracts";

import { heldStepBinding, incidentBinding } from "./support/incident-action-repository-contract.ts";
import { processPublication } from "./support/process-instance-repository-contract.ts";

const actor: AuthorizedIncidentActor = { actorId: "operator" };
const other: AuthorizedIncidentActor = { actorId: "colleague" };
const publication = processPublication("incident-instance", "Incident_Process");
const cancel = { kind: "cancelInstance", processInstanceId: "incident-instance" } as const;
const { incident: { effect: { id, descriptor }, ...failure }, interaction: retry } = incidentBinding("incident");
const incident = { ...failure, effect: { id, descriptor, withheldInputs: 0 } };
const { interaction: release } = heldStepBinding("release");
const noStep = { status: "observed", incidents: [], unsupportedIncidents: [], heldSteps: [], untakenSteps: { known: true, untaken: [] } };

type Lost = "before" | "after";

/**
 * One instance with an incident and a held step, as the engine keeps it: it answers a command it has seen as the first time,
 * and any other after its end with that end. `lose` drops the first sending of a command before or after it has arrived.
 */
function engine(lose: Readonly<Record<string, Lost>> = {}) {
  const answers = new Map<string, object>();
  const sent: string[] = [];
  const losses = new Map(Object.entries(lose));
  let ended: string | null = null;
  const take = async (commandId: string, act: () => object): Promise<unknown> => {
    sent.push(commandId);
    const lost = losses.get(commandId);
    losses.delete(commandId);
    if (lost === "before") throw new Error("the command was lost");
    if (!answers.has(commandId)) {
      answers.set(commandId, ended === null
        ? act()
        : { kind: "processClosed", commandId, receipt: { processInstanceId: "incident-instance", status: ended } });
    }
    if (lost === "after") throw new Error("the answer was lost");
    return structuredClone(answers.get(commandId));
  };
  const committed = (commandId: string) => ({ kind: "semantic", commandId, outcome: "committed", code: null });
  return {
    sent,
    cancellations: [] as InstanceCancellation[],
    end: (status: string) => { ended = status; },
    observeIncidents: async (): Promise<unknown> => structuredClone(ended === null
      ? { ...noStep, incidents: [{ incident, interactions: [retry] }], heldSteps: [heldStep] }
      : noStep),
    submitIncidentOperation: async ({ stimulus: { commandId } }: IncidentOperationSubmission) => await take(commandId, () => committed(commandId)),
    releaseHeldStep: async ({ commandId }: HeldStepRelease) => await take(commandId, () => ({ kind: "released", commandId, revision: 1 })),
    cancelInstance: async function (request: InstanceCancellation) {
      this.cancellations.push(structuredClone(request));
      return await take(request.commandId, () => { ended = "cancelled"; return committed(request.commandId); });
    },
  };
}

const heldStep = { id: release.heldStepId, heldAt: "2026-12-28T00:00:00.000Z", reason: "answerTooLarge", received: "answer" };

type Engine = Omit<ReturnType<typeof engine>, "cancelInstance"> & { cancelInstance(request: InstanceCancellation): Promise<unknown> };
type Stores = Readonly<{ processes: SqliteProcessInstanceRepository; actions: SqliteIncidentActionRepository }>;

function service({ processes, actions }: Stores, gateway: Engine, record: (event: IncidentAuditEvent) => void = () => undefined) {
  return new IncidentMutationService({
    inPersonsTime: withoutPerson,
    reportFailure: () => undefined,
    aggregation: new IncidentAggregationService({ repository: processes, gateway, hasUnrecordedInstances: async () => false, reportUnread: () => undefined }),
    repository: actions,
    gateway,
    outbox: new IncidentActionAuditOutboxService(actions, { record: async ({ ordinal, event }) => { record(event); return ordinal; } }),
    auditEvents: {
      create: (seed) => ({ ...structuredClone(seed), eventId: `event-${seed.actionId}-${seed.outcome}`, recordedAt: "2026-12-28T00:00:00.001Z" }),
    },
  });
}

async function withStores(run: (stores: Stores) => Promise<void>): Promise<void> {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-instance-cancellation-"));
  const file = join(root, "operate.sqlite");
  const processes = new SqliteProcessInstanceRepository(file);
  const actions = new SqliteIncidentActionRepository(file);
  try {
    await processes.recordConfirmed(publication);
    await run({ processes, actions });
  } finally {
    processes.close();
    actions.close();
    await rm(root, { recursive: true, force: true });
  }
}

/** Submits by `mutations` and tells the stored end of the action, or why there is none. */
async function told(mutations: IncidentMutationService, actionId: string, action: IncidentActionRequest, by = actor) {
  const answered = await mutations.submitAuthorized(by, actionId, action);
  if (answered.kind !== "result") return answered.kind;
  const { state } = answered.result;
  return state === "rejected" ? answered.result.engineResult : state;
}

const refused = async ({ commandId }: InstanceCancellation) => ({ kind: "semantic", commandId, outcome: "rejected", code: "host.capacity.stimulus" });
const tooManyOpenSteps = async ({ commandId }: InstanceCancellation) => ({ kind: "tooManyOpenSteps", commandId });

test("a cancellation is stored and audited before it is sent, about the instance and no step of it", async () => {
  await withStores(async (stores) => {
    const events: IncidentAuditEvent[] = [];
    const gateway = engine();
    const sending = gateway.cancelInstance.bind(gateway);
    const checked: Engine = Object.assign(gateway, { cancelInstance: async (request: InstanceCancellation) => {
      assert.equal((await stores.actions.get(request.commandId))?.state, "submitting");
      assert.deepEqual((await stores.actions.listUndeliveredAuditEvents()).map(({ event }) => event.outcome), ["reserved"]);
      return await sending(request);
    } });
    const answered = await service(stores, checked, (event) => { events.push(event); }).submitAuthorized(actor, "cancel", cancel);
    assert.deepEqual(answered, { kind: "result", result: { state: "committed", actionId: "cancel", interaction: cancel } });
    const { locator, instance } = publication;
    assert.deepEqual(gateway.cancellations, [{ locator, hostingProcessInstanceId: "incident-instance", commandId: "cancel" }]);
    assert.deepEqual(events.map((event) => ({ ...event })), ["reserved", "committed"].map((outcome) => ({
      eventId: `event-cancel-${outcome}`, actorId: "operator", recordedAt: "2026-12-28T00:00:00.001Z",
      hostingProcessInstanceId: "incident-instance", actionId: "cancel", actionKind: "cancelInstance", outcome,
    })));
    assert.deepEqual((await stores.actions.get("cancel"))?.binding, {
      actionId: "cancel", actorId: "operator", hostingInstance: instance, locator, interaction: cancel,
    });
  });
});

test("an instance whose incidents cannot be read is cancelled too", async () => {
  await withStores(async (stores) => {
    const gateway = engine();
    gateway.observeIncidents = async () => assert.fail("the cancellation of an instance reads no incident");
    assert.equal(await told(service(stores, gateway), "cancel", cancel), "committed");
  });
});

test("a cancellation whose answer was lost is sent again as the same, and ends the instance once", async () => {
  await withStores(async (stores) => {
    const gateway = engine({ arrived: "after" });
    const mutations = service(stores, gateway);
    assert.equal(await told(mutations, "arrived", cancel), "indeterminate");
    assert.equal(await told(mutations, "arrived", cancel), "committed");
    assert.equal(await told(mutations, "arrived", cancel), "committed");
    assert.deepEqual(gateway.sent, ["arrived", "arrived"], "a committed cancellation is never sent again");
  });
});

test("another's cancellation is told as another's only when no earlier sending of this one is uncertain", async () => {
  await withStores(async (stores) => {
    const mutations = service(stores, engine({ uncertain: "before" }));
    assert.equal(await told(mutations, "uncertain", cancel), "indeterminate");
    assert.equal(await told(mutations, "first", cancel, other), "committed");
    assert.deepEqual(await told(mutations, "sent-once", cancel), { kind: "processClosed", status: "cancelled" });
    assert.equal(await told(mutations, "uncertain", cancel), "outcomeUnknown", "the end may be this one's own");
    assert.equal(await told(mutations, "uncertain", cancel), "outcomeUnknown");
    assert.equal(await told(mutations, "first", cancel), "forbidden", "an action belongs to who submitted it");
  });
});

test("of two operators at once one ends the instance, and the other is told that it was ended", async () => {
  await withStores(async (stores) => {
    const mutations = service(stores, engine());
    const answers = await Promise.all([told(mutations, "one", cancel), told(mutations, "two", cancel, other)]);
    assert.deepEqual(answers.toSorted((left) => typeof left === "string" ? -1 : 1), ["committed", { kind: "processClosed", status: "cancelled" }]);
  });
});

test("an instance that ended meanwhile tells how it ended, and one known to be over takes no cancellation", async () => {
  for (const status of ["completed", "failed", "terminated"]) {
    await withStores(async (stores) => {
      const gateway = engine();
      gateway.end(status);
      const mutations = service(stores, gateway);
      assert.deepEqual(await told(mutations, "late", cancel), { kind: "processClosed", status });
      await stores.processes.recordObservation("incident-instance", "closed");
      assert.equal(await told(mutations, "later", cancel), "conflict");
      assert.equal(await stores.actions.get("later"), null);
      assert.deepEqual(gateway.sent, ["late"]);
    });
  }
});

test("an instance the platform does not know is told as unknown and not as over, and nothing is stored or sent", async () => {
  await withStores(async (stores) => {
    const gateway = engine();
    assert.equal(await told(service(stores, gateway), "elsewhere", { ...cancel, processInstanceId: "unregistered" }), "notFound");
    assert.equal(await stores.actions.get("elsewhere"), null);
    assert.deepEqual(gateway.sent, []);
  });
});

test("a cancellation beside an open Retry or an open release, leaves no answer that is not proven, and none is taken after it", async () => {
  for (const [name, beside] of [["Retry", retry], ["release", release]] as const) {
    await withStores(async (stores) => {
      const mutations = service(stores, engine({ open: "before" }));
      assert.equal(await told(mutations, "open", beside), "indeterminate", name);
      assert.equal(await told(mutations, "cancel", cancel), "committed", name);
      assert.equal(await told(mutations, "open", beside), "outcomeUnknown", name);
    });
    await withStores(async (stores) => {
      const mutations = service(stores, engine({ open: "after" }));
      assert.equal(await told(mutations, "open", beside), "indeterminate", name);
      assert.equal(await told(mutations, "cancel", cancel), "committed", name);
      assert.equal(await told(mutations, "open", beside), "committed", name);
    });
    await withStores(async (stores) => {
      const mutations = service(stores, engine({ cancel: "before" }));
      assert.equal(await told(mutations, "cancel", cancel), "indeterminate", name);
      assert.equal(await told(mutations, "beside", beside), "cancelUnderway", name);
      assert.equal(await told(mutations, "cancel", cancel), "committed", name);
    });
    await withStores(async (stores) => {
      const mutations = service(stores, engine({ cancel: "after" }));
      assert.equal(await told(mutations, "cancel", cancel), "indeterminate", name);
      assert.equal(await told(mutations, "beside", beside), "conflict", name);
      assert.equal(await told(mutations, "cancel", cancel), "committed", name);
    });
  }
});

test("an instance that stopped without an end ends each action, and after an uncertain sending as unknown", async () => {
  await withStores(async (stores) => {
    const stopped: Engine = engine();
    const mutations = service(stores, stopped);
    const answer = (commandId: string) => ({ kind: "processClosed", commandId, receipt: { processInstanceId: "incident-instance", status: "running" } });
    stopped.cancelInstance = async ({ commandId }) => answer(commandId);
    stopped.releaseHeldStep = async ({ commandId }) => answer(commandId);
    stopped.submitIncidentOperation = async ({ stimulus: { commandId } }) => answer(commandId);
    for (const [actionId, action] of Object.entries({ cancel, retry, release })) {
      assert.deepEqual(await told(mutations, actionId, action), { kind: "processStopped" }, actionId);
      assert.deepEqual((await stores.actions.get(actionId))?.result, { state: "rejected", actionId, interaction: action, engineResult: { kind: "processStopped" } });
    }
    const lost: Engine = engine({ "cancel-later": "before" });
    assert.equal(await told(service(stores, lost), "cancel-later", cancel), "indeterminate");
    assert.equal(await told(mutations, "cancel-later", cancel), "outcomeUnknown");
  });
});

test("too many open steps refuse only this action, and only where the engine's gateway says so", async () => {
  await withStores(async (stores) => {
    const gateway: Engine = engine();
    const mutations = service(stores, gateway);
    gateway.cancelInstance = tooManyOpenSteps;
    assert.deepEqual(await told(mutations, "too-large", cancel), { kind: "tooManyOpenSteps" });
    gateway.submitIncidentOperation = async ({ stimulus: { commandId } }) => ({ kind: "tooManyOpenSteps", commandId });
    assert.equal(await told(mutations, "retry", retry), "indeterminate");
    gateway.cancelInstance = refused;
    assert.deepEqual(await told(mutations, "refused", cancel), { kind: "semantic", outcome: "rejected" });
    const lost: Engine = engine({ "too-large-later": "before" });
    assert.equal(await told(service(stores, lost), "too-large-later", cancel), "indeterminate");
    lost.cancelInstance = tooManyOpenSteps;
    assert.equal(await told(service(stores, lost), "too-large-later", cancel), "outcomeUnknown");
  });
});

test("an answer that proves nothing leaves the cancellation open", async () => {
  await withStores(async (stores) => {
    const answers: Readonly<Record<string, (commandId: string) => unknown>> = {
      noRoom: (commandId) => ({ kind: "notTaken", commandId, code: "host.capacity.updates" }),
      noInstance: (commandId) => ({ kind: "processUnknown", commandId, processInstanceId: "incident-instance" }),
      closedElsewhere: (commandId) => ({ kind: "processClosed", commandId, receipt: { processInstanceId: "another", status: "cancelled" } }),
      endUnknown: (commandId) => ({ kind: "processClosed", commandId, receipt: { processInstanceId: "incident-instance", status: "unknown" } }),
      endUnread: (commandId) => ({ kind: "processClosed", commandId, receipt: { processInstanceId: "incident-instance", status: null } }),
      stoppedElsewhere: (commandId) => ({ kind: "processClosed", commandId, receipt: { processInstanceId: "another", status: "running" } }),
      moreThanTooMany: (commandId) => ({ kind: "tooManyOpenSteps", commandId, limit: 1 }),
      anotherCommand: () => ({ kind: "semantic", commandId: "another", outcome: "committed", code: null }),
      noKind: () => null,
    };
    const gateway: Engine = Object.assign(engine(), { cancelInstance: async ({ commandId }: InstanceCancellation) => answers[commandId]!(commandId) });
    for (const actionId of Object.keys(answers)) {
      const expected = { state: "indeterminate", actionId, interaction: cancel };
      assert.deepEqual(await service(stores, gateway).submitAuthorized(actor, actionId, cancel), { kind: "result", result: expected }, actionId);
      assert.deepEqual(decodeIncidentActionResult(expected), expected, actionId);
    }
  });
});
