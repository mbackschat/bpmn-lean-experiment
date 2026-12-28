import assert from "node:assert/strict";
import { test } from "node:test";

import type {
  IncidentAuditEvent,
  PublicEffectIncidentId,
  PublicHeldStepId,
  WorkAuditEvent,
} from "@bpmn-lean/platform-contracts";
import type {
  AuditRepository,
  IncidentAuditRepository,
  StoredAuditEvent,
  StoredIncidentAuditEvent,
} from "@bpmn-lean/platform-audit";

export type AuditRepositoryHarness = Readonly<{
  work: AuditRepository;
  incident: IncidentAuditRepository;
  publishWork: (item: StoredAuditEvent) => Promise<void>;
  publishIncident: (item: StoredIncidentAuditEvent) => Promise<void>;
  dispose: () => Promise<void>;
}>;

export function registerAuditRepositoryContract(
  name: string,
  createHarness: () => Promise<AuditRepositoryHarness>,
): void {
  registerDeceptiveNames(name, createHarness);

  test(`${name} applies exact Work audit source ordinals and rejects divergence`, async () => {
    await withHarness(createHarness, async ({ work, publishWork }) => {
      const first = workItem(1);
      await assert.rejects(work.record(workItem(2)), /conflict|unavailable/u);
      await publishWork(first);
      assert.equal(await work.record(first), 1);
      assert.equal(await work.record(first), 1);
      await assert.rejects(
        work.record(workItem(1, { actorId: "changed" })),
        /conflict/u,
      );
      const collision = workItem(2, {
        eventId: "work-event-collision",
        action: first.event.action,
      });
      await assert.rejects(async () => {
        await publishWork(collision);
        await work.record(collision);
      }, /conflict|duplicate|unique/u);
    });
  });

  test(`${name} applies exact incident audit source ordinals and rejects divergence`, async () => {
    await withHarness(createHarness, async ({ incident, publishIncident }) => {
      const first = incidentItem(1);
      await assert.rejects(incident.record(incidentItem(2)), /conflict|unavailable/u);
      await publishIncident(first);
      assert.equal(await incident.record(first), 1);
      assert.equal(await incident.record(first), 1);
      await assert.rejects(
        incident.record(incidentItem(1, { actorId: "changed" })),
        /conflict/u,
      );
      const collision = incidentItem(2, {
        eventId: "incident-event-collision",
        actionId: first.event.actionId,
        outcome: first.event.outcome,
      });
      await assert.rejects(async () => {
        await publishIncident(collision);
        await incident.record(collision);
      }, /conflict|duplicate|unique/u);
    });
  });

  test(`${name} records every generation of one incident in source order`, async () => {
    await withHarness(createHarness, async ({ incident, publishIncident }) => {
      const generations = [1, 2, 3, Number.MAX_SAFE_INTEGER];
      const items = generations.map((generation, index) => incidentItem(index + 1, { incidentId: serviceIncident(generation) }));
      for (const item of items) {
        await publishIncident(item);
        assert.equal(await incident.record(item), item.ordinal);
        assert.equal(await incident.record(item), item.ordinal);
      }
      assert.deepEqual(await incident.search({ limit: 10 }), items);
      for (const [index, generation] of generations.entries()) {
        assert.deepEqual(await incident.search({ incidentId: serviceIncident(generation), limit: 10 }), [items[index]]);
      }
    });
  });

  test(`${name} records the release of a held step beside an incident's Retry and finds each`, async () => {
    await withHarness(createHarness, async ({ incident, publishIncident }) => {
      const retry = incidentItem(1);
      const releases = [2, 3].map((ordinal) => releaseItem(ordinal, ordinal));
      for (const item of [retry, ...releases]) {
        await publishIncident(item);
        assert.equal(await incident.record(item), item.ordinal);
        assert.equal(await incident.record(item), item.ordinal);
      }
      assert.deepEqual(await incident.search({ limit: 10 }), [retry, ...releases]);
      assert.deepEqual(await incident.search({ actionKind: "releaseHeldStep", limit: 10 }), releases);
      assert.deepEqual(await incident.search({ incidentId: { effectId: heldOccurrence, generation: 2 }, limit: 10 }), []);
      const snapshot = await incident.snapshotHostingProcessInstance("host", { maxEvents: 10, maxStoredBytes: 100_000 });
      assert.deepEqual(snapshot.events, [retry, ...releases].map(({ event }) => event));
      await assert.rejects(incident.record(releaseItem(3, 4)), /conflict/u);
    });
  });

  test(`${name} records the cancellation of an instance, which has no step, and finds it by its kind and its instance`, async () => {
    await withHarness(createHarness, async ({ incident, publishIncident }) => {
      const retry = incidentItem(1);
      const cancellation = cancellationItem(2);
      for (const item of [retry, cancellation]) {
        await publishIncident(item);
        assert.equal(await incident.record(item), item.ordinal);
        assert.equal(await incident.record(item), item.ordinal);
      }
      assert.deepEqual(await incident.search({ limit: 10 }), [retry, cancellation]);
      assert.deepEqual(await incident.search({ actionKind: "cancelInstance", limit: 10 }), [cancellation]);
      assert.deepEqual(await incident.search({ hostingProcessInstanceId: "host", limit: 10 }), [retry, cancellation]);
      assert.deepEqual(await incident.search({ incidentId: retry.event.incidentId, limit: 10 }), [retry]);
      const snapshot = await incident.snapshotHostingProcessInstance("host", { maxEvents: 10, maxStoredBytes: 100_000 });
      assert.deepEqual(snapshot.events, [retry.event, cancellation.event]);
    });
  });

  test(`${name} preserves numeric Work ordering, filters, paging, snapshots, and NUL`, async () => {
    await withHarness(createHarness, async ({ work, publishWork }) => {
      for (let ordinal = 1; ordinal <= 12; ordinal += 1) {
        const item = workItem(ordinal, ordinal === 11 ? {
          actorId: "actor\0eleven",
          hostingProcessInstanceId: "host\0eleven",
          taskId: {
            processInstanceId: "task\0eleven",
            elementId: "Review\0eleven",
            activation: 11,
          },
        } : {});
        await publishWork(item);
        await work.record(item);
      }
      assert.deepEqual(
        (await work.search({ actorId: "actor", limit: 20 })).map(({ ordinal }) => ordinal),
        [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12],
      );
      assert.deepEqual(
        (await work.search({ actorId: "actor", afterOrdinal: 9, limit: 2 }))
          .map(({ ordinal }) => ordinal),
        [10, 12],
      );
      assert.deepEqual(
        (await work.search({
          actorId: "actor\0eleven",
          taskProcessInstanceId: "task\0eleven",
          hostingProcessInstanceId: "host\0eleven",
          actionKind: "claim",
          limit: 2,
        })).map(({ ordinal }) => ordinal),
        [11],
      );
      const snapshot = await work.snapshotHostingProcessInstance("host", {
        maxEvents: 20,
        maxStoredBytes: 100_000,
      });
      assert.deepEqual(
        snapshot.events.map(({ eventId }) => eventId),
        [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12].map((n) => `work-event-${n}`),
      );
      assert.equal(snapshot.headEventId, "work-event-12");
    });
  });

  test(`${name} preserves numeric incident ordering, filters, paging, snapshots, and NUL`, async () => {
    await withHarness(createHarness, async ({ incident, publishIncident }) => {
      for (let ordinal = 1; ordinal <= 12; ordinal += 1) {
        const item = incidentItem(ordinal, ordinal === 11 ? {
          actorId: "operator\0eleven",
          hostingProcessInstanceId: "host\0eleven",
          incidentId: {
            effectId: {
              processInstanceId: "host\0eleven",
              elementId: "Service\0eleven",
              activation: 11,
            },
            generation: 1,
          },
        } : {});
        await publishIncident(item);
        await incident.record(item);
      }
      assert.deepEqual(
        (await incident.search({ afterOrdinal: 8, limit: 4 })).map(({ ordinal }) => ordinal),
        [9, 10, 11, 12],
      );
      assert.deepEqual(
        (await incident.search({
          actorId: "operator\0eleven",
          hostingProcessInstanceId: "host\0eleven",
          incidentId: {
            effectId: {
              processInstanceId: "host\0eleven",
              elementId: "Service\0eleven",
              activation: 11,
            },
            generation: 1,
          },
          actionKind: "retryIncident",
          limit: 2,
        })).map(({ ordinal }) => ordinal),
        [11],
      );
      const snapshot = await incident.snapshotHostingProcessInstance("host", {
        maxEvents: 20,
        maxStoredBytes: 100_000,
      });
      assert.deepEqual(
        snapshot.events.map(({ eventId }) => eventId),
        [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12]
          .map((n) => `incident-event-${n}`),
      );
      assert.equal(snapshot.headEventId, "incident-event-12");
    });
  });
}

/** Names that spell a member of an event, and names of which one begins the other, once escaped in the event's JSON. */
const deceptiveNames = ["b", 'a","actorId":"b', 'b","actorId":"a', "b\\", 'b"', "b\0"] as const;

function registerDeceptiveNames(name: string, createHarness: () => Promise<AuditRepositoryHarness>): void {
  test(`${name} filters by names that spell a member of the event`, async () => {
    await withHarness(createHarness, async ({ work, publishWork, incident, publishIncident }) => {
      for (const [index, actorId] of deceptiveNames.entries()) {
        const workEvent = workItem(index + 1, { actorId });
        await publishWork(workEvent);
        await work.record(workEvent);
        const incidentEvent = incidentItem(index + 1, { actorId });
        await publishIncident(incidentEvent);
        await incident.record(incidentEvent);
      }
      for (const [index, actorId] of deceptiveNames.entries()) {
        assert.deepEqual((await work.search({ actorId, limit: 10 })).map(({ ordinal }) => ordinal), [index + 1], actorId);
        assert.deepEqual((await incident.search({ actorId, limit: 10 })).map(({ ordinal }) => ordinal), [index + 1], actorId);
      }
    });
  });
}

function serviceIncident(generation: number): PublicEffectIncidentId {
  return { effectId: { processInstanceId: "host", elementId: "Service", activation: 1 }, generation };
}

export function workItem(
  ordinal: number,
  overrides: Partial<WorkAuditEvent> = {},
): StoredAuditEvent {
  const event: WorkAuditEvent = {
    eventId: `work-event-${ordinal}`,
    actorId: "actor",
    recordedAt: `2026-08-17T10:00:${String(ordinal).padStart(2, "0")}.000Z`,
    hostingProcessInstanceId: "host",
    taskId: {
      processInstanceId: `task-${ordinal}`,
      elementId: "Review",
      activation: ordinal,
    },
    action: {
      kind: "claim",
      actionId: `work-action-${ordinal}`,
      outcome: "claimed",
    },
    ...overrides,
  };
  return { ordinal, event };
}

export function incidentItem(
  ordinal: number,
  overrides: Partial<IncidentAuditEventOf<PublicEffectIncidentId>> = {},
): StoredIncidentAuditEvent & Readonly<{ event: IncidentAuditEventOf<PublicEffectIncidentId> }> {
  const event: IncidentAuditEventOf<PublicEffectIncidentId> = {
    eventId: `incident-event-${ordinal}`,
    actorId: "operator",
    recordedAt: `2026-08-17T11:00:${String(ordinal).padStart(2, "0")}.000Z`,
    hostingProcessInstanceId: "host",
    incidentId: {
      effectId: {
        processInstanceId: "host",
        elementId: "Service",
        activation: ordinal,
      },
      generation: 1,
    },
    actionId: `incident-action-${ordinal}`,
    actionKind: "retryIncident",
    outcome: "reserved",
    ...overrides,
  };
  return { ordinal, event };
}

type IncidentAuditEventOf<Id> = Extract<IncidentAuditEvent, Readonly<{ incidentId: Id }>>;

const heldOccurrence = { processInstanceId: "called", elementId: "Service", activation: 1 } as const;

function releaseItem(ordinal: number, number: PublicHeldStepId["number"]): StoredIncidentAuditEvent {
  return { ordinal, event: {
    eventId: `release-event-${ordinal}`, actorId: "operator", recordedAt: "2026-12-28T00:00:00.000Z", hostingProcessInstanceId: "host",
    heldStepId: { life: "life-1", number, occurrence: { ...heldOccurrence, role: "job" } },
    actionId: `release-${ordinal}`, actionKind: "releaseHeldStep", outcome: "reserved",
  } };
}

function cancellationItem(ordinal: number): StoredIncidentAuditEvent {
  return { ordinal, event: {
    eventId: `cancellation-event-${ordinal}`, actorId: "operator", recordedAt: "2026-12-28T00:00:00.000Z", hostingProcessInstanceId: "host",
    actionId: `cancellation-${ordinal}`, actionKind: "cancelInstance", outcome: "reserved",
  } };
}

async function withHarness(
  createHarness: () => Promise<AuditRepositoryHarness>,
  run: (harness: AuditRepositoryHarness) => Promise<void>,
): Promise<void> {
  const harness = await createHarness();
  try {
    await run(harness);
  } finally {
    await harness.dispose();
  }
}
