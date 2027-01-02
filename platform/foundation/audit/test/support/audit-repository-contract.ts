import assert from "node:assert/strict";
import { test } from "node:test";

import { DiagnosedFailure, FailureDiagnosis, InvalidAuditCursorError } from "@bpmn-lean/platform-contracts";
import type {
  HistoryComparison,
  IncidentAuditEvent,
  PublicEffectIncidentId,
  PublicHeldStepId,
  WorkAuditEvent,
} from "@bpmn-lean/platform-contracts";
import { AuditSearchService, IncidentAuditSearchService } from "@bpmn-lean/platform-audit";
import type {
  AuditRepository,
  HistoryReading,
  IncidentAuditRepository,
  StoredAuditEvent,
  StoredIncidentAuditEvent,
} from "@bpmn-lean/platform-audit";

import { printedStatements } from "../../../../../scripts/backup-guide-commands.ts";

export type AuditRepositoryHarness = Readonly<{
  work: AuditRepository;
  incident: IncidentAuditRepository;
  publishWork: (item: StoredAuditEvent) => Promise<void>;
  publishIncident: (item: StoredIncidentAuditEvent) => Promise<void>;
  /** The rows of one statement in the words of PostgreSQL. */
  ask: (statement: string) => Promise<readonly Readonly<Record<string, unknown>>[]>;
  dispose: () => Promise<void>;
}>;

/** What a look shows of a history that says it is whole, with the place of each event. */
export async function wholeEvents<Event>(look: Promise<HistoryReading<Event>>): Promise<readonly Readonly<{ ordinal: number; event: Event }>[]> {
  const { entries, completeness } = await look;
  assert.deepEqual([completeness.damaged, completeness.missing], [0, 0]);
  return entries.map((entry) => {
    assert.ok(entry.kind === "whole", entry.kind);
    return { ordinal: entry.ordinal, event: entry.event };
  });
}

/** `withoutHead` is what a look gives of a history whose own record lost its head: the other record alone, or why it is refused. */
export function registerAuditRepositoryContract(
  name: string,
  createHarness: () => Promise<AuditRepositoryHarness>,
  withoutHead: typeof HistoryComparison.OneRecordUsable | typeof FailureDiagnosis.ActionHistoryDisagrees,
): void {
  registerDeceptiveNames(name, createHarness);
  registerNewestFirst(name, createHarness);

  test(`${name}: a history without its head says that it does not agree with the actions`, async () => {
    await withHarness(createHarness, async ({ work, publishWork, incident, publishIncident, ask }) => {
      await publishWork(workItem(1));
      await publishIncident(incidentItem(1));
      const heads = ["audit_work_sink_head", "audit_incident_sink_head"] as const;
      for (const head of heads) await ask(`DELETE FROM bpmn_platform.${head}`);
      try {
        for (const step of [
          () => work.record(workItem(1)), () => incident.record(incidentItem(1)),
        ]) await assert.rejects(step, ({ cause }: Error) => cause instanceof DiagnosedFailure && cause.diagnosis === FailureDiagnosis.ActionHistoryDisagrees);
        for (const look of [() => work.search({ actorId: "actor", limit: 1 }), () => incident.search({ limit: 1 })]) {
          assert.equal(await look().then(({ completeness }) => completeness.comparison, ({ cause }: Error) => (cause as DiagnosedFailure).diagnosis), withoutHead);
        }
      } finally {
        for (const head of heads) await ask(`INSERT INTO bpmn_platform.${head} (singleton, head) VALUES (true, 0)`);
      }
    });
  });

  test(`${name}: the guide's queries read the second copy of who acted on one instance`, async () => {
    await withHarness(createHarness, async ({ work, publishWork, incident, publishIncident, ask }) => {
      const items = ["order-1", "order-10", "order-1"].map((hostingProcessInstanceId, index) =>
        [workItem(index + 1, { hostingProcessInstanceId }), incidentItem(index + 1, { hostingProcessInstanceId })] as const);
      for (const [task, step] of items) {
        await publishWork(task);
        await work.record(task);
        await publishIncident(step);
        await incident.record(step);
      }
      const printed = await printedStatements("The second copy of who acted");
      assert.equal(printed.length, 2);
      for (const [index, statement] of printed.entries()) {
        const rows = await ask(statement.replace("the ID of the instance", "order-1"));
        assert.deepEqual(rows.map(({ ordinal, event_json }) => [Number(ordinal), JSON.parse(String(event_json))]), [items[0]!, items[2]!].map((item) => [item[index]!.ordinal, item[index]!.event]));
      }
    });
  });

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
      assert.deepEqual(await wholeEvents(incident.search({ limit: 10 })), items);
      for (const [index, generation] of generations.entries()) {
        assert.deepEqual(await wholeEvents(incident.search({ incidentId: serviceIncident(generation), limit: 10 })), [items[index]]);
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
      assert.deepEqual(await wholeEvents(incident.search({ limit: 10 })), [retry, ...releases]);
      assert.deepEqual(await wholeEvents(incident.search({ actionKind: "releaseHeldStep", limit: 10 })), releases);
      assert.deepEqual(await wholeEvents(incident.search({ incidentId: { effectId: heldOccurrence, generation: 2 }, limit: 10 })), []);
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
      assert.deepEqual(await wholeEvents(incident.search({ limit: 10 })), [retry, cancellation]);
      assert.deepEqual(await wholeEvents(incident.search({ actionKind: "cancelInstance", limit: 10 })), [cancellation]);
      assert.deepEqual(await wholeEvents(incident.search({ hostingProcessInstanceId: "host", limit: 10 })), [retry, cancellation]);
      assert.deepEqual(await wholeEvents(incident.search({ incidentId: retry.event.incidentId, limit: 10 })), [retry]);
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
        (await wholeEvents(work.search({ actorId: "actor", limit: 20 }))).map(({ ordinal }) => ordinal),
        [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12],
      );
      assert.deepEqual(
        (await wholeEvents(work.search({ actorId: "actor", afterOrdinal: 9, limit: 2 })))
          .map(({ ordinal }) => ordinal),
        [10, 12],
      );
      assert.deepEqual(
        (await wholeEvents(work.search({
          actorId: "actor\0eleven",
          taskProcessInstanceId: "task\0eleven",
          hostingProcessInstanceId: "host\0eleven",
          actionKind: "claim",
          limit: 2,
        }))).map(({ ordinal }) => ordinal),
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
        (await wholeEvents(incident.search({ afterOrdinal: 8, limit: 4 }))).map(({ ordinal }) => ordinal),
        [9, 10, 11, 12],
      );
      assert.deepEqual(
        (await wholeEvents(incident.search({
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
        }))).map(({ ordinal }) => ordinal),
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
        assert.deepEqual((await wholeEvents(work.search({ actorId, limit: 10 }))).map(({ ordinal }) => ordinal), [index + 1], actorId);
        assert.deepEqual((await wholeEvents(incident.search({ actorId, limit: 10 }))).map(({ ordinal }) => ordinal), [index + 1], actorId);
      }
    });
  });
}

function registerNewestFirst(name: string, createHarness: () => Promise<AuditRepositoryHarness>): void {
  test(`${name} reads both streams from the newest event back, unmoved by events recorded in between`, async () => {
    await withHarness(createHarness, async ({ work, publishWork, incident, publishIncident }) => {
      const record = async (ordinal: number): Promise<void> => {
        // Beside the reader's events stand those of somebody else, whom neither filter lets in.
        const actorId = ordinal % 3 === 0 ? "somebody else" : "reader";
        const workEvent = workItem(ordinal, { actorId });
        await publishWork(workEvent);
        await work.record(workEvent);
        const incidentEvent = incidentItem(ordinal, { actorId });
        await publishIncident(incidentEvent);
        await incident.record(incidentEvent);
      };
      for (let ordinal = 1; ordinal <= 11; ordinal += 1) await record(ordinal);
      const streams = [
        ["work", new AuditSearchService(work)],
        ["incident", new IncidentAuditSearchService(incident)],
      ] as const;
      const eventIds = (page: Readonly<{ events: readonly Readonly<{ eventId: string }>[] }>): readonly string[] => page.events.map(({ eventId }) => eventId);
      const pages = new Map<string, Readonly<{ ascending: string; newest: string }>>();
      for (const [stream, service] of streams) {
        const newest = await service.search({ actorId: "reader", order: "newestFirst", limit: 3 });
        assert.deepEqual(eventIds(newest), [11, 10, 8].map((ordinal) => `${stream}-event-${ordinal}`));
        const ascending = await service.search({ actorId: "reader", limit: 3 });
        assert.deepEqual(eventIds(ascending), [1, 2, 4].map((ordinal) => `${stream}-event-${ordinal}`));
        pages.set(stream, { ascending: ascending.nextCursor!, newest: newest.nextCursor! });
      }
      for (const ordinal of [12, 13, 14]) await record(ordinal);
      for (const [stream, service] of streams) {
        const { ascending, newest } = pages.get(stream)!;
        const second = await service.search({ actorId: "reader", order: "newestFirst", cursor: newest, limit: 3 });
        assert.deepEqual(eventIds(second), [7, 5, 4].map((ordinal) => `${stream}-event-${ordinal}`));
        const last = await service.search({ actorId: "reader", order: "newestFirst", cursor: second.nextCursor!, limit: 3 });
        assert.deepEqual([eventIds(last), last.nextCursor], [[2, 1].map((ordinal) => `${stream}-event-${ordinal}`), null]);
        assert.deepEqual(eventIds(await service.search({ actorId: "reader", order: "newestFirst", limit: 1 })), [`${stream}-event-14`]);

        await assert.rejects(service.search({ actorId: "reader", order: "newestFirst", cursor: ascending, limit: 3 }), InvalidAuditCursorError);
        await assert.rejects(service.search({ actorId: "reader", cursor: newest, limit: 3 }), InvalidAuditCursorError);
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
    recordedAt: new Date(Date.UTC(2026, 7, 17, 10, 0, ordinal)).toISOString(),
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
    recordedAt: new Date(Date.UTC(2026, 7, 17, 11, 0, ordinal)).toISOString(),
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

export function releaseItem(ordinal: number, number: PublicHeldStepId["number"]): StoredIncidentAuditEvent {
  return { ordinal, event: {
    eventId: `release-event-${ordinal}`, actorId: "operator", recordedAt: "2026-12-28T00:00:00.000Z", hostingProcessInstanceId: "host",
    heldStepId: { life: "life-1", number, occurrence: { ...heldOccurrence, role: "job" } },
    actionId: `release-${ordinal}`, actionKind: "releaseHeldStep", outcome: "reserved",
  } };
}

export function cancellationItem(ordinal: number): StoredIncidentAuditEvent {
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
