import assert from "node:assert/strict";
import { test } from "node:test";

import { DamagedEntryKind, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

import { PostgresqlIncidentActionRepository, PostgresqlIncidentAuditRecoveryStep } from "@bpmn-lean/platform-operate";

import { mistake } from "../../../contracts/test/support/mistaken-decoder.ts";

const first = {
  ordinal: 1,
  event: {
    eventId: "incident-event\u00001",
    actorId: "operator",
    recordedAt: "2026-08-17T12:00:01.000Z",
    hostingProcessInstanceId: "host",
    incidentId: {
      effectId: { processInstanceId: "host", elementId: "Service", activation: 1 },
      generation: 1 as const,
    },
    actionId: "incident-action-1",
    actionKind: "retryIncident" as const,
    outcome: "reserved" as const,
  },
};

test("prepares a detached incident audit prefix with zero sink or acknowledgement writes", async () => {
  const pending = [first, {
    ordinal: 2,
    event: { ...first.event, eventId: "incident-event-2", actionId: "incident-action-2" },
  }, {
    ordinal: 3,
    event: { ...first.event, eventId: "incident-event-3", actionId: "incident-action-3" },
  }];
  const applied: string[] = [];
  const step = await new PostgresqlIncidentAuditRecoveryStep({
    source: {
      listUndeliveredAuditEvents: async (limit) => pending.slice(0, limit),
      applyAuditAcknowledgement: async (_session, item) => {
        applied.push(`ack:${item.event.eventId}`);
      },
    },
    sink: {
      applyAuditRecord: async (_session, item) => {
        applied.push(`sink:${item.event.eventId}`);
        return item.ordinal;
      },
    },
  }).prepare(streamKey, 2);

  assert.deepEqual(applied, []);
  pending[0]!.event.eventId = "mutated-after-prepare";
  await step.apply(unusedSession);
  assert.deepEqual(applied, [
    "sink:incident-event\u00001",
    "ack:incident-event\u00001",
    "sink:incident-event-2",
    "ack:incident-event-2",
  ]);
});

test("simulated lease loss leaves the prepared incident audit prefix untouched", async () => {
  let writes = 0;
  await new PostgresqlIncidentAuditRecoveryStep({
    source: {
      listUndeliveredAuditEvents: async () => [first],
      applyAuditAcknowledgement: async () => { writes += 1; },
    },
    sink: {
      applyAuditRecord: async (_session, item) => {
        writes += 1;
        return item.ordinal;
      },
    },
  }).prepare(streamKey, 1);

  assert.equal(writes, 0);
});

test("rejects a noncanonical incident audit key before source or sink work", async () => {
  let calls = 0;
  const recovery = new PostgresqlIncidentAuditRecoveryStep({
    source: {
      listUndeliveredAuditEvents: async () => {
        calls += 1;
        return [];
      },
      applyAuditAcknowledgement: async () => { calls += 1; },
    },
    sink: {
      applyAuditRecord: async () => {
        calls += 1;
        return 1;
      },
    },
  });
  await assert.rejects(
    recovery.prepare(Uint8Array.of(0xc0, 0xaf), 1),
    /exact UTF-8 stream/u,
  );
  assert.equal(calls, 0);
});

test("does not acknowledge when the incident audit sink returns another ordinal", async () => {
  let acknowledgements = 0;
  const prepared = await new PostgresqlIncidentAuditRecoveryStep({
    source: {
      listUndeliveredAuditEvents: async () => [first],
      applyAuditAcknowledgement: async () => { acknowledgements += 1; },
    },
    sink: {
      applyAuditRecord: async (_session, item) => item.ordinal + 1,
    },
  }).prepare(streamKey, 1);

  await assert.rejects(prepared.apply(unusedSession), /different source ordinal/u);
  assert.equal(acknowledgements, 0);
});

test("the sound events before a damaged one are delivered in their order, and then it is named by its number and nothing passes it", async () => {
  const row = (ordinal: number, over: object = {}) => {
    const event = { ...first.event, eventId: `event-${String(ordinal)}` };
    return {
      ordinal: String(ordinal), event_id: Buffer.from(event.eventId), action_id: Buffer.from(event.actionId), action_outcome: event.outcome,
      event_json: JSON.stringify(event), delivered: false, ...over,
    };
  };
  const cut = row(2, { event_json: '{"eventId' });
  const sentFrom = async (rows: readonly object[]) => {
    const sent: number[] = [];
    const prepared = await new PostgresqlIncidentAuditRecoveryStep({
      source: new PostgresqlIncidentActionRepository({ query: async () => ({ rows }) } as never),
      sink: { applyAuditRecord: async (_session, { ordinal }) => { sent.push(ordinal); throw new Error("stop after the sink"); } },
    }).prepare(streamKey, 10);
    await prepared.apply(unusedSession).catch(() => undefined);
    return sent;
  };
  const listed = async (rows: readonly object[]) =>
    (await new PostgresqlIncidentActionRepository({ query: async () => ({ rows }) } as never).listUndeliveredAuditEvents(10)).map(({ ordinal }) => ordinal);
  assert.deepEqual(await listed([row(1), row(3), row(4)]), [1, 3, 4]);
  assert.deepEqual(await listed([row(1), row(3), cut, row(5)]), [1, 3]);
  assert.deepEqual(await sentFrom([row(1), cut, row(3)]), [1]);
  for (const damaged of [cut, row(2, { action_outcome: "rejected" }), row(2, { event_id: Buffer.from("another") })]) {
    await assert.rejects(sentFrom([damaged, row(3)]), { message: FailureDiagnosis.AuditEventDamaged, entry: { kind: DamagedEntryKind.IncidentAuditEvent, ordinal: 2 } });
  }
  const mistaken = Object.defineProperty(row(2), "event_json", { get: () => { throw mistake; } });
  await assert.rejects(sentFrom([mistaken]), { message: FailureDiagnosis.RecordNotUnderstood, entry: { kind: DamagedEntryKind.IncidentAuditEvent, ordinal: 2 }, cause: mistake });
});

const streamKey = new TextEncoder().encode("stream");

const unusedSession = {
  query: async () => assert.fail("the fake recovery ports own their test mutations"),
} as PostgresqlSession;
