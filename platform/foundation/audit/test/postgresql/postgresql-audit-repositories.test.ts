import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { after, before, test } from "node:test";

import {
  AuditEventIntegrityError,
  IncidentAuditEventIntegrityError,
  PostgresqlAuditRepository,
  PostgresqlIncidentAuditRepository,
} from "@bpmn-lean/platform-audit";
import type { HistoryReading } from "@bpmn-lean/platform-audit";
import { HistoryComparison } from "@bpmn-lean/platform-contracts";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

import {
  incidentItem,
  registerAuditRepositoryContract,
  wholeEvents,
  workItem,
} from "../support/audit-repository-contract.ts";
import type {
  AuditRepositoryHarness,
} from "../support/audit-repository-contract.ts";
import { createHarness, createTestRuntime, migrateAuditDatabase, storedStreams } from "../support/postgresql-audit-harness.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const incidentGenerationsMigration = new URL(
  "../../migrations/0020_audit-incident-generations__7cfe4f4132f3962fcc5575f4c06fc25c7e696363af263998eaab06611b4c67c4.sql",
  import.meta.url,
);

if (baseUrl === undefined) {
  test("PostgreSQL audit repositories require the explicit real-database witness", {
    skip: "BPMN_TEST_POSTGRES_URL is not set",
  });
} else {
  const runtime = createTestRuntime(baseUrl);

  before(async () => {
    await migrateAuditDatabase(baseUrl);
  });

  after(async () => {
    await runtime.close();
  });

  registerAuditRepositoryContract(
    "PostgreSQL audit repositories",
    async () => await createHarness(runtime),
    HistoryComparison.OneRecordUsable,
  );

  test("migration 0020 keeps every recorded incident event and admits the later generations", async () => {
    const harness = await createHarness(runtime);
    try {
      const items = [incidentItem(1), incidentItem(2)];
      for (const item of items) {
        await harness.publishIncident(item);
        await harness.incident.record(item);
      }
      const sql = await readFile(incidentGenerationsMigration, "utf8");
      const recorded = `
        SELECT ordinal::text, event_id, action_id, incident_generation::text, event_json
        FROM bpmn_platform.audit_incident_events ORDER BY ordinal
      `;
      const setGeneration = "UPDATE bpmn_platform.audit_incident_events SET incident_generation = $1 WHERE ordinal = 2";
      await runtime.withDedicatedSession(async (session) => {
        await session.query({ text: "BEGIN" });
        try {
          await session.query({ text: `
            ALTER TABLE bpmn_platform.audit_incident_events
              DROP CONSTRAINT audit_incident_events_incident_generation_check;
            ALTER TABLE bpmn_platform.audit_incident_events ALTER COLUMN incident_generation TYPE integer;
            ALTER TABLE bpmn_platform.audit_incident_events
              ADD CONSTRAINT audit_incident_events_incident_generation_check CHECK (incident_generation = 1);
            ALTER TABLE bpmn_platform_meta.schema_epoch DROP CONSTRAINT schema_epoch_epoch_check;
            UPDATE bpmn_platform_meta.schema_epoch SET epoch = 19 WHERE singleton = true;
            ALTER TABLE bpmn_platform_meta.schema_epoch ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = 19)
          ` });
          const before = (await session.query({ text: recorded })).rows;
          assert.equal(before.length, items.length);
          await session.query({ text: sql });
          assert.deepEqual((await session.query({ text: recorded })).rows, before);
          assert.deepEqual((await session.query({ text: "SELECT epoch FROM bpmn_platform_meta.schema_epoch" })).rows, [{ epoch: 20 }]);
          for (const generation of [2, Number.MAX_SAFE_INTEGER]) {
            await session.query({ text: setGeneration, values: [generation] });
          }
          await session.query({ text: "SAVEPOINT invalid_generation" });
          await assert.rejects(session.query({ text: setGeneration, values: [0] }), { code: "23514" });
          await session.query({ text: "ROLLBACK TO SAVEPOINT invalid_generation" });
        } finally {
          await session.query({ text: "ROLLBACK" });
        }
      });
      await assert.rejects(
        runtime.transaction(async (session) => { await session.query({ text: sql }); }),
        /unexpected schema epoch before migration 0020/u,
      );
      assert.deepEqual(await wholeEvents(harness.incident.search({ limit: 10 })), items);
    } finally {
      await harness.dispose();
    }
  });

  test("a look waits for the delivery of what was stored before it and shows nothing stored meanwhile", async () => {
    const harness = await createHarness(runtime);
    await harness.publishWork(workItem(1));
    await harness.publishIncident(incidentItem(1));
    let answers = 0;
    const eachLooked = Promise.withResolvers<void>();
    const counting = {
      query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => {
        const answer = await runtime.query<Row>(query);
        answers += 1;
        if (answers === 4) eachLooked.resolve();
        return answer;
      },
      transaction: async () => assert.fail("a look opens no transaction"),
    };
    const work = new PostgresqlAuditRepository(counting);
    const incident = new PostgresqlIncidentAuditRepository(counting);
    const limits = { maxEvents: 10, maxStoredBytes: 100_000 };
    const looks = Promise.all([
      wholeEvents(work.search({ actorId: "actor", limit: 10 })).then((items) => items.map(({ event }) => event.eventId)),
      work.snapshotHostingProcessInstance("host", limits).then(({ events }) => events.map(({ eventId }) => eventId)),
      wholeEvents(incident.search({ limit: 10 })).then((items) => items.map(({ event }) => event.eventId)),
      incident.snapshotHostingProcessInstance("host", limits).then(({ events }) => events.map(({ eventId }) => eventId)),
    ]);
    // A look that fails first ends the test with its reason.
    await Promise.race([eachLooked.promise, looks]);
    await harness.publishWork(workItem(2));
    await harness.publishIncident(incidentItem(2));
    for (const ordinal of [1, 2]) {
      await harness.work.record(workItem(ordinal));
      await harness.incident.record(incidentItem(ordinal));
    }
    assert.deepEqual(await looks, [["work-event-1"], ["work-event-1"], ["incident-event-1"], ["incident-event-1"]]);
    assert.ok(answers > 4, String(answers));
  });

  test("a look marks what is not copied while the delivery keeps failing, and is whole after it", async () => {
    const harness = await createHarness(runtime, { limitMs: 200, intervalMs: 50 });
    await harness.publishWork(workItem(1));
    await harness.publishIncident(incidentItem(1));
    for (const look of [harness.work.search({ actorId: "actor", limit: 10 }), harness.incident.search({ limit: 10 })]) {
      const { entries, completeness } = await look;
      assert.deepEqual([entries.map(({ kind }) => kind), completeness], [["notCopied"], { comparison: "compared", damaged: 0, missing: 0, notCopied: 1 }]);
    }
    await harness.work.record(workItem(1));
    await harness.incident.record(incidentItem(1));
    assert.equal((await wholeEvents(harness.work.search({ actorId: "actor", limit: 10 }))).length, 1);
    assert.equal((await wholeEvents(harness.incident.search({ limit: 10 }))).length, 1);
  });

  test("applied retries revalidate both retained producer rows", async () => {
    const harness = await createHarness(runtime);
    try {
      const work = workItem(1);
      const incident = incidentItem(1);
      await harness.publishWork(work);
      await harness.publishIncident(incident);
      await harness.work.record(work);
      await harness.incident.record(incident);
      await runtime.query({
        text: "DELETE FROM bpmn_platform.work_audit_outbox WHERE ordinal = 1",
      });
      await runtime.query({
        text: "DELETE FROM bpmn_platform.operate_incident_action_audit_outbox WHERE ordinal = 1",
      });
      assert.deepEqual((await harness.work.search({ actorId: "actor", limit: 10 })).entries, [{ ...work, kind: "oneRecord" }]);
      assert.deepEqual((await harness.incident.search({ limit: 10 })).entries, [{ ...incident, kind: "oneRecord" }]);
      await assert.rejects(harness.work.record(work), /unavailable/u);
      await assert.rejects(harness.incident.record(incident), /unavailable/u);
    } finally {
      await harness.dispose();
    }
  });

  test("independent concurrent exact deliveries converge for both streams", async () => {
    const harness = await createHarness(runtime);
    try {
      const work = workItem(1);
      const incident = incidentItem(1);
      await harness.publishWork(work);
      await harness.publishIncident(incident);
      const workRepositories = Array.from({ length: 8 }, () => new PostgresqlAuditRepository(runtime));
      const incidentRepositories = Array.from(
        { length: 8 },
        () => new PostgresqlIncidentAuditRepository(runtime),
      );
      assert.deepEqual(
        await Promise.all(workRepositories.map(async (repository) => await repository.record(work))),
        Array.from({ length: 8 }, () => 1),
      );
      assert.deepEqual(
        await Promise.all(incidentRepositories.map(async (repository) => await repository.record(incident))),
        Array.from({ length: 8 }, () => 1),
      );
    } finally {
      await harness.dispose();
    }
  });

  test("concurrent distinct suffix attempts cannot falsely skip either stream head", async () => {
    const harness = await createHarness(runtime);
    try {
      const first = workItem(1);
      const second = workItem(2);
      await harness.publishWork(first);
      await harness.publishWork(second);
      const results = await Promise.allSettled([
        new PostgresqlAuditRepository(runtime).record(first),
        new PostgresqlAuditRepository(runtime).record(second),
      ]);
      assert.equal(results[0]?.status, "fulfilled");
      if (results[1]?.status === "rejected") assert.equal(await harness.work.record(second), 2);
      assert.deepEqual(
        (await wholeEvents(harness.work.search({ actorId: "actor", limit: 10 }))).map(({ ordinal }) => ordinal),
        [1, 2],
      );
      const firstIncident = incidentItem(1);
      const secondIncident = incidentItem(2);
      await harness.publishIncident(firstIncident);
      await harness.publishIncident(secondIncident);
      const incidentResults = await Promise.allSettled([
        new PostgresqlIncidentAuditRepository(runtime).record(firstIncident),
        new PostgresqlIncidentAuditRepository(runtime).record(secondIncident),
      ]);
      assert.equal(incidentResults[0]?.status, "fulfilled");
      if (incidentResults[1]?.status === "rejected") assert.equal(await harness.incident.record(secondIncident), 2);
      assert.deepEqual(
        (await wholeEvents(harness.incident.search({ limit: 10 }))).map(({ ordinal }) => ordinal),
        [1, 2],
      );
    } finally {
      await harness.dispose();
    }
  });

  test("an event is taken only behind the one before it, and one that waits is shown in its place", async () => {
    const harness = await createHarness(runtime, { limitMs: 100, intervalMs: 50 });
    const histories = [
      {
        ...storedStreams.work, publish: async (ordinal: number) => { await harness.publishWork(workItem(ordinal)); },
        record: async (ordinal: number) => await harness.work.record(workItem(ordinal)), refused: AuditEventIntegrityError,
        look: async () => await harness.work.search({ actorId: "actor", limit: 10 }), second: workItem(2).event,
      },
      {
        ...storedStreams.incident, publish: async (ordinal: number) => { await harness.publishIncident(incidentItem(ordinal)); },
        record: async (ordinal: number) => await harness.incident.record(incidentItem(ordinal)), refused: IncidentAuditEventIntegrityError,
        look: async () => await harness.incident.search({ limit: 10 }), second: incidentItem(2).event,
      },
    ] as const;
    for (const { sink, sinkHead, publish, record, refused, look, second } of histories) {
      const stored = async () => await harness.ask(`SELECT head::integer, (SELECT count(*)::integer FROM ${sink}) AS events FROM ${sinkHead}`);
      await publish(1);
      await publish(2);
      await assert.rejects(record(2), refused);
      assert.deepEqual(await stored(), [{ head: 0, events: 0 }], sink);

      assert.equal(await record(1), 1);
      const { entries, completeness } = await look();
      assert.deepEqual(entries.map(({ ordinal, kind }) => [ordinal, kind]), [[1, "whole"], [2, "notCopied"]], sink);
      assert.deepEqual(entries[1], { ordinal: 2, kind: "notCopied", event: second });
      assert.deepEqual(completeness, { comparison: "compared", damaged: 0, missing: 0, notCopied: 1 });

      await publish(3);
      await assert.rejects(record(3), refused);
      assert.deepEqual(await stored(), [{ head: 1, events: 1 }], sink);
      for (const ordinal of [2, 3]) assert.equal(await record(ordinal), ordinal);
      assert.deepEqual((await wholeEvents<unknown>(look())).map(({ ordinal }) => ordinal), [1, 2, 3], sink);
    }
  });

  test("failed sink insertions roll back both exact ordinals and heads", async () => {
    const harness = await createHarness(runtime);
    try {
      const item = workItem(1);
      await harness.publishWork(item);
      await runtime.query({
        text: `
          CREATE OR REPLACE FUNCTION bpmn_platform.reject_audit_work_insert()
          RETURNS trigger LANGUAGE plpgsql AS $$
          BEGIN
            RAISE EXCEPTION 'injected audit sink failure';
          END
          $$
        `,
      });
      await runtime.query({
        text: `
          CREATE TRIGGER reject_audit_work_insert
          BEFORE INSERT ON bpmn_platform.audit_work_events
          FOR EACH ROW EXECUTE FUNCTION bpmn_platform.reject_audit_work_insert()
        `,
      });
      await assert.rejects(harness.work.record(item), /injected audit sink failure/u);
      await runtime.query({
        text: "DROP TRIGGER reject_audit_work_insert ON bpmn_platform.audit_work_events",
      });
      const status = await runtime.query<Readonly<Record<string, unknown>> & Readonly<{
        head: string;
        count: string;
      }>>({
        text: `
          SELECT head::text AS head,
            (SELECT COUNT(*) FROM bpmn_platform.audit_work_events)::text AS count
          FROM bpmn_platform.audit_work_sink_head
        `,
      });
      assert.deepEqual(status.rows, [{ head: "0", count: "0" }]);
      assert.equal(await harness.work.record(item), 1);
      const incident = incidentItem(1);
      await harness.publishIncident(incident);
      await runtime.query({
        text: `
          CREATE OR REPLACE FUNCTION bpmn_platform.reject_audit_incident_insert()
          RETURNS trigger LANGUAGE plpgsql AS $$
          BEGIN
            RAISE EXCEPTION 'injected incident audit sink failure';
          END
          $$
        `,
      });
      await runtime.query({
        text: `
          CREATE TRIGGER reject_audit_incident_insert
          BEFORE INSERT ON bpmn_platform.audit_incident_events
          FOR EACH ROW EXECUTE FUNCTION bpmn_platform.reject_audit_incident_insert()
        `,
      });
      await assert.rejects(
        harness.incident.record(incident),
        /injected incident audit sink failure/u,
      );
      await runtime.query({
        text: "DROP TRIGGER reject_audit_incident_insert ON bpmn_platform.audit_incident_events",
      });
      const incidentStatus = await runtime.query<Readonly<Record<string, unknown>> & Readonly<{
        head: string;
        count: string;
      }>>({
        text: `
          SELECT head::text AS head,
            (SELECT COUNT(*) FROM bpmn_platform.audit_incident_events)::text AS count
          FROM bpmn_platform.audit_incident_sink_head
        `,
      });
      assert.deepEqual(incidentStatus.rows, [{ head: "0", count: "0" }]);
      assert.equal(await harness.incident.record(incident), 1);
    } finally {
      await runtime.query({
        text: "DROP TRIGGER IF EXISTS reject_audit_work_insert ON bpmn_platform.audit_work_events",
      });
      await runtime.query({
        text: "DROP TRIGGER IF EXISTS reject_audit_incident_insert ON bpmn_platform.audit_incident_events",
      });
      await harness.dispose();
    }
  });

  test("each PostgreSQL audit read takes few statements and adapters leave runtime open", async () => {
    const harness = await createHarness(runtime);
    try {
      const work = workItem(1);
      const incident = incidentItem(1);
      await harness.publishWork(work);
      await harness.publishIncident(incident);
      await harness.work.record(work);
      await harness.incident.record(incident);
      let queries = 0;
      const counting = {
        query: async <Row extends Readonly<Record<string, unknown>>>(query: Readonly<{
          text: string;
          values?: readonly unknown[];
        }>) => {
          queries += 1;
          return await runtime.query<Row>(query);
        },
        transaction: async <Result>(run: (session: PostgresqlSession) => Promise<Result>) =>
          await runtime.transaction(run),
      };
      const workRepository = new PostgresqlAuditRepository(counting);
      const incidentRepository = new PostgresqlIncidentAuditRepository(counting);
      queries = 0;
      await wholeEvents(workRepository.search({ actorId: "actor", limit: 10 }));
      assert.equal(queries, 6);
      queries = 0;
      await workRepository.snapshotHostingProcessInstance("host", {
        maxEvents: 10,
        maxStoredBytes: 10_000,
      });
      assert.equal(queries, 7);
      queries = 0;
      await wholeEvents(incidentRepository.search({ limit: 10 }));
      assert.equal(queries, 5);
      queries = 0;
      await incidentRepository.snapshotHostingProcessInstance("host", {
        maxEvents: 10,
        maxStoredBytes: 10_000,
      });
      assert.equal(queries, 7);
      assert.deepEqual((await runtime.query({ text: "SELECT 1 AS alive" })).rows, [{ alive: 1 }]);
    } finally {
      await harness.dispose();
    }
  });

  test("an entry whose column contradicts its event is marked, which the filter would hide", async () => {
    const { incidentId } = incidentItem(1).event;
    const another = Buffer.from("another");
    const incidentFilters = [
      ["actor_id", another, { actorId: "operator" }],
      ["hosting_process_instance_id", another, { hostingProcessInstanceId: "host" }],
      ["incident_process_instance_id", another, { incidentId }],
      ["incident_element_id", another, { incidentId }],
      ["incident_activation", 7, { incidentId }],
      ["incident_generation", 7, { incidentId }],
      ["action_kind", "cancelIncidentProcess", { actionKind: "retryIncident" }],
    ] as const;
    const workFilters = [
      ["actor_id", another, {}],
      ["hosting_process_instance_id", another, { hostingProcessInstanceId: "host" }],
      ["task_process_instance_id", another, { taskProcessInstanceId: "task-1" }],
      ["action_kind", "release", { actionKind: "claim" }],
    ] as const;
    const pages = [{ limit: 10 }, { afterOrdinal: 1, limit: 10 }];
    const damaged = async (
      table: string,
      column: string,
      value: Buffer | number | string,
      others: readonly number[],
      reads: (harness: AuditRepositoryHarness) => readonly (() => Promise<HistoryReading<unknown>>)[],
    ): Promise<void> => {
      const harness = await createHarness(runtime);
      try {
        for (const ordinal of [1, 2]) {
          await harness.publishWork(workItem(ordinal));
          await harness.work.record(workItem(ordinal));
          await harness.publishIncident(incidentItem(ordinal));
          await harness.incident.record(incidentItem(ordinal));
        }
        for (const read of reads(harness)) await wholeEvents(read());
        await runtime.query({ text: `UPDATE bpmn_platform.${table} SET ${column} = $1 WHERE ordinal = 1`, values: [value] });
        const whole = others.map((ordinal) => [ordinal, "whole"]);
        const shown = await Promise.all(reads(harness).map(async (read) => await read()));
        assert.deepEqual(shown.map(({ entries }) => entries.map(({ ordinal, kind }) => [ordinal, kind])), [[[1, "oneRecord"], ...whole], whole], `${table}.${column}`);
        for (const { completeness } of shown) assert.deepEqual(completeness, { comparison: "compared", damaged: 1, missing: 0, notCopied: 0 });
      } finally {
        await harness.dispose();
      }
    };
    for (const [column, value, filter] of incidentFilters) {
      // Each event is about an incident of its own.
      await damaged("audit_incident_events", column, value, "incidentId" in filter ? [] : [2], ({ incident }) => [
        ...pages.map((page) => () => incident.search({ ...filter, ...page })),
      ]);
    }
    for (const [column, value, filter] of workFilters) {
      // As is each about a task of its own.
      await damaged("audit_work_events", column, value, "taskProcessInstanceId" in filter ? [] : [2], ({ work }) => [
        ...pages.map((page) => () => work.search({ actorId: "actor", ...filter, ...page })),
      ]);
    }
  });
}
