import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { after, before, test } from "node:test";

import {
  AuditStoredValueError,
  AuditStreamUnavailableError,
  IncidentAuditStoredValueError,
  IncidentAuditStreamUnavailableError,
  PostgresqlAuditRepository,
  PostgresqlIncidentAuditRepository,
} from "@bpmn-lean/platform-audit";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

import {
  incidentItem,
  registerAuditRepositoryContract,
  workItem,
} from "../support/audit-repository-contract.ts";
import type {
  AuditRepositoryHarness,
} from "../support/audit-repository-contract.ts";
import { createHarness, createTestRuntime, migrateAuditDatabase } from "../support/postgresql-audit-harness.ts";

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
      assert.deepEqual(await harness.incident.search({ limit: 10 }), items);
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
      work.search({ actorId: "actor", limit: 10 }).then((items) => items.map(({ event }) => event.eventId)),
      work.snapshotHostingProcessInstance("host", limits).then(({ events }) => events.map(({ eventId }) => eventId)),
      incident.search({ limit: 10 }).then((items) => items.map(({ event }) => event.eventId)),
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

  test("a look is unavailable while the delivery keeps failing, and complete after it", async () => {
    const harness = await createHarness(runtime, { limitMs: 200, intervalMs: 50 });
    await harness.publishWork(workItem(1));
    await harness.publishIncident(incidentItem(1));
    await assert.rejects(harness.work.search({ actorId: "actor", limit: 10 }), AuditStreamUnavailableError);
    await assert.rejects(harness.incident.search({ limit: 10 }), IncidentAuditStreamUnavailableError);
    await harness.work.record(workItem(1));
    await harness.incident.record(incidentItem(1));
    assert.equal((await harness.work.search({ actorId: "actor", limit: 10 })).length, 1);
    assert.equal((await harness.incident.search({ limit: 10 })).length, 1);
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
      await assert.rejects(
        harness.work.search({ actorId: "actor", limit: 10 }),
        /unavailable/u,
      );
      await assert.rejects(harness.incident.search({ limit: 10 }), /unavailable/u);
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
      if (results[1]?.status === "rejected") {
        await assert.rejects(
          harness.work.search({ actorId: "actor", limit: 10 }),
          /unavailable/u,
        );
        assert.equal(await harness.work.record(second), 2);
      }
      assert.deepEqual(
        (await harness.work.search({ actorId: "actor", limit: 10 })).map(({ ordinal }) => ordinal),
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
      if (incidentResults[1]?.status === "rejected") {
        await assert.rejects(harness.incident.search({ limit: 10 }), /unavailable/u);
        assert.equal(await harness.incident.record(secondIncident), 2);
      }
      assert.deepEqual(
        (await harness.incident.search({ limit: 10 })).map(({ ordinal }) => ordinal),
        [1, 2],
      );
    } finally {
      await harness.dispose();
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

  test("each PostgreSQL audit read is one statement and adapters leave runtime open", async () => {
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
      await workRepository.search({ actorId: "actor", limit: 10 });
      assert.equal(queries, 1);
      queries = 0;
      await workRepository.snapshotHostingProcessInstance("host", {
        maxEvents: 10,
        maxStoredBytes: 10_000,
      });
      assert.equal(queries, 1);
      queries = 0;
      await incidentRepository.search({ limit: 10 });
      assert.equal(queries, 1);
      queries = 0;
      await incidentRepository.snapshotHostingProcessInstance("host", {
        maxEvents: 10,
        maxStoredBytes: 10_000,
      });
      assert.equal(queries, 1);
      assert.deepEqual((await runtime.query({ text: "SELECT 1 AS alive" })).rows, [{ alive: 1 }]);
    } finally {
      await harness.dispose();
    }
  });

  test("a filter column that contradicts its event is reported before the filter can hide the row", async () => {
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
    const limits = { maxEvents: 10, maxStoredBytes: 100_000 };
    const damaged = async (
      table: string,
      column: string,
      value: Buffer | number | string,
      error: typeof AuditStoredValueError | typeof IncidentAuditStoredValueError,
      reads: (harness: AuditRepositoryHarness) => readonly (() => Promise<unknown>)[],
    ): Promise<void> => {
      const harness = await createHarness(runtime);
      try {
        for (const ordinal of [1, 2]) {
          await harness.publishWork(workItem(ordinal));
          await harness.work.record(workItem(ordinal));
          await harness.publishIncident(incidentItem(ordinal));
          await harness.incident.record(incidentItem(ordinal));
        }
        for (const read of reads(harness)) await read();
        await runtime.query({ text: `UPDATE bpmn_platform.${table} SET ${column} = $1 WHERE ordinal = 1`, values: [value] });
        for (const [index, read] of reads(harness).entries()) await assert.rejects(read(), error, `${table}.${column}, read ${index}`);
      } finally {
        await harness.dispose();
      }
    };
    for (const [column, value, filter] of incidentFilters) {
      await damaged("audit_incident_events", column, value, IncidentAuditStoredValueError, ({ incident }) => [
        ...pages.map((page) => () => incident.search({ ...filter, ...page })),
        () => incident.snapshotHostingProcessInstance("host", limits),
      ]);
    }
    for (const [column, value, filter] of workFilters) {
      await damaged("audit_work_events", column, value, AuditStoredValueError, ({ work }) => [
        ...pages.map((page) => () => work.search({ actorId: "actor", ...filter, ...page })),
        () => work.snapshotHostingProcessInstance("host", limits),
      ]);
    }
  });

  test("privileged source, sink, canonical, and redundant corruption fails reads", async () => {
    const harness = await createHarness(runtime);
    try {
      const work = workItem(1);
      const incident = incidentItem(1);
      await harness.publishWork(work);
      await harness.publishIncident(incident);
      await harness.work.record(work);
      await harness.incident.record(incident);
      await runtime.query({
        text: "UPDATE bpmn_platform.audit_work_events SET actor_id = decode('636f7272757074', 'hex') WHERE ordinal = 1",
      });
      await runtime.query({
        text: "UPDATE bpmn_platform.operate_incident_action_audit_outbox SET event_json = ' ' || event_json WHERE ordinal = 1",
      });
      await assert.rejects(
        harness.work.search({ actorId: "corrupt", limit: 10 }),
        /stored audit|unavailable/u,
      );
      await assert.rejects(harness.incident.search({ limit: 10 }), /unavailable/u);
      await runtime.query({
        text: "UPDATE bpmn_platform.operate_incident_action_audit_outbox SET event_json = $1 WHERE ordinal = 1",
        values: [JSON.stringify(incident.event)],
      });
      await runtime.query({
        text: "UPDATE bpmn_platform.audit_incident_events SET event_json = ' ' || event_json WHERE ordinal = 1",
      });
      await assert.rejects(harness.incident.search({ limit: 10 }), /unavailable/u);
      await runtime.query({ text: "DELETE FROM bpmn_platform.audit_work_events WHERE ordinal = 1" });
      await assert.rejects(
        harness.work.snapshotHostingProcessInstance("host", {
          maxEvents: 10,
          maxStoredBytes: 10_000,
        }),
        /unavailable/u,
      );
    } finally {
      await harness.dispose();
    }
  });
}
