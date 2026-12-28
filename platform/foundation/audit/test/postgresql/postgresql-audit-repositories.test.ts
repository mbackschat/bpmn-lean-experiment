import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { after, before, test } from "node:test";
import { fileURLToPath } from "node:url";

import {
  AuditStoredValueError,
  IncidentAuditStoredValueError,
  PostgresqlAuditRepository,
  PostgresqlIncidentAuditRepository,
} from "@bpmn-lean/platform-audit";
import type { StoredIncidentAuditEvent } from "@bpmn-lean/platform-audit";
import { incidentAuditSubjectColumns } from "@bpmn-lean/platform-contracts";
import {
  createPostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";
import type {
  PostgresqlRuntime,
  PostgresqlSession,
} from "@bpmn-lean/platform-postgresql-runtime";
import {
  runPostgresqlMigrations,
} from "@bpmn-lean/platform-postgresql-runtime/migrations";

import {
  incidentItem,
  registerAuditRepositoryContract,
  workItem,
} from "../support/audit-repository-contract.ts";
import type {
  AuditRepositoryHarness,
} from "../support/audit-repository-contract.ts";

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
    await runPostgresqlMigrations({
      connectionString: baseUrl,
      migrationDirectories: [
        fileURLToPath(new URL("../../../artifact-store/migrations", import.meta.url)),
        fileURLToPath(new URL("../../../../modules/definitions/migrations", import.meta.url)),
        fileURLToPath(new URL("../../../../modules/operate/migrations", import.meta.url)),
        fileURLToPath(new URL("../../../../modules/work/migrations", import.meta.url)),
        fileURLToPath(new URL("../../migrations", import.meta.url)),
        fileURLToPath(new URL("../../../recovery-runtime/migrations", import.meta.url)),
      ],
    });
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

  test("reads fail closed while either exact source stream is ahead", async () => {
    const harness = await createHarness(runtime);
    try {
      const work = workItem(1);
      const incident = incidentItem(1);
      await harness.publishWork(work);
      await harness.publishIncident(incident);
      await assert.rejects(
        harness.work.search({ actorId: "actor", limit: 10 }),
        /unavailable/u,
      );
      await assert.rejects(harness.incident.search({ limit: 10 }), /unavailable/u);
      await harness.work.record(work);
      await harness.incident.record(incident);
      assert.equal((await harness.work.search({ actorId: "actor", limit: 10 })).length, 1);
      assert.equal((await harness.incident.search({ limit: 10 })).length, 1);
    } finally {
      await harness.dispose();
    }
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

function createTestRuntime(connectionString: string): PostgresqlRuntime {
  return createPostgresqlRuntime({
    connectionString,
    applicationName: "bpmn-platform-audit-test",
    maxConnections: 24,
    connectionTimeoutMs: 2_000,
    idleTimeoutMs: 2_000,
    queryTimeoutMs: 4_000,
    statementTimeoutMs: 4_000,
    lockTimeoutMs: 2_000,
    idleInTransactionSessionTimeoutMs: 4_000,
  });
}

async function createHarness(runtime: PostgresqlRuntime): Promise<AuditRepositoryHarness> {
  await resetDatabase(runtime);
  return {
    work: new PostgresqlAuditRepository(runtime),
    incident: new PostgresqlIncidentAuditRepository(runtime),
    publishWork: async (item) => await publishWork(runtime, item),
    publishIncident: async (item) => await publishIncident(runtime, item),
    dispose: async () => undefined,
  };
}

async function publishWork(
  runtime: PostgresqlRuntime,
  item: ReturnType<typeof workItem>,
): Promise<void> {
  await runtime.transaction(async (session) => {
    await requireAndAdvanceSourceHead(
      session,
      "work_audit_source_head",
      item.ordinal,
      async () => {
        await session.query({
          text: `
            INSERT INTO bpmn_platform.work_audit_outbox (
              ordinal, event_id, action_id, action_outcome, event_json, delivered
            ) VALUES ($1, $2, $3, $4, $5, false)
          `,
          values: [
            item.ordinal,
            Buffer.from(item.event.eventId),
            Buffer.from(item.event.action.actionId),
            item.event.action.outcome,
            JSON.stringify(item.event),
          ],
        });
      },
    );
  });
}

async function publishIncident(
  runtime: PostgresqlRuntime,
  item: StoredIncidentAuditEvent,
): Promise<void> {
  await runtime.transaction(async (session) => {
    const event = item.event;
    const subject = incidentAuditSubjectColumns(event);
    const bytes = (value: string | null) => value === null ? null : Buffer.from(value);
    const control = await session.query({
      text: `
        SELECT population_head
        FROM bpmn_platform.operate_incident_snapshot_control
        WHERE singleton = true
        FOR UPDATE
      `,
    });
    const populationHead = Number(control.rows[0]?.population_head);
    assert.equal(Number.isSafeInteger(populationHead) && populationHead >= 0, true);
    const nextPopulationOrdinal = populationHead + 1;
    const inserted = await session.query({
      text: `
        INSERT INTO bpmn_platform.operate_process_instances (
          process_instance_id, process_id, definition_version, source_sha256,
          public_identity_json, process_locator, observation, population_ordinal
        ) VALUES ($1, $2, 1, $3, $4, $5, 'active', $6)
        ON CONFLICT (process_instance_id) DO NOTHING
        RETURNING population_ordinal
      `,
      values: [
        Buffer.from(event.hostingProcessInstanceId),
        Buffer.from("process"),
        "a".repeat(64),
        JSON.stringify({ processInstanceId: event.hostingProcessInstanceId }),
        Buffer.from(`locator:${event.hostingProcessInstanceId}`),
        nextPopulationOrdinal,
      ],
    });
    if (inserted.rowCount === 1) {
      const changed = await session.query({
        text: `
          UPDATE bpmn_platform.operate_incident_snapshot_control
          SET population_head = $1
          WHERE singleton = true AND population_head = $2
        `,
        values: [nextPopulationOrdinal, populationHead],
      });
      assert.equal(changed.rowCount, 1);
    }
    await session.query({
      text: `
        INSERT INTO bpmn_platform.operate_incident_actions (
          action_id, actor_id, hosting_process_instance_id,
          incident_process_instance_id, incident_element_id,
          incident_activation, incident_generation, held_step_life, held_step_number, action_kind,
          binding_json, state, result_json
        ) VALUES ($1, $2, $3, $4, $5, $6, $7, $8, $9, $10, '{}', 'reserved', NULL)
      `,
      values: [
        Buffer.from(event.actionId),
        Buffer.from(event.actorId),
        Buffer.from(event.hostingProcessInstanceId),
        bytes(subject.incident_process_instance_id),
        bytes(subject.incident_element_id),
        subject.incident_activation,
        subject.incident_generation,
        bytes(subject.held_step_life),
        subject.held_step_number,
        event.actionKind,
      ],
    });
    await requireAndAdvanceSourceHead(
      session,
      "operate_incident_action_audit_source_head",
      item.ordinal,
      async () => {
        await session.query({
          text: `
            INSERT INTO bpmn_platform.operate_incident_action_audit_outbox (
              ordinal, event_id, action_id, action_outcome, event_json, delivered
            ) VALUES ($1, $2, $3, $4, $5, false)
          `,
          values: [
            item.ordinal,
            Buffer.from(event.eventId),
            Buffer.from(event.actionId),
            event.outcome,
            JSON.stringify(event),
          ],
        });
      },
    );
  });
}

async function requireAndAdvanceSourceHead(
  session: PostgresqlSession,
  table: string,
  ordinal: number,
  insert: () => Promise<void>,
): Promise<void> {
  const head = await session.query<Readonly<Record<string, unknown>> & Readonly<{ head: string }>>({
    text: `SELECT head::text AS head FROM bpmn_platform.${table} WHERE singleton = true FOR UPDATE`,
  });
  assert.equal(Number(head.rows[0]?.head) + 1, ordinal);
  await insert();
  const advanced = await session.query({
    text: `UPDATE bpmn_platform.${table} SET head = $1 WHERE singleton = true AND head = $2`,
    values: [ordinal, ordinal - 1],
  });
  assert.equal(advanced.rowCount, 1);
}

async function resetDatabase(runtime: PostgresqlRuntime): Promise<void> {
  await runtime.query({
    text: `
      TRUNCATE
        bpmn_platform.audit_work_events,
        bpmn_platform.audit_incident_events,
        bpmn_platform.work_audit_outbox,
        bpmn_platform.operate_incident_action_audit_outbox,
        bpmn_platform.operate_incident_actions,
        bpmn_platform.operate_process_instances
      CASCADE
    `,
  });
  await runtime.query({
    text: `
      UPDATE bpmn_platform.audit_work_sink_head SET head = 0 WHERE singleton = true;
      UPDATE bpmn_platform.audit_incident_sink_head SET head = 0 WHERE singleton = true;
      UPDATE bpmn_platform.work_audit_source_head SET head = 0 WHERE singleton = true;
      UPDATE bpmn_platform.operate_incident_action_audit_source_head SET head = 0 WHERE singleton = true
    `,
  });
}
