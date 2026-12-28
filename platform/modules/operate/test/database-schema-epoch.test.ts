import assert from "node:assert/strict";
import { mkdtemp, readFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

import {
  OperateSchemaResetRequiredError,
  SqliteIncidentActionRepository,
  SqliteProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";

import { heldStepBinding, incidentAudit, incidentBinding } from "./support/incident-action-repository-contract.ts";
import { processPublication } from "./support/process-instance-repository-contract.ts";

test("sets an independent epoch on a fresh Process-instance database", async () => {
  await withDatabaseFile(async (databaseFile) => {
    const repository = new SqliteProcessInstanceRepository(databaseFile);
    repository.close();

    const database = new DatabaseSync(databaseFile, { readOnly: true });
    try {
      assert.equal(database.prepare("PRAGMA user_version").get()?.user_version, 7);
      assert.deepEqual(
        database.prepare(`
          SELECT name FROM sqlite_schema
          WHERE type = 'table' AND name NOT LIKE 'sqlite_%'
          ORDER BY name
        `).all().map((row) => ({ name: row.name })),
        [
          { name: "execution_publication_batches" },
          { name: "execution_publication_records" },
          { name: "execution_publications" },
          { name: "flow_node_occurrence_batches" },
          { name: "flow_node_occurrence_publications" },
          { name: "flow_node_occurrences" },
          { name: "incident_action_audit_outbox" },
          { name: "incident_actions" },
          { name: "process_instances" },
        ],
      );
    } finally {
      database.close();
    }
  });
});

test("rejects prior, unknown, and corrupt schemas before reading rows", async () => {
  for (const initialize of [
    (database: DatabaseSync) => database.exec(`
      PRAGMA user_version = 1;
      CREATE TABLE process_instances (legacy TEXT) STRICT;
    `),
    (database: DatabaseSync) => database.exec(`
      PRAGMA user_version = 1;
      CREATE TABLE unknown_records (value TEXT) STRICT;
    `),
    (database: DatabaseSync) => database.exec(`
      PRAGMA user_version = 1;
      CREATE TABLE process_instances (
        ordinal INTEGER PRIMARY KEY,
        process_instance_id TEXT NOT NULL
      ) STRICT;
    `),
    (database: DatabaseSync) => database.exec(`
      PRAGMA user_version = 1;
      CREATE TABLE process_instances (
        ordinal INTEGER PRIMARY KEY,
        process_instance_id TEXT NOT NULL,
        process_id TEXT NOT NULL,
        definition_version INTEGER NOT NULL,
        source_sha256 TEXT NOT NULL,
        public_identity_json TEXT NOT NULL
      ) STRICT;
      CREATE UNIQUE INDEX process_instances_unique_identity
        ON process_instances (process_instance_id);
      CREATE INDEX process_instances_process_id_ordinal
        ON process_instances (process_id, ordinal DESC);
      CREATE INDEX process_instances_version_ordinal
        ON process_instances (definition_version, ordinal DESC);
      CREATE INDEX process_instances_source_sha256_ordinal
        ON process_instances (source_sha256, ordinal DESC);
    `),
  ]) {
    await withDatabaseFile(async (databaseFile) => {
      const database = new DatabaseSync(databaseFile);
      initialize(database);
      database.close();

      assert.throws(
        () => new SqliteProcessInstanceRepository(databaseFile),
        (error: unknown) =>
          error instanceof OperateSchemaResetRequiredError,
      );
    });
  }
});

test("refuses a store of each earlier epoch as it is, although its tables look alike", async () => {
  for (const epoch of [4, 5]) {
    await withDatabaseFile(async (databaseFile) => {
      new SqliteProcessInstanceRepository(databaseFile).close();
      const earlier = new DatabaseSync(databaseFile);
      earlier.exec(`PRAGMA user_version = ${epoch}`);
      earlier.close();
      const before = await readFile(databaseFile);
      assert.throws(() => new SqliteProcessInstanceRepository(databaseFile), OperateSchemaResetRequiredError);
      assert.ok(before.equals(await readFile(databaseFile)), `epoch ${epoch} is left byte for byte`);
    });
  }
});

test("opens a store whose actions all name an incident, keeps each of them, and takes a release", async () => {
  await withDatabaseFile(async (databaseFile) => {
    const processes = new SqliteProcessInstanceRepository(databaseFile);
    await processes.recordConfirmed(processPublication("incident-instance", "Incident_Process"));
    const earlier = [incidentBinding("first"), incidentBinding("second", "operator-b", 2)];
    const writer = new SqliteIncidentActionRepository(databaseFile);
    for (const binding of earlier) await writer.reserve(binding, incidentAudit(binding, "reserved"));
    await writer.beginSubmission("second", earlier[1]!);
    writer.close();
    processes.close();
    narrowActions(databaseFile);

    const repository = new SqliteIncidentActionRepository(databaseFile);
    try {
      assert.deepEqual(await repository.get("first"), { binding: earlier[0], state: "reserved", result: null });
      assert.deepEqual(await repository.get("second"), { binding: earlier[1], state: "submitting", result: null });
      assert.deepEqual((await repository.listUndeliveredAuditEvents()).map(({ ordinal, event }) => [ordinal, event.actionId]), [[1, "first"], [2, "second"]]);
      const release = heldStepBinding("release");
      assert.equal((await repository.reserve(release, incidentAudit(release, "reserved"))).kind, "reserved");
    } finally {
      repository.close();
    }
    new SqliteProcessInstanceRepository(databaseFile).close();
    const database = new DatabaseSync(databaseFile, { readOnly: true });
    try {
      assert.equal(database.prepare("PRAGMA user_version").get()?.user_version, 7);
    } finally {
      database.close();
    }
  });
});

test("leaves a store of the earlier epoch with another shape as it is", async () => {
  await withDatabaseFile(async (databaseFile) => {
    new SqliteProcessInstanceRepository(databaseFile).close();
    const database = new DatabaseSync(databaseFile);
    database.exec("PRAGMA user_version = 6");
    database.close();
    const before = await readFile(databaseFile);
    assert.throws(() => new SqliteProcessInstanceRepository(databaseFile), OperateSchemaResetRequiredError);
    assert.ok(before.equals(await readFile(databaseFile)));
  });
});

/** Gives the store the action table of epoch 6, with the actions it holds. */
function narrowActions(databaseFile: string): void {
  const columns = `action_id, actor_id, hosting_process_instance_id, incident_process_instance_id, incident_element_id,
    incident_activation, incident_generation, action_kind, binding_json, state, result_json`;
  const database = new DatabaseSync(databaseFile);
  try {
    database.exec(`
      ALTER TABLE incident_actions RENAME TO later_incident_actions;
      CREATE TABLE incident_actions (
        action_id TEXT PRIMARY KEY NOT NULL,
        actor_id TEXT NOT NULL,
        hosting_process_instance_id TEXT NOT NULL,
        incident_process_instance_id TEXT NOT NULL,
        incident_element_id TEXT NOT NULL,
        incident_activation INTEGER NOT NULL CHECK (incident_activation > 0),
        incident_generation INTEGER NOT NULL CHECK (
          incident_generation > 0 AND incident_generation <= 9007199254740991
        ),
        action_kind TEXT NOT NULL CHECK (action_kind IN ('retryIncident','cancelIncidentProcess')),
        binding_json TEXT NOT NULL CHECK (length(binding_json) > 0),
        state TEXT NOT NULL CHECK (state IN ('reserved','submitting','committed','rejected','indeterminate','outcomeUnknown')),
        result_json TEXT
      ) STRICT;
      INSERT INTO incident_actions (${columns}) SELECT ${columns} FROM later_incident_actions;
      DROP TABLE later_incident_actions;
      PRAGMA user_version = 6;
    `);
  } finally {
    database.close();
  }
}

async function withDatabaseFile(
  run: (databaseFile: string) => Promise<void>,
): Promise<void> {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-operate-schema-"));
  try {
    await run(join(root, "process-instances.sqlite"));
  } finally {
    await rm(root, { recursive: true, force: true });
  }
}
