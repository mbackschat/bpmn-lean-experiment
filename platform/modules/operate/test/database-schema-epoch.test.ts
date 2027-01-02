import assert from "node:assert/strict";
import { mkdtemp, readFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

import {
  OperateSchemaResetRequiredError,
  SqliteEnginePopulationRepository,
  SqliteInstanceSearchRepository,
  SqliteIncidentActionRepository,
  SqliteProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";

import { cancellationBinding, heldStepBinding, incidentAudit, incidentBinding } from "./support/incident-action-repository-contract.ts";
import { processPublication } from "./support/process-instance-repository-contract.ts";

test("sets an independent epoch on a fresh Process-instance database", async () => {
  await withDatabaseFile(async (databaseFile) => {
    const repository = new SqliteProcessInstanceRepository(databaseFile);
    repository.close();

    const database = new DatabaseSync(databaseFile, { readOnly: true });
    try {
      assert.equal(database.prepare("PRAGMA user_version").get()?.user_version, 18);
      assert.deepEqual(
        database.prepare(`
          SELECT name FROM sqlite_schema
          WHERE type = 'table' AND name NOT LIKE 'sqlite_%'
          ORDER BY name
        `).all().map((row) => ({ name: row.name })),
        [
          { name: "business_keys" },
          { name: "engine_population" },
          { name: "engine_readings" },
          { name: "execution_history_gaps" },
          { name: "execution_publication_batches" },
          { name: "execution_publication_records" },
          { name: "execution_publications" },
          { name: "flow_node_occurrence_batches" },
          { name: "flow_node_occurrence_publications" },
          { name: "flow_node_occurrences" },
          { name: "incident_action_audit_outbox" },
          { name: "incident_actions" },
          { name: "instance_releases" },
          { name: "instance_search" },
          { name: "noticed_stops" },
          { name: "process_instances" },
          { name: "released_instances" },
          { name: "sent_commands" },
          { name: "short_instance_search" },
          { name: "step_contributions" },
          { name: "step_population_totals" },
          { name: "step_totals" },
          { name: "taken_up_instances" },
          { name: "unrecorded_deployments" },
          { name: "unrecorded_instances" },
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

test("opens a store of each epoch with narrower actions, keeps each of them, and takes the actions it did not know", async () => {
  for (const epoch of [6, 7] as const) await withDatabaseFile(async (databaseFile) => {
    const processes = new SqliteProcessInstanceRepository(databaseFile);
    await processes.recordConfirmed(processPublication("incident-instance", "Incident_Process"));
    const release = heldStepBinding("release");
    const earlier = [incidentBinding("first"), incidentBinding("second", "operator-b", 2), ...epoch === 7 ? [release] : []];
    const writer = new SqliteIncidentActionRepository(databaseFile);
    for (const binding of earlier) await writer.reserve(binding, incidentAudit(binding, "reserved"));
    await writer.beginSubmission("second", earlier[1]!);
    writer.close();
    processes.close();
    narrowActions(databaseFile, epoch);

    const repository = new SqliteIncidentActionRepository(databaseFile);
    try {
      for (const binding of earlier) {
        assert.deepEqual(await repository.get(binding.actionId), { binding, state: binding.actionId === "second" ? "submitting" : "reserved", result: null });
      }
      assert.deepEqual((await repository.listUndeliveredAuditEvents()).map(({ ordinal, event }) => [ordinal, event.actionId]),
        earlier.map(({ actionId }, index) => [index + 1, actionId]));
      for (const binding of [...epoch === 6 ? [release] : [], cancellationBinding("cancel")]) {
        assert.equal((await repository.reserve(binding, incidentAudit(binding, "reserved"))).kind, "reserved");
        assert.deepEqual((await repository.get(binding.actionId))?.binding, binding);
      }
    } finally {
      repository.close();
    }
    new SqliteProcessInstanceRepository(databaseFile).close();
    const database = new DatabaseSync(databaseFile, { readOnly: true });
    try {
      assert.equal(database.prepare("PRAGMA user_version").get()?.user_version, 18);
    } finally {
      database.close();
    }
  });
});

test("leaves a store of the earlier epoch with another shape as it is", async () => {
  for (const epoch of [6, 7]) await withDatabaseFile(async (databaseFile) => {
    new SqliteProcessInstanceRepository(databaseFile).close();
    const database = new DatabaseSync(databaseFile);
    database.exec(`PRAGMA user_version = ${epoch}`);
    database.close();
    const before = await readFile(databaseFile);
    assert.throws(() => new SqliteProcessInstanceRepository(databaseFile), OperateSchemaResetRequiredError);
    assert.ok(before.equals(await readFile(databaseFile)));
  });
});

test("adds empty statistics to a store of the epoch before them, and leaves one that has a table more", async () => {
  await withDatabaseFile(async (databaseFile) => {
    const before = new SqliteProcessInstanceRepository(databaseFile);
    await before.recordConfirmed(processPublication("kept"));
    before.close();
    const change = (sql: string) => {
      const database = new DatabaseSync(databaseFile);
      database.exec(sql);
      database.close();
    };
    change(`${withoutGaps}; ${withoutStatistics}; PRAGMA user_version = 8`);
    const opened = new SqliteProcessInstanceRepository(databaseFile);
    assert.equal((await opened.getRegistration("kept"))?.locator, "locator:kept");
    opened.close();
    new SqliteProcessInstanceRepository(databaseFile).close();
    change("PRAGMA user_version = 8");
    assert.throws(() => new SqliteProcessInstanceRepository(databaseFile), OperateSchemaResetRequiredError);
  });
});

test("opens a store of the epoch before gaps with every row, and asks once more for steps it had taken for contradicted", async () => {
  await withDatabaseFile(async (databaseFile) => {
    const before = new SqliteProcessInstanceRepository(databaseFile);
    await before.recordConfirmed(processPublication("kept"));
    before.close();
    const database = new DatabaseSync(databaseFile);
    database.exec(`
      ${withoutGaps};
      DROP TABLE step_population_totals;
      CREATE TABLE step_population_totals (
        process_id TEXT NOT NULL,
        definition_version INTEGER NOT NULL CHECK (definition_version > 0),
        source_sha256 TEXT NOT NULL,
        instances INTEGER NOT NULL,
        stopped_by_engine INTEGER NOT NULL,
        ended_outside_engine INTEGER NOT NULL,
        stopped_unknown INTEGER NOT NULL,
        without_steps INTEGER NOT NULL,
        PRIMARY KEY (process_id, definition_version, source_sha256)
      ) STRICT;
      INSERT INTO step_population_totals VALUES ('P', 1, 's', 7, 1, 0, 0, 1);
      INSERT INTO flow_node_occurrence_publications VALUES ('a', 'i', 'gap', 2, 3), ('b', 'i', 'healthy', 4, 4);
      PRAGMA user_version = 9;
    `);
    database.close();
    new SqliteProcessInstanceRepository(databaseFile).close();
    const opened = new DatabaseSync(databaseFile);
    try {
      assert.equal(opened.prepare("PRAGMA user_version").get()?.user_version, 18);
      assert.deepEqual(Object.values(opened.prepare("SELECT * FROM step_population_totals").get()!), ["P", 1, "s", 7, 1, 0, 0, 1, 0, 0]);
      assert.deepEqual(opened.prepare("SELECT process_instance_id, status, head_revision FROM flow_node_occurrence_publications ORDER BY 1").all()
        .map((row) => Object.values(row)), [["a", "unavailable", 2], ["b", "healthy", 4]]);
    } finally {
      opened.close();
    }
  });
});

test("opens a store of the epoch that kept nothing of its engine with every row, and leaves one of another shape", async () => {
  await withDatabaseFile(async (databaseFile) => {
    const change = (sql: string) => {
      const database = new DatabaseSync(databaseFile);
      database.exec(sql);
      database.close();
    };
    const before = new SqliteProcessInstanceRepository(databaseFile);
    await before.recordConfirmed(processPublication("kept"));
    before.close();
    change("PRAGMA user_version = 10");
    assert.throws(() => new SqliteProcessInstanceRepository(databaseFile), OperateSchemaResetRequiredError, "it has the table already");
    change(`DROP TABLE engine_population; ${withoutSearch}`);
    const population = new SqliteEnginePopulationRepository(databaseFile, () => 1);
    assert.deepEqual(await population.read(), { revision: 0, known: null, nowEpochMs: 1 });
    population.close();
    const opened = new SqliteProcessInstanceRepository(databaseFile);
    assert.equal((await opened.getRegistration("kept"))?.locator, "locator:kept");
    opened.close();
  });
});

test("opens a store of the epoch without the search for instances with every row, and the search begins", async () => {
  await withDatabaseFile(async (databaseFile) => {
    const change = (sql: string) => {
      const database = new DatabaseSync(databaseFile);
      database.exec(sql);
      database.close();
    };
    const before = new SqliteProcessInstanceRepository(databaseFile);
    await before.recordConfirmed(processPublication("kept"));
    before.close();
    change("PRAGMA user_version = 11");
    assert.throws(() => new SqliteProcessInstanceRepository(databaseFile), OperateSchemaResetRequiredError, "it has the tables already");
    change(withoutSearch);
    const search = new SqliteInstanceSearchRepository(databaseFile, () => 1);
    assert.deepEqual(await search.read(), { revision: 0, state: null, shortRestsUntilEpochMs: 0, nowEpochMs: 1 });
    search.close();
    const opened = new SqliteProcessInstanceRepository(databaseFile);
    assert.equal((await opened.getRegistration("kept"))?.locator, "locator:kept");
    opened.close();
  });
});

test("opens a store of the epoch whose search only told what it found, with every row", async () => {
  await withDatabaseFile(async (databaseFile) => {
    const change = (sql: string) => {
      const database = new DatabaseSync(databaseFile);
      database.exec(sql);
      database.close();
    };
    const before = new SqliteProcessInstanceRepository(databaseFile);
    await before.recordConfirmed(processPublication("kept"));
    before.close();
    change("PRAGMA user_version = 12");
    assert.throws(() => new SqliteProcessInstanceRepository(databaseFile), OperateSchemaResetRequiredError, "it has the table already");
    change(`DROP TABLE taken_up_instances; ${withoutEngineStarts}`);
    const opened = new SqliteProcessInstanceRepository(databaseFile);
    await opened.takeUp(processPublication("found"), true, true);
    assert.deepEqual((await opened.search({ limit: 10 })).map(({ instance, takenUp }) => [instance.processInstanceId, takenUp]), [["found", true], ["kept", false]]);
    opened.close();
  });
});

test("opens a store of the epoch that took up callers' starts alone, with every row", async () => {
  await withDatabaseFile(async (databaseFile) => {
    const change = (sql: string) => {
      const database = new DatabaseSync(databaseFile);
      database.exec(sql);
      database.close();
    };
    const before = new SqliteProcessInstanceRepository(databaseFile);
    await before.takeUp(processPublication("found"), true, true);
    before.close();
    change("PRAGMA user_version = 13");
    assert.throws(() => new SqliteProcessInstanceRepository(databaseFile), OperateSchemaResetRequiredError, "it has the tables already");
    change(withoutEngineStarts);
    const search = new SqliteInstanceSearchRepository(databaseFile, () => 1);
    assert.deepEqual(await search.read(), { revision: 0, state: null, shortRestsUntilEpochMs: 0, nowEpochMs: 1 });
    search.close();
    const opened = new SqliteProcessInstanceRepository(databaseFile);
    assert.deepEqual((await opened.search({ limit: 10 })).map(({ instance, takenUp }) => [instance.processInstanceId, takenUp]), [["found", true]]);
    opened.close();
  });
});

test("opens a store of the epoch that released no instance with every row", async () => {
  await withDatabaseFile(async (databaseFile) => {
    const change = (sql: string) => {
      const database = new DatabaseSync(databaseFile);
      database.exec(sql);
      database.close();
    };
    new SqliteProcessInstanceRepository(databaseFile).close();
    change("PRAGMA user_version = 14");
    assert.throws(() => new SqliteProcessInstanceRepository(databaseFile), OperateSchemaResetRequiredError, "it has the tables already");
    change(`
      ${withoutReleases};
      INSERT INTO execution_publications VALUES ('a', 'i', 'endedOutside', 2, 3, NULL);
      INSERT INTO step_population_totals VALUES ('P', 1, 's', 7, 1, 0, 0, 1, 2);
    `);
    new SqliteProcessInstanceRepository(databaseFile).close();
    const opened = new DatabaseSync(databaseFile);
    try {
      assert.deepEqual(Object.values(opened.prepare("SELECT * FROM execution_publications").get()!), ["a", "i", "endedOutside", 2, 3, null]);
      assert.deepEqual(Object.values(opened.prepare("SELECT * FROM step_population_totals").get()!), ["P", 1, "s", 7, 1, 0, 0, 1, 2, 0]);
    } finally {
      opened.close();
    }
  });
});

test("opens a store of the epoch without business keys with every row, and keeps the keys from then on", async () => {
  await withDatabaseFile(async (databaseFile) => {
    const change = (sql: string) => {
      const database = new DatabaseSync(databaseFile);
      database.exec(sql);
      database.close();
    };
    const before = new SqliteProcessInstanceRepository(databaseFile);
    await before.recordConfirmed(processPublication("kept"));
    before.close();
    change("INSERT INTO step_population_totals VALUES ('P', 1, 's', 7, 1, 0, 0, 1, 2, 3); PRAGMA user_version = 15");
    assert.throws(() => new SqliteProcessInstanceRepository(databaseFile), OperateSchemaResetRequiredError, "it has the table already");
    change("DROP TABLE sent_commands; DROP TABLE noticed_stops; DROP TABLE business_keys");
    const opened = new SqliteProcessInstanceRepository(databaseFile);
    assert.equal((await opened.getRegistration("kept"))?.locator, "locator:kept");
    await opened.recordConfirmed({ ...processPublication("later"), businessKey: "4711" });
    assert.deepEqual((await opened.readBusinessKeys(["kept", "later"].map((id) => ({ hostingProcessInstanceId: id, processInstanceId: id })))).keys
      .map(({ processInstanceId, businessKey }) => [processInstanceId, businessKey]), [["later", "4711"]]);
    opened.close();
    const totals = new DatabaseSync(databaseFile);
    assert.deepEqual(Object.values(totals.prepare("SELECT * FROM step_population_totals").get()!), ["P", 1, "s", 7, 1, 0, 0, 1, 2, 3]);
    totals.close();
  });
});

test("opens a store of the epoch without the time of a stop, and counts the stops it holds as noticed then", async () => {
  await withDatabaseFile(async (databaseFile) => {
    const change = (sql: string) => {
      const database = new DatabaseSync(databaseFile);
      database.exec(sql);
      database.close();
    };
    new SqliteProcessInstanceRepository(databaseFile).close();
    change("PRAGMA user_version = 16");
    assert.throws(() => new SqliteProcessInstanceRepository(databaseFile), OperateSchemaResetRequiredError, "it has the table already");
    change(`
      DROP TABLE sent_commands; DROP TABLE noticed_stops;
      INSERT INTO execution_publications VALUES ('ended', 'i', 'endedOutside', 2, 3, NULL), ('stopped', 'i', 'healthy', 2, 2, '{"stopped":"stoppedByEngine"}'),
        ('running', 'i', 'healthy', 2, 2, '{}'), ('released', 'i', 'released', 2, 3, '{"stopped":"stoppedByEngine"}'), ('new', 'i', 'healthy', 0, NULL, NULL);
    `);
    const from = Date.now() - 1;
    new SqliteProcessInstanceRepository(databaseFile).close();
    const opened = new DatabaseSync(databaseFile);
    try {
      const stops = opened.prepare("SELECT * FROM noticed_stops ORDER BY 1").all();
      assert.deepEqual(stops.map(({ process_instance_id: id }) => id), ["ended", "stopped"]);
      for (const { noticed_at_epoch_ms: at } of stops) assert.ok(Number(at) >= from && Number(at) <= Date.now(), String(at));
    } finally {
      opened.close();
    }
  });
});

/** The action tables that the releases of epochs 6 and 7 wrote. */
const earlierActionTables = {
  6: `CREATE TABLE incident_actions (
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
  ) STRICT`,
  7: `CREATE TABLE incident_actions (
    action_id TEXT PRIMARY KEY NOT NULL,
    actor_id TEXT NOT NULL,
    hosting_process_instance_id TEXT NOT NULL,
    incident_process_instance_id TEXT NOT NULL,
    incident_element_id TEXT NOT NULL,
    incident_activation INTEGER NOT NULL CHECK (incident_activation > 0),
    incident_generation INTEGER CHECK (
      incident_generation > 0 AND incident_generation <= 9007199254740991
    ),
    held_step_life TEXT,
    held_step_number INTEGER CHECK (
      held_step_number > 0 AND held_step_number <= 9007199254740991
    ),
    action_kind TEXT NOT NULL CHECK (action_kind IN ('retryIncident','cancelIncidentProcess','releaseHeldStep')),
    binding_json TEXT NOT NULL CHECK (length(binding_json) > 0),
    state TEXT NOT NULL CHECK (state IN ('reserved','submitting','committed','rejected','indeterminate','outcomeUnknown')),
    result_json TEXT,
    CHECK (
      (incident_generation IS NULL) = (action_kind = 'releaseHeldStep')
      AND (held_step_life IS NULL) = (action_kind <> 'releaseHeldStep')
      AND (held_step_number IS NULL) = (action_kind <> 'releaseHeldStep')
    )
  ) STRICT`,
} as const;

/** Gives the store the action table of an earlier epoch, with the actions it holds. */
function narrowActions(databaseFile: string, epoch: keyof typeof earlierActionTables): void {
  const columns = `action_id, actor_id, hosting_process_instance_id, incident_process_instance_id, incident_element_id,
    incident_activation, incident_generation, action_kind, binding_json, state, result_json${epoch === 7 ? ", held_step_life, held_step_number" : ""}`;
  const database = new DatabaseSync(databaseFile);
  try {
    database.exec(`
      ALTER TABLE incident_actions RENAME TO later_incident_actions;
      ${earlierActionTables[epoch]};
      INSERT INTO incident_actions (${columns}) SELECT ${columns} FROM later_incident_actions;
      DROP TABLE later_incident_actions;
      PRAGMA user_version = ${epoch};
    `);
    database.exec(withoutGaps);
    database.exec(withoutStatistics);
  } finally {
    database.close();
  }
}

/** Takes the release of instances out. */
const withoutReleases = `
  DROP TABLE sent_commands; DROP TABLE noticed_stops;
  DROP TABLE business_keys;
  DROP TABLE engine_readings;
  DROP TABLE instance_releases;
  DROP TABLE released_instances;
  DROP TABLE execution_publications;
  CREATE TABLE execution_publications (
    process_instance_id TEXT PRIMARY KEY NOT NULL,
    identity_json TEXT NOT NULL CHECK (length(identity_json) > 0),
    status TEXT NOT NULL CHECK (status IN ('healthy','gap','unavailable','endedOutside')),
    head_revision INTEGER NOT NULL CHECK (
      head_revision >= 0 AND head_revision <= 9007199254740991
    ),
    producer_head_revision INTEGER CHECK (
      producer_head_revision >= head_revision
      AND producer_head_revision <= 9007199254740991
    ),
    current_json TEXT
  ) STRICT;
  DROP TABLE step_population_totals;
  CREATE TABLE step_population_totals (
    process_id TEXT NOT NULL,
    definition_version INTEGER NOT NULL CHECK (definition_version > 0),
    source_sha256 TEXT NOT NULL,
    instances INTEGER NOT NULL,
    stopped_by_engine INTEGER NOT NULL,
    ended_outside_engine INTEGER NOT NULL,
    stopped_unknown INTEGER NOT NULL,
    without_steps INTEGER NOT NULL, with_gap INTEGER NOT NULL DEFAULT 0,
    PRIMARY KEY (process_id, definition_version, source_sha256)
  ) STRICT`;

/** Takes the search for instances without a record out, and what it took up. */
const withoutEngineStarts = `DROP TABLE short_instance_search; DROP TABLE unrecorded_deployments; ${withoutReleases}`;
const withoutSearch = `DROP TABLE instance_search; DROP TABLE unrecorded_instances; DROP TABLE taken_up_instances; ${withoutEngineStarts}`;

/** The tables of the epochs without gaps. */
const withoutGaps = `
  DROP TABLE engine_population;
  ${withoutSearch};
  DROP TABLE execution_history_gaps;
  DROP TABLE flow_node_occurrence_publications;
  CREATE TABLE flow_node_occurrence_publications (
    process_instance_id TEXT PRIMARY KEY NOT NULL,
    identity_json TEXT NOT NULL CHECK (length(identity_json) > 0),
    status TEXT NOT NULL CHECK (status IN ('healthy','gap','unavailable','endedOutside')),
    head_revision INTEGER NOT NULL CHECK (
      head_revision >= 0 AND head_revision <= 9007199254740991
    ),
    producer_head_revision INTEGER CHECK (
      producer_head_revision >= head_revision
      AND producer_head_revision <= 9007199254740991
    )
  ) STRICT`;

const withoutStatistics = "DROP TABLE step_contributions; DROP TABLE step_population_totals; DROP TABLE step_totals";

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

test("opens a store of the epoch that sent no Message with every row, and its stops keep their time", async () => {
  await withDatabaseFile(async (databaseFile) => {
    const change = (sql: string) => {
      const database = new DatabaseSync(databaseFile);
      database.exec(sql);
      database.close();
    };
    new SqliteProcessInstanceRepository(databaseFile).close();
    change("PRAGMA user_version = 17");
    assert.throws(() => new SqliteProcessInstanceRepository(databaseFile), OperateSchemaResetRequiredError, "it has the table already");
    change("DROP TABLE sent_commands; INSERT INTO execution_publications VALUES ('ended', 'i', 'endedOutside', 2, 3, NULL); INSERT INTO noticed_stops VALUES ('ended', 5)");
    new SqliteProcessInstanceRepository(databaseFile).close();
    const opened = new DatabaseSync(databaseFile);
    try {
      assert.deepEqual(opened.prepare("SELECT * FROM noticed_stops").all().map((row) => ({ ...row })), [{ process_instance_id: "ended", noticed_at_epoch_ms: 5 }]);
      assert.deepEqual(opened.prepare("SELECT * FROM sent_commands").all(), []);
    } finally {
      opened.close();
    }
  });
});
