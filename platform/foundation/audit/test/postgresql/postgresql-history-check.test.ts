/** The daily check of both action histories against PostgreSQL: when it is due, what it finds and how it goes on. */
import assert from "node:assert/strict";
import { readdir, readFile } from "node:fs/promises";
import { test } from "node:test";

import { ActionHistoryCheck, dueActionHistoryChecksSql, readActionHistoryCheck } from "@bpmn-lean/platform-audit";
import type { IncidentAuditEvent } from "@bpmn-lean/platform-contracts";
import { platformSchemaEpoch } from "@bpmn-lean/platform-postgresql-runtime";

import { cancellationItem, incidentItem, workItem } from "../support/audit-repository-contract.ts";
import { createHarness, createOwnDatabase, filledBeforeIndexed, storedStreams } from "../support/postgresql-audit-harness.ts";

const { indexedRecords, indexesOf } = await import(new URL("../../dist/postgresql-history-indexes.js", import.meta.url).href) as typeof import("../../src/postgresql-history-indexes.ts");
const { boundSql } = await import(new URL("../../dist/postgresql-audit-values.js", import.meta.url).href) as typeof import("../../src/postgresql-audit-values.ts");

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const day = 86_400_000;

if (baseUrl === undefined) {
  test("the daily check requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  /** A database with `entries` delivered entries in each history, and its checks. */
  const histories = async (entries: number) => {
    const { runtime, drop } = await createOwnDatabase(baseUrl);
    const harness = await createHarness(runtime);
    for (let ordinal = 1; ordinal <= entries; ordinal += 1) {
      await harness.publishWork(workItem(ordinal));
      await harness.work.record(workItem(ordinal));
      await harness.publishIncident(incidentItem(ordinal));
      await harness.incident.record(incidentItem(ordinal));
    }
    const check = new ActionHistoryCheck(runtime);
    const ask = async (text: string) => (await runtime.query({ text })).rows;
    const due = async () => (await ask(`${dueActionHistoryChecksSql} ORDER BY candidate_key`)).map(({ candidate_key }) => Buffer.from(candidate_key as Uint8Array).toString());
    const step = async (history: string, leftMs = 10_000) => {
      const { apply, damage } = await check.step(Buffer.from(history), { deadlineEpochMs: Date.now() + leftMs, signal: new AbortController().signal });
      await runtime.transaction(apply);
      return damage !== null;
    };
    const found = async () => {
      const result = await readActionHistoryCheck(runtime);
      return result.checkedAtEpochMs === null ? [result.isLate] : [result.entries, result.damaged, result.missing, result.isCompared, result.isLate, result.unmarked];
    };
    return { ask, due, step, found, drop, runtime, harness };
  };

  test("each history is due once a day, and a result is told once both have one", async () => {
    const { ask, due, step, found, drop } = await histories(3);
    try {
      assert.deepEqual(await due(), ["incident", "work"]);
      assert.equal(await step("work"), false);
      assert.deepEqual([await due(), await found()], [["incident"], [false]]);
      assert.equal(await step("incident"), false);
      assert.deepEqual([await due(), await found()], [[], [6, 0, 0, true, false, 0]]);
      await ask(`UPDATE bpmn_platform.action_history_checks SET began_at_epoch_ms = began_at_epoch_ms - ${String(day)}, result_at_epoch_ms = result_at_epoch_ms - ${String(2 * day + 1)} WHERE history = 'work'`);
      assert.deepEqual([await due(), (await found()).at(4)], [["work"], true]);
      await ask(`UPDATE bpmn_platform.action_history_checks SET began_at_epoch_ms = began_at_epoch_ms + ${String(2 * day)} WHERE history = 'incident'`);
      assert.deepEqual(await due(), ["incident", "work"]);
    } finally {
      await drop();
    }
  });

  for (const history of ["work", "incident"] as const) {
    const { source, sink, sourceHead, sinkHead, sinkOutcome } = storedStreams[history];

    test(`the ${history} history: what differs, is gone, is alike and damaged, or names another process, is counted`, async () => {
      const { ask, step, found, drop } = await histories(8);
      try {
        await step(history === "work" ? "incident" : "work");
        await ask(`UPDATE ${sink} SET ${sinkOutcome} = 'committed' WHERE ordinal = 2`).catch(() => undefined);
        await ask(`UPDATE ${sink} SET event_json = replace(event_json, '"actorId"', '"actor"') WHERE ordinal = 2`);
        await ask(`DELETE FROM ${source} WHERE ordinal = 3`);
        for (const table of [source, sink]) {
          await ask(`DELETE FROM ${table} WHERE ordinal = 4`);
          await ask(`UPDATE ${table} SET event_json = '{}' WHERE ordinal = 5`);
        }
        await ask(`UPDATE ${source} SET hosting_process_instance_id = convert_to('another', 'UTF8') WHERE ordinal = 6`);
        assert.equal(await step(history), true);
        assert.deepEqual(await found(), [16, 4, 1, true, false, 0]);
        assert.equal(await step(history), true, "the same damage is told again");
        const named = async () => (await ask(`SELECT ordinal::text AS ordinal, kind FROM bpmn_platform.action_history_damage AS damage WHERE history = '${history}' ORDER BY damage.ordinal`))
          .map(({ ordinal, kind }) => kind === "damaged" ? Number(ordinal) : `${String(ordinal)} ${String(kind)}`);
        assert.deepEqual(await named(), [2, 3, "4 missing", 5, 6]);
        await ask(`UPDATE ${source} SET hosting_process_instance_id = (SELECT hosting_process_instance_id FROM ${sink} WHERE ordinal = 6) WHERE ordinal = 6`);
        await ask(`INSERT INTO ${source} (ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id)
          SELECT ordinal, event_id, action_id, ${sinkOutcome}, event_json, true, hosting_process_instance_id FROM ${sink} WHERE ordinal = 3`);
        await step(history);
        assert.deepEqual(await named(), [2, "4 missing", 5], "what was repaired is named no more");
      } finally {
        await drop();
      }
    });

    test(`the ${history} history: an entry behind its head, or a lost head, is told as not comparable`, async () => {
      const { ask, step, found, drop } = await histories(3);
      try {
        await step(history === "work" ? "incident" : "work");
        for (const head of [sourceHead, sinkHead]) await ask(`UPDATE ${head} SET head = 2`);
        assert.equal(await step(history), true);
        assert.equal((await found())[3], false);
        await ask(`DELETE FROM ${sinkHead}`);
        assert.equal(await step(history), true);
      } finally {
        await drop();
      }
    });
  }

  test("what the database cannot read is narrowed down to its entries, which are named as damaged", async () => {
    const { ask, due, found, drop, runtime } = await histories(8);
    try {
      /** The database with a damaged page, on which the entries 4 and 5 stand in each table. */
      const query: typeof runtime.query = async (asked) => {
        const [from, to] = asked.values ?? [];
        if (asked.text.includes(`BETWEEN ${boundSql("$1")} AND ${boundSql("$2")}`) && typeof from === "number" && typeof to === "number" && from <= 5 && to >= 4) {
          throw Object.assign(new Error("invalid page in block 0"), { code: "XX001" });
        }
        return await runtime.query(asked);
      };
      for (const history of ["work", "incident"]) {
        const { apply } = await new ActionHistoryCheck({ query, transaction: async (run) => await runtime.transaction(run) }).step(Buffer.from(history), { deadlineEpochMs: Date.now() + 60_000, signal: new AbortController().signal });
        await runtime.transaction(apply);
      }
      assert.deepEqual([await due(), await found()], [[], [16, 4, 0, true, false, 0]]);
      assert.deepEqual(await ask("SELECT history, ordinal::integer AS ordinal, kind FROM bpmn_platform.action_history_damage AS damage ORDER BY history, damage.ordinal"),
        ["incident", "work"].flatMap((history) => [4, 5].map((ordinal) => ({ history, ordinal, kind: "damaged" }))));
    } finally {
      await drop();
    }
  });

  test("entries that an index lacks are counted and named with it until it is built anew, however small the tables are", async () => {
    const { ask, step, drop, runtime, harness } = await histories(3);
    try {
      // An index is not written to until it is ready for it, so it lacks what is stored meanwhile, as one does that lost an entry.
      const lossy = {
        work: [["audit_work_actor_kind_ordinal_idx", "audit_work_events"], ["audit_work_task_process_ordinal_idx", "audit_work_events"], ["work_audit_outbox_host_ordinal_idx", "work_audit_outbox"]],
        incident: [["audit_incident_kind_ordinal_idx", "audit_incident_events"]],
      } as const;
      const setReady = async (isReady: boolean) => {
        for (const [index] of Object.values(lossy).flat()) await ask(`UPDATE pg_index SET indisready = ${String(isReady)} WHERE indexrelid = 'bpmn_platform.${index}'::regclass`);
      };
      await setReady(false);
      for (const ordinal of [4, 5]) {
        await harness.publishWork(workItem(ordinal));
        await harness.work.record(workItem(ordinal));
        await harness.publishIncident(incidentItem(ordinal));
        await harness.incident.record(incidentItem(ordinal));
      }
      await setReady(true);
      // An event from before the outbox had the column names no instance there, and its index holds it all the same.
      assert.equal((await runtime.query({ text: "UPDATE bpmn_platform.work_audit_outbox SET hosting_process_instance_id = NULL WHERE ordinal = 1" })).rowCount, 1);
      const losses = async () => {
        for (const history of ["work", "incident"]) await step(history);
        const result = await readActionHistoryCheck(runtime);
        assert.ok(result.checkedAtEpochMs !== null);
        assert.deepEqual([result.damaged, result.missing], [0, 0]);
        return result.indexLosses;
      };
      const named = [...lossy.incident, ...lossy.work].map(([index, table]) => ({ index: `bpmn_platform.${index}`, table: `bpmn_platform.${table}`, entries: 2 }));
      assert.deepEqual(await losses(), named);
      const ofPerson = (await harness.work.search({ actorId: "actor", limit: 5 })).completeness;
      const ofInstance = (await harness.work.snapshotHostingProcessInstance(workItem(1).event.hostingProcessInstanceId, { maxEvents: 50, maxStoredBytes: 100_000 })).completeness;
      const ofKind = (await harness.incident.search({ actionKind: "cancelInstance", limit: 5 })).completeness;
      const ofOperator = (await harness.incident.search({ actorId: "operator", limit: 5 })).completeness;
      assert.deepEqual([ofPerson, ofInstance, ofKind, ofOperator].map(({ incompleteIndexes }) => incompleteIndexes), [1, 1, 1, undefined], "only a look that can ask the index says so");
      for (const table of new Set(named.map((loss) => loss.table))) await ask(`REINDEX TABLE ${table}`);
      assert.deepEqual(await losses(), []);
      await ask("DROP INDEX bpmn_platform.audit_work_host_ordinal_idx");
      const table = "bpmn_platform.audit_work_events";
      const gone = { index: "bpmn_platform.audit_work_host_ordinal_idx", table, entries: null };
      assert.deepEqual(await losses(), [gone]);
      await ask(`UPDATE pg_index SET indisvalid = false WHERE indexrelid = '${table}_pkey'::regclass`);
      assert.deepEqual(await losses(), [{ index: `${table}_pkey`, table, entries: null }, gone], "a key that the database does not use is no sound one");
    } finally {
      await drop();
    }
  });

  test("the counted indexes have the columns that the check names, of which only the first can be empty", async () => {
    const { ask, drop } = await histories(0);
    try {
      for (const record of Object.values(indexedRecords).flat()) for (const { name, columns } of indexesOf(record)) {
        const stored = await ask(`SELECT attribute.attname::text AS name, attribute.attnotnull AS is_filled, index.indrelid = '${record.table}'::regclass AS is_of_table, index.indpred IS NULL AS is_of_all
          FROM pg_index AS index CROSS JOIN LATERAL unnest(index.indkey::int2[]) WITH ORDINALITY AS key (number, place)
          JOIN pg_attribute AS attribute ON attribute.attrelid = index.indrelid AND attribute.attnum = key.number WHERE index.indexrelid = '${name}'::regclass ORDER BY key.place`);
        assert.deepEqual(stored.map((column) => column.name), columns, name);
        assert.ok(stored.every(({ is_of_table, is_of_all }) => is_of_table === true && is_of_all === true), name);
        assert.ok(stored.slice(1).every(({ is_filled }) => is_filled === true), `${name}: a comparison with an empty value behind the first column finds no entry`);
      }
    } finally {
      await drop();
    }
  });

  test("a long history of operators is counted whole through each index, with actions on whole instances, which have no incident", async () => {
    const { ask, step, drop, runtime } = await histories(0);
    try {
      const { source, sink, sourceHead, sinkHead } = storedStreams.incident;
      // More than one statement counts, and more than that of each kind.
      const entries = 60_000;
      const event = (json: string) => `replace('${json}', '<ordinal>', ordinal::text)`;
      const [retry, cancellation] = [incidentItem(1).event, cancellationItem(1).event].map((of) => ({ ...of, eventId: "event-<ordinal>", actionId: "action-<ordinal>" })) as [IncidentAuditEvent, IncidentAuditEvent];
      const ofBoth = (one: string, other: string) => `CASE WHEN ordinal % 2 = 0 THEN ${one} ELSE ${other} END`;
      const [json, outcome] = [ofBoth(event(JSON.stringify(cancellation)), event(JSON.stringify(retry))), ofBoth(`'${cancellation.outcome}'`, `'${retry.outcome}'`)];
      const { effectId, generation } = incidentItem(1).event.incidentId;
      const named = (prefix: string) => `convert_to('${prefix}-' || ordinal, 'UTF8')`;
      const hosting = ofBoth(`'${cancellation.hostingProcessInstanceId}'::bytea`, `'${retry.hostingProcessInstanceId}'::bytea`);
      await ask(`ALTER TABLE ${source} DISABLE TRIGGER ALL`);
      await filledBeforeIndexed(runtime, [source, sink], async () => {
        for (let first = 1; first <= entries; first += 10_000) {
          const ordinals = `generate_series(${String(first)}, ${String(first + 9_999)}) AS ordinal`;
          await ask(`INSERT INTO ${source} (ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id)
            SELECT ordinal, ${named("event")}, ${named("action")}, ${outcome}, ${json}, true, ${hosting} FROM ${ordinals}`);
          await ask(`INSERT INTO ${sink} (ordinal, event_id, actor_id, hosting_process_instance_id, incident_process_instance_id, incident_element_id, incident_activation, incident_generation,
              action_kind, action_id, outcome, event_json)
            SELECT ordinal, ${named("event")}, '${retry.actorId}'::bytea, ${hosting}, ${ofBoth("NULL", `'${effectId.processInstanceId}'::bytea`)}, ${ofBoth("NULL", `'${effectId.elementId}'::bytea`)},
              ${ofBoth("NULL", String(effectId.activation))}, ${ofBoth("NULL", String(generation))}, ${ofBoth("'cancelInstance'", `'${retry.actionKind}'`)}, ${named("action")}, ${outcome}, ${json}
            FROM ${ordinals}`);
        }
      });
      for (const head of [sourceHead, sinkHead]) await ask(`UPDATE ${head} SET head = ${String(entries)}`);
      await step("work");
      assert.equal(await step("incident", 120_000), false);
      const { checkedAtEpochMs, ...found } = await readActionHistoryCheck(runtime);
      assert.ok(checkedAtEpochMs !== null);
      assert.deepEqual(found, { isLate: false, entries, damaged: 0, missing: 0, unmarked: 0, isCompared: true, indexLosses: [], uncountedTables: [] });
    } finally {
      await drop();
    }
  });

  test("a check that never begins is late once a history has entries and two days went by, and never before, also in a new installation", async () => {
    const { runtime, drop } = await createOwnDatabase(baseUrl);
    const ask = async (text: string) => (await runtime.query({ text })).rows;
    const isLate = async () => {
      const result = await readActionHistoryCheck(runtime);
      assert.equal(result.checkedAtEpochMs, null);
      return result.isLate;
    };
    try {
      assert.equal((await ask(dueActionHistoryChecksSql)).length, 2);
      assert.equal(await isLate(), false);
      const { sourceHead, sinkHead } = storedStreams.incident;
      await ask(`UPDATE ${sourceHead} SET head = 1`);
      assert.equal(await isLate(), false, "not at the first entry, since the migration was not two days ago");
      await ask(`UPDATE bpmn_platform.action_history_checks SET began_at_epoch_ms = began_at_epoch_ms - ${String(day + 1)}`);
      assert.equal(await isLate(), true);
      await ask(`UPDATE ${sourceHead} SET head = 0`);
      assert.equal(await isLate(), false, "nobody misses the check of a history without entries");
      // The other history has ended its check, and hides the silence of this one no more.
      const { apply } = await new ActionHistoryCheck(runtime).step(Buffer.from("work"), { deadlineEpochMs: Date.now() + 10_000, signal: new AbortController().signal });
      await runtime.transaction(apply);
      for (const head of [sourceHead, sinkHead]) await ask(`UPDATE ${head} SET head = 1`);
      assert.equal(await isLate(), true);
      await ask("DELETE FROM bpmn_platform.action_history_checks WHERE history = 'incident'");
      assert.equal(await isLate(), true, "without its row nobody knows of any check");
    } finally {
      await drop();
    }
  });

  test("the command of the guide has both histories checked anew from their first entry, and keeps what the last check found until then", async () => {
    const guide = await readFile(new URL("../../../../../docs/BACKUP-AND-RESTORE-GUIDE.md", import.meta.url), "utf8");
    const [command] = /UPDATE bpmn_platform\.action_history_checks [^;]*;/u.exec(guide) ?? [];
    assert.ok(command !== undefined);
    const { ask, due, step, found, drop } = await histories(3);
    try {
      for (const history of ["work", "incident"]) await step(history);
      assert.deepEqual(await due(), []);
      await ask(command);
      assert.deepEqual([await due(), await found()], [["incident", "work"], [6, 0, 0, true, false, 0]]);
      await ask("UPDATE bpmn_platform.action_history_checks SET through_ordinal = 3, checked_ordinal = 3, found_damaged = 0, found_missing = 0, counting = '{}'");
      await ask(`DELETE FROM ${storedStreams.work.source} WHERE ordinal = 2`);
      await ask(command);
      for (const history of ["work", "incident"]) await step(history);
      assert.deepEqual([await due(), await found()], [[], [6, 1, 0, true, false, 0]]);
    } finally {
      await drop();
    }
  });

  test("before the first result a check that began two days ago and never ended is late", async () => {
    const { ask, step, found, drop } = await histories(2);
    try {
      const { source, sink, sourceHead, sinkHead } = storedStreams.work;
      for (const table of [source, sink]) await ask(`UPDATE ${table} SET ordinal = 1501 WHERE ordinal = 2`);
      for (const head of [sourceHead, sinkHead]) await ask(`UPDATE ${head} SET head = 1501`);
      await step("incident");
      assert.equal(await step("work", 0), false);
      assert.deepEqual(await found(), [false]);
      await ask(`UPDATE bpmn_platform.action_history_checks SET began_at_epoch_ms = began_at_epoch_ms - ${String(2 * day + 1)} WHERE history = 'work'`);
      assert.deepEqual(await found(), [true]);
    } finally {
      await drop();
    }
  });

  test("the upgrade to the numbers of damaged entries has an older result and a check under way made anew", async () => {
    const { runtime, drop, upgrade } = await createOwnDatabase(baseUrl, "known-history-damage");
    try {
      const ask = async (text: string) => (await runtime.query({ text })).rows;
      await ask(`INSERT INTO bpmn_platform.action_history_checks (history, began_at_epoch_ms, through_ordinal, checked_ordinal, found_damaged, found_missing,
          result_at_epoch_ms, result_entries, result_damaged, result_missing, result_compared)
        VALUES ('work', 1, 9, 1, 1, 0, 1, 9, 1, 0, true), ('incident', 1, NULL, NULL, NULL, NULL, 1, 9, 0, 0, false)`);
      await upgrade();
      assert.deepEqual(await readActionHistoryCheck(runtime), { checkedAtEpochMs: null, isLate: false });
      assert.equal((await ask(dueActionHistoryChecksSql)).length, 2);
      for (const history of ["work", "incident"]) {
        const { apply, damage } = await new ActionHistoryCheck(runtime).step(Buffer.from(history), { deadlineEpochMs: Date.now() + 10_000, signal: new AbortController().signal });
        assert.equal(damage, null);
        await runtime.transaction(apply);
      }
      const { checkedAtEpochMs, ...found } = await readActionHistoryCheck(runtime);
      assert.ok(checkedAtEpochMs! > 1);
      assert.deepEqual(found, { isLate: false, entries: 0, damaged: 0, missing: 0, unmarked: 0, isCompared: true, indexLosses: [], uncountedTables: [] });
    } finally {
      await drop();
    }
  });

  test("the indexes that the README has built before the update are those of the migration, which leaves them as they are", async () => {
    const readme = await readFile(new URL("../../../../apps/postgresql-migrate/README.md", import.meta.url), "utf8");
    const statements = readme.match(/^CREATE INDEX CONCURRENTLY .*;$/gmu) ?? [];
    const migrations = new URL("../../migrations/", import.meta.url);
    const name = (await readdir(migrations)).find((file) => file.includes("_known-history-damage__"));
    const ofMigration = (await readFile(new URL(name!, migrations), "utf8")).match(/^CREATE INDEX .*;$/gmu) ?? [];
    assert.ok(ofMigration.length > 0);
    assert.deepEqual(statements.map((text) => text.replace(" CONCURRENTLY", "")), ofMigration);
    const { runtime, drop, upgrade } = await createOwnDatabase(baseUrl, "known-history-damage");
    const indexes = async () => (await runtime.query({ text: `SELECT indexdef, indexrelid::text AS id FROM pg_indexes JOIN pg_index ON indexrelid = (schemaname || '.' || indexname)::regclass
      WHERE schemaname = 'bpmn_platform' AND tablename IN ('audit_work_events', 'audit_incident_events', 'work_audit_outbox', 'operate_incident_action_audit_outbox') AND indisvalid ORDER BY indexname` })).rows;
    try {
      const before = (await indexes()).length;
      for (const text of statements) await runtime.query({ text });
      const built = await indexes();
      assert.equal(built.length, before + statements.length);
      await upgrade();
      assert.deepEqual(await indexes(), built);
    } finally {
      await drop();
    }
  });

  test("the update refuses an index of its own that is unfinished or has another definition, and goes through once it is right", async () => {
    const { runtime, drop, upgrade } = await createOwnDatabase(baseUrl, "known-history-damage");
    const ask = async (text: string) => await runtime.query({ text });
    const epoch = async () => (await ask("SELECT epoch::integer AS epoch FROM bpmn_platform_meta.schema_epoch")).rows[0]!.epoch;
    const before = await epoch();
    const [name, table] = ["bpmn_platform.audit_work_actor_kind_ordinal_idx", storedStreams.work.sink];
    const refused = async (what: string) => {
      await assert.rejects(upgrade(), (error: Error & { code?: string }) => error.code === "P0001" && / definition: audit_work_actor_kind_ordinal_idx\. Drop/u.test(error.message), what);
      assert.equal(await epoch(), before);
      assert.equal((await ask(`SELECT to_regclass('bpmn_platform.action_history_damage') AS name`)).rows[0]!.name, null);
      await ask(`DROP INDEX ${name}`);
    };
    const create = `CREATE INDEX audit_work_actor_kind_ordinal_idx ON ${table}`;
    try {
      for (const definition of ["(actor_id, ordinal)", "(actor_id, action_kind, ordinal DESC)", "(actor_id, action_kind, ordinal) WHERE ordinal > 7"]) {
        await ask(`${create} ${definition}`);
        await refused(definition);
      }
      await ask(`${create} (actor_id, action_kind, ordinal)`);
      await ask(`UPDATE pg_index SET indisvalid = false WHERE indexrelid = '${name}'::regclass`);
      await refused("as an interrupted statement leaves it");
      await ask(`${create} (actor_id, action_kind, ordinal)`);
      await upgrade();
      assert.equal(await epoch(), platformSchemaEpoch);
    } finally {
      await drop();
    }
  });

  test("a check that runs out of time goes on where it was, also in another Worker, and keeps the last result until its end", async () => {
    const { ask, due, step, found, drop } = await histories(2);
    try {
      for (const history of ["work", "incident"]) await step(history);
      const { source, sink, sourceHead, sinkHead } = storedStreams.work;
      // Two entries stand for a long history: what has no entry between them is missing, and a thousand entries are a portion.
      for (const table of [source, sink]) await ask(`UPDATE ${table} SET ordinal = 1501 WHERE ordinal = 2`);
      for (const head of [sourceHead, sinkHead]) await ask(`UPDATE ${head} SET head = 1501`);
      assert.equal(await step("work", 0), false);
      assert.deepEqual([await due(), await found()], [["work"], [4, 0, 0, true, false, 0]]);
      assert.equal(await step("work", 0), true);
      assert.deepEqual([await due(), await found()], [[], [1_503, 0, 1_499, true, false, 499]]);
    } finally {
      await drop();
    }
  });
}
