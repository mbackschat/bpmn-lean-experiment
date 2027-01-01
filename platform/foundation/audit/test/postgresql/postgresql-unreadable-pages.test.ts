/** What the looks and the daily check show where PostgreSQL itself refuses to read a page of a record, which it does for every entry that lies on it. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { ActionHistoryCheck, PostgresqlAuditRepository } from "@bpmn-lean/platform-audit";
import type { HistoryReading } from "@bpmn-lean/platform-audit";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { workItem } from "../support/audit-repository-contract.ts";
import { createOwnDatabase, storedStreams } from "../support/postgresql-audit-harness.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
/** More than a look compares, so that the older ones are read only where a page or the daily check leads to them. */
const entries = 20_000;
const [people, instances] = [20, 2_000];
const { source, sink, sourceHead, sinkHead } = storedStreams.work;

if (baseUrl === undefined) {
  test("unreadable pages of the action history require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  test("a page of a record that the database refuses to read hides nothing but what both records lost, from anybody", async () => {
    const { runtime, drop } = await createOwnDatabase(baseUrl);
    const ask = async (text: string, values: readonly unknown[] = []) => (await runtime.query({ text, values })).rows;
    try {
      const json = JSON.stringify(workItem(1, {
        eventId: "event-<ordinal>", actorId: "<person>", hostingProcessInstanceId: "<instance>", taskId: { processInstanceId: "<instance>", elementId: "Activity_CheckInvoice", activation: 1 },
        action: { kind: "claim", actionId: "action-<ordinal>", outcome: "claimed" },
      }).event);
      const event = "replace(replace(replace($3::text, '<ordinal>', ordinal::text), '<person>', person), '<instance>', instance)";
      const stored = `(SELECT ordinal, 'person-' || ordinal % ${String(people)} AS person, 'instance-' || ordinal % ${String(instances)} AS instance FROM generate_series($1::bigint, $2::bigint) AS ordinal) AS stored`;
      const bytes = (text: string) => `convert_to(${text}, 'UTF8')`;
      for (const table of [source, sink]) await ask(`ALTER TABLE ${table} SET (autovacuum_enabled = false)`);
      for (let first = 1; first <= entries; first += 5_000) {
        const values = [first, first + 4_999, json];
        await ask(`INSERT INTO ${source} (ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id)
          SELECT ordinal, ${bytes("'event-' || ordinal")}, ${bytes("'action-' || ordinal")}, 'claimed', ${event}, true, ${bytes("instance")} FROM ${stored}`, values);
        await ask(`INSERT INTO ${sink} (ordinal, event_id, actor_id, task_process_instance_id, hosting_process_instance_id, task_element_id, task_activation, action_kind, action_id, action_outcome, event_json)
          SELECT ordinal, ${bytes("'event-' || ordinal")}, ${bytes("person")}, ${bytes("instance")}, ${bytes("instance")}, 'Activity_CheckInvoice'::bytea, 1, 'claim', ${bytes("'action-' || ordinal")}, 'claimed', ${event}
          FROM ${stored}`, values);
      }
      for (const head of [sourceHead, sinkHead]) await ask(`UPDATE ${head} SET head = $1`, [entries]);
      // Of the older half PostgreSQL knows that everybody sees it, as in a table that is in use, and reads the index alone. The newer one it has to read.
      for (const table of [source, sink]) await ask(`VACUUM (ANALYZE) ${table}`);
      for (const table of [source, sink]) await ask(`UPDATE ${table} SET event_json = event_json WHERE ordinal > $1`, [entries / 2]);
      await ask("CREATE EXTENSION pg_buffercache");

      // Read before any page is lost, since this reads each of them.
      const pageOf = new Map<string, ReadonlyMap<number, number>>();
      for (const table of [source, sink]) {
        const stored = await ask(`SELECT ordinal::integer AS ordinal, (ctid::text::point)[0]::integer AS page FROM ${table} ORDER BY ordinal`);
        pageOf.set(table, new Map(stored.map(({ ordinal, page }) => [ordinal as number, page as number])));
      }

      /** Overwrites the page of `table` on which the entry stands, as a disk does that loses it, and returns the entries that stood there. */
      const losePage = async (table: string, ordinal: number): Promise<readonly number[]> => {
        const pages = pageOf.get(table)!;
        const page = pages.get(ordinal)!;
        const [found] = await ask(`SELECT pg_relation_filepath('${table}'::regclass) AS path`);
        // What is in memory is written first, and never over the lost page later.
        await ask("SELECT * FROM pg_buffercache_evict_relation($1::regclass)", [table]);
        const [written] = await ask("SELECT lo_from_bytea(0, overlay(pg_read_binary_file($1) PLACING decode(repeat('5a', 8192), 'hex') FROM $2::integer * 8192 + 1))::text AS object", [found!.path, page]);
        await ask("SELECT lo_export($1::oid, current_setting('data_directory') || '/' || $2)", [written!.object, found!.path]);
        await assert.rejects(ask(`SELECT event_json FROM ${table} WHERE ordinal = $1`, [ordinal]), { code: "XX001" });
        return [...pages].filter(([, other]) => other === page).map(([other]) => other);
      };
      const older = 5_000;
      const lost = { ofSink: [...await losePage(sink, entries), ...await losePage(sink, older)], ofSource: [...await losePage(source, entries - 3_000), ...await losePage(source, older)] };
      assert.ok(lost.ofSink.length > 10 && lost.ofSource.length > 10, JSON.stringify(lost));
      const isLost = new Set([...lost.ofSink, ...lost.ofSource]);
      const isLostInBoth = (ordinal: number) => lost.ofSink.includes(ordinal) && lost.ofSource.includes(ordinal);

      let statements = 0;
      const watched = { query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => { statements += 1; return await runtime.query<Row>(query); } } as unknown as PostgresqlRuntime;
      const repository = new PostgresqlAuditRepository(watched);
      const places = ({ entries: shown }: HistoryReading<unknown>) => shown.map(({ ordinal, kind }) => [ordinal, kind]);
      const expected = (ordinals: readonly number[]) => ordinals.map((ordinal) => [ordinal, isLostInBoth(ordinal) ? "unreadable" : isLost.has(ordinal) ? "oneRecord" : "whole"]);
      const down = (from: number, step: number, count: number) => Array.from({ length: count }, (_, index) => from - index * step);
      const inNewest = [...isLost].filter((ordinal) => ordinal > entries - 10_000).length;

      const newest = await repository.search({ actorId: "person-0", order: "newestFirst", limit: 50 });
      assert.deepEqual(places(newest), expected(down(entries, people, 50)));
      assert.ok(newest.entries.some(({ kind }) => kind === "oneRecord"));
      assert.deepEqual([newest.completeness.comparison, newest.completeness.damaged, newest.completeness.missing], ["compared", inNewest, 0]);
      assert.ok(statements < 400, `${String(statements)} statements`);
      const ofInstance = await repository.snapshotHostingProcessInstance(`instance-${String(older % instances)}`, { maxEvents: 100, maxStoredBytes: 1_000_000 });
      assert.deepEqual([ofInstance.events.length, ofInstance.marks.filter(({ kind }) => kind === "unreadable")], [entries / instances - 1, [{ kind: "unreadable", position: 2, count: 1 }]]);

      for (const history of ["work", "incident"]) {
        const { apply } = await new ActionHistoryCheck(runtime).step(Buffer.from(history), { deadlineEpochMs: Date.now() + 120_000, signal: new AbortController().signal });
        await runtime.transaction(apply);
      }
      const [checked] = await ask("SELECT result_entries::integer AS entries, result_damaged::integer AS damaged, result_missing::integer AS missing, result_compared AS is_compared, result_index_losses AS index_losses FROM bpmn_platform.action_history_checks WHERE history = 'work'");
      assert.deepEqual(checked, { entries, damaged: isLost.size, missing: 0, is_compared: true, index_losses: [] }, "no index is named for a page of its table, which building it anew does not bring back");
      statements = 0;
      const ofOlder = await repository.search({ actorId: "person-0", order: "newestFirst", afterOrdinal: older + 200, limit: 50 });
      // Nobody can say whose an entry is that both records lost, so it stands in every selection, whoever acted.
      const inPage = [...new Set([...down(older + 180, people, 50), ...lost.ofSink.filter(isLostInBoth)])].toSorted((one, other) => other - one).slice(0, 50);
      assert.deepEqual(places(ofOlder), expected(inPage));
      assert.deepEqual([ofOlder.completeness.damaged, ofOlder.completeness.missing], [isLost.size, 0]);
      assert.ok(statements < 600, `${String(statements)} statements`);
    } finally {
      await drop();
    }
  });
}
