/** What the looks and the daily check show where PostgreSQL itself refuses to read a page of a record, which it does for every entry that lies on it. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { ActionHistoryCheck, PostgresqlAuditRepository, readActionHistoryCheck } from "@bpmn-lean/platform-audit";
import type { HistoryReading } from "@bpmn-lean/platform-audit";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { printedStatements } from "../../../../../scripts/backup-guide-commands.ts";
import { workItem } from "../support/audit-repository-contract.ts";
import { createOwnDatabase, filledBeforeIndexed, storedStreams } from "../support/postgresql-audit-harness.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
/** More than a look compares, so that the older ones are read only where a page or the daily check leads to them. */
const entries = 20_000;
const [people, instances] = [20, 2_000];
const { source, sink, sourceHead, sinkHead } = storedStreams.work;

if (baseUrl === undefined) {
  test("unreadable pages of the action history require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  /** A database whose history of tasks has `entries` delivered entries, of which every one in `people` is of the same person and every one in `instances` of the same instance. Nothing of it was cleaned. */
  const filled = async (entries: number) => {
    const { runtime, drop } = await createOwnDatabase(baseUrl);
    const ask = async (text: string, values: readonly unknown[] = []) => (await runtime.query({ text, values })).rows;
    /** Writes over the file of `relation` what the SQL of `bytesOf` makes of its content, as a disk does that loses or mixes up what it holds. */
    const overwrite = async (relation: string, bytesOf: (content: string) => string, values: readonly unknown[] = []) => {
      // What is in memory is written first, and never over the changed file later.
      await ask("SELECT * FROM pg_buffercache_evict_relation($1::regclass)", [relation]);
      const [file] = await ask("SELECT pg_relation_filepath($1::regclass) AS path", [relation]);
      const [written] = await ask(`SELECT lo_from_bytea(0, ${bytesOf(`pg_read_binary_file('${String(file!.path)}')`)})::text AS object`, values);
      await ask("SELECT lo_export($1::oid, current_setting('data_directory') || '/' || $2)", [written!.object, file!.path]);
    };
    try {
      const json = JSON.stringify(workItem(1, {
        eventId: "event-<ordinal>", actorId: "<person>", hostingProcessInstanceId: "<instance>", taskId: { processInstanceId: "<instance>", elementId: "Activity_CheckInvoice", activation: 1 },
        action: { kind: "claim", actionId: "action-<ordinal>", outcome: "claimed" },
      }).event);
      const event = "replace(replace(replace($3::text, '<ordinal>', ordinal::text), '<person>', person), '<instance>', instance)";
      const stored = `(SELECT ordinal, 'person-' || ordinal % ${String(people)} AS person, 'instance-' || ordinal % ${String(instances)} AS instance FROM generate_series($1::bigint, $2::bigint) AS ordinal) AS stored`;
      const bytes = (text: string) => `convert_to(${text}, 'UTF8')`;
      for (const table of [source, sink]) await ask(`ALTER TABLE ${table} SET (autovacuum_enabled = false)`);
      await filledBeforeIndexed(runtime, [source, sink], async () => {
        for (let first = 1; first <= entries; first += 5_000) {
          const values = [first, Math.min(entries, first + 4_999), json];
          await ask(`INSERT INTO ${source} (ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id)
            SELECT ordinal, ${bytes("'event-' || ordinal")}, ${bytes("'action-' || ordinal")}, 'claimed', ${event}, true, ${bytes("instance")} FROM ${stored}`, values);
          await ask(`INSERT INTO ${sink} (ordinal, event_id, actor_id, task_process_instance_id, hosting_process_instance_id, task_element_id, task_activation, action_kind, action_id, action_outcome, event_json)
            SELECT ordinal, ${bytes("'event-' || ordinal")}, ${bytes("person")}, ${bytes("instance")}, ${bytes("instance")}, 'Activity_CheckInvoice'::bytea, 1, 'claim', ${bytes("'action-' || ordinal")}, 'claimed', ${event}
            FROM ${stored}`, values);
        }
      });
      for (const head of [sourceHead, sinkHead]) await ask(`UPDATE ${head} SET head = $1`, [entries]);
      await ask("CREATE EXTENSION pg_buffercache");
    } catch (error: unknown) {
      await drop();
      throw error;
    }
    return { runtime, drop, ask, overwrite };
  };
  /** One attempt at each history, long enough for all, and what both tell. */
  const checked = async (runtime: PostgresqlRuntime) => {
    for (const history of ["work", "incident"]) {
      const { apply } = await new ActionHistoryCheck(runtime).step(Buffer.from(history), { deadlineEpochMs: Date.now() + 120_000, signal: new AbortController().signal });
      await runtime.transaction(apply);
    }
    const { checkedAtEpochMs, ...found } = await readActionHistoryCheck(runtime);
    assert.ok(checkedAtEpochMs !== null);
    return found;
  };

  test("a page of a record that the database refuses to read hides nothing but what both records lost, from anybody", async (context) => {
    const { runtime, drop, ask, overwrite } = await filled(entries);
    try {
      // Of the older half PostgreSQL knows that everybody sees it, as in a table that is in use, and reads the index alone. The newer one it has to read, and a stretch of the older.
      for (const table of [source, sink]) await ask(`VACUUM (ANALYZE) ${table}`);
      const stretch = { first: 6_001, last: 6_900 };
      for (const table of [source, sink]) await ask(`UPDATE ${table} SET event_json = event_json WHERE ordinal BETWEEN $1 AND $2`, [stretch.first, stretch.last]);
      for (const table of [source, sink]) await ask(`UPDATE ${table} SET event_json = event_json WHERE ordinal > $1`, [entries / 2]);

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
        await overwrite(table, (content) => `overlay(${content} PLACING decode(repeat('5a', 8192), 'hex') FROM $1::integer * 8192 + 1)`, [page]);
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

      const began = performance.now();
      const newest = await repository.search({ actorId: "person-0", order: "newestFirst", limit: 50 });
      context.diagnostic(`a page beside the lost last page took ${String(statements)} statements and ${(performance.now() - began).toFixed(0)} ms`);
      assert.deepEqual(places(newest), expected(down(entries, people, 50)));
      assert.ok(newest.entries.some(({ kind }) => kind === "oneRecord"));
      assert.deepEqual([newest.completeness.comparison, newest.completeness.damaged, newest.completeness.missing], ["compared", inNewest, 0]);
      // Each lost page is halved away once in the comparison, once in the selection and once where the entries are read.
      assert.ok(statements < 400, `${String(statements)} statements`);
      const ofInstance = await repository.snapshotHostingProcessInstance(`instance-${String(older % instances)}`, { maxEvents: 100, maxStoredBytes: 1_000_000 });
      assert.deepEqual([ofInstance.events.length, ofInstance.marks.filter(({ kind }) => kind === "unreadable")], [entries / instances - 1, [{ kind: "unreadable", position: 2, count: 1 }]]);

      // Both tables refuse the whole, and in parts, as the guide says, they name between them every entry that one of them still has.
      const [setting, statement, ...rest] = await printedStatements("When the database cannot read one of the two");
      assert.ok(statement !== undefined && rest.length === 0);
      const found = new Set<number>();
      for (const table of [source, sink]) {
        let refusals = 0;
        const askPart = async (from: number, to: number): Promise<void> => {
          const text = [[source, table], ["SELECT 1)", `SELECT ${String(from)})`], ["SELECT 1000000)", `SELECT ${String(to)})`], ["the ID of the instance", `instance-${String(older % instances)}`]]
            .reduce((asked, [printed, own]) => {
              assert.equal(asked.split(printed!).length, 2, printed);
              return asked.replace(printed!, own!);
            }, statement);
          const answer = await runtime.transaction(async (session) => {
            await session.query({ text: setting!.replace("SET ", "SET LOCAL ") });
            return (await session.query({ text })).rows;
          }).catch((error: Error & { code?: string }) => {
            if (error.code !== "XX001") throw error;
            return null;
          });
          if (answer !== null) for (const { ordinal } of answer) found.add(Number(ordinal));
          else {
            refusals += 1;
            if (from === to) return;
            const middle = Math.floor((from + to) / 2);
            await askPart(from, middle);
            await askPart(middle + 1, to);
          }
        };
        await askPart(1, entries);
        assert.ok(refusals > 1 && refusals < 200, `${String(refusals)} refusals`);
      }
      assert.deepEqual([...found].toSorted((one, other) => one - other), Array.from({ length: entries / instances }, (_, index) => older % instances + index * instances).filter((ordinal) => !isLostInBoth(ordinal)));

      assert.deepEqual(await checked(runtime), { entries, damaged: isLost.size, missing: 0, unmarked: 0, isLate: false, isCompared: true, indexLosses: [], uncountedTables: [sink, source] },
        "no index is named for a page of its table, which building it anew does not bring back");
      statements = 0;
      const ofOlder = await repository.search({ actorId: "person-0", order: "newestFirst", afterOrdinal: older + 200, limit: 50 });
      // Nobody can say whose an entry is that both records lost, so it stands in every selection, whoever acted.
      const inPage = [...new Set([...down(older + 180, people, 50), ...lost.ofSink.filter(isLostInBoth)])].toSorted((one, other) => other - one).slice(0, 50);
      assert.deepEqual(places(ofOlder), expected(inPage));
      assert.deepEqual([ofOlder.completeness.damaged, ofOlder.completeness.missing], [isLost.size, 0]);
      assert.ok(statements < 600, `${String(statements)} statements`);

      // A whole stretch of the disk is lost, page after page.
      const pages = pageOf.get(sink)!;
      const [from, to] = [pages.get(stretch.first)! + 1, pages.get(stretch.last)! - 1];
      const ofStretch = [...pages].filter(([, page]) => page >= from && page <= to).map(([ordinal]) => ordinal);
      assert.ok(ofStretch.length > 700 && ofStretch.every((ordinal) => ordinal >= stretch.first && ordinal <= stretch.last), JSON.stringify([from, to, ofStretch.length]));
      await overwrite(sink, (content) => `overlay(${content} PLACING decode(repeat('5a', 8192 * $2::integer), 'hex') FROM $1::integer * 8192 + 1)`, [from, to - from + 1]);
      for (const ordinal of ofStretch) isLost.add(ordinal);
      statements = 0;
      const beganAt = performance.now();
      const ofStretchShown = await repository.search({ actorId: "person-0", order: "newestFirst", afterOrdinal: stretch.last + 60, limit: 50 });
      context.diagnostic(`a page over ${String(ofStretch.length)} lost entries took ${String(statements)} statements and ${(performance.now() - beganAt).toFixed(0)} ms`);
      assert.deepEqual(places(ofStretchShown), expected(down(stretch.last + 40, people, 50)));
      assert.equal(ofStretchShown.completeness.comparison, "compared");
    } finally {
      await drop();
    }
  });

  test("an index that leads behind the end of its table is named, and none is for a damaged entry of a table, whatever PostgreSQL says of both", async () => {
    const { runtime, drop, ask, overwrite } = await filled(2_000);
    try {
      // The index of a longer table with the same entries: each stands behind where the shorter one ends.
      await ask(`CREATE TABLE longer WITH (autovacuum_enabled = false) AS SELECT * FROM ${source}`);
      await ask("INSERT INTO longer SELECT * FROM longer");
      await ask("DELETE FROM longer");
      await ask(`INSERT INTO longer SELECT * FROM ${source}`);
      await ask("CREATE INDEX of_longer ON longer (hosting_process_instance_id, ordinal)");
      await ask("SELECT * FROM pg_buffercache_evict_relation('of_longer'::regclass)");
      const index = `${source}_host_ordinal_idx`;
      await overwrite(index, () => "pg_read_binary_file(pg_relation_filepath('of_longer'::regclass))");
      const [table] = await ask("SELECT pg_relation_filepath($1::regclass) AS path", [source]);
      await assert.rejects(runtime.transaction(async (session) => {
        for (const way of ["seqscan", "bitmapscan"]) await session.query({ text: `SET LOCAL enable_${way} = off` });
        await session.query({ text: `SELECT ordinal FROM ${source} WHERE hosting_process_instance_id = convert_to('instance-7', 'UTF8') ORDER BY ordinal` });
      }), (error: Error & { code?: string }) => error.code === "XX001" && error.message.includes(`"${String(table!.path)}"`), "PostgreSQL names the table");

      // The header of one entry says that a transaction stored it which the database never had. The page is as sound as before, with a checksum of its own.
      await ask("CREATE EXTENSION pageinspect");
      const damaged = 500;
      const [place] = await ask(`SELECT (ctid::text::point)[0]::integer AS page, (ctid::text::point)[1]::integer AS item FROM ${sink} WHERE ordinal = $1`, [damaged]);
      await overwrite(sink, (content) => `(
        WITH file AS MATERIALIZED (SELECT ${content} AS bytes), stored AS MATERIALIZED (SELECT substring(bytes FROM $1::integer * 8192 + 1 FOR 8192) AS page FROM file),
          item AS (SELECT lp_off::integer AS header FROM stored, heap_page_items(stored.page) WHERE lp = $2::integer),
          changed AS MATERIALIZED (SELECT set_byte(overlay(page PLACING decode('f0f0f0f0', 'hex') FROM header + 1), header + 21, get_byte(page, header + 21) & 252) AS page FROM stored, item),
          summed AS (SELECT page, page_checksum(page, $1::integer)::integer AS checksum FROM changed)
        SELECT overlay(bytes PLACING set_byte(set_byte(page, 8, checksum & 255), 9, (checksum >> 8) & 255) FROM $1::integer * 8192 + 1) FROM file, summed)`, [place!.page, place!.item]);
      await assert.rejects(ask(`SELECT event_json FROM ${sink} WHERE ordinal = $1`, [damaged]), { code: "58P01", message: "could not access status of transaction 4042322160" });

      assert.deepEqual(await checked(runtime), {
        entries: 2_000, damaged: 1, missing: 0, unmarked: 0, isLate: false, isCompared: true, indexLosses: [{ index, table: source, entries: null }], uncountedTables: [sink],
      });
    } finally {
      await drop();
    }
  });
}
