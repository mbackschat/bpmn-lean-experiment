/** What a look at the action history finds of damage done beneath the product, whether it shows the damaged event or not. */
import assert from "node:assert/strict";
import { after, before, test } from "node:test";

import {
  AuditStoredValueError,
  AuditStreamUnavailableError,
  IncidentAuditStoredValueError,
  IncidentAuditStreamUnavailableError,
} from "@bpmn-lean/platform-audit";

import { incidentItem, workItem } from "../support/audit-repository-contract.ts";
import type { AuditRepositoryHarness } from "../support/audit-repository-contract.ts";
import { createHarness, createOwnDatabase, storedStreams } from "../support/postgresql-audit-harness.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const limits = { maxEvents: 10, maxStoredBytes: 100_000 };

/** `passing` shows the first of three events and not the damaged second, `filtering` selects by the person, `showing` returns all. */
const streams = [
  {
    ...storedStreams.work, name: "task actions", unavailable: AuditStreamUnavailableError, contradicted: AuditStoredValueError,
    actor: "actor",
    passing: ({ work }: AuditRepositoryHarness) => work.search({ actorId: "actor", limit: 1 }),
    filtering: ({ work }: AuditRepositoryHarness) => work.search({ actorId: "actor", limit: 1 }),
    showing: ({ work }: AuditRepositoryHarness) => work.snapshotHostingProcessInstance("host", limits),
  },
  {
    ...storedStreams.incident, name: "operator actions", unavailable: IncidentAuditStreamUnavailableError, contradicted: IncidentAuditStoredValueError,
    actor: "operator",
    passing: ({ incident }: AuditRepositoryHarness) => incident.search({ limit: 1 }),
    filtering: ({ incident }: AuditRepositoryHarness) => incident.search({ actorId: "operator", limit: 1 }),
    showing: ({ incident }: AuditRepositoryHarness) => incident.snapshotHostingProcessInstance("host", limits),
  },
] as const;

if (baseUrl === undefined) {
  test("damage to the action history requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  let database: Awaited<ReturnType<typeof createOwnDatabase>>;
  before(async () => { database = await createOwnDatabase(baseUrl); });
  after(async () => { await database.drop(); });
  const run = async (text: string) => await database.runtime.query({ text });

  /** Three delivered events of each stream, damaged by `statements`. */
  const damagedBy = async (statements: readonly string[]): Promise<AuditRepositoryHarness> => {
    const harness = await createHarness(database.runtime, { limitMs: 100, intervalMs: 50 });
    for (const ordinal of [1, 2, 3]) {
      await harness.publishWork(workItem(ordinal));
      await harness.work.record(workItem(ordinal));
      await harness.publishIncident(incidentItem(ordinal));
      await harness.incident.record(incidentItem(ordinal));
    }
    for (const text of statements) assert.notEqual((await run(text)).rowCount, 0, text);
    return harness;
  };

  test("undamaged histories are shown", async () => {
    const harness = await damagedBy([]);
    for (const { passing, filtering, showing } of streams) for (const look of [passing, filtering, showing]) await look(harness);
  });

  for (const stream of streams) {
    const { name, source, sink, sourceHead, sinkHead, sinkOutcome, unavailable, contradicted, passing, filtering, showing } = stream;

    test(`${name}: an event changed or deleted in one table is found by a look that does not show it`, async () => {
      for (const statement of [
        ...[source, sink].flatMap((table) => [
          `UPDATE ${table} SET event_json = event_json || ' ' WHERE ordinal = 2`,
          `UPDATE ${table} SET event_id = 'another'::bytea WHERE ordinal = 2`,
          `UPDATE ${table} SET ${table === sink ? sinkOutcome : "action_outcome"} = 'rejected' WHERE ordinal = 2`,
          `DELETE FROM ${table} WHERE ordinal = 2`,
        ]),
        `UPDATE ${sink} SET action_id = 'another'::bytea WHERE ordinal = 2`,
      ]) await assert.rejects(passing(await damagedBy([statement])), unavailable, statement);
    });

    test(`${name}: an event deleted from the middle of both tables is found by a look that does not show it`, async () => {
      const harness = await damagedBy([source, sink].map((table) => `DELETE FROM ${table} WHERE ordinal = 2`));
      await assert.rejects(passing(harness), unavailable);
    });

    test(`${name}: an event text changed alike in both tables is found by a look that filters by it and by one that shows it`, async () => {
      const harness = await damagedBy([source, sink].map((table) =>
        `UPDATE ${table} SET event_json = replace(event_json, '"actorId":"${stream.actor}"', '"actorId":"another"') WHERE ordinal = 2`));
      await assert.rejects(filtering(harness), contradicted);
      await assert.rejects(showing(harness), contradicted);
    });

    test(`${name}: a column changed alone is found by a look that filters by it and by one that shows it`, async () => {
      const harness = await damagedBy([`UPDATE ${sink} SET actor_id = 'another'::bytea WHERE ordinal = 2`]);
      await assert.rejects(filtering(harness), contradicted);
      await assert.rejects(showing(harness), contradicted);
    });

    test(`${name}: a table put back from an older copy is found with its head and without it`, async () => {
      for (const [table, head] of [[source, sourceHead], [sink, sinkHead]] as const) {
        const older = `DELETE FROM ${table} WHERE ordinal = 3`;
        for (const statements of [[older], [older, `UPDATE ${head} SET head = 2`]]) {
          await assert.rejects(passing(await damagedBy(statements)), unavailable, String(statements));
        }
      }
    });
  }

  // The last test, since it leaves tables without their keys, which alone forbid this state.
  test("an event that stands twice hides none that is missing", async () => {
    const harness = await damagedBy([]);
    for (const { source, sink, unavailable, passing, showing } of streams) {
      const refused = async (state: string) => {
        for (const look of [passing, showing]) await assert.rejects(look(harness), unavailable, `${sink}: ${state}`);
      };
      const double = async (table: string) => { await run(`INSERT INTO ${table} SELECT * FROM ${table} WHERE ordinal = 1`); };
      for (const table of [source, sink]) {
        await run(`DO $$ DECLARE name text; BEGIN
          FOR name IN SELECT conname FROM pg_constraint WHERE conrelid = '${table}'::regclass AND contype IN ('p', 'u') LOOP
            EXECUTE format('ALTER TABLE ${table} DROP CONSTRAINT %I', name);
          END LOOP; END $$`);
        await run(`DELETE FROM ${table} WHERE ordinal = 2`);
      }
      await double(sink);
      await refused("twice where it is delivered to");
      await double(source);
      await refused("twice in both");
      await run(`DELETE FROM ${sink} WHERE ordinal = 1 AND ctid <> (SELECT min(ctid) FROM ${sink} WHERE ordinal = 1)`);
      await refused("twice where it comes from");
    }
  });
}
