/** How PostgreSQL reads one page of a long history: the records of the batches it reads, however long the history is. */
import assert from "node:assert/strict";
import { after, before, test } from "node:test";

import { publicationIdentityForPublicProcessInstance, serializeCanonicalExecutionPublicationValue } from "@bpmn-lean/platform-contracts";
import { PostgresqlExecutionProjectionReader, PostgresqlProcessInstanceRepository } from "@bpmn-lean/platform-operate";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { seedInPortions } from "../../../../foundation/postgresql-runtime/test/support/seed-in-portions.ts";
import { processPublication } from "../../../../modules/operate/test/support/process-instance-repository-contract.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
/** Each instance has so many batches of so many records. One of them is not stored: its revisions are a gap. */
const [batches, perBatch, lost] = [2_000, 10, 1_500];
const head = batches * perBatch;
const records = "operate_execution_publication_records";

type PlanNode = Readonly<{
  "Node Type": string; "Relation Name"?: string; "Actual Rows": number; "Actual Loops": number; "Rows Removed by Filter"?: number; Plans?: readonly PlanNode[];
}>;
/** The scans of a plan that ran, each with its table and the rows it looked at. */
const scansOf = (node: PlanNode): readonly (readonly [string, string, number])[] => [
  ...node["Relation Name"] === undefined || node["Actual Loops"] === 0 ? []
    : [[node["Relation Name"], node["Node Type"], (node["Actual Rows"] + (node["Rows Removed by Filter"] ?? 0)) * node["Actual Loops"]] as const],
  ...(node.Plans ?? []).flatMap(scansOf),
];

if (baseUrl === undefined) {
  test("the plans of a history page require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const database = migratedDatabase(baseUrl, "history-plans");
  const { runtime } = database;

  async function insert(table: string, columns: string, rows: readonly (readonly unknown[])[]): Promise<void> {
    await seedInPortions({ first: 0, last: rows.length - 1, rowsEach: 10 }, async (first, last) => {
      const portion = rows.slice(first, last + 1);
      let place = 0;
      const places = portion.map((row) => `(${row.map(() => `$${String(place += 1)}`).toString()})`);
      await runtime.query({ text: `INSERT INTO bpmn_platform.${table} (${columns}) VALUES ${places.toString()}`, values: portion.flat() });
    });
  }

  /** Registers the instance of `id` and stores its history as recovery writes it, without the state at its head. */
  async function store(id: string): Promise<void> {
    const publication = processPublication(id);
    await new PostgresqlProcessInstanceRepository(runtime).recordConfirmed(publication);
    const text = (value: unknown) => new TextDecoder().decode(serializeCanonicalExecutionPublicationValue(value));
    const key = Buffer.from(id);
    await insert("operate_execution_publications", "process_instance_id, identity_json, status, head_revision, producer_head_revision",
      [[key, text(publicationIdentityForPublicProcessInstance(publication.instance)), "healthy", head, head]]);
    await insert("operate_execution_history_gaps", "process_instance_id, after_revision, through_revision, noticed_at_epoch_ms, early",
      [[key, lost * perBatch, (lost + 1) * perBatch, 1, false]]);
    const history = Array.from({ length: batches }, (_, number) => number * perBatch).filter((from) => from !== lost * perBatch).map((fromRevision) => ({
      commandId: `command-${String(fromRevision)}`, fromRevision, throughRevision: fromRevision + perBatch,
      transitions: Array.from({ length: perBatch }, (_, index) => ({
        revision: fromRevision + index + 1, element: "Task_1", sourceType: "userTask",
        role: index === 0 ? { kind: "input", input: "command" } : { kind: "arrive", flow: "Flow_1" },
      })),
    }));
    await insert("operate_execution_publication_batches", "process_instance_id, from_revision, through_revision, command_id, batch_json",
      history.map((batch) => [key, batch.fromRevision, batch.throughRevision, Buffer.from(batch.commandId), text(batch)]));
    await insert(records, "process_instance_id, revision, batch_from_revision, record_json", history.flatMap((batch) =>
      batch.transitions.map((transition) => [key, transition.revision, batch.fromRevision, text(transition)])));
  }

  before(async () => {
    await database.createMigrated();
    for (const id of ["asked", "beside"]) await store(id);
    await runtime.query({ text: "ANALYZE" });
  });
  after(async () => { await database.drop(); });

  /** What PostgreSQL knows of the sizes and contents of the tables, and that forgotten, as after a restore. */
  const statistics: Readonly<Record<string, string>> = {
    "with statistics": "SELECT 1",
    "without statistics": `
      WITH forgotten AS (DELETE FROM pg_statistic WHERE starelid IN (SELECT oid FROM pg_class WHERE relnamespace = 'bpmn_platform'::regnamespace AND relkind = 'r'))
      UPDATE pg_class SET relpages = 0, reltuples = -1, relallvisible = 0 WHERE relnamespace = 'bpmn_platform'::regnamespace AND relkind = 'r'`,
  };

  /** `query` explained after `setting`, which is undone. */
  const explain = async ({ text, values = [] }: PostgresqlQuery, setting: string): Promise<PlanNode> => await runtime.withDedicatedSession(async (session) => {
    await session.query({ text: "BEGIN" });
    try {
      await session.query({ text: setting });
      const { rows: [row] } = await session.query({ text: `EXPLAIN (ANALYZE, BUFFERS, FORMAT JSON) ${text}`, values });
      return (row as { "QUERY PLAN": [{ Plan: PlanNode }] })["QUERY PLAN"][0].Plan;
    } finally {
      await session.query({ text: "ROLLBACK" });
    }
  });

  type Reading = Readonly<{
    /** The rows the statement answers: those of the records it reads, and one where it reads none. */
    rows: number;
    /** The records looked at, where the plan settles that: of a page one more, the first record after the gap. */
    records?: number;
    registrations: number;
    kind: "available" | "unavailable";
    read: (reader: PostgresqlExecutionProjectionReader) => Promise<Readonly<{ kind: unknown; cause?: unknown }>>;
  }>;
  const { definition, processInstanceId } = publicationIdentityForPublicProcessInstance(processPublication("asked").instance);
  // Without the state at its head the history is not current; a row that was not stored as recovery stores it would be told as damage.
  const reads: Readonly<Record<string, Reading>> = {
    "at the head": { rows: 1, records: 1, registrations: 1, kind: "unavailable", read: async (reader) => await reader.page("asked", { afterRevision: head }) },
    "in the middle": {
      rows: 50 * perBatch, records: 50 * perBatch + 1, registrations: 1, kind: "unavailable",
      read: async (reader) => await reader.page("asked", { afterRevision: head / 4 }),
    },
    // What an export tells before it answers: one row, whatever the length. It counts the records, which no plan has to fetch.
    "for the export": { rows: 1, registrations: 1, kind: "unavailable", read: async (reader) => await reader.export("asked") },
    "for a portion of the export": {
      rows: 100 * perBatch, records: 100 * perBatch, registrations: 0, kind: "available",
      read: async (reader) => await reader.exportPortion({ definition, processInstanceId, headRevision: head }, 0),
    },
  };

  for (const [name, { rows: answered, records: looked, registrations, kind, read }] of Object.entries(reads)) {
    test(`${name}: of the records only those of the batches read are looked at`, async (context) => {
      const sent: PostgresqlQuery[] = [];
      const over = { query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => { sent.push(query); return await runtime.query<Row>(query); } } as unknown as PostgresqlRuntime;
      const answer = await read(new PostgresqlExecutionProjectionReader({ runtime: over, maxAgeMs: 60_000 }));
      assert.deepEqual([answer.kind, answer.cause, sent.length], [kind, undefined, 1]);
      for (const [known, setting] of Object.entries(statistics)) {
        const plan = await explain(sent[0]!, setting);
        const scans = scansOf(plan);
        const of = (table: string) => scans.filter(([relation]) => relation === table);
        const lookedAt = (table: string) => of(table).reduce((sum, [, , rows]) => sum + rows, 0);
        context.diagnostic(`${known}: ${String(scans)}`);
        // One row says what is said of the instance, also where no record is answered.
        assert.equal(plan["Actual Rows"], answered, known);
        if (looked !== undefined) assert.equal(lookedAt(records), looked, known);
        // The instance's own registration is looked up, and counting them would scan the table a second time.
        assert.equal(of("operate_process_instances").length, registrations, known);
        if (name === "at the head") assert.equal(lookedAt("operate_execution_publication_batches"), 0, known);
      }
    });
  }
}
