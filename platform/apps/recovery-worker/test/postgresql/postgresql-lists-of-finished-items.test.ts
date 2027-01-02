/** What recovery's lists read: every poll repeats them, so it follows the items that are open and never the ones that are finished. */
import assert from "node:assert/strict";
import { after, before, test } from "node:test";

import { DefinitionsRecoveryFamily, PostgresqlDefinitionsRecoveryCandidateSource } from "@bpmn-lean/platform-definitions";
import { OperatePostgresqlRecoveryFamily, PostgresqlOperateRecoveryCandidateSource, PostgresqlProcessInstanceRepository } from "@bpmn-lean/platform-operate";
import type { PostgresqlQuery, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { dueReadingsSql, longestUnreadSql, unsettledReadingsSql, withoutAttemptSql } from "@bpmn-lean/platform-recovery-runtime";
import { PostgresqlWorkRecoveryCandidateSource, WorkPostgresqlRecoveryFamily } from "@bpmn-lean/platform-work";

import { seedInPortions } from "../../../../foundation/postgresql-runtime/test/support/seed-in-portions.ts";
import { completedPage, firstPage, pageOf, registration } from "../../../../modules/operate/test/execution-publication-fixture.ts";
import { occurrenceFirstPage, occurrenceSecondPage } from "../../../../modules/operate/test/flow-node-occurrence-fixture.ts";
import { forgetReadings, observeExecution, observeOccurrence } from "../../../../modules/operate/test/postgresql/postgresql-projection-fixture.ts";
import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const [running, few, many] = [20, 3_000, 12_000];

if (baseUrl === undefined) {
  test("what recovery's lists read requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const { runtime, createMigrated, drop } = migratedDatabase(baseUrl, "lists-of-finished");
  before(async () => {
    await createMigrated();
  });
  after(drop);

  const p = "bpmn_platform";
  const bytes = (text: string) => `convert_to(${text}, 'UTF8')`;
  const id = (prefix: string) => bytes(`'${prefix}' || md5(number::text)`);
  const numbers = "generate_series($1::bigint, $2::bigint) AS number";

  /** Writes the rows `first` to `last` without the checks between the tables. */
  const fill = async (first: number, last: number, text: string) => {
    await seedInPortions({ first, last }, async (from, to) => {
      await runtime.transaction(async (session) => {
        await session.query({ text: "SET LOCAL session_replication_role = replica" });
        await session.query({ text, values: [from, to] });
      });
    });
  };
  const operateTables = ["process_instances", "execution_publications", "flow_node_occurrence_publications", "step_contributions", "flow_node_occurrences"]
    .map((name) => `${p}.operate_${name}`);
  /** One instance that ended, one whose steps were not read to its end, and one that runs, as recovery's own steps store them, after an update: without a reading. */
  const observeSources = async () => {
    const instances = new PostgresqlProcessInstanceRepository(runtime);
    for (const [name, isEnded] of [["ended", true], ["unfinished", true], ["running", false]] as const) {
      const [instance, locator] = [{ processInstanceId: name, definition: registration.instance.definition }, `locator:${name}`];
      const started = { ordinal: await instances.recordConfirmed({ instance, locator }), instance, locator, observation: "active" as const };
      await observeExecution(runtime, started, pageOf(firstPage(), name));
      await observeOccurrence(runtime, started, pageOf(occurrenceFirstPage(), name));
      if (!isEnded) continue;
      await observeExecution(runtime, started, pageOf(completedPage(), name));
      if (name === "ended") await observeOccurrence(runtime, started, pageOf(occurrenceSecondPage(), name));
    }
    await forgetReadings(runtime);
  };
  const copyInstances = async (source: "ended" | "running", first: number, last: number) => {
    for (const table of operateTables) {
      const key = table.endsWith("_occurrences") ? "hosting_process_instance_id" : "process_instance_id";
      const [{ names } = {}] = (await runtime.query({
        text: `SELECT string_agg(quote_ident(column_name), ', ') AS names FROM information_schema.columns
          WHERE table_schema || '.' || table_name = $1 AND column_name <> ALL (ARRAY['ordinal', 'population_ordinal', 'process_instance_id', 'hosting_process_instance_id'])`,
        values: [table],
      })).rows;
      const [ordinal, value] = table === operateTables[0] ? ["population_ordinal, ", "number, "] : ["", ""];
      await fill(first, last, `
        INSERT INTO ${table} (${key}, ${ordinal}${String(names)}) SELECT ${id("i-")}, ${value}${String(names)}
        FROM ${table} CROSS JOIN ${numbers} WHERE ${key} = ${bytes(`'${source}'`)}`);
    }
  };
  const digest = `'${"a".repeat(64)}'`;
  /** The finished items of the families that have a table of their own. */
  const finished: Readonly<Record<string, string>> = {
    confirmed_process_instances: `(process_instance_id, public_instance_json, work_locator, state, operate_pending, work_pending)
      SELECT ${id("i-")}, 'x', ${bytes("'l'")}, 'confirmed', false, false`,
    message_start_publications: `(publication_id, process_id, version, source_kind, source_id, source_sha256, source_byte_length, semantic_profile,
        start_capabilities_json, message_start_event_id, message_interface_id, message_interface_operation_id, message_id, process_instance_id,
        command_id, workflow_id, intent_protocol, intent_sha256, state, confirmation_stored)
      SELECT ${id("p-")}, ${bytes("'process'")}, 1, 'bpmnSource', ${bytes("'source'")}, ${digest}, 1, ${bytes("'profile'")}, 'x', ${bytes("'Start'")},
        ${bytes("'Interface'")}, ${bytes("'Operation'")}, ${bytes("'Message'")}, ${id("i-")}, ${id("c-")}, ${id("w-")}, ${bytes("'protocol'")}, ${digest}, 'accepted', true`,
    work_processes: `(process_instance_id, public_instance_json, work_locator, observation, population_ordinal)
      SELECT ${id("i-")}, 'x', ${bytes("'l'")}, 'closed', number`,
    work_completions: `(action_id, actor_id, hosting_process_instance_id, task_process_instance_id, element_id, activation, claim_generation,
        binding_json, state, result_json, submission_started_at)
      SELECT ${id("a-")}, ${bytes("'actor'")}, ${id("i-")}, ${id("i-")}, ${bytes("'Task'")}, 1, 1, 'x', 'committed', 'x', clock_timestamp()`,
    // Each was read after its action, or the look that deleted its reading ended what was owed for it.
    work_audit_outbox: `(ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id, reading_owed)
      SELECT number, ${id("e-")}, ${id("a-")}, 'committed', 'x', true, ${id("i-")}, false`,
    operate_incident_actions: `(action_id, actor_id, hosting_process_instance_id, incident_process_instance_id, incident_element_id,
        incident_activation, incident_generation, action_kind, binding_json, state, result_json)
      SELECT ${id("a-")}, ${bytes("'actor'")}, ${id("i-")}, ${id("i-")}, ${bytes("'Task'")}, 1, 1, 'retryIncident', 'x', 'committed', 'x'`,
    operate_incident_action_audit_outbox: `(ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id, reading_owed)
      SELECT number, ${id("e-")}, ${id("a-")}, 'committed', 'x', true, ${id("i-")}, false`,
  };
  const finish = async (first: number, last: number) => {
    await copyInstances("ended", first, last);
    for (const [table, insert] of Object.entries(finished)) await fill(first, last, `INSERT INTO ${p}.${table} ${insert} FROM ${numbers}`);
    for (const table of [...operateTables, ...Object.keys(finished).map((name) => `${p}.${name}`)]) await runtime.query({ text: `VACUUM (ANALYZE) ${table}` });
  };

  const operate = (family: OperatePostgresqlRecoveryFamily) => (over: PostgresqlRuntime) => {
    const source = new PostgresqlOperateRecoveryCandidateSource(over);
    return async () => await source.listCandidateKeys(family, 1_000);
  };
  const histories = (over: PostgresqlRuntime) => {
    const source = new PostgresqlOperateRecoveryCandidateSource(over);
    return async () => await source.listHistories(1_000);
  };
  const wished = (over: PostgresqlRuntime) => {
    const source = new PostgresqlOperateRecoveryCandidateSource(over);
    return async () => await source.listWished();
  };
  const work = (family: WorkPostgresqlRecoveryFamily) => (over: PostgresqlRuntime) => {
    const source = new PostgresqlWorkRecoveryCandidateSource(over);
    return async () => await source.listCandidateKeys(family, 1_000);
  };
  const definitions = (family: DefinitionsRecoveryFamily) => (over: PostgresqlRuntime) => {
    const source = new PostgresqlDefinitionsRecoveryCandidateSource(over);
    return async () => await source.listCandidateKeys(family, 1_000);
  };
  const { StepStatistics, IncidentAction, IncidentAudit } = OperatePostgresqlRecoveryFamily;
  /** Each list with the number of items it finds beside the finished ones. */
  const lists = {
    "histories to be read on": [1, histories],
    "instances wished for": [1, wished],
    "step statistics": [0, operate(StepStatistics)],
    "instances with news": [running + 1, (over: PostgresqlRuntime) => async () => (await over.query({ text: withoutAttemptSql(dueReadingsSql("news"), "instances.reading") })).rows],
    "instances to be read again": [0, (over: PostgresqlRuntime) => async () => (await over.query({ text: withoutAttemptSql(dueReadingsSql("again"), "instances.reading") })).rows],
    "instances without an answer": [0, (over: PostgresqlRuntime) => async () => (await over.query({ text: unsettledReadingsSql("instances.reading"), values: [1] })).rows],
    "instances unread for longest": [0, (over: PostgresqlRuntime) => async () => (await over.query({ text: longestUnreadSql("instances.reading"), values: [1] })).rows],
    "incident actions": [0, operate(IncidentAction)],
    "incident actions without an answer": [0, (over: PostgresqlRuntime) => { const source = new PostgresqlOperateRecoveryCandidateSource(over); return async () => await source.listUnansweredActions(300_000); }],
    "incident audit": [0, operate(IncidentAudit)],
    completions: [0, work(WorkPostgresqlRecoveryFamily.WorkCompletion)],
    "completions without an answer": [0, (over: PostgresqlRuntime) => { const source = new PostgresqlWorkRecoveryCandidateSource(over); return async () => await source.listUnansweredCompletions(300_000); }],
    "work audit": [0, work(WorkPostgresqlRecoveryFamily.WorkAudit)],
    "confirmed registrations": [0, definitions(DefinitionsRecoveryFamily.ConfirmedRegistration)],
    "direct starts": [0, definitions(DefinitionsRecoveryFamily.DirectStart)],
    "Message starts": [0, definitions(DefinitionsRecoveryFamily.MessageStart)],
  } as const;

  /** How many pages of the database the statements of `list` read, of its first page and of the one that goes on after it. */
  const pagesRead = async ([found, list]: readonly [number, (over: PostgresqlRuntime) => () => Promise<Readonly<{ length: number }>>]): Promise<number> => {
    const asked: PostgresqlQuery[] = [];
    const ask = list({ query: async (query: PostgresqlQuery) => { asked.push(query); return await runtime.query(query); } } as unknown as PostgresqlRuntime);
    for (let turn = 0; turn < 2; turn += 1) assert.equal((await ask()).length, found);
    let pages = 0;
    for (const query of asked) {
      const { rows: [row] } = await runtime.query({ ...query, text: `EXPLAIN (ANALYZE, BUFFERS, FORMAT JSON) ${query.text}` });
      const [{ Plan: plan }] = row!["QUERY PLAN"] as [{ Plan: Readonly<Record<string, unknown>> }];
      pages += Number(plan["Shared Hit Blocks"]) + Number(plan["Shared Read Blocks"]);
    }
    return pages;
  };

  test("no list reads more once four times as many items are finished", async (context) => {
    await observeSources();
    await finish(4, few);
    await copyInstances("running", many + 1, many + running);
    const read = async () => {
      // Two pages are open, and the one of the instance that ended needs no reading.
      await runtime.query({
        text: `INSERT INTO ${p}.operate_reading_wishes SELECT ${bytes("id")}, floor(extract(epoch FROM clock_timestamp()) * 1000)::bigint
          FROM unnest(ARRAY['ended', 'running']) AS id ON CONFLICT (process_instance_id) DO UPDATE SET asked_at_epoch_ms = excluded.asked_at_epoch_ms`,
      });
      return Object.fromEntries(await Promise.all(Object.entries(lists).map(async ([name, list]) => [name, await pagesRead(list)] as const)));
    };
    // The running ones came after the statistics of the tables were taken.
    for (const table of operateTables) await runtime.query({ text: `VACUUM (ANALYZE) ${table}` });
    const before = await read();
    await finish(few + 1, many);
    const after = await read();
    context.diagnostic(JSON.stringify({ evidence: "lists-of-finished-items", running, finished: [few, many], pagesRead: { before, after } }));
    for (const [name, pages] of Object.entries(after)) {
      assert.ok(pages <= before[name]! * 1.5 + 20, `${name} read ${String(before[name])} pages beside ${String(few)} finished items and ${String(pages)} beside ${String(many)}`);
    }
  });

  test("the actions of one instance are read once at each look, however many it has", async (context) => {
    const [fewest, most] = [2_500, 10_000];
    const undecided = async (first: number, last: number) => {
      await fill(first, last, `INSERT INTO ${p}.operate_incident_actions (action_id, actor_id, hosting_process_instance_id, incident_process_instance_id, incident_element_id,
          incident_activation, incident_generation, action_kind, binding_json, state, result_json)
        SELECT ${id("open-")}, ${bytes("'actor'")}, ${bytes("'silent'")}, ${bytes("'silent'")}, ${bytes("'Task'")}, 1, 1, 'retryIncident', repeat('x', 400), 'reserved', NULL FROM ${numbers}`);
      await fill(first, last, `INSERT INTO ${p}.operate_incident_action_audit_outbox (ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id, reading_owed)
        SELECT 1000000 + number, ${id("open-e-")}, ${id("open-")}, 'reserved', 'x', true, ${bytes("'silent'")}, false FROM ${numbers}`);
      await runtime.query({ text: `VACUUM (ANALYZE) ${p}.operate_incident_actions, ${p}.operate_incident_action_audit_outbox` });
      const { rows: [counted] } = await runtime.query({ text: `SELECT count(*)::int AS open FROM ${p}.operate_incident_actions WHERE state = 'reserved'` });
      assert.equal(counted!.open, last);
    };
    const readAll = async () => {
      const began = performance.now();
      const pages = await pagesRead([3, operate(IncidentAction)]);
      return { pages, ms: Math.round(performance.now() - began) };
    };
    await undecided(1, fewest);
    const before = await readAll();
    await undecided(fewest + 1, most);
    const after = await readAll();
    context.diagnostic(JSON.stringify({ evidence: "actions-of-one-instance", undecided: [fewest, most], before, after }));
    // Four times as many take four times the pages. Were each compared with the others, they would take sixteen times as many.
    assert.ok(after.pages <= before.pages * 4.5 + 20, `${String(before.pages)} pages with ${String(fewest)} actions and ${String(after.pages)} with ${String(most)}`);
  });
}
