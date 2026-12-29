/** A measurement, never to be merged: what each poll of the recovery families costs once 73,000 instances have ended. */
import { execFileSync } from "node:child_process";
import { after, before, test } from "node:test";

import { DefinitionsRecoveryFamily, PostgresqlDefinitionsRecoveryCandidateSource } from "@bpmn-lean/platform-definitions";
import { OperatePostgresqlRecoveryFamily, PostgresqlOperateRecoveryCandidateSource, PostgresqlProcessInstanceRepository } from "@bpmn-lean/platform-operate";
import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { PostgresqlWorkRecoveryCandidateSource, WorkPostgresqlRecoveryFamily } from "@bpmn-lean/platform-work";

import { completedPage, firstPage, pageOf, registration } from "../../../../modules/operate/test/execution-publication-fixture.ts";
import { occurrenceFirstPage, occurrenceSecondPage } from "../../../../modules/operate/test/flow-node-occurrence-fixture.ts";
import { observeExecution, observeOccurrence } from "../../../../modules/operate/test/postgresql/postgresql-projection-fixture.ts";
import { snapshotDatabase } from "./support/snapshot-lists.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const part = process.env.BPMN_PROBE_PART;
const [ended, running, stepsTimes] = [73_000, 1_000, 10];
const instance = "bpmn_platform.operate_process_instances";

if (baseUrl === undefined || part === undefined) {
  test("the probe needs a database and a part", { skip: "not a measurement" });
} else {
  const { runtime, create, migrate, drop } = snapshotDatabase(baseUrl, "probe-long-use");
  let patient: PostgresqlRuntime;
  const say = (line: string) => { process.stdout.write(`PROBE ${part} ${line}\n`); };
  const sql = async (text: string, values: readonly unknown[] = []) => (await patient.query({ text, values })).rows;

  before(async () => {
    await create();
    await migrate();
    const name = String((await runtime.query({ text: "SELECT current_database() AS name" })).rows[0]?.name);
    const url = new URL(baseUrl);
    url.pathname = `/${name}`;
    patient = createPostgresqlRuntime({
      connectionString: url.toString(), applicationName: "probe-patient", maxConnections: 4, connectionTimeoutMs: 2_000, idleTimeoutMs: 10_000,
      queryTimeoutMs: 40_000, statementTimeoutMs: 40_000, lockTimeoutMs: 2_000, idleInTransactionSessionTimeoutMs: 40_000,
    });
  });
  after(async () => {
    try { await patient.close(); } finally { await drop(); }
  });

  /** Writes without the checks between the tables, four at a time. */
  const fill = async (first: number, last: number, each: number, text: string) => {
    const from: number[] = [];
    for (let start = first; start <= last; start += each) from.push(start);
    await Promise.all(Array.from({ length: 4 }, async () => {
      for (let start = from.shift(); start !== undefined; start = from.shift()) {
        const values = [start, Math.min(last, start + each - 1)];
        await patient.transaction(async (session) => {
          await session.query({ text: "SET LOCAL session_replication_role = replica" });
          await session.query({ text, values });
        });
      }
    }));
  };
  const id = (prefix: string) => `convert_to('${prefix}' || md5(number::text), 'UTF8')`;
  const numbers = "generate_series($1::bigint, $2::bigint) AS number";

  const cool = async () => {
    await sql("CHECKPOINT");
    await sql("SELECT pg_buffercache_evict_all()");
    if (process.env.GITHUB_ACTIONS === "true") execFileSync("sudo", ["-n", "sh", "-c", "sync; echo 3 > /proc/sys/vm/drop_caches"]);
  };
  const settle = async (tables: readonly string[]) => {
    await sql("CREATE EXTENSION IF NOT EXISTS pg_buffercache");
    await Promise.all(tables.map(async (table) => await sql(`VACUUM (ANALYZE) ${table}`)));
    await sql("CHECKPOINT");
    const sizes = await sql(`SELECT relname, pg_table_size(oid)::bigint / 1048576 AS table_mb, pg_indexes_size(oid)::bigint / 1048576 AS indexes_mb, reltuples::bigint AS rows
      FROM pg_class WHERE oid = ANY ($1::regclass[])`, [tables]);
    for (const row of sizes) say(`size ${JSON.stringify(row)}`);
  };
  const explain = async (query: PostgresqlQuery) =>
    (await sql(`EXPLAIN (ANALYZE, BUFFERS) ${query.text}`, query.values ?? [])).map((row) => String(row["QUERY PLAN"]));

  /** Asks `ask` once over a cold database and five times over a warm one, and explains its dearest reading statement in both. */
  const measure = async (name: string, over: (runtime: PostgresqlRuntime) => () => Promise<{ length: number }>) => {
    const asked: { query: PostgresqlQuery; ms: number }[] = [];
    const timed = (session: PostgresqlSession): PostgresqlSession => ({
      query: async <Row extends PostgresqlRow = PostgresqlRow>(query: PostgresqlQuery) => {
        const from = performance.now();
        try { return await session.query<Row>(query); } finally { asked.push({ query, ms: performance.now() - from }); }
      },
    });
    const observed = {
      ...timed(patient), transaction: async <Result>(run: (session: PostgresqlSession) => Promise<Result>) =>
        await patient.transaction(async (session) => await run(timed(session))),
    } as unknown as PostgresqlRuntime;
    const ask = over(observed);
    const once = async () => {
      asked.length = 0;
      const from = performance.now();
      const { length } = await ask();
      return { ms: performance.now() - from, length };
    };
    const reading = () => [...asked].filter(({ query: { text } }) => !/\b(?:INSERT|UPDATE|DELETE)\b/u.test(text)).sort((left, right) => right.ms - left.ms)[0];
    try {
      for (const form of ["first", "continued"] as const) {
        await cool();
        const cold = await once();
        const warm = [];
        for (let turn = 0; turn < 3; turn += 1) warm.push(await once());
        const dearest = reading();
        say(`== ${name} ${form}: cold ${cold.ms.toFixed(0)} ms, warm ${warm.map(({ ms }) => ms.toFixed(1)).join(" / ")} ms, ${String(warm.at(-1)?.length)} keys, ` +
          `statements ${asked.map(({ ms }) => ms.toFixed(1)).join(" ")}`);
        if (dearest !== undefined && form === "continued") {
          await cool();
          const planned = await explain(dearest.query);
          say(`cold plan of ${name}: ${planned.filter((line) => /Buffers: shared|Execution Time/u.test(line)).slice(0, 1).concat(planned.slice(-1)).join(" ")}`);
          for (const line of await explain(dearest.query)) say(`  ${line}`);
        }
      }
    } catch (error: unknown) {
      say(`== ${name} failed: ${error instanceof Error ? error.message : String(error)}`);
    }
  };

  const operateTables = ["process_instances", "execution_publications", "flow_node_occurrence_publications", "step_contributions", "flow_node_occurrences"]
    .map((name) => `bpmn_platform.operate_${name}`);
  const seedOperate = async () => {
    const instances = new PostgresqlProcessInstanceRepository(runtime);
    for (const [name, isEnded] of [["source-ended", true], ["source-running", false]] as const) {
      const locator = `locator:${name}`;
      const of = { processInstanceId: name, definition: registration.instance.definition };
      const started = { ordinal: await instances.recordConfirmed({ instance: of, locator }), instance: of, locator, observation: "active" as const };
      await observeExecution(runtime, started, pageOf(firstPage(), name));
      await observeOccurrence(runtime, started, pageOf(occurrenceFirstPage(), name));
      if (!isEnded) continue;
      await observeExecution(runtime, started, pageOf(completedPage(), name));
      await observeOccurrence(runtime, started, pageOf(occurrenceSecondPage(), name));
    }
    for (const [source, first, last] of [["source-ended", 3, ended], ["source-running", ended + 1, ended + running]] as const) {
      for (const table of operateTables) {
        const names = String((await sql(`SELECT string_agg(quote_ident(column_name), ', ') AS names FROM information_schema.columns
          WHERE table_schema || '.' || table_name = $1 AND column_name <> ALL (ARRAY['ordinal', 'population_ordinal', 'process_instance_id',
            'hosting_process_instance_id', 'start_index', 'current_json'])`, [table]))[0]?.names);
        const steps = table.endsWith("_occurrences");
        const [own, value] = table === instance ? ["population_ordinal, ", "number, "]
          : steps ? ["start_index, ", `start_index + times * 10, `]
          // About the state of an instance with a few variables.
          : table.endsWith("execution_publications") ? ["current_json, ", "current_json || repeat(' ', 800), "] : ["", ""];
        const key = steps ? "hosting_process_instance_id" : "process_instance_id";
        await fill(first, last, steps ? 500 : 5_000, `
          INSERT INTO ${table} (${key}, ${own}${names}) SELECT ${id("i-")}, ${value}${names}
          FROM ${table} CROSS JOIN ${numbers}${steps ? ` CROSS JOIN generate_series(0, ${String(stepsTimes - 1)}) AS times` : ""}
          WHERE ${key} = convert_to('${source}', 'UTF8')`);
      }
    }
    await sql(`UPDATE bpmn_platform.operate_incident_snapshot_control SET population_head = ${String(ended + running)}`);
    await settle(operateTables);
  };
  const operate = (family: OperatePostgresqlRecoveryFamily, change?: (text: string) => string) => (observed: PostgresqlRuntime) => {
    const changed = change === undefined ? observed : {
      query: async (query: PostgresqlQuery) => {
        const text = change(query.text);
        if (text === query.text) throw new Error("the statement was not changed");
        return await observed.query({ ...query, text });
      },
    } as unknown as PostgresqlRuntime;
    const source = new PostgresqlOperateRecoveryCandidateSource(changed);
    return async () => await source.listCandidateKeys(family, 1_000, 15_000);
  };
  const { CommittedExecution, FlowNodeOccurrence, StepStatistics, IncidentSnapshot, IncidentAudit, IncidentAction } = OperatePostgresqlRecoveryFamily;

  if (part === "shipped") test("the shipped statements of the operate families", async () => {
    await seedOperate();
    for (const family of [FlowNodeOccurrence, CommittedExecution, StepStatistics]) await measure(family, operate(family));
    for (const family of [CommittedExecution, FlowNodeOccurrence] as const) {
      await measure(`${family} never read`, (observed) => {
        const source = new PostgresqlOperateRecoveryCandidateSource(observed);
        return async () => await source.listNeverRead(family);
      });
    }
    await measure(IncidentSnapshot, operate(IncidentSnapshot));
  });

  /** The instances that are open, or not counted for good, or whose stored `table` has a status that asks for more. */
  const unsettled = (table: string, settledStatuses: string) => (text: string) => text.replaceAll(`FROM ${instance} AS process`, `FROM (
      SELECT stored.process_instance_id, stored.observation, stored.population_ordinal, stored.unknown_to_engine_since_epoch_ms
      FROM (
        SELECT process_instance_id FROM ${instance} WHERE observation IN ('active', 'indeterminate')
        UNION SELECT process_instance_id FROM ${instance} WHERE NOT counted
        UNION SELECT process_instance_id FROM bpmn_platform.${table} WHERE status NOT IN (${settledStatuses})
      ) AS unsettled JOIN ${instance} AS stored USING (process_instance_id)
    ) AS process`);
  if (part === "cures") test("the possible cures", async () => {
    await seedOperate();
    const execution = unsettled("operate_execution_publications", "'healthy', 'released'");
    const steps = unsettled("operate_flow_node_occurrence_publications", "'healthy', 'lost'");
    await measure("form alone, steps", operate(FlowNodeOccurrence, steps));
    await measure("form alone, execution", operate(CommittedExecution, execution));
    const from = performance.now();
    await sql("CREATE INDEX probe_execution_idx ON bpmn_platform.operate_execution_publications (process_instance_id) WHERE status NOT IN ('healthy', 'released')");
    await sql("CREATE INDEX probe_steps_idx ON bpmn_platform.operate_flow_node_occurrence_publications (process_instance_id) WHERE status NOT IN ('healthy', 'lost')");
    say(`the two indexes of the statuses took ${(performance.now() - from).toFixed(0)} ms`);
    await measure("form and indexes, steps", operate(FlowNodeOccurrence, steps));
    await measure("form and indexes, execution", operate(CommittedExecution, execution));
    const then = performance.now();
    await sql(`CREATE INDEX probe_open_idx ON bpmn_platform.operate_flow_node_occurrences (hosting_process_instance_id) WHERE position('"terminal":"' in occurrence_json) = 0`);
    await sql("ANALYZE bpmn_platform.operate_flow_node_occurrences");
    say(`the index of open steps took ${(performance.now() - then).toFixed(0)} ms`);
    await measure("index of open steps alone", operate(FlowNodeOccurrence));
  });

  const p = "bpmn_platform";
  const sha = "'" + "a".repeat(64) + "'";
  const text = (value: string) => `convert_to(${value}, 'UTF8')`;
  const others: Readonly<Record<string, readonly [count: number, text: string]>> = {
    definition_versions: [4_000, `INSERT INTO ${p}.definition_versions (process_id, version, source_kind, source_id, source_sha256, source_byte_length, semantic_profile, start_capabilities_json)
      SELECT ${text("'process-' || number / 10")}, number % 10 + 1, 'bpmnSource', ${text("'source'")}, ${sha}, 100, ${text("'profile'")}, '{}' FROM ${numbers}`],
    definition_engine_registrations: [4_000, `INSERT INTO ${p}.definition_engine_registrations (process_id, version, state)
      SELECT ${text("'process-' || number / 10")}, number % 10 + 1, 'registered' FROM ${numbers}`],
    definition_timer_starts: [4_000, `INSERT INTO ${p}.definition_timer_starts (process_id, version, start_event_id, wanted, revision, set_by, set_at_epoch_ms, confirmed,
        begins_held, engine_state, engine_timer_json, next_due_epoch_ms, read_at_epoch_ms, needs_attention, writes)
      SELECT ${text("'process-' || number / 10")}, number % 10 + 1, 'Start', 'active', 1, 'default', 0, true, false,
        'active', '{}', 9000000000000, floor(extract(epoch FROM clock_timestamp()) * 1000)::bigint, false, 1 FROM ${numbers}`],
    confirmed_process_instances: [ended, `INSERT INTO ${p}.confirmed_process_instances (process_instance_id, public_instance_json, work_locator, state, operate_pending, work_pending)
      SELECT ${id("i-")}, repeat('x', 600), ${text("repeat('l', 60)")}, 'confirmed', false, false FROM ${numbers}`],
    message_start_publications: [ended, `INSERT INTO ${p}.message_start_publications (publication_id, process_id, version, source_kind, source_id, source_sha256, source_byte_length,
        semantic_profile, start_capabilities_json, message_start_event_id, message_interface_id, message_interface_operation_id, message_id, process_instance_id,
        command_id, workflow_id, intent_protocol, intent_sha256, state)
      SELECT ${id("p-")}, ${text("'process-1'")}, 1, 'bpmnSource', ${text("'source'")}, ${sha}, 100, ${text("'profile'")}, repeat('x', 200), ${text("'Start'")},
        ${text("'Interface'")}, ${text("'Operation'")}, ${text("'Message'")}, ${id("i-")}, ${id("c-")}, ${id("w-")}, ${text("'protocol'")}, ${sha}, 'accepted' FROM ${numbers}`],
    definition_schedules: [ended, `INSERT INTO ${p}.definition_schedules (process_id, version, schedule_id, source_kind, source_id, source_sha256, source_byte_length, semantic_profile,
        start_capabilities_json, timer_start_event_id, timer_duration_ms, activation_at, due_at, process_instance_id, host_schedule_id, configured_workflow_id_base,
        state, cleanup_complete, process_locator)
      SELECT ${text("'process-1'")}, 1, ${id("s-")}, 'bpmnSource', ${text("'source'")}, ${sha}, 100, ${text("'profile'")}, repeat('x', 200), ${text("'Start'")}, 1000,
        '2026-01-01T00:00:00.000Z', '2026-01-01T00:00:01.000Z', ${id("i-")}, ${id("h-")}, ${id("w-")}, 'started', true, ${text("repeat('l', 60)")} FROM ${numbers}`],
    work_processes: [ended + running, `INSERT INTO ${p}.work_processes (process_instance_id, public_instance_json, work_locator, observation, population_ordinal)
      SELECT ${id("i-")}, repeat('x', 600), ${text("repeat('l', 60)")}, CASE WHEN number <= ${String(ended)} THEN 'closed' ELSE 'active' END, number FROM ${numbers}`],
    work_completions: [ended, `INSERT INTO ${p}.work_completions (action_id, actor_id, hosting_process_instance_id, task_process_instance_id, element_id, activation, claim_generation,
        binding_json, state, result_json, submission_started_at)
      SELECT ${id("a-")}, ${text("'actor'")}, ${id("i-")}, ${id("i-")}, ${text("'Task'")}, 1, 1, repeat('x', 500), 'committed', repeat('x', 200), clock_timestamp() FROM ${numbers}`],
    work_audit_outbox: [ended * 3, `INSERT INTO ${p}.work_audit_outbox (ordinal, event_id, action_id, action_outcome, event_json, delivered)
      SELECT number, ${id("e-")}, ${id("a-")}, 'committed', repeat('x', 500), true FROM ${numbers}`],
    operate_incident_actions: [10_000, `INSERT INTO ${p}.operate_incident_actions (action_id, actor_id, hosting_process_instance_id, incident_process_instance_id, incident_element_id,
        incident_activation, incident_generation, action_kind, binding_json, state, result_json)
      SELECT ${id("a-")}, ${text("'actor'")}, ${id("i-")}, ${id("i-")}, ${text("'Task'")}, 1, 1, 'retryIncident', repeat('x', 500), 'committed', repeat('x', 200) FROM ${numbers}`],
    operate_incident_action_audit_outbox: [20_000, `INSERT INTO ${p}.operate_incident_action_audit_outbox (ordinal, event_id, action_id, action_outcome, event_json, delivered)
      SELECT number, ${id("e-")}, ${id("a-")}, 'committed', repeat('x', 500), true FROM ${numbers}`],
  };
  if (part === "others") test("the shipped statements of the other families", async () => {
    const filled = [];
    for (const [table, [count, insert]] of Object.entries(others)) {
      try {
        await fill(1, count, 5_000, insert);
        filled.push(`${p}.${table}`);
      } catch (error: unknown) {
        say(`== ${table} was not filled: ${error instanceof Error ? error.message : String(error)}`);
      }
    }
    await sql(`UPDATE ${p}.work_snapshot_control SET population_head = ${String(ended + running)}`);
    await settle(filled);
    const definitions = (family: (typeof DefinitionsRecoveryFamily)[keyof typeof DefinitionsRecoveryFamily]) => (observed: PostgresqlRuntime) => {
      const source = new PostgresqlDefinitionsRecoveryCandidateSource(observed);
      return async () => await source.listCandidateKeys(family, 1_000);
    };
    const work = (family: WorkPostgresqlRecoveryFamily) => (observed: PostgresqlRuntime) => {
      const source = new PostgresqlWorkRecoveryCandidateSource(observed);
      return async () => await source.listCandidateKeys(family, 1_000, 15_000);
    };
    for (const family of Object.values(DefinitionsRecoveryFamily)) await measure(family, definitions(family));
    for (const family of [WorkPostgresqlRecoveryFamily.WorkAudit, WorkPostgresqlRecoveryFamily.WorkCompletion, WorkPostgresqlRecoveryFamily.WorkSnapshot]) await measure(family, work(family));
    for (const family of [IncidentAudit, IncidentAction]) await measure(family, operate(family));
    await sql(`CREATE INDEX probe_work_audit_idx ON ${p}.work_audit_outbox (ordinal) WHERE NOT delivered`);
    await measure("work.audit with an index of what is not delivered", work(WorkPostgresqlRecoveryFamily.WorkAudit));
  });
}
