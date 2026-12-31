import assert from "node:assert/strict";
import { after, before, test } from "node:test";

import type {
  PostgresqlQuery,
  PostgresqlQueryResult,
  PostgresqlRow,
  PostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";
import {
  ExecutionPublicationProjectionStatus,
  FlowNodeOccurrenceProjectionStatus,
  OperatePostgresqlRecoveryFamily,
  PostgresqlOperateRecoveryCandidateSource,
} from "@bpmn-lean/platform-operate";

import {
  createOperateTestRuntime,
  migrateOperateDatabase,
  resetOperateDatabase,
} from "./postgresql-operate-test-support.ts";
import { assertListsAreWhole } from "./postgresql-projection-fixture.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("PostgreSQL Operate recovery candidates require the explicit real-database witness", {
    skip: "BPMN_TEST_POSTGRES_URL is not set",
  });
} else {
  const runtime = createOperateTestRuntime(baseUrl, "operate-recovery-candidates");

  before(async () => {
    await migrateOperateDatabase(baseUrl);
  });

  after(async () => {
    await runtime.close();
  });

  test("discovers bounded active recovery populations without crossing unhealthy boundaries", async () => {
    await resetOperateDatabase(runtime);
    await insertProcess(runtime, "é😀\u0000z", "active");
    await insertProcess(runtime, "a\u0000z", "indeterminate");
    await insertProcess(runtime, "a", "active");
    await insertProcess(runtime, "without-execution", "active");
    await insertExecution(runtime, "a", "gap");

    await insertIncidentAction(runtime, "é😀\u0000-action", "é😀\u0000z", "reserved");
    await insertIncidentAction(runtime, "a\u0000-action", "a\u0000z", "submitting");
    await insertIncidentAction(runtime, "a-action", "a", "indeterminate");
    await insertIncidentAction(runtime, "terminal-committed", "é😀\u0000z", "committed");
    await insertIncidentAction(runtime, "terminal-rejected", "é😀\u0000z", "rejected");

    const source = new PostgresqlOperateRecoveryCandidateSource(runtime);
    assert.deepEqual(
      await source.listCandidateKeys(OperatePostgresqlRecoveryFamily.FlowNodeOccurrence, 10),
      [],
    );
    await insertExecution(runtime, "é😀\u0000z", "healthy");
    await insertExecution(runtime, "a\u0000z", "healthy");
    assert.deepEqual(
      textKeys(await source.listCandidateKeys(OperatePostgresqlRecoveryFamily.IncidentAction, 2)),
      ["a\u0000-action", "a-action"],
    );
    assert.deepEqual(
      textKeys(await source.listCandidateKeys(OperatePostgresqlRecoveryFamily.IncidentAction, 10)),
      ["a\u0000-action", "a-action", "é😀\u0000-action"],
    );
    assert.deepEqual(
      textKeys(await source.listCandidateKeys(OperatePostgresqlRecoveryFamily.CommittedExecution, 3)),
      ["a", "a\u0000z", "without-execution"],
    );
    assert.deepEqual(
      textKeys(await source.listCandidateKeys(OperatePostgresqlRecoveryFamily.CommittedExecution, 10)),
      ["a", "a\u0000z", "without-execution", "é😀\u0000z"],
    );
    assert.deepEqual(
      textKeys(await source.listCandidateKeys(OperatePostgresqlRecoveryFamily.FlowNodeOccurrence, 10)),
      ["a\u0000z", "é😀\u0000z"],
    );
    assert.deepEqual(
      textKeys(await source.listCandidateKeys(
        OperatePostgresqlRecoveryFamily.IncidentSnapshot,
        2,
        5_000,
      )),
      ["a\u0000z", "é😀\u0000z"],
    );
  });

  test("a page smaller than the open instances reaches each of them in turn", async () => {
    await resetOperateDatabase(runtime);
    for (const processInstanceId of ["a", "b", "c"]) {
      await insertProcess(runtime, processInstanceId, "active");
      await insertExecution(runtime, processInstanceId, "healthy");
    }
    const source = new PostgresqlOperateRecoveryCandidateSource(runtime);
    for (const family of [
      OperatePostgresqlRecoveryFamily.CommittedExecution,
      OperatePostgresqlRecoveryFamily.FlowNodeOccurrence,
    ]) {
      const pages = [];
      for (let round = 0; round < 3; round += 1) pages.push(textKeys(await source.listCandidateKeys(family, 2)));
      assert.deepEqual(pages, [["a", "b"], ["a", "c"], ["b", "c"]], family);
    }
    await source.listCandidateKeys(OperatePostgresqlRecoveryFamily.IncidentSnapshot, 10, 5_000);
    const snapshots = [];
    for (let round = 0; round < 3; round += 1) {
      snapshots.push(textKeys(await source.listCandidateKeys(OperatePostgresqlRecoveryFamily.IncidentSnapshot, 2, 5_000)));
    }
    assert.deepEqual(snapshots, [["a", "b"], ["a", "c"], ["b", "c"]]);
  });

  test("the instances a family never read are listed apart, the oldest first, and only among the 1,000 newest", async () => {
    await resetOperateDatabase(runtime);
    const source = new PostgresqlOperateRecoveryCandidateSource(runtime);
    const neverRead = async () => [
      textKeys(await source.listNeverRead(OperatePostgresqlRecoveryFamily.CommittedExecution)),
      textKeys(await source.listNeverRead(OperatePostgresqlRecoveryFamily.FlowNodeOccurrence)),
    ];
    assert.deepEqual(await neverRead(), [[], []]);
    for (const processInstanceId of ["z", "b\u0000", "a"]) await insertProcess(runtime, processInstanceId, "active");
    assert.deepEqual(await neverRead(), [["z", "b\u0000", "a"], []]);
    await insertExecution(runtime, "z", "healthy");
    await insertExecution(runtime, "a", "gap");
    assert.deepEqual(await neverRead(), [["b\u0000"], ["z"]]);

    await runtime.query({
      text: `
        INSERT INTO bpmn_platform.operate_process_instances (
          process_instance_id, process_id, definition_version, source_sha256, public_identity_json, process_locator, observation, population_ordinal
        ) SELECT convert_to('later-' || number, 'UTF8'), convert_to('process', 'UTF8'), 1, $1, '{}', convert_to('locator', 'UTF8'), 'active', number FROM generate_series(4, 1001) AS number
      `,
      values: ["0".repeat(64)],
    });
    const [executions, steps] = await neverRead();
    assert.deepEqual([executions!.length, executions![0], steps], [999, "b\u0000", []], "1,000 newer ones pass over the oldest");
  });

  for (const terminal of ["completed", "cancelled", "failed", "terminated"] as const) {
    test(`retains a ${terminal} Process as a candidate until both final projections are complete`, async () => {
      await resetOperateDatabase(runtime);
      await insertProcess(runtime, "closed", "closed");
      const source = new PostgresqlOperateRecoveryCandidateSource(runtime);

      assert.deepEqual(
        textKeys(await source.listCandidateKeys(
          OperatePostgresqlRecoveryFamily.CommittedExecution,
          10,
        )),
        ["closed"],
      );
      await insertExecution(runtime, "closed", "healthy");
      assert.deepEqual(
        textKeys(await source.listCandidateKeys(
          OperatePostgresqlRecoveryFamily.CommittedExecution,
          10,
        )),
        ["closed"],
      );

      await markFinalExecution(runtime, "closed", terminal);
      assert.deepEqual(
        await source.listCandidateKeys(OperatePostgresqlRecoveryFamily.CommittedExecution, 10),
        [],
      );
      assert.deepEqual(
        textKeys(await source.listCandidateKeys(
          OperatePostgresqlRecoveryFamily.FlowNodeOccurrence,
          10,
        )),
        ["closed"],
      );

      await insertFinalOccurrence(runtime, "closed");
      assert.deepEqual(
        await source.listCandidateKeys(OperatePostgresqlRecoveryFamily.FlowNodeOccurrence, 10),
        [],
      );
    });
  }

  test("a closed instance that the statistics hold is listed while one of its projections asks for more", async () => {
    await resetOperateDatabase(runtime);
    const executions = Object.values(ExecutionPublicationProjectionStatus);
    const steps = Object.values(FlowNodeOccurrenceProjectionStatus);
    for (const [name, execution, occurrence] of [
      ...executions.map((status) => [`execution-${status}`, status, FlowNodeOccurrenceProjectionStatus.Healthy] as const),
      ...steps.map((status) => [`steps-${status}`, ExecutionPublicationProjectionStatus.Healthy, status] as const),
    ]) {
      await insertProcess(runtime, name, "closed");
      await insertExecution(runtime, name, execution);
      await markFinalExecution(runtime, name, "completed");
      await insertFinalOccurrence(runtime, name, occurrence);
    }
    await runtime.query({ text: "UPDATE bpmn_platform.operate_process_instances SET counted = true" });
    const source = new PostgresqlOperateRecoveryCandidateSource(runtime);
    const listed = async (family: OperatePostgresqlRecoveryFamily) => textKeys(await source.listCandidateKeys(family, 100));
    assert.deepEqual(await listed(OperatePostgresqlRecoveryFamily.CommittedExecution),
      ["execution-endedOutside", "execution-gap", "execution-unavailable"]);
    assert.deepEqual(await listed(OperatePostgresqlRecoveryFamily.FlowNodeOccurrence), ["steps-endedOutside", "steps-gap", "steps-unavailable"]);
    await assertListsAreWhole(runtime);
  });

  test("leases one fixed incident-audit stream key instead of individual ordinals", async () => {
    await resetOperateDatabase(runtime);
    await insertProcess(runtime, "audit-host", "active");
    await insertIncidentAction(runtime, "audit-action-1", "audit-host", "reserved");
    await insertIncidentAction(runtime, "audit-action-2", "audit-host", "submitting");
    await insertIncidentAudit(runtime, 1, "event-1", "audit-action-1");
    await insertIncidentAudit(runtime, 2, "event-2", "audit-action-2");

    const source = new PostgresqlOperateRecoveryCandidateSource(runtime);
    const first = await source.listCandidateKeys(
      OperatePostgresqlRecoveryFamily.IncidentAudit,
      99,
    );
    assert.deepEqual(textKeys(first), ["stream"]);
    assert.equal(Buffer.isBuffer(first[0]), false);
    first[0]![0] = 0;
    assert.deepEqual(
      textKeys(await source.listCandidateKeys(OperatePostgresqlRecoveryFamily.IncidentAudit, 1)),
      ["stream"],
    );

    await runtime.query({
      text: `
        UPDATE bpmn_platform.operate_incident_action_audit_outbox
        SET delivered = true
      `,
    });
    assert.deepEqual(
      await source.listCandidateKeys(OperatePostgresqlRecoveryFamily.IncidentAudit, 1),
      [],
    );
  });

  test("rejects unsafe bounds and unknown families before issuing SQL", async () => {
    let queryCount = 0;
    const source = new PostgresqlOperateRecoveryCandidateSource({
      query: async <Row extends PostgresqlRow = PostgresqlRow>(
        query: PostgresqlQuery,
      ): Promise<PostgresqlQueryResult<Row>> => {
        queryCount += 1;
        return await runtime.query<Row>(query);
      },
      transaction: async (run) => await runtime.transaction(run),
      withDedicatedSession: async (run) => await runtime.withDedicatedSession(run),
      databaseClockEpochMs: async () => await runtime.databaseClockEpochMs(),
      close: async () => await runtime.close(),
    });
    await assert.rejects(
      source.listCandidateKeys(OperatePostgresqlRecoveryFamily.IncidentSnapshot, 0),
      /positive safe integer/u,
    );
    await assert.rejects(
      source.listCandidateKeys(OperatePostgresqlRecoveryFamily.IncidentSnapshot, 1),
      /maximum age is required/u,
    );
    await assert.rejects(
      source.listCandidateKeys(OperatePostgresqlRecoveryFamily.IncidentAction, 1_001),
      /at most 1000/u,
    );
    await assert.rejects(
      source.listCandidateKeys("future-family" as OperatePostgresqlRecoveryFamily, 1),
      /unknown Operate PostgreSQL recovery family/u,
    );
    assert.equal(queryCount, 0);
    await source.listCandidateKeys(OperatePostgresqlRecoveryFamily.IncidentAudit, 1);
    assert.equal(queryCount, 1);
  });
}

async function insertProcess(
  runtime: PostgresqlRuntime,
  processInstanceId: string,
  observation: "active" | "closed" | "indeterminate",
): Promise<void> {
  await runtime.query({
    text: `
      WITH locked AS MATERIALIZED (
        SELECT population_head
        FROM bpmn_platform.operate_incident_snapshot_control
        WHERE singleton = true
        FOR UPDATE
      ), advanced AS (
        UPDATE bpmn_platform.operate_incident_snapshot_control AS control
        SET population_head = locked.population_head + 1
        FROM locked
        WHERE control.singleton = true
        RETURNING control.population_head
      )
      INSERT INTO bpmn_platform.operate_process_instances (
        process_instance_id,
        process_id,
        definition_version,
        source_sha256,
        public_identity_json,
        process_locator,
        observation,
        population_ordinal
      ) SELECT $1, $2, 1, $3, '{}', $4, $5, population_head FROM advanced
    `,
    values: [
      Buffer.from(processInstanceId, "utf8"),
      Buffer.from(`process-${processInstanceId}`, "utf8"),
      "0".repeat(64),
      Buffer.from(`locator-${processInstanceId}`, "utf8"),
      observation,
    ],
  });
}

async function insertExecution(
  runtime: PostgresqlRuntime,
  processInstanceId: string,
  status: `${ExecutionPublicationProjectionStatus}`,
): Promise<void> {
  await runtime.query({
    text: `
      INSERT INTO bpmn_platform.operate_execution_publications (
        process_instance_id,
        identity_json,
        status,
        head_revision,
        producer_head_revision,
        current_json,
        stop_noticed_at_epoch_ms
      ) VALUES ($1, '{}', $2::text, 0, 0, NULL, CASE WHEN $2::text = 'endedOutside' THEN 0 END)
    `,
    values: [Buffer.from(processInstanceId, "utf8"), status],
  });
}

async function markFinalExecution(
  runtime: PostgresqlRuntime,
  processInstanceId: string,
  terminal: "completed" | "cancelled" | "failed" | "terminated",
): Promise<void> {
  await runtime.query({
    text: `
      UPDATE bpmn_platform.operate_execution_publications
      SET head_revision = 1,
          producer_head_revision = 1,
          current_json = $2,
          current_process_status = $3,
          last_complete_observed_at_epoch_ms = 0
      WHERE process_instance_id = $1
    `,
    values: [Buffer.from(processInstanceId, "utf8"), JSON.stringify({ state: { status: terminal } }), terminal],
  });
}

async function insertFinalOccurrence(
  runtime: PostgresqlRuntime,
  processInstanceId: string,
  status: `${FlowNodeOccurrenceProjectionStatus}` = "healthy",
): Promise<void> {
  await runtime.query({
    text: `
      INSERT INTO bpmn_platform.operate_flow_node_occurrence_publications (
        process_instance_id,
        identity_json,
        status,
        head_revision,
        producer_head_revision,
        last_complete_observed_at_epoch_ms
      ) VALUES ($1, '{}', $2, 1, 1, 0)
    `,
    values: [Buffer.from(processInstanceId, "utf8"), status],
  });
}

async function insertIncidentAction(
  runtime: PostgresqlRuntime,
  actionId: string,
  hostingProcessInstanceId: string,
  state: "reserved" | "submitting" | "committed" | "rejected" | "indeterminate",
): Promise<void> {
  await runtime.query({
    text: `
      INSERT INTO bpmn_platform.operate_incident_actions (
        action_id,
        actor_id,
        hosting_process_instance_id,
        incident_process_instance_id,
        incident_element_id,
        incident_activation,
        incident_generation,
        action_kind,
        binding_json,
        state,
        result_json
      ) VALUES ($1, $2, $3, $3, $4, 1, 1, 'retryIncident', '{}', $5, NULL)
    `,
    values: [
      Buffer.from(actionId, "utf8"),
      Buffer.from("actor", "utf8"),
      Buffer.from(hostingProcessInstanceId, "utf8"),
      Buffer.from("element", "utf8"),
      state,
    ],
  });
}

async function insertIncidentAudit(
  runtime: PostgresqlRuntime,
  ordinal: number,
  eventId: string,
  actionId: string,
): Promise<void> {
  await runtime.query({
    text: `
      INSERT INTO bpmn_platform.operate_incident_action_audit_outbox (
        ordinal, event_id, action_id, action_outcome, event_json, delivered
      ) VALUES ($1, $2, $3, 'reserved', '{}', false)
    `,
    values: [ordinal, Buffer.from(eventId, "utf8"), Buffer.from(actionId, "utf8")],
  });
}

function textKeys(keys: readonly Uint8Array[]): readonly string[] {
  return keys.map((key) => Buffer.from(key).toString("utf8"));
}
