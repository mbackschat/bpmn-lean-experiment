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
  PostgresqlIncidentActionRepository,
  PostgresqlOperateRecoveryCandidateSource,
  PostgresqlProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import type { IncidentActionBinding } from "@bpmn-lean/platform-operate";

import { cancellationBinding, incidentAudit, incidentBinding } from "../support/incident-action-repository-contract.ts";
import { processPublication } from "../support/process-instance-repository-contract.ts";
import {
  createOperateTestRuntime,
  migrateOperateDatabase,
  resetOperateDatabase,
} from "./postgresql-operate-test-support.ts";
import { assertListsAreWhole, unsettledHistories } from "./postgresql-projection-fixture.ts";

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

  test("lists the incident actions without an outcome, up to the limit", async () => {
    await resetOperateDatabase(runtime);
    await insertProcess(runtime, "é😀\u0000z", "active");
    await insertProcess(runtime, "a\u0000z", "indeterminate");
    await insertProcess(runtime, "a", "active");

    await insertIncidentAction(runtime, "é😀\u0000-action", "é😀\u0000z", "reserved");
    await insertIncidentAction(runtime, "a\u0000-action", "a\u0000z", "submitting");
    await insertIncidentAction(runtime, "a-action", "a", "indeterminate");
    await insertIncidentAction(runtime, "terminal-committed", "é😀\u0000z", "committed");
    await insertIncidentAction(runtime, "terminal-rejected", "é😀\u0000z", "rejected");

    const source = new PostgresqlOperateRecoveryCandidateSource(runtime);
    for (const [limit, expected] of [[2, ["a\u0000-action", "a-action"]], [10, ["a\u0000-action", "a-action", "é😀\u0000-action"]]] as const) {
      assert.deepEqual(textKeys(await source.listCandidateKeys(OperatePostgresqlRecoveryFamily.IncidentAction, limit)), expected);
    }
  });

  const family = OperatePostgresqlRecoveryFamily.IncidentAction;
  const untried = async () => textKeys(await new PostgresqlOperateRecoveryCandidateSource(runtime).listCandidateKeys(family, 1_000)).toSorted();
  const holdsBack = async () => (await new PostgresqlOperateRecoveryCandidateSource(runtime).listCandidateKeys(family, 1_000)).holdsBack === true;
  const unanswered = async () => textKeys(await new PostgresqlOperateRecoveryCandidateSource(runtime).listUnansweredActions(300_000));

  test("of the Retries and Releases of one instance only as many are offered as are missing to three without an answer, the oldest first, and every cancellation", async () => {
    await resetOperateDatabase(runtime);
    await runtime.query({ text: "DELETE FROM bpmn_platform.recovery_leases" });
    await insertProcess(runtime, "silent", "active");
    await insertProcess(runtime, "other", "active");
    // The identifiers run against the order in which the actions were given.
    const given = Array.from({ length: 200 }, (_, index) => `retry-${String(999 - index)}`);
    for (const [index, actionId] of given.entries()) {
      await insertIncidentAction(runtime, actionId, "silent", "reserved", index % 2 === 0 ? "retryIncident" : "releaseHeldStep");
      await insertIncidentAudit(runtime, index + 1, `event-${actionId}`, actionId);
    }
    await insertIncidentAction(runtime, "cancel-incident", "silent", "reserved", "cancelIncidentProcess");
    await insertIncidentAction(runtime, "cancel-instance", "silent", "reserved", "cancelInstance");
    await insertIncidentAction(runtime, "elsewhere", "other", "reserved");
    const always = ["cancel-incident", "cancel-instance", "elsewhere"];
    for (const [tried, next] of [[0, given.slice(0, 3)], [1, given.slice(1, 3)], [2, given.slice(2, 3)], [3, []]] as const) {
      if (tried > 0) await insertLease(runtime, given[tried - 1]!, { state: "leased", seconds: 30 });
      assert.deepEqual(await untried(), [...always, ...next].toSorted(), `${String(tried)} tried`);
      assert.equal(await holdsBack(), tried < 3, "once three are tried only their answers change the list");
    }
    // One that was given up takes none of the three, and neither does one that has its answer. A cancellation that was sent does not count.
    await insertLease(runtime, given[0]!, { state: "failed", seconds: 0 });
    assert.deepEqual(await untried(), [...always, given[3]!].toSorted());
    await runtime.query({ text: "UPDATE bpmn_platform.operate_incident_actions SET state = 'committed' WHERE action_id = $1", values: [Buffer.from(given[1]!)] });
    await insertLease(runtime, "cancel-instance", { state: "leased", seconds: 30 });
    assert.deepEqual(await untried(), ["cancel-incident", "elsewhere", given[3]!, given[4]!].toSorted());
  });

  test("a cancellation that was given up for good holds no Retry back, and one that is tried again does", async () => {
    await resetOperateDatabase(runtime);
    await runtime.query({ text: "DELETE FROM bpmn_platform.recovery_leases" });
    await new PostgresqlProcessInstanceRepository(runtime).recordConfirmed(processPublication("incident-instance", "Incident_Process"));
    const actions = new PostgresqlIncidentActionRepository(runtime);
    const reserve = async (binding: IncidentActionBinding) => await actions.reserve(binding, incidentAudit(binding, "reserved"));
    for (const actionId of ["a-given-up", "b-open"]) assert.equal((await reserve(cancellationBinding(actionId))).kind, "reserved");
    await insertLease(runtime, "a-given-up", { state: "failed", seconds: 0 });
    await insertLease(runtime, "b-open", { state: "ready", seconds: 60 });
    assert.deepEqual(await reserve(incidentBinding("retry")), { kind: "cancelUnderway", cancellations: ["b-open"] });
    await insertLease(runtime, "b-open", { state: "failed", seconds: 0 });
    assert.equal((await reserve(incidentBinding("retry"))).kind, "reserved");
  });

  test("an action whose request is not in the action history is offered after the others of its instance and never lost", async () => {
    await resetOperateDatabase(runtime);
    await runtime.query({ text: "DELETE FROM bpmn_platform.recovery_leases" });
    await insertProcess(runtime, "host", "active");
    for (const actionId of ["a", "b", "c", "d"]) await insertIncidentAction(runtime, actionId, "host", "reserved");
    for (const [index, actionId] of ["d", "c"].entries()) await insertIncidentAudit(runtime, index + 1, `event-${actionId}`, actionId);
    assert.deepEqual([await untried(), await holdsBack()], [["a", "c", "d"], true]);
    await runtime.query({ text: "UPDATE bpmn_platform.operate_incident_actions SET state = 'committed' WHERE action_id = $1", values: [Buffer.from("d")] });
    assert.deepEqual([await untried(), await holdsBack()], [["a", "b", "c"], false]);
  });

  test("an action without an answer is offered again once its pause or the lease of its Worker is over, also where its instance has three such, and no other one", async () => {
    await resetOperateDatabase(runtime);
    await runtime.query({ text: "DELETE FROM bpmn_platform.recovery_leases" });
    await insertProcess(runtime, "host", "active");
    for (const actionId of ["a-paused", "b-due", "c-left", "d-untried", "e-settled", "f-given-up", "g-under-way"]) {
      await insertIncidentAction(runtime, actionId, "host", actionId === "e-settled" ? "committed" : "submitting");
    }
    await insertLease(runtime, "a-paused", { state: "ready", seconds: 60 });
    await insertLease(runtime, "b-due", { state: "ready", seconds: -5 });
    await insertLease(runtime, "c-left", { state: "leased", seconds: -10 });
    await insertLease(runtime, "e-settled", { state: "ready", seconds: -5 });
    await insertLease(runtime, "f-given-up", { state: "failed", seconds: 0 });
    await insertLease(runtime, "g-under-way", { state: "leased", seconds: 30 });
    assert.deepEqual(await unanswered(), ["c-left", "b-due"]);
    assert.deepEqual(await untried(), []);
  });

  test("lists an action before its request is in the action history, which may stand still for long", async () => {
    await resetOperateDatabase(runtime);
    await insertProcess(runtime, "host", "active");
    await insertIncidentAction(runtime, "untold", "host", "reserved");
    await insertIncidentAudit(runtime, 1, "event-untold", "untold");
    const source = new PostgresqlOperateRecoveryCandidateSource(runtime);
    assert.deepEqual(textKeys(await source.listCandidateKeys(OperatePostgresqlRecoveryFamily.IncidentAction, 10)), ["untold"]);
  });

  test("a page smaller than the histories that are not read to their end reaches each of them in turn", async () => {
    await resetOperateDatabase(runtime);
    for (const processInstanceId of ["a", "b", "c"]) await insertProcess(runtime, processInstanceId, "closed");
    const source = new PostgresqlOperateRecoveryCandidateSource(runtime);
    const pages = [];
    for (let round = 0; round < 3; round += 1) pages.push(textKeys(await source.listHistories(2)));
    assert.deepEqual(pages, [["a", "b"], ["a", "c"], ["b", "c"]]);
  });

  test("a history with a reading is listed once its pause is over, whether its instance runs or ended, and an open one without a reading not at all", async () => {
    await resetOperateDatabase(runtime);
    const now = await runtime.databaseClockEpochMs();
    for (const [name, observation, againAt] of [
      ["due", "active", now - 1], ["due-ended", "closed", now - 1], ["paused", "active", now + 200_000], ["paused-ended", "closed", now + 200_000],
      ["from-before-the-clock-was-put-back", "active", now + 900_000], ["whole", "active", null], ["whole-ended", "closed", null], ["unread", "active", undefined], ["unread-ended", "closed", undefined],
    ] as const) {
      await insertProcess(runtime, name, observation);
      if (againAt === undefined) continue;
      await runtime.query({
        text: `INSERT INTO bpmn_platform.instance_readings (process_instance_id, read_at_epoch_ms, history_whole_until_epoch_ms, history_again_at_epoch_ms, work_action_head, operate_action_head, schema_epoch)
          VALUES ($1, $2, $3, $4, 0, 0, 1)`,
        values: [Buffer.from(name), now - 5_000, againAt === null ? null : 0, againAt],
      });
    }
    assert.deepEqual(textKeys(await new PostgresqlOperateRecoveryCandidateSource(runtime).listHistories(10)), ["due", "due-ended", "from-before-the-clock-was-put-back", "unread-ended"]);
  });

  for (const terminal of ["completed", "cancelled", "failed", "terminated"] as const) {
    test(`retains a ${terminal} Process as a candidate until both final projections are complete`, async () => {
      await resetOperateDatabase(runtime);
      await insertProcess(runtime, "closed", "closed");
      assert.deepEqual(await unsettledHistories(runtime), ["closed"]);
      await insertExecution(runtime, "closed", "healthy");
      assert.deepEqual(await unsettledHistories(runtime), ["closed"]);
      await markFinalExecution(runtime, "closed", terminal);
      assert.deepEqual(await unsettledHistories(runtime), ["closed"], "its steps are missing");
      await insertFinalOccurrence(runtime, "closed");
      assert.deepEqual(await unsettledHistories(runtime), []);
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
    const [executionsLeft, stepsLeft] = [["execution-endedOutside", "execution-gap", "execution-unavailable"], ["steps-endedOutside", "steps-gap", "steps-unavailable"]];
    assert.deepEqual(await unsettledHistories(runtime), [...executionsLeft, ...stepsLeft]);
    for (const [name, part] of [["execution-gap", "execution"], ["execution-unavailable", "steps"], ["steps-gap", "steps"], ["steps-unavailable", "execution"]] as const) {
      await runtime.query({
        text: "INSERT INTO bpmn_platform.operate_history_faults (process_instance_id, part, code, evidence, noticed_at_epoch_ms) VALUES ($1, $2, 'changedOverlap', '{}'::bytea, 1)",
        values: [Buffer.from(name), part],
      });
    }
    assert.deepEqual(await unsettledHistories(runtime), ["execution-endedOutside", "execution-unavailable", "steps-endedOutside"], "what is given up is asked for no more");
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
      source.listCandidateKeys(OperatePostgresqlRecoveryFamily.IncidentAction, 0),
      /positive safe integer/u,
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
          current_process_status = $3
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
        producer_head_revision
      ) VALUES ($1, '{}', $2, 1, 1)
    `,
    values: [Buffer.from(processInstanceId, "utf8"), status],
  });
}

async function insertIncidentAction(
  runtime: PostgresqlRuntime,
  actionId: string,
  hostingProcessInstanceId: string,
  state: "reserved" | "submitting" | "committed" | "rejected" | "indeterminate",
  kind: "retryIncident" | "cancelIncidentProcess" | "cancelInstance" | "releaseHeldStep" = "retryIncident",
): Promise<void> {
  const [ofStep, ofHeldStep] = [kind !== "cancelInstance", kind === "releaseHeldStep"];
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
        held_step_life,
        held_step_number,
        action_kind,
        binding_json,
        state,
        result_json
      ) VALUES ($1, $2, $3, $4, $5, $6, $7, $8, $9, $10, '{}', $11, NULL)
    `,
    values: [
      Buffer.from(actionId, "utf8"),
      Buffer.from("actor", "utf8"),
      Buffer.from(hostingProcessInstanceId, "utf8"),
      ofStep ? Buffer.from(hostingProcessInstanceId, "utf8") : null,
      ofStep ? Buffer.from("element", "utf8") : null,
      ofStep ? 1 : null,
      ofStep && !ofHeldStep ? 1 : null,
      ofHeldStep ? Buffer.from("life", "utf8") : null,
      ofHeldStep ? 1 : null,
      kind,
      state,
    ],
  });
}

/** The lease of an action that was sent once. Its pause or its Worker's time ends in `seconds`. */
async function insertLease(runtime: PostgresqlRuntime, actionId: string, { state, seconds }: Readonly<{ state: "ready" | "leased" | "failed"; seconds: number }>): Promise<void> {
  const isLeased = state === "leased";
  await runtime.query({
    text: `
      INSERT INTO bpmn_platform.recovery_leases (family, item_key, state, lease_token, worker_id, lease_expires_at, next_attempt_at, attempt_count, failure_code, failure_evidence)
      VALUES ($1, $2, $3, $4, $5, CASE WHEN $3 = 'leased' THEN clock_timestamp() + make_interval(secs => $6) END, CASE WHEN $3 = 'ready' THEN clock_timestamp() + make_interval(secs => $6) END, 1, $7, $8)
      ON CONFLICT (family, item_key) DO UPDATE SET state = excluded.state, lease_token = excluded.lease_token, worker_id = excluded.worker_id, lease_expires_at = excluded.lease_expires_at,
        next_attempt_at = excluded.next_attempt_at, failure_code = excluded.failure_code, failure_evidence = excluded.failure_evidence
    `,
    values: [
      OperatePostgresqlRecoveryFamily.IncidentAction, Buffer.from(actionId, "utf8"), state, isLeased ? "00000000-0000-4000-8000-000000000001" : null, isLeased ? Buffer.from("worker") : null,
      seconds, state === "failed" ? "unrecoverableKey" : null, state === "failed" ? Buffer.from("evidence") : null,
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
