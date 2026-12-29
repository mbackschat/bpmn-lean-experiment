/**
 * The stamps of whole observations (`last_complete_observed_at_epoch_ms`): recovery, the only writer, sets them exactly
 * for a whole execution, and the flow-node metrics need none of a finished instance, whose rows may be older than them.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { serializeCanonicalExecutionPublicationValue } from "@bpmn-lean/platform-contracts";
import { recordingInternalFailures } from "@bpmn-lean/platform-contracts/testing";
import {
  flowNodeMetricsAnswer,
  FlowNodeMetricsHttpRoutes,
  PostgresqlExecutionRecoveryStep,
  PostgresqlFlowNodeMetricsReader,
} from "@bpmn-lean/platform-operate";
import type { PostgresqlQuery, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { failedPage, firstPage, headOnlyPage, identity, registration } from "./execution-publication-fixture.ts";
import { occurrenceFirstPage, occurrenceSecondPage, startEventOccurrence, taskOccurrence } from "./flow-node-occurrence-fixture.ts";

const canonical = (value: unknown) => new TextDecoder().decode(serializeCanonicalExecutionPublicationValue(value));
const { instance } = registration;
const digest = instance.definition.source.sha256;

type Row = Readonly<Record<string, unknown>>;

/** The parameters with which `write` leaves the projection's header, over a session that reads `row`. */
async function headerOf(table: string, row: Row, write: (runtime: PostgresqlRuntime) => Promise<unknown>): Promise<readonly unknown[]> {
  const headers: (readonly unknown[])[] = [];
  const session = {
    query: async ({ text, values }: PostgresqlQuery) => {
      if (text.includes(`INSERT INTO bpmn_platform.${table} (`)) headers.push(values ?? []);
      return { rows: [row], rowCount: 1 };
    },
  };
  await write({ ...session, transaction: async (run: (value: typeof session) => Promise<unknown>) => await run(session) } as never);
  assert.equal(headers.length, 1);
  return headers[0]!;
}

test("recovery stamps exactly a whole execution", async () => {
  const registered = {
    registration_ordinal: 1, registration_process_instance_id: Buffer.from(instance.processInstanceId),
    registration_process_id: Buffer.from(instance.definition.processId), registration_definition_version: 1, registration_source_sha256: digest,
    registration_identity_json: JSON.stringify(instance), registration_locator: Buffer.from(registration.locator), registration_observation: "active", registration_unknown_since: null,
    identity_json: null, status: null, head_revision: null, producer_head_revision: null, current_json: null, from_revision: null,
    through_revision: null, command_id: null, batch_json: null, revision: null, batch_from_revision: null, record_json: null,
    last_batch_revision: null, last_gap_revision: null,
  };
  const stamped = async (page: ReturnType<typeof firstPage>) =>
    (await headerOf("operate_execution_publications", registered, async (runtime) => {
      const step = await new PostgresqlExecutionRecoveryStep({ runtime, gateway: { observe: async () => ({ kind: "available", page }) } })
        .prepare(new TextEncoder().encode(instance.processInstanceId));
      assert.ok(step.kind === "complete");
      await runtime.transaction(step.apply);
    }))[6];
  assert.equal(await stamped(firstPage()), true);
  assert.equal(await stamped(firstPage(3)), false, "behind its producer");
  assert.equal(await stamped({ ...firstPage(), current: null }), false, "no state read");
});

test("recovery marks, once, that an instance was ended outside and can be read no more, and goes on asking for it", async () => {
  const { batches, current } = firstPage();
  const [batch] = batches;
  const registered = {
    registration_ordinal: 1, registration_process_instance_id: Buffer.from(instance.processInstanceId),
    registration_process_id: Buffer.from(instance.definition.processId), registration_definition_version: 1, registration_source_sha256: digest,
    registration_identity_json: JSON.stringify(instance), registration_locator: Buffer.from(registration.locator), registration_observation: "active", registration_unknown_since: null, execution_gaps: [],
  };
  const rows = (status: string, state: object = current!) => batch!.transitions.map((record) => ({
    ...registered, identity_json: canonical(identity), status, head_revision: 2, producer_head_revision: 2, current_json: canonical(state),
    from_revision: 0, through_revision: 2, command_id: Buffer.from(batch!.commandId), batch_json: canonical(batch),
    revision: record.revision, batch_from_revision: 0, record_json: canonical(record), last_batch_revision: "2", last_gap_revision: null,
  }));
  const nothing = [{ ...registered, identity_json: null, status: null, head_revision: null, producer_head_revision: null, current_json: null, from_revision: null,
    through_revision: null, command_id: null, batch_json: null, revision: null, batch_from_revision: null, record_json: null, last_batch_revision: null, last_gap_revision: null }];
  const attempt = async (stored: readonly Row[], answer: object) => {
    const step = await new PostgresqlExecutionRecoveryStep({
      runtime: { query: async () => ({ rows: stored }) } as never, gateway: { observe: async () => answer },
    }).prepare(new TextEncoder().encode(instance.processInstanceId));
    const headers: unknown[] = [];
    if ("apply" in step && step.apply !== undefined) {
      await step.apply({ query: async ({ text, values }: PostgresqlQuery) => {
        // Status, head, whether it was seen whole, and why it stopped, which only a state that was read can tell.
        if (text.includes("operate_step_")) return { rows: [], rowCount: 0 };
        if (text.includes("INSERT INTO")) headers.push([values?.[2], values?.[3], values?.[6], values?.[8]]);
        if (text.includes("SET observation = 'closed'")) headers.push("closed");
        return { rows: stored, rowCount: 1 };
      } } as never);
    }
    return [step.kind, headers];
  };
  const ended = { kind: "unavailable", stopped: "endedOutsideEngine" };
  assert.deepEqual(await attempt(nothing, ended), ["undecided", [["endedOutside", 0, false, null]]]);
  for (const status of ["healthy", "unavailable"]) {
    assert.deepEqual(await attempt(rows(status), ended), ["undecided", [["endedOutside", 2, false, null]]], status);
  }
  for (const over of [{ ...current, stopped: "stoppedByEngine" }, { ...current, state: { ...current!.state, status: "completed", openWaits: [] } }]) {
    const page = { ...headOnlyPage(2, false), current: over };
    const { stopped = null } = over as { stopped?: string };
    for (const answer of [ended, { kind: "notFound" }]) {
      assert.deepEqual(await attempt(rows("healthy", over), answer), ["complete", ["closed"]], "all of it is retained");
    }
    assert.deepEqual(await attempt(rows("healthy", over), { kind: "available", page }), ["complete", [["healthy", 2, true, stopped], "closed"]]);
    for (const status of ["gap", "unavailable", "endedOutside"]) {
      assert.ok(!(await attempt(rows(status, over), { kind: "notFound" }))[1]!.includes("closed"), status);
    }
  }
  assert.deepEqual(await attempt(rows("healthy"), { kind: "available", page: { ...headOnlyPage(2, false), current: { ...current, stopped: "stoppedByEngine" } } }),
    ["complete", [["healthy", 2, true, "stoppedByEngine"], "closed"]], "the end is learned now");
  assert.deepEqual(await attempt(rows("endedOutside"), ended), ["undecided", []]);
  assert.deepEqual(await attempt(rows("endedOutside"), { kind: "notFound" }), ["undecided", []], "Temporal deleted it since");
  assert.deepEqual(await attempt(rows("endedOutside"), { kind: "unavailable" }), ["retry", []]);
  assert.deepEqual(await attempt(rows("healthy"), { kind: "notFound" }), ["undecided", []], "no mark: the engine may know it again");
  assert.deepEqual(await attempt(rows("endedOutside"), { kind: "available", page: headOnlyPage(2, true) }),
    ["complete", [["healthy", 2, true, null]]], "a page answers it again");
});

/** The one row of a finished instance, as the metrics statement gives it. */
const finished: Row = (() => {
  const batches = [...firstPage().batches, ...failedPage().batches];
  const suffix = occurrenceSecondPage().batches[0]!;
  const occurrenceBatches = [...occurrenceFirstPage().batches, { ...suffix, commandId: "command-failure",
    transitions: [{ revision: 3, started: [], ended: [{ occurrence: taskOccurrence, terminal: "cancelled" }] }] }];
  const stored = (batch: Readonly<{ fromRevision: number; throughRevision: number; commandId: string }>) => ({
    from_revision: String(batch.fromRevision), through_revision: String(batch.throughRevision),
    command_id_hex: Buffer.from(batch.commandId).toString("hex"),
  });
  return {
    now_epoch_ms: "1000", population_head: "1", registration_count: "1", exact_population_count: "1", population_totals: null, step_totals: [],
    contribution_json: null, with_history: true, registration_ordinal: "1", population_ordinal: "1", registered_at_epoch_ms: "100",
    process_instance_id: Buffer.from(instance.processInstanceId), process_id: Buffer.from(instance.definition.processId), definition_version: "1",
    source_sha256: digest, public_identity_json: JSON.stringify(instance), process_locator: Buffer.from(registration.locator), observation: "closed",
    execution_identity_json: canonical(identity), execution_status: "healthy", execution_head_revision: "3", execution_producer_head_revision: "3",
    execution_current_json: canonical(failedPage().current), execution_observed_at_epoch_ms: "900", current_process_status: "failed", current_stopped: null,
    occurrence_identity_json: JSON.stringify(identity), occurrence_status: "healthy", occurrence_head_revision: "3", occurrence_producer_head_revision: "3",
    occurrence_observed_at_epoch_ms: "900", execution_gaps: [],
    execution_batches: batches.map((batch) => ({ ...stored(batch), batch_json: canonical(batch) })),
    execution_records: batches.flatMap((batch) => batch.transitions.map((record) => ({
      revision: String(record.revision), batch_from_revision: String(batch.fromRevision), record_json: canonical(record) }))),
    occurrence_batches: occurrenceBatches.map((batch) => ({ ...stored(batch), batch_json: JSON.stringify(batch) })),
    occurrence_rows: [[startEventOccurrence, 1, "startEvent", "completed"], [taskOccurrence, 2, "userTask", "cancelled"]].map(([occurrence, startRevision, sourceType, terminal]) => ({
      start_revision: String(startRevision), start_index: "0", occurrence_json: JSON.stringify({ occurrence, startRevision, startIndex: 0, sourceType, terminal }) })),
  };
})();

/** What the statement gives instead of the history of an instance that goes on. */
const running = { contribution_json: '{"headRevision":3,"final":false,"stopped":null,"steps":[["Task_1",1,0,0]]}', with_history: false, observation: "active" };

test("the metrics count a finished instance that nobody observed since the schema has the stamps, and no running one", async () => {
  const read = async (changed: Row) => await new PostgresqlFlowNodeMetricsReader({
    runtime: { query: async () => ({ rows: [{ ...finished, ...changed }] }) } as never, maxAgeMs: 1_000,
  }).read(instance.definition);
  const unstamped = { execution_observed_at_epoch_ms: null, occurrence_observed_at_epoch_ms: null };
  const stamped = await read({});
  assert.equal(stamped.kind === "available" ? stamped.read.freshness?.observedAfterEpochMs : stamped.kind, 1_000);
  assert.deepEqual(await read(unstamped), stamped);
  assert.deepEqual(await read({ ...unstamped, observation: "active" }), stamped, "nothing can follow its end, however its registration stands");
  assert.equal((await read(running)).kind, "available");
  assert.equal((await read({ ...running, ...unstamped })).kind, "unavailable");
});

test("the metrics count an instance whose execution went on as it was at the revision of its steps, no longer ago than any other", async () => {
  const read = async (changed: Row) => {
    const answer = await new PostgresqlFlowNodeMetricsReader({
      runtime: { query: async () => ({ rows: [{ ...finished, ...running, contribution_json: '{"headRevision":2,"final":false,"stopped":null,"steps":[["Task_1",1,0,0]]}',
        occurrence_head_revision: "2", occurrence_producer_head_revision: "2", occurrence_observed_at_epoch_ms: "500", ...changed }] }) } as never, maxAgeMs: 1_000,
    }).read(instance.definition);
    if (answer.kind !== "available" || answer.read.value.kind !== "available") return answer.kind;
    const { population, flowNodes } = answer.read.value.snapshot;
    return [answer.read.freshness?.observedAfterEpochMs, population.processInstances, flowNodes.map(({ elementId, running }) => [elementId, running])];
  };
  const asItWas = [500, 1, [["Task_1", 1]]];
  assert.deepEqual(await read({}), asItWas);
  assert.deepEqual(await read({ observation: "closed" }), asItWas, "it is over since");
  assert.deepEqual(await read({ execution_producer_head_revision: "4" }), asItWas, "the engine is further still");
  assert.equal(await read({ now_epoch_ms: "1501" }), "unavailable", "however young its execution is");
  assert.equal(await read({ occurrence_observed_at_epoch_ms: "1001" }), "unavailable", "from the future");
  assert.equal(await read({ execution_status: "gap" }), "unavailable");
  assert.equal(await read({ occurrence_status: "unavailable" }), "unavailable");
  assert.equal(await read({ occurrence_producer_head_revision: "3" }), "unavailable");
  assert.equal(await read({ execution_head_revision: "1" }), "unavailable");
  assert.equal(await read({ occurrence_head_revision: "3", occurrence_producer_head_revision: "3" }), "unavailable", "its steps went on");
  assert.equal(await read({ observation: "closed", execution_head_revision: "2" }), "unavailable", "its end is not stored yet");
});

const noOccurrences = { occurrence_identity_json: null, occurrence_status: null, occurrence_head_revision: null, occurrence_producer_head_revision: null,
  occurrence_batches: [], occurrence_rows: [], occurrence_observed_at_epoch_ms: null };
/** A registration whose execution and steps were never read. */
const unread: Row = { ...finished, ...noOccurrences, with_history: false, observation: "active", execution_identity_json: null, execution_status: null,
  execution_head_revision: null, execution_producer_head_revision: null, execution_current_json: null, execution_observed_at_epoch_ms: null,
  current_process_status: null, execution_batches: [], execution_records: [] };

test("the metrics leave out an instance whose steps were never read and say so, for no longer than the maximum age and never over a fault", async () => {
  const other = { process_instance_id: Buffer.from("Instance_2"), public_identity_json: JSON.stringify({ ...instance, processInstanceId: "Instance_2" }),
    registration_ordinal: "2", population_ordinal: "2" };
  const two = { exact_population_count: "2", population_head: "2", registration_count: "2" };
  const read = async (changed: Row) => {
    const answer = await new PostgresqlFlowNodeMetricsReader({
      runtime: { query: async () => ({ rows: [{ ...finished, ...running, ...two, now_epoch_ms: changed.now_epoch_ms ?? finished.now_epoch_ms }, { ...unread, ...other, ...two, ...changed }] }) } as never, maxAgeMs: 1_000,
    }).read(instance.definition);
    if (answer.kind !== "available" || answer.read.value.kind !== "available") return answer.kind;
    const { population, flowNodes } = answer.read.value.snapshot;
    return [answer.read.freshness?.observedAfterEpochMs, population.processInstances, population.notYetCounted, flowNodes.map(({ elementId }) => elementId)];
  };
  const leftOut = [100, 2, 1, ["Task_1"]];
  assert.deepEqual(await read({}), leftOut);
  const executed = { execution_status: "healthy", execution_head_revision: "2", execution_producer_head_revision: "2", current_process_status: "running" };
  assert.deepEqual(await read(executed), leftOut, "its execution was read, and its steps were not");
  assert.deepEqual(await read({ ...executed, execution_producer_head_revision: "3" }), leftOut, "a part of its execution was read");
  assert.deepEqual(await read({ ...executed, current_process_status: "completed", observation: "closed" }), leftOut, "it is over already");
  assert.deepEqual(await read({ registered_at_epoch_ms: "0" }), [0, ...leftOut.slice(1)]);
  assert.equal(await read({ registered_at_epoch_ms: "0", now_epoch_ms: "1001" }), "unavailable", "it is not new any more");
  assert.equal(await read({ registered_at_epoch_ms: null }), "unavailable", "it is from before the time was stored");
  assert.equal(await read({ registered_at_epoch_ms: "1001" }), "unavailable", "from the future");
  assert.equal(await read({ observation: "indeterminate" }), "unavailable");
  for (const status of ["gap", "unavailable"]) {
    assert.equal(await read({ ...executed, execution_status: status }), "unavailable", status);
    assert.equal(await read({ ...executed, occurrence_status: status, occurrence_head_revision: "0" }), "unavailable", status);
  }
  assert.equal(await read({ ...executed, occurrence_status: "healthy", occurrence_head_revision: "1", occurrence_producer_head_revision: "2" }), "unavailable", "a part of its steps was read");
});

test("the metrics leave out an instance with a gap and say so, however long nobody has read its steps", async () => {
  const lost = { occurrence_status: "lost", occurrence_head_revision: "2", occurrence_producer_head_revision: "2", occurrence_observed_at_epoch_ms: null };
  const read = async (changed: Row) => {
    const answer = await new PostgresqlFlowNodeMetricsReader({
      runtime: { query: async () => ({ rows: [{ ...finished, ...lost, ...changed }] }) } as never, maxAgeMs: 1_000,
    }).read(instance.definition);
    if (answer.kind !== "available" || answer.read.value.kind !== "available") return answer.kind;
    const { population: { processInstances, withGap, withoutSteps }, flowNodes } = answer.read.value.snapshot;
    return [answer.read.freshness?.observedAfterEpochMs, processInstances, withGap, withoutSteps, flowNodes.length];
  };
  const counted = { ...running, contribution_json: '{"headRevision":2,"final":false,"stopped":null,"steps":null,"gap":true}' };
  assert.deepEqual(await read(counted), [1_000, 1, 1, 0, 0]);
  assert.deepEqual(await read({ ...counted, now_epoch_ms: "900000", execution_status: "unavailable" }), [900_000, 1, 1, 0, 0]);
  assert.deepEqual(await read({ population_totals: { ...noTotals, instances: "7", with_gap: "7" }, exact_population_count: "7", registration_ordinal: null }), [1_000, 7, 7, 0, 0]);
  assert.equal(await read({ ...running, contribution_json: '{"headRevision":2,"final":false,"stopped":null,"steps":null}' }), "unavailable", "no writer leaves it");
});

const noTotals = { instances: "0", stopped_by_engine: "0", ended_outside_engine: "0", stopped_unknown: "0", without_steps: "0", with_gap: "0", released: "0" };

test("the metrics add the running instances to the totals of the finished ones, of which there may be any number", async () => {
  const count = (elementId: string, open: number, completed: number, cancelled: number) => ({
    element_id_hex: Buffer.from(elementId).toString("hex"), open_count: String(open), completed_count: String(completed), cancelled_count: String(cancelled) });
  const totals = { population_totals: { ...noTotals, instances: "5000", stopped_by_engine: "2", ended_outside_engine: "1", without_steps: "1" },
    step_totals: [count("Task_1", 2, 4_990, 7), count("\u0000 odd", 0, 1, 0), count("Gone", 0, 0, 0)] };
  const member = (index: number): Row => ({
    ...finished, registration_ordinal: String(index), population_ordinal: String(index), process_instance_id: Buffer.from(`running-${String(index)}`),
    public_identity_json: JSON.stringify({ ...instance, processInstanceId: `running-${String(index)}` }), ...running,
    contribution_json: JSON.stringify({ headRevision: 3, final: false, stopped: null, steps: [["Task_1", 1, 2, 0]] }),
  });
  const read = async (open: number, changed: Row = {}) => {
    const rows = open === 0 ? [{ ...finished, registration_ordinal: null }] : Array.from({ length: open }, (_, index) => member(index + 1));
    const context = { exact_population_count: String(5_000 + open), population_head: "9000", registration_count: "9000" };
    const answer = await new PostgresqlFlowNodeMetricsReader({
      runtime: { query: async () => ({ rows: rows.map((row, index) => ({ ...row, ...context, ...(index === 0 ? totals : {}), ...changed })) }) } as never, maxAgeMs: 1_000,
    }).read(instance.definition);
    return answer.kind === "available" && answer.read.value.kind === "available" ? answer.read.value.snapshot : answer.kind;
  };
  const nothing = await read(0);
  if (typeof nothing === "string") return assert.fail(nothing);
  assert.deepEqual(nothing.population, {
    processInstances: 5_000, label: "allRetainedEvidence", stopped: { stoppedByEngine: 2, endedOutsideEngine: 1, stoppedUnknown: 0 }, withoutSteps: 1, notYetCounted: 0, withGap: 0, released: 0 });
  assert.deepEqual(nothing.flowNodes.map(({ elementId, frequency, running, stopped }) => [elementId, frequency, running, stopped]),
    [["\u0000 odd", 1, 0, 0], ["Task_1", 4_999, 0, 2]]);
  const full = await read(1_000);
  if (typeof full === "string") return assert.fail(full);
  assert.equal(full.population.processInstances, 6_000);
  assert.deepEqual(full.flowNodes.find(({ elementId }) => elementId === "Task_1"),
    { elementId: "Task_1", frequency: 7_999, running: 1_000, completed: 6_990, cancelled: 7, stopped: 2, completedDuration: null });
  assert.equal(await read(1_001), "unavailable");
  assert.equal(await read(1, { observation: "closed" }), "unavailable", "its end is not stored yet");
  assert.equal(await read(1, { contribution_json: null }), "unavailable", "nothing was counted of it");
});

test("the metrics report damage in what is stored, and stay quiet about a projection that is only not current", async () => {
  const other = { ...finished, process_instance_id: Buffer.from("Instance_2") };
  const reported = async (rows: readonly Row[]) => {
    const recorded = recordingInternalFailures();
    const reader = new PostgresqlFlowNodeMetricsReader({ runtime: { query: async () => ({ rows }) } as never, maxAgeMs: 1_000 });
    const response = await new FlowNodeMetricsHttpRoutes({
      actors: { resolveActor: () => ({ id: "operator", groups: [] }) },
      authorization: { decide: () => "permitted" },
      aggregation: { get: async () => flowNodeMetricsAnswer(await reader.read(instance.definition)) },
      reportInternalFailure: recorded.reporter,
    } as never).handle(new Request("http://platform.test/api/v1/definitions/Process_1/versions/1/flow-node-metrics"));
    assert.equal(response?.status, rows[0] === finished && rows.length === 1 ? 200 : 503);
    return recorded.reports.length;
  };
  assert.equal(await reported([finished]), 0);
  const openStep = (finished.occurrence_rows as readonly Row[]).map((row) => (
    { ...row, occurrence_json: String(row.occurrence_json).replace('"terminal":"cancelled"', '"terminal":null') }));
  for (const [state, changed] of Object.entries<Row>({
    "not observed yet": { ...running, occurrence_observed_at_epoch_ms: null },
    "observed too long ago": { ...running, now_epoch_ms: "100000" },
    "no answer about the instance": { observation: "indeterminate" },
    "no occurrences for too long": { ...noOccurrences, now_epoch_ms: "100000" },
    "closed, and its occurrences are behind for too long": { now_epoch_ms: "100000", occurrence_head_revision: "2", occurrence_producer_head_revision: "2",
      occurrence_batches: (finished.occurrence_batches as readonly unknown[]).slice(0, 1), occurrence_rows: openStep },
    "closed, and an occurrence is still open": { occurrence_rows: openStep, occurrence_batches: [(finished.occurrence_batches as readonly unknown[])[0],
      { ...(finished.occurrence_batches as readonly Row[])[1], batch_json: JSON.stringify({ ...occurrenceSecondPage().batches[0]!, commandId: "command-failure", transitions: [] }) }] },
    "the engine did not answer": { execution_status: "unavailable" },
    "counted before the instance went on": { ...running, contribution_json: '{"headRevision":2,"final":false,"stopped":null,"steps":[]}' },
  })) assert.equal(await reported([{ ...finished, ...changed }]), 0, state);
  for (const [damage, changed] of Object.entries<Row>({
    "a status column that contradicts the state": { current_process_status: "completed" },
    "a mark column that contradicts the state": { current_stopped: "stoppedByEngine" },
    "a record that is gone": { execution_records: [] },
    "a registration of another version": { definition_version: "2" },
    "a population whose count drifted": { registration_count: "2" },
    "totals that do not fit the population": { exact_population_count: "2" },
    "a sum below zero": { exact_population_count: "0", population_totals: { ...noTotals, instances: "-1" } },
    "sums of steps without instances": { step_totals: [{ element_id_hex: "41", open_count: "0", completed_count: "1", cancelled_count: "0" }] },
    "a stored contribution that no writer leaves": { with_history: false, contribution_json: '{"headRevision":3}' },
  })) assert.equal(await reported([{ ...finished, ...changed }]), 1, damage);
  const two = { exact_population_count: "2", population_head: "2", registration_count: "2" };
  assert.equal(await reported([{ ...finished, ...two, observation: "indeterminate" }, { ...other, ...two }]), 1, "damage behind an instance that is not current");
});

test("the metrics count the open step of an instance that stopped without an end as stopped, however old its reading is", async () => {
  const { batches, current } = firstPage();
  const stored = batches[0]!;
  const range = { from_revision: "0", through_revision: "2", command_id_hex: Buffer.from(stored.commandId).toString("hex") };
  const read = async (changed: Row) => await new PostgresqlFlowNodeMetricsReader({
    runtime: { query: async () => ({ rows: [{
      ...finished, now_epoch_ms: "100000", current_process_status: "running",
      execution_head_revision: "2", execution_producer_head_revision: "2", occurrence_head_revision: "2", occurrence_producer_head_revision: "2",
      execution_current_json: canonical({ ...current, stopped: "stoppedByEngine" }), current_stopped: "stoppedByEngine",
      execution_batches: [{ ...range, batch_json: canonical(stored) }],
      execution_records: stored.transitions.map((record) => ({ revision: String(record.revision), batch_from_revision: "0", record_json: canonical(record) })),
      occurrence_batches: [{ ...range, batch_json: JSON.stringify(occurrenceFirstPage().batches[0]) }],
      occurrence_rows: [[startEventOccurrence, 1, "startEvent", "completed"], [taskOccurrence, 2, "userTask", null]].map(([occurrence, startRevision, sourceType, terminal]) => ({
        start_revision: String(startRevision), start_index: "0", occurrence_json: JSON.stringify({ occurrence, startRevision, startIndex: 0, sourceType, terminal }) })),
      ...changed,
    }] }) } as never, maxAgeMs: 1_000,
  }).read(instance.definition);
  const stopped = await read({});
  if (stopped.kind !== "available" || stopped.read.value.kind !== "available") return assert.fail(JSON.stringify(stopped));
  const { population, flowNodes } = stopped.read.value.snapshot;
  assert.deepEqual(population.stopped, { stoppedByEngine: 1, endedOutsideEngine: 0, stoppedUnknown: 0 });
  assert.deepEqual(flowNodes.map(({ elementId, frequency, running, stopped }) => [elementId, frequency, running, stopped]),
    [["StartEvent_1", 1, 0, 0], ["Task_1", 1, 0, 1]]);
  const ended = { execution_current_json: canonical(current), current_stopped: null, execution_status: "endedOutside",
    execution_observed_at_epoch_ms: null, observation: "active" };
  const counted = async (changed: Row) => {
    const answer = await read(changed);
    if (answer.kind !== "available" || answer.read.value.kind !== "available") return answer.kind;
    const { population: { stopped: reasons, withoutSteps }, flowNodes: nodes } = answer.read.value.snapshot;
    return [reasons.endedOutsideEngine, reasons.stoppedByEngine, withoutSteps, nodes.length];
  };
  const unreadSteps = { ...noOccurrences, occurrence_identity_json: JSON.stringify(identity), occurrence_status: "endedOutside", occurrence_head_revision: "0" };
  assert.deepEqual(await counted(ended), [1, 0, 0, 2], "an instance that can be read no more counts with its last state");
  assert.deepEqual(await counted({ ...ended, ...noOccurrences }), [1, 0, 1, 0]);
  assert.deepEqual(await counted({ ...ended, ...noOccurrences, execution_current_json: null, current_process_status: null, execution_batches: [], execution_records: [],
    execution_head_revision: "0", execution_producer_head_revision: null }), [1, 0, 1, 0], "nothing was stored of it");
  assert.deepEqual(await counted(unreadSteps), [0, 1, 1, 0], "its state was read in time and its steps were not");
  assert.equal(await counted({ ...unreadSteps, execution_current_json: canonical(current), current_stopped: null }), "unavailable");
  const unmarked = { execution_current_json: canonical(current), current_stopped: null };
  assert.equal((await read(unmarked)).kind, "unavailable", "its last reading may be from before it closed");
  assert.equal((await read({ current_stopped: null })).kind, "unavailable", "the column disagrees with the stored state");
});
