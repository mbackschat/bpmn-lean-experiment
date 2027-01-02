/** What the flow-node metrics tell of each kind of instance. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { recordingInternalFailures } from "@bpmn-lean/platform-contracts/testing";
import {
  flowNodeMetricsAnswer,
  FlowNodeMetricsHttpRoutes,
  PostgresqlFlowNodeMetricsReader,
} from "@bpmn-lean/platform-operate";
import type { PostgresqlQuery } from "@bpmn-lean/platform-postgresql-runtime";

import { registration } from "./execution-publication-fixture.ts";

const { instance } = registration;
const digest = instance.definition.source.sha256;

type Row = Readonly<Record<string, unknown>>;

/** The one row of a finished instance, as the metrics statement gives it. */
const finished: Row = {
  now_epoch_ms: "1000", last_answer_at_epoch_ms: "1000", population_head: "1", registration_count: "1", lost_records: "0", exact_population_count: "1", deleted_count: null, population_totals: null, step_totals: [],
  contribution_json: '{"headRevision":3,"final":true,"stopped":null,"steps":[["StartEvent_1",0,1,0],["Task_1",0,0,1]]}',
  registration_ordinal: "1", population_ordinal: "1", registered_at_epoch_ms: "100",
  process_instance_id: Buffer.from(instance.processInstanceId), process_id: Buffer.from(instance.definition.processId), definition_version: "1",
  source_sha256: digest, public_identity_json: JSON.stringify(instance), process_locator: Buffer.from(registration.locator), observation: "closed",
  execution_process_status: "completed", execution_stopped: null,
  execution_status: "healthy", execution_head_revision: "3", execution_producer_head_revision: "3", confirmed_at_epoch_ms: "900",
  occurrence_status: "healthy", occurrence_head_revision: "3", occurrence_producer_head_revision: "3",
};

/** What differs where the instance goes on. */
const running = { contribution_json: '{"headRevision":3,"final":false,"stopped":null,"steps":[["Task_1",1,0,0]]}', observation: "active", execution_process_status: "running" };

test("the metrics count a finished instance of which nobody knows when it was confirmed last, and no such running one", async () => {
  const read = async (changed: Row) => await new PostgresqlFlowNodeMetricsReader({
    runtime: { query: async ({ text }: PostgresqlQuery) => {
      assert.doesNotMatch(text, /_batches|publication_records|operate_flow_node_occurrences/u, "it reads no history");
      return { rows: [{ ...finished, ...changed }] };
    } } as never, maxAgeMs: 1_000,
  }).read(instance.definition);
  const unconfirmed = { confirmed_at_epoch_ms: null };
  const confirmed = await read({});
  assert.equal(confirmed.kind === "available" ? confirmed.read.freshness?.observedAfterEpochMs : confirmed.kind, 1_000);
  assert.deepEqual(await read(unconfirmed), confirmed);
  assert.deepEqual(await read({ ...unconfirmed, observation: "active" }), confirmed, "nothing can follow its end, however its registration stands");
  assert.equal((await read(running)).kind, "available");
  assert.equal((await read({ ...running, ...unconfirmed })).kind, "unavailable");
});

test("the metrics count an instance whose execution went on as it was at the revision of its steps, no longer ago than any other", async () => {
  const read = async (changed: Row) => {
    const answer = await new PostgresqlFlowNodeMetricsReader({
      runtime: { query: async () => ({ rows: [{ ...finished, ...running, contribution_json: '{"headRevision":2,"final":false,"stopped":null,"steps":[["Task_1",1,0,0]]}',
        occurrence_head_revision: "2", occurrence_producer_head_revision: "2", confirmed_at_epoch_ms: "500", ...changed }] }) } as never, maxAgeMs: 1_000,
    }).read(instance.definition);
    if (answer.kind !== "available" || answer.read.value.kind !== "available") return answer.kind;
    const { population, flowNodes } = answer.read.value.snapshot;
    return [answer.read.freshness?.observedAfterEpochMs, population.processInstances, flowNodes.map(({ elementId, running }) => [elementId, running])];
  };
  const asItWas = [500, 1, [["Task_1", 1]]];
  assert.deepEqual(await read({}), asItWas);
  assert.deepEqual(await read({ observation: "closed" }), asItWas, "it is over since");
  assert.deepEqual(await read({ execution_producer_head_revision: "4" }), asItWas, "the engine is further still");
  assert.deepEqual(await read({ now_epoch_ms: "1501" }), asItWas, "and however long ago that was");
  assert.equal(await read({ confirmed_at_epoch_ms: "1001" }), "unavailable", "from the future");
  assert.equal(await read({ execution_status: "gap" }), "unavailable");
  assert.equal(await read({ occurrence_status: "unavailable" }), "unavailable");
  assert.equal(await read({ occurrence_producer_head_revision: "3" }), "unavailable");
  assert.equal(await read({ execution_head_revision: "1" }), "unavailable");
  assert.equal(await read({ occurrence_head_revision: "3", occurrence_producer_head_revision: "3" }), "unavailable", "its steps went on");
  const closed = { observation: "closed", execution_head_revision: "2" };
  assert.deepEqual(await read(closed), asItWas, "it is over, and its end was never read");
  assert.equal(await read({ ...closed, execution_process_status: "completed" }), "unavailable", "its end is stored, and a step of it is still open");
  assert.equal(await read({ ...closed, confirmed_at_epoch_ms: null }), "unavailable", "and nobody knows when it was read");
});

test("the metrics say why there are none", async () => {
  const why = async (rows: readonly Row[]) => {
    const read = await new PostgresqlFlowNodeMetricsReader({ runtime: { query: async () => ({ rows }) } as never, maxAgeMs: 1_000 }).read(instance.definition);
    return read.kind === "unavailable" ? read.why : read.kind;
  };
  const nothingKnown = "The platform cannot count the steps of any Process instance of this version at the moment. This usually passes by itself while the engine answers. Where it does not, the Incidents page or the platform's log names the instances.";
  assert.equal(await why([{ ...unread, now_epoch_ms: "99900" }]), nothingKnown, "it was registered long ago and never read");
  for (const at of ["0", null, "1001"]) assert.equal(await why([{ ...finished, ...running, confirmed_at_epoch_ms: at }]), nothingKnown, String(at));
  assert.equal(await why([{ ...finished, contribution_json: null }]), nothingKnown, "its steps are stored and not counted yet");
  assert.equal(await why([{ ...finished, ...running, now_epoch_ms: "99900" }]), "available", "an old state is counted");
  assert.equal(await why(Array.from({ length: 1_001 }, () => finished)), "This version has more than 1000 Process instances that are open or not yet counted, and the metrics take no more.");
  assert.equal(await why([{ ...finished, registration_count: "2" }]), undefined, "damage is reported to the log alone");
});

test("the metrics say how many of the open instances count as they were too long ago, so that one that is stuck does not stand for all", async () => {
  const member = (index: number, changed: Row): Row => ({
    ...finished, ...changed, exact_population_count: "5", population_head: "5", registration_count: "5", registration_ordinal: String(index), population_ordinal: String(index),
    process_instance_id: Buffer.from(`Instance_${String(index)}`), public_identity_json: JSON.stringify({ ...instance, processInstanceId: `Instance_${String(index)}` }),
  });
  const read = async (changed: Row, each: Row = {}) => {
    const rows = [member(1, {}), member(2, running), member(3, { ...running, ...changed }), member(4, { ...unread, registered_at_epoch_ms: "900" }),
      member(5, { ...running, contribution_json: '{"headRevision":2,"final":false,"stopped":null,"steps":null,"gap":true}' })];
    const answer = await new PostgresqlFlowNodeMetricsReader({ runtime: { query: async () => ({ rows: rows.map((row) => ({ ...row, ...each })) }) } as never, maxAgeMs: 1_000 }).read(instance.definition);
    if (answer.kind !== "available" || answer.read.value.kind !== "available") return assert.fail(String(answer.kind === "unavailable" ? answer.cause ?? answer.why : answer.kind));
    return [answer.read.freshness, answer.read.value.snapshot.aged, answer.read.value.snapshot.flowNodes.find(({ elementId }) => elementId === "Task_1")?.running];
  };
  const freshness = (observedAfterEpochMs: number, nowEpochMs = 1_600) => ({ observedAfterEpochMs, nowEpochMs, maxAgeMs: 1_000 });
  const now = { now_epoch_ms: "1600", last_answer_at_epoch_ms: "1600" };
  assert.deepEqual(await read({}, now), [freshness(900), undefined, 2]);
  assert.deepEqual(await read({ confirmed_at_epoch_ms: "500" }, now),
    [freshness(500), { processInstances: 1, ofProcessInstances: 4, oldestEpochMs: 500, nothingReadSinceEpochMs: null }, 2], "one is stuck, and the finished one is none of the four");
  for (const [last, told] of [["950", 950], ["800", 900]] as const) {
    const silent = await new PostgresqlFlowNodeMetricsReader({
      runtime: { query: async () => ({ rows: [{ ...finished, ...running, now_epoch_ms: "99900", last_answer_at_epoch_ms: last }] }) } as never, maxAgeMs: 1_000 }).read(instance.definition);
    assert.deepEqual(silent.kind === "available" && silent.read.value.kind === "available" ? silent.read.value.snapshot.aged : silent,
      { processInstances: 1, ofProcessInstances: 1, oldestEpochMs: 900, nothingReadSinceEpochMs: told }, "the engine is silent, and nothing was read before what is counted");
  }
});

const noOccurrences = { occurrence_status: null, occurrence_head_revision: null, occurrence_producer_head_revision: null };
/** A registration whose execution and steps were never read. */
const unread: Row = { ...finished, ...noOccurrences, contribution_json: null, observation: "active", execution_status: null,
  execution_head_revision: null, execution_producer_head_revision: null, confirmed_at_epoch_ms: null };

test("the metrics leave out an instance whose steps were not read in full or cannot be dated and say so, whatever keeps them from it and for how long", async () => {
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
  const executed = { execution_status: "healthy", execution_head_revision: "2", execution_producer_head_revision: "2" };
  assert.deepEqual(await read(executed), leftOut, "its execution was read, and its steps were not");
  assert.deepEqual(await read({ ...executed, execution_producer_head_revision: "3" }), leftOut, "a part of its execution was read");
  assert.deepEqual(await read({ ...executed, observation: "closed" }), leftOut, "it is over already");
  assert.deepEqual(await read({ registered_at_epoch_ms: "1", now_epoch_ms: "1001" }), [1, ...leftOut.slice(1)]);
  const notOld = [900, ...leftOut.slice(1)];
  assert.deepEqual(await read({ registered_at_epoch_ms: "1", now_epoch_ms: "1002" }), notOld, "it is not new any more, and the age is that of what is counted");
  assert.deepEqual(await read({ registered_at_epoch_ms: null }), notOld, "it is from before the time was stored");
  assert.equal(await read({ observation: "indeterminate" }), "unavailable");
  for (const status of ["gap", "unavailable"]) {
    assert.deepEqual(await read({ ...executed, execution_status: status }), notOld, status);
    assert.deepEqual(await read({ ...executed, occurrence_status: status, occurrence_head_revision: "0" }), notOld, status);
  }
  const partly = { ...executed, occurrence_status: "healthy", occurrence_head_revision: "1", occurrence_producer_head_revision: "2" };
  assert.deepEqual(await read({ ...partly, confirmed_at_epoch_ms: "0", contribution_json: '{"headRevision":1,"final":false,"stopped":null,"steps":[["Task_1",1,0,0]]}' }), notOld, "a part of its steps was read");
  assert.deepEqual(await read(partly), notOld, "nobody has counted what was read, or its stored steps are damaged and nobody can");
  const openOnes = await new PostgresqlFlowNodeMetricsReader({ runtime: { query: async () => ({ rows: [{ ...finished, ...running, ...two, now_epoch_ms: "99900" },
    { ...finished, ...other, ...two, contribution_json: null }] }) } as never, maxAgeMs: 1_000 }).read(instance.definition);
  assert.equal(openOnes.kind === "available" && openOnes.read.value.kind === "available" ? openOnes.read.value.snapshot.aged?.ofProcessInstances : openOnes.kind, 1,
    "one that is over and not counted yet is no open one");
  const counted = { ...finished, ...running, ...other };
  assert.deepEqual(await read({ ...counted, confirmed_at_epoch_ms: "0" }), notOld, "its history was never whole");
  assert.deepEqual(await read({ ...counted, confirmed_at_epoch_ms: null }), notOld, "nobody has read it since an update");
  assert.deepEqual(await read({ ...counted, confirmed_at_epoch_ms: "1001" }), notOld, "the clock of the database was put back");
  assert.equal(await read({ ...counted, confirmed_at_epoch_ms: "-1" }), "unavailable", "no writer leaves such a time");
});

test("the metrics leave out an instance with a gap and say so, however long nobody has read its steps", async () => {
  const lost = { occurrence_status: "lost", occurrence_head_revision: "2", occurrence_producer_head_revision: "2", confirmed_at_epoch_ms: null };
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
  const unread = await read(1, { confirmed_at_epoch_ms: "0" });
  assert.deepEqual(typeof unread === "string" ? unread : [unread.population.processInstances, unread.population.notYetCounted, unread.flowNodes.length], [5_001, 1, 2], "the finished ones stay");
  const uncounted = await read(1, { contribution_json: null });
  assert.deepEqual(typeof uncounted === "string" ? uncounted : [uncounted.population.notYetCounted, uncounted.flowNodes.length], [1, 2], "nothing was counted of it");
});

test("the metrics go on where records of instances are lost, and say by how many they may be wrong", async () => {
  const read = async (changed: Row) => {
    const answer = await new PostgresqlFlowNodeMetricsReader({ runtime: { query: async () => ({ rows: [{ ...finished, ...running, ...changed }] }) } as never, maxAgeMs: 1_000 }).read(instance.definition);
    if (answer.kind !== "available" || answer.read.value.kind !== "available") return answer.kind;
    const { processInstances, lostRecords } = answer.read.value.snapshot.population;
    return [processInstances, lostRecords];
  };
  assert.deepEqual(await read({}), [1, undefined]);
  assert.deepEqual(await read({ population_head: "3", lost_records: "2" }), [1, 2], "of which version they were is not known");
  assert.deepEqual(await read({ population_head: "3", lost_records: "1" }), [1, 1], "somebody has dealt with the other one");
  assert.deepEqual(await read({ population_head: "3" }), [1, undefined], "somebody has dealt with both");
  const totals = { population_totals: { ...noTotals, instances: "7" }, population_head: "20", lost_records: "2" };
  assert.deepEqual(await read({ ...totals, registration_count: "18", exact_population_count: "7" }), [8, 2], "the totals still count one of the two");
  assert.deepEqual(await read({ ...totals, registration_count: "18", exact_population_count: "6" }), [8, 2], "and here both");
  assert.deepEqual(await read({ ...totals, lost_records: "0", registration_count: "18", exact_population_count: "6" }), [8, 2], "whatever was dealt with, these totals still count both");
  assert.deepEqual(await read({ ...totals, lost_records: "0", registration_count: "18", exact_population_count: "7" }), [8, 1], "and these one");
  assert.deepEqual(await read({ ...totals, lost_records: "0", registration_count: "18", exact_population_count: "8" }), [8, undefined], "and these none");
  assert.equal(await read({ ...totals, registration_count: "18", exact_population_count: "5" }), "unavailable", "the totals count more than were ever lost");
  assert.equal(await read({ ...totals, registration_count: "18", exact_population_count: "9" }), "unavailable", "the totals count too few");
  assert.deepEqual(await read({ ...totals, lost_records: "0", registration_count: "15", exact_population_count: "5", deleted_count: "3" }), [8, undefined], "three were deleted, and the totals go on counting them");
  assert.equal(await read({ ...totals, registration_count: "15", exact_population_count: "6", deleted_count: "3" }), "unavailable", "more were deleted than the totals count");
  assert.equal(await read({ registration_count: "2" }), "unavailable", "more are registered than were ever counted");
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
  for (const [state, changed] of Object.entries<Row>({
    "nobody knows when it was confirmed": { ...running, confirmed_at_epoch_ms: null },
    "no answer about the instance": { observation: "indeterminate" },
    "no occurrences for too long": { ...noOccurrences, contribution_json: null, now_epoch_ms: "100000" },
    "nobody has counted it": { contribution_json: null },
    "closed, and its occurrences are behind for too long": { ...running, now_epoch_ms: "100000", observation: "closed", occurrence_head_revision: "2", occurrence_producer_head_revision: "2" },
    "closed, and an occurrence is still open": { ...running, observation: "closed", execution_process_status: "completed" },
    "the engine did not answer": { ...running, execution_status: "unavailable" },
    "counted before the instance went on": { ...running, contribution_json: '{"headRevision":2,"final":false,"stopped":null,"steps":[]}' },
  })) assert.equal(await reported([{ ...finished, ...changed }]), 0, state);
  for (const [damage, changed] of Object.entries<Row>({
    "a time that no writer leaves": { ...running, confirmed_at_epoch_ms: "-1" },
    "a registration of another version": { definition_version: "2" },
    "a population whose count drifted": { registration_count: "2" },
    "totals that do not fit the population": { exact_population_count: "2" },
    "a sum below zero": { exact_population_count: "0", population_totals: { ...noTotals, instances: "-1" } },
    "sums of steps without instances": { step_totals: [{ element_id_hex: "41", open_count: "0", completed_count: "1", cancelled_count: "0" }] },
    "a stored contribution that no writer leaves": { contribution_json: '{"headRevision":3}' },
  })) assert.equal(await reported([{ ...finished, ...changed }]), 1, damage);
  const two = { exact_population_count: "2", population_head: "2", registration_count: "2" };
  assert.equal(await reported([{ ...finished, ...two, observation: "indeterminate" }, { ...other, ...two }]), 1, "damage behind an instance that is not current");
});

test("the metrics count the open step of an instance that stopped without an end as stopped, however old its reading is", async () => {
  const contribution = (final: boolean, stopped: string | null, steps: unknown = [["StartEvent_1", 0, 1, 0], ["Task_1", 1, 0, 0]]) =>
    ({ contribution_json: JSON.stringify({ headRevision: 2, final, stopped, steps }) });
  const read = async (changed: Row) => await new PostgresqlFlowNodeMetricsReader({
    runtime: { query: async () => ({ rows: [{
      ...finished, now_epoch_ms: "100000",
      execution_head_revision: "2", execution_producer_head_revision: "2", occurrence_head_revision: "2", occurrence_producer_head_revision: "2",
      ...contribution(true, "stoppedByEngine"), ...changed,
    }] }) } as never, maxAgeMs: 1_000,
  }).read(instance.definition);
  const stopped = await read({});
  if (stopped.kind !== "available" || stopped.read.value.kind !== "available") return assert.fail(JSON.stringify(stopped));
  const { population, flowNodes } = stopped.read.value.snapshot;
  assert.deepEqual(population.stopped, { stoppedByEngine: 1, endedOutsideEngine: 0, stoppedUnknown: 0 });
  assert.deepEqual(flowNodes.map(({ elementId, frequency, running, stopped }) => [elementId, frequency, running, stopped]),
    [["StartEvent_1", 1, 0, 0], ["Task_1", 1, 0, 1]]);
  const ended = { ...contribution(true, "endedOutsideEngine"), execution_status: "endedOutside", confirmed_at_epoch_ms: null, observation: "active" };
  const counted = async (changed: Row) => {
    const answer = await read(changed);
    if (answer.kind !== "available" || answer.read.value.kind !== "available") return answer.kind;
    const { population: { stopped: reasons, withoutSteps }, flowNodes: nodes } = answer.read.value.snapshot;
    return [reasons.endedOutsideEngine, reasons.stoppedByEngine, withoutSteps, nodes.length];
  };
  assert.deepEqual(await counted(ended), [1, 0, 0, 2], "an instance that can be read no more counts with its last state");
  assert.deepEqual(await counted({ ...ended, ...noOccurrences, ...contribution(true, "endedOutsideEngine", null) }), [1, 0, 1, 0]);
  const unreadSteps = { ...noOccurrences, occurrence_status: "endedOutside", occurrence_head_revision: "0" };
  assert.deepEqual(await counted({ ...unreadSteps, ...contribution(true, "stoppedByEngine", null) }), [0, 1, 1, 0], "its state was read in time and its steps were not");
  assert.equal(await counted({ ...unreadSteps, contribution_json: null }), "unavailable");
  assert.equal((await read(contribution(false, null))).kind, "unavailable", "its end is stored, and not that of each step");
  const last = await read({ ...contribution(false, null), execution_process_status: "running" });
  assert.deepEqual(last.kind === "available" && last.read.value.kind === "available" ? [last.read.freshness?.observedAfterEpochMs, last.read.value.snapshot.aged?.processInstances] : last, [900, 1],
    "its end was never read, so it counts as it was read last");
});
