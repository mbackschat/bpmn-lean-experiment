import assert from "node:assert/strict";
import { test } from "node:test";

import { serializeCanonicalExecutionPublicationValue } from "@bpmn-lean/platform-contracts";
import type { ExecutionPublicationPage } from "@bpmn-lean/platform-contracts";
import { recordingInternalFailures } from "@bpmn-lean/platform-contracts/testing";
import {
  ExecutionPublicationHttpRoutes,
  PostgresqlExecutionProjectionReader,
} from "@bpmn-lean/platform-operate";

import { firstPage, identity, registration, secondPage } from "./execution-publication-fixture.ts";

const path = "/api/v1/process-instances/Instance_1/execution";
const canonical = (value: unknown) => new TextDecoder().decode(serializeCanonicalExecutionPublicationValue(value));

const { instance } = registration;
/** The columns one row repeats, of a healthy instance whose head is at revision 3. */
const context = {
  now_epoch_ms: "1000",
  population_head: "1",
  registration_count: "1",
  registration_ordinal: "1",
  population_ordinal: "1",
  process_instance_id: Buffer.from(instance.processInstanceId),
  process_id: Buffer.from(instance.definition.processId),
  definition_version: "1",
  source_sha256: instance.definition.source.sha256,
  public_identity_json: JSON.stringify(instance),
  process_locator: Buffer.from("locator"),
  observation: "active",
  identity_json: canonical(identity),
  status: "healthy",
  head_revision: "3",
  producer_head_revision: "3",
  current_json: canonical(secondPage().current),
  last_complete_observed_at_epoch_ms: "999",
  current_process_status: "running", current_stopped: null, execution_gaps: [],
  occurrence_identity_json: JSON.stringify(identity),
  occurrence_status: "healthy",
  occurrence_head_revision: "3",
  occurrence_producer_head_revision: "3",
  occurrence_observed_at_epoch_ms: "999",
  occurrence_open_count: "1",
} as const;
/** An execution page applied before the head it knows of is reached, as recovery writes it (`postgresql-execution-recovery-storage.ts`). */
const behind = { current_json: null, current_process_status: null, last_complete_observed_at_epoch_ms: null } as const;
const noBatch = {
  lies_around: null,
  from_revision: null, through_revision: null, command_id: null, batch_json: null,
  revision: null, batch_from_revision: null, record_json: null,
} as const;

type Row = Readonly<Record<string, unknown>>;

/** The rows the statement gives for the batches it selects: one for each transition, or one without a batch. */
function rowsOf(batches: ExecutionPublicationPage["batches"], changed: Row = {}): readonly Row[] {
  const rows = batches.flatMap((batch) => batch.transitions.map((transition) => ({
    lies_around: false,
    from_revision: String(batch.fromRevision),
    through_revision: String(batch.throughRevision),
    command_id: Buffer.from(batch.commandId),
    batch_json: canonical(batch),
    revision: String(transition.revision),
    batch_from_revision: String(batch.fromRevision),
    record_json: canonical(transition),
  })));
  return (rows.length === 0 ? [noBatch] : rows).map((row) => ({ ...context, ...row, ...changed }));
}

const [first] = firstPage().batches;
const [second] = secondPage().batches;
/** The batch in a form of no writer, though its text is canonical and its columns and records agree with it. */
const foreign = (batch: ExecutionPublicationPage["batches"][number]) => ({ ...batch, extra: true });

/** The rows for a cursor that starts no batch: those of the last batch that starts before it, then those of the batches after it. */
const around = (batch: ExecutionPublicationPage["batches"][number], changed: Row = {}, after: ExecutionPublicationPage["batches"] = [], head: Row = {}): readonly Row[] =>
  [...rowsOf([batch], { lies_around: true, ...head, ...changed }), ...after.length === 0 ? [] : rowsOf(after, head)];

/** A history of `count` batches of one revision each, and the columns of its head. */
function longHistory(count: number): Readonly<{ batches: ExecutionPublicationPage["batches"]; head: Row }> {
  const batches = Array.from({ length: count }, (_, index) => ({
    ...second!, commandId: `command-${String(index)}`, fromRevision: index, throughRevision: index + 1,
    transitions: [{ ...second!.transitions[0], revision: index + 1 }] as const,
  }));
  const head = String(count);
  return { batches, head: { head_revision: head, producer_head_revision: head, occurrence_head_revision: head, occurrence_producer_head_revision: head,
    current_json: canonical({ ...secondPage().current, revision: count }) } };
}

async function answer(rows: readonly Row[], target: string): Promise<readonly [status: number | undefined, reports: number]> {
  const recorded = recordingInternalFailures();
  const response = await new ExecutionPublicationHttpRoutes({
    actors: { resolveActor: () => ({ id: "operator-1", groups: [] }) },
    authorization: { decide: () => "permitted" },
    projectedReads: new PostgresqlExecutionProjectionReader({ runtime: { query: async () => ({ rows }) } as never, maxAgeMs: 1_000 }),
    reportInternalFailure: recorded.reporter,
  } as never).handle(new Request(`http://platform.test${target}`));
  return [response?.status, recorded.reports.length];
}

test("serves a healthy projection from its retained batches", async () => {
  assert.deepEqual(await answer(rowsOf([first!, second!]), `${path}?afterRevision=0`), [200, 0]);
  assert.deepEqual(await answer(rowsOf([first!, second!]), `${path}/export`), [200, 0]);
  assert.deepEqual(await answer(rowsOf([second!]), `${path}?afterRevision=2`), [200, 0]);
  assert.deepEqual(await answer(rowsOf([]), `${path}?afterRevision=3`), [200, 0]);
});

test("blames the caller for a cursor past the head or inside a batch, the last batch too", async () => {
  assert.deepEqual(await answer(rowsOf([]), `${path}?afterRevision=4`), [400, 0]);
  assert.deepEqual(await answer(around(first!, {}, [second!]), `${path}?afterRevision=1`), [400, 0]);
  const last = { head_revision: "2", producer_head_revision: "2", occurrence_head_revision: "2", occurrence_producer_head_revision: "2",
    current_json: canonical(firstPage().current) };
  assert.deepEqual(await answer(around(first!, {}, [], last), `${path}?afterRevision=1`), [400, 0]);
});

test("blames no caller on the word of a batch that contradicts itself or the head", async () => {
  for (const [name, drift] of Object.entries({
    "its end moved past the head": { through_revision: "4" },
    "its end moved before the cursor": { through_revision: "1" },
    "its payload cannot be read": { batch_json: "{" },
    "its command differs": { command_id: Buffer.from("other") },
    "its records differ": { record_json: "{}" },
  })) {
    assert.deepEqual(await answer(around(first!, drift, [second!]), `${path}?afterRevision=1`), [503, 1], name);
    assert.deepEqual(await answer(around(first!, drift), `${path}?afterRevision=3`), [200, 0], `${name}: the head is a valid cursor`);
  }
  assert.deepEqual(await answer(around(first!, {}, [second!]).slice(1), `${path}?afterRevision=1`), [503, 1], "its first record is lost");
  assert.deepEqual(await answer(around(first!), `${path}?afterRevision=1`), [503, 1], "the batch after it is lost");
  assert.deepEqual(await answer(around(first!, {}, [foreign(second!)]), `${path}?afterRevision=1`), [503, 1], "the batch after it has another form");
  const past = { ...first!, throughRevision: 4, transitions: [...first!.transitions, { ...second!.transitions[0], revision: 3 }, { ...second!.transitions[0], revision: 4 }] as const };
  assert.deepEqual(await answer(around(past), `${path}?afterRevision=1`), [503, 1], "a whole batch past the head");
});

test("ends a page before the head only where its limit ends it", async () => {
  assert.deepEqual(await answer(rowsOf([first!]), `${path}?afterRevision=0&limit=1`), [200, 0]);
  assert.deepEqual(await answer(rowsOf([first!]), `${path}?afterRevision=0&limit=2`), [503, 1], "the batch from 2 to 3 is lost");
  assert.deepEqual(await answer(rowsOf([first!]), `${path}?afterRevision=0`), [503, 1]);
  const { batches, head } = longHistory(51);
  assert.deepEqual(await answer(rowsOf(batches.slice(0, 50), head), `${path}?afterRevision=0`), [200, 0], "the default limit");
});

test("serves a history with a gap although its occurrences stopped there, and refuses a cursor only inside the gap", async () => {
  const gaps = (...ranges: readonly (readonly [number, number])[]) => ranges.map(([after, through]) => ({
    after_revision: String(after), through_revision: String(through), noticed_at_epoch_ms: "900", early: false }));
  const lost = { occurrence_status: "lost", occurrence_head_revision: "0", occurrence_producer_head_revision: null, occurrence_observed_at_epoch_ms: null };
  const before = { ...lost, execution_gaps: gaps([0, 2]) };
  const upToHead = { ...lost, occurrence_head_revision: "2", occurrence_producer_head_revision: "2", execution_gaps: gaps([2, 3]) };
  assert.deepEqual(await answer(rowsOf([second!], before), `${path}/export`), [200, 0]);
  assert.deepEqual(await answer(rowsOf([second!], before), `${path}?afterRevision=0`), [200, 0]);
  assert.deepEqual(await answer(rowsOf([second!], before), `${path}?afterRevision=2`), [200, 0]);
  assert.deepEqual(await answer(rowsOf([second!], before), `${path}?afterRevision=1`), [400, 0]);
  assert.deepEqual(await answer(rowsOf([first!], upToHead), `${path}/export`), [200, 0]);
  assert.deepEqual(await answer(around(first!, upToHead), `${path}?afterRevision=2`), [200, 0], "the gap alone");
  assert.deepEqual(await answer(around(first!, upToHead), `${path}?afterRevision=1`), [400, 0]);
  assert.deepEqual(await answer(rowsOf([], { ...lost, execution_gaps: gaps([0, 1], [1, 3]) }), `${path}/export`), [200, 0]);
  for (const damaged of [gaps([0, 1]), gaps([1, 2]), gaps([0, 2], [3, 5])]) {
    assert.deepEqual(await answer(rowsOf([second!], { ...lost, execution_gaps: damaged }), `${path}/export`), [503, 1], JSON.stringify(damaged));
  }
  assert.deepEqual(await answer(rowsOf([second!], { ...before, last_complete_observed_at_epoch_ms: null }), `${path}/export`), [503, 0], "it is not current");
});

test("exports a history of any length", async () => {
  for (const count of [50, 51, 120]) {
    const { batches, head } = longHistory(count);
    assert.deepEqual(await answer(rowsOf(batches, head), `${path}/export`), [200, 0], String(count));
  }
});

test("reports a missing batch as retained corruption, for the export and any page", async () => {
  assert.deepEqual(await answer(rowsOf([second!]), `${path}/export`), [503, 1]);
  assert.deepEqual(await answer(rowsOf([second!]), `${path}?afterRevision=0`), [503, 1]);
  assert.deepEqual(await answer(rowsOf([]), `${path}?afterRevision=0`), [503, 1]);
  assert.deepEqual(await answer(around(first!), `${path}?afterRevision=2`), [503, 1], "the batch at a boundary of the retained prefix");
});

test("reports a gap and a projection that no writer leaves", async () => {
  for (const drift of [
    { registration_count: "2" },
    { population_head: null },
    { current_process_status: "completed" },
    { occurrence_identity_json: "{}" },
    { current_json: "{" },
    // Recovery never continues over a gap, so it lasts until somebody repairs it.
    { status: "gap" },
    { status: "gap", ...behind },
    { occurrence_status: "gap" },
    { occurrence_status: "gap", producer_head_revision: "4", ...behind },
    // Observed whole, yet behind its producer's head.
    { producer_head_revision: "4" },
    { occurrence_head_revision: "2" },
    // Occurrences are taken over only up to the retained execution head.
    { occurrence_producer_head_revision: "4", occurrence_observed_at_epoch_ms: null },
    { status: "other" },
    { head_revision: "0", ...behind },
    // An image recovery refuses to read (`execution-publication-storage.ts`), whatever else is not current.
    { producer_head_revision: "4", last_complete_observed_at_epoch_ms: null },
    { now_epoch_ms: "9000", current_json: canonical({ ...secondPage().current, revision: 2 }) },
    { now_epoch_ms: "9000", current_json: canonical({ ...secondPage().current, state: { ...secondPage().current!.state, kind: "other" } }) },
    { now_epoch_ms: "9000", current_process_status: "completed" },
    { now_epoch_ms: "9000", identity_json: "{}" },
    { status: "unavailable", current_json: canonical({ ...secondPage().current, revision: 2 }) },
    // Another instance's occurrences, though nobody would read them now.
    { occurrence_identity_json: "{}", occurrence_status: "unavailable", occurrence_observed_at_epoch_ms: null },
    { occurrence_identity_json: "{}", occurrence_observed_at_epoch_ms: null },
    { occurrence_identity_json: "{}", status: "unavailable" },
    { occurrence_identity_json: "{}", now_epoch_ms: "9000" },
  ]) {
    assert.deepEqual(await answer(rowsOf([first!, second!], drift), `${path}/export`), [503, 1], JSON.stringify(drift));
  }
});

test("stays quiet about a projection that is only not current", async () => {
  const absent = (prefix: string): Row => Object.fromEntries(Object.keys(context).filter((name) => name.startsWith(prefix)).map((name) => [name, null]));
  const noExecution = { status: null, identity_json: null, head_revision: null, producer_head_revision: null, ...behind };
  for (const cursor of ["/export", "?afterRevision=0", "?afterRevision=2"]) {
    assert.deepEqual(await answer(rowsOf([], noExecution), `${path}${cursor}`), [503, 0], `no execution yet, ${cursor}`);
  }
  for (const ordinary of [
    { ...absent("occurrence_"), occurrence_open_count: "0" },
    { status: "unavailable" },
    { occurrence_status: "unavailable" },
    { producer_head_revision: "4", ...behind },
    // The engine's head moved while it read the state, so its head page carried none.
    behind,
    // Written before the schema had the stamps; recovery observes every such instance again (`postgresql-operate-recovery-candidates.ts`).
    { last_complete_observed_at_epoch_ms: null },
    { occurrence_observed_at_epoch_ms: null },
    { last_complete_observed_at_epoch_ms: null, occurrence_observed_at_epoch_ms: null },
    { occurrence_head_revision: "2", occurrence_observed_at_epoch_ms: null },
    { occurrence_head_revision: "2", occurrence_producer_head_revision: "2" },
    { now_epoch_ms: "9000" },
    { now_epoch_ms: "9000", occurrence_head_revision: "2", occurrence_producer_head_revision: "2" },
    { observation: "closed", current_process_status: "completed", current_json: canonical({ ...secondPage().current, state: { ...secondPage().current!.state, status: "completed", openWaits: [] } }) },
    // The end of the execution closes the registration, and recovery reads the occurrences after it.
    ...[{ ...absent("occurrence_"), occurrence_open_count: "0" }, { occurrence_head_revision: "2", occurrence_producer_head_revision: "2" }].map((occurrences) => ({
      observation: "closed", current_json: canonical({ ...secondPage().current, stopped: "stoppedByEngine" }), current_stopped: "stoppedByEngine", ...occurrences })),
  ]) {
    assert.deepEqual(await answer(rowsOf([first!, second!], ordinary), `${path}/export`), [503, 0], JSON.stringify(ordinary));
  }
});

test("reports damaged batches and records of a projection that is not current, and blames no caller for its cursor", async () => {
  for (const [name, notCurrent] of Object.entries<Row>({
    "no stamp": { last_complete_observed_at_epoch_ms: null },
    "too old": { now_epoch_ms: "9000" },
    "no occurrences yet": { occurrence_status: null },
    "marked unavailable": { status: "unavailable" },
    "its producer is ahead": { producer_head_revision: "4", ...behind },
    "its state is not read yet": behind,
  })) {
    const whole = rowsOf([first!, second!], notCurrent);
    const target = `${path}?afterRevision=0`;
    assert.deepEqual(await answer(whole, `${path}/export`), [503, 0], name);
    assert.deepEqual(await answer(whole, target), [503, 0], name);
    for (const changed of [[foreign(first!), second!], [first!, foreign(second!)]]) {
      assert.deepEqual(await answer(rowsOf(changed, notCurrent), `${path}/export`), [503, 1], `${name}: a batch of another form`);
      assert.deepEqual(await answer(rowsOf(changed, notCurrent), target), [503, 1], `${name}: a batch of another form`);
    }
    assert.deepEqual(await answer(whole.slice(1), `${path}/export`), [503, 1], `${name}: the first record is lost`);
    assert.deepEqual(await answer(whole.slice(1), target), [503, 1], `${name}: the first record is lost`);
    assert.deepEqual(await answer(rowsOf([first!], notCurrent), `${path}/export`), [503, 1], `${name}: the last batch is lost`);
    assert.deepEqual(await answer(rowsOf([second!], notCurrent), target), [503, 1], `${name}: the first batch is lost`);
    assert.deepEqual(await answer(rowsOf([first!], notCurrent), `${target}&limit=1`), [503, 0], `${name}: a page its limit ends`);
    const inside = around(first!, notCurrent, [second!], notCurrent);
    assert.deepEqual(await answer(inside, `${path}?afterRevision=1`), [503, 0], `${name}: a cursor inside a batch`);
    assert.deepEqual(await answer(inside.slice(1), `${path}?afterRevision=1`), [503, 1], `${name}: a lost record around the cursor`);
    assert.deepEqual(await answer(around(first!, notCurrent, [], notCurrent), `${path}?afterRevision=1`), [503, 1], `${name}: a lost batch after the cursor's`);
    assert.deepEqual(await answer(rowsOf([], notCurrent), `${path}?afterRevision=4`), [503, 0], `${name}: a cursor past the head`);
  }
});

const freshnessOf = async (changed: Row) => {
  const reader = new PostgresqlExecutionProjectionReader({ runtime: { query: async () => ({ rows: rowsOf([first!, second!], changed) }) } as never, maxAgeMs: 1_000 });
  const read = await reader.export(instance.processInstanceId);
  return read.kind === "available" ? read.read.freshness : read;
};

test("names the older of the two observations a read rests on", async () => {
  assert.deepEqual(await freshnessOf({ occurrence_observed_at_epoch_ms: "950" }), { observedAfterEpochMs: 950, maxAgeMs: 1_000 });
  assert.deepEqual(await freshnessOf({ last_complete_observed_at_epoch_ms: "940" }), { observedAfterEpochMs: 940, maxAgeMs: 1_000 });
});

// No recovery family lists a closed terminal pair that is aligned and has no open occurrence, and nothing it could observe would change it.
test("serves a finished instance that nobody observed since the schema has the stamps, at the statement's time", async () => {
  const finished = { observation: "closed", current_process_status: "completed", occurrence_open_count: "0",
    current_json: canonical({ ...secondPage().current, state: { ...secondPage().current!.state, status: "completed", openWaits: [] } }) };
  for (const unstamped of [{}, { last_complete_observed_at_epoch_ms: null }, { occurrence_observed_at_epoch_ms: null },
    { last_complete_observed_at_epoch_ms: null, occurrence_observed_at_epoch_ms: null }]) {
    assert.deepEqual(await freshnessOf({ ...finished, ...unstamped }), { observedAfterEpochMs: 1_000, maxAgeMs: 1_000 }, JSON.stringify(unstamped));
  }
});
