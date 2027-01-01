import assert from "node:assert/strict";
import { test } from "node:test";

import type { ExecutionPublicationPage } from "@bpmn-lean/platform-contracts";
import { recordingInternalFailures } from "@bpmn-lean/platform-contracts/testing";
import {
  ExecutionPublicationHttpRoutes,
  PostgresqlExecutionProjectionReader,
} from "@bpmn-lean/platform-operate";

import { firstPage, registration, secondPage } from "./execution-publication-fixture.ts";
import { asAnswered, canonical, context, headAt, rowsOf } from "./projection-rows-fixture.ts";
import type { Row } from "./projection-rows-fixture.ts";

const path = "/api/v1/process-instances/Instance_1/execution";
/** An execution page applied before the head it knows of is reached, as recovery writes it (`postgresql-execution-recovery-storage.ts`). */
const behind = { current_json: null, current_process_status: null } as const;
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
  return { batches, head: headAt(count) };
}

async function answer(rows: readonly Row[], target: string): Promise<readonly [status: number | undefined, reports: number]> {
  const recorded = recordingInternalFailures();
  const response = await new ExecutionPublicationHttpRoutes({
    actors: { resolveActor: () => ({ id: "operator-1", groups: [] }) },
    authorization: { decide: () => "permitted" },
    projectedReads: new PostgresqlExecutionProjectionReader({ runtime: { query: async () => ({ rows: asAnswered(rows) }) } as never, maxAgeMs: 1_000 }),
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
  const lost = { occurrence_status: "lost", occurrence_head_revision: "0", occurrence_producer_head_revision: null };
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
  assert.deepEqual(await answer(rowsOf([second!], { ...before, confirmed_at_epoch_ms: null }), `${path}/export`), [503, 0], "it is not current");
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
    { population_head: null },
    { current_process_status: "completed" },
    { occurrence_identity_json: "{}" },
    { current_json: "{" },
    // Recovery never continues over a gap, so it lasts until somebody repairs it.
    { status: "gap" },
    { status: "gap", ...behind },
    { occurrence_status: "gap" },
    { occurrence_status: "gap", producer_head_revision: "4", ...behind },
    // It carries the state of a head that its producer is past.
    { producer_head_revision: "4" },
    // Occurrences are taken over only up to the retained execution head.
    { occurrence_producer_head_revision: "4" },
    { status: "other" },
    { confirmed_at_epoch_ms: "-1" },
    { head_revision: "0", ...behind },
    // An image recovery refuses to read (`execution-publication-storage.ts`), whatever else is not current.
    { now_epoch_ms: "9000", current_json: canonical({ ...secondPage().current, revision: 2 }) },
    { now_epoch_ms: "9000", current_json: canonical({ ...secondPage().current, state: { ...secondPage().current!.state, kind: "other" } }) },
    { now_epoch_ms: "9000", current_process_status: "completed" },
    { now_epoch_ms: "9000", identity_json: "{}" },
    { status: "unavailable", current_json: canonical({ ...secondPage().current, revision: 2 }) },
    // Another instance's occurrences, though nobody would read them now.
    { occurrence_identity_json: "{}", occurrence_status: "unavailable" },
    { occurrence_identity_json: "{}", confirmed_at_epoch_ms: null },
    { occurrence_identity_json: "{}", status: "unavailable" },
    { occurrence_identity_json: "{}", now_epoch_ms: "9000" },
  ]) {
    assert.deepEqual(await answer(rowsOf([first!, second!], drift), `${path}/export`), [503, 1], JSON.stringify(drift));
  }
});

// The incident list tells and logs a loss (`postgresql-incident-snapshot-reader.ts`), so no request for a history does it again.
test("serves the history of every instance whose own record is there, and calls none unknown while records are lost", async () => {
  const lost = { population_head: "3", lost_records: "1" };
  for (const read of ["/export", "?afterRevision=0"]) {
    assert.deepEqual(await answer(rowsOf([first!, second!], lost), `${path}${read}`), [200, 0], read);
    const unknown = Object.fromEntries(Object.keys(context).filter((name) => !["now_epoch_ms", "population_head", "registration_count", "lost_records"].includes(name)).map((name) => [name, null]));
    assert.deepEqual(await answer(rowsOf([], unknown), `${path}${read}`), [404, 0], read);
    assert.deepEqual(await answer(rowsOf([], { ...unknown, ...lost }), `${path}${read}`), [503, 0], `${read}: it may be one of the lost ones`);
    assert.deepEqual(await answer(rowsOf([], { ...unknown, population_head: "3" }), `${path}${read}`), [404, 0], `${read}: somebody has dealt with the loss`);
    assert.deepEqual(await answer(rowsOf([], { ...unknown, registration_count: "2" }), `${path}${read}`), [503, 1], `${read}: more are registered than were ever counted`);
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
    { confirmed_at_epoch_ms: null },
    { confirmed_at_epoch_ms: "1001" },
    { occurrence_head_revision: "2" },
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
    "nobody knows when it was confirmed": { confirmed_at_epoch_ms: null },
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
      // An export reads no batch before it answers, so the form of one is judged while the file is written.
      assert.deepEqual(await answer(rowsOf(changed, notCurrent), `${path}/export`), [503, 0], `${name}: a batch of another form`);
      assert.deepEqual(await answer(rowsOf(changed, notCurrent), target), [503, 1], `${name}: a batch of another form`);
    }
    // The export counts the records, of which the database then has one fewer.
    assert.deepEqual(await answer(rowsOf([first!, second!], { ...notCurrent, export_records: "2" }).slice(1), `${path}/export`), [503, 1], `${name}: the first record is lost`);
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

test("shows a state that was confirmed too long ago, judges what is stored of it as ever, and exports none", async () => {
  const old = { now_epoch_ms: "9000" };
  const whole = rowsOf([first!, second!], old);
  const target = `${path}?afterRevision=0`;
  assert.deepEqual(await answer(whole, target), [200, 0]);
  assert.deepEqual(await answer(rowsOf([], old), `${path}?afterRevision=3`), [200, 0], "the head alone, which an open page asks for");
  assert.deepEqual(await answer(whole, `${path}/export`), [503, 0]);
  assert.deepEqual(await answer(rowsOf([first!, foreign(second!)], old), target), [503, 1], "a batch of another form");
  assert.deepEqual(await answer(whole.slice(1), target), [503, 1], "the first record is lost");
  assert.deepEqual(await answer(rowsOf([first!, second!], { ...old, export_records: "2" }).slice(1), `${path}/export`), [503, 1], "the first record is lost, for the export");
  assert.deepEqual(await answer(around(first!, old, [second!], old), `${path}?afterRevision=1`), [400, 0], "a cursor inside a batch");
  assert.deepEqual(await answer(rowsOf([], old), `${path}?afterRevision=4`), [400, 0], "a cursor past the head");
});

const readerOf = (changed: Row) =>
  new PostgresqlExecutionProjectionReader({ runtime: { query: async () => ({ rows: asAnswered(rowsOf([first!, second!], changed)) }) } as never, maxAgeMs: 1_000 });
const freshnessOf = async (changed: Row) => {
  const read = await readerOf(changed).export(registration.instance.processInstanceId);
  return read.kind === "available" ? read.read.freshness : read;
};
const pageFreshnessOf = async (changed: Row) => {
  const read = await readerOf(changed).page(registration.instance.processInstanceId, { afterRevision: 0 });
  return read.kind === "available" ? read.read.freshness : read;
};

test("names the time at which the history was confirmed last, however long ago for the page and within the permitted age for an export", async () => {
  const young = { now_epoch_ms: "1940", confirmed_at_epoch_ms: "940" };
  for (const read of [freshnessOf, pageFreshnessOf]) assert.deepEqual(await read(young), { observedAfterEpochMs: 940, nowEpochMs: 1_940, maxAgeMs: 1_000 });
  const old = { now_epoch_ms: "1941", confirmed_at_epoch_ms: "940" };
  assert.deepEqual(await freshnessOf(old),
    { kind: "unavailable", why: "The state of this Process instance was last confirmed 2 seconds ago, and none older than 1 second is exported." });
  assert.deepEqual(await pageFreshnessOf(old), { observedAfterEpochMs: 940, nowEpochMs: 1_941, maxAgeMs: 1_000 });
  assert.deepEqual(await pageFreshnessOf({ now_epoch_ms: "1798723380000", confirmed_at_epoch_ms: "1" }), { observedAfterEpochMs: 1, nowEpochMs: 1_798_723_380_000, maxAgeMs: 1_000 });
});

test("says why an instance is neither shown nor exported where nothing is damaged, and nothing of what is", async () => {
  for (const read of [freshnessOf, pageFreshnessOf]) {
    const why = async (changed: Row) => { const answered = await read(changed); return answered !== null && "kind" in answered && answered.kind === "unavailable" ? answered.why : assert.fail("it is shown"); };
    assert.match((await why({ confirmed_at_epoch_ms: null })) ?? "", /does not know when the state of this Process instance was last confirmed/u);
    for (const now_epoch_ms of ["1000", "1798723380000"]) {
      assert.equal(await why({ now_epoch_ms, confirmed_at_epoch_ms: "0" }), "The platform has not read the whole history of this Process instance yet.", now_epoch_ms);
    }
    assert.match((await why({ confirmed_at_epoch_ms: "1001" })) ?? "", /confirmed at a time that is still to come/u);
    assert.match((await why(behind)) ?? "", /has not read the whole history of this Process instance yet/u);
    assert.equal(await why({ confirmed_at_epoch_ms: "-1" }), undefined);
  }
  const exported = await freshnessOf({ now_epoch_ms: "3721000", confirmed_at_epoch_ms: "1000" });
  assert.match(exported !== null && "why" in exported ? exported.why ?? "" : "", /last confirmed 62 minutes ago/u);
});

// Recovery asks no more for one whose history is stored to its end, and nothing it could read would change it.
test("serves a finished instance of which nobody knows when it was confirmed last, at the statement's time", async () => {
  const finished = { observation: "closed", current_process_status: "completed", occurrence_open_count: "0",
    current_json: canonical({ ...secondPage().current, state: { ...secondPage().current!.state, status: "completed", openWaits: [] } }) };
  for (const unconfirmed of [{}, { confirmed_at_epoch_ms: null }]) {
    assert.deepEqual(await freshnessOf({ ...finished, ...unconfirmed }), { observedAfterEpochMs: 1_000, nowEpochMs: 1_000, maxAgeMs: 1_000 }, JSON.stringify(unconfirmed));
  }
});

test("serves the history of a released instance and tells it as released", async () => {
  const rows = asAnswered(rowsOf([first!, second!], { status: "released", observation: "closed", confirmed_at_epoch_ms: null,
    occurrence_status: "lost", occurrence_head_revision: "0", occurrence_producer_head_revision: null }));
  const read = await new PostgresqlExecutionProjectionReader({ runtime: { query: async () => ({ rows }) } as never, maxAgeMs: 1_000 })
    .export(registration.instance.processInstanceId);
  assert.ok(read.kind === "available");
  assert.deepEqual([read.read.value.batchCount, read.read.value.envelope.current.released], [2, true]);
});
