/** How the one reading of an instance brings its stored history on, and what becomes of the lists meanwhile, over SQLite and over the real database. */
import assert from "node:assert/strict";

import {
  DiagnosedFailure, FailureDiagnosis, publicationIdentityForPublicProcessInstance, serializeCanonicalExecutionPublicationValue,
} from "@bpmn-lean/platform-contracts";
import type { CommittedTransitionBatch, CurrentCommittedExecution, PublicExecutionPublicationPage } from "@bpmn-lean/platform-contracts";
import { ExecutionPublicationCursorError, PostgresqlExecutionProjectionReader, PostgresqlExecutionRecoveryStep, PostgresqlFlowNodeMetricsReader } from "@bpmn-lean/platform-operate";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { RecoveryHandlerOutcomeKind } from "@bpmn-lean/platform-recovery-runtime";

import { processPublication } from "../../../../modules/operate/test/support/process-instance-repository-contract.ts";
import { maxAgeMs, openLists } from "./open-lists.ts";
import type { OpenLists } from "./open-lists.ts";

const minute = 60_000;

/** Of which instances both lists have entries, which must be the same, without any that is missing or old. */
async function current(p: OpenLists): Promise<readonly string[]> {
  const [incidents, work] = await Promise.all(p.lists().map(async (list) => {
    const { told, unread, aged } = await list.read();
    assert.deepEqual([unread, aged], [[], undefined], list.name);
    return told.toSorted();
  }));
  assert.deepEqual(incidents, work);
  return work!;
}

/** The head of the instance's page and how old it says that it is, or that there is none. */
async function pageOf(p: OpenLists, id: string) {
  const read = await p.pages.page(id, { afterRevision: 0, limit: 1 });
  if (read.kind === "unavailable" && read.cause !== undefined) throw read.cause;
  return read.kind === "available" ? { head: read.read.value.headRevision, isAged: Date.now() - read.read.freshness!.observedAfterEpochMs > maxAgeMs / 2 } : read.kind;
}

const isExported = async (p: OpenLists, id: string) => (await p.pages.export(id)).kind;

const faultsOf = async (runtime: PostgresqlRuntime) =>
  (await runtime.query({ text: "SELECT process_instance_id, part, code FROM bpmn_platform.operate_history_faults ORDER BY process_instance_id" })).rows
    .map(({ process_instance_id: id, part, code }) => [Buffer.from(id as Uint8Array).toString(), part, code]);

/** How many readings are stored, and how many of them wait for the rest of a history. */
async function storedReadings(runtime: PostgresqlRuntime): Promise<readonly number[]> {
  const { rows: [row] } = await runtime.query({ text: "SELECT count(*) AS readings, count(history_whole_until_epoch_ms) AS behind FROM bpmn_platform.instance_readings" });
  return [Number(row?.readings), Number(row?.behind)];
}

/** Looks and lets time pass until every reading would be too old without a look. */
async function rest(p: OpenLists): Promise<void> {
  for (let looks = 0; looks < 5; looks += 1) {
    await p.pass(maxAgeMs / 2);
    assert.equal(await p.look(), null);
  }
}

/**
 * Stores, as recovery stores what the engine tells, the whole history of an instance that completed: two batches of four records, a gap of
 * one step and a batch of three. It returns those batches and the state.
 */
async function storeHistory(runtime: PostgresqlRuntime, id: string) {
  await openLists(runtime).start(id);
  const identity = publicationIdentityForPublicProcessInstance(processPublication(id).instance);
  const batch = (fromRevision: number, throughRevision: number) => ({
    commandId: `command-${String(fromRevision)}`, fromRevision, throughRevision,
    transitions: Array.from({ length: throughRevision - fromRevision }, (_, index) => ({
      revision: fromRevision + index + 1, element: "Task_1", sourceType: "userTask",
      role: index === 0 ? { kind: "input", input: "command" } : { kind: "arrive", flow: "Flow_1" },
    })),
  }) as unknown as CommittedTransitionBatch;
  const batches = [batch(0, 4), batch(4, 8), batch(9, 12)] as const;
  const current: CurrentCommittedExecution = {
    revision: 12, state: { kind: "state", instanceId: id, status: "completed", logicalTimeMs: 0, variables: [], scopes: [], openWaits: [] },
  } as CurrentCommittedExecution;
  const page = (requestedAfterRevision: number, of: readonly CommittedTransitionBatch[], state: CurrentCommittedExecution | null) => ({
    kind: "available", page: { ...identity, requestedAfterRevision, pageThroughRevision: of.at(-1)!.throughRevision, headRevision: 12, batches: of, current: state },
  });
  const told = new Map<number, unknown>([
    [0, page(0, batches.slice(0, 2), null)], [8, { kind: "gap", retainedAfterRevision: 9, early: false }], [9, page(9, batches.slice(2), current)],
  ]);
  const step = new PostgresqlExecutionRecoveryStep({ runtime, gateway: { observe: async ({ afterRevision }) => told.get(afterRevision) as never } });
  for (let pages = 0; pages < 2; pages += 1) {
    const prepared = await step.prepare(Buffer.from(id));
    if (!("apply" in prepared) || prepared.apply === undefined) return assert.fail(JSON.stringify(prepared));
    await runtime.transaction(async (session) => { await prepared.apply!(session); });
  }
  return { batches, current };
}

/** A reader of `runtime` that keeps in `sent` every row that its statement answers. */
function watchedReader(runtime: PostgresqlRuntime) {
  const sent: PostgresqlRow[] = [];
  const query = async (asked: PostgresqlQuery) => { const result = await runtime.query(asked); sent.push(...result.rows); return result; };
  return { sent, reader: new PostgresqlExecutionProjectionReader({ maxAgeMs, runtime: { query } as PostgresqlRuntime }) };
}

export const historiesContract: Readonly<Record<string, (runtime: PostgresqlRuntime) => Promise<void>>> = {
  "a history that cannot be continued is given up alone: its instance keeps its tasks and incidents current, and no list waits": async (runtime) => {
    const p = openLists(runtime);
    await p.start("broken", "gap", "good", "steps");
    for (const [id, history] of [["broken", "broken"], ["gap", "late"], ["steps", "brokenSteps"]] as const) p.engine.histories.set(id, history);
    p.engine.stepsMade("gap", 4);
    await p.turn();
    assert.deepEqual(p.engine.pagesAlone, [2], "the page after the gap is no part of the one question");
    assert.deepEqual(p.givenUp, ["impossibleAuthority", "impossibleAuthority"]);
    const faults = [["broken", "execution", "impossibleAuthority"], ["steps", "steps", "impossibleAuthority"]];
    for (let rounds = 0; rounds < 2; rounds += 1) {
      assert.deepEqual(await current(p), ["broken", "gap", "good", "steps"]);
      assert.deepEqual([await pageOf(p, "broken"), await pageOf(p, "steps")], ["unavailable", "unavailable"]);
      assert.deepEqual([await pageOf(p, "gap"), await pageOf(p, "good")], [{ head: 4 + rounds, isAged: false }, { head: 1 + rounds, isAged: false }]);
      assert.deepEqual(await p.readOn(), [], "nobody asks for the rest of them");
      await p.pass(minute);
      p.engine.step("broken", "gap", "good", "steps");
      await p.look();
      assert.deepEqual(await p.turn(), ["broken", "gap", "good", "steps"]);
      assert.deepEqual(await faultsOf(runtime), faults);
    }
    assert.equal(p.givenUp.length, 2, "each is told once");
    await rest(p);
    assert.deepEqual(await current(p), ["broken", "gap", "good", "steps"]);
    assert.deepEqual(p.reported, []);
  },

  "an instance that ended while the engine tells one of its steps as open is given up with a word about it, and not asked for again and again": async (runtime) => {
    const p = openLists(runtime);
    await p.start("ends");
    p.engine.histories.set("ends", "openAfterEnd");
    p.engine.stepsMade("ends", 150);
    await p.turn();
    p.engine.states.set("ends", "closed");
    await p.look();
    await p.turn();
    for (let readings = 0; readings < 10 && (await p.readOn()).length > 0; readings += 1);
    assert.deepEqual([p.givenUp, await faultsOf(runtime)], [["impossibleAuthority"], [["ends", "steps", "impossibleAuthority"]]]);
    p.engine.asked.length = 0;
    await p.pass(30 * minute);
    await p.look();
    assert.deepEqual([await p.turn(), await p.readOn(), p.engine.asked, p.reported], [[], [], [], []]);
  },

  "a long history comes page by page, while both lists have the instance at once": async (runtime) => {
    const p = openLists(runtime);
    await p.start("long", "short");
    p.engine.stepsMade("long", 250);
    await p.turn();
    await p.look();
    assert.deepEqual(await current(p), ["long", "short"]);
    const pages = [];
    for (let readings = 0; readings < 10 && (await p.readOn()).length > 0; readings += 1) {
      assert.deepEqual(p.engine.asked, ["long"], "the other one is at rest");
      assert.deepEqual(await p.turn(), [], "it is not due as one whose tasks are to be read");
      pages.push(await pageOf(p, "long"));
    }
    assert.deepEqual(pages, ["unavailable", "unavailable", "unavailable", "unavailable", { head: 250, isAged: false }], "twice for the execution, three times for its steps");
    assert.deepEqual([await storedReadings(runtime), p.reported], [[2, 0], []]);
  },

  "an instance that ended is read to the end of its history and then asked for never again, and its page needs neither the engine nor a look": async (runtime) => {
    const p = openLists(runtime);
    await p.start("ends", "stays");
    await p.turn();
    p.engine.stepsMade("ends", 250);
    p.engine.states.set("ends", "closed");
    await p.look();
    assert.deepEqual(await p.turn(), ["ends"]);
    assert.deepEqual(await current(p), ["stays"]);
    await p.look();
    assert.deepEqual(await storedReadings(runtime), [2, 1], "its reading stays while something is left");
    let readings = 0;
    while (readings < 10 && (await p.readOn()).length > 0) readings += 1;
    assert.equal(readings, 5);
    await p.pass(minute);
    await p.look();
    assert.deepEqual(await storedReadings(runtime), [1, 0]);
    p.engine.isListed = false;
    p.engine.isWorking = false;
    await p.pass(30 * 24 * 60 * minute);
    assert.deepEqual([await p.readOn(), await pageOf(p, "ends")], [[], { head: 251, isAged: false }]);
  },

  "an instance that ended before anybody read its history is read all the same, also where no reading of it is stored": async (runtime) => {
    const p = openLists(runtime);
    await p.start("ended");
    p.engine.states.set("ended", "closed");
    for (const list of p.lists()) await list.end("ended");
    p.engine.asked.length = 0;
    const [first, third] = [await p.prepare(Buffer.from("ended"), 10_000, true, 2), await p.prepare(Buffer.from("ended"), 10_000, true, 3)];
    assert.deepEqual([first.kind, third.kind, p.engine.asked], [RecoveryHandlerOutcomeKind.Complete, RecoveryHandlerOutcomeKind.Undecided, ["ended"]], "a pause comes first where two Workers ended with it");
    assert.deepEqual([await p.turn(), await p.readOn()], [[], ["ended"]]);
    assert.deepEqual([await pageOf(p, "ended"), await p.readOn()], [{ head: 2, isAged: false }, []]);
  },

  "an instance at rest keeps its page however long nothing happens in it, and a reading that tells nothing new writes nothing of its history": async (runtime) => {
    const texts: string[] = [];
    const p = openLists({
      query: async (query) => await runtime.query(query),
      withDedicatedSession: async (run) => await runtime.withDedicatedSession(run),
      databaseClockEpochMs: async () => await runtime.databaseClockEpochMs(),
      close: async () => { await runtime.close(); },
      transaction: async (run) => await runtime.transaction(async (session) => await run({ query: async (query) => { texts.push(query.text); return await session.query(query); } })),
    });
    await p.start("rests");
    await p.turn();
    await p.look();
    p.engine.asked.length = 0;
    await rest(p);
    assert.deepEqual([await pageOf(p, "rests"), p.engine.asked], [{ head: 1, isAged: false }, []]);
    texts.length = 0;
    await p.store(await p.prepare(Buffer.from("rests")));
    assert.ok(texts.length > 0);
    assert.deepEqual(texts.filter((text) => /SAVEPOINT|operate_execution|operate_flow_node|history_again/u.test(text)), []);
  },

  "a page tells its age once neither the list nor the engine confirmed its instance for too long, its export is refused, and the wish for it has the engine asked": async (runtime) => {
    const p = openLists(runtime);
    await p.start("opened", "other");
    await p.turn();
    await p.look();
    p.engine.isListed = false;
    await p.pass(maxAgeMs / 4 * 3);
    assert.deepEqual(await pageOf(p, "opened"), { head: 1, isAged: true });
    const query = async <Row extends PostgresqlRow>(asked: PostgresqlQuery) => {
      const { rows, ...answer } = await runtime.query<Row>(asked);
      // SQLite answers JSON as its text.
      return { ...answer, rows: rows.map((row) => typeof row.step_totals === "string" ? { ...row, step_totals: JSON.parse(row.step_totals) } : row) };
    };
    const metrics = async () => {
      const read = await new PostgresqlFlowNodeMetricsReader({ runtime: { ...runtime, query }, maxAgeMs }).read(processPublication("opened").instance.definition);
      if (read.kind === "unavailable" && read.cause !== undefined) throw read.cause;
      return read.kind === "available" && read.read.value.kind === "available" ? read.read.value.snapshot.aged : read.kind;
    };
    assert.deepEqual([await isExported(p, "opened"), await metrics()], ["available", undefined]);
    await p.pass(maxAgeMs);
    assert.deepEqual([await pageOf(p, "opened"), await isExported(p, "opened")], [{ head: 1, isAged: true }, "unavailable"]);
    const aged = await metrics();
    assert.ok(typeof aged === "object", String(aged));
    assert.deepEqual([aged.processInstances, aged.ofProcessInstances, aged.nothingReadSinceEpochMs !== null], [2, 2, true]);
    assert.ok((await p.reading.listWished()).length > 0, "the turn goes first where it is overdue");
    await runtime.query({ text: "INSERT INTO bpmn_platform.operate_reading_wishes (process_instance_id, asked_at_epoch_ms) VALUES ($1, $2)", values: [Buffer.from("opened"), Date.now()] });
    const wished = async () => (await p.candidates.listWished()).map((key) => Buffer.from(key).toString());
    assert.deepEqual(await wished(), ["opened"]);
    await p.store(await p.prepare(Buffer.from("opened")));
    assert.deepEqual([await wished(), await pageOf(p, "opened")], [[], { head: 1, isAged: false }]);
  },

  "an instance that is over and whose end was never read is shown as it was read last, with the time that is still known of that": async (runtime) => {
    const p = openLists(runtime);
    await p.start("ended-unread");
    await p.turn();
    const readAt = Date.now() - 10 * maxAgeMs;
    const closed = async (at: number | null) => {
      await runtime.query({ text: "UPDATE bpmn_platform.operate_process_instances SET observation = 'closed', history_read_at_epoch_ms = CAST($1 AS bigint)", values: [at] });
      await runtime.query({ text: "DELETE FROM bpmn_platform.instance_readings" });
      const read = await p.pages.page("ended-unread", { afterRevision: 0 });
      return read.kind === "available" ? [read.read.freshness?.observedAfterEpochMs, read.read.value.current?.state.status] : read;
    };
    assert.deepEqual(await closed(readAt), [readAt, "running"]);
    assert.equal(await isExported(p, "ended-unread"), "unavailable");
    for (const at of [null, 0]) {
      assert.deepEqual(await closed(at), { kind: "unavailable", why: "The platform does not know when the state of this Process instance was last confirmed, as after an update." });
    }
    await runtime.query({ text: "UPDATE bpmn_platform.operate_process_instances SET observation = 'active', history_read_at_epoch_ms = CAST($1 AS bigint)", values: [readAt] });
    assert.equal(await pageOf(p, "ended-unread"), "unavailable", "one that may go on is read anew first");
  },

  "a history that the engine holds back is asked for after pauses that grow, and its page is as old as its last whole reading": async (runtime) => {
    const p = openLists(runtime);
    await p.start("held-back");
    await p.turn();
    await p.look();
    p.engine.histories.set("held-back", "paused");
    p.engine.step("held-back");
    await p.look();
    assert.deepEqual(await p.turn(), ["held-back"]);
    await p.look();
    for (const pauseMs of [5_000, 10_000, 20_000]) {
      assert.deepEqual(await p.readOn(), []);
      await p.pass(pauseMs - 1_000);
      assert.deepEqual(await p.readOn(), []);
      await p.pass(1_500);
      await p.look();
      assert.deepEqual(await p.readOn(), ["held-back"]);
      assert.deepEqual(await current(p), ["held-back"]);
    }
    assert.deepEqual(await pageOf(p, "held-back"), { head: 1, isAged: true });
    await p.pass(maxAgeMs);
    await p.look();
    assert.deepEqual([await pageOf(p, "held-back"), await isExported(p, "held-back")], [{ head: 1, isAged: true }, "unavailable"]);
    p.engine.histories.delete("held-back");
    assert.deepEqual(await p.readOn(), ["held-back"]);
    assert.deepEqual([await pageOf(p, "held-back"), await storedReadings(runtime), p.reported], [{ head: 2, isAged: false }, [1, 0], []]);
  },

  "an instance whose answer nobody can work with is told as unreadable from the second attempt on and named in the log once": async (runtime) => {
    const p = openLists(runtime);
    await p.start("absurd", "good");
    p.engine.states.set("absurd", "absurd");
    const told = async () => (await p.lists()[1].read()).unread.map(({ cause, processInstances }) => [cause, processInstances]);
    for (const expected of [["notReadYet", 1], ["unreadable", 1], ["unreadable", 1]]) {
      assert.ok((await p.turn()).includes("absurd"));
      assert.deepEqual(await told(), [expected]);
    }
    assert.deepEqual(p.reported.map((error) => error instanceof DiagnosedFailure && [error.diagnosis, error.processInstanceId]), [[FailureDiagnosis.InstanceReadingFails, "absurd"]]);
    p.engine.states.delete("absurd");
    await p.turn();
    assert.deepEqual(await current(p), ["absurd", "good"]);
  },

  "a page and the export are sent each batch's text, the state and the instance once, however many records a batch has": async (runtime) => {
    const history = await storeHistory(runtime, "once");
    const { sent, reader } = watchedReader(runtime);
    const text = (value: unknown) => new TextDecoder().decode(serializeCanonicalExecutionPublicationValue(value));
    const timesSent = () => history.batches.map((batch) => sent.flatMap((row) => Object.values(row)).filter((value) => value === text(batch)).length);
    const ofInstance = ["public_identity_json", "identity_json", "current_json", "execution_gaps", "occurrence_identity_json", "occurrence_open_count"];
    const sentOfInstance = () => ofInstance.map((column) => sent.filter((row) => row[column] !== null).length);
    for (const [name, read, shown, state] of [
      ["a page", async () => await reader.page("once", { afterRevision: 0 }), [0, 1, 2], history.current],
      ["a page that its limit ends", async () => await reader.page("once", { afterRevision: 4, limit: 1 }), [1], null],
    ] as const) {
      sent.length = 0;
      const answer = await read();
      if (answer.kind !== "available") return assert.fail(JSON.stringify(answer));
      const { value } = answer.read;
      assert.deepEqual([value.batches, value.current, value.gaps?.map(({ afterRevision, throughRevision }) => [afterRevision, throughRevision])],
        [shown.map((index) => history.batches[index]), state, [[8, 9]]], name);
      assert.deepEqual(timesSent(), history.batches.map((_, index) => (shown as readonly number[]).includes(index) ? 1 : 0), name);
      assert.deepEqual(sentOfInstance(), ofInstance.map(() => 1), name);
    }
    // An export is sent what is said of the instance first, without a text, and then each batch's text once with its portion.
    sent.length = 0;
    const head = await reader.export("once");
    if (head.kind !== "available") return assert.fail(JSON.stringify(head));
    const { batchCount, envelope } = head.read.value;
    assert.deepEqual([batchCount, envelope.current, envelope.gaps.map(({ afterRevision, throughRevision }) => [afterRevision, throughRevision])], [3, history.current, [[8, 9]]]);
    assert.deepEqual([timesSent(), sentOfInstance()], [[0, 0, 0], ofInstance.map(() => 1)]);
    sent.length = 0;
    const portion = await reader.exportPortion(envelope, 0);
    assert.ok(portion.kind === "available");
    assert.deepEqual([portion.portion.map(({ batch }) => batch), timesSent()], [history.batches, [1, 1, 1]]);
    sent.length = 0;
    await assert.rejects(reader.page("once", { afterRevision: 2 }), ExecutionPublicationCursorError);
    assert.deepEqual([timesSent(), sentOfInstance()], [[1, 1, 1], ofInstance.map(() => 1)], "a cursor inside a batch reads that batch too");
  },

  "a record outside its batch's revisions is told as damage, although no batch read looks it up": async (runtime) => {
    await storeHistory(runtime, "stray");
    const reader = new PostgresqlExecutionProjectionReader({ maxAgeMs, runtime });
    const answerTo = async (afterRevision: number) => {
      const read = await reader.page("stray", { afterRevision, limit: 1 });
      return read.kind === "unavailable" && read.cause instanceof TypeError ? "damaged" : read.kind;
    };
    const records = "bpmn_platform.operate_execution_publication_records";
    const id = Buffer.from("stray");
    // Past the head, and in the gap: told by the page of the record's batch and by every other.
    for (const [revision, batchFrom] of [[13, 9], [9, 4]] as const) {
      await runtime.query({ text: `INSERT INTO ${records} (process_instance_id, revision, batch_from_revision, record_json) VALUES ($1, $2, $3, '{}')`, values: [id, revision, batchFrom] });
      assert.deepEqual([await answerTo(batchFrom), await answerTo(0)], ["damaged", "damaged"], String(revision));
      await runtime.query({ text: `DELETE FROM ${records} WHERE process_instance_id = $1 AND revision = $2`, values: [id, revision] });
      assert.deepEqual([await answerTo(batchFrom), await answerTo(0)], ["available", "available"], String(revision));
    }
    // A record that stands for an earlier batch leaves its own batch short, which tells it.
    await runtime.query({ text: `UPDATE ${records} SET batch_from_revision = 0 WHERE process_instance_id = $1 AND revision = 5`, values: [id] });
    assert.deepEqual([await answerTo(0), await answerTo(4)], ["available", "damaged"]);
  },

  "at the head a page reads no batch, and the registrations are counted only where the instance is not found": async (runtime) => {
    const { current } = await storeHistory(runtime, "cheap");
    const { sent, reader } = watchedReader(runtime);
    const atHead = await reader.page("cheap", { afterRevision: 12 });
    if (atHead.kind !== "available") return assert.fail(JSON.stringify(atHead));
    const { batches, gaps, pageThroughRevision, current: state } = atHead.read.value as PublicExecutionPublicationPage;
    assert.deepEqual([batches, gaps, pageThroughRevision, state], [[], [], 12, current]);
    assert.deepEqual(sent.map((row) => [row.from_revision, row.registration_count, row.lost_records]), [[null, null, null]]);
    await assert.rejects(reader.page("cheap", { afterRevision: 13 }), ExecutionPublicationCursorError);
    const absent = async () => {
      sent.length = 0;
      const read = await reader.page("absent", { afterRevision: 0 });
      assert.deepEqual([sent.length, sent[0]!.registration_count === null, sent[0]!.lost_records === null], [1, false, false]);
      return read.kind === "unavailable" && read.cause !== undefined ? "damaged" : read.kind;
    };
    const places = "UPDATE bpmn_platform.operate_incident_snapshot_control SET population_head = population_head";
    assert.equal(await absent(), "notFound");
    await runtime.query({ text: `${places} + 1` });
    assert.equal(await absent(), "unavailable", "a record is lost, and it may be this one");
    await runtime.query({ text: `${places} - 2` });
    assert.equal(await absent(), "damaged", "more registrations than places");
    await runtime.query({ text: `${places} + 1` });
    await runtime.query({ text: "DELETE FROM bpmn_platform.operate_execution_publication_records WHERE revision = 12" });
    const first = await reader.page("cheap", { afterRevision: 0 });
    assert.ok(first.kind === "unavailable" && first.cause instanceof TypeError, "damage in the last batch is told by the first load");
  },
};
