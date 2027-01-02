/** What somebody dealt with leaves both shared lists at once. Until its instance is read again, that is told as out of date and what is left of it as perhaps over. */
import assert from "node:assert/strict";
import { after, before, beforeEach, test } from "node:test";
import { setTimeout } from "node:timers/promises";

import type { IncidentAuditActionKind } from "@bpmn-lean/platform-contracts";
import { PostgresqlIncidentActionRepository } from "@bpmn-lean/platform-operate";
import type { IncidentActionBinding } from "@bpmn-lean/platform-operate";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { WorkTaskList } from "@bpmn-lean/platform-work";

import { migratedDatabase } from "../../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { incidentAudit } from "../../../../../modules/operate/test/support/incident-action-repository-contract.ts";
import { completeReview, emptyTables, failedEffect, heldStep, openLists, operateOn, retryOf } from "../../support/open-lists.ts";
import type { OpenList, Outcome } from "../../support/open-lists.ts";
import { tasksFor } from "../../support/pages-beside-whole-list.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("finished entries require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const { runtime, createMigrated, drop } = migratedDatabase(baseUrl, "finished-entries");
  const { start, lists, engine, due, prepare, store, turn, look, round } = openLists(runtime);

  before(async () => {
    await createMigrated();
  });
  after(drop);
  beforeEach(async () => {
    await runtime.query({ text: emptyTables });
    engine.states.clear();
  });

  /** Sends Retry for the instance's incident and records what the engine answered. */
  async function retry(id: string, outcome: Outcome, over: PostgresqlRuntime = runtime): Promise<void> {
    await operateOn(over, retryOf(id), outcome);
  }

  const complete = async (id: string, outcome: Outcome, over: PostgresqlRuntime = runtime): Promise<void> => { await completeReview(over, id, outcome); };
  /** Every one of `ids` makes a step that the list shows, so that all of them are due. */
  const moved = async (...ids: readonly string[]): Promise<readonly Uint8Array[]> => {
    engine.step(...ids);
    await look();
    return await due();
  };

  /** A database whose transaction stops after the first statement that has `text` in it, and `value` among its values if one is named. */
  function pausedAfter(text: string, value?: string): Readonly<{ database: PostgresqlRuntime; reached: Promise<void>; goOn: () => void }> {
    const [reached, further] = [Promise.withResolvers<void>(), Promise.withResolvers<void>()];
    const transaction: PostgresqlRuntime["transaction"] = async (run) => await runtime.transaction(async (session) => await run({
      query: async (query) => {
        const result = await session.query(query);
        if (query.text.includes(text) && (value === undefined || query.values?.includes(value))) {
          reached.resolve();
          await further.promise;
        }
        return result as never;
      },
    }));
    const database: PostgresqlRuntime = {
      transaction,
      query: runtime.query.bind(runtime),
      withDedicatedSession: runtime.withDedicatedSession.bind(runtime),
      databaseClockEpochMs: runtime.databaseClockEpochMs.bind(runtime),
      close: runtime.close.bind(runtime),
    };
    return { database, reached: reached.promise, goOn: further.resolve };
  }

  async function somebodyWaitsForALock(): Promise<void> {
    for (;;) {
      const { rows } = await runtime.query({ text: "SELECT 1 FROM pg_stat_activity WHERE datname = current_database() AND wait_event_type = 'Lock'" });
      if (rows.length > 0) return;
      await setTimeout(20);
    }
  }

  test("a page of the tasks misses no commit that has its number but is not visible yet, as the one with the next number waits for it: every server goes on from a number before both", { timeout: 20_000 }, async () => {
    await start("first", "open", "second");
    await turn();
    const ada = { id: "ada", groups: ["reviewers"] };
    const servers = [1, 2].map(() => tasksFor(runtime, 60_000, ada, { sharedForMs: 600_000, doneSharedForMs: 600_000, shownTasks: 10 }).list);
    const told = async () => await Promise.all(servers.map(async (list) => {
      const { value } = await list.read(WorkTaskList.Inbox);
      return [value.tasks.map(({ hostingInstance }) => hostingInstance.processInstanceId), value.unread?.causes.map(({ processInstances }) => processInstances) ?? []];
    }));
    const twice = <Told>(one: Told) => [one, one];
    assert.deepEqual(await told(), twice([["first", "open", "second"], []]));
    const { database, reached, goOn } = pausedAfter("INSERT INTO bpmn_platform.work_audit_outbox", "committed");
    const first = complete("first", "committed", database);
    await reached;
    let isSecondThrough = false;
    const second = complete("second", "committed").then(() => { isSecondThrough = true; });
    await somebodyWaitsForALock();
    // A server that begins here notes the number before the first one, which it cannot see.
    servers.push(tasksFor(runtime, 60_000, ada, { sharedForMs: 600_000, doneSharedForMs: 600_000, shownTasks: 10 }).list);
    for (const [tasks, missing] of await told()) assert.deepEqual([tasks, missing], [["first", "open", "second"], []]);
    assert.equal(isSecondThrough, false, "no higher number becomes visible before a lower one");
    goOn();
    await Promise.all([first, second]);
    for (const [tasks, missing] of await told()) assert.deepEqual([tasks, missing], [["open"], [2]]);
  });

  for (const [index, finish, outbox] of [[0, retry, "operate_incident_action_audit_outbox"], [1, complete, "work_audit_outbox"]] as const) {
    const list = lists()[index];
    const told = async (of: OpenList = list) => (await of.read()).told.toSorted();

    test(`${list.name}: what somebody finished is gone at the next look, at every server and while a reading is shared`, async () => {
      const servers = [list, lists({ sharedForMs: 60_000 })[index], lists({ sharedForMs: 60_000 })[index]];
      await start("done", "open");
      await turn();
      for (const server of servers) assert.deepEqual(await told(server), ["done", "open"]);
      await finish("done", "committed");
      for (const server of servers) assert.deepEqual(await told(server), ["open"]);
    });

    test(`${list.name}: a reading that was under way does not bring it back, and one that began afterwards shows what the engine then has`, async () => {
      await start("done", "open");
      const answers = [];
      for (const key of await due()) answers.push(await prepare(key));
      await finish("done", "committed");
      for (const answer of answers) await store(answer);
      assert.deepEqual(await told(), ["open"]);
      // The engine here still has it open, as one does that was restored from a backup.
      await turn();
      assert.deepEqual(await told(), ["done", "open"]);
    });

    test(`${list.name}: whichever of the reading and the outcome is stored first, it is gone`, async () => {
      const ids = Array.from({ length: 12 }, (_, number) => `done-${String(number).padStart(2, "0")}`);
      await start(...ids);
      const keys = await due();
      assert.equal(keys.length, ids.length);
      for (const [number, key] of keys.entries()) {
        const answer = await prepare(key);
        await Promise.all([store(answer), finish(ids[number]!, "committed")]);
      }
      assert.deepEqual(await told(), []);
    });

    test(`${list.name}: a commit that has its number but is not visible yet is missed by no reading, although another one follows`, { timeout: 20_000 }, async () => {
      const shared = lists({ sharedForMs: 60_000 })[index];
      await start("first", "open", "second");
      await turn();
      const nextRound = await moved("first", "open", "second");
      assert.equal(nextRound.length, 3);
      const { database, reached, goOn } = pausedAfter(`INSERT INTO bpmn_platform.${outbox}`, "committed");
      const first = finish("first", "committed", database);
      await reached;
      const second = finish("second", "committed");
      // Were the second one to get the next number and commit, a reading from here on would take the first one for known.
      await Promise.race([second, somebodyWaitsForALock()]);
      assert.ok((await told(shared)).includes("first"));
      const answers = [];
      for (const key of nextRound) answers.push(await prepare(key));
      goOn();
      await Promise.all([first, second]);
      assert.deepEqual(await told(shared), ["open"]);
      for (const answer of answers) await store(answer);
      assert.deepEqual(await told(), ["open"]);
    });

    test(`${list.name}: what the engine refused, or gave no answer to, stays`, async () => {
      const shared = lists({ sharedForMs: 60_000 })[index];
      await start("refused", "unanswered");
      await turn();
      assert.deepEqual(await told(shared), ["refused", "unanswered"]);
      await finish("refused", "rejected");
      await finish("unanswered", "indeterminate");
      for (const server of [list, shared]) assert.deepEqual(await told(server), ["refused", "unanswered"]);
    });
  }

  const act = async (id: string, interaction: Exclude<IncidentActionBinding["interaction"], { kind: "retryIncident" }>) => {
    const { incident, interaction: _retry, ...common } = retryOf(id);
    await operateOn(runtime, (interaction.kind === "cancelIncidentProcess" ? { ...common, incident, interaction } : { ...common, interaction }) as IncidentActionBinding, "committed");
  };
  const [both, held] = [["held-1", "held-2"], ["held-2"]];
  type Family = readonly [commit: (id: string) => Promise<void>, cause: string, incidents: readonly string[], heldSteps: readonly string[], tasks: readonly string[]];
  // Every kind of action that the two action tables hold. The compiler asks for a new one here.
  const families: Readonly<Record<IncidentAuditActionKind | "completeTask", Family>> = {
    completeTask: [async (id) => { await complete(id, "committed"); }, "taskCompleted", both, both, held],
    retryIncident: [async (id) => { await retry(id, "committed"); }, "notReadYet", held, both, both],
    releaseHeldStep: [async (id) => { await act(id, { kind: "releaseHeldStep", heldStepId: heldStep(id).id }); }, "notReadYet", both, held, both],
    cancelInstance: [async (id) => { await act(id, { kind: "cancelInstance", processInstanceId: id }); }, "notReadYet", held, held, held],
    cancelIncidentProcess: [async (id) => { await act(id, { kind: "cancelIncidentProcess", incidentId: failedEffect(id).incident.id, processInstanceId: id }); }, "notReadYet", held, held, held],
  };
  for (const [kind, [commit, cause, incidents, steps, tasks]] of Object.entries(families)) {
    test(`${kind}: both lists lack at the next look what it ended, and say of the rest of its instance that it may be over, until a reading that began afterwards`, async () => {
      const [own, shared] = [lists(), lists({ sharedForMs: 60_000 })];
      await start("held-1", "held-2");
      await turn();
      const seen = async ([incidentList, workList]: typeof own) => {
        const [first, second] = [await incidentList.read(), await workList.read()];
        const causes = [first, second].map(({ unread }) => unread.map(({ cause, processInstances }) => [cause, processInstances]));
        return [first.told.toSorted(), first.held.toSorted(), second.told.toSorted(), first.mayBeOver, second.mayBeOver, ...causes];
      };
      const whole = [both, both, both, [], [], [], []];
      const ofIt = (ids: readonly string[]) => ids.filter((id) => id === "held-1");
      const outdated = [incidents, steps, tasks, ofIt([...incidents, ...steps]), ofIt(tasks), [[cause, 1]], [[cause, 1]]];
      assert.deepEqual(await seen(shared), whole);
      // Their readings begin before the action and are stored after it.
      const early = [];
      for (const key of await moved("held-1", "held-2")) early.push(await prepare(key));
      await commit("held-1");
      for (const each of [own, shared]) assert.deepEqual(await seen(each), outdated);
      for (const answer of early) await store(answer);
      for (const each of [own, shared]) assert.deepEqual(await seen(each), outdated, "a reading from before the action does not end it");
      assert.deepEqual(await turn(), ["held-1"]);
      // The engine of this test still has everything open. Whoever shares a reading from before it sees that a little later.
      for (const each of [own, lists({ sharedForMs: 60_000 })]) assert.deepEqual(await seen(each), whole);
    });
  }

  test("the tasks beside a completed one of a parallel review say that they may be over, and are gone with the reading that finds the review over", async () => {
    const [, own] = lists();
    const [, shared] = lists({ sharedForMs: 60_000 });
    await start("parallel", "open");
    await turn();
    const told = async (servers: readonly OpenList[] = [own, shared]) => {
      const seen = [];
      for (const list of servers) {
        const { told: open, mayBeOver, unread } = await list.read();
        seen.push([open.toSorted(), mayBeOver, unread.map(({ cause }) => cause)]);
      }
      return seen;
    };
    const whole = [["open", "parallel", "parallel", "parallel"], [], []];
    assert.deepEqual(await told(), [whole, whole]);
    await complete("parallel", "committed");
    engine.states.set("parallel", "reviewed");
    const outdated = [["open", "parallel", "parallel"], ["parallel", "parallel"], ["taskCompleted"]];
    assert.deepEqual(await told(), [outdated, outdated], "nothing but the next reading tells whether the review goes on");
    await round();
    assert.deepEqual(await told([own]), [[["open"], [], []]]);
  });

  test("a late repeat of a Retry and the engine's commit of it never wait for each other", { timeout: 20_000 }, async () => {
    await start("done");
    const binding = retryOf("done");
    const late = pausedAfter("FROM bpmn_platform.operate_incident_actions");
    const repeated = new PostgresqlIncidentActionRepository(late.database).reserve(binding, incidentAudit(binding, "reserved"));
    await late.reached;
    const first = pausedAfter("UPDATE bpmn_platform.operate_incident_actions", "committed");
    const recorded = retry("done", "committed", first.database);
    await first.reached;
    late.goOn();
    await somebodyWaitsForALock();
    first.goOn();
    const [repeat, record] = await Promise.allSettled([repeated, recorded]);
    assert.deepEqual([record.status, repeat.status === "fulfilled" ? repeat.value.kind : repeat.reason], ["fulfilled", "retained"]);
  });
}
