/** What both lists tell of the open instances while the engine and its list fail in each of the ways they can, over SQLite and over the real database. */
import assert from "node:assert/strict";

import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type { PostgresqlQuery, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { RecoveryHandlerOutcomeKind } from "@bpmn-lean/platform-recovery-runtime";
import type { RecoveryHandlerOutcome } from "@bpmn-lean/platform-recovery-runtime";
import { IncidentSnapshotUnavailableError } from "@bpmn-lean/platform-operate";
import { readShownTask, WorkSnapshotUnavailableError } from "@bpmn-lean/platform-work";
import type { WorkTaskReference } from "@bpmn-lean/platform-work";

import { processPublication } from "../../../../modules/operate/test/support/process-instance-repository-contract.ts";
import { claimInput, completionBinding, releaseInput } from "../../../../modules/work/test/support/work-repository-contract.ts";
import { completeAs, completeReview, failedEffect, heldStep, maxAgeMs, openLists, operateOn, retryOf, reviewOf, waitingSteps } from "./open-lists.ts";
import type { OpenList, OpenLists } from "./open-lists.ts";

const minute = 60_000;

/** Which instances a list has entries of, how many it lacks for which cause, and of which it says that they may be over. */
async function seen(list: OpenList) {
  const { told, unread, mayBeOver } = await list.read();
  return { told: told.toSorted(), unread: Object.fromEntries(unread.map(({ cause, processInstances }) => [cause, processInstances])), mayBeOver };
}

/** The same of both lists. */
async function bothSeen(lists: readonly OpenList[], told: readonly string[], unread: Readonly<Record<string, number>>, message?: string) {
  for (const list of lists) {
    const { told: actual, unread: lacked } = await seen(list);
    assert.deepEqual([actual, lacked], [told, unread], `${list.name}${message === undefined ? "" : `: ${message}`}`);
  }
}

const observations = async (p: OpenLists, id: string) =>
  [(await p.operate.getRegistration(id))?.observation, (await p.work.getProcessRegistration(id))?.observation];

/** Somebody acts and the instance `becomes` another one, which the engine tells and Temporal's list does not show. */
async function standingStill(runtime: PostgresqlRuntime, becomes: "reviewed" | "closed"): Promise<void> {
  const p = openLists(runtime);
  const lists = p.lists();
  await p.start("changes", "rests");
  await p.turn();
  await p.look();
  assert.deepEqual(await p.turn(), []);
  p.engine.isBehind = true;
  p.engine.states.set("changes", becomes);
  p.engine.step("changes");
  await completeReview(runtime, "changes", "committed");
  assert.deepEqual(await p.turn(), ["changes"]);
  for (let looks = 0; looks < 3; looks += 1) {
    await p.pass(maxAgeMs / 2);
    await p.look();
  }
  for (const list of lists) {
    const { aged } = await list.read();
    assert.equal(aged?.processInstances, becomes === "closed" ? 1 : 2, list.name);
    assert.ok(Date.now() - aged!.oldestEpochMs >= maxAgeMs * 1.4, `${list.name}: since the step that is not shown`);
  }
  assert.ok(await p.longestUnread() !== null, "one instance after the other is asked then");
  p.engine.isBehind = false;
  await p.look();
  for (const list of lists) assert.equal((await list.read()).aged, undefined, `${list.name}: Temporal's list caught up`);
}

export const openListsContract: Readonly<Record<string, (runtime: PostgresqlRuntime) => Promise<void>>> = {
  "a step that waits for a call is stored with its instance and listed until its reading tells none, is unusable or its instance ends": async (runtime) => {
    const p = openLists(runtime);
    const [incidents] = p.lists();
    await p.start("waits", "other");
    assert.equal(await p.look(), null);
    // The page of one instance is told the same as the list, and whether its instance was read.
    const own = async (id: string) => { const told = await incidents.waitingStepsOf(id); return told === null ? null : [told.readAt === null, told.waitingSteps]; };
    assert.deepEqual(await own("waits"), [true, null]);
    await p.turn();
    assert.deepEqual([await own("waits"), await own("other"), await own("unheard")], [[false, waitingSteps("waits")], [false, null], null]);
    const waiting = async () => (await incidents.read()).waiting;
    assert.deepEqual(await waiting(), [["waits", "Remind"]]);
    for (const [change, expected] of [
      [() => { p.engine.lets = false; }, []],
      [() => { p.engine.lets = true; }, [["waits", "Remind"]]],
      [() => { p.engine.states.set("waits", "unreadable"); }, []],
      [() => { p.engine.states.set("waits", "running"); }, [["waits", "Remind"]]],
      [() => { p.engine.states.set("waits", "closed"); }, []],
    ] as const) {
      change();
      p.engine.step("waits");
      assert.equal(await p.look(), null);
      // An instance whose answer could not be used is asked again only after a pause.
      await p.pass(maxAgeMs);
      await p.turn();
      assert.deepEqual(await waiting(), expected);
    }
  },
  "what cannot be read of an instance's waiting steps leaves its incident listed, says that they are not known and is reported": async (runtime) => {
    const p = openLists(runtime);
    const [incidents] = p.lists();
    p.engine.isGarbled = true;
    await p.start("waits", "other");
    assert.equal(await p.look(), null);
    const causes: unknown[] = [];
    for (const key of await p.due()) {
      const outcome = await p.prepare(key);
      if (outcome.cause !== null) causes.push(outcome.cause.error);
      await p.store(outcome);
    }
    const { told, unread, waiting, notKnown } = await incidents.read();
    assert.deepEqual([told.toSorted(), unread, waiting, notKnown], [["other", "waits"], [], [], ["waits"]]);
    assert.deepEqual(causes.map((error) => error instanceof DiagnosedFailure && [error.diagnosis, error.processInstanceId]), [[FailureDiagnosis.StepNoticesUnreadable, "waits"]]);
  },
  "nothing is told before the first look, and from then on each open instance is told as not read yet until its own reading is through": async (runtime) => {
    const p = openLists(runtime);
    const lists = p.lists();
    await p.start("a", "b");
    for (let looks = 0; looks < 2; looks += 1) {
      await assert.rejects(lists[0].read(), IncidentSnapshotUnavailableError);
      await assert.rejects(lists[1].read(), WorkSnapshotUnavailableError);
    }
    const { reported } = lists[0];
    const once = [FailureDiagnosis.NothingReadYet, FailureDiagnosis.NothingReadYet];
    assert.deepEqual(reported.map((failure) => (failure as DiagnosedFailure).diagnosis), once, "each list says once why it is not there");
    assert.equal(await p.look(), null);
    await bothSeen(lists, [], { notReadYet: 2 });
    assert.equal(reported.length, once.length);
    for (const list of lists) assert.equal((await list.read()).aged, undefined);
    const [first, second] = await p.due();
    await p.store(await p.prepare(first!));
    await bothSeen(lists, ["a"], { notReadYet: 1 }, "neither waits for the other");
    await p.store(await p.prepare(second!));
    await bothSeen(lists, ["a", "b"], {});
    assert.deepEqual(await p.turn(), [], "nothing is due while nothing changes");
  },

  "an instance that ended by itself leaves both lists with the next question what has ended, and one that somebody reset in Temporal stays": async (runtime) => {
    const p = openLists(runtime);
    await p.start("a", "b", "c");
    await p.turn();
    await p.look();
    const lists = p.lists();
    const told = async () => await Promise.all(lists.map(async (list) => (await list.read()).told));
    p.engine.states.set("a", "closed");
    p.engine.closedInList.add("a").add("b").add("never recorded here");
    assert.deepEqual([await p.turn(), await told()], [[], [["a", "b", "c"], ["a", "b", "c"]]], "nothing has told of the end yet");
    assert.equal(await p.lookAtEnds(), null);
    assert.deepEqual([await p.turn(), await told()], [["a", "b"], [["b", "c"], ["b", "c"]]]);
    assert.equal(await p.lookAtEnds(), null);
    assert.deepEqual(await p.turn(), ["b"], "whose end was read is not asked about again");
    assert.equal(await p.look(), null);
    assert.deepEqual([await p.turn(), await told()], [[], [["b", "c"], ["b", "c"]]]);
  },

  "an instance that ended while the engine was silent stays in both lists with its age, until the engine tells of its end": async (runtime) => {
    const p = openLists(runtime);
    const lists = p.lists();
    await p.start("ends", "stays");
    await p.turn();
    await p.look();
    p.engine.isWorking = false;
    await p.pass(2 * minute);
    p.engine.step("ends", "stays");
    await p.look();
    assert.deepEqual(await p.turn(), ["ends", "stays"]);
    await p.pass(2 * minute);
    await bothSeen(lists, ["ends", "stays"], {}, "what was read stays");
    for (const list of lists) assert.equal((await list.read()).aged?.processInstances, 2, list.name);

    // Its end needs no Worker of the engine to be told, but somebody has to ask, since the list of the running ones lacks it for many reasons.
    p.engine.states.set("ends", "closed");
    await p.look();
    await bothSeen(lists, ["ends", "stays"], {}, "a list that lacks it says nothing of an end");
    assert.ok((await p.turn()).includes("ends"));
    await bothSeen(lists, ["stays"], {});
    assert.deepEqual(await observations(p, "ends"), ["closed", "closed"]);
    p.engine.isWorking = true;
    await p.turn();
    await p.look();
    for (const list of lists) assert.equal((await list.read()).aged, undefined, list.name);
    assert.deepEqual((await runtime.query({ text: "SELECT count(*) AS readings FROM bpmn_platform.instance_readings" })).rows.map(({ readings }) => Number(readings)), [1]);
  },

  "while Temporal refuses its list, the lists keep what was read with its age, new instances are read all the same, and one instance after the other is asked": async (runtime) => {
    const p = openLists(runtime);
    const lists = p.lists();
    await p.start("a", "b");
    await p.turn();
    await p.look();
    p.engine.isListed = false;
    for (let minutes = 0; minutes < 5; minutes += 1) {
      await p.pass(minute);
      assert.match(String(await p.look()), /refuses the list/u);
    }
    await bothSeen(lists, ["a", "b"], {});
    for (const list of lists) {
      const { aged, from } = await list.read();
      assert.deepEqual([aged?.processInstances, aged?.nothingReadSinceEpochMs], [2, from], list.name);
    }
    await p.start("new");
    assert.ok((await p.turn()).includes("new"));
    await bothSeen(lists, ["a", "b", "new"], {});
    for (const list of lists) assert.equal((await list.read()).aged?.nothingReadSinceEpochMs, null, `${list.name}: the engine answers`);
    assert.ok(await p.longestUnread() !== null);

    p.engine.isListed = true;
    assert.equal(await p.look(), null);
    for (const list of lists) assert.equal((await list.read()).aged, undefined, "one whole look tells of all of them");
  },

  "a form that cannot be read keeps no task out of the list, and its instance is read again until it can": async (runtime) => {
    const p = openLists(runtime);
    p.engine.hasForms = false;
    await p.start("a", "b");
    await p.turn();
    await p.look();
    await bothSeen(p.lists(), ["a", "b"], {});
    assert.equal((await p.taskLookup.find(reviewOf("a").taskId))?.structuredTask, null);
    assert.deepEqual(await p.turn(), [], "after a pause");
    await completeReview(runtime, "a", "committed");
    p.engine.step("b");
    await p.look();
    assert.deepEqual([await p.turn(), await p.turn()], [["a", "b"], []], "at once when something new is told of it");
    p.engine.hasForms = true;
    await p.pass(minute);
    assert.deepEqual([await p.turn(), await p.turn()], [["a", "b"], []]);
  },

  "an instance is read at once after an action of which nobody knows whether the engine took it": async (runtime) => {
    const p = openLists(runtime);
    await p.start("lost", "open", "refused");
    await p.turn();
    await p.look();
    await completeReview(runtime, "refused", "rejected");
    assert.deepEqual(await p.turn(), []);
    await completeReview(runtime, "lost", "indeterminate");
    await bothSeen(p.lists(), ["lost", "open", "refused"], {}, "the lists tell what was read, since it may never have reached the engine");
    p.engine.states.set("lost", "reviewed");
    assert.deepEqual([await p.turn(), await p.turn()], [["lost"], []]);
    const [incidents, work] = p.lists();
    assert.deepEqual([(await seen(incidents)).told, (await seen(work)).told], [["lost", "open", "refused"], ["open", "refused"]]);
    await operateOn(runtime, retryOf("lost"), "indeterminate");
    assert.deepEqual([await p.turn(), await p.turn()], [["lost"], []]);
  },

  "an answer that one part cannot use costs this part of this instance alone, which stays due until it can be used": async (runtime) => {
    const p = openLists(runtime);
    const [incidents, work] = p.lists();
    await p.start("bad", "good", "worse");
    p.engine.states.set("bad", "unreadableTasks").set("worse", "crowded");
    await p.turn();
    assert.deepEqual(await seen(work), { told: ["good"], unread: { unreadable: 2 }, mayBeOver: [] });
    assert.deepEqual(await seen(incidents), { told: ["bad", "good", "worse"], unread: {}, mayBeOver: [] });
    const since = async () => (await work.read()).unread[0]!.sinceEpochMs;
    const first = await since();
    await p.look();
    await p.pass(minute);
    assert.deepEqual(await p.turn(), ["bad", "worse"], "nothing new is told of them, and they are asked again");
    assert.equal(await since(), first - minute, "since the first failure");
    p.engine.states.clear();
    await p.pass(minute);
    assert.deepEqual(await p.turn(), ["bad", "worse"]);
    await bothSeen([incidents, work], ["bad", "good", "worse"], {});

    p.engine.states.set("bad", "unreadable");
    p.engine.step("bad");
    await p.look();
    await p.turn();
    await bothSeen([incidents, work], ["good", "worse"], { unreadable: 1 });
    assert.ok(!JSON.stringify(await work.read()).includes("secret"));
  },

  "an instance that ends its Worker each time is told as unreadable after the second one and once in the log, until an attempt comes through": async (runtime) => {
    const p = openLists(runtime);
    const lists = p.lists();
    await p.start("deadly", "good");
    p.engine.states.set("deadly", "silent");
    /** A Worker that takes the instance up after the one before ended in it, and ends in it too. */
    const attempt = async () => await p.prepare(Buffer.from("deadly"), 10_000, true);
    for (const read of [false, true]) {
      if (read) {
        p.engine.states.set("deadly", "running");
        assert.ok((await p.turn()).includes("deadly"));
        await p.look();
        await bothSeen(lists, ["deadly", "good"], {}, "the next answer makes it whole");
        assert.deepEqual(await p.turn(), []);
      } else {
        for (const key of await p.due()) if (Buffer.from(key).toString() === "good") await p.store(await p.prepare(key));
      }
      p.reported.length = 0;
      await attempt();
      await bothSeen(lists, read ? ["deadly", "good"] : ["good"], read ? {} : { notReadYet: 1 }, "one Worker may have been stopped");
      await p.pass(minute);
      p.engine.asked.length = 0;
      for (let further = 0; further < 3; further += 1) {
        assert.equal((await attempt()).kind, RecoveryHandlerOutcomeKind.Undecided);
        await bothSeen(lists, ["good"], { unreadable: 1 });
      }
      assert.deepEqual(p.engine.asked, [], "the pause, which grows, comes before the question");
      await p.prepare(Buffer.from("deadly"));
      assert.deepEqual(p.engine.asked, ["deadly"], "the attempt after the pause asks");
      assert.deepEqual(p.reported.map((error) => error instanceof DiagnosedFailure && [error.diagnosis, error.processInstanceId]), [[FailureDiagnosis.InstanceEndsAttempts, "deadly"]]);
      assert.ok((await p.due()).some((key) => Buffer.from(key).toString() === "deadly"), "it stays due");
    }
    p.engine.states.set("deadly", "running");
    await p.turn();
    p.engine.states.set("deadly", "silent");
    p.reported.length = 0;
    await p.store(await attempt());
    await attempt();
    assert.deepEqual(p.reported, [], "an attempt that could write down the silence was none that settled nothing");
  },

  "an instance that one module had no registration of when it was read is read again as soon as it has": async (runtime) => {
    const p = openLists(runtime);
    const [incidents, work] = p.lists();
    await p.start("both");
    await p.operate.recordConfirmed(processPublication("late-task"));
    await p.work.recordConfirmedProcessInstance(processPublication("late-incident"));
    await p.turn();
    await p.look();
    await p.turn();
    assert.deepEqual([(await seen(incidents)).told, (await seen(work)).told], [["both", "late-task"], ["both", "late-incident"]]);
    assert.deepEqual(await p.turn(), [], "what is not registered makes nothing due");
    await p.start("late-task", "late-incident");
    for (const list of [incidents, work]) assert.deepEqual((await seen(list)).unread, { notReadYet: 1 }, list.name);
    assert.deepEqual(await p.turn(), ["late-incident", "late-task"]);
    await bothSeen([incidents, work], ["both", "late-incident", "late-task"], {});
    assert.deepEqual(await p.turn(), []);
  },

  "an instance whose result the database refuses is told as unreadable at once and stays due": async (runtime) => {
    const p = openLists(runtime);
    await p.start("good", "refused");
    await p.turn();
    await p.look();
    await p.pass(minute);
    p.engine.step("refused");
    await p.look();
    const [key] = await p.due();
    const outcome = await p.prepare(key!);
    assert.ok("ifFailed" in outcome && outcome.ifFailed !== undefined);
    await runtime.transaction(async (session) => { await outcome.ifFailed!(session, "refusedValues"); });
    await bothSeen(p.lists(), ["good"], { unreadable: 1 });
    assert.deepEqual(await p.turn(), ["refused"]);
    await bothSeen(p.lists(), ["good", "refused"], {});
  },

  "stored rows that are damaged are told as one unreadable instance, whose other list goes on, until they are repaired": async (runtime) => {
    const p = openLists(runtime);
    await p.start("a", "b", "c");
    await p.turn();
    const [incidents, work] = p.lists();
    for (const [list, other] of [[incidents, work], [work, incidents]] as const) {
      const column = list.name === "work" ? "public_instance_json" : "public_identity_json";
      const { rows: [stored] } = await runtime.query({ text: `SELECT ${column} AS identity FROM ${list.registrations} WHERE process_instance_id = $1`, values: [Buffer.from("b")] });
      const store = async (identity: unknown) => { await runtime.query({ text: `UPDATE ${list.registrations} SET ${column} = $2 WHERE process_instance_id = $1`, values: [Buffer.from("b"), identity] }); };
      await store("{}");
      assert.deepEqual([(await seen(list)).told, (await list.read()).unread.map(({ cause }) => cause)], [["a", "c"], ["unreadable"]], list.name);
      assert.deepEqual((await seen(other)).told, ["a", "b", "c"]);
      assert.equal(list.reported.length, 1, "once, however often it is read");
      await p.pass(minute);
      p.engine.step("b");
      await p.look();
      assert.deepEqual(await p.turn(), ["b"]);
      assert.deepEqual((await seen(other)).told, ["a", "b", "c"], "the other module's registration is enough to ask the engine");
      await p.pass(minute);
      assert.deepEqual(await p.turn(), ["b"], "it is read again and again");
      const { cause } = await p.prepare(Buffer.from("b"));
      assert.deepEqual(cause?.error instanceof DiagnosedFailure && [cause.error.diagnosis, cause.error.processInstanceId], [FailureDiagnosis.InstanceRecordDamaged, "b"], "the log names it");
      await store(stored!.identity);
      await p.turn();
      await bothSeen([incidents, work], ["a", "b", "c"], {});
      assert.deepEqual(await p.turn(), []);
      list.reported.length = 0;
    }
  },

  "what somebody did is gone from both lists at once and at every server, and no reading from before it brings it back": async (runtime) => {
    const p = openLists(runtime);
    await p.start("done", "open");
    await p.turn();
    const servers = [p.lists(), p.lists({ sharedForMs: 10 * minute }), p.lists({ sharedForMs: 10 * minute })];
    for (const lists of servers) await bothSeen(lists, ["done", "open"], {});
    // The list shows a step, the engine is asked, and before its answer is stored somebody completes the task.
    p.engine.step("done");
    await p.look();
    const [key] = await p.due();
    const early = await p.prepare(key!);
    await completeReview(runtime, "done", "committed");
    const expected = async (message: string) => {
      for (const [incidents, work] of servers) {
        assert.deepEqual(await seen(work), { told: ["open"], unread: { taskCompleted: 1 }, mayBeOver: [] }, message);
        assert.deepEqual(await seen(incidents), { told: ["done", "open"], unread: { taskCompleted: 1 }, mayBeOver: ["done"] }, message);
      }
    };
    await expected("at once");
    await p.store(early);
    await expected("after the reading from before");
    p.engine.states.set("done", "reviewed");
    assert.deepEqual(await p.turn(), ["done"], "it is due without a look");
    const [[incidents, work]] = servers as [typeof servers[number]];
    assert.deepEqual([await seen(incidents), await seen(work)], [{ told: ["done", "open"], unread: {}, mayBeOver: [] }, { told: ["open"], unread: {}, mayBeOver: [] }]);

    await operateOn(runtime, retryOf("done"), "committed");
    for (const [each] of servers) assert.deepEqual(await seen(each), { told: ["open"], unread: { notReadYet: 1 }, mayBeOver: [] });
  },

  "what somebody did is read before all else that is due, the last action first and in turns with the pages that somebody looks at": async (runtime) => {
    let nowMs = 0;
    const p = openLists(runtime, () => nowMs);
    const first = async () => (await p.reading.listWished()).map((key) => Buffer.from(key).toString());
    await p.start("a", "b", "c", "cancelled", "page", "refused");
    await p.turn();
    await p.look();
    await first();
    await completeReview(runtime, "c", "committed");
    await completeReview(runtime, "refused", "rejected");
    await completeReview(runtime, "b", "indeterminate");
    assert.deepEqual(await first(), ["b", "c"], "an action of which nobody knows whether it was committed counts too, a refused one does not");
    await runtime.query({ text: "INSERT INTO bpmn_platform.operate_reading_wishes (process_instance_id, asked_at_epoch_ms) VALUES ($1, $2)", values: [Buffer.from("page"), Date.now() + 1_000] });
    assert.deepEqual(await first(), ["b", "page", "c"]);
    await p.store(await p.prepare(Buffer.from("b")));
    assert.deepEqual(await first(), ["c", "page"]);
    const { incident: _incident, interaction: _retry, ...common } = retryOf("cancelled");
    await operateOn(runtime, { ...common, interaction: { kind: "cancelInstance", processInstanceId: "cancelled" } }, "committed");
    assert.deepEqual(await first(), ["cancelled", "page", "c"], "the actions of both modules");
    p.engine.states.set("cancelled", "closed");
    await p.turn();
    assert.deepEqual(await first(), ["page"], "every reading answers the action from before it");
  },

  "an instance that somebody cancelled is out of both lists at once, however old its reading is, and the end that the engine tells keeps it out": async (runtime) => {
    const p = openLists(runtime);
    await p.start("gone", "open");
    await p.turn();
    await p.pass(30 * 24 * 60 * minute);
    const servers = [p.lists(), p.lists({ sharedForMs: 10 * minute })];
    for (const lists of servers) await bothSeen(lists, ["gone", "open"], {});
    const { incident: _incident, interaction: _retry, ...common } = retryOf("gone");
    await operateOn(runtime, { ...common, interaction: { kind: "cancelInstance", processInstanceId: "gone" } }, "committed");
    for (const lists of servers) await bothSeen(lists, ["open"], { notReadYet: 1 });
    p.engine.states.set("gone", "closed");
    assert.ok((await p.turn()).includes("gone"));
    for (const lists of servers) await bothSeen(lists, ["open"], {});
    // The next look deletes what was stored of it, so a shared reading that still has it is replaced.
    await p.look();
    for (const lists of servers) await bothSeen(lists, ["open"], {}, "after the look");
  },

  "Temporal shows its list while no Worker of the engine answers: the lists say since when nothing was read": async (runtime) => {
    const p = openLists(runtime);
    const lists = p.lists();
    await p.start("a", "b");
    await p.turn();
    await p.look();
    p.engine.isWorking = false;
    for (let minutes = 0; minutes < 3; minutes += 1) {
      await p.pass(minute);
      assert.equal(await p.look(), null, "the list goes on and shows nothing new");
      const idle = await p.longestUnread();
      if (idle !== null) await p.store(await p.prepare(Buffer.from(idle)));
    }
    for (const list of lists) {
      const { aged, told } = await list.read();
      assert.deepEqual([told.length, aged?.processInstances, aged?.nothingReadSinceEpochMs], [2, 2, aged?.oldestEpochMs], list.name);
      assert.ok(Date.now() - aged!.nothingReadSinceEpochMs! > maxAgeMs);
    }
    p.engine.isWorking = true;
    await p.store(await p.prepare(Buffer.from((await p.longestUnread())!)));
    for (const list of lists) assert.equal((await list.read()).aged, undefined, "one answer is enough, since the list told that nothing changed");
  },

  "a task that opens while Temporal's list stands still makes no list look fresh": async (runtime) => { await standingStill(runtime, "reviewed"); },

  "an end while Temporal's list stands still makes no list look fresh": async (runtime) => { await standingStill(runtime, "closed"); },

  "one instance that Temporal's list has lost for good ages the others only for ten minutes": async (runtime) => {
    const p = openLists(runtime);
    const lists = p.lists();
    await p.start("lost", "other");
    await p.turn();
    await p.look();
    p.engine.lostToList.add("lost");
    p.engine.step("lost");
    await operateOn(runtime, retryOf("lost"), "committed");
    assert.deepEqual(await p.turn(), ["lost"]);
    const agedNow = async () => await Promise.all(lists.map(async (list) => (await list.read()).aged?.processInstances ?? 0));
    for (let looks = 0; looks < 3; looks += 1) {
      await p.pass(maxAgeMs / 2);
      await p.look();
    }
    assert.deepEqual(await agedNow(), [2, 2], "nobody can tell a list that lost one instance from one that is late");
    // A later step of the other one, which the list shows, is no proof that it lacks no step of this one.
    p.engine.step("other");
    await p.look();
    await p.turn();
    await p.pass(maxAgeMs + 1_000);
    await p.look();
    assert.deepEqual(await agedNow(), [2, 2]);
    await p.pass(10 * minute);
    await p.look();
    assert.deepEqual(await agedNow(), [1, 1], "the lost one is as old as its own reading, and the other one as fresh as the look");
  },

  "the turn through all instances takes four readings a second, fewer where one takes long, and one every two seconds while others are due": async (runtime) => {
    let nowMs = 0;
    const p = openLists(runtime, () => nowMs);
    await p.start("a", "b");
    await p.turn();
    await p.pass(minute);
    await p.look();
    const turns = async () => {
      let taken = 0;
      while ((await p.reading.listTurn()).length > 0) taken += 1;
      return taken;
    };
    assert.equal(await turns(), 4);
    await p.pass(1_000);
    assert.equal(await turns(), 4);
    p.engine.answersIn = async () => { nowMs += 1_000; };
    await p.store(await p.prepare(Buffer.from("b")));
    assert.deepEqual((await p.reading.listTurn()).length, 0);
    await p.pass(900);
    assert.equal(await turns(), 0, "a reading took 200 ms in the mean, of which 5 times as much is the pause");
    await p.pass(200);
    assert.equal(await turns(), 1);

    const overdue = async () => (await p.reading.listWished()).map((key) => Buffer.from(key).toString());
    assert.deepEqual(await overdue(), [], "the turn has just gone on");
    nowMs += 2_000;
    assert.deepEqual([await overdue(), await overdue()], [["a"], []], "the longest unread, and b was just read");
    nowMs += 2_000;
    assert.deepEqual(await overdue(), ["a"]);
    await p.pass(minute);
    await p.look();
    nowMs += 2_000;
    assert.deepEqual(await overdue(), ["a", "b"], "the next ones too, as the first may be under way elsewhere");
  },

  "an answer and a missing one take the row of the engine's silence before that of any reading, so that no two of them wait for each other": async (runtime) => {
    const order: string[] = [];
    // A runtime keeps its pool to itself, so what stands in front of one has to call it by its own methods.
    const watched = {
      query: async (query: PostgresqlQuery) => await runtime.query(query),
      transaction: async (run: Parameters<PostgresqlRuntime["transaction"]>[0]) => await runtime.transaction(async (session) => await run({
        query: async (query) => {
          const [, table] = /(?:DELETE FROM|INSERT INTO|UPDATE) bpmn_platform\.(engine_silence|instance_readings)\b/u.exec(query.text) ?? [];
          if (table !== undefined) order.push(table);
          return await session.query(query);
        },
      })),
    } as unknown as PostgresqlRuntime;
    const p = openLists(watched);
    await p.start("one");
    for (const state of ["silent", "running"] as const) {
      p.engine.states.set("one", state);
      order.length = 0;
      await p.store(await p.prepare(Buffer.from("one")));
      assert.deepEqual([order[0], order.lastIndexOf("engine_silence")], ["engine_silence", 0], state);
    }
  },

  "both lists tell since when every open instance was asked itself, however fresh Temporal's list keeps them": async (runtime) => {
    const p = openLists(runtime);
    const lists = p.lists();
    const askedAgo = async () => await Promise.all(lists.map(async (list) => {
      const { askedSince, aged } = await list.read();
      assert.equal(aged, undefined, list.name);
      return askedSince === undefined ? null : Math.round((Date.now() - askedSince) / minute);
    }));
    await p.start("first", "second");
    await p.look();
    assert.deepEqual(await askedAgo(), [null, null], "the instances without a reading are told by themselves");
    await p.turn();
    await p.pass(3 * minute);
    await p.look();
    assert.deepEqual(await askedAgo(), [3, 3]);
    await p.store(await p.prepare(Buffer.from("first")));
    assert.deepEqual(await askedAgo(), [3, 3]);
    await p.store(await p.prepare(Buffer.from("second")));
    assert.deepEqual(await askedAgo(), [0, 0]);
  },

  "after the clock of the database was put back, newer answers are stored all the same, and a reading of a time to come is never told as fresh": async (runtime) => {
    const p = openLists(runtime);
    const lists = p.lists();
    await p.start("a", "b");
    await p.turn();
    await p.look();
    await p.pass(-60 * minute);
    for (const list of lists) assert.deepEqual((await seen(list)).unread, { notReadYet: 2 }, "nobody knows how old they are");
    p.engine.states.set("a", "closed");
    assert.deepEqual(await p.turn(), ["a", "b"]);
    await bothSeen(lists, ["b"], {});
    await p.look();
    for (const list of lists) assert.equal((await list.read()).aged, undefined);
    assert.deepEqual(await p.turn(), []);
  },

  "what an Activity does shows only when its instance is read, so the list of incidents tells the age of that reading": async (runtime) => {
    const p = openLists(runtime);
    const [incidents, work] = p.lists();
    p.engine.activities = true;
    await p.start("calls");
    await p.turn();
    await p.pass(maxAgeMs + 1_000);
    await p.look();
    assert.deepEqual([(await incidents.read()).aged?.processInstances, (await work.read()).aged], [1, undefined]);
    assert.deepEqual(await p.turn(), ["calls"]);
    await p.pass(19_000);
    assert.deepEqual(await p.turn(), []);
    await p.pass(2_000);
    assert.deepEqual([await p.turn(), (await incidents.read()).aged], [["calls"], undefined], "soon enough for lists that may be 30 seconds old");
  },

  "an instance whose engine names a time is read again as one with an Activity out, so that its reading stays young": async (runtime) => {
    const p = openLists(runtime);
    const [incidents] = p.lists();
    await p.start("later");
    assert.equal(await p.look(), null);
    p.engine.lookAgainInMs = 45_000;
    await p.turn();
    // The list shows the mark of the step that was read, so only the named time brings the instance back.
    assert.equal(await p.look(), null);
    await p.pass(19_000);
    assert.deepEqual(await p.turn(), []);
    await p.pass(2_000);
    await p.look();
    assert.deepEqual([await p.turn(), (await incidents.read()).aged], [["later"], undefined], "before the named time, or the list would call the reading old");
    p.engine.lookAgainInMs = null;
    await p.pass(21_000);
    assert.deepEqual(await p.turn(), ["later"], "the time that was named before the last answer");
    await p.pass(61_000);
    assert.deepEqual(await p.turn(), []);
  },

  "an instance without an answer is told as such since its first question, and one that was read before keeps what was read": async (runtime) => {
    const p = openLists(runtime);
    const lists = p.lists();
    await p.start("good", "silent");
    await p.turn();
    await bothSeen(lists, ["good"], { unanswered: 1 });
    const since = async () => (await lists[1].read()).unread[0]!.sinceEpochMs;
    const first = await since();
    await p.pass(minute);
    assert.ok((await p.turn()).includes("silent"));
    assert.equal(await since(), first - minute);
    p.engine.states.set("silent", "running").set("good", "silent");
    p.engine.step("good");
    await p.look();
    await p.turn();
    await bothSeen(lists, ["good", "silent"], {});
    // An engine that never answers uses up its share of the attempt, and what is left is enough to write that down.
    p.engine.answersIn = async () => await new Promise<never>(() => undefined);
    await p.start("late");
    const key = (await p.due()).find((due) => Buffer.from(due).toString() === "late");
    const outcome = await p.prepare(key!, 100);
    assert.deepEqual([outcome.kind, String(outcome.cause?.error)], ["undecided", "Error: the engine did not answer in time"]);
    await p.store(outcome);
    await bothSeen(lists, ["good", "silent"], { unanswered: 1 });
  },

  "an instance that the engine does not know is told as such and stays, until its end is known without the engine": async (runtime) => {
    const p = openLists(runtime);
    const [incidents, work] = p.lists();
    await p.start("good", "unknown");
    await p.turn();
    await p.look();
    await bothSeen([incidents, work], ["good"], { unknown: 1 });
    assert.deepEqual(await observations(p, "unknown"), ["active", "indeterminate"]);
    await p.pass(minute);
    assert.deepEqual(await p.turn(), ["unknown"], "it is asked again");
    await incidents.end("unknown");
    await p.pass(minute);
    await p.turn();
    await bothSeen([incidents, work], ["good"], {});
    assert.deepEqual(await observations(p, "unknown"), ["closed", "closed"]);
  },

  "an entry is found by its key alone however old its reading is": async (runtime) => {
    const p = openLists(runtime);
    await p.start("held-1");
    await p.turn();
    const absent = { processInstanceId: "called", elementId: "Review", activation: 1 };
    const [present] = [reviewOf("held-1").taskId];
    const retry = (id: string) => ({ kind: "retryIncident", incidentId: failedEffect(id).incident.id }) as const;
    const release = (id: string) => ({ kind: "releaseHeldStep", heldStepId: heldStep(id).id }) as const;
    await p.look();
    const found = async () => [
      (await p.taskLookup.find(present))?.registration.instance.processInstanceId,
      ...[await p.incidentLookup.find(retry("held-1")), await p.incidentLookup.find(release("held-1"))].flatMap((entry) => [entry?.registration.instance.processInstanceId, entry?.observed != null]),
    ];
    assert.deepEqual(await found(), ["held-1", "held-1", true, "held-1", true]);
    assert.equal(await p.taskLookup.find(absent), null);
    assert.equal(await p.incidentLookup.find(retry("called")), null);

    await p.pass(maxAgeMs + 1_000);
    assert.deepEqual(await found(), ["held-1", "held-1", false, "held-1", false], "too long ago to be shown without asking");
  },

  "a lost registration takes the list from nobody, which counts it, and the instance is not asked for the missing half": async (runtime) => {
    const p = openLists(runtime);
    const [incidents, work] = p.lists();
    await p.start("a", "b", "lost");
    await p.turn();
    await runtime.query({ text: "DELETE FROM bpmn_platform.work_processes WHERE process_instance_id = $1", values: [Buffer.from("lost")] });
    assert.deepEqual([(await work.read()).told, (await work.read()).lost], [["a", "b"], 1]);
    assert.deepEqual([(await incidents.read()).told, (await incidents.read()).lost, (await incidents.read()).lostTasks], [["a", "b", "lost"], 0, 1]);
    assert.deepEqual(await p.round(), ["a", "b", "lost"]);
    assert.deepEqual([(await work.read()).told, (await incidents.read()).told], [["a", "b"], ["a", "b", "lost"]]);
    await p.work.recordConfirmedProcessInstance(processPublication("lost"));
    assert.deepEqual(await p.turn(), ["lost"], "it is due by itself once it is recorded again");
    assert.deepEqual((await work.read()).told, ["a", "b", "lost"]);
  },

  "whatever order people act, readings are stored and instances end in, beside each stored task stands who holds it, and no task of an ended instance is left": async (runtime) => {
    const p = openLists(runtime);
    const ids = ["named-1", "named-2", "parallel-1", "parallel-2", "plain"];
    await p.start(...ids);
    let seed = 20_270_102;
    const pick = <Of>(of: readonly Of[]): Of => { seed = (seed * 48_271) % 2_147_483_647; return of[seed % of.length]!; };
    const underWay: RecoveryHandlerOutcome[] = [];
    const counted = { claim: 0, release: 0, complete: 0, ask: 0, store: 0, end: 0 };
    const [held, ended] = [new Set<string>(), new Set<string>()];
    const claimOf = async (task: WorkTaskReference) => {
      const { rows: [row] } = await runtime.query({
        text: "SELECT claim_generation, actor_id FROM bpmn_platform.work_claims WHERE hosting_process_instance_id = $1 AND task_process_instance_id = $1 AND element_id = $2 AND activation = $3",
        values: [Buffer.from(task.hostingProcessInstanceId), Buffer.from(task.taskId.elementId), task.taskId.activation],
      });
      const generation = row === undefined ? 0 : Number(row.claim_generation);
      const isNamed = task.hostingProcessInstanceId.startsWith("named") && generation === 0;
      return isNamed ? { generation: 1, holder: "anna" } : { generation, holder: row?.actor_id == null ? null : Buffer.from(row.actor_id as Uint8Array).toString() };
    };
    for (let step = 0; step < 400; step += 1) {
      const id = pick(ids);
      const task = reviewOf(id, id.startsWith("parallel") ? pick([1, 2, 3]) : 1);
      const named = id.startsWith("named") ? { namedPerson: "anna" } : {};
      const { generation, holder } = await claimOf(task);
      const own = <Event extends object>(events: Readonly<Record<string, Event>>) => Object.fromEntries(Object.entries(events).map(([name, event]) => [name, { ...event, ...task }]));
      const kind = pick(["claim", "claim", "release", "complete", "ask", "ask", "store", "store", step > 300 && id !== "named-2" && id !== "parallel-2" ? "end" : "claim"] as const);
      const action = `${kind}-${String(step)}`;
      if (kind === "claim") {
        const input = claimInput(action, pick(["ada", "anna", "ben"]), generation, action);
        await p.work.claimTask({ ...input, ...named, task, audit: own(input.audit) as typeof input.audit });
      } else if (kind === "release" && holder !== null) {
        const input = releaseInput(action, holder, generation, action);
        await p.work.releaseTask({ ...input, ...named, task, audit: own(input.audit) as typeof input.audit });
      } else if (kind === "complete" && holder !== null) {
        await completeAs(p.work, { ...completionBinding(action), actorId: holder, claimGeneration: generation, task }, pick(["committed", "rejected", "indeterminate"]), named);
      } else if (kind === "ask") {
        if (!ended.has(id)) p.engine.states.set(id, pick(["running", "running", "running", "reviewed", "unreadableTasks"]));
        underWay.push(await p.prepare(Buffer.from(id)));
      } else if (kind === "store" && underWay.length > 0) await p.store(underWay.splice(seed % underWay.length, 1)[0]!);
      else if (kind === "end") {
        // Whoever asks for one task may find the end out before the recovery Worker does.
        if (pick([true, false])) await p.work.recordObservation(id, "closed");
        p.engine.states.set(id, "closed");
        underWay.push(await p.prepare(Buffer.from(id)));
        ended.add(id);
      }
      else continue;
      counted[kind] += 1;

      const { rows } = await runtime.query({ text: "SELECT task.*, registration.observation FROM bpmn_platform.work_open_tasks AS task JOIN bpmn_platform.work_processes AS registration USING (process_instance_id)" });
      for (const row of rows) {
        const stored = reviewOf(Buffer.from(row.process_instance_id as Uint8Array).toString(), Number(row.activation));
        const { holder: wanted } = await claimOf(stored);
        const told = row.holder === null ? null : Buffer.from(row.holder as Uint8Array).toString();
        assert.equal(told, wanted, `${action}: ${JSON.stringify(stored)}`);
        assert.equal(typeof readShownTask(row), "object");
        if (told !== null && row.observation !== "closed") held.add(told);
      }
    }
    for (const reading of underWay) await p.store(reading);
    assert.equal(ended.size, 3);
    for (const id of ids) if (!ended.has(id)) {
      p.engine.states.set(id, "running");
      await p.store(await p.prepare(Buffer.from(id)));
    }
    // What only the registration knew of an end goes with the next look.
    await p.look();
    const { rows } = await runtime.query({ text: "SELECT process_instance_id FROM bpmn_platform.work_open_tasks" });
    const left = new Set(rows.map(({ process_instance_id: id }) => Buffer.from(id as Uint8Array).toString()));
    assert.deepEqual([...left].toSorted(), ids.filter((id) => !ended.has(id)));
    assert.ok(Object.values(counted).every((times) => times > 0), JSON.stringify(counted));
    assert.deepEqual([...held].toSorted(), ["ada", "anna", "ben"]);
  },
};
