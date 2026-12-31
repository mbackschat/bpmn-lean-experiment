/** What both lists tell of the open instances while the engine and its list fail in each of the ways they can, over SQLite and over the real database. */
import assert from "node:assert/strict";

import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { IncidentSnapshotUnavailableError } from "@bpmn-lean/platform-operate";
import { WorkSnapshotUnavailableError } from "@bpmn-lean/platform-work";

import { processPublication } from "../../../../modules/operate/test/support/process-instance-repository-contract.ts";
import { completeReview, failedEffect, heldStep, maxAgeMs, openLists, operateOn, retryOf, reviewOf } from "./open-lists.ts";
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

export const openListsContract: Readonly<Record<string, (runtime: PostgresqlRuntime) => Promise<void>>> = {
  "nothing is told before the first look, and from then on each open instance is told as not read yet until its own reading is through": async (runtime) => {
    const p = openLists(runtime);
    const lists = p.lists();
    await p.start("a", "b");
    await assert.rejects(lists[0].read(), IncidentSnapshotUnavailableError);
    await assert.rejects(lists[1].read(), WorkSnapshotUnavailableError);
    assert.equal(await p.look(), null);
    await bothSeen(lists, [], { notReadYet: 2 });
    for (const list of lists) assert.equal((await list.read()).aged, undefined);
    const [first, second] = await p.due();
    await p.store(await p.prepare(first!));
    await bothSeen(lists, ["a"], { notReadYet: 1 }, "neither waits for the other");
    await p.store(await p.prepare(second!));
    await bothSeen(lists, ["a", "b"], {});
    assert.deepEqual(await p.turn(), [], "nothing is due while nothing changes");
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

  "an instance whose stored file cannot be read keeps its task and its incident, and costs no other anything": async (runtime) => {
    const p = openLists(runtime);
    p.engine.hasForms = false;
    await p.start("a", "b");
    await p.turn();
    await bothSeen(p.lists(), ["a", "b"], {});
    assert.equal((await p.taskLookup.find(reviewOf("a").taskId))?.structuredTask, null);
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
      for (let further = 0; further < 3; further += 1) {
        await attempt();
        await bothSeen(lists, ["good"], { unreadable: 1 });
      }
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
    assert.ok("ifRefused" in outcome && outcome.ifRefused !== undefined);
    await runtime.transaction(async (session) => { await outcome.ifRefused!(session); });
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
      assert.deepEqual(await p.turn(), ["b"], "it stays due");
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
    assert.deepEqual(await p.turn(), ["unknown"], "it is asked again");
    await incidents.end("unknown");
    await p.turn();
    await bothSeen([incidents, work], ["good"], {});
    assert.deepEqual(await observations(p, "unknown"), ["closed", "closed"]);
  },

  "an entry is found by its key alone however old its reading is, and called gone only where every open instance was read since": async (runtime) => {
    const p = openLists(runtime);
    await p.start("held-1");
    await p.turn();
    const absent = { processInstanceId: "called", elementId: "Review", activation: 1 };
    const [present] = [reviewOf("held-1").taskId];
    const retry = (id: string) => ({ kind: "retryIncident", incidentId: failedEffect(id).incident.id }) as const;
    const release = (id: string) => ({ kind: "releaseHeldStep", heldStepId: heldStep(id).id }) as const;
    const gone = async () => [await p.taskLookup.isKnownAbsent(absent), await p.incidentLookup.isKnownAbsent(retry("called")), await p.incidentLookup.isKnownAbsent(release("called"))];
    assert.deepEqual(await gone(), [false, false, false], "nobody looked at the list yet");
    await p.look();
    assert.deepEqual(await gone(), [true, true, true]);
    assert.deepEqual([await p.taskLookup.isKnownAbsent(present), await p.incidentLookup.isKnownAbsent(retry("held-1")), await p.incidentLookup.isKnownAbsent(release("held-1"))], [false, false, false]);
    const found = async () => [
      (await p.taskLookup.find(present))?.registration.instance.processInstanceId,
      ...[await p.incidentLookup.find(retry("held-1")), await p.incidentLookup.find(release("held-1"))].flatMap((entry) => [entry?.registration.instance.processInstanceId, entry?.observedAtEpochMs != null]),
    ];
    assert.deepEqual(await found(), ["held-1", "held-1", true, "held-1", true]);
    assert.equal(await p.taskLookup.find(absent), null);
    assert.equal(await p.incidentLookup.find(retry("called")), null);

    await p.pass(maxAgeMs + 1_000);
    assert.deepEqual([await gone(), await found()], [[false, false, false], ["held-1", "held-1", false, "held-1", false]], "too long ago");
    await p.look();
    assert.deepEqual(await gone(), [true, true, true]);
    await p.start("new");
    assert.deepEqual(await gone(), [false, false, false], "one that was not read may have it");
    p.engine.states.set("new", "unreadable");
    await p.turn();
    assert.deepEqual(await gone(), [false, false, false], "so may one that cannot be read");
    p.engine.states.set("new", "running");
    await p.turn();
    assert.deepEqual(await gone(), [true, true, true]);
    await completeReview(runtime, "new", "committed");
    assert.deepEqual([await gone(), await p.taskLookup.find(reviewOf("new").taskId)], [[false, false, false], null], "and one that somebody did something with");
    await p.turn();
    await runtime.query({ text: "DELETE FROM bpmn_platform.work_processes WHERE process_instance_id = $1", values: [Buffer.from("new")] });
    assert.deepEqual(await gone(), [false, true, true], "and one whose registration is lost");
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
};
