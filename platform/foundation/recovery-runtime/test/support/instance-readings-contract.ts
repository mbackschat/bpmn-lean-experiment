/** Which instances are read after which looks at the engine's list, for the statements over SQLite and over the real database. */
import assert from "node:assert/strict";

import type { PostgresqlQuery, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { PostgresqlInstanceLookRepository, endedMark, foundInstance, instanceLookDueSql, readingsContextSql, recordPage, recordReading, recordUnanswered, takeTurns } from "@bpmn-lean/platform-recovery-runtime";

import { recordLook } from "./record-look.ts";

export type InstanceReadingsStore = Readonly<{
  session: Pick<PostgresqlRuntime, "query" | "transaction">;
  /** Makes an open registration of the instance. */
  register: (processInstanceId: string) => Promise<void>;
  /** The instances to be read at `nowEpochMs`, in order. */
  due: (nowEpochMs: number) => Promise<readonly string[]>;
  /** An action on the instance was committed, or nobody knows whether it was, of which `ordinal` is the audit event. */
  act: (source: "work" | "operate", processInstanceId: string, ordinal: number, outcome?: "committed" | "indeterminate") => Promise<void>;
  /** Since when Temporal shows an older state, `null` while it does not. */
  putBack: (sinceEpochMs: number | null) => Promise<void>;
  /** The instance is over. */
  close: (processInstanceId: string) => Promise<void>;
  /** Whom the turn through all instances asks at `nowEpochMs`, `null` for nobody. */
  unread: (nowEpochMs: number) => Promise<string | null>;
  /** Its question waits for so long until the next attempt, less than 0 for one whose wait is over. */
  putOff: (processInstanceId: string, forMs: number) => Promise<void>;
}>;

type Reading = Readonly<{ lookAgainAt?: number; work?: number; operate?: number; incomplete?: boolean; /** What the reading found before it asked the engine. */ found?: Awaited<ReturnType<typeof foundInstance>> }>;

const second = 1_000;

function driver({ session, register, due, unread }: InstanceReadingsStore) {
  let began: number | null = null;
  const found = async (processInstanceId: string) => await foundInstance(session, processInstanceId, "0");
  const one = async (text: string, processInstanceId?: string): Promise<number | null> => {
    const { rows: [row] } = await session.query({ text, values: processInstanceId === undefined ? [] : [Buffer.from(processInstanceId)] });
    return row === undefined || row.value === null ? null : Number(row.value);
  };
  return {
    found,
    register: async (...ids: readonly string[]) => { for (const id of ids) await register(id); },
    dueAt: async (atSeconds: number) => await due(atSeconds * second),
    /** A look that begins at `at` and lasts two seconds, in which the list shows `marks`, asked for at `listedAt`. */
    look: async (at: number, marks: Readonly<Record<string, string | null>>, { listedAt = at, after = began }: Readonly<{ listedAt?: number; after?: number | null }> = {}): Promise<boolean> => {
      const listed = Object.entries(marks).map(([processInstanceId, mark]) => ({ processInstanceId, mark, listedAtEpochMs: listedAt * second }));
      const written = await recordLook(session, after, { beganAtEpochMs: at * second, endedAtEpochMs: (at + 2) * second, restsUntilEpochMs: (at + 10) * second, listed });
      if (written) began = at * second;
      return written;
    },
    /** A page of a look that began at `beganAt`, asked for at `at` and there at once. */
    page: async (at: number, marks: Readonly<Record<string, string | null>>, { beganAt = at, after = began }: Readonly<{ beganAt?: number; after?: number | null }> = {}): Promise<void> => {
      const listed = Object.entries(marks).map(([processInstanceId, mark]) => ({ processInstanceId, mark, listedAtEpochMs: at * second }));
      await recordPage(session, after, { beganAtEpochMs: beganAt * second, endedAtEpochMs: at * second, listed });
    },
    written: async (processInstanceId: string) => {
      const at = await one("SELECT listed_at_epoch_ms AS value FROM bpmn_platform.instance_readings WHERE process_instance_id = $1", processInstanceId);
      return at === null ? null : at / second;
    },
    read: async (processInstanceId: string, at: number, mark: string | null, { lookAgainAt, work = 0, operate = 0, incomplete = false, found: before }: Reading = {}) => {
      await recordReading(session, {
        processInstanceId, readAtEpochMs: at * second, mark, listedMark: (before ?? await found(processInstanceId)).listedMark,
        lookAgainAtEpochMs: lookAgainAt === undefined ? null : lookAgainAt * second, incomplete, actionHeads: { work, operate },
      });
      // What the one module that has a registration here stores of its list. Without the note of it the instance stays due.
      for (const text of [
        `INSERT INTO bpmn_platform.operate_instance_readings (process_instance_id, unsupported_incidents_json, held_steps_json, untaken_steps_json)
          VALUES ($1, '[]', '[]', '{}') ON CONFLICT DO NOTHING`,
        "UPDATE bpmn_platform.operate_process_instances SET has_part = true WHERE process_instance_id = $1",
      ]) await session.query({ text, values: [Buffer.from(processInstanceId)] });
    },
    /** Since when the stored reading is behind, in seconds. */
    behindSince: async (processInstanceId: string) => {
      const since = await one("SELECT behind_since_epoch_ms AS value FROM bpmn_platform.instance_readings WHERE process_instance_id = $1", processInstanceId);
      return since === null ? null : since / second;
    },
    /** Up to when the stored reading is known to be right, in seconds, `null` where the instance was never read. */
    freshAt: async (processInstanceId: string) => {
      const at = await one("SELECT fresh_at_epoch_ms AS value FROM bpmn_platform.fresh_readings WHERE process_instance_id = $1", processInstanceId);
      return at === null ? null : at / second;
    },
    unanswered: async (processInstanceId: string, at: number) => {
      await recordUnanswered(session, processInstanceId, { nowEpochMs: at * second, actionHeads: { work: 0, operate: 0 } });
    },
    answered: async () => { await session.query({ text: "DELETE FROM bpmn_platform.engine_silence" }); },
    unreadAt: async (atSeconds: number) => await unread(atSeconds * second),
    turnsAt: async (atSeconds: number, pauseMs = 250) => await takeTurns(session, { pauseMs, atMost: 4 }, `${String(atSeconds * second)}`),
    dueLook: async () => (await session.query({ text: instanceLookDueSql })).rows.length === 1,
    readings: async () => (await session.query({ text: "SELECT process_instance_id FROM bpmn_platform.instance_readings ORDER BY process_instance_id" })).rows
      .map(({ process_instance_id: id }) => Buffer.from(id as Uint8Array).toString()),
    /** Since when the list is known to lack a step, in seconds. */
    lateSince: async () => {
      const since = await one("SELECT unshown_since_epoch_ms AS value FROM bpmn_platform.instance_look");
      return since === null ? null : since / second;
    },
    /** When the engine is known to have told something last, in seconds. */
    lastAnswer: async () => {
      const at = await one(`SELECT readings.last_answer_at_epoch_ms AS value FROM (${readingsContextSql}) AS readings`);
      return at === null ? null : at / second;
    },
    deleted: async () => await one("SELECT deleted_readings AS value FROM bpmn_platform.instance_look"),
  };
}

export const instanceReadingsContract: Readonly<Record<string, (store: InstanceReadingsStore) => Promise<void>>> = {
  "while the list lacks a step that a reading told, no instance counts as unchanged since that reading": async (store) => {
    const { register, look, read, freshAt, unreadAt, lateSince } = driver(store);
    await register("a", "b");
    for (const id of ["a", "b"]) await read(id, 0, "run:1");
    await look(10, { a: "run:1", b: "run:1" });
    await read("a", 20, "run:2");
    await look(30, { a: "run:1", b: "run:1" });
    assert.deepEqual([await freshAt("a"), await freshAt("b"), await lateSince()], [20, 20, 20]);
    await read("a", 40, "run:3");
    await look(50, { a: "run:1", b: "run:1" });
    assert.deepEqual([await freshAt("a"), await freshAt("b"), await lateSince()], [40, 20, 20], "the first step that the list lacks counts");
    assert.equal(await unreadAt(51), "b", "nothing tells of the others, so they are asked in turn");
    await look(60, { a: "run:2", b: "run:1" });
    assert.deepEqual([await freshAt("a"), await freshAt("b"), await lateSince()], [40, 40, 40], "it goes on and lacks the last step still");
    await read("a", 65, "run:3");
    await look(70, { a: "run:2", b: "run:1" });
    assert.deepEqual([await freshAt("a"), await freshAt("b"), await lateSince()], [65, 40, 40], "which was told at 40 for the first time");
    await look(80, { a: "run:3", b: "run:1" });
    assert.deepEqual([await freshAt("a"), await freshAt("b"), await lateSince()], [80, 80, null]);
  },

  "only the list's own later step of an instance shows that it has caught up, and no step of another one": async (store) => {
    const { register, look, read, freshAt, lateSince } = driver(store);
    await register("a", "b");
    for (const id of ["a", "b"]) await read(id, 0, "run:9");
    await look(10, { a: "run:9", b: "run:9" });
    await read("a", 20, "run:12");
    await read("b", 25, "run:10");
    await look(30, { a: "run:9", b: "run:11" });
    assert.deepEqual([await lateSince(), await freshAt("b")], [20, 25]);
    await read("b", 31, "run:11");
    await look(40, { a: "run:9", b: "run:11" });
    assert.deepEqual([await lateSince(), await freshAt("b")], [20, 31], "Temporal writes the two of them in no order");
    await look(50, { a: "run:100", b: "run:11" });
    assert.deepEqual([await lateSince(), await freshAt("a"), await freshAt("b")], [null, 20, 50], "a step later than the one that was missed");

    await read("a", 60, "next:3");
    await look(70, { a: "run:120", b: "run:11" });
    assert.equal(await lateSince(), 60, "the Run before");
    await look(80, { a: "third:1", b: "run:11" });
    assert.equal(await lateSince(), null, "a Run after it");
  },

  "a list that is always one step behind an instance is as late as that step, however long this goes on": async (store) => {
    const { register, look, read, lateSince } = driver(store);
    await register("a");
    await read("a", 0, "run:0");
    for (let step = 1; step < 40; step += 1) {
      await look(step * 10, { a: `run:${String(step - 1)}` });
      await read("a", step * 10 + 5, `run:${String(step + 1)}`);
      if (step > 2) assert.equal(await lateSince(), step * 10 - 5);
    }
  },

  "an instance that ended and that the list goes on showing is a step that it lacks, until the list lacks the instance": async (store) => {
    const { register, look, read, freshAt, lateSince, readings } = driver(store);
    await register("a", "b");
    for (const id of ["a", "b"]) await read(id, 0, "run:1");
    await look(10, { a: "run:1", b: "run:1" });
    await read("a", 20, endedMark);
    await store.close("a");
    for (const at of [30, 40]) await look(at, { a: "run:1", b: "run:1" });
    assert.deepEqual([await freshAt("b"), await lateSince(), await readings()], [20, 20, ["a", "b"]]);
    await look(45, { a: "run:2", b: "run:1" });
    assert.equal(await lateSince(), 20, "a step from before its end");
    await look(50, { b: "run:1" });
    assert.deepEqual([await freshAt("b"), await lateSince(), await readings()], [50, null, ["b"]]);
  },

  "a new instance that the list lacks is one of its missing steps, and one that the list lost for good only for ten minutes": async (store) => {
    const { register, look, read, freshAt, lateSince } = driver(store);
    await register("a", "new");
    await read("a", 0, "run:1");
    await look(10, { a: "run:1" });
    await read("new", 20, "run:1");
    for (const at of [30, 40]) await look(at, { a: "run:1" });
    assert.deepEqual([await freshAt("a"), await lateSince()], [20, 20]);
    await read("a", 60, "run:2");
    await read("new", 61, "run:1");
    for (const at of [70, 619]) await look(at, { a: "run:2" });
    assert.deepEqual([await lateSince(), await freshAt("a")], [20, 60], "a step of another one tells nothing of it");
    await look(620, { a: "run:2" });
    assert.deepEqual([await lateSince(), await freshAt("a"), await freshAt("new")], [null, 620, 61], "the lost one ages alone");
    await read("new", 630, "run:5");
    await look(640, { a: "run:2" });
    assert.deepEqual([await lateSince(), await freshAt("new")], [null, 630], "also with its further steps");
    await read("a", 650, "run:3");
    await look(660, { a: "run:2" });
    assert.equal(await lateSince(), 650, "a step of another one is missed as before");
  },

  "a look counts a step that the list lacks also where another Worker learned of it while this one was being stored": async (store) => {
    const { session } = store;
    const { register, look, page, read, lateSince } = driver(store);
    await register("a", "b");
    for (const [round, learnedBy] of (["reading", "page"] as const).entries()) {
      const from = 100 * round;
      for (const id of ["a", "b"]) await read(id, from + 1, `run:${String(3 * round + 1)}`);
      const [earlier, later] = [`run:${String(3 * round + 1)}`, `run:${String(3 * round + 2)}`];
      assert.equal(await look(from + 2, { a: earlier, b: earlier }), true);
      // Of one instance the list lacks a step for longer than of the other, and only this look shows that step.
      await read("a", from + 3, later);
      await page(from + 4, { a: earlier });
      assert.equal(await lateSince(), from + 3);
      let [isAsked, isLearned] = [false, false];
      const learn = async () => {
        isLearned = true;
        await read("b", from + 5, later);
        if (learnedBy === "page") await page(from + 9, { b: earlier });
      };
      // The reading comes before the look asks which steps are lacking, and the page after that and before the look counts.
      const over = {
        query: async (query: PostgresqlQuery) => {
          const asks = query.text.includes("AND stored.behind_since_epoch_ms IS NOT NULL");
          if (asks && learnedBy === "reading" && !isLearned) await learn();
          const result = await session.query(query);
          isAsked ||= asks;
          return result;
        },
        transaction: async (run: Parameters<PostgresqlRuntime["transaction"]>[0]) => {
          if (learnedBy === "page" && isAsked && !isLearned) await learn();
          return await session.transaction(run);
        },
      } as unknown as PostgresqlRuntime;
      const at = (from + 10) * second;
      const listed = [["a", later], ["b", earlier]].map(([processInstanceId, mark]) => ({ processInstanceId: processInstanceId!, mark: mark!, listedAtEpochMs: at }));
      assert.equal(await recordLook(over, (from + 2) * second, { beganAtEpochMs: at, endedAtEpochMs: at, restsUntilEpochMs: at, listed }), true);
      assert.deepEqual([learnedBy, isLearned, await lateSince()], [learnedBy, true, from + 5]);
      assert.equal(await look(from + 20, { a: later, b: later }, { after: at }), true);
      assert.equal(await lateSince(), null);
    }
  },

  "a lacking step that was noted for a look which nobody stored to its end counts for no more than ten minutes": async (store) => {
    const { register, look, page, read, lateSince } = driver(store);
    await register("a", "b");
    for (const id of ["a", "b"]) await read(id, 0, "run:1");
    /** Stores the first `parts` of a look that begins at `at` after the one of `after`. */
    const begin = async (at: number, after: number, a: string, parts: number) => {
      const listed = new Map([["a", a], ["b", "run:1"]].map(([id, mark]) => [id!, { processInstanceId: id!, mark: mark!, listedAtEpochMs: at * second }]));
      const stored = new PostgresqlInstanceLookRepository(store.session)
        .store(after * second, { beganAtEpochMs: at * second, endedAtEpochMs: at * second, restsUntilEpochMs: at * second, listed }, () => 0);
      for (let part = 0; part < parts; part += 1) assert.equal(await stored.next(), false);
      return stored;
    };
    /** At `from` the list lacks `later`, and pages have noted that when the Worker ends whose look asked for it. */
    const noteAndEnd = async (from: number, earlier: string, later: string) => {
      await look(from - 1, { a: earlier, b: "run:1" });
      await read("a", from, later);
      await begin(from + 1, from - 1, earlier, 2);
      await page(from + 2, { a: earlier });
      assert.equal(await lateSince(), from);
    };
    await noteAndEnd(10, "run:1", "run:2");
    await look(609, { a: "run:2", b: "run:1" });
    assert.equal(await lateSince(), 10);
    await noteAndEnd(1_010, "run:2", "run:3");
    await look(1_610, { a: "run:3", b: "run:1" });
    assert.equal(await lateSince(), null);

    await noteAndEnd(2_010, "run:3", "run:4");
    const stored = await begin(3_000, 2_009, "run:4", 3);
    await read("b", 3_001, "run:2");
    await page(3_002, { b: "run:1" });
    while (!await stored.next());
    assert.deepEqual([stored.isStored, await lateSince()], [true, 3_001], "what is noted beside an old one counts");
  },

  "an instance that starts and is read while a look is being stored is none that the list lost": async (store) => {
    const { register, dueAt, read, behindSince } = driver(store);
    await register("a", "new");
    await read("a", 0, "run:1");
    await read("new", 15, "run:1");
    const listed = [{ processInstanceId: "a", mark: "run:1", listedAtEpochMs: 10 * second }];
    // Its last page came at 12, and by now storing it has taken until 20.
    assert.equal(await recordLook(store.session, null, { beganAtEpochMs: 10 * second, endedAtEpochMs: 12 * second, restsUntilEpochMs: 20 * second, listed }, () => 8 * second), true);
    assert.deepEqual([await dueAt(16), await behindSince("new")], [[], 15]);
  },

  "a reading from under a clock that was put back is replaced by the next answer, and until then has no age": async (store) => {
    const { register, dueAt, look, read, freshAt } = driver(store);
    const now = Math.floor(Date.now() / second);
    await register("a", "b");
    for (const id of ["a", "b"]) await read(id, now + 3_600, "run:1");
    assert.deepEqual([await dueAt(now), await freshAt("a")], [["a", "b"], null]);
    await read("a", now - 5, "run:2");
    assert.deepEqual([await dueAt(now - 4), await freshAt("a")], [["b"], now - 5]);
    await look(now - 3, { a: "run:2", b: "run:1" });
    assert.deepEqual([await freshAt("a"), await freshAt("b")], [now - 3, null]);
  },

  "an instance of which the list still shows the mark from before is read again after pauses that grow, not after every look": async (store) => {
    const { register, dueAt, look, read, behindSince } = driver(store);
    await register("a");
    await read("a", 0, "run:1");
    await look(10, { a: "run:1" });
    assert.deepEqual([await dueAt(19), await behindSince("a")], [[], null], "the list shows what was read");

    await read("a", 20, "run:5");
    let next = 24;
    /** Looks every six seconds until `end`. After each look and in the second before `end` nothing is due. */
    const looksUntil = async (end: number) => {
      for (; next < end; next += 6) {
        await look(next, { a: "run:1" });
        assert.deepEqual(await dueAt(next), [], String(next));
      }
      assert.deepEqual(await dueAt(end - 1), [], String(end - 1));
      if (next > end) return;
      await look(end, { a: "run:1" });
      next += 6;
    };
    let last = 20;
    for (const pause of [5, 10, 20, 40, 80, 160, 300, 300]) {
      last += pause;
      await looksUntil(last);
      assert.deepEqual(await dueAt(last), ["a"], String(last));
      await read("a", last, "run:5");
    }
    await looksUntil(1_000);
    assert.equal(await behindSince("a"), 935, "it is as fresh as its last reading");
    await look(1_002, { a: "run:5" });
    assert.deepEqual([await dueAt(9_000), await behindSince("a")], [[], null], "the list caught up");
  },

  "an instance is read at once when the list tells something new, a smaller number too": async (store) => {
    const { register, dueAt, look, read, behindSince } = driver(store);
    await register("a", "b", "c");
    for (const id of ["a", "b", "c"]) await read(id, 0, "run:5");
    await look(10, { a: "run:5", b: "run:5", c: "run:5" });
    await look(20, { a: "run:6", b: "run:3", c: "run:5" });
    assert.deepEqual(await dueAt(22), ["a", "b"]);
    assert.deepEqual([await behindSince("a"), await behindSince("c")], [10, null], "at the look before it was as it had been read");
    await look(30, { a: "run:7", b: "run:3", c: "run:5" });
    assert.equal(await behindSince("a"), 10);

    await read("a", 32, "run:8");
    assert.deepEqual(await dueAt(33), ["b"], "the list may show it later");
    await look(40, { a: "run:9", b: "run:3", c: "run:5" });
    assert.deepEqual(await dueAt(41), ["a", "b"], "this one no pause holds back");
  },

  "what a whole look does not find is read once, and one that was read since that look is left to the next": async (store) => {
    const { register, dueAt, look, read, behindSince } = driver(store);
    await register("a", "b", "c");
    await read("a", 0, "run:1");
    await look(10, { a: "run:1" });
    assert.deepEqual(await dueAt(12), ["b", "c"], "nobody ever read them");
    await read("b", 12, "run:1");
    await read("c", 21, "run:1");
    await look(20, {});
    assert.deepEqual(await dueAt(22), ["a", "b"]);
    assert.deepEqual([await behindSince("a"), await behindSince("b"), await behindSince("c")], [10, 12, 21]);
    for (const id of ["a", "b"]) await read(id, 23, "run:1");
    await look(30, {});
    assert.deepEqual(await dueAt(25), ["c"], "for the others the list tells the same as before");
    await look(40, { a: "run:1", b: "run:1", c: "run:1" });
    assert.deepEqual(await dueAt(9_000), []);
  },

  "a page of the list from before a reading is news only where it shows what was read": async (store) => {
    const { register, dueAt, look, read, behindSince } = driver(store);
    await register("a", "b");
    for (const id of ["a", "b"]) await read(id, 0, "run:1");
    await look(10, { a: "run:1", b: "run:1" });
    await read("a", 21, "run:4");
    await read("b", 21, "run:2");
    await look(20, { a: "run:3", b: "run:2" });
    assert.deepEqual([await dueAt(22), await behindSince("a"), await behindSince("b")], [[], 21, null]);
    await look(30, { a: "run:3", b: "run:2" });
    assert.deepEqual(await dueAt(30), ["a"]);
    // A clock that was put back leaves readings of a time to come, which must not keep the news away.
    await read("b", 500, "run:7");
    await look(40, { a: "run:3", b: "run:8" });
    assert.deepEqual(await dueAt(41), ["a", "b"]);
  },

  "a page tells what is new at once and says how fresh its instances are, and only a whole look says that one is gone": async (store) => {
    const { register, dueAt, look, page, read, freshAt, behindSince, written } = driver(store);
    await register("a", "b", "c");
    for (const id of ["a", "b", "c"]) await read(id, 0, "run:1");
    await look(10, { a: "run:1", b: "run:1", c: "run:1" });
    await page(20, { a: "run:2", b: "run:1" });
    assert.deepEqual([await dueAt(20), await behindSince("a"), await freshAt("b"), await freshAt("c")], [["a"], 10, 10, 10]);
    assert.equal(await written("b"), 10, "a look is through soon mostly, so nothing is written of the instances at rest");
    await page(29, { b: "run:1" }, { beganAt: 20 });
    assert.deepEqual([await freshAt("b"), await freshAt("c")], [29, 10], "the look takes long, and another page of it failed");
    await page(46, { b: "run:1" }, { beganAt: 20 });
    assert.equal(await freshAt("b"), 29);
    await page(47, { b: "run:1" }, { beganAt: 20 });
    assert.equal(await freshAt("b"), 47);
    await page(48, { b: "run:3" }, { beganAt: 20 });
    assert.deepEqual([await dueAt(48), await behindSince("b")], [["a", "b"], 47], "it was seen unchanged at 47");
    assert.deepEqual([await dueAt(9_000), await behindSince("c")], [["a", "b"], null], "nobody knows yet whether the list still has the last one");
    await look(50, { a: "run:2", b: "run:3" });
    assert.deepEqual([await dueAt(53), await behindSince("c")], [["a", "b", "c"], 10]);
  },

  "of two recovery Workers that look at once, the older page and the older look undo nothing of the newer page": async (store) => {
    const { register, dueAt, look, page, read, freshAt, lateSince } = driver(store);
    await register("a", "b", "new");
    for (const id of ["a", "b"]) await read(id, 0, "run:1");
    await look(10, { a: "run:1", b: "run:1" });
    await page(32, { a: "run:3", b: "run:1" }, { beganAt: 31 });
    await page(30, { a: "run:2", b: "run:1" }, { beganAt: 29 });
    assert.equal(await freshAt("b"), 32);
    await read("a", 33, "run:3");
    await read("new", 34, "run:1");
    await page(35, { new: "run:1" }, { beganAt: 31 });
    await look(29, { a: "run:2", b: "run:1" }, { listedAt: 30 });
    assert.deepEqual([await dueAt(36), await freshAt("a"), await freshAt("b"), await freshAt("new"), await lateSince()], [[], 33, 32, 35, null], "a newer page showed all three");
    await look(40, { a: "run:3", b: "run:1" });
    assert.deepEqual(await dueAt(43), ["new"], "a look after it did not find that one");
  },

  "a step that one page lacks holds back all instances at once, and only a whole look ends that": async (store) => {
    const { register, look, page, read, freshAt, lateSince } = driver(store);
    await register("a", "b");
    for (const id of ["a", "b"]) await read(id, 0, "run:1");
    await page(5, { a: "run:1", b: "run:1" });
    assert.deepEqual([await freshAt("b"), await lateSince()], [5, null], "also before the first whole look");
    await look(10, { a: "run:1", b: "run:1" });
    await read("a", 20, "run:2");
    await page(28, { b: "run:1" });
    assert.equal(await freshAt("b"), 28);
    await page(30, { a: "run:1" });
    assert.deepEqual([await lateSince(), await freshAt("b")], [20, 20]);
    await page(31, { a: "run:2" });
    assert.deepEqual([await lateSince(), await freshAt("b"), await freshAt("a")], [20, 20, 20], "what the other pages lack nobody knows yet");
    await look(29, { a: "run:1", b: "run:1" });
    assert.equal(await lateSince(), null, "of the one that lacked it a newer page shows it");
    assert.deepEqual([await freshAt("a"), await freshAt("b")], [31, 29]);
    await read("a", 40, "run:3");
    await page(45, { a: "run:2" });
    await look(35, { a: "run:2", b: "run:1" });
    assert.deepEqual([await lateSince(), await freshAt("b")], [40, 35], "an older look does not know of the step that a newer page lacks");
  },

  "an instance that the list shows twice with different marks is settled by whole looks alone": async (store) => {
    const { register, dueAt, look, page, read } = driver(store);
    await register("a");
    await read("a", 0, "run:1");
    await look(10, { a: "run:1" });
    await page(20, { a: "several" });
    assert.deepEqual(await dueAt(20), ["a"]);
    await read("a", 21, "next:1");
    await page(22, { a: "run:1" });
    assert.deepEqual(await dueAt(22), [], "the next page would show the other one");
    await look(23, { a: "next:1" });
    assert.deepEqual(await dueAt(9_000), []);
  },

  "a page from under a clock that was put back tells as before": async (store) => {
    const { register, dueAt, page, read, freshAt } = driver(store);
    const now = Math.floor(Date.now() / second);
    await register("a");
    await read("a", now - 100, "run:1");
    await page(now + 3_600, { a: "run:2" });
    await page(now - 50, { a: "run:1" });
    assert.deepEqual([await dueAt(now - 49), await freshAt("a")], [[], now - 50]);
  },

  "a page from under a clock that was put back never counts once that time has come, for an instance at rest neither": async (store) => {
    const { register, look, page, read, freshAt, written } = driver(store);
    const now = Math.floor(Date.now() / second);
    await register("a", "b");
    for (const id of ["a", "b"]) await read(id, now - 100, "run:1");
    await page(now + 3_600, { a: "run:1", b: "run:1" });
    assert.deepEqual([await freshAt("a"), await written("a")], [now - 100, now + 3_600]);
    await page(now - 50, { a: "run:1" });
    assert.deepEqual([await freshAt("a"), await written("a")], [now - 50, now - 50]);
    await look(now - 49, { a: "run:1", b: "run:1" });
    assert.deepEqual([await freshAt("b"), await written("b")], [now - 49, now - 49]);
    assert.equal(await written("a"), now - 50, "the row of the look tells of the others");
  },

  "a page is an answer of the engine, too, long before its look is whole": async (store) => {
    const { register, page, read, lastAnswer } = driver(store);
    const now = Math.floor(Date.now() / second);
    await register("a");
    await read("a", now - 100, "run:1");
    assert.equal(await lastAnswer(), now - 100);
    await page(now - 5, { a: "run:1" });
    assert.equal(await lastAnswer(), now - 5);
    await page(now + 3_600, { a: "run:2" });
    assert.equal(await lastAnswer(), now - 100);
  },

  "a look that began behind another one is not stored": async (store) => {
    const { register, look, read } = driver(store);
    await register("a");
    await read("a", 5, "run:1");
    assert.equal(await look(10, { a: "run:1" }), true);
    assert.equal(await look(11, { a: "run:0" }, { after: null }), false);
    assert.equal(await look(12, { a: "run:0" }, { after: 9 * second }), false);
  },

  "a reading answers what the list showed before it, and not what a look finds meanwhile": async (store) => {
    const { register, dueAt, look, read, found } = driver(store);
    await register("a");
    await read("a", 0, "run:1");
    await look(10, { a: "run:1" });
    const before = await found("a");
    await look(20, { a: "run:3" });
    await read("a", 19, "run:2", { found: before });
    assert.deepEqual(await dueAt(21), ["a"]);
  },

  "an instance without a mark never counts as read for good": async (store) => {
    const { register, dueAt, look, read } = driver(store);
    await register("a");
    await read("a", 0, null);
    assert.deepEqual([await dueAt(4), await dueAt(5)], [[], ["a"]]);
    await look(10, { a: null });
    assert.deepEqual(await dueAt(12), ["a"]);
    await read("a", 12, null);
    assert.deepEqual([await dueAt(16), await dueAt(17)], [[], ["a"]]);
    await look(14, {});
    assert.deepEqual(await dueAt(15), ["a"], "that the list lacks it now is news");
  },

  "beside its mark an instance is read for an action, a time, an older state of Temporal and another release": async (store) => {
    const { register, dueAt, look, read } = driver(store);
    const ids = ["a", "b", "c", "d"];
    await register(...ids);
    // An event gets its number and is there in one transaction, so a reading that knows a number knows its event.
    await store.act("work", "a", 3);
    await store.act("operate", "b", 2);
    for (const id of ids) await read(id, 0, "run:1", { work: 3, operate: 3, ...(id === "c" ? { lookAgainAt: 60 } : {}) });
    await look(10, { a: "run:1", b: "run:1", c: "run:1", d: "run:1" });
    assert.deepEqual([await dueAt(59), await dueAt(60)], [[], ["c"]], "the readings know these actions");
    await store.act("work", "a", 4);
    await store.act("operate", "b", 5);
    assert.deepEqual(await dueAt(20), ["a", "b"]);
    await read("a", 20, "run:1", { work: 4, operate: 5 });
    await read("b", 20, "run:1", { work: 4, operate: 4 });
    assert.deepEqual(await dueAt(21), ["b"]);
    await read("b", 21, "run:1", { work: 4, operate: 5 });
    await store.act("work", "a", 5, "indeterminate");
    await store.act("operate", "b", 6, "indeterminate");
    assert.deepEqual(await dueAt(21), ["a", "b"], "nobody knows whether these reached the engine, and a person waits to learn it");
    await read("a", 20, "run:1", { work: 5, operate: 6 });
    await read("b", 21, "run:1", { work: 5, operate: 6 });
    assert.deepEqual(await dueAt(21), []);

    await store.putBack(21 * second);
    assert.deepEqual(await dueAt(22), ["a", "c", "d"]);
    await read("a", 22, "run:1", { work: 5, operate: 6 });
    await look(23, { a: "run:1", b: "run:1", c: "run:1", d: "run:1" });
    await store.putBack(3_600 * second);
    assert.deepEqual(await dueAt(24), ["c", "d"], "a time to come, from before the clock was put back, makes nothing due by itself");
    await look(24, { a: "run:1", b: "run:1", c: "run:1", d: "run:1" });
    assert.deepEqual(await dueAt(24), ["c", "d"]);
    await store.putBack(null);
    assert.deepEqual(await dueAt(25), ["c", "d"], "the engine has passed what was seen of it before, but these readings are of steps that may be gone");
    for (const id of ["c", "d"]) await read(id, 25, "run:1", { work: 4, operate: 5 });
    assert.deepEqual(await dueAt(26), []);
    await store.session.query({ text: "UPDATE bpmn_platform.instance_readings SET schema_epoch = schema_epoch - 1 WHERE process_instance_id = $1", values: [Buffer.from("d")] });
    assert.deepEqual(await dueAt(26), ["d"]);
  },

  "an instance of whose answer a part could not be used is read again after pauses that grow, and at once when something new is told of it": async (store) => {
    const { register, dueAt, look, read } = driver(store);
    await register("a");
    await read("a", 0, "run:1", { incomplete: true });
    await look(0.5, { a: "run:1" });
    let last = 0;
    for (const pause of [1, 2, 4, 8, 16, 32, 64, 128, 256, 300, 300, 300]) {
      if (pause > 1) assert.deepEqual(await dueAt(last + 1), [], String(last + 1));
      last += pause;
      if (pause > 1) assert.deepEqual(await dueAt(last - 1), [], String(last - 1));
      assert.deepEqual(await dueAt(last), ["a"], String(last));
      await read("a", last, "run:1", { incomplete: true });
    }
    assert.deepEqual(await dueAt(1_500), []);
    assert.deepEqual(await dueAt(1_100), ["a"], "the clock was put back by more than a pause");
    await store.act("work", "a", 1);
    assert.deepEqual(await dueAt(1_412), ["a"], "somebody acted on it");
    await read("a", 1_412, "run:1", { incomplete: true, work: 1 });
    assert.deepEqual(await dueAt(1_413), []);
    await look(1_414, { a: "run:2" });
    assert.deepEqual(await dueAt(1_415), ["a"], "it made a step");
    await read("a", 1_415, "run:2", { work: 1 });
  },

  "a question without an answer takes nothing from what was read, and an instance that was never read stays due": async (store) => {
    const { register, dueAt, look, read, freshAt, unanswered, answered } = driver(store);
    await register("a", "b");
    await read("a", 0, "run:1");
    await look(10, { a: "run:1", b: "run:1" });
    for (const id of ["a", "b"]) await unanswered(id, 12);
    assert.deepEqual([await dueAt(13), await freshAt("a"), await freshAt("b")], [["b"], 10, null]);
    await read("b", 14, "run:1");
    await answered();
    assert.equal(await freshAt("b"), 14);
  },

  "one that the list shows as unchanged is as fresh as the look, and while the engine is silent nobody is fresher than its silence": async (store) => {
    const { register, look, read, freshAt, unanswered } = driver(store);
    await register("a", "b", "c");
    for (const id of ["a", "b"]) await read(id, 0, "run:1");
    await look(10, { a: "run:1", b: "run:1", c: "run:1" });
    await look(20, { a: "run:1", b: "run:2", c: "run:1" });
    assert.deepEqual([await freshAt("a"), await freshAt("b"), await freshAt("c")], [20, 10, null]);
    await unanswered("b", 22);
    for (const at of [30, 40]) await look(at, { a: "run:1", b: "run:2", c: "run:1" });
    assert.deepEqual([await freshAt("a"), await freshAt("b")], [22, 10], "Temporal's list goes on without any Worker of the engine");
    await unanswered("a", 35);
    assert.equal(await freshAt("a"), 22, "since the first question");
  },

  "one instance that never answers makes no silence while another one was read since": async (store) => {
    const { register, look, read, freshAt, unanswered } = driver(store);
    await register("a", "b");
    await read("a", 5, "run:1");
    await look(10, { a: "run:1", b: "run:1" });
    await unanswered("b", 4);
    await look(20, { a: "run:1", b: "run:1" });
    assert.equal(await freshAt("a"), 20);
  },

  "the readings of ended instances go with a later look, which counts them": async (store) => {
    const { register, look, read, readings, deleted } = driver(store);
    await register("a", "b");
    for (const id of ["a", "b"]) await read(id, 0, "run:1");
    await look(10, { a: "run:1", b: "run:1" });
    await store.close("a");
    assert.deepEqual([await readings(), await deleted()], [["a", "b"], 0]);
    await look(20, { b: "run:1" });
    assert.deepEqual([await readings(), await deleted()], [["b"], 1]);
    await look(30, { b: "run:1" });
    assert.equal(await deleted(), 1);
  },

  "the turn through all instances asks the longest unread, each after half a minute at the earliest, and at once where nothing else tells how things are": async (store) => {
    const { register, look, read, unanswered, answered, unreadAt } = driver(store);
    await register("a", "b", "c");
    await read("a", 10, "run:1");
    await read("b", 0, "run:1");
    await read("c", 20, "run:1");
    const listed = { a: "run:1", b: "run:1", c: "run:1" };
    await look(25, listed);
    assert.deepEqual([await unreadAt(29), await unreadAt(30)], [null, "b"]);
    await read("b", 30, "run:1");
    assert.deepEqual([await unreadAt(39), await unreadAt(40)], [null, "a"]);
    await store.putOff("a", 60_000);
    assert.deepEqual([await unreadAt(49), await unreadAt(50)], [null, "c"], "one whose question waits is passed over");
    await store.putOff("a", -1);
    assert.equal(await unreadAt(50), "a", "and has its turn once that is over");
    await store.putOff("a", 3_600_000);
    assert.equal(await unreadAt(50), "a", "or where the clock was put back since, as no pause is that long");
    await store.close("a");
    await look(45, listed);

    await unanswered("c", 46);
    assert.equal(await unreadAt(47), "c", "the engine is silent");
    await answered();
    assert.equal(await unreadAt(47), null);
    await read("c", 73, "run:1");
    await read("b", 72, "run:1");
    assert.deepEqual([await unreadAt(74), await unreadAt(75)], [null, "b"], "the look is late");
  },

  "all recovery Workers together take as many turns as the pace allows, and no more at once after a rest": async (store) => {
    const { look, turnsAt, dueLook } = driver(store);
    assert.deepEqual([await turnsAt(9), await turnsAt(9), await turnsAt(9.25)], [4, 0, 1], "also while Temporal has never given its list");
    assert.equal(await dueLook(), true, "the turns make no look");
    await look(10, {});
    assert.deepEqual([await turnsAt(20), await turnsAt(20)], [4, 0]);
    assert.deepEqual([await turnsAt(20.24), await turnsAt(20.6), await turnsAt(20.74), await turnsAt(20.75)], [0, 2, 0, 1], "what is left of a pause counts for the next");
    assert.deepEqual([await turnsAt(100), await turnsAt(100.2)], [4, 0]);
    assert.deepEqual([await turnsAt(101, 2_000), await turnsAt(102, 2_000)], [0, 1]);
    assert.equal(await turnsAt(50), 4, "the clock was put back");
  },
};
