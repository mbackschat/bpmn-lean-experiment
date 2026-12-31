/** Which instances are read after which looks at the engine's list, for the statements over SQLite and over the real database. */
import assert from "node:assert/strict";

import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { foundInstance, recordLook, recordReading } from "@bpmn-lean/platform-recovery-runtime";

export type InstanceReadingsStore = Readonly<{
  session: Pick<PostgresqlSession, "query">;
  /** Makes an open registration of the instance. */
  register: (processInstanceId: string) => Promise<void>;
  /** The instances to be read at `nowEpochMs`, in order. */
  due: (nowEpochMs: number) => Promise<readonly string[]>;
  /** The engine committed an action for the instance, of which `ordinal` is the audit event. */
  act: (source: "work" | "operate", processInstanceId: string, ordinal: number) => Promise<void>;
  /** Since when Temporal shows an older state, `null` while it does not. */
  putBack: (sinceEpochMs: number | null) => Promise<void>;
}>;

type Reading = Readonly<{ lookAgainAt?: number; work?: number; operate?: number; /** What the reading found before it asked the engine. */ found?: Awaited<ReturnType<typeof foundInstance>> }>;

const second = 1_000;

function driver({ session, register, due }: InstanceReadingsStore) {
  let began: number | null = null;
  const found = async (processInstanceId: string) => await foundInstance(session, processInstanceId);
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
    read: async (processInstanceId: string, at: number, mark: string | null, { lookAgainAt, work = 0, operate = 0, found: before }: Reading = {}) => {
      await recordReading(session, {
        processInstanceId, readAtEpochMs: at * second, mark, listedMark: (before ?? await found(processInstanceId)).listedMark,
        lookAgainAtEpochMs: lookAgainAt === undefined ? null : lookAgainAt * second, actionHeads: { work, operate },
      });
    },
    /** Since when the stored reading is behind, in seconds. */
    behindSince: async (processInstanceId: string) => {
      const { behindSinceEpochMs } = await found(processInstanceId);
      return behindSinceEpochMs === null ? null : behindSinceEpochMs / second;
    },
  };
}

export const instanceReadingsContract: Readonly<Record<string, (store: InstanceReadingsStore) => Promise<void>>> = {
  "an instance of which the list still shows the mark from before is read again after pauses that grow, not after every look": async (store) => {
    const { register, dueAt, look, read, behindSince } = driver(store);
    await register("a");
    await read("a", 0, "run:1");
    await look(10, { a: "run:1" });
    assert.deepEqual([await dueAt(19), await behindSince("a")], [[], null], "the list shows what was read");

    await read("a", 20, "run:5");
    const pauses: number[] = [];
    for (let at = 21, last = 20; at <= 1_000; at += 1) {
      if (at % 6 === 0) await look(at, { a: "run:1" });
      if ((await dueAt(at)).length === 0) continue;
      await read("a", at, "run:5");
      pauses.push(at - last);
      last = at;
    }
    assert.deepEqual(pauses, [5, 10, 20, 40, 80, 160, 300, 300]);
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

  "a look that began behind another one is not stored, nor is a reading older than the stored one": async (store) => {
    const { register, dueAt, look, read } = driver(store);
    await register("a");
    await read("a", 5, "run:1");
    assert.equal(await look(10, { a: "run:1" }), true);
    assert.equal(await look(11, { a: "run:0" }, { after: null }), false);
    assert.equal(await look(12, { a: "run:0" }, { after: 9 * second }), false);
    await read("a", 4, "run:0");
    assert.deepEqual(await dueAt(13), []);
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
  },

  "beside its mark an instance is read for an action, a time, an older state of Temporal and another release": async (store) => {
    const { register, dueAt, look, read } = driver(store);
    const ids = ["a", "b", "c", "d"];
    await register(...ids);
    for (const id of ids) await read(id, 0, "run:1", { work: 3, operate: 3, ...(id === "c" ? { lookAgainAt: 60 } : {}) });
    await look(10, { a: "run:1", b: "run:1", c: "run:1", d: "run:1" });
    await store.act("work", "a", 3);
    await store.act("operate", "b", 2);
    assert.deepEqual([await dueAt(59), await dueAt(60)], [[], ["c"]], "the readings know these actions");
    await store.act("work", "a", 4);
    await store.act("operate", "b", 5);
    assert.deepEqual(await dueAt(20), ["a", "b"]);
    await read("a", 20, "run:1", { work: 4, operate: 5 });
    await read("b", 20, "run:1", { work: 4, operate: 4 });
    assert.deepEqual(await dueAt(21), ["b"]);
    await read("b", 21, "run:1", { work: 4, operate: 5 });

    await store.putBack(21 * second);
    assert.deepEqual(await dueAt(22), ["a", "c", "d"]);
    await store.putBack(null);
    assert.deepEqual(await dueAt(22), []);
    await store.session.query({ text: "UPDATE bpmn_platform.instance_readings SET schema_epoch = schema_epoch - 1 WHERE process_instance_id = $1", values: [Buffer.from("d")] });
    assert.deepEqual(await dueAt(22), ["d"]);
  },
};
