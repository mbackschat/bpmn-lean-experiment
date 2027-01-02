import assert from "node:assert/strict";
import { afterEach, beforeEach, mock, test } from "node:test";
import { setImmediate as turn } from "node:timers/promises";

import { OpenRegistrations, silenceLimitMs } from "@bpmn-lean/platform-recovery-runtime";

type Answer = Readonly<{ status: "open" | "closed" | "unknown" | "unavailable" }> | Readonly<{ status: "unreadable"; cause: unknown }>;
const silent = new Promise<never>(() => undefined);

beforeEach(() => { mock.timers.enable({ apis: ["setTimeout", "Date"], now: 1_000_000 }); });
afterEach(() => { mock.timers.reset(); });

/** Lets time pass in small steps, so that what an answer sets off happens at its own time. */
async function pass(milliseconds: number): Promise<void> {
  for (let passed = 0; passed < milliseconds; passed += 100) {
    await turn();
    mock.timers.tick(100);
  }
  await turn();
}

const after = async (milliseconds: number, answer: Answer): Promise<Answer> =>
  await new Promise((resolve) => { setTimeout(() => { resolve(answer); }, milliseconds); });

/** A list of `ids` of which each read asks at most `limit`, with what it asked and reported. */
function list(ids: readonly string[], limit: number, answer: (id: string) => Answer | Promise<Answer>) {
  const closed = new Set<string>();
  const asked: string[] = [];
  const reported: unknown[] = [];
  const recorded: unknown[] = [];
  const registrations = new OpenRegistrations<string, Answer>({
    limit,
    key: (id) => id,
    list: async (count, behind) => ids.filter((id) => !closed.has(id) && (behind === undefined || id > behind)).slice(0, count),
    observe: async (id) => {
      asked.push(id);
      return await answer(id);
    },
    record: async (id, observation) => {
      recorded.push([id, observation]);
      if (observation === "closed") closed.add(id);
    },
    reportFailure: (id, cause) => { reported.push([id, cause]); },
  });
  return {
    registrations,
    reported,
    recorded,
    read: async () => {
      const read = await registrations.read();
      return {
        ...read.complete
          ? { open: read.readings.map(({ registration }) => registration), unread: read.unread.map(({ registration, cause }) => [registration, cause]) }
          : { open: null, ...read.failure },
        asked: asked.splice(0),
      };
    },
  };
}

const status = (value: Exclude<Answer["status"], "unreadable">): Answer => ({ status: value });
const damage = (id: string): Answer => ({ status: "unreadable", cause: `damage of ${id}` });

test("a list that asks everybody asks each instance once and leaves out what has ended", async () => {
  assert.deepEqual(await list([], 2, () => assert.fail("nobody to ask")).read(), { open: [], unread: [], asked: [] });
  assert.deepEqual(await list(["a", "b"], 2, (id) => status(id === "a" ? "closed" : "open")).read(), { open: ["b"], unread: [], asked: ["a", "b"] });
});

test("an instance that cannot be read is told as unread beside the others", async () => {
  const answers = { a: status("open"), b: status("unknown"), c: status("unavailable"), d: damage("d"), e: status("closed") };
  const { read, recorded } = list(["a", "b", "c", "d", "e"], 9, (id) => answers[id as "a"]);
  assert.deepEqual(await read(), {
    open: ["a"], unread: [["b", "unknown"], ["c", "unanswered"], ["d", "unreadable"]], asked: ["a", "b", "c", "d", "e"],
  });
  assert.deepEqual(recorded, [["a", "active"], ["b", "indeterminate"], ["c", "indeterminate"], ["d", "indeterminate"], ["e", "closed"]]);
});

test("a list for which the engine answered nothing is not there while nothing was ever read, and names the first failure", async () => {
  const failure = new TypeError("failed");
  assert.deepEqual(await list(["a", "b"], 2, (id) => status(id === "a" ? "unavailable" : "unknown")).read(), { open: null, asked: ["a", "b"] });
  assert.deepEqual(await list(["a", "b"], 2, async (id) => id === "a" ? status("unknown") : await Promise.reject(failure)).read(),
    { open: null, registration: "b", cause: failure, asked: ["a", "b"] });
  // An unreadable answer is an answer, and so is an end.
  assert.deepEqual(await list(["a"], 2, damage).read(), { open: [], unread: [["a", "unreadable"]], asked: ["a"] });
  assert.deepEqual(await list(["a", "b"], 2, (id) => status(id === "a" ? "closed" : "unavailable")).read(), { open: [], unread: [["b", "unanswered"]], asked: ["a", "b"] });
});

test("silent instances cost a list one wait together, and nothing before it is over", async () => {
  let read: unknown;
  void list(["a", "b", "c"], 9, async (id) => id === "b" ? status("open") : await silent).read().then((value) => { read = value; });
  await pass(silenceLimitMs - 100);
  assert.equal(read, undefined);
  await pass(100);
  assert.deepEqual(read, { open: ["b"], unread: [["a", "unanswered"], ["c", "unanswered"]], asked: ["a", "b", "c"] });
});

test("a slow engine that goes on answering is waited for, however long the whole list takes", async () => {
  const ids = ["a", "b", "c", "d"];
  let read: unknown;
  void list(ids, 9, async (id) => await after((ids.indexOf(id) + 1) * (silenceLimitMs - 1_000), status("open"))).read().then((value) => { read = value; });
  await pass(ids.length * (silenceLimitMs - 1_000));
  assert.deepEqual(read, { open: ids, unread: [], asked: ids });
});

test("what an instance answers after the wait changes nothing, not even by failing", async () => {
  let read: unknown;
  void list(["a", "b", "c"], 9, async (id) => {
    if (id === "a") return status("open");
    await after(silenceLimitMs + 1_000, status("open"));
    return id === "b" ? status("open") : await Promise.reject(new Error("late"));
  }).read().then((value) => { read = value; });
  await pass(silenceLimitMs);
  const expected = { open: ["a"], unread: [["b", "unanswered"], ["c", "unanswered"]], asked: ["a", "b", "c"] };
  assert.deepEqual(read, expected);
  await pass(2_000);
  assert.deepEqual(read, expected);
});

test("an unread instance keeps the time and the told cause of its first failure until it is read again", async () => {
  let answer: Answer = damage("b");
  const { registrations, reported } = list(["a", "b"], 9, (id) => id === "a" ? status("open") : answer);
  const unread = async () => {
    mock.timers.tick(1_000);
    const read = await registrations.read();
    return read.complete ? read.unread.map(({ cause, sinceEpochMs }) => [cause, sinceEpochMs]) : assert.fail("not complete");
  };
  assert.deepEqual(await unread(), [["unreadable", 1_001_000]]);
  assert.deepEqual(await unread(), [["unreadable", 1_001_000]]);
  answer = status("unavailable");
  assert.deepEqual(await unread(), [["unreadable", 1_001_000]]);
  answer = status("unknown");
  assert.deepEqual(await unread(), [["unknown", 1_001_000]]);
  assert.deepEqual(reported, [["b", "damage of b"]], "one damage is reported once, not with every read");
  answer = status("open");
  assert.deepEqual(await unread(), []);
  answer = damage("b");
  assert.deepEqual(await unread(), [["unreadable", 1_006_000]]);
  assert.equal(reported.length, 2);
});

test("with more instances than one read asks, each has its turn, and the last readings of the others stay", async () => {
  const { read } = list(["a", "b", "c", "d", "e"], 2, () => status("open"));
  assert.deepEqual(await read(), { open: ["a", "b"], unread: [["c", "notReadYet"], ["d", "notReadYet"], ["e", "notReadYet"]], asked: ["a", "b"] });
  assert.deepEqual(await read(), { open: ["a", "b", "c", "d"], unread: [["e", "notReadYet"]], asked: ["c", "d"] });
  // Never asked goes before asked long ago.
  assert.deepEqual(await read(), { open: ["a", "b", "c", "d", "e"], unread: [], asked: ["e", "a"] });
  assert.deepEqual(await read(), { open: ["a", "b", "c", "d", "e"], unread: [], asked: ["b", "c"] });
});

test("a start among many instances is asked with the next read", async () => {
  const ids = ["a", "b", "c"];
  const { read } = list(ids, 1, () => status("open"));
  for (const id of ids) assert.deepEqual((await read()).asked, [id]);
  ids.push("d");
  assert.deepEqual(await read(), { open: ["a", "b", "c", "d"], unread: [], asked: ["d"] });
});

test("each reading tells its own time", async () => {
  const { registrations } = list(["a", "b"], 1, () => status("open"));
  const times = async () => {
    mock.timers.tick(1_000);
    const read = await registrations.read();
    return read.complete ? read.readings.map(({ registration, readEpochMs }) => [registration, readEpochMs]) : assert.fail("not complete");
  };
  assert.deepEqual(await times(), [["a", 1_001_000]]);
  assert.deepEqual(await times(), [["a", 1_001_000], ["b", 1_002_000]]);
  assert.deepEqual(await times(), [["a", 1_003_000], ["b", 1_002_000]]);
});

test("an instance that ended leaves the list with its last reading, and one that falls silent beside others is told as such", async () => {
  const answers = new Map([["a", status("open")], ["b", status("open")], ["c", status("open")]]);
  const { read } = list([...answers.keys()], 9, (id) => answers.get(id)!);
  assert.deepEqual((await read()).open, ["a", "b", "c"]);
  answers.set("a", status("closed")).set("b", status("unavailable"));
  assert.deepEqual(await read(), { open: ["c"], unread: [["b", "unanswered"]], asked: ["a", "b", "c"] });
});

test("an engine that answers for nobody leaves the last readings as they are, with their times", async () => {
  let isSilent = false;
  const { read, registrations } = list(["a", "b"], 9, () => status(isSilent ? "unavailable" : "open"));
  await read();
  isSilent = true;
  mock.timers.tick(60_000);
  assert.deepEqual(await read(), { open: ["a", "b"], unread: [], asked: ["a", "b"] });
  const later = await registrations.read();
  assert.ok(later.complete);
  assert.deepEqual(later.readings.map(({ readEpochMs }) => readEpochMs), [1_000_000, 1_000_000]);
  isSilent = false;
  mock.timers.tick(1_000);
  const again = await registrations.read();
  assert.deepEqual(again.complete && again.readings.map(({ readEpochMs }) => readEpochMs), [1_061_000, 1_061_000]);
});

test("two reads at a time ask different instances and keep each other's readings", async () => {
  const { registrations, read } = list(["a", "b", "c"], 1, async (id) => { await turn(); return status(id === "a" ? "closed" : "open"); });
  await Promise.all([registrations.read(), registrations.read()]);
  const { asked, ...third } = await read();
  assert.deepEqual([asked, third], [["a", "b", "c"], { open: ["b", "c"], unread: [] }]);
});
