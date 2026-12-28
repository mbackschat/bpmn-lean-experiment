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

/** A list of `ids` under a ceiling of `limit`, with what each read asked and reported. */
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
          : { open: null, ...read.failure, ...read.exceededLimit === undefined ? {} : { exceededLimit: read.exceededLimit } },
        asked: asked.splice(0),
      };
    },
  };
}

const status = (value: Exclude<Answer["status"], "unreadable">): Answer => ({ status: value });
const damage = (id: string): Answer => ({ status: "unreadable", cause: `damage of ${id}` });

test("a list within its ceiling asks each instance once and leaves out what has ended", async () => {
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

test("a list for which the engine answered nothing is not complete, and names the first failure", async () => {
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

test("a list above its ceiling stops looking for ends as soon as enough instances have ended", async () => {
  assert.deepEqual(await list(["a", "b", "c", "d"], 3, (id) => status(id === "b" ? "closed" : "open")).read(),
    { open: ["a", "c", "d"], unread: [], asked: ["a", "b", "a", "c", "d"] });
});

test("above the ceiling each read asks at most as many as the ceiling and goes on where the last one stopped", async () => {
  const { read } = list(["a", "b", "c", "d", "e"], 2, (id) => status(id === "b" ? "unknown" : "open"));
  for (const asked of [["a", "b"], ["c", "d"], ["e", "a"], ["b", "c"]]) assert.deepEqual(await read(), { open: null, exceededLimit: 2, asked });
});

test("above the ceiling an instance that does not answer ends the questions of one read and holds up no later one", async () => {
  const { read } = list(["a", "b", "c"], 2, async (id) => id === "a" ? await silent : status(id === "c" ? "closed" : "open"));
  let first: unknown;
  void read().then((value) => { first = value; });
  await pass(silenceLimitMs);
  assert.deepEqual(first, { open: null, asked: ["a"] });
  let second: unknown;
  void read().then((value) => { second = value; });
  await pass(silenceLimitMs);
  assert.deepEqual(second, { open: ["b"], unread: [["a", "unanswered"]], asked: ["b", "c", "a", "b"] });
});

test("a list that stays above its ceiling names the first answer nobody could read, and asks on behind it", async () => {
  const { read } = list(["a", "b", "c", "d", "e"], 3, (id) => id === "a" || id === "b" ? damage(id) : status(id === "d" ? "unavailable" : "open"));
  assert.deepEqual(await read(), { open: null, registration: "a", cause: "damage of a", exceededLimit: 3, asked: ["a", "b", "c"] });
  assert.deepEqual(await read(), { open: null, exceededLimit: 3, asked: ["d"] });
  assert.deepEqual(await read(), { open: null, registration: "a", cause: "damage of a", exceededLimit: 3, asked: ["e", "a", "b"] });
});

test("above the ceiling a read nobody answered does not name the limit, because it cannot know how many have ended", async () => {
  for (const nobody of ["unavailable", "unknown"] as const) {
    assert.deepEqual(await list(["a", "b"], 1, () => status(nobody)).read(), { open: null, asked: ["a"] });
  }
});

test("one silent instance among many leaves the limit told in every read, and a silent engine takes it back with the second", async () => {
  const ids = Array.from({ length: 101 }, (_, index) => `host-${String(index).padStart(3, "0")}`);
  let silentEngine = false;
  const { read } = list(ids, 100, (id) => status(silentEngine || id === "host-050" ? "unavailable" : "open"));
  const limits = async (reads: number) => {
    const told: unknown[] = [];
    for (let turn = 0; turn < reads; turn += 1) told.push((await read() as Readonly<{ exceededLimit?: number }>).exceededLimit);
    return told;
  };
  assert.deepEqual(await limits(6), [100, 100, 100, 100, 100, 100]);
  silentEngine = true;
  assert.deepEqual(await limits(3), [100, undefined, undefined]);
});

test("a start that brings a list above its ceiling is told as the limit though the first instance asked is silent", async () => {
  const ids = ["a", "b"];
  const { read } = list(ids, 2, (id) => status(id === "a" ? "unavailable" : "open"));
  assert.deepEqual(await read(), { open: ["b"], unread: [["a", "unanswered"]], asked: ["a", "b"] });
  ids.push("c");
  assert.deepEqual(await read(), { open: null, exceededLimit: 2, asked: ["a"] });
});

test("above the ceiling a question that fails ends the questions of one read, which names the failure", async () => {
  const damaged = new TypeError("damaged");
  assert.deepEqual(await list(["a", "b"], 1, async () => await Promise.reject(damaged)).read(), { open: null, registration: "a", cause: damaged, asked: ["a"] });
});
