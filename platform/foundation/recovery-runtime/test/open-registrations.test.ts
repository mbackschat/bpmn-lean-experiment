import assert from "node:assert/strict";
import { test } from "node:test";

import { OpenRegistrations } from "@bpmn-lean/platform-recovery-runtime";

type Status = "open" | "closed" | "unknown" | "unavailable" | "unreadable";

/** A list of `ids` under a ceiling of `limit`, with what each read asked. */
function list(ids: readonly string[], limit: number, status: (id: string) => Status) {
  const closed = new Set<string>();
  const asked: string[] = [];
  const registrations = new OpenRegistrations<string>({
    limit,
    list: async (count, after) => ids.filter((id) => !closed.has(id) && (after === undefined || id > after)).slice(0, count),
    observe: async (id) => {
      asked.push(id);
      return status(id) === "unreadable" ? { status: "unreadable", cause: `damage of ${id}` } : { status: status(id) };
    },
    recordClosed: async (id) => { closed.add(id); },
  });
  return {
    read: async () => {
      const read = await registrations.read();
      return { ...read.complete ? { open: read.registrations } : { open: null, ...read.unread }, asked: asked.splice(0) };
    },
  };
}

test("a list within its ceiling is final without a question", async () => {
  assert.deepEqual(await list(["a", "b"], 2, () => "closed").read(), { open: ["a", "b"], asked: [] });
});

test("a list above its ceiling stops asking as soon as enough instances have ended", async () => {
  assert.deepEqual(await list(["a", "b", "c", "d"], 3, (id) => id === "b" ? "closed" : "open").read(), { open: ["a", "c", "d"], asked: ["a", "b"] });
});

test("each read asks at most as many as the ceiling and goes on where the last one stopped", async () => {
  const { read } = list(["a", "b", "c", "d", "e"], 2, (id) => id === "b" ? "unknown" : "open");
  for (const asked of [["a", "b"], ["c", "d"], ["e", "a"], ["b", "c"]]) assert.deepEqual(await read(), { open: null, asked });
});

test("an instance that does not answer ends the questions of one read and holds up no later one", async () => {
  const { read } = list(["a", "b", "c"], 2, (id) => id === "a" ? "unavailable" : id === "c" ? "closed" : "open");
  assert.deepEqual(await read(), { open: null, asked: ["a"] });
  assert.deepEqual(await read(), { open: ["a", "b"], asked: ["b", "c"] });
});

test("a list that stays above its ceiling names the first answer nobody could read, and asks on behind it", async () => {
  const { read } = list(["a", "b", "c", "d", "e"], 3, (id) => id === "a" || id === "b" ? "unreadable" : id === "d" ? "unavailable" : "open");
  assert.deepEqual(await read(), { open: null, registration: "a", cause: "damage of a", asked: ["a", "b", "c"] });
  assert.deepEqual(await read(), { open: null, asked: ["d"] });
  assert.deepEqual(await read(), { open: null, registration: "a", cause: "damage of a", asked: ["e", "a", "b"] });
});

test("an end that brings the list within its ceiling leaves an unread answer to the complete list", async () => {
  assert.deepEqual(await list(["a", "b", "c"], 2, (id) => id === "a" ? "unreadable" : "closed").read(), { open: ["a", "c"], asked: ["a", "b"] });
});

test("a question that fails ends the questions of one read, which names the failure", async () => {
  const damaged = new TypeError("damaged");
  const registrations = new OpenRegistrations<string>({
    limit: 1,
    list: async (count, after) => ["a", "b"].filter((id) => after === undefined || id > after).slice(0, count),
    observe: async () => { throw damaged; },
    recordClosed: async () => assert.fail("nothing ended"),
  });
  assert.deepEqual(await registrations.read(), { complete: false, unread: { registration: "a", cause: damaged } });
});
