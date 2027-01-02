import assert from "node:assert/strict";
import { test } from "node:test";

import { EndedLookService } from "@bpmn-lean/platform-recovery-runtime";

/** A store, and a list of what ended that has `pages`. */
function platform(stored: Readonly<{ askedToEpochMs?: number; lookBeganAtEpochMs?: number }> = {}) {
  const at = {
    now: 1_000_000, askedTo: stored.askedToEpochMs ?? null, pages: [["a"], ["b"], ["c"]] as (readonly string[])[], asked: [] as (readonly [number, string | null])[],
    read: [] as string[], hasTurn: () => true, answering: async (): Promise<void> => undefined,
  };
  const service = new EndedLookService({
    repository: {
      read: async () => ({ askedToEpochMs: at.askedTo, lookBeganAtEpochMs: stored.lookBeganAtEpochMs ?? null, nowEpochMs: at.now }),
      readNow: async (ids) => { at.read.push(...ids); },
      write: async (after, askedToEpochMs) => { if (at.askedTo === after) at.askedTo = askedToEpochMs; },
    },
    listEnded: async (sinceEpochMs, page) => {
      at.asked.push([sinceEpochMs, page]);
      at.now += 100;
      await at.answering();
      const number = Number(page ?? 0);
      return { instances: at.pages[number]!.map((processInstanceId) => ({ processInstanceId })), next: number + 1 < at.pages.length ? String(number + 1) : null };
    },
    turn: async () => at.hasTurn(), isRefusal: (error) => error instanceof RangeError,
  });
  return { at, step: async () => await service.step(Date.now() + 10_000) };
}

test("every page of what ended is read for, and the next question begins half a minute before this one did, without a gap however long nobody asked", async () => {
  const { at, step } = platform({ askedToEpochMs: 600_000, lookBeganAtEpochMs: 500_000 });
  assert.equal(await step(), null);
  assert.deepEqual([at.read, at.asked, at.askedTo], [["a", "b", "c"], [[570_000, null], [570_000, "1"], [570_000, "2"]], 1_000_000]);
  at.pages = [[]];
  await step();
  assert.deepEqual([at.asked.at(-1), at.askedTo], [[970_000, null], 1_000_300]);
});

test("what a whole look has told since is not asked for again, and before the first look nothing can have ended that was read", async () => {
  for (const [stored, since] of [[{ askedToEpochMs: 500_000, lookBeganAtEpochMs: 900_000 }, 870_000], [{ lookBeganAtEpochMs: 400_000 }, 370_000], [{}, 970_000], [{ askedToEpochMs: 2_000_000 }, 970_000]] as const) {
    const { at, step } = platform(stored);
    at.pages = [[]];
    await step();
    assert.deepEqual(at.asked, [[since, null]]);
  }
});

test("a question goes on at its page while this Worker has no turn or Temporal no room, and begins anew after another failure", async () => {
  const { at, step } = platform({ askedToEpochMs: 900_000 });
  let turns = 1;
  at.hasTurn = () => turns-- > 0;
  assert.equal(await step(), null);
  assert.deepEqual([at.asked.length, at.askedTo], [1, 900_000], "nothing counts as asked before the last page");
  at.hasTurn = () => true;
  const refused = new RangeError("no room");
  at.answering = async () => { throw refused; };
  assert.deepEqual(await step(), { error: refused });
  const lost = new Error("no connection");
  at.answering = async () => { throw lost; };
  assert.deepEqual(await step(), { error: lost });
  at.answering = async () => undefined;
  assert.equal(await step(), null);
  assert.deepEqual(at.asked.map(([, page]) => page), [null, "1", "1", null, "1", "2"]);
  assert.equal(at.askedTo, 1_000_300, "the time of the question that began anew");
});
