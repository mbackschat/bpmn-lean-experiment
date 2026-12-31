import assert from "node:assert/strict";
import { test } from "node:test";

import { InstanceLookService, severalMarks } from "@bpmn-lean/platform-recovery-runtime";
import type { InstanceLookOptions, InstanceLookRepository, WholeLook } from "@bpmn-lean/platform-recovery-runtime";

/** A store and a list, each page of which takes `pageMs`; the store's clock moves only with the pages. */
function platform({ everyMs = 5_000, pageMs = 100 } = {}) {
  const at = {
    now: 1_000_000, began: null as number | null, pages: [["a"], ["b"], ["c"]] as (readonly string[])[], mark: "run:1" as string | null, asked: [] as (string | null)[],
    looks: [] as WholeLook[], slow: 0, refuses: (_asked: number): boolean => false, meanwhile: async (): Promise<void> => {},
  };
  const repository: InstanceLookRepository = {
    read: async () => ({ beganAtEpochMs: at.began, nowEpochMs: at.now }),
    write: async (after, look) => {
      if (after !== at.began) return false;
      at.began = look.beganAtEpochMs;
      at.looks.push(look);
      return true;
    },
  };
  const listRunning: InstanceLookOptions["listRunning"] = async (page) => {
    at.asked.push(page);
    const asked = at.asked.length;
    const number = Number(page ?? 0);
    const instances = at.pages[number]!.map((processInstanceId) => ({ processInstanceId, mark: at.mark }));
    at.now += pageMs;
    await at.meanwhile();
    if (at.refuses(asked)) throw new Error("System Persistence Max QPS Reached.");
    return { instances, next: number + 1 < at.pages.length ? String(number + 1) : null };
  };
  const service = () => new InstanceLookService({ repository, listRunning, everyMs, monotonicMs: () => at.now, reportSlowLook: () => { at.slow += 1; } });
  return { at, service };
}

const inTime = () => Date.now() + 10_000;

test("a look reads the whole list, tells when each page was asked for, and rests four times as long as it took, but not less than the setting", async () => {
  const { at, service } = platform();
  assert.equal(await service().step(inTime()), null);
  assert.deepEqual(at.asked, [null, "1", "2"]);
  const listed = [["a", 1_000_000], ["b", 1_000_100], ["c", 1_000_200]].map(([processInstanceId, listedAtEpochMs]) => ({ processInstanceId, mark: "run:1", listedAtEpochMs }));
  assert.deepEqual(at.looks, [{ beganAtEpochMs: 1_000_000, endedAtEpochMs: 1_000_300, restsUntilEpochMs: 1_005_300, listed }]);

  const slow = platform({ pageMs: 2_000 });
  await slow.service().step(inTime());
  assert.equal(slow.at.looks[0]!.restsUntilEpochMs - slow.at.looks[0]!.endedAtEpochMs, 24_000);
});

test("a look whose pages take more than a sixth of the permitted age is told each time, since the next one is stored only after it", async () => {
  const { at, service } = platform({ pageMs: 1_666 });
  await service().step(inTime());
  const [look] = at.looks;
  assert.ok(look!.restsUntilEpochMs + (look!.endedAtEpochMs - look!.beganAtEpochMs) - look!.beganAtEpochMs < 30_000, "the age of an instance at rest just before the next look is stored");
  assert.equal(at.slow, 0);
  const slow = platform({ pageMs: 1_667 });
  await slow.service().step(inTime());
  assert.equal(slow.at.slow, 1);
});

test("an instance that the list shows twice with different marks has none that counts, whichever page is the later one", async () => {
  const { at, service } = platform();
  at.pages = [["a", "b"], ["b"]];
  at.meanwhile = async () => { at.mark = "run:2"; };
  await service().step(inTime());
  assert.deepEqual(at.looks[0]!.listed.map(({ processInstanceId, mark }) => [processInstanceId, mark]), [["a", "run:1"], ["b", severalMarks]]);
});

test("a look goes on in the next attempt, and the time between the two adds nothing to its rest", async () => {
  const { at, service } = platform({ pageMs: 1_000 });
  const looks = service();
  // Each attempt has time for one page.
  at.meanwhile = async () => { await new Promise((resolve) => { setTimeout(resolve, 60); }); };
  for (const _page of at.pages) {
    assert.equal(await looks.step(Date.now() + 100), null);
    at.now += 60_000;
  }
  assert.deepEqual(at.asked, [null, "1", "2"]);
  const [look] = at.looks;
  assert.deepEqual([look!.endedAtEpochMs - look!.beganAtEpochMs, look!.restsUntilEpochMs - look!.endedAtEpochMs], [123_000, 12_000]);
});

test("a refused page is told and asked for again, and one that stays away ends the look", async () => {
  const { at, service } = platform();
  const looks = service();
  at.refuses = (asked) => asked === 2;
  assert.match(String((await looks.step(inTime()))?.error), /Max QPS/u);
  assert.equal(await looks.step(inTime()), null);
  assert.deepEqual([at.asked, at.looks.length], [[null, "1", "1", "2"], 1]);

  at.asked = [];
  at.refuses = (asked) => asked >= 2 && asked !== 7;
  for (let attempt = 0; attempt < 6; attempt += 1) await looks.step(inTime());
  assert.deepEqual(at.asked, [null, "1", "1", "1", "1", "1", null, "1"]);
  assert.equal(at.looks.length, 1, "what was not seen whole says nothing");
});

test("a look during which another Worker stored one begins anew, and of two at once one is stored", async () => {
  const { at, service } = platform();
  const [first, second] = [service(), service()];
  at.refuses = (asked) => asked === 2;
  await first.step(inTime());
  await second.step(inTime());
  assert.equal(at.looks.length, 1);
  at.asked = [];
  at.refuses = () => false;
  await first.step(inTime());
  assert.deepEqual([at.asked, at.looks.length], [[null, "1", "2"], 2]);

  at.meanwhile = async () => {
    at.meanwhile = async () => {};
    await second.step(inTime());
  };
  await first.step(inTime());
  assert.equal(at.looks.length, 3);
});

test("the answer to an attempt that ran out changes nothing once the next one has the page", async () => {
  const { at, service } = platform();
  const looks = service();
  const late = Promise.withResolvers<void>();
  at.meanwhile = async () => {
    at.meanwhile = async () => {};
    await late.promise;
  };
  const ranOut = looks.step(inTime());
  await new Promise((resolve) => { setTimeout(resolve, 5); });
  await looks.step(inTime());
  assert.equal(at.looks.length, 1);
  late.resolve();
  assert.equal(await ranOut, null);
  assert.deepEqual([at.asked, at.looks.length], [[null, null, "1", "2"], 1]);
});
