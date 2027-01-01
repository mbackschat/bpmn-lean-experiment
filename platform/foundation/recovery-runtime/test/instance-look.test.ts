import assert from "node:assert/strict";
import { test } from "node:test";
import type { TestContext } from "node:test";

import { InstanceLookService, RequestPace, severalMarks } from "@bpmn-lean/platform-recovery-runtime";
import type { InstanceLookOptions, InstanceLookRepository, ListedPage, WholeLook } from "@bpmn-lean/platform-recovery-runtime";

/** A store and a list, each page of which takes `pageMs`; the store's clock moves only with the pages. */
function platform({ everyMs = 5_000, pageMs = 100, turnMs = 0 } = {}) {
  const at = {
    now: 1_000_000, began: null as number | null, pages: [["a"], ["b"], ["c"]] as (readonly string[])[], mark: "run:1" as string | null, asked: [] as (string | null)[], ends: [] as number[],
    looks: [] as WholeLook[], told: [] as ListedPage[], waited: [] as number[], slow: 0, limited: (_asked: number): boolean => false, refuses: (_asked: number): boolean => false, meanwhile: async (): Promise<void> => {},
    /** What happens before a page is stored. */
    writing: async (): Promise<void> => {},
    /** In how many parts a look is stored, how many of them come once it counts, what happens before each, and how many looks were to be stored. */
    parts: 1, partsAfter: 0, stores: 0, storing: async (_sinceMs: () => number): Promise<void> => {},
  };
  const repository: InstanceLookRepository = {
    read: async () => ({ beganAtEpochMs: at.began, nowEpochMs: at.now }),
    writePage: async (_after, page) => { await at.writing(); at.told.push(page); },
    store: (after, look, sinceMs) => {
      let [left, isStored] = [at.parts, false];
      at.stores += 1;
      return {
        get isStored() { return isStored; },
        next: async () => {
          await at.storing(sinceMs);
          left -= 1;
          if (left > at.partsAfter) return false;
          if (!isStored) {
            if (after !== at.began) return true;
            at.began = look.beganAtEpochMs;
            at.looks.push(look);
            isStored = true;
          }
          return left === 0;
        },
      };
    },
  };
  const listRunning: InstanceLookOptions["listRunning"] = async (page, endsEpochMs) => {
    at.asked.push(page);
    at.ends.push(endsEpochMs);
    const asked = at.asked.length;
    const number = Number(page ?? 0);
    const instances = at.pages[number]!.map((processInstanceId) => ({ processInstanceId, mark: at.mark }));
    at.now += pageMs;
    await at.meanwhile();
    if (at.limited(asked)) throw new RangeError("namespace rate limit exceeded");
    if (at.refuses(asked)) throw new Error("upstream connect error");
    return { instances, next: number + 1 < at.pages.length ? String(number + 1) : null };
  };
  const service = () => new InstanceLookService({ repository, listRunning, turn: async () => { at.now += turnMs; return true; }, everyMs, monotonicMs: () => at.now, isRefusal: (error) => error instanceof RangeError,
    delay: async (ms) => { at.waited.push(ms); at.now += ms; }, reportSlowLook: () => { at.slow += 1; } });
  return { at, service };
}

const shownBy = (look: WholeLook) => [...look.listed.values()];

const inTime = () => Date.now() + 10_000;

/** Stops the computer's clock, by which an attempt's time runs, so that only the pages take of it. */
function stoppedClock(context: TestContext): (ms: number) => void {
  context.mock.timers.enable({ apis: ["Date"], now: 1_000_000 });
  return (ms) => { context.mock.timers.tick(ms); };
}

test("a look reads the whole list, tells when each page was asked for, and rests for the setting at least", async () => {
  const { at, service } = platform();
  assert.equal(await service().step(inTime()), null);
  assert.deepEqual(at.asked, [null, "1", "2"]);
  const listed = [["a", 1_000_000], ["b", 1_000_100], ["c", 1_000_200]].map(([processInstanceId, listedAtEpochMs]) => ({ processInstanceId, mark: "run:1", listedAtEpochMs }));
  const [look, ...others] = at.looks;
  assert.deepEqual([{ ...look, listed: shownBy(look!) }, others], [{ beganAtEpochMs: 1_000_000, endedAtEpochMs: 1_000_300, restsUntilEpochMs: 1_005_300, listed }, []]);
});

test("a look rests four times as long as its pages took, but no longer than until half of the permitted age, and never shorter than they took", async () => {
  const restAfter = async (pageMs: number) => {
    const { at, service } = platform({ pageMs });
    await service().step(inTime());
    return at.looks[0]!.restsUntilEpochMs - at.looks[0]!.endedAtEpochMs;
  };
  assert.deepEqual([await restAfter(600), await restAfter(1_000), await restAfter(2_000), await restAfter(2_500), await restAfter(4_000)], [7_200, 12_000, 9_000, 7_500, 12_000]);
});

test("a look so slow that a page comes only after more than the permitted age again is told each time", async () => {
  // The page that comes last is there again after the look, the pause of the same length and a page of the next look.
  const { at, service } = platform({ pageMs: 4_285 });
  await service().step(inTime());
  const [look] = at.looks;
  assert.equal(look!.restsUntilEpochMs - look!.beganAtEpochMs + 4_285, 29_995);
  assert.equal(at.slow, 0);
  const slow = platform({ pageMs: 4_286 });
  await slow.service().step(inTime());
  assert.equal(slow.at.slow, 1);
});

test("an instance that the list shows twice with different marks has none that counts, whichever page is the later one", async () => {
  const { at, service } = platform();
  at.pages = [["a", "b"], ["b"]];
  at.meanwhile = async () => { at.mark = "run:2"; };
  await service().step(inTime());
  assert.deepEqual(shownBy(at.looks[0]!).map(({ processInstanceId, mark }) => [processInstanceId, mark]), [["a", "run:1"], ["b", severalMarks]]);
});

test("a look goes on in the next attempt, and the time between the two adds nothing to its rest", async (context) => {
  const goOn = stoppedClock(context);
  const { at, service } = platform({ pageMs: 6_000 });
  const looks = service();
  // Each attempt has time for one page, and the one after them for storing the look.
  at.meanwhile = async () => { goOn(60); };
  for (const _attempt of [...at.pages, null]) {
    assert.equal(await looks.step(Date.now() + 100), null);
    at.now += 60_000;
  }
  assert.deepEqual(at.asked, [null, "1", "2"]);
  const [look] = at.looks;
  assert.deepEqual([look!.endedAtEpochMs - look!.beganAtEpochMs, look!.restsUntilEpochMs - look!.endedAtEpochMs], [138_000, 18_000]);
});

test("a refused page is told and asked for again, and one that stays away ends the look", async () => {
  const { at, service } = platform();
  const looks = service();
  at.refuses = (asked) => asked === 2;
  assert.match(String((await looks.step(inTime()))?.error), /upstream/u);
  assert.equal(await looks.step(inTime()), null);
  assert.deepEqual([at.asked, at.looks.length], [[null, "1", "1", "2"], 1]);

  at.asked = [];
  at.refuses = (asked) => asked >= 2 && asked !== 7;
  for (let attempt = 0; attempt < 6; attempt += 1) await looks.step(inTime());
  assert.deepEqual(at.asked, [null, "1", "1", "1", "1", "1", null, "1"]);
  assert.equal(at.looks.length, 1, "what was not seen whole says nothing");
});

test("each page is stored as soon as it is there, the last one too, and then the whole look", async () => {
  const { at, service } = platform();
  at.refuses = (asked) => asked === 3;
  const looks = service();
  await looks.step(inTime());
  const told = () => at.told.map(({ beganAtEpochMs, endedAtEpochMs, listed }) => [beganAtEpochMs, endedAtEpochMs, listed.map(({ processInstanceId, listedAtEpochMs }) => [processInstanceId, listedAtEpochMs])]);
  const before = [[1_000_000, 1_000_100, [["a", 1_000_000]]], [1_000_000, 1_000_200, [["b", 1_000_100]]]];
  assert.deepEqual([told(), at.looks.length], [before, 0], "the third one failed");
  await looks.step(inTime());
  assert.deepEqual([told(), at.looks.length], [[...before, [1_000_000, 1_000_400, [["c", 1_000_300]]]], 1]);
});

test("no page is begun after half of the attempt's time, and one that is under way has nearly all of the rest", async (context) => {
  const goOn = stoppedClock(context);
  const { at, service } = platform();
  at.meanwhile = async () => { goOn(300); };
  const begins = Date.now();
  await service().step(begins + 2_200);
  assert.equal(at.asked.length, 3);
  for (const endsEpochMs of at.ends) assert.equal(endsEpochMs, begins + 1_200, "a second is left to store the page");

  const short = platform();
  short.at.meanwhile = async () => { goOn(60); };
  await short.service().step(Date.now() + 100);
  assert.deepEqual([short.at.asked.length, short.at.told.length], [1, 1]);
});

test("a look begins with the first page that comes, however long Temporal had no room for it", async () => {
  const { at, service } = platform({ pageMs: 1_000 });
  at.pages = [["a"]];
  at.limited = (asked) => asked <= 40;
  assert.equal(await service().step(Date.now() + 3_600_000), null);
  const [look] = at.looks;
  assert.deepEqual([look!.endedAtEpochMs - look!.beganAtEpochMs, look!.restsUntilEpochMs - look!.endedAtEpochMs, at.slow], [1_000, 5_000, 0]);
  assert.equal(shownBy(look!)[0]!.listedAtEpochMs, look!.beganAtEpochMs);
});

test("a look tells its pages also where another Worker's look came first", async () => {
  const { at, service } = platform();
  const [first, second] = [service(), service()];
  at.pages = [["a"]];
  at.meanwhile = async () => {
    at.meanwhile = async () => {};
    await second.step(inTime());
  };
  await first.step(inTime());
  assert.deepEqual([at.looks.length, at.told.length], [1, 2]);
});

test("a whole look is stored over as many attempts as it takes, and a part that fails costs no page", async (context) => {
  const goOn = stoppedClock(context);
  const { at, service } = platform();
  at.parts = 7;
  const looks = service();
  const since: number[] = [];
  at.storing = async (sinceMs) => {
    goOn(40);
    at.now += 40;
    since.push(sinceMs());
    if (since.length === 4) throw new Error("connection lost");
  };
  const causes: string[] = [];
  for (let attempt = 0; attempt < 10 && at.looks.length === 0; attempt += 1) causes.push(String((await looks.step(Date.now() + 200))?.error ?? "none"));
  assert.deepEqual([causes, at.asked, since], [["none", "Error: connection lost", "none", "none"], [null, "1", "2"], [40, 80, 120, 160, 200, 240, 280, 320]]);
});

test("a look that can never be stored gives way to the next one, whose pages tell what is new", async () => {
  const { at, service } = platform();
  const looks = service();
  at.storing = async () => { throw new Error("statement timeout"); };
  for (let attempt = 0; attempt < 5; attempt += 1) assert.match(String((await looks.step(inTime()))?.error), /timeout/u);
  assert.equal(at.told.length, 3);
  await looks.step(inTime());
  assert.equal(at.told.length, 6);
});

test("a look that another Worker's look overtook while it was being stored is dropped", async (context) => {
  const goOn = stoppedClock(context);
  const { at, service } = platform();
  at.parts = 3;
  at.storing = async () => { goOn(200); };
  const looks = service();
  await looks.step(Date.now() + 200);
  at.began = 1_000_050;
  at.storing = async () => {};
  await looks.step(Date.now() + 10_000);
  assert.deepEqual([at.asked.length, at.looks.length, at.looks[0]!.beganAtEpochMs > 1_000_050], [6, 1, true]);
});

test("a look that took so long to store that instances at rest grow too old is told", async () => {
  const { at, service } = platform();
  at.storing = async () => { at.now += 30_000; };
  await service().step(inTime());
  assert.equal(at.slow, 1);
});

test("what is left to do once a look counts is done by the next attempts, before another look begins", async (context) => {
  const goOn = stoppedClock(context);
  const { at, service } = platform();
  [at.parts, at.partsAfter] = [4, 2];
  let parts = 0;
  at.storing = async () => { goOn(50); parts += 1; };
  const looks = service();
  const after: unknown[] = [];
  for (let attempt = 0; attempt < 4; attempt += 1) {
    await looks.step(Date.now() + 200);
    after.push([parts, at.asked.length, at.looks.length]);
    at.now += 60_000;
  }
  assert.deepEqual(after, [[2, 3, 1], [4, 3, 1], [6, 6, 2], [8, 6, 2]]);
  assert.equal(at.slow, 0, "the time until the next attempt makes no instance older");
});

test("a look that was too slow is told once it counts, and not again for what is left to do", async (context) => {
  const goOn = stoppedClock(context);
  const { at, service } = platform();
  [at.parts, at.partsAfter] = [2, 1];
  at.storing = async () => { goOn(100); at.now += 30_000; };
  const looks = service();
  const slow: number[] = [];
  for (const _attempt of [1, 2]) {
    await looks.step(Date.now() + 200);
    slow.push(at.slow);
  }
  assert.deepEqual([slow, at.asked.length], [[1, 1], 3]);
});

test("the last page that comes a second time, to an attempt that ran out, changes nothing in the look that is being stored", async () => {
  const { at, service } = platform();
  [at.pages, at.parts] = [[["a"]], 2];
  const looks = service();
  const [asked, late] = [Promise.withResolvers<void>(), Promise.withResolvers<void>()];
  at.meanwhile = async () => {
    at.meanwhile = async () => {};
    asked.resolve();
    await late.promise;
  };
  const ranOut = looks.step(inTime());
  await asked.promise;
  at.mark = "run:2";
  at.storing = async () => {
    at.storing = async () => {};
    late.resolve();
    await ranOut;
  };
  await looks.step(inTime());
  assert.deepEqual([at.stores, at.looks.map((look) => shownBy(look).map(({ mark }) => mark))], [1, [["run:2"]]]);
});

test("a page that could not be stored leaves nothing in the look, so that an instance that moves on meanwhile has one mark", async () => {
  const { at, service } = platform();
  at.pages = [["a"]];
  at.writing = async () => { throw new Error("connection lost"); };
  const looks = service();
  await assert.rejects(looks.step(inTime()), /connection lost/u);
  at.writing = async () => {};
  at.mark = "run:2";
  assert.equal(await looks.step(inTime()), null);
  const marks = (listed: Iterable<Readonly<{ mark: string | null }>>) => [...listed].map(({ mark }) => mark);
  assert.deepEqual([marks(at.told[0]!.listed), marks(shownBy(at.looks[0]!))], [["run:2"], ["run:2"]]);
});

test("a look begins when the first page that counts was asked for, also where the next attempt asked for it again meanwhile", async () => {
  const { at, service } = platform();
  at.pages = [["a"], ["b"]];
  const looks = service();
  const [writes, written, asked, late] = [Promise.withResolvers<void>(), Promise.withResolvers<void>(), Promise.withResolvers<void>(), Promise.withResolvers<void>()];
  at.writing = async () => {
    at.writing = async () => {};
    writes.resolve();
    await written.promise;
  };
  const ranOut = looks.step(inTime());
  await writes.promise;
  at.now += 11_000;
  at.meanwhile = async () => {
    at.meanwhile = async () => {};
    asked.resolve();
    await late.promise;
  };
  const next = looks.step(inTime());
  await asked.promise;
  written.resolve();
  await ranOut;
  late.resolve();
  await next;
  const began = { beganAtEpochMs: 1_000_000, listed: [["a", 1_000_000], ["b", 1_011_200]] };
  assert.deepEqual(at.looks.map((look) => ({ beganAtEpochMs: look.beganAtEpochMs, listed: shownBy(look).map(({ processInstanceId, listedAtEpochMs }) => [processInstanceId, listedAtEpochMs]) })), [began]);
});

test("a page that failed lengthens the rest by nothing, however long it took", async () => {
  const { at, service } = platform({ pageMs: 3_000 });
  const looks = service();
  at.refuses = (asked) => asked === 2 || asked === 3;
  for (const _attempt of [1, 2, 3]) await looks.step(inTime());
  assert.equal(at.looks[0]!.restsUntilEpochMs - at.looks[0]!.endedAtEpochMs, 9_000);
});

test("a page that Temporal has no room for is asked for again after a pause, never ends the look and lengthens no rest", async () => {
  const { at, service } = platform({ pageMs: 2_000 });
  at.limited = (asked) => asked >= 2 && asked <= 8;
  assert.equal(await service().step(Date.now() + 3_600_000), null);
  assert.deepEqual(at.waited, [1_000, 2_000, 4_000, 4_000, 4_000, 4_000, 4_000]);
  assert.deepEqual(at.asked, [null, ...Array.from({ length: 8 }, () => "1"), "2"]);
  assert.equal(at.looks[0]!.restsUntilEpochMs - at.looks[0]!.endedAtEpochMs, 6_000);

  const short = platform();
  short.at.limited = () => true;
  assert.ok((await short.service().step(Date.now() + 3_000))?.error instanceof RangeError, "it is told once the attempt has no time for another pause");
  assert.deepEqual([short.at.asked.length, short.at.waited], [2, [1_000]]);
});

test("requests keep the pace of a Worker, one after the other, and one that would come too late is not made", async () => {
  const clock = { now: 0 };
  const pace = new RequestPace({ perSecond: 4, monotonicMs: () => clock.now, delay: async (ms) => { clock.now += ms; } });
  const at: number[] = [];
  for (let request = 0; request < 3; request += 1) {
    assert.equal(await pace.turn(Date.now() + 10_000), true);
    at.push(clock.now);
  }
  assert.deepEqual(at, [0, 250, 500]);
  assert.equal(await pace.turn(Date.now() + 100), false);
  clock.now = 5_000;
  assert.equal(await pace.turn(Date.now() + 100), true);
  assert.equal(clock.now, 5_000, "a rest saves nothing up and costs nothing");
  assert.equal(await pace.turn(Date.now() + 10_000), true);
  assert.equal(clock.now, 5_250);
});

test("the wait for the pace is no time of the pages", async () => {
  const { at, service } = platform({ pageMs: 2_000, turnMs: 8_001 });
  await service().step(inTime());
  assert.equal(at.looks[0]!.restsUntilEpochMs - at.looks[0]!.endedAtEpochMs, 6_000);
  assert.deepEqual(shownBy(at.looks[0]!).map(({ listedAtEpochMs }) => listedAtEpochMs - at.looks[0]!.beganAtEpochMs), [0, 10_001, 20_002]);
  assert.equal(at.slow, 1, "but every page comes again later for it");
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
  const [asked, late] = [Promise.withResolvers<void>(), Promise.withResolvers<void>()];
  at.meanwhile = async () => {
    at.meanwhile = async () => {};
    asked.resolve();
    await late.promise;
  };
  const ranOut = looks.step(inTime());
  await asked.promise;
  await looks.step(inTime());
  assert.equal(at.looks.length, 1);
  late.resolve();
  assert.equal(await ranOut, null);
  assert.deepEqual([at.asked, at.looks.length], [[null, null, "1", "2"], 1]);
});
