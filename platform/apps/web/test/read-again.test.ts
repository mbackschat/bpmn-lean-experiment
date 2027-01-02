/** How often an open page asks again that gets no answer, and when its clock goes on as before. */
import assert from "node:assert/strict";
import { test } from "node:test";
import type { TestContext } from "node:test";

import { readAgainAfterMs, useReadAgain } from "../src/read-again.ts";
import { pageOf, settled, visibleBrowser } from "./hook-page.ts";

/** An open page whose readings end `answerAfterMs` after they began, and the seconds after its opening at which it began one. */
function openPage(t: TestContext, { afterMs = readAgainAfterMs.waiting, answerAfterMs = 0, chance = 0 }: Readonly<{ afterMs?: number; answerAfterMs?: number; chance?: number }> = {}) {
  const browser = visibleBrowser(t);
  t.mock.method(Math, "random", () => chance);
  t.mock.timers.enable({ apis: ["setTimeout", "Date"], now: 0 });
  const server = { isSilent: true };
  const given = { afterMs, readAtMs: 0 };
  const askedAt: number[] = [];
  const page = pageOf(() => useReadAgain({
    isOn: true, ...given,
    read: async () => {
      askedAt.push(Date.now() / 1_000);
      if (answerAfterMs > 0) await new Promise((resolve) => { setTimeout(resolve, answerAfterMs); });
      if (server.isSilent) throw new Error("The list cannot be read now.");
      given.readAtMs = Date.now();
    },
  }));
  t.after(() => { page.leave(); t.mock.timers.reset(); t.mock.restoreAll(); });
  return {
    askedAt, server, given, browser, page,
    pass: async (seconds: number): Promise<void> => {
      for (let tenth = 0; tenth < seconds * 10; tenth += 1) {
        t.mock.timers.tick(100);
        await settled();
        page.draw();
      }
    },
  };
}

test("in the first minute of a database that answers nothing a page asks four times and not twelve, and then every half minute", async (t) => {
  const { askedAt, pass } = openPage(t);
  await pass(60);
  assert.deepEqual(askedAt, [5, 10, 20, 40]);
  await pass(65);
  assert.deepEqual(askedAt.slice(4), [70, 100]);
});

test("where each question is refused only after the five seconds for which a server waits, a page asks four times in that minute and not six", async (t) => {
  const { askedAt, pass } = openPage(t, { answerAfterMs: 5_000 });
  await pass(60);
  assert.deepEqual(askedAt, [5, 15, 30, 55]);
});

test("pages that failed at the same moment ask again at different ones", async (t) => {
  const { askedAt, pass } = openPage(t, { chance: 0.9 });
  await pass(60);
  assert.deepEqual(askedAt, [5, 12.3, 26.8, 55.8]);
});

test("a list that is read every half minute does not wait longer than three quarters of one after a failure", async (t) => {
  const { askedAt, pass } = openPage(t, { afterMs: readAgainAfterMs.quiet, chance: 0.999 });
  await pass(125);
  assert.deepEqual(askedAt, [30, 75, 120]);
});

test("the failures count on when the page asks more often because of them, and an answer ends their count", async (t) => {
  const { askedAt, server, given, pass } = openPage(t, { afterMs: readAgainAfterMs.quiet });
  await pass(30);
  given.afterMs = readAgainAfterMs.waiting;
  await pass(16);
  assert.deepEqual(askedAt, [30, 35.1, 45.1]);
  server.isSilent = false;
  await pass(20);
  server.isSilent = true;
  await pass(20);
  assert.deepEqual(askedAt.slice(3), [65.1, 70.1, 75.1, 85.1]);
});

test("a person who comes back to the page does not wait for the pause", async (t) => {
  const { askedAt, browser, pass } = openPage(t);
  await pass(41);
  browser.look(false);
  browser.look(true);
  await pass(1);
  assert.deepEqual(askedAt, [5, 10, 20, 40, 41]);
});
