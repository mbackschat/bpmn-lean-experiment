import { expect, test } from "@playwright/test";
import type { Page } from "@playwright/test";

import type { PublicTimerStart } from "../../../platform/contracts/src/timer-starts.ts";
import { assertOwnedActionsFit, horizontalOverflowFindings } from "./geometry.ts";
import { installOperationsApiFixtures } from "./operations-fixtures.ts";

const at = "2026-12-29T02:00:00.000Z";
const processId = "Process_Nightly_Regulatory_Reconciliation_Of_European_Payments";
const active: PublicTimerStart = {
  processId, version: 4, startEventId: "S", schedule: { kind: "cycle", periodMs: 3_600_000, repetitions: null }, state: "active", revision: 7, pending: false,
  engineLacks: null, readAt: new Date().toISOString(), setBy: { by: "inherited", actorId: null, fromVersion: 3, at }, nextDueAt: new Date(Date.now() + 3_600_000).toISOString(), startingDueAt: null,
  lastStart: { dueAt: at, processInstanceId: "timer-instance-eu-central-regulated-reconciliation-2026-12-29-000001" },
  lastStartByHand: { state: "requested", processInstanceId: "by-hand", actorId: "olga", at },
  notMade: [{ reason: "skipped", refusal: null, count: 3, atLeast: false, firstDueAt: at, lastDueAt: at, done: null }],
};

test.beforeEach(async ({ page }) => {
  await page.emulateMedia({ reducedMotion: "reduce" });
});

/** What the page tells of the last change. */
const told = (page: Page, text: string) => page.getByRole("status").filter({ hasText: text });

/** One timer behind the public paths; it keeps what was asked of it. `engine.silent` leaves a change unconfirmed. */
async function openTimers(page: Page, engine = { silent: false }, first = active) {
  let timer = first;
  const sent: unknown[] = [];
  await installOperationsApiFixtures(page);
  await page.route("**/api/v1/timer-starts", (route) => {
    if (!engine.silent) timer = { ...timer, pending: false };
    return route.fulfill({ json: { timerStarts: [timer], more: false } });
  });
  await page.route("**/timer-start", (route) => {
    const change = route.request().postDataJSON() as Readonly<{ state: "active" | "held"; revision: number }>;
    sent.push(change);
    timer = { ...timer, state: change.state, pending: engine.silent, revision: timer.revision + 1, setBy: { by: "operator", actorId: "olga", fromVersion: null, at } };
    return route.fulfill({ json: { timerStart: timer, alsoHeld: [] } });
  });
  await page.route("**/timer-start/done", (route) => {
    const done = route.request().postDataJSON() as Readonly<{ count: number }>;
    sent.push(done);
    timer = { ...timer, notMade: timer.notMade.map((entry) => ({ ...entry, done: { count: done.count, actorId: "olga", at } })) };
    return route.fulfill({ json: { timerStart: timer } });
  });
  await page.goto("/#/operations?tab=timers");
  await expect(page.getByRole("heading", { name: "Timers", exact: true })).toBeVisible();
  return sent;
}

test("a timer is held and released after a question, and each change names the revision it was read at @responsive", async ({ page }) => {
  const sent = await openTimers(page);
  const timers = page.getByRole("table", { name: "Timers", exact: true });
  await expect(timers).toContainText("Inherited from version 3");
  await expect(timers).toContainText("29 December 2026, 02:00 UTC");
  await expect(timers).toContainText("Start by hand requested by olga");
  const panel = page.locator('[data-ui="timer-starts"]');
  expect(await horizontalOverflowFindings(panel)).toEqual([]);
  expect(await horizontalOverflowFindings(page.locator("html"))).toEqual([]);
  await assertOwnedActionsFit(panel);

  await timers.getByRole("button", { name: `Hold timer of ${processId}, version 4`, exact: true }).click();
  const dialog = page.getByRole("dialog");
  await expect(dialog).toContainText("Dates that pass meanwhile are not made up.");
  await dialog.getByRole("button", { name: "Keep it active", exact: true }).click();
  expect(sent).toEqual([]);
  await timers.getByRole("button", { name: `Hold timer of ${processId}, version 4`, exact: true }).click();
  await dialog.getByRole("button", { name: "Hold timer", exact: true }).click();
  await expect(timers).toContainText("Automatic starts are paused. Starts by hand are available.");
  await expect(timers).toContainText("Set by olga");
  await expect(told(page, "Automatic starts are paused.")).toBeFocused();
  await timers.getByRole("button", { name: `Release timer of ${processId}, version 4`, exact: true }).click();
  await dialog.getByRole("button", { name: "Release timer", exact: true }).click();
  await expect(timers).toContainText("Active. It starts instances by itself.");
  await expect(told(page, "Active. It starts instances by itself.")).toBeFocused();
  expect(sent).toEqual([{ state: "held", revision: 7 }, { state: "active", revision: 8 }]);
});

test("dates without an instance leave their list once somebody is done with them @responsive", async ({ page }) => {
  const sent = await openTimers(page);
  const missed = page.getByRole("table", { name: "Dates without an instance", exact: true });
  await expect(missed).toContainText("The timer started no instance at 3 dates");
  await missed.getByRole("button", { name: `Mark as done: skipped dates of ${processId}, version 4`, exact: true }).click();
  await expect(missed).toHaveCount(0);
  await expect(told(page, "The entry comes back at the next date without an instance.")).toBeFocused();
  expect(sent).toEqual([{ reason: "skipped", refusal: null, count: 3 }]);
});

test("what somebody did is told with the focus on it also where the browser's next frame comes before the notice", async ({ page }) => {
  await openTimers(page);
  await page.evaluate(() => {
    window.requestAnimationFrame = (callback) => {
      callback(performance.now());
      return 0;
    };
  });
  await page.getByRole("button", { name: `Mark as done: skipped dates of ${processId}, version 4`, exact: true }).click();
  await expect(told(page, "The entry comes back at the next date without an instance.")).toBeFocused();
});

test("a change that somebody else made first is told, and the timer is read again", async ({ page }) => {
  await openTimers(page);
  await page.route("**/timer-start", (route) => route.fulfill({
    status: 409, json: { error: { code: "conflict", message: "Somebody changed this timer meanwhile. Nothing was changed now." } },
  }));
  await page.getByRole("button", { name: `Hold timer of ${processId}, version 4`, exact: true }).click();
  await page.getByRole("dialog").getByRole("button", { name: "Hold timer", exact: true }).click();
  await expect(page.getByRole("alert")).toHaveText("Somebody changed this timer meanwhile. Nothing was changed now.");
  await expect(page.getByRole("alert")).toBeFocused();
});

test("a hold that the engine has not confirmed is no success, and the page tells by itself once it is, without taking the focus or an open question", async ({ page }) => {
  await page.clock.install();
  const engine = { silent: true };
  const sent = await openTimers(page, engine);
  const timers = page.getByRole("table", { name: "Timers", exact: true });
  const hold = timers.getByRole("button", { name: `Hold timer of ${processId}, version 4`, exact: true });
  await hold.click();
  await page.getByRole("dialog").getByRole("button", { name: "Hold timer", exact: true }).click();
  await expect(told(page, "Not held yet.")).toBeFocused();
  await expect(timers).toContainText("Can be released once the engine has confirmed that it is held");
  // By keyboard: a pointer takes nothing right after a change, and the page's clock here is not the one a click's time is on.
  await timers.getByRole("button", { name: `Ask the engine again to hold the timer of ${processId}, version 4`, exact: true }).press("Enter");
  await expect(told(page, "Not held yet.")).toBeFocused();
  expect(sent).toEqual([{ state: "held", revision: 7 }, { state: "held", revision: 8 }]);
  const refresh = page.getByRole("button", { name: "Refresh timers", exact: true });
  await refresh.focus();
  engine.silent = false;
  await page.clock.fastForward(21_000);
  await expect(told(page, "Automatic starts are paused.")).toBeVisible();
  await expect(told(page, "Not held yet.")).toHaveCount(0);
  await expect(refresh).toBeFocused();
});

test("a question stays open while the page reads the timers by itself", async ({ page }) => {
  await page.clock.install();
  const engine = { silent: true };
  await openTimers(page, engine, { ...active, pending: true });
  const timers = page.getByRole("table", { name: "Timers", exact: true });
  await expect(timers).toContainText("Active, but the engine has not confirmed it yet");
  await timers.getByRole("button", { name: `Hold timer of ${processId}, version 4`, exact: true }).click();
  const dialog = page.getByRole("dialog");
  await expect(dialog).toContainText("Dates that pass meanwhile are not made up.");
  engine.silent = false;
  await page.clock.fastForward(21_000);
  await expect(page.locator('[data-ui="timer-starts"]')).toContainText("Active. It starts instances by itself.");
  await expect(dialog.getByRole("button", { name: "Keep it active", exact: true })).toBeVisible();
});
