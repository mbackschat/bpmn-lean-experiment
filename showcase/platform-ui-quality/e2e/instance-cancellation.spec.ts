/** The cancellation of a running instance on its own page: asked once, sent as one action, and told by what the engine answered. */
import { expect, test } from "@playwright/test";
import type { Page, Route } from "@playwright/test";

import { FailedProcessFixtureStatus, failedProcessExecutionPage, failedProcessLabels, installFailedProcessFixtures } from "./failed-process-fixtures.ts";
import { horizontalOverflowFindings } from "./geometry.ts";

type Answer = Readonly<{ state: string; engineResult?: object }> | "lost" | "conflict";

test("a running instance is cancelled after one confirmation, and offers no second cancellation @responsive", async ({ page }) => {
  const sent = await openRunning(page, ["lost", { state: "committed" }]);
  const cancel = page.getByRole("button", { name: "Cancel Process", exact: true });
  await cancel.click();
  const dialog = page.getByRole("dialog", { name: "Cancel root Process?" });
  await expect(dialog).toContainText("This ends the instance and every instance it called. It cannot be undone.");
  await expect(dialog).toContainText(`Instance ${failedProcessLabels.processInstanceId}`);
  await expect(dialog.getByRole("button", { name: "Keep Process running" })).toBeFocused();
  expect(await horizontalOverflowFindings(dialog)).toEqual([]);
  await page.keyboard.press("Escape");
  await expect(cancel).toBeFocused();
  expect(sent).toEqual([]);

  await cancel.click();
  await dialog.getByRole("button", { name: "Cancel root Process" }).click();
  await expect(page.getByRole("status").filter({ hasText: "the platform goes on sending it by itself, so the instance may still end later" })).toBeFocused();
  await expect(cancel).toBeDisabled();
  await page.getByRole("button", { name: "Ask again how the cancellation stands", exact: true }).click();
  await expect(page.getByRole("status").filter({ hasText: "The instance is cancelled." })).toBeFocused();
  await expect(cancel).toHaveCount(0);
  const detail = page.locator('[data-ui="process-execution-detail"]');
  await expect(detail.locator('[data-ui="execution-overview"]')).toContainText("cancelled");
  expect(await horizontalOverflowFindings(detail)).toEqual([]);
  expect(sent.map(({ body }) => body)).toEqual(Array(2).fill({ kind: "cancelInstance", processInstanceId: failedProcessLabels.processInstanceId }));
  expect(new Set(sent.map(({ url }) => url)).size).toBe(1);
});

test("an instance that ended meanwhile is told as ended and not as an error", async ({ page }) => {
  await openRunning(page, [{ state: "rejected", engineResult: { kind: "processClosed", status: "completed" } }], FailedProcessFixtureStatus.Completed);
  await page.getByRole("button", { name: "Cancel Process", exact: true }).click();
  await page.getByRole("dialog").getByRole("button", { name: "Cancel root Process" }).click();
  await expect(page.getByRole("status").filter({ hasText: "The instance had already ended: completed." })).toBeFocused();
  await expect(page.getByRole("alert")).toHaveCount(0);
  await expect(page.getByRole("button", { name: "Cancel Process", exact: true })).toHaveCount(0);
});

test("an instance whose history can never be read again is cancelled from its page, which says that its state is not known @responsive", async ({ page }) => {
  const sent = await openRunning(page, [{ state: "committed" }]);
  await page.route("**/execution?**", unavailableFor);
  await page.reload();
  const detail = page.locator('[data-ui="process-execution-detail"]');
  await expect(detail.getByRole("alert")).toContainText("Committed execution publication unavailable.");
  const note = detail.getByText("Whether this instance still runs is not known here.");
  await expect(note).toBeVisible();
  expect(await horizontalOverflowFindings(detail)).toEqual([]);
  await cancelProcess(page);
  await expect(page.getByRole("status").filter({ hasText: "The instance is cancelled." })).toBeFocused();
  await expect(note).toHaveCount(0);
  await expect(page.getByRole("button", { name: "Cancel Process", exact: true })).toHaveCount(0);
  expect(sent.map(({ body }) => body)).toEqual([{ kind: "cancelInstance", processInstanceId: failedProcessLabels.processInstanceId }]);
});

test("a dialog stands while the status cannot be read for a moment, and leads back to its button", async ({ page }) => {
  const sent = await openRunning(page, [{ state: "committed" }]);
  const { cancel, dialog, failure, readAs } = await askWhileUnavailable(page);
  await expect(dialog.getByRole("button", { name: "Keep Process running" })).toBeFocused();
  readAs(FailedProcessFixtureStatus.Running);
  await expect(failure).toHaveCount(0);
  await expect(dialog).toBeVisible();
  await page.keyboard.press("Escape");
  await expect(cancel).toBeFocused();

  readAs(FailedProcessFixtureStatus.Cancelled);
  await cancel.click();
  await dialog.getByRole("button", { name: "Cancel root Process" }).click();
  await expect(page.getByRole("status").filter({ hasText: "The instance is cancelled." })).toBeFocused();
  expect(sent).toHaveLength(1);
});

test("a dialog goes with the end of its instance, leaves the focus on the heading and does not come back", async ({ page }) => {
  const sent = await openRunning(page, []);
  const { dialog, failure, readAs } = await askWhileUnavailable(page);
  readAs(FailedProcessFixtureStatus.Completed);
  await expect(dialog).toHaveCount(0);
  await expect(instanceHeading(page)).toBeFocused();
  await page.getByRole("button", { name: "Download execution history" }).click();
  await expect(failure).toBeVisible();
  await expect(dialog).toHaveCount(0);
  expect(sent).toEqual([]);
});

test("an uncertain answer is followed by readings, and its note goes with the end they show", async ({ page }) => {
  const sent = await openRunning(page, ["lost"]);
  await readAsEndedAfter(page, 2);
  await cancelProcess(page);
  const open = page.getByRole("status").filter({ hasText: "It is not known yet whether the instance is cancelled." });
  await expect(open).toBeFocused();
  await expect(page.locator('[data-ui="execution-overview"]')).toContainText("cancelled");
  await expect(open).toHaveCount(0);
  await expect(page.getByRole("button", { name: "Ask again how the cancellation stands", exact: true })).toHaveCount(0);
  await expect(instanceHeading(page)).toBeFocused();
  expect(sent).toHaveLength(1);
});

test("a repeat of a lost cancellation that finds the instance over tells the end", async ({ page }) => {
  await openRunning(page, ["lost", "conflict"], FailedProcessFixtureStatus.Completed);
  await cancelProcess(page);
  await page.getByRole("button", { name: "Ask again how the cancellation stands", exact: true }).click();
  await expect(page.getByRole("status").filter({ hasText: "The instance is over." })).toBeFocused();
  await expect(page.getByRole("button", { name: "Ask again how the cancellation stands", exact: true })).toHaveCount(0);
  await expect(page.locator('[data-ui="execution-overview"]')).toContainText("completed");
});

test("the readings rest at another tab and go on with the same note at the return", async ({ page }) => {
  await openRunning(page, ["lost"]);
  const readings = await readAsEndedAfter(page, Infinity);
  await cancelProcess(page);
  const open = page.getByRole("status").filter({ hasText: "It is not known yet whether the instance is cancelled." });
  await expect(open).toBeVisible();
  const tabs = page.getByRole("tablist", { name: "Operations" });
  await tabs.getByRole("tab", { name: "Action history", exact: true }).click();
  await expect(open).toBeHidden();
  const before = readings();
  // Longer than the first two delays together, so that a reading that did not rest would have come.
  await page.waitForTimeout(3_500);
  expect(readings()).toBe(before);
  await tabs.getByRole("tab", { name: "Process instances", exact: true }).click();
  await expect(open).toBeVisible();
  // One for the return itself and one of those that go on.
  await expect.poll(readings, { timeout: 15_000 }).toBeGreaterThan(before + 1);
});

test("a dialog closes when the browser leads to another tab, and is not there at the return", async ({ page }) => {
  await openRunning(page, []);
  const tabs = page.getByRole("tablist", { name: "Operations" });
  await tabs.getByRole("tab", { name: "Action history", exact: true }).click();
  await tabs.getByRole("tab", { name: "Process instances", exact: true }).click();
  await page.getByRole("button", { name: "Cancel Process", exact: true }).click();
  const dialog = page.getByRole("dialog", { name: "Cancel root Process?" });
  await expect(dialog).toBeVisible();
  await page.goBack();
  await expect(tabs.getByRole("tab", { name: "Action history", exact: true })).toHaveAttribute("aria-selected", "true");
  await expect(dialog).toHaveCount(0);
  await page.goForward();
  await expect(page.getByRole("button", { name: "Cancel Process", exact: true })).toBeVisible();
  await expect(dialog).toHaveCount(0);
});

test("the end of an instance leaves the reader where they are when no dialog or open note went with it", async ({ page }) => {
  await openRunning(page, [{ state: "committed" }]);
  await readAsEndedAfter(page, 3);
  await cancelProcess(page);
  await expect(page.getByRole("status").filter({ hasText: "The instance is cancelled." })).toBeFocused();
  await page.evaluate(() => { (document.activeElement as HTMLElement).blur(); });
  await expect(page.locator('[data-ui="execution-overview"]')).toContainText("cancelled");
  await page.evaluate(() => new Promise<void>((resolve) => { requestAnimationFrame(() => { requestAnimationFrame(() => { resolve(); }); }); }));
  await expect(instanceHeading(page)).not.toBeFocused();
});

test("a status older than the end is read again until it shows it", async ({ page }) => {
  await openRunning(page, [{ state: "committed" }]);
  const readings = await readAsEndedAfter(page, 3);
  await cancelProcess(page);
  await expect(page.getByRole("status").filter({ hasText: "The instance is cancelled." })).toBeFocused();
  await expect(page.locator('[data-ui="execution-overview"]')).toContainText("cancelled");
  expect(readings()).toBe(3);
});

function instanceHeading(page: Page) {
  return page.getByRole("heading", { name: `Process instance ${failedProcessLabels.processInstanceId}` });
}

async function cancelProcess(page: Page): Promise<void> {
  await page.getByRole("button", { name: "Cancel Process", exact: true }).click();
  await page.getByRole("dialog").getByRole("button", { name: "Cancel root Process" }).click();
}

/** Lets the instance read as running until its reading number `ended` from now, which shows it cancelled; tells how often it was read. */
async function readAsEndedAfter(page: Page, ended: number): Promise<() => number> {
  let readings = 0;
  await page.route("**/execution?**", (route) => {
    readings += 1;
    const status = readings < ended ? FailedProcessFixtureStatus.Running : FailedProcessFixtureStatus.Cancelled;
    return route.fulfill({ json: failedProcessExecutionPage(null, status) });
  });
  return () => readings;
}

/** Opens an instance shown as running, which reads as `ended` once an answer has arrived; `answers` are given in turn. */
async function openRunning(page: Page, answers: readonly Answer[], ended = FailedProcessFixtureStatus.Cancelled) {
  const sent: Readonly<{ body: unknown; url: string }>[] = [];
  const { processInstanceId } = failedProcessLabels;
  let answered = false;
  await installFailedProcessFixtures(page, null, FailedProcessFixtureStatus.Running);
  await page.route("**/api/v1/incident-actions/*", async (route) => {
    const answer = answers[sent.length];
    const body = JSON.parse(route.request().postData() ?? "null") as unknown;
    sent.push({ body, url: route.request().url() });
    if (answer === undefined || answer === "lost") return route.abort("connectionfailed");
    answered = true;
    if (answer === "conflict") {
      return route.fulfill({ status: 409, json: { error: { code: "conflict", message: "The incident action conflicts with current state." } } });
    }
    const actionId = decodeURIComponent(new URL(route.request().url()).pathname.split("/").at(-1)!);
    return route.fulfill({ contentType: "application/json", body: JSON.stringify({ ...answer, actionId, interaction: body }) });
  });
  await page.route((url) => url.pathname === `/api/v1/process-instances/${encodeURIComponent(processInstanceId)}/execution`, async (route) => answered
    ? route.fulfill({ contentType: "application/json", body: JSON.stringify(failedProcessExecutionPage(null, ended)) })
    : route.fallback());
  await page.goto("/");
  await page.getByRole("link", { name: "Operations", exact: true }).click();
  await page.getByRole("button", { name: "Search", exact: true }).click();
  await page.getByRole("button", { name: `View details ${processInstanceId}` }).click();
  await expect(page.locator('[data-ui="execution-overview"]')).toContainText("running");
  return sent;
}

/** Opens the dialog while a download is under way, whose refusal then hides the instance until `readAs` tells its status. */
async function askWhileUnavailable(page: Page) {
  let status: FailedProcessFixtureStatus | null = null;
  let answerDownload = (): void => undefined;
  const asked = new Promise<void>((resolve) => { answerDownload = resolve; });
  await page.route("**/execution/export", async (route) => { await asked; await unavailableFor(route); });
  await page.route("**/execution?**", (route) => status === null ? unavailableFor(route) : route.fulfill({ json: failedProcessExecutionPage(null, status) }));
  const failure = page.getByRole("alert", { includeHidden: true }).filter({ hasText: "This page reads it again by itself." });
  const cancel = page.getByRole("button", { name: "Cancel Process", exact: true });
  const dialog = page.getByRole("dialog", { name: "Cancel root Process?" });
  await page.getByRole("button", { name: "Download execution history" }).click();
  await cancel.click();
  await expect(dialog).toBeVisible();
  answerDownload();
  await expect(failure).toBeVisible();
  await expect(dialog).toBeVisible();
  return { cancel, dialog, failure, readAs: (next: FailedProcessFixtureStatus) => { status = next; } };
}

/** Answers as a server that has no complete publication of the instance at the moment. */
function unavailableFor(route: Route): Promise<void> {
  return route.fulfill({
    status: 503,
    json: { error: { code: "executionPublicationUnavailable", message: "The committed execution publication is unavailable." } },
  });
}
