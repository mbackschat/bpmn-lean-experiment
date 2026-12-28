/** The cancellation of a running instance on its own page: asked once, sent as one action, and told by what the engine answered. */
import { expect, test } from "@playwright/test";
import type { Page, Route } from "@playwright/test";

import { FailedProcessFixtureStatus, failedProcessExecutionPage, failedProcessLabels, installFailedProcessFixtures } from "./failed-process-fixtures.ts";
import { horizontalOverflowFindings } from "./geometry.ts";

type Answer = Readonly<{ state: string; engineResult?: object }> | "lost";

test("a running instance is cancelled after one confirmation, and offers no second cancellation @responsive", async ({ page }) => {
  const sent = await openRunning(page, ["lost", { state: "committed" }]);
  const cancel = page.getByRole("button", { name: "Cancel Process", exact: true });
  await cancel.click();
  const dialog = page.getByRole("dialog", { name: "Cancel root Process?" });
  await expect(dialog).toContainText("This ends the instance and every instance it called. It cannot be undone.");
  await expect(dialog.getByRole("button", { name: "Keep Process running" })).toBeFocused();
  expect(await horizontalOverflowFindings(dialog)).toEqual([]);
  await page.keyboard.press("Escape");
  await expect(cancel).toBeFocused();
  expect(sent).toEqual([]);

  await cancel.click();
  await dialog.getByRole("button", { name: "Cancel root Process" }).click();
  await expect(page.getByRole("status").filter({ hasText: "It is not known yet whether the instance is cancelled." })).toBeFocused();
  await expect(cancel).toBeDisabled();
  await page.getByRole("button", { name: "Submit Cancel Process again", exact: true }).click();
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

test("a dialog stands while the status cannot be read for a moment, and leads back to its button", async ({ page }) => {
  const sent = await openRunning(page, [{ state: "committed" }]);
  let unavailable = true;
  let answerDownload = (): void => undefined;
  const asked = new Promise<void>((resolve) => { answerDownload = resolve; });
  const refuse = (route: Route) => route.fulfill({
    status: 503,
    json: { error: { code: "executionPublicationUnavailable", message: "The committed execution publication is unavailable." } },
  });
  // The download is refused while the dialog is asked, and so is every reading after it until the instance can be read again.
  await page.route("**/execution/export", async (route) => { await asked; await refuse(route); });
  await page.route("**/execution?**", (route) => unavailable ? refuse(route) : route.fallback());
  const failure = page.getByRole("alert", { includeHidden: true }).filter({ hasText: "This page reads it again by itself." });
  const cancel = page.getByRole("button", { name: "Cancel Process", exact: true });
  const dialog = page.getByRole("dialog", { name: "Cancel root Process?" });
  await page.getByRole("button", { name: "Download execution history" }).click();
  await cancel.click();
  await expect(dialog).toBeVisible();
  answerDownload();
  await expect(failure).toBeVisible();
  await expect(dialog.getByRole("button", { name: "Keep Process running" })).toBeFocused();
  unavailable = false;
  await expect(failure).toHaveCount(0);
  await expect(dialog).toBeVisible();
  await page.keyboard.press("Escape");
  await expect(cancel).toBeFocused();

  await cancel.click();
  await dialog.getByRole("button", { name: "Cancel root Process" }).click();
  await expect(page.getByRole("status").filter({ hasText: "The instance is cancelled." })).toBeFocused();
  expect(sent).toHaveLength(1);
});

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
