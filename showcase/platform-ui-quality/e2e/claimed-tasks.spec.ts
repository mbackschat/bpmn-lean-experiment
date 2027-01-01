import { expect, test } from "@playwright/test";
import type { Page } from "@playwright/test";

import { decodePublicTaskDetail } from "../../../platform/contracts/src/work-task-form-decoders.ts";
import type { PublicWorkTask } from "../../../platform/contracts/src/work-tasks.ts";
import { fixtureLabels, installPublicApiFixtures } from "./fixtures.ts";
import { assertOwnedActionsFit, horizontalOverflowFindings } from "./geometry.ts";

test.beforeEach(async ({ page }) => {
  await page.emulateMedia({ reducedMotion: "reduce" });
});

/** The task of the fixtures, as its own page reads it. */
async function fixtureTask(page: Page): Promise<PublicWorkTask> {
  await installPublicApiFixtures(page);
  await page.goto("/#/work");
  const read = page.waitForResponse((response) => response.request().method() === "GET" && new URL(response.url()).pathname.startsWith("/api/v1/work-tasks/"));
  await page.getByRole("button", { name: `Edit task: ${fixtureLabels.task}`, exact: true }).click();
  return decodePublicTaskDetail(await (await read).json()).workTask;
}

/** The task held by Anna, behind the operators' two routes. `isSent` leaves a completion of hers on its way. */
async function openClaimed(page: Page, { isSent = false } = {}) {
  const held = { ...await fixtureTask(page), claimGeneration: 3, claim: { actorId: "anna", generation: 3 }, claimableByCurrentActor: false };
  const freed: unknown[] = [];
  let tasks: readonly unknown[] = [held];
  await page.route("**/api/v1/claimed-tasks**", (route) => route.fulfill({ json: { tasks } }));
  await page.route("**/api/v1/freed-claims/*", (route) => {
    const asked = route.request().postDataJSON() as object;
    freed.push(asked);
    if (isSent) return route.fulfill({ status: 409, json: { error: { code: "completionUnderway", message: "A completion of this task is on its way." } } });
    tasks = [];
    return route.fulfill({ json: { taskId: held.task.id, claimGeneration: 4, released: true, heldBy: "anna" } });
  });
  await page.goto("/#/operations?tab=claimed-tasks");
  const panel = page.locator('[data-ui="claimed-tasks"]');
  await expect(panel.getByRole("heading", { name: "Claimed tasks", exact: true })).toBeVisible();
  return { panel, freed, free: panel.getByRole("button", { name: `Free task: ${fixtureLabels.task}, held by anna`, exact: true }), taskId: held.task.id };
}

test("an operator sees who holds a task and frees it, only after the question", async ({ page }) => {
  const { panel, freed, free, taskId } = await openClaimed(page);
  await expect(panel.getByText("anna", { exact: true })).toBeVisible();
  await free.click();
  const question = page.getByRole("dialog", { name: `Free ${fixtureLabels.task}?` });
  await expect(question).toContainText("What anna has entered but not sent stays on their own page alone.");
  await question.getByRole("button", { name: "Keep the claim", exact: true }).click();
  expect(freed).toEqual([]);
  await free.click();
  await question.getByRole("button", { name: "Free task", exact: true }).click();
  const told = panel.getByRole("status").filter({ hasText: "is no longer claimed by anna" });
  await expect(told).toBeFocused();
  await expect(free).toHaveCount(0);
  await expect(panel).toContainText("Nobody has claimed a task.");
  expect(freed).toEqual([{ taskId, heldBy: "anna", generation: 3 }]);
});

test("a task whose completion is on its way stays with its holder, and the page says why", async ({ page }) => {
  const { panel, free } = await openClaimed(page, { isSent: true });
  await free.click();
  await page.getByRole("dialog").getByRole("button", { name: "Free task", exact: true }).click();
  await expect(panel.getByRole("alert")).toHaveText("A completion of this task is on its way.");
  await expect(free).toBeVisible();
});

test("the search for a holder is part of the address, and the page fits a narrow window", async ({ page }) => {
  await page.setViewportSize({ width: 390, height: 900 });
  const { panel } = await openClaimed(page);
  await panel.getByRole("textbox", { name: "Find a claimed task" }).fill("anna");
  const asked = page.waitForRequest((request) => new URL(request.url()).search === "?find=anna");
  await panel.getByRole("button", { name: "Search", exact: true }).click();
  await asked;
  await expect(page).toHaveURL(/findClaimed=anna/u);
  await expect(panel.getByRole("status").filter({ hasText: "1 task matches." })).toBeVisible();
  await page.reload();
  await expect(panel.getByRole("textbox", { name: "Find a claimed task" })).toHaveValue("anna");
  expect(await horizontalOverflowFindings(panel)).toEqual([]);
  await assertOwnedActionsFit(panel);
});

test("whoever is freed from a task while its form is open keeps the entries, claims it again and completes it", async ({ page }) => {
  let current = await fixtureTask(page);
  const id = current.task.id;
  const no = page.getByRole("radio", { name: "False", exact: true });
  await no.press("Space");
  const sent: number[] = [];
  await page.route("**/api/v1/work-tasks**", (route) => {
    const request = route.request();
    const { pathname } = new URL(request.url());
    if (request.method() === "PUT") {
      expect(request.postDataJSON()).toMatchObject({ expectedGeneration: 2 });
      current = { ...current, claimGeneration: 3, claim: { actorId: "demo-user", generation: 3 }, claimableByCurrentActor: false };
      return route.fulfill({ status: 201, json: { taskId: id, claim: current.claim } });
    }
    return route.fulfill({ json: pathname === "/api/v1/work-tasks" ? { tasks: [current] } : {
      workTask: current,
      form: { fields: [{ key: "approvalDecision", type: "boolean", currentValue: { kind: "absent" }, compatibility: "compatible" }], valueVersions: ["RBNvo1WzZ4oRRq0W9-hkng"] },
    } });
  });
  await page.route("**/api/v1/work-task-completions/*", (route) => {
    const { expectedClaimGeneration } = route.request().postDataJSON() as Readonly<{ expectedClaimGeneration: number }>;
    sent.push(expectedClaimGeneration);
    if (expectedClaimGeneration === 3) {
      return route.fulfill({ json: { state: "committed", actionId: decodeURIComponent(new URL(route.request().url()).pathname.split("/").at(-1) ?? ""), taskId: id } });
    }
    current = { ...current, claimGeneration: 2, claim: null, claimableByCurrentActor: true };
    return route.fulfill({ status: 404, json: { error: { code: "notFound", message: "The requested Work resource was not found." } } });
  });
  const complete = page.getByRole("button", { name: "Complete task", exact: true });
  await complete.click();
  await expect(page.getByRole("alert")).toContainText("an operator may have freed it");
  await expect(page.getByText("Nobody holds this task now", { exact: false })).toBeVisible();
  await expect(no).toBeChecked();
  await expect(complete).toHaveCount(0);
  await page.getByRole("button", { name: "Claim again", exact: true }).click();
  await expect(no).toBeChecked();
  await complete.click();
  await expect(page.getByRole("heading", { name: "Tasks", exact: true })).toBeFocused();
  expect(sent).toEqual([1, 3]);
});
