import { expect, test } from "@playwright/test";

import { fixtureLabels, FixtureWorkState, installPublicApiFixtures } from "./fixtures.ts";
import { FixtureIncidentCollectionState, installOperationsApiFixtures, operationsFixtureLabels } from "./operations-fixtures.ts";

const claimedTask = JSON.stringify([fixtureLabels.occurrence, fixtureLabels.occurrence, "UserTask_Review", 1]);
const unclaimed = { occurrence: "occurrence-eu-central-000002", name: "Validate corporate ownership evidence" };
const unclaimedTask = JSON.stringify([unclaimed.occurrence, unclaimed.occurrence, "UserTask_Review", 2]);
const incident = JSON.stringify([operationsFixtureLabels.process, operationsFixtureLabels.process, operationsFixtureLabels.element, 1, 1]);

test("a task is opened by its link and completed while no list can be read", async ({ page }) => {
  await installPublicApiFixtures(page, { work: FixtureWorkState.Error });
  await page.goto(workUrl(claimedTask));
  await page.getByRole("radio", { name: "True", exact: true }).press("Space");
  await expect(page.getByRole("alert")).toHaveCount(0);
  await page.reload();
  await page.getByRole("radio", { name: "True", exact: true }).press("Space");
  const completed = page.waitForResponse("**/api/v1/work-task-completions/*");
  await page.getByRole("button", { name: "Complete task", exact: true }).click();
  expect((await completed).status()).toBe(200);
  await expect(page.getByRole("heading", { name: "Tasks", exact: true })).toBeVisible();
});

test("an unclaimed task is claimed on its own page while no list can be read", async ({ page }) => {
  await installPublicApiFixtures(page, { work: FixtureWorkState.Error });
  await page.goto(workUrl(unclaimedTask));
  await expect(page.getByRole("status")).toHaveText(`Nobody has claimed ${unclaimed.name}. Claim it to open it.`);
  await page.getByRole("button", { name: "Claim", exact: true }).click();
  await expect(page.getByRole("button", { name: "Complete task", exact: true })).toBeVisible();
});

test("a claim shows on its row and opens its form also when the list cannot be read again", async ({ page }) => {
  await installPublicApiFixtures(page);
  await page.goto("/#/work");
  const row = page.getByRole("table", { name: "Current tasks" }).getByRole("row").filter({ hasText: unclaimed.name });
  await expect(row).toContainText("Unclaimed");
  await page.route("**/api/v1/work-tasks", async (route) => {
    await route.fulfill({ status: 503, json: { error: { code: "workSnapshotUnavailable", message: "The current Work snapshot is unavailable." } } });
  });
  // The task list takes a pointer half a second after it last changed, so each such click ends that much later.
  await row.getByRole("button", { name: "Claim", exact: true }).click({ delay: 600 });
  await expect(row).toContainText("Claimed by demo-user");
  await row.getByRole("button", { name: `Edit task: ${unclaimed.name}`, exact: true }).click();
  await expect(page.getByRole("button", { name: "Complete task", exact: true })).toBeVisible();
});

test("a list that cannot be read again says since when and stays, and why a claim failed is said beside it", async ({ page }) => {
  await installPublicApiFixtures(page);
  await page.route("**/api/v1/work-tasks/**/claim", async (route) => {
    await route.fulfill({ status: 409, json: { error: { code: "conflict", message: "Somebody else has claimed it." } } });
  });
  await page.goto("/#/work");
  const row = page.getByRole("table", { name: "Current tasks" }).getByRole("row").filter({ hasText: unclaimed.name });
  await expect(row).toBeVisible();
  await page.route("**/api/v1/work-tasks", async (route) => {
    await route.fulfill({ status: 503, json: { error: { code: "workSnapshotUnavailable", message: "The current Work snapshot is unavailable." } } });
  });
  await page.getByRole("button", { name: "Refresh", exact: true }).click();
  await expect(page.locator('[data-ui="not-read-again"]')).toContainText("This list could not be read again since");
  await expect(page.getByRole("alert")).toHaveCount(0);
  await row.getByRole("button", { name: "Claim", exact: true }).click({ delay: 600 });
  await expect(page.getByRole("alert")).toHaveText("Somebody else has claimed it.");
});

test("an incident is opened by its link and repeated while no list can be read", async ({ page }) => {
  const capture = await installOperationsApiFixtures(page, { incidents: FixtureIncidentCollectionState.Unavailable });
  await page.goto(`/#/operations?tab=incidents&incident=${encodeURIComponent(JSON.stringify(incident))}&view=overview`);
  await page.getByRole("button", { name: "Retry", exact: true }).click();
  await expect.poll(() => capture.actions.length).toBe(1);
  await expect(page.getByRole("heading", { name: "Current incidents", exact: true })).toBeVisible();
});

function workUrl(key: string): string {
  return `/#/work?${new URLSearchParams({ task: JSON.stringify(key), view: "form" })}`;
}
