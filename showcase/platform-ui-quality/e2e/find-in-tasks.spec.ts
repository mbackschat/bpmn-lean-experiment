import { expect, test } from "@playwright/test";
import type { Page } from "@playwright/test";

import { fixtureLabels, installPublicApiFixtures } from "./fixtures.ts";

const activation = "Approve customer activation";

test("a search by keyboard keeps the focus and what is being typed while the page reads again, and stands in the address", async ({ page }) => {
  const field = await openTasks(page);
  await field.focus();
  await page.keyboard.type("customer");
  await page.keyboard.press("Enter");
  const matches = page.getByRole("table", { name: "Matching tasks" });
  await expect(matches.getByRole("row").filter({ hasText: activation })).toBeVisible();
  await expect(page.getByText("2 tasks match.", { exact: true })).toBeVisible();
  await expect(field).toBeFocused();
  await page.keyboard.type(" act");
  // The page reads by itself every five seconds, and says so, as only who asks for it by hand has the whole list searched at once.
  await page.waitForResponse((response) => {
    const { searchParams } = new URL(response.url());
    return searchParams.get("find") === "customer" && searchParams.get("again") === "true";
  }, { timeout: 10_000 });
  await expect(field).toHaveValue("customer act");
  await expect(field).toBeFocused();
  await page.reload();
  await expect(field).toHaveValue("customer");
  await expect(matches).toBeVisible();
});

test("a found task is opened and left with the search still on, and Back leads to the search before", async ({ page }) => {
  const field = await openTasks(page);
  await field.fill(fixtureLabels.task);
  await page.getByRole("button", { name: "Search", exact: true }).click();
  await page.getByRole("button", { name: `Edit task: ${fixtureLabels.task}`, exact: true }).click();
  await expect(page.getByRole("heading", { name: fixtureLabels.task })).toBeFocused();
  await page.getByRole("button", { name: "← Back to tasks", exact: true }).click();
  await expect(field).toHaveValue(fixtureLabels.task);
  await field.fill("customer");
  await field.press("Enter");
  await expect(page.getByRole("table", { name: "Matching tasks" })).toContainText(activation);
  await page.goBack();
  await expect(field).toHaveValue(fixtureLabels.task);
});

test("a search without a match says why, and clearing it brings the list back with the focus in the field", async ({ page }) => {
  const field = await openTasks(page);
  await field.fill("no task of this name");
  await field.press("Enter");
  await expect(page.getByText("No matches found in the open tasks that you can see.", { exact: true })).toBeVisible();
  await expect(page.getByRole("heading", { name: "Why a match might be missing", exact: true })).toBeVisible();
  await page.getByRole("button", { name: "Clear search", exact: true }).click();
  await expect(page.getByRole("table", { name: "Current tasks" })).toBeVisible();
  await expect(field).toHaveValue("");
  await expect(field).toBeFocused();
});

test("a search that is too long says so and keeps what was typed @responsive", async ({ page }) => {
  const field = await openTasks(page);
  await field.fill("x".repeat(201));
  await field.press("Enter");
  await expect(page.getByRole("alert")).toHaveText("A search takes at most 200 characters, and this one has 201. Use fewer words.");
  await expect(field).toHaveValue("x".repeat(201));
  await expect(page.getByRole("table", { name: "Current tasks" })).toBeVisible();
});

async function openTasks(page: Page) {
  await installPublicApiFixtures(page);
  await page.goto("/#/work");
  await expect(page.getByRole("table", { name: "Current tasks" })).toBeVisible();
  return page.getByRole("textbox", { name: "Find a task", exact: true });
}
