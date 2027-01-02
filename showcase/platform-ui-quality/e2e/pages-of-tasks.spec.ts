import { expect, test } from "@playwright/test";

import { FixtureWorkState, fixtureLabels, installPublicApiFixtures } from "./fixtures.ts";

test("somebody turns to later pages by keyboard, past one whose tasks have ended, and comes back by Back and by the first page @responsive", async ({ page }) => {
  await installPublicApiFixtures(page, { work: FixtureWorkState.Pages });
  await page.goto("/#/work");
  const tasks = page.getByRole("region", { name: "Tasks" });
  const heading = tasks.getByRole("heading", { name: "Tasks", exact: true });
  const next = tasks.getByRole("button", { name: "Next page", exact: true });
  const first = tasks.getByRole("button", { name: "First page", exact: true });
  const ended = tasks.getByText("The tasks of this page have just ended or moved. More follow on the next page.", { exact: true });
  const ofFirstPage = tasks.getByRole("button", { name: `Edit task: ${fixtureLabels.task}`, exact: true });
  await expect(tasks.getByText("2 of more than 1,000 tasks are shown.")).toBeVisible();
  await expect(ofFirstPage).toBeVisible();
  await expect(first).toHaveCount(0);

  await next.press("Enter");
  await expect(ended).toBeVisible();
  // The button that led here is another one now, so the reader begins at the top of the page.
  await expect(heading).toBeFocused();
  await expect(ofFirstPage).toHaveCount(0);

  await next.press("Enter");
  await expect(tasks.getByText("This is a later page.")).toBeVisible();
  await expect(tasks.getByText("Approve customer activation")).toBeVisible();
  await expect(next).toHaveCount(0);

  await page.goBack();
  await expect(ended).toBeVisible();
  // The address leads to the same page again.
  await page.reload();
  await expect(ended).toBeVisible();
  await first.press("Enter");
  await expect(ofFirstPage).toBeVisible();
  await expect(heading).toBeFocused();
});
