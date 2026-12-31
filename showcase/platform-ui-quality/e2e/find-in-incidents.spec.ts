import { expect, test } from "@playwright/test";

import { installOperationsApiFixtures, operationsFixtureLabels } from "./operations-fixtures.ts";

test("a search among the incidents keeps the focus, is still on after an incident was opened, and is cleared from the field @responsive", async ({ page }) => {
  await installOperationsApiFixtures(page);
  await page.goto("/#/operations?tab=incidents");
  const everything = page.getByRole("table", { name: "Current incidents" });
  await expect(everything.getByRole("row")).toHaveCount(3);
  const field = page.getByRole("textbox", { name: "Find an incident or held step", exact: true });
  await field.fill("External_Compliance");
  await field.press("Enter");
  const matches = page.getByRole("table", { name: "Matching incidents" });
  await expect(matches.getByRole("row")).toHaveCount(2);
  await expect(matches).toContainText(operationsFixtureLabels.secondElement);
  await expect(page.getByText("Found: 1 incident.", { exact: true })).toBeVisible();
  await expect(field).toBeFocused();
  await matches.getByRole("button", { name: /^View incident/u }).click();
  await page.getByRole("button", { name: "Back to incidents", exact: true }).click();
  await expect(field).toHaveValue("External_Compliance");
  await expect(matches).toBeVisible();
  await field.fill("nothing like this");
  await field.press("Enter");
  await expect(page.getByText("No matches found in the current incidents and held steps.", { exact: true })).toBeVisible();
  await page.getByRole("button", { name: "Clear search", exact: true }).click();
  await expect(everything.getByRole("row")).toHaveCount(3);
  await expect(field).toBeFocused();
  // An order number that somebody types into the address is searched like any other word.
  await page.goto("/#/operations?tab=incidents&find=4711");
  await expect(field).toHaveValue("4711");
  await expect(page.getByText("No matches found in the current incidents and held steps.", { exact: true })).toBeVisible();
});
