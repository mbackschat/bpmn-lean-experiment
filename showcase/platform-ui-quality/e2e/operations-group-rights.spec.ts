/** What the page offers of deploying and planning to a person outside the operations group, and to one who loses or gains it while the page is open. */
import { expect, test } from "@playwright/test";
import type { Page } from "@playwright/test";

import { installPublicApiFixtures } from "./fixtures.ts";

const onlyMembersDeploy = "Only members of the operations group can deploy a process model. Ask one of them, or ask whoever runs the platform to add you to the group. You can start the processes that are deployed.";
const onlyMembersPlan = "Only members of the operations group can plan a start for a date or cancel one. Ask one of them, or ask whoever runs the platform to add you to the group. What is planned already still starts on its date.";
const timerStart = { startEventId: "TimerStart", durationMs: 60_000 };
const definition = {
  processId: "Timed_Review", version: 2, semanticProfile: "profile", sourceOverlay: null, startCapabilities: { messageStarts: [], timerStarts: [timerStart] },
  source: { kind: "bpmnSource", id: "timed.bpmn", sha256: "a".repeat(64), byteLength: 10, declaredEncoding: "UTF-8", decodedAs: "UTF-8" },
};
const planned = { scheduleId: "monday", definition, timerStart, dueAt: "2035-01-01T00:00:00.000Z", status: "scheduled", instance: null };

/** The definitions as a server shows them that looks at `person` with each request and refuses as it does; `sent` holds the changes that reached it. */
async function openDefinitions(page: Page, person: { isOperator: boolean }, sent: string[]): Promise<void> {
  await installPublicApiFixtures(page);
  await page.route("**/api/v1/me", (route) => route.fulfill({
    json: { person: "demo-user", groups: person.isOperator ? ["operators"] : ["reviewers"], isOperator: person.isOperator, signIn: { kind: "singleUser" } },
  }));
  await page.route("**/api/v1/definitions", (route) => route.fulfill({ json: { definitions: [definition] } }));
  // A deployment has its parameters in the address.
  await page.route("**/api/v1/definitions?*", async (route) => {
    sent.push("deployment");
    return await route.fulfill(person.isOperator
      ? { status: 422, json: { error: { code: "invalidRequest", message: "The model names no process." } } }
      : { status: 403, json: { error: { code: "forbidden", message: "Only members of the operations group can deploy a process model. This request stored nothing." } } });
  });
  await page.route(`**/api/v1/definitions/${definition.processId}/versions`, (route) => route.fulfill({ json: { processId: definition.processId, versions: [definition] } }));
  await page.route("**/versions/2/schedules", (route) => route.fulfill({ json: { definition, schedules: [planned] } }));
  await page.route("**/versions/2/schedule-occurrences*", (route) => route.fulfill({ json: { definition, timerStart, occurrences: [{ dueAt: "2035-01-02T00:00:00.000Z" }] } }));
  await page.route("**/versions/2/schedules/*", async (route) => {
    sent.push(`${route.request().method()} of a planned start`);
    await route.fulfill({ status: 403, json: { error: { code: "forbidden", message: "Only members of the operations group can plan a start for a date or cancel one. This request changed nothing." } } });
  });
  await page.goto("/#/definitions");
  await expect(page.getByRole("button", { name: "Start version 2", exact: true })).toBeVisible();
}

/** A browser without a window counts every tab as seen, so a test says itself that the person came back to one. */
const comeBackTo = (page: Page): Promise<void> => page.evaluate(() => { document.dispatchEvent(new Event("visibilitychange")); });

test("somebody outside the operations group can start and read, and reads who deploys and plans @responsive", async ({ page }) => {
  const person = { isOperator: false };
  await openDefinitions(page, person, []);
  await expect(page.getByText(onlyMembersDeploy, { exact: true })).toBeVisible();
  const add = page.getByRole("button", { name: "Add BPMN definition", exact: true });
  await expect(add).toHaveCount(0);
  await page.getByRole("button", { name: "Show Triggers", exact: true }).click();
  await expect(page.getByText(onlyMembersPlan, { exact: true })).toBeVisible();
  const entry = page.getByRole("list", { name: "Definition schedules", exact: true }).getByRole("listitem");
  await expect(entry).toContainText("monday");
  await expect(entry.getByRole("button", { name: "Refresh", exact: true })).toBeVisible();
  await expect(entry.getByRole("button", { name: "Cancel", exact: true })).toHaveCount(0);
  expect(await page.evaluate(() => document.documentElement.scrollWidth <= document.documentElement.clientWidth)).toBe(true);

  person.isOperator = true;
  await comeBackTo(page);
  await expect(add).toBeVisible();
  await expect(entry.getByRole("button", { name: "Cancel", exact: true })).toBeVisible();
  await expect(page.getByText("Only members of the operations group", { exact: false })).toHaveCount(0);
});

test("whoever left the group hears it as the dialog opens, and what was chosen stays until they are in it again", async ({ page }) => {
  const person = { isOperator: true };
  const sent: string[] = [];
  await openDefinitions(page, person, sent);
  const add = page.getByRole("button", { name: "Add BPMN definition", exact: true });
  await expect(add).toBeVisible();
  person.isOperator = false;
  await add.click();
  const dialog = page.getByRole("dialog", { name: "Add BPMN definition", exact: true });
  const told = dialog.getByText("You are not in the operations group now", { exact: false });
  await expect(told).toBeVisible();
  const deploy = dialog.getByRole("button", { name: "Deploy definition", exact: true });
  await expect(deploy).toBeDisabled();

  const profile = dialog.getByLabel("Semantic profile ID", { exact: true });
  await profile.fill("my-profile");
  await dialog.getByLabel("BPMN XML file", { exact: true }).setInputFiles({ name: "timed.bpmn", mimeType: "application/xml", buffer: Buffer.from("<definitions/>") });
  person.isOperator = true;
  await comeBackTo(page);
  await expect(told).toHaveCount(0);
  await expect(profile).toHaveValue("my-profile");
  expect(sent).toEqual([]);

  // Out of the group once more, which the page hears only from the refusal.
  person.isOperator = false;
  await deploy.click();
  await expect(dialog.getByText("Only members of the operations group can deploy a process model. This request stored nothing.", { exact: true })).toBeVisible();
  await expect(told).toBeVisible();
  await expect(deploy).toBeDisabled();
  await expect(profile).toHaveValue("my-profile");
  expect(sent).toEqual(["deployment"]);
});

test("whoever left the group while the plan form was open keeps reading why their plan was refused, and finds the chosen date again", async ({ page }) => {
  const person = { isOperator: true };
  const sent: string[] = [];
  await openDefinitions(page, person, sent);
  await page.route("**/versions/2/schedule-occurrences*", (route) => route.fulfill({
    json: { definition, timerStart, occurrences: ["2035-01-02", "2035-01-03", "2035-01-04"].map((day) => ({ dueAt: `${day}T00:00:00.000Z` })) },
  }));
  await page.getByRole("button", { name: "Show Triggers", exact: true }).click();
  const dates = page.getByRole("combobox", { name: "Due occurrence", exact: false });
  await dates.selectOption("2035-01-03T00:00:00.000Z");
  person.isOperator = false;
  await page.getByRole("button", { name: "Create schedule", exact: true }).click();
  await expect(page.getByText(onlyMembersPlan, { exact: true })).toBeVisible();
  await expect(page.getByText("This request changed nothing.", { exact: false })).toBeVisible();
  expect(sent).toEqual(["PUT of a planned start"]);
  person.isOperator = true;
  await comeBackTo(page);
  await expect(dates).toHaveValue("2035-01-03T00:00:00.000Z");
});
