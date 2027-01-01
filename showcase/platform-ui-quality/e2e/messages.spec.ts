/** Messages sent by their names: from an instance's page to the answer, over an open result and a reload, and for a person who is no operator. */
import { expect, test } from "@playwright/test";
import type { Page, Route } from "@playwright/test";

import type { ListedMessage, MessageResult, SendMessageRequest } from "../../../platform/contracts/src/sent-messages.ts";
import { FailedProcessFixtureStatus, failedProcessLabels, installFailedProcessFixtures } from "./failed-process-fixtures.ts";
import { assertOwnedActionsFit, horizontalOverflowFindings } from "./geometry.ts";
import { installOperationsApiFixtures } from "./operations-fixtures.ts";

const { processInstanceId } = failedProcessLabels;
const instance = { processInstanceId, hostingProcessInstanceId: processInstanceId };
const delivered: MessageResult = { kind: "delivered", instance };
const name = "Payment received for the European regulatory reconciliation";

/** The platform's Messages behind the public paths. Each sending gets the next of `answers`, and the identifier keeps the one that it got last. */
async function keepMessages(page: Page, answers: MessageResult[]) {
  const kept = new Map<string, ListedMessage>();
  const sent: Readonly<{ id: string; request: SendMessageRequest }>[] = [];
  const fulfill = (route: Route, { sentBy, businessKey, ...message }: ListedMessage) => {
    const { kind } = message.result;
    return route.fulfill({ status: kind === "delivered" || kind === "started" ? 200 : kind === "undecided" ? 503 : 409, json: message });
  };
  await page.route("**/api/v1/messages", (route) => route.fulfill({ json: { messages: [...kept.values()].toReversed(), next: null } }));
  await page.route("**/api/v1/messages/*", (route) => {
    const id = decodeURIComponent(new URL(route.request().url()).pathname.split("/").at(-1)!);
    if (route.request().method() === "GET") return fulfill(route, kept.get(id)!);
    const request = route.request().postDataJSON() as SendMessageRequest;
    sent.push({ id, request });
    const message: ListedMessage = {
      commandId: id, sentAt: "2027-01-01T10:00:00.000Z", name: request.name, receivers: request.receivers, sentBy: "demo-user", businessKey: request.businessKey ?? null,
      result: answers.shift() ?? { kind: "undecided" },
    };
    kept.set(id, message);
    return fulfill(route, message);
  });
  return { sent, decide: (result: MessageResult) => { for (const [id, message] of kept) kept.set(id, { ...message, result }); } };
}

const messages = (page: Page) => page.locator('[data-ui="messages"]');
const send = (page: Page) => messages(page).getByRole("button", { name: "Send", exact: true });

test("an operator sends a Message from the page of the instance that waits for it, once, and finds it in the list @responsive", async ({ page }) => {
  await installFailedProcessFixtures(page, null, FailedProcessFixtureStatus.Running);
  const { sent } = await keepMessages(page, [{ kind: "noReceiver" }, delivered]);
  await page.goto(`/#/operations?instance=${encodeURIComponent(processInstanceId)}`);
  await page.getByRole("button", { name: "Send a Message", exact: true }).click();

  const panel = messages(page);
  const nameField = panel.getByLabel("Name of the Message", { exact: true });
  await expect(nameField).toBeFocused();
  await expect(panel.getByLabel("Process instance ID (optional)", { exact: true })).toHaveValue(processInstanceId);
  await expect(panel.getByRole("radio", { name: "Only an instance that waits for it", exact: true })).toBeChecked();
  await nameField.fill(name);
  await panel.getByRole("button", { name: "Add a value to hand over", exact: true }).click();
  const value = panel.getByRole("group", { name: "Values to hand over: value 1", exact: true });
  await expect(value.getByLabel("Name", { exact: true })).toBeFocused();
  await value.getByLabel("Name", { exact: true }).fill("amount");
  await value.getByRole("combobox", { name: "Kind", exact: true }).selectOption({ label: "Whole number" });
  await value.getByLabel("Value", { exact: true }).fill("4711");
  expect(await horizontalOverflowFindings(panel)).toEqual([]);
  await assertOwnedActionsFit(panel);

  await send(page).click();
  await expect(panel.getByRole("status").filter({ hasText: "Nobody received it" })).toContainText("Compare the name with the process model");
  await expect(panel.getByRole("alert")).toHaveCount(0);
  await send(page).click();
  const told = panel.getByRole("status").filter({ hasText: "waited for the Message and has gone on with it." });
  await expect(told).toBeVisible();
  const request = { name, receivers: "waiting", processInstanceId, variables: [{ name: "amount", value: { kind: "integer", value: 4711 } }] };
  expect(sent.map((each) => each.request)).toEqual([request, request]);
  expect(sent[0]!.id).not.toBe(sent[1]!.id);

  await expect(send(page)).toHaveAttribute("aria-disabled", "true");
  await send(page).click({ force: true });
  await expect(panel.getByRole("button", { name: "Send the same once more…", exact: true })).toBeVisible();
  const list = panel.getByRole("table", { name: "Messages sent last", exact: true });
  await expect(list).toContainText("Delivered");
  await expect(list).toContainText("Nobody received it");
  expect(sent).toHaveLength(2);
  expect(await horizontalOverflowFindings(panel)).toEqual([]);
  expect(await horizontalOverflowFindings(page.locator("html"))).toEqual([]);

  await told.getByRole("button", { name: "View instance", exact: true }).click();
  await expect(page.getByRole("heading", { name: `Process instance ${processInstanceId}` })).toBeVisible();
});

test("a Message whose result is open is no failure, is asked after under its one identifier and outlives a reload", async ({ page }) => {
  await page.clock.install();
  await installOperationsApiFixtures(page);
  const { sent, decide } = await keepMessages(page, []);
  await page.goto("/#/operations?tab=messages");
  const panel = messages(page);
  await panel.getByLabel("Name of the Message", { exact: true }).fill(name);
  await panel.getByRole("radio", { name: "An instance that waits for it, or a new one if none waits", exact: true }).press("Space");
  await panel.getByLabel("Business key (optional)", { exact: true }).fill("4711");
  await send(page).click();
  await expect(panel.getByText("It is not known yet what became of the Message, which is no failure. The page is asking again.")).toBeVisible();
  await expect.poll(async () => {
    await page.clock.runFor(5_000);
    return sent.length;
  }, { message: "the page asks three times more by itself, and then leaves it to the person" }).toBe(4);
  await expect(panel.getByRole("status").filter({ hasText: "Not decided yet" })).toContainText("This is no failure");
  await expect(panel.getByRole("alert")).toHaveCount(0);
  expect(new Set(sent.map(({ id }) => id)).size).toBe(1);

  await page.reload();
  decide(delivered);
  await panel.getByRole("button", { name: "Ask what became of it" }).click();
  await expect(panel.getByRole("status").filter({ hasText: "waited for the Message and has gone on with it." })).toBeVisible();
  await expect(panel.getByRole("button", { name: "Ask what became of it" })).toHaveCount(0);
  expect(sent).toHaveLength(4);
});

test("a person who is no operator begins a process, sees neither the list nor the other receivers, and is told who can do more @responsive", async ({ page }) => {
  await installFailedProcessFixtures(page, null, FailedProcessFixtureStatus.Running);
  const { sent } = await keepMessages(page, [{ kind: "started", instance }]);
  await page.route("**/api/v1/me", (route) => route.fulfill({
    headers: { "Bpmn-Person": "demo-user" }, json: { person: "demo-user", groups: ["reviewers"], isOperator: false, signIn: { kind: "singleUser" } },
  }));
  await page.goto("/#/operations?tab=messages");
  const panel = messages(page);
  await expect(panel).toContainText("Only members of the operations group can send one to an instance that waits. Ask one of them");
  await expect(panel).toContainText("Only members of the operations group see which Messages were sent.");
  await expect(panel.getByRole("radio")).toHaveCount(0);
  expect(await horizontalOverflowFindings(panel)).toEqual([]);
  await panel.getByLabel("Name of the Message", { exact: true }).fill(name);
  await send(page).click();
  await expect(panel.getByRole("status").filter({ hasText: "Process started" })).toBeVisible();
  expect(sent.map(({ request }) => request)).toEqual([{ name, receivers: "start" }]);

  await page.goto(`/#/operations?instance=${encodeURIComponent(processInstanceId)}`);
  await expect(page.getByRole("heading", { name: `Process instance ${processInstanceId}` })).toBeVisible();
  await expect(page.getByRole("button", { name: "Send a Message", exact: true })).toHaveCount(0);
});
