/** A Signal sent by its name: the switch beside the Messages, the question before it goes, and what is told of those it reached and did not. */
import { expect, test } from "@playwright/test";

import type { ListedSignal, SendSignalRequest } from "../../../platform/contracts/src/sent-signals.ts";
import { assertOwnedActionsFit, horizontalOverflowFindings } from "./geometry.ts";
import { installOperationsApiFixtures } from "./operations-fixtures.ts";

const name = "Price list changed for the European regulatory reconciliation";

test("an operator is asked before a Signal goes to everybody, with the focus on not sending, and reads who did not take it @responsive", async ({ page }) => {
  await installOperationsApiFixtures(page);
  const kept: ListedSignal[] = [{ commandId: "earlier", sentAt: "2027-01-02T09:59:00.000Z", sentBy: "ann", name, result: { kind: "undecided" } }];
  const sent: SendSignalRequest[] = [];
  await page.route("**/api/v1/messages", (route) => route.fulfill({ json: { messages: [], next: null } }));
  await page.route("**/api/v1/signals", (route) => route.fulfill({ json: { signals: kept, next: null } }));
  await page.route("**/api/v1/signals/*", (route) => {
    const request = route.request().postDataJSON() as SendSignalRequest;
    sent.push(request);
    const signal = {
      commandId: decodeURIComponent(new URL(route.request().url()).pathname.split("/").at(-1)!), sentAt: "2027-01-02T10:00:00.000Z", name: request.name,
      result: {
        kind: "broadcast", delivered: 1_000, started: 1, noLongerWaiting: 0, failed: 21, cutShort: false, startsNotAsked: 0,
        failedReceivers: [{ instance: { processInstanceId: "credit-7", hostingProcessInstanceId: "order-1" }, startEventId: null, refusal: { outcome: "rolledBack", code: null } },
          ...Array.from({ length: 20 }, (_, number) => ({ instance: null, startEventId: `Start_of_the_regulatory_reconciliation_${String(number)}`, refusal: { outcome: "rolledBack", code: null } }) as const)],
      },
    } as const;
    kept.unshift({ ...signal, result: { ...signal.result, failedReceivers: signal.result.failedReceivers.slice(0, 20) }, sentBy: "demo-user" });
    return route.fulfill({ status: 200, json: signal });
  });
  await page.goto("/#/operations?tab=messages");
  await page.getByRole("radio", { name: "A Signal, which everybody receives who waits for it", exact: true }).press("Space");
  await expect(page.locator('[data-ui="messages"]')).toBeHidden();
  const panel = page.locator('[data-ui="signals"]');
  await expect(panel.getByRole("table", { name: "Signals sent last", exact: true })).toContainText("ann");
  await panel.getByLabel("Name of the Signal", { exact: true }).fill(name);
  expect(await horizontalOverflowFindings(panel)).toEqual([]);
  await assertOwnedActionsFit(panel);

  const send = panel.getByRole("button", { name: "Send", exact: true });
  const question = page.getByRole("dialog", { name: "Send this Signal to everybody?" });
  await send.click();
  await expect(question).toContainText("A model under the profile bpmn-2.0.2 takes no Signal by its name");
  await expect(question).toContainText("ann sent a Signal with this name that has no answer yet.");
  await expect(question).toContainText("While it goes to many, all other Messages and Signals wait");
  await expect(question.getByRole("button", { name: "Do not send", exact: true })).toBeFocused();
  expect(await horizontalOverflowFindings(question)).toEqual([]);
  await page.keyboard.press("Enter");
  await expect(question).toHaveCount(0);
  expect(sent).toEqual([]);

  await panel.getByLabel("Name of the Signal", { exact: true }).press("Enter");
  await question.getByRole("button", { name: "Send to everybody", exact: true }).click();
  const told = panel.getByRole("status").filter({ hasText: "Sent, but not everybody took it" });
  await expect(told).toContainText("1,000 waiting steps went on with it, and 1 process began.");
  await expect(told).toContainText("credit-7");
  await expect(told.getByRole("button", { name: "View instance", exact: true })).toBeVisible();
  const failed = told.getByRole("list", { name: "Did not take the Signal", exact: true }).getByRole("listitem");
  await expect(failed).toHaveCount(20);
  await told.getByRole("button", { name: "Show all", exact: true }).click();
  await expect(failed).toHaveCount(21);
  await expect(told.getByRole("button", { name: "Show only the first 20", exact: true })).toBeFocused();
  expect(sent).toEqual([{ name }]);
  await expect(panel.getByRole("table", { name: "Signals sent last", exact: true })).toContainText("demo-user");
  expect(await horizontalOverflowFindings(panel)).toEqual([]);
  expect(await horizontalOverflowFindings(page.locator("html"))).toEqual([]);
});
