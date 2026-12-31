import { expect, test } from "@playwright/test";

import type { DefinitionCallsResponse } from "../../../platform/contracts/src/definition-calls.ts";
import { installPublicApiFixtures, noDefinitionCalls } from "./fixtures.ts";
import { assertOwnedActionsFit, horizontalOverflowFindings } from "./geometry.ts";

const called = "Process_Responsive_Human_Work_Review";
const upload = (processId: string, version: number) => ({ processId, version, upload: { processId, version } });
const all = <Entry>(...listed: readonly Entry[]) => ({ listed, more: 0 });
const caller = "Order_Handling_Across_All_Subsidiaries_With_A_Long_Identifier";

const calledByOlder: DefinitionCallsResponse = {
  ...noDefinitionCalls(called, 7),
  callersInForce: all(
    { caller: upload(caller, 4), path: [upload("Check", 2), upload(called, 5)], available: 7,
      changes: all({ processId: called, from: [5], to: [7] }), steps: all({ processId: "Check", file: "Check" }, { processId: caller, file: caller }) },
    { caller: upload("Return", 1), path: [upload(called, 7)], available: null, changes: all(), steps: all() },
  ),
  olderCallers: { listed: [{ caller: upload(caller, 3), called: [upload(called, 4)] }], more: 7 },
};

test("a called version names the processes that still use an older one, contained at the declared viewport @responsive", async ({ page }) => {
  await installPublicApiFixtures(page);
  await page.route("**/versions/7/calls", (route) => route.fulfill({ json: calledByOlder }));
  await page.goto("/#/definitions");
  const calls = page.getByRole("region", { name: "Calls between processes", exact: true });
  await expect(calls).toContainText(`1 process still uses an older version of ${called}.`);
  await expect(calls).toContainText(`Deploy a new version of ${caller} to use version 7.`);
  await expect(calls).toContainText("7 more older versions are not listed.");
  await expect(calls.getByRole("link").first()).toBeVisible();
  await expect(page.getByRole("alert")).toHaveCount(0);
  expect(await horizontalOverflowFindings(calls)).toEqual([]);
  await assertOwnedActionsFit(calls);
  await calls.screenshot({ path: test.info().outputPath("definition-calls.png") });
});

test("calls that could not be read say so without an alarm, and a person reads them again", async ({ page }) => {
  await installPublicApiFixtures(page);
  let isAway = true;
  await page.route("**/versions/7/calls", (route) => isAway
    ? route.fulfill({ status: 500, json: { error: { code: "internalFailure", message: "The definition request could not be completed." } } })
    : route.fulfill({ json: calledByOlder }));
  await page.goto("/#/definitions");
  const calls = page.getByRole("region", { name: "Calls between processes", exact: true });
  await expect(calls.getByRole("status")).toHaveText("What this version calls and which processes call it could not be read.");
  await expect(page.getByRole("alert")).toHaveCount(0);
  isAway = false;
  await calls.getByRole("button", { name: "Read the calls again", exact: true }).click();
  await expect(calls).toContainText("1 process still uses an older version");
});
