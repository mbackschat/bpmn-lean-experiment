import { expect, test } from "@playwright/test";

import type { DefinitionCallsResponse } from "../../../platform/contracts/src/definition-calls.ts";
import { installPublicApiFixtures, noDefinitionCalls } from "./fixtures.ts";
import { assertOwnedActionsFit, horizontalOverflowFindings } from "./geometry.ts";

const called = "Process_Responsive_Human_Work_Review";
const upload = (processId: string, version: number) => ({ processId, version, upload: { processId, version } });
const noSteps = { listed: [], more: 0, cycle: null };
const caller = "Order_Handling_Across_All_Subsidiaries_With_A_Long_Identifier";

const calledByOlder: DefinitionCallsResponse = {
  ...noDefinitionCalls(called, 7),
  callersInForce: { total: 51, behind: 1, nextCursor: "v1.next", listed: [
    { caller: upload(caller, 4), path: [upload("Check", 2), upload(called, 5)], available: 7, changes: { listed: [{ processId: called, from: [5], to: [7] }], more: 0 },
      steps: { listed: [{ processId: "Check", file: "Check" }, { processId: caller, file: caller }], more: 0, cycle: null } },
    { caller: upload("Return", 1), path: [upload(called, 7)], available: null, changes: { listed: [], more: 0 }, steps: noSteps },
  ] },
  olderCallers: { listed: [{ caller: upload(caller, 3), called: [upload(called, 4)] }], more: 7 },
};

test("a called version names the processes that still use an older one, contained at the declared viewport @responsive", async ({ page }) => {
  await installPublicApiFixtures(page);
  await page.route("**/versions/7/calls", (route) => route.fulfill({ json: calledByOlder }));
  await page.goto("/#/definitions");
  const calls = page.getByRole("region", { name: "Calls between processes", exact: true });
  await expect(calls).toContainText(`1 process still uses an older version of ${called}.`);
  await expect(calls).toContainText("To use version 7, deploy the files below in their order.");
  await expect(calls).toContainText("7 more older versions are not listed.");
  await expect(calls.getByRole("link").first()).toBeVisible();
  await expect(page.getByRole("alert")).toHaveCount(0);
  expect(await horizontalOverflowFindings(calls)).toEqual([]);
  await assertOwnedActionsFit(calls);
  await calls.screenshot({ path: test.info().outputPath("definition-calls.png") });
});

test("the processes in use that call a version are listed part by part", async ({ page }) => {
  await installPublicApiFixtures(page);
  await page.route("**/versions/7/calls", (route) => route.fulfill({ json: calledByOlder }));
  await page.route("**/versions/7/calls/callers-in-force?cursor=v1.next", (route) => route.fulfill({ json: { processId: called, version: 7, callersInForce: {
    total: 51, behind: 1, nextCursor: null, listed: [{ caller: upload("Zone", 2), path: [upload(called, 7)], available: null, changes: { listed: [], more: 0 }, steps: noSteps }] } } }));
  await page.goto("/#/definitions");
  const calls = page.getByRole("region", { name: "Calls between processes", exact: true });
  await expect(calls).toContainText("2 of 51 processes are listed");
  await calls.getByRole("button", { name: "Load more processes", exact: true }).click();
  await expect(calls).toContainText("Zone version 2");
  await expect(calls.getByRole("button")).toHaveCount(0);
});

test("a version that the engine cannot take tells the reason and what ends it, contained at the declared viewport @responsive", async ({ page }) => {
  await installPublicApiFixtures(page);
  await page.route("**/versions/7/calls", (route) => route.fulfill({ json: { ...noDefinitionCalls(called, 7), state: "pending", numbers: [],
    refusal: { code: "host.call.crossDeployment", evidence: `\`${caller}\` version 4 was deployed with other profile options than \`${called}\` has now.` },
    pendingCallers: { listed: [{ processId: caller, version: 5 }], more: 0 } } satisfies DefinitionCallsResponse }));
  await page.goto("/#/definitions");
  const calls = page.getByRole("region", { name: "Calls between processes", exact: true });
  await expect(calls).toContainText("was deployed with other profile options");
  await expect(calls).toContainText(`Another version waits for this one: ${caller} version 5.`);
  expect(await horizontalOverflowFindings(calls)).toEqual([]);
  await assertOwnedActionsFit(calls);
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
