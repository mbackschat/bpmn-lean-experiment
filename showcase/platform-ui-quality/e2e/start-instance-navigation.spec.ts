import { expect, test } from "@playwright/test";

import {
  executionPublicationLabels,
  installExecutionPublicationFixtures,
} from "./execution-publication-fixtures.ts";
import { noDefinitionCalls } from "./fixtures.ts";

for (const found of [false, true]) test(`${found ? "a start answered from an instance that the platform found" : "diagram"} leads to explicit start and its exact instance without a search @responsive`, async ({ page }) => {
  await installExecutionPublicationFixtures(page);
  const definition = {
    processId: executionPublicationLabels.processId,
    version: 4,
    source: {
      kind: "bpmnSource",
      id: "enterprise-parallel-compliance-review-with-long-responsive-identifier.bpmn",
      sha256: "e".repeat(64),
      byteLength: 2_048,
      declaredEncoding: "UTF-8",
      decodedAs: "UTF-8",
    },
    semanticProfile: "cibseven-2.2.0",
    sourceOverlay: null,
    startCapabilities: { messageStarts: [], timerStarts: [] },
  } as const;
  const instance = {
    processInstanceId: executionPublicationLabels.processInstanceId,
    definition,
  } as const;
  const versionsPath = `/api/v1/definitions/${encodeURIComponent(definition.processId)}/versions`;
  const startsPath = `${versionsPath}/${definition.version}/starts/`;
  await page.route("**/api/v1/definitions", (route) =>
    route.fulfill({ json: { definitions: [definition] } }));
  await page.route(`**${versionsPath}`, (route) =>
    route.fulfill({ json: { processId: definition.processId, versions: [definition] } }));
  await page.route(`**${versionsPath}/${definition.version}/calls`, (route) =>
    route.fulfill({ json: noDefinitionCalls(definition.processId, definition.version) }));
  await page.route(`**${startsPath}*`, (route) => {
    expect(route.request().method()).toBe("PUT");
    expect(route.request().postDataJSON()).toEqual({ initialVariables: [] });
    return route.fulfill({ status: found ? 200 : 201, json: { status: "started", contentCompared: !found, instance } });
  });
  // Nothing led to the instance but its start, so its page asks for it once to tell the operations group who started it.
  await page.route("**/api/v1/process-instances?*", (route) => new URL(route.request().url()).searchParams.get("processInstanceId") === null
    ? route.fallback()
    : route.fulfill({ json: {
      instances: [instance], takenUp: found ? [instance.processInstanceId] : [], released: [], businessKeys: [], nextCursor: null,
      startedBy: found ? [] : [{ processInstanceId: instance.processInstanceId, person: "anna" }],
    } }));
  const executionRequests: string[] = [];
  const searchRequests: string[] = [];
  const startRequests: string[] = [];
  page.on("request", (request) => {
    const { pathname: path, searchParams } = new URL(request.url());
    if (path.endsWith("/execution")) executionRequests.push(path);
    // The page also asks once for one instance, to learn whether the person may see business keys. That is no search.
    if (path === "/api/v1/process-instances" && searchParams.get("limit") !== "1") searchRequests.push(path);
    if (path.startsWith(startsPath)) startRequests.push(path);
  });

  await page.goto("/");
  const navigation = page.getByRole("navigation", { name: "Primary navigation" });
  await navigation.getByRole("link", { name: "Definitions", exact: true }).click();
  const start = page.getByRole("button", { name: "Start version 4", exact: true });
  await expect(start).toBeInViewport();
  expect(startRequests).toEqual([]);
  await start.focus();
  await page.keyboard.press("Enter");
  await expect(page.getByTestId("started-instance-id")).toHaveText(instance.processInstanceId);
  await expect(page.getByText("What happens next", { exact: true })).toBeVisible();
  await expect(page.getByRole("link", { name: "Open task inbox", exact: true })).toHaveCount(0);
  await page.getByRole("button", { name: "Show Triggers", exact: true }).click();
  await page.getByRole("button", { name: "Hide Triggers", exact: true }).click();
  await expect(page.getByTestId("started-instance-id")).toHaveText(instance.processInstanceId);
  expect(startRequests).toHaveLength(1);

  const openInstance = page.getByRole("button", { name: "View instance in Operations", exact: true });
  await expect(openInstance).toBeVisible();
  await openInstance.focus();
  await page.keyboard.press("Enter");
  await expect(navigation.getByRole("link", { name: "Operations", exact: true })).toHaveAttribute("aria-current", "page");
  await expect(page.getByRole("heading", { name: `Process instance ${instance.processInstanceId}`, exact: true })).toBeFocused();
  const detail = page.locator('[data-ui="process-execution-detail"]');
  await expect(detail).toContainText(definition.processId);
  await expect(detail.getByRole("tab", { name: "Overview", exact: true })).toHaveAttribute("aria-selected", "true");
  expect(executionRequests).toEqual([
    `/api/v1/process-instances/${encodeURIComponent(instance.processInstanceId)}/execution`,
  ]);
  expect(searchRequests).toEqual([]);
  await expect(detail.getByText("The platform found this instance in the engine", { exact: false })).toHaveCount(found ? 1 : 0);
  await expect(detail.getByText(found ? "Who started it is not known" : "Started by · anna", { exact: true })).toBeVisible();

  await detail.getByRole("button", { name: "Back to Process instances", exact: true }).click();
  await expect(page.getByRole("heading", { name: "Process instances", exact: true })).toBeFocused();
  await expect(detail).toHaveCount(0);

  await page.getByRole("tab", { name: "Action history", exact: true }).click();
  await page.getByRole("tab", { name: "Process instances", exact: true }).click();
  await expect(page.getByRole("button", { name: "Search", exact: true })).toBeVisible();
  await expect(detail).toHaveCount(0);
  expect(executionRequests).toHaveLength(1);

  await navigation.getByRole("link", { name: "Definitions", exact: true }).click();
  await openInstance.click();
  await expect(page.getByRole("heading", { name: `Process instance ${instance.processInstanceId}`, exact: true })).toBeFocused();
  expect(executionRequests).toEqual([
    `/api/v1/process-instances/${encodeURIComponent(instance.processInstanceId)}/execution`,
    `/api/v1/process-instances/${encodeURIComponent(instance.processInstanceId)}/execution`,
  ]);
  expect(searchRequests).toEqual([]);
});
