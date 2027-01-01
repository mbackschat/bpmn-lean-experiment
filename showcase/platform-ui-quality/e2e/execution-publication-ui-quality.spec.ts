import { readFile } from "node:fs/promises";

import { expect, test } from "@playwright/test";
import type { Route } from "@playwright/test";

import {
  horizontalOverflowFindings,
} from "./geometry.ts";
import {
  ExecutionPublicationFixtureState,
  executionPublicationExportBytes,
  executionPublicationLabels,
  installExecutionPublicationFixtures,
} from "./execution-publication-fixtures.ts";
import { waitForStableUi } from "./fixtures.ts";

test.beforeEach(async ({ page }) => {
  await page.emulateMedia({ reducedMotion: "reduce" });
});

test("exact Process-instance selection opens only fresh execution detail and returns focus @responsive", async ({ page }) => {
  await openProcessInstances(page);
  const selection = processSelection(page);
  await selection.focus();
  await page.keyboard.press("Enter");

  const heading = page.getByRole("heading", {
    name: `Process instance ${executionPublicationLabels.processInstanceId}`,
  });
  await expect(heading).toBeFocused();
  const detail = page.locator('[data-ui="process-execution-detail"]');
  await expect(detail).toContainText(executionPublicationLabels.processId);
  await expect(detail.getByRole("tablist", { name: "Process instance detail" }).getByRole("tab")).toHaveCount(4);
  await expect(detail).toContainText("Head revision");
  await expect(detail).toContainText("running");
  await expect(detail.getByText("MUE Preview Alpha", { exact: true })).toHaveCount(0);
  await assertNoOverflow(page.locator("html"), "document");
  await assertNoOverflow(detail, "execution detail");

  await detail.getByRole("button", { name: "Back to Process instances" }).click();
  await expect(selection).toBeFocused();
});

test("a returned Process instance takes focus though its publication arrives before the next frame", async ({ page }) => {
  const releaseFrame = await returnBeforeTheNextFrame(page);
  await releaseFrame();
  await expect(page.getByRole("heading", {
    name: `Process instance ${executionPublicationLabels.processInstanceId}`,
  })).toBeFocused();
});

test("a returned Process instance leaves focus where the reader put it before the next frame", async ({ page }) => {
  const releaseFrame = await returnBeforeTheNextFrame(page);
  const chosen = page.getByRole("navigation", { name: "Primary navigation" }).getByRole("link", { name: "Work", exact: true });
  await chosen.focus();
  await releaseFrame();
  await expect(chosen).toBeFocused();
});

test("Alpha shows only committed sequential Multi-Instance progress @responsive", async ({ page }) => {
  await openExecutionDetail(page, ExecutionPublicationFixtureState.SequentialAlpha);
  const preview = page.locator('[data-ui="mue-preview-alpha"]');
  await expect(preview.getByText("MUE Preview Alpha", { exact: true })).toBeVisible();
  await expect(preview.getByText("Observed in this browser session", { exact: true })).toBeVisible();
  await expect(preview.getByRole("list", { name: "Observed committed revisions" })).toContainText("Revision 5: running");
  // A running instance has neither a terminal output nor a fired Timer to show; the preview invents neither.
  await expect(preview.getByText("Committed terminal output", { exact: true })).toHaveCount(0);
  await expect(preview.getByRole("list", { name: "Committed Timer firings" })).toHaveCount(0);
  await assertNoOverflow(preview, "Alpha progress surface");
});

test("Alpha polling retains exact running and natural terminal samples @responsive", async ({ page }) => {
  await openExecutionDetail(page, ExecutionPublicationFixtureState.SequentialNatural);
  const preview = page.locator('[data-ui="mue-preview-alpha"]');
  await expect(preview.getByRole("list", { name: "Observed committed revisions" })).toContainText("Revision 5: running");
  await expect(preview.getByRole("list", { name: "Observed committed revisions" })).toContainText("Revision 6: completed");
  await expect(preview.getByText("DataObject_OutputResults", { exact: true })).toBeVisible();
  await expect(preview.getByText("accepted", { exact: true })).toBeVisible();
  await expect(preview.getByText("flagged", { exact: true })).toBeVisible();
  await expect(preview.getByText("archived", { exact: true })).toBeVisible();

  await page.getByRole("button", { name: "Back to Process instances" }).click();
  await processSelection(page).click();
  await expect(preview.getByRole("list", { name: "Observed committed revisions" })).toContainText("Revision 6: completed");
  await expect(preview.getByRole("list", { name: "Observed committed revisions" })).not.toContainText("Revision 5: running");
});

test("Alpha interruption keeps Timer, escalation, and output absence separate @responsive", async ({ page }) => {
  await openExecutionDetail(page, ExecutionPublicationFixtureState.SequentialInterrupted);
  const preview = page.locator('[data-ui="mue-preview-alpha"]');
  const timers = preview.getByRole("list", { name: "Committed Timer firings" });
  await expect(timers).toContainText("timerFire");
  await expect(timers).toContainText("BoundaryTimer_Review");
  await expect(timers).toContainText("fire-timer-alpha");
  await expect(preview.getByRole("list", { name: "Observed committed revisions" })).toContainText("Revision 7: completed");
  await expect(preview.getByText("No output collection is present", { exact: false })).toBeVisible();
  await expect(preview.getByText("This absence alone does not identify the route", { exact: false })).toBeVisible();

  // The escalation is its own committed command in History, never part of the Timer firing evidence.
  await page.getByRole("tab", { name: "History", exact: true }).click();
  const escalation = page.locator('[data-ui="execution-history"] [data-revision="7"]');
  await expect(escalation).toContainText("UserTask_Escalation");
  await expect(escalation).toContainText("complete-escalation-alpha");
});

test("History preserves exact revision order, labels, and repeated occurrence identity @responsive", async ({ page }) => {
  await openExecutionDetail(page);
  await page.getByRole("tab", { name: "History", exact: true }).click();
  const history = page.locator('[data-ui="execution-history"]');
  await expect(history).toBeVisible();
  await expect(history.getByText("Start", { exact: true })).toHaveCount(1);
  await expect(history.getByText("Sequence Flow arrival", { exact: true })).toHaveCount(4);
  expect(await history.locator("[data-revision]").evaluateAll((rows) =>
    rows.map((row) => Number(row.getAttribute("data-revision")))
  )).toEqual([1, 2, 3, 4, 5]);
  // The repeated element is told apart by revision; the kernel's scope-occurrence ordinal is not published (PD2).
  const firstRepeated = history.locator('[data-revision="4"]');
  const secondRepeated = history.locator('[data-revision="5"]');
  await expect(historyFact(firstRepeated, "Element")).toHaveText(executionPublicationLabels.repeatedElementId);
  await expect(historyFact(secondRepeated, "Element")).toHaveText(executionPublicationLabels.repeatedElementId);
  await expect(history.getByText("Owner scope", { exact: true })).toHaveCount(0);
  await assertNoOverflow(history, "execution History");
});

test("Diagram highlights every present position and reports off-diagram positions honestly @responsive", async ({ page }) => {
  await openExecutionDetail(page);
  await page.getByRole("tab", { name: "Diagram" }).click();
  await waitForStableUi(page, { diagram: true });
  const diagram = page.locator('[data-ui="execution-diagram"]');
  await expectExactDiagramMarkers(diagram);
  const missing = diagram.getByRole("status");
  await expect(missing).toContainText("Open waits outside this diagram");
  await expect(missing).toContainText(executionPublicationLabels.missingElementId);
  // Repeated waits of the off-diagram element keep their own occurrence identity in the list.
  for (const activation of [1, 2]) {
    await expect(diagram.getByText(
      `${executionPublicationLabels.processInstanceId} / ${executionPublicationLabels.missingElementId} / activation ${activation}`,
      { exact: true },
    )).toBeVisible();
  }
  await assertNoOverflow(diagram, "execution Diagram");
});

test("execution export downloads the exact canonical bytes and public surfaces remain host-free", async ({ page }) => {
  const capture = await openExecutionDetail(page);
  const downloadPromise = page.waitForEvent("download");
  await page.getByRole("button", { name: "Download execution history" }).click();
  const download = await downloadPromise;
  expect(download.suggestedFilename()).toBe(
    `execution-${executionPublicationLabels.processInstanceId}.json`,
  );
  const path = await download.path();
  expect(path).not.toBeNull();
  const actual = await readFile(path!);
  expect(actual).toEqual(Buffer.from(executionPublicationExportBytes()));

  const browserState = await page.evaluate(() => ({
    dom: document.documentElement.outerHTML,
    history: { state: history.state, url: location.href },
    storage: {
      local: Object.fromEntries(Object.entries(localStorage)),
      session: Object.fromEntries(Object.entries(sessionStorage)),
    },
  }));
  expect(privateSurfaceFindings({ browserState, transport: capture.publicResponses })).toEqual([]);
});

test("a gapped publication suppresses semantic detail while preserving Operator history", async ({ page }) => {
  await openProcessInstances(page, ExecutionPublicationFixtureState.Gap);
  await processSelection(page).click();
  const unavailable = page.getByRole("alert").filter({
    hasText: "Committed execution publication unavailable.",
  });
  await expect(unavailable).toBeFocused();
  await expect(unavailable).toContainText("Overview, History, Diagram, and execution export are suppressed. Operator history remains available.");
  const tabs = page.getByRole("tablist", { name: "Process instance detail" });
  await expect(tabs.getByRole("tab")).toHaveCount(1);
  await expect(tabs.getByRole("tab", { name: "Operator history" })).toHaveAttribute("aria-selected", "true");
  await expect(page.getByRole("button", { name: "Download execution history" })).toHaveCount(0);
  await expect(page.locator('[data-ui="execution-history"]')).toHaveCount(0);
  await expect(page.locator('[data-ui="execution-diagram"]')).toHaveCount(0);
});

test("a publication unavailable for a moment appears by itself and leaves the focus where the reader put it", async ({ page }) => {
  await openProcessInstances(page);
  // An instance that commits faster than the server reads it is told so once; the later route answers first, and only once.
  await page.route("**/execution?**", (route) => route.fulfill({
    status: 503,
    json: { error: { code: "executionPublicationUnavailable", message: "The committed execution publication is unavailable." } },
  }), { times: 1 });
  await processSelection(page).click();
  const unavailable = page.getByRole("alert").filter({ hasText: "Committed execution publication unavailable." });
  await expect(unavailable).toContainText("This page reads it again by itself.");
  const operatorTab = page.getByRole("tab", { name: "Operator history" });
  await operatorTab.focus();
  await expect(page.getByRole("tab", { name: "Overview" })).toBeVisible();
  await expect(unavailable).toHaveCount(0);
  await expect(operatorTab).toBeFocused();
});

test("an instance of which only an old state is there is shown with its age at the top, until a fresh one comes @responsive", async ({ page }) => {
  const { engine } = await openExecutionDetail(page, ExecutionPublicationFixtureState.Old);
  const detail = page.locator('[data-ui="process-execution-detail"]');
  const old = detail.locator('[data-ui="old-part"]');
  await expect(old).toContainText(/This Process instance is shown as of .*, 6 minutes ago\. It may have gone on since\./u);
  await expect(old.getByRole("status")).toContainText("the engine may not be answering or no longer know this instance, or the platform may be behind with its reading");
  await expect(old.getByRole("status")).not.toContainText("ago");
  await expect(page.getByRole("alert")).toHaveCount(0);
  const tabs = detail.getByRole("tablist", { name: "Process instance detail" });
  await expect(tabs.getByRole("tab")).toHaveCount(4);
  expect((await old.boundingBox())!.y).toBeLessThan((await tabs.boundingBox())!.y);
  const overview = detail.locator('[data-ui="execution-overview"]');
  await expect(overview).toContainText("Last known status");
  await expect(overview).not.toContainText("Exact current fact");
  await expect(detail.getByRole("button", { name: "Cancel Process" })).toBeEnabled();
  await assertNoOverflow(detail, "execution detail");

  engine.isSilent = false;
  await expect(old).toHaveCount(0, { timeout: 15_000 });
  await expect(overview).toContainText("Current status");
});

test("a page that reads by itself keeps the reader's control and tab through a failed read, also where that tab goes for a moment", async ({ page }) => {
  await openExecutionDetail(page, ExecutionPublicationFixtureState.SequentialAlpha);
  const unavailable = page.getByRole("alert").filter({ hasText: "Committed execution publication unavailable." });
  const failsOnce = () => page.route("**/execution?**", (route) => route.fulfill({
    status: 503,
    json: { error: { code: "executionPublicationUnavailable", message: "The committed execution publication is unavailable." } },
  }), { times: 1 });
  const overview = page.getByRole("tab", { name: "Overview" });

  const operatorTab = page.getByRole("tab", { name: "Operator history" });
  await operatorTab.click();
  await failsOnce();
  await expect(unavailable).toBeVisible();
  await expect(operatorTab).toBeFocused();
  await expect(overview).toBeVisible();
  await expect(operatorTab).toBeFocused();

  await overview.click();
  await expect(overview).toBeFocused();
  await failsOnce();
  await expect(unavailable).toBeVisible();
  await expect(overview).toBeVisible();
  await expect(overview).toHaveAttribute("aria-selected", "true");
  await expect(page.locator('[data-ui="process-execution-detail"] :focus')).toHaveCount(1);
});

test("an execution export that breaks off saves no file, is told at its button and takes nothing of the page away", async ({ page }) => {
  await openExecutionDetail(page, ExecutionPublicationFixtureState.BrokenOffExport);
  const saved: string[] = [];
  page.on("download", (file) => { saved.push(file.suggestedFilename()); });
  const download = page.getByRole("button", { name: "Download execution history" });
  await download.click();
  const overview = page.locator('[data-ui="execution-overview"]');
  await expect(overview.getByRole("alert")).toContainText("The execution history was not downloaded. The file arrived incomplete, so it was not saved. The server's log may say why. What this page shows is not affected");
  await expect(download).toBeEnabled();
  expect(saved).toEqual([]);
  const tabs = page.getByRole("tablist", { name: "Process instance detail" });
  await expect(tabs.getByRole("tab")).toHaveCount(4);
  await tabs.getByRole("tab", { name: "History", exact: true }).click();
  await expect(page.locator('[data-ui="execution-history"] [data-revision="1"]')).toBeVisible();
});

test("Operator history selected during execution loading survives publication arrival", async ({ page }) => {
  await openProcessInstances(page, ExecutionPublicationFixtureState.Delayed);
  const response = page.waitForResponse(isExecutionPageResponse);
  await processSelection(page).click();
  const operatorTab = page.getByRole("tab", { name: "Operator history" });
  await expect(operatorTab).toHaveAttribute("aria-selected", "true");
  await operatorTab.focus();
  await page.keyboard.press("Enter");
  await response;
  await expect(page.getByRole("tab", { name: "Overview" })).toBeVisible();
  await expect(operatorTab).toHaveAttribute("aria-selected", "true");
  await expect(page.locator('[data-ui="operator-history"]')).toBeVisible();
});

test("tab return restores selected instance and Back invalidates delayed execution responses", async ({ page }) => {
  await openProcessInstances(page, ExecutionPublicationFixtureState.Delayed);
  let selection = processSelection(page);
  const abandonedByTab = page.waitForResponse(isExecutionPageResponse);
  await selection.click();
  const pending = page.getByRole("status").filter({
    hasText: "Loading the complete committed execution publication",
  });
  await expect(pending).toBeFocused();
  await page.getByRole("tab", { name: "Incidents" }).click();
  await abandonedByTab;
  await page.getByRole("tab", { name: "Process instances" }).click();
  await expect(page.locator('[data-ui="process-execution-detail"]')).toBeVisible();
  await page.getByRole("button", { name: "Back to Process instances" }).click();

  await page.getByRole("button", { name: "Search", exact: true }).click();
  await expect(page.getByRole("table", { name: "Process instances" })).toBeVisible();
  selection = processSelection(page);
  const abandonedByBack = page.waitForResponse(isExecutionPageResponse);
  await selection.click();
  await expect(pending).toBeFocused();
  await page.getByRole("button", { name: "Back to Process instances" }).click();
  await expect(selection).toBeFocused();
  await abandonedByBack;
  await expect(page.locator('[data-ui="process-execution-detail"]')).toHaveCount(0);
  await expect(selection).toBeFocused();
});

test("a download given up by going to another tab costs nothing at the return", async ({ page }) => {
  await openExecutionDetail(page);
  const asked = Promise.withResolvers<Route>();
  await page.route("**/execution/export", (route) => { asked.resolve(route); }, { times: 1 });
  const download = page.getByRole("button", { name: "Download execution history" });
  await download.click();
  const late = await asked.promise;
  // Going away ends the request itself, which the held answer then has nobody for.
  const givenUp = page.waitForEvent("requestfailed", (request) => request === late.request());
  const tabs = page.getByRole("tablist", { name: "Operations" });
  await tabs.getByRole("tab", { name: "Incidents", exact: true }).click();
  await givenUp;
  await tabs.getByRole("tab", { name: "Process instances", exact: true }).click();
  await waitForStableUi(page);
  await expect(page.getByRole("alert").filter({ hasText: "The execution history was not downloaded." })).toHaveCount(0);
  const saved = page.waitForEvent("download");
  await download.click();
  await saved;
});

test("Process execution Diagram visual @visual", async ({ page }) => {
  test.skip(process.platform !== "linux", "Shared visual baselines are Linux-only.");
  test.skip(test.info().project.name !== "chromium-1600", "Manual visual review uses one wide desktop viewport.");
  await openExecutionDetail(page);
  await page.getByRole("tab", { name: "Diagram" }).click();
  await waitForStableUi(page, { diagram: true });
  const detail = page.locator('[data-ui="process-execution-detail"]');
  await expectExactDiagramMarkers(detail.locator('[data-ui="execution-diagram"]'));
  await expect(detail).toHaveScreenshot(
    "process-execution-diagram.png",
    screenshotOptions,
  );
});

const screenshotOptions = {
  animations: "disabled" as const,
  caret: "hide" as const,
  scale: "css" as const,
};

async function openProcessInstances(
  page: import("@playwright/test").Page,
  state: ExecutionPublicationFixtureState = ExecutionPublicationFixtureState.Available,
) {
  const capture = await installExecutionPublicationFixtures(page, state);
  await page.goto("/");
  await page.getByRole("link", { name: "Operations", exact: true }).click();
  await page.getByRole("button", { name: "Search", exact: true }).click();
  await expect(page.getByRole("table", { name: "Process instances" })).toBeVisible();
  return capture;
}

async function openExecutionDetail(
  page: import("@playwright/test").Page,
  state: ExecutionPublicationFixtureState = ExecutionPublicationFixtureState.Available,
) {
  const capture = await openProcessInstances(page, state);
  await processSelection(page).click();
  await expect(page.locator('[data-ui="process-execution-detail"]')).toBeVisible();
  return capture;
}

/**
 * Leaves an open Process instance and returns to it, its publication being shown while the page still waits for its next
 * frame, as with a server that answers within a few milliseconds. Answers how that frame is let through.
 */
async function returnBeforeTheNextFrame(page: import("@playwright/test").Page): Promise<() => Promise<void>> {
  await page.addInitScript(() => {
    const nextFrame = window.requestAnimationFrame.bind(window);
    let held: FrameRequestCallback[] | null = null;
    window.requestAnimationFrame = (callback) => held === null ? nextFrame(callback) : -held.push(callback);
    Object.assign(window, {
      holdFrame: () => { held = []; },
      releaseFrame: () => {
        const callbacks = held ?? [];
        held = null;
        for (const callback of callbacks) callback(performance.now());
      },
    });
  });
  await openExecutionDetail(page);
  const primary = page.getByRole("navigation", { name: "Primary navigation" });
  await primary.getByRole("link", { name: "About", exact: true }).click();
  await expect(page.getByRole("heading", { name: "About", level: 1 })).toBeFocused();
  await page.evaluate("window.holdFrame()");
  await primary.getByRole("link", { name: "Operations", exact: true }).click();
  await expect(page.locator('[data-ui="process-execution-detail"]')).toContainText("Head revision");
  return async () => { await page.evaluate("window.releaseFrame()"); };
}

function processSelection(page: import("@playwright/test").Page) {
  return page.getByRole("button", {
    name: `View details ${executionPublicationLabels.processInstanceId}`,
  });
}

function isExecutionPageResponse(response: import("@playwright/test").Response): boolean {
  return response.request().method() === "GET" &&
    new URL(response.url()).pathname.endsWith("/execution");
}

async function expectExactDiagramMarkers(
  diagram: import("@playwright/test").Locator,
): Promise<void> {
  await expect(diagram.locator('.djs-element[data-element-id="Task_Left"].bpmn-platform-current')).toHaveCount(1);
  await expect(diagram.getByLabel("Diagram position guide")).toContainText("Open wait");
  await expect(diagram.locator('.djs-element[data-element-id="Task_Left"] > .djs-visual > :first-child')).toHaveCSS("stroke", "rgb(15, 107, 92)");
  await expect(diagram.locator('.djs-element[data-element-id="Task_Left"] > .djs-visual > :first-child')).toHaveCSS("fill", "rgb(230, 242, 239)");
  // Only the open wait that has a shape is marked; no Sequence Flow carries a marker.
  await expect(diagram.locator('.djs-element.bpmn-platform-current')).toHaveCount(1);
  await expect(diagram.locator(`.djs-element[data-element-id="${executionPublicationLabels.processId}"].bpmn-platform-current`)).toHaveCount(0);
  await expect(diagram.locator('.djs-element[data-element-id="Task_Right"].bpmn-platform-current')).toHaveCount(0);
}

function historyFact(
  record: import("@playwright/test").Locator,
  label: string,
): import("@playwright/test").Locator {
  return record.locator("dt").filter({ hasText: new RegExp(`^${label}$`, "u") }).locator("+ dd");
}

async function assertNoOverflow(
  locator: import("@playwright/test").Locator,
  label: string,
) {
  expect(await horizontalOverflowFindings(locator), `${label} must not scroll horizontally`).toEqual([]);
}

const forbiddenPrivateSurface = [
  /locator/iu,
  /workflow[\s_-]*id/iu,
  /run[\s_-]*id/iu,
  /task[\s_-]*queue/iu,
  /event[\s_-]*history/iu,
  /control[\s_-]*place/iu,
  /place[\s_-]*id/iu,
] as const;

function privateSurfaceFindings(value: unknown): string[] {
  const findings: string[] = [];
  scan(value, "$", findings, new Set<object>());
  return findings;
}

function scan(
  value: unknown,
  path: string,
  findings: string[],
  seen: Set<object>,
): void {
  if (typeof value === "string") {
    if (forbiddenPrivateSurface.some((pattern) => pattern.test(value))) findings.push(path);
    return;
  }
  if (value === null || typeof value !== "object" || seen.has(value)) return;
  seen.add(value);
  if (Array.isArray(value)) {
    value.forEach((child, index) => { scan(child, `${path}[${index}]`, findings, seen); });
    return;
  }
  for (const [key, child] of Object.entries(value)) {
    const childPath = `${path}.${key}`;
    if (forbiddenPrivateSurface.some((pattern) => pattern.test(key))) findings.push(childPath);
    scan(child, childPath, findings, seen);
  }
}
