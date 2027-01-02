import { expect, test } from "@playwright/test";

import { mvpCapabilityCatalog } from "../../../model-corpus/mvp-capabilities.ts";
import webManifest from "../../../platform/apps/web/package.json" with { type: "json" };
import { muePreviewBetaTestOracle } from "../../../scripts/mue-preview-beta-test-oracle.ts";

import {
  assertOwnedActionsFit,
  horizontalOverflowFindings,
} from "./geometry.ts";
import {
  FixtureCompletionState,
  FixturePresentationState,
  FixtureTaskDetailState,
  FixtureWorkState,
  fixtureLabels,
  installPublicApiFixtures,
  waitForStableUi,
} from "./fixtures.ts";
import type { PublicApiFixtureOptions } from "./fixtures.ts";

test.beforeEach(async ({ page }) => {
  await page.emulateMedia({ reducedMotion: "reduce" });
});

test("geometry oracle finds contained inner overflow when the document still fits", async ({ page }) => {
  await page.setContent(`
    <style>
      html, body { margin: 0; width: 100%; overflow-x: hidden; }
      #owner { width: 320px; overflow: hidden; }
      #planted { width: 960px; }
    </style>
    <main id="owner"><div id="planted">planted overflow</div></main>
  `);

  const documentFits = await page.evaluate(
    () => document.documentElement.scrollWidth <= document.documentElement.clientWidth,
  );
  expect(documentFits).toBe(true);
  await expect(horizontalOverflowFindings(page.locator("#owner"))).resolves.toEqual([
    expect.objectContaining({ selector: "#owner" }),
  ]);
});

test("task collection remains usable and contained at the declared viewport @responsive", async ({ page }) => {
  await openFixture(page);
  const workspace = page.locator("main");
  const taskCollection = page.getByRole("table", { name: "Current tasks" });
  await expect(taskCollection).toBeVisible();
  await expect(taskCollection.getByRole("row")).toHaveCount(5);
  await expect(taskCollection).toContainText(fixtureLabels.task);
  await expect(taskCollection).toContainText(fixtureLabels.process);
  await expect(taskCollection).toContainText(fixtureLabels.occurrence);
  await expect(taskCollection).toContainText(fixtureLabels.actor);
  await expect(taskCollection).toContainText(fixtureLabels.group);
  await expect(taskCollection.locator("tbody td").evaluateAll((cells) =>
    cells.flatMap((cell, index) =>
      getComputedStyle(cell).overflowWrap === "anywhere" ? [] : [index]
    )
  ), "every table cell must wrap identifier-shaped content").resolves.toEqual([]);

  await assertNoOverflow(page.locator("html"), "document");
  await assertNoOverflow(workspace, "workspace");
  await assertNoOverflow(page.locator('[data-ui="data-table-collection"]'), "task collection");
  const rows = taskCollection.getByRole("row");
  for (let index = 1; index < await rows.count(); index += 1) {
    await assertNoOverflow(rows.nth(index), `task row ${index}`);
  }
  await assertOwnedActionsFit(page.getByRole("region", { name: "Tasks" }));
  for (const claim of await taskCollection.getByRole("button", { name: "Claim", exact: true }).all()) {
    const box = (await claim.boundingBox())!;
    expect(box.width).toBeLessThan(200);
    expect(box.height).toBeGreaterThanOrEqual(44);
  }

  await expect(page.getByRole("navigation", { name: "Primary navigation" })).toBeVisible();
  await expect(page.getByRole("button", { name: "Refresh" })).toBeVisible();
});

test("selected task form preserves keyboard navigation and focus return @responsive", async ({ page }) => {
  await openFixture(page);
  const taskButton = page.getByRole("button", { name: `Edit task: ${fixtureLabels.task}`, exact: true });
  await expect(taskButton).toHaveText("Edit task");
  const taskRow = page.getByRole("row").filter({ hasText: fixtureLabels.task });
  await expect(taskRow.getByRole("cell").first().getByRole("button")).toHaveCount(0);
  await expect(taskRow.getByRole("cell").last().getByRole("button", { name: `Edit task: ${fixtureLabels.task}`, exact: true })).toBeVisible();
  await expect(taskButton).toHaveCSS("background-color", "rgb(15, 107, 92)");
  await expect(page.getByRole("table", { name: "Current tasks" }).getByText(fixtureLabels.task, { exact: true })).toBeVisible();
  await expect(page.getByRole("button", { name: fixtureLabels.task, exact: true })).toHaveCount(0);
  await expect(taskButton).toBeVisible();
  await page.keyboard.press("Tab");
  await expect(page.getByRole("link", { name: "BPMN Lean home", exact: true })).toBeFocused();
  await page.keyboard.press("Tab");
  await expect(page.getByRole("link", { name: "Work", exact: true })).toBeFocused();
  await taskButton.focus();
  await page.keyboard.press("Enter");
  const heading = page.getByRole("heading", { name: fixtureLabels.task });
  await expect(heading).toBeFocused();

  const tabs = page.getByRole("tablist", { name: "Task detail views" });
  const formTab = tabs.getByRole("tab", { name: "Form" });
  await expect(formTab).toHaveAttribute("aria-selected", "true");
  await formTab.focus();
  await page.keyboard.press("ArrowRight");
  const diagramTab = tabs.getByRole("tab", { name: "Diagram" });
  await expect(diagramTab).toBeFocused();
  await expect(diagramTab).toHaveAttribute("aria-selected", "true");
  await page.keyboard.press("ArrowRight");
  const detailsTab = tabs.getByRole("tab", { name: "Details" });
  await expect(detailsTab).toBeFocused();
  await expect(page.getByRole("tabpanel")).toContainText(fixtureLabels.occurrence);
  await page.keyboard.press("ArrowLeft");
  await expect(diagramTab).toBeFocused();
  await page.keyboard.press("ArrowLeft");
  await expect(formTab).toBeFocused();

  await page.getByRole("radio", { name: "True" }).press("Space");
  await expect(page.getByRole("radio", { name: "True" })).toBeChecked();
  await assertNoOverflow(page.locator("main"), "selected form workspace");
  await assertNoOverflow(page.getByRole("tabpanel"), "selected form");
  await assertOwnedActionsFit(page.getByRole("tabpanel"));

  page.once("dialog", (question) => { void question.accept(); });
  await page.getByRole("button", { name: "Back to tasks" }).click();
  await expect(taskButton).toBeFocused();
});

test("About groups capability families with independent and bulk collapse @responsive", async ({ page }) => {
  await openFixture(page);
  await page.getByRole("link", { name: "About", exact: true }).click();
  await page.getByRole("button", { name: "Show Executable BPMN elements and variants", exact: true }).click();
  const families = [...new Set(mvpCapabilityCatalog.capabilities.map(({ family }) => family))];
  const overview = page.getByRole("region", { name: "Executable BPMN element and semantic-variant overview", exact: true });
  await expect(overview).toBeVisible();
  await expect(overview.getByRole("table")).toHaveCount(0);
  for (const family of families) {
    const count = mvpCapabilityCatalog.capabilities.filter((entry) => entry.family === family).length;
    await expect(overview.getByRole("button", { name: `Show ${family} (${count})`, exact: true })).toHaveAttribute("aria-expanded", "false");
  }
  const first = overview.getByRole("button", { name: /^Show Process structure / });
  await first.focus();
  await page.keyboard.press("Enter");
  await expect(overview.getByRole("table")).toHaveCount(1);
  const hide = overview.getByRole("button", { name: /^Hide Process structure / });
  await expect(hide).toBeFocused();
  await page.keyboard.press("Space");
  await expect(first).toBeFocused();
  await expect(overview.getByRole("table")).toHaveCount(0);
  await overview.getByRole("button", { name: "Expand all families", exact: true }).click();
  await expect(overview.getByRole("table")).toHaveCount(families.length);
  await overview.getByRole("button", { name: "Collapse all families", exact: true }).click();
  await expect(overview.getByRole("table")).toHaveCount(0);
  await expect(overview.getByRole("button", { name: "Collapse all families", exact: true })).toBeFocused();
  await assertNoOverflow(overview, "collapsed family overview");
});

test("About exposes the versioned capability boundary without overflow @responsive", async ({ page }) => {
  await openFixture(page);
  await page.getByRole("link", { name: "About", exact: true }).click();

  await expect(page.getByRole("heading", { name: "About", level: 1 })).toBeFocused();
  await expect(page.getByRole("heading", { name: `BPMN Lean ${webManifest.version}` })).toBeVisible();
  await expect(page.getByText("Not a conformance claim.", { exact: true })).toBeVisible();
  await expect(page.getByText("CIB Seven 2.2.0", { exact: true })).toBeVisible();
  const showCheckpoints = page.getByRole("button", { name: "Show Implementation checkpoints", exact: true });
  await expect(page.getByRole("list", { name: "Implementation checkpoints" })).not.toBeVisible();
  await showCheckpoints.focus();
  await page.keyboard.press("Enter");
  const checkpoints = page.getByRole("list", { name: "Implementation checkpoints" });
  await expect(checkpoints).toBeVisible();
  await expect(checkpoints.getByRole("button")).toHaveCount(0);
  await expect(checkpoints.locator("[data-beta-content-id]")).toHaveCount(
    muePreviewBetaTestOracle.length,
  );
  expect(await checkpoints.locator("[data-beta-content-id]").evaluateAll((rows) =>
    rows.map((row) => row.getAttribute("data-beta-content-id"))
  )).toEqual(muePreviewBetaTestOracle.map(({ id }) => id));
  for (const expectation of muePreviewBetaTestOracle) {
    const row = checkpoints.locator(`[data-beta-content-id="${expectation.id}"]`);
    await expect(row.getByRole("heading", { name: expectation.title, exact: true })).toBeVisible();
    await expect(row.locator("dd").nth(0)).toHaveText(expectation.evidenceLabel);
    await expect(row.locator("dd").nth(1)).toHaveText(expectation.productSurfaceLabel);
    await expect(row.locator("dd").nth(2)).toHaveText(
      `${expectation.boundary}; ${expectation.remainingLimit}`,
    );
    await assertNoOverflow(row, "expanded checkpoint");

  }
  const showCapabilities = page.getByRole("button", { name: "Show Executable BPMN elements and variants", exact: true });
  await showCapabilities.click();
  const capabilityTable = page.getByRole("region", {
    name: "Executable BPMN element and semantic-variant overview",
  });
  await capabilityTable.getByRole("button", { name: "Expand all families", exact: true }).click();
  await expect(checkpoints).toBeVisible();
  await expect(capabilityTable.locator("tbody tr")).toHaveCount(
    mvpCapabilityCatalog.capabilities.length,
  );
  expect(await capabilityTable.locator("tbody tr").evaluateAll((rows) =>
    rows.map((row) => row.getAttribute("data-capability-id")).sort()
  )).toEqual(mvpCapabilityCatalog.capabilities.map(({ id }) => id).sort());
  // The row renders the catalog's own element and restriction text; a copied phrase went stale when the catalog was
  // restated from the kernel semantics (ae0ba57fd).
  const timerStartEntry = mvpCapabilityCatalog.capabilities.find(({ id }) => id === "timerStartEvent");
  if (timerStartEntry === undefined) throw new Error("The catalog must list the Timer Start Event.");
  const timerStart = capabilityTable.locator('[data-capability-id="timerStartEvent"]');
  await expect(timerStart).toContainText(timerStartEntry.element);
  await expect(timerStart).toContainText(timerStartEntry.restriction);
  await expect(timerStart).toContainText("No CIB target selected");

  await assertNoOverflow(page.locator("html"), "About document");
  await assertNoOverflow(page.locator("main"), "About workspace");
  await assertNoOverflow(checkpoints, "checkpoint disclosures");
  await assertNoOverflow(capabilityTable, "capability table");
  for (const [title, content] of [
    ["Implementation checkpoints", checkpoints],
    ["Executable BPMN elements and variants", capabilityTable],
  ] as const) {
    const hide = page.getByRole("button", { name: `Hide ${title}`, exact: true });
    await hide.focus();
    await page.keyboard.press("Space");
    await expect(content).not.toBeVisible();
    const show = page.getByRole("button", { name: `Show ${title}`, exact: true });
    await expect(show).toBeFocused();
    const section = page.locator('[data-ui="inline-disclosure"]').filter({ has: show });
    expect((await section.boundingBox())!.height).toBeCloseTo((await show.boundingBox())!.height, 0);
  }
});

test("reduced motion is active and task-detail diagram stays contained @responsive", async ({ page }) => {
  await openFixture(page);
  await page.getByRole("button", { name: `Edit task: ${fixtureLabels.task}` }).click();
  await page.getByRole("tab", { name: "Diagram" }).click();
  await waitForStableUi(page, { diagram: true });
  const completeDiagram = page.getByRole("region", {
    name: `Complete diagram workspace for ${fixtureLabels.process}, version 7`,
    exact: true,
  });
  await expect(completeDiagram).toBeVisible();
  const diagram = page.getByLabel(`BPMN diagram for ${fixtureLabels.process}, version 7`);
  await expect(diagram).toBeVisible();
  await expect(completeDiagram.getByRole("heading", {
    name: `${fixtureLabels.process}, version 7`,
  })).toBeVisible();
  await expect(completeDiagram.getByText("Generated layout", { exact: true })).toBeVisible();
  await expect(completeDiagram.getByText("Derived presentation copy, not admitted source.")).toBeVisible();
  await expect(completeDiagram.getByRole("button", {
    name: "Download diagrammed BPMN",
  })).toBeVisible();
  await expect(completeDiagram.getByText(/aaaaaaaaaaaa/u)).toBeVisible();
  await assertNoOverflow(page.locator("main"), "diagram workspace");
  await assertNoOverflow(completeDiagram, "complete diagram workspace");
  await assertOwnedActionsFit(completeDiagram);
  expect(await page.evaluate(() => matchMedia("(prefers-reduced-motion: reduce)").matches)).toBe(true);
  const motion = await page.getByRole("tablist", { name: "Task detail views" }).evaluate(
    (element) => {
      const style = getComputedStyle(element);
      return {
        animationDuration: style.animationDuration,
        scrollBehavior: style.scrollBehavior,
        transitionDuration: style.transitionDuration,
      };
    },
  );
  expect(motion).toEqual({
    animationDuration: "0s",
    scrollBehavior: "auto",
    transitionDuration: "0s",
  });
});

test("loading task snapshots are explicit", async ({ page }) => {
  await openFixture(page, { work: FixtureWorkState.Loading }, false);
  await expect(page.getByRole("status")).toHaveText("Loading current tasks…");
  await expect(page.getByRole("table", { name: "Current tasks" })).toBeVisible();
});

test("a task that cannot be shown is told with its step and reason, and the inbox is not called empty @responsive", async ({ page }) => {
  await openFixture(page, { work: FixtureWorkState.Unsupported });
  const notices = page.getByRole("table", { name: "Open tasks that cannot be shown here" });
  await expect(notices).toContainText("It has several candidate groups");
  await expect(page.getByText("No current tasks.")).toHaveCount(0);
});

test("an incomplete inbox says so above its tasks without naming the instance @responsive", async ({ page }) => {
  await openFixture(page, { work: FixtureWorkState.Incomplete });
  const note = page.getByRole("region", { name: "This list is incomplete" });
  await expect(note).toContainText("1 Process instance does not answer, since");
  await expect(note.getByRole("table")).toHaveCount(0);
  const tasks = page.getByRole("table", { name: "Current tasks" });
  await expect(tasks).toBeVisible();
  expect((await note.boundingBox())!.y).toBeLessThan((await tasks.boundingBox())!.y);
});

test("a new instance is told in a line behind the tasks, which goes by itself once its task is there @responsive", async ({ page }) => {
  await openFixture(page, { work: FixtureWorkState.NewInstance });
  const line = page.getByText("Updating 1 Process instance. Some entries may have changed.");
  const tasks = page.getByRole("table", { name: "Current tasks" });
  await expect(line).toBeVisible();
  await expect(tasks).not.toContainText(fixtureLabels.task);
  await expect(page.getByRole("alert")).toHaveCount(0);
  expect((await line.boundingBox())!.y).toBeGreaterThan((await tasks.boundingBox())!.y);
  await expect(line).toHaveCount(0, { timeout: 15_000 });
  await expect(tasks).toContainText(fixtureLabels.task);
});

test("a task beside one that was just answered says that it may be over, and stays usable @responsive", async ({ page }) => {
  await openFixture(page, { work: FixtureWorkState.Reviewed });
  const tasks = page.getByRole("table", { name: "Current tasks" });
  // The row's filter looks for the mark inside the row, so the mark must not be sought in the table.
  const mark = page.getByText("This task may no longer be open. The platform checks that when you select Edit task.");
  await expect(mark).toHaveCount(1);
  await expect(tasks.getByRole("row").filter({ has: mark })).toContainText(fixtureLabels.task);
  await expect(tasks.getByRole("button", { name: `Edit task: ${fixtureLabels.task}`, exact: true })).toBeEnabled();
  await expect(page.locator('[data-ui="new-instances"]')).toHaveCount(0);
  await expect(page.getByRole("alert")).toHaveCount(0);
});

test("empty task snapshots keep Refresh content-sized in narrow containers @responsive", async ({ page }) => {
  await openFixture(page, { work: FixtureWorkState.Empty });
  await expect(page.getByText("No current tasks.", { exact: true })).toBeVisible();
  const panel = page.getByRole("region", { name: "Tasks", exact: true });
  await panel.evaluate((element) => { element.style.maxWidth = "740px"; });
  const refresh = panel.getByRole("button", { name: "Refresh", exact: true });
  expect((await refresh.boundingBox())!.width).toBeLessThan(160);
  expect((await refresh.boundingBox())!.height).toBeGreaterThanOrEqual(44);
  await refresh.focus();
  await page.keyboard.press("Enter");
  await expect(refresh).toBeEnabled();
  await expect(refresh).toBeFocused();
  await panel.screenshot({ path: test.info().outputPath("compact-refresh.png") });
});

test("task completion actions stay content-sized in narrow containers @responsive", async ({ page }) => {
  await openFixture(page);
  await page.locator("main").evaluate((element) => { element.style.maxWidth = "740px"; });
  await openCompletableTask(page);
  const complete = page.getByRole("button", { name: "Complete task", exact: true });
  await expect(complete).toBeVisible();
  expect((await complete.boundingBox())!.width).toBeLessThan(220);
  expect((await complete.boundingBox())!.height).toBeGreaterThanOrEqual(44);
  await assertOwnedActionsFit(page.locator("main"));
});

test("unclaimed tasks cannot enter the completion flow", async ({ page }) => {
  await openFixture(page);
  const row = page.getByRole("table", { name: "Current tasks" })
    .getByRole("row")
    .filter({ hasText: "Validate corporate ownership evidence" });

  await expect(row.getByText("Unclaimed", { exact: true })).toBeVisible();
  await expect(row.getByRole("button", {
    name: "Edit task: Validate corporate ownership evidence",
    exact: true,
  })).toHaveCount(0);
  await expect(row.getByRole("button", { name: "Claim", exact: true })).toBeVisible();
});

test("task snapshot errors are explicit", async ({ page }) => {
  await openFixture(page, { work: FixtureWorkState.Error });
  await expect(page.getByRole("alert")).toHaveText("The current Work snapshot is unavailable.");
});

test("an old and long inbox says so above its tasks, which stay usable @responsive", async ({ page }) => {
  await openFixture(page, { work: FixtureWorkState.Aged });
  const age = page.locator('[data-ui="aged-readings"]');
  const table = page.getByRole("table", { name: "Current tasks" });
  await expect(age).toContainText("30 of 512 open Process instances were read some time ago, the oldest at");
  await expect(page.locator('[data-ui="omitted-entries"]')).toContainText("4 of 16 tasks are shown.");
  await expect(page.getByRole("alert")).toHaveCount(0);
  expect((await age.boundingBox())!.y).toBeLessThan((await table.boundingBox())!.y);
  await expect(table.getByRole("button", { name: `Edit task: ${fixtureLabels.task}`, exact: true })).toBeEnabled();
});

test("an inbox that no longer gets readings says since when", async ({ page }) => {
  await openFixture(page, { work: FixtureWorkState.Silent });
  await expect(page.getByRole("status")).toContainText("Nothing has been read from the engine since");
  await expect(page.getByRole("table", { name: "Current tasks" })).toBeVisible();
});

test("a stored value that the generated form cannot show is told beside an empty choice and can be left", async ({ page }) => {
  await openFixture(page, { taskDetail: FixtureTaskDetailState.Incompatible });
  await page.getByRole("button", { name: `Edit task: ${fixtureLabels.task}` }).click();
  await expect(page.getByRole("note")).toContainText("Stored here: “false”, which is neither true nor false. If you enter nothing, it stays.");
  await expect(page.getByRole("radio", { name: "True", exact: true })).not.toBeChecked();
  await expect(page.getByRole("radio", { name: "False", exact: true })).not.toBeChecked();
  await page.getByRole("button", { name: "Remove the stored value" }).click();
  await expect(page.getByRole("note")).toContainText("It is removed if you submit.");
  await page.getByRole("button", { name: "Keep the stored value" }).click();
  await expect(page.getByRole("note")).toContainText("it stays.");
  await expect(page.getByRole("button", { name: "Complete task" })).toBeEnabled();
});

test("source diagram provenance remains truthful", async ({ page }) => {
  await openDefinitionDiagram(page, FixturePresentationState.Source);
  await expect(page.getByText("Source layout", { exact: true })).toBeVisible();
});

test("unavailable diagrams remain truthful", async ({ page }) => {
  await openDefinitionDiagram(page, FixturePresentationState.Unavailable);
  await expect(page.getByRole("alert")).toContainText("No diagram presentation is available.");
});

test("rendering failures remain truthful", async ({ page }) => {
  await openDefinitionDiagram(page, FixturePresentationState.RenderingFailure);
  await expect(page.getByRole("alert")).toContainText("Diagram view is unavailable");
});

test("a diagram that failed is drawn by another try, which takes the focus", async ({ page }) => {
  await openFixture(page, { presentation: FixturePresentationState.Generated });
  let isAway = true;
  await page.route(/\/presentation$/u, (route) => isAway ? route.abort("connectionfailed") : route.fallback());
  await page.getByRole("link", { name: "Definitions" }).click();
  await expect(page.getByRole("alert")).toContainText("Diagram view is unavailable");
  isAway = false;
  await page.getByRole("button", { name: "Try again", exact: true }).click();
  const surface = page.locator('[data-ui="definition-diagram-surface"]');
  await expect(surface).toBeFocused();
  await expect(surface).toHaveAttribute("data-diagram-status", "ready");
  await expect(page.getByRole("alert")).toHaveCount(0);
});

test("called Process task diagrams remain honestly unavailable", async ({ page }) => {
  await openFixture(page, { taskDetail: FixtureTaskDetailState.CalledProcess });
  await page.getByRole("button", { name: `Edit task: ${fixtureLabels.task}` }).click();
  await page.getByRole("tab", { name: "Diagram" }).click();
  await expect(page.getByRole("status")).toContainText(
    "this task belongs to a called Process",
  );
});

test("task diagrams reject a missing rendered element", async ({ page }) => {
  await openFixture(page, { presentation: FixturePresentationState.MissingTaskElement });
  await page.getByRole("button", { name: `Edit task: ${fixtureLabels.task}` }).click();
  await page.getByRole("tab", { name: "Diagram" }).click();
  await expect(page.getByRole("alert")).toContainText(
    "is not present in the rendered diagram",
  );
});

test("completion retry keeps its exact operation and returns focus to the collection", async ({ page }) => {
  await openFixture(page, {
    completion: FixtureCompletionState.TransportIndeterminateCommitted,
    work: FixtureWorkState.EmptyAfterDetail,
  });
  await openCompletableTask(page);
  await page.getByRole("button", { name: "Complete task" }).click();
  const retry = page.getByRole("button", { name: "Retry completion" });
  await expect(retry).toBeFocused();
  await retry.click();
  await expect(page.getByText(
    "The completion was sent, and it is not known yet whether the engine took it. The platform goes on by itself, at the latest after its next start at which the engine answers. Ask again how it stands: nothing is done twice.",
    { exact: true },
  )).toBeVisible();
  const askAgain = page.getByRole("button", { name: "Ask again", exact: true });
  await expect(askAgain).toBeFocused();
  await askAgain.click();
  await expect(page.getByRole("heading", { name: "Tasks" })).toBeFocused();
});

test("known completion conflicts are not presented as unknown delivery", async ({ page }) => {
  await openFixture(page, { completion: FixtureCompletionState.KnownConflict });
  await openCompletableTask(page);
  await page.getByRole("button", { name: "Complete task" }).click();

  await expect(page.getByRole("alert")).toHaveText(
    "Completion was not accepted because the task claim is no longer current. The task may be done, or an operator may have freed it. What you entered is still on this page.",
  );
  await expect(page.getByRole("button", { name: /^(?:Retry completion|Ask again)$/u })).toHaveCount(0);
  await expect(page.getByText(/delivery is unknown/iu)).toHaveCount(0);
});

test("rejected completion focuses its alert and missing work returns focus to the collection", async ({ page }) => {
  await openFixture(page, {
    completion: FixtureCompletionState.Rejected,
    work: FixtureWorkState.EmptyAfterDetail,
  });
  await openCompletableTask(page);
  await page.getByRole("button", { name: "Complete task" }).click();
  const rejection = page.getByRole("alert");
  await expect(rejection).toBeFocused();
  page.once("dialog", (question) => { void question.accept(); });
  await page.getByRole("button", { name: "Back to tasks" }).click();
  await expect(page.getByRole("heading", { name: "Tasks" })).toBeFocused();
});

test("pending completion disables duplicate submission", async ({ page }) => {
  await openFixture(page, { completion: FixtureCompletionState.PendingCommitted });
  await openCompletableTask(page);
  const complete = page.getByRole("button", { name: "Complete task" });
  await complete.click({ noWaitAfter: true });
  await expect(complete).toBeDisabled();
  await expect(page.getByRole("heading", { name: "Tasks" })).toBeFocused();
});

async function assertNoOverflow(locator: import("@playwright/test").Locator, label: string) {
  const findings = await horizontalOverflowFindings(locator);
  expect(findings, `${label} must not scroll horizontally`).toEqual([]);
}

async function openFixture(
  page: import("@playwright/test").Page,
  options: PublicApiFixtureOptions = {},
  waitForTasks = true,
): Promise<void> {
  await installPublicApiFixtures(page, options);
  await page.goto("/");
  if (waitForTasks && (options.work ?? FixtureWorkState.Normal) === FixtureWorkState.Normal) {
    await expect(page.getByRole("region", { name: "Tasks" })).toBeVisible();
  }
}

async function openDefinitionDiagram(
  page: import("@playwright/test").Page,
  presentation: FixturePresentationState,
): Promise<void> {
  await openFixture(page, { presentation });
  await page.getByRole("link", { name: "Definitions" }).click();
  await expect(page.getByRole("heading", { name: "Definitions", level: 1 })).toBeVisible();
}

async function openCompletableTask(page: import("@playwright/test").Page): Promise<void> {
  await page.getByRole("button", { name: `Edit task: ${fixtureLabels.task}` }).click();
  await page.getByRole("radio", { name: "True" }).press("Space");
}
