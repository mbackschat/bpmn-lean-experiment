import { expect, test } from "@playwright/test";

import {
  assertOwnedActionsFit,
  horizontalOverflowFindings,
} from "./geometry.ts";
import {
  FixtureIncidentActionState,
  FixtureIncidentAuditState,
  FixtureIncidentCollectionState,
  installOperationsApiFixtures,
  operationsFixtureLabels,
} from "./operations-fixtures.ts";
import type {
  OperationsFixtureOptions,
} from "./operations-fixtures.ts";
import { waitForStableUi } from "./fixtures.ts";

test.beforeEach(async ({ page }) => {
  await page.emulateMedia({ reducedMotion: "reduce" });
});

test("private-surface scanner finds a recursively planted host fact", () => {
  const planted = {
    public: [{ nested: { locator: { workflowId: "private-workflow" } } }],
  };
  expect(privateSurfaceFindings(planted)).toEqual([
    "$.public[0].nested.locator",
    "$.public[0].nested.locator.workflowId",
  ]);
});

test("Operations is a primary keyboard-reachable workspace", async ({ page }) => {
  await installOperationsApiFixtures(page);
  await page.goto("/");

  const navigation = page.getByRole("navigation", { name: "Primary navigation" });
  const operations = navigation.getByRole("link", { name: "Operations", exact: true });
  await expect(operations).toBeVisible();
  await expect(page.locator("body")).toBeFocused();
  await page.keyboard.press("Tab");
  await expect(page.getByRole("link", { name: "BPMN Lean home", exact: true })).toBeFocused();
  await page.keyboard.press("Tab");
  await expect(navigation.getByRole("link", { name: "Work", exact: true })).toBeFocused();
  await operations.focus();
  await page.keyboard.press("Enter");
  await expect(page.getByRole("heading", { name: "Operations", level: 1 })).toBeFocused();
});

test("an incident that cannot be shown is told with its step and reason, and the list is not called empty @responsive", async ({ page }) => {
  await openIncidents(page, { incidents: FixtureIncidentCollectionState.Unsupported });
  const notices = page.getByRole("table", { name: "Open incidents that cannot be shown here" });
  await expect(notices).toContainText(operationsFixtureLabels.element);
  await expect(notices).toContainText("A Timer failed");
  await expect(page.getByText("No current incidents.")).toHaveCount(0);
  await assertNoOverflow(page.locator('[data-ui="incident-collection"]'), "incident collection with notices");
});

test("a held step is told with its reason and takes one more attempt after a warning @responsive", async ({ page }) => {
  const captured = await openIncidents(page, { incidents: FixtureIncidentCollectionState.Held });
  const held = page.getByRole("table", { name: "Held steps" });
  await expect(held).toContainText(operationsFixtureLabels.element);
  await expect(page.getByText("No current incidents.")).toHaveCount(0);
  await assertNoOverflow(page.locator('[data-ui="incident-collection"]'), "incident collection with a held step");

  const allow = held.getByRole("button", { name: "Allow one more attempt", exact: true });
  await allow.click();
  const dialog = page.getByRole("dialog");
  await expect(dialog).toContainText("calls the handler of the step again");
  await expect(dialog).toContainText("A handler that keeps its answers brings the same one until the kept one is repaired too.");
  await dialog.getByRole("button", { name: "Keep the step held" }).click();
  expect(captured.actions).toEqual([]);
  await allow.click();
  await dialog.getByRole("button", { name: "Allow one more attempt" }).click();
  await expect(held).toContainText("One more attempt is allowed");
  await expect(allow).toHaveCount(0);
  expect(captured.actions.map(({ body }) => JSON.parse(body) as unknown)).toMatchObject([
    { kind: "releaseHeldStep", heldStepId: { life: "life-000001", number: 1 } },
  ]);
});

test("steps no Worker has taken are told by handler as a minimum, and what is not known is said @responsive", async ({ page }) => {
  await openIncidents(page, { incidents: FixtureIncidentCollectionState.Untaken });
  const untaken = page.getByRole("table", { name: "Steps waiting for a Worker or a service" });
  await expect(untaken).toContainText(operationsFixtureLabels.element);
  await expect(untaken).toContainText("At least 4 steps in at least 2 Process instances");
  await expect(untaken).toContainText("This step's service is called again and again, but has not answered in time");
  await expect(untaken).toContainText("so this step need not be the cause.");
  await expect(untaken).toContainText("At least since");
  await expect(page.getByText("Whether a Worker has taken every step is not known for 1 Process instance")).toBeVisible();
  await expect(page.getByText("No current incidents.")).toHaveCount(0);
  await assertNoOverflow(page.locator('[data-ui="incident-collection"]'), "incident collection with untaken steps");
});

test("an instance with waiting steps is told with what a person can do, and the page is not called empty @responsive", async ({ page }) => {
  await openIncidents(page, { incidents: FixtureIncidentCollectionState.Waiting });
  const waiting = page.getByRole("region", { name: "Steps that are due and wait" });
  await expect(waiting).toContainText("“Transmit validated onboarding” was due on");
  await expect(waiting).toContainText("and waits, as do 2 other steps of this instance.");
  await expect(waiting).toContainText(`while ${operationsFixtureLabels.secondElement} and 41 other runs of steps have not finished. It goes on once they have finished.`);
  await expect(waiting).toContainText("It goes on by itself once the Signals that this instance sent earlier are delivered.");
  await expect(waiting).toContainText("It waits for earlier dates: it follows “Remind onboarding owner”.");
  await expect(waiting).toContainText("Which steps of this instance wait is not known.");
  await expect(waiting).toContainText("And 3 more instances have waiting steps and are not listed here.");
  await expect(waiting.getByRole("button", { name: `Open Process instance ${operationsFixtureLabels.process}` })).toBeVisible();
  await expect(page.getByText("No current incidents.")).toHaveCount(0);
  await assertNoOverflow(page.locator('[data-ui="incident-collection"]'), "incident collection with a waiting step");
});

test("an incomplete incident list names the instance it could not read and is not called empty @responsive", async ({ page }) => {
  await openIncidents(page, { incidents: FixtureIncidentCollectionState.Incomplete });
  const note = page.getByRole("region", { name: "This list is incomplete" });
  await expect(note).toContainText("Incidents, held steps, untaken steps and waiting steps of these Process instances may be missing:");
  await expect(note).toContainText("The state of 1 Process instance cannot be read, since");
  await expect(note.getByRole("table", { name: "Process instances that could not be read" })).toContainText("Its state cannot be read");
  await expect(page.getByText("No current incidents.")).toHaveCount(0);
  await assertNoOverflow(page.locator('[data-ui="incident-collection"]'), "incomplete incident collection");
});

test("a new instance is told in a line that goes by itself once its incident is there @responsive", async ({ page }) => {
  await openIncidents(page, { incidents: FixtureIncidentCollectionState.NewInstance });
  const line = page.getByText("Updating 1 Process instance. Some entries may have changed.");
  await expect(line).toBeVisible();
  await expect(page.getByRole("alert")).toHaveCount(0);
  await expect(page.getByText("Loading current incidents…")).toHaveCount(0);
  await expect(line).toHaveCount(0, { timeout: 15_000 });
  await expect(page.locator('[data-ui="incident-collection"]')).toContainText(operationsFixtureLabels.element);
});

test("what is left of an instance somebody acted on says that it may be over @responsive", async ({ page }) => {
  await openIncidents(page, { incidents: FixtureIncidentCollectionState.ActedOn });
  const owner = page.locator('[data-ui="incident-collection"]');
  await expect(page.getByRole("table", { name: "Current incidents" }).getByText("This incident may no longer be open.")).toHaveCount(1);
  await expect(page.getByRole("table", { name: "Held steps" }).getByText("This step may no longer be held.")).toHaveCount(1);
  await expect(page.locator('[data-ui="untaken-steps"]')).toContainText("The steps in 1 of these Process instances may no longer be waiting.");
  await assertNoOverflow(owner, "incident collection after an action");
});

test("an open incident list on which nothing waits is read again by itself, and says since when it could not be", async ({ page }) => {
  await page.clock.install();
  await openIncidents(page, { incidents: FixtureIncidentCollectionState.Empty });
  await expect(page.getByText("No current incidents.")).toBeVisible();
  const answers = { isAway: false };
  await page.route("**/api/v1/incidents", async (route) => {
    if (answers.isAway) await route.fulfill({ status: 503, json: { error: { code: "incidentSnapshotUnavailable", message: "The current incident snapshot is unavailable." } } });
    else await route.fulfill({ json: { incidents: [], lostRecords: 1 } });
  });
  const lost = page.getByText("The platform lost its record of 1 Process instance");
  const line = page.locator('[data-ui="not-read-again"]');
  // The next wait begins with each answer, so the time goes on until the page shows what the answer brings.
  const linesLater = async (): Promise<readonly number[]> => {
    await page.clock.fastForward(31_000);
    return [await lost.count(), await line.count()];
  };
  await expect.poll(linesLater).toEqual([1, 0]);
  answers.isAway = true;
  await expect.poll(linesLater).toEqual([1, 1]);
  await expect(line).toContainText("This list could not be read again since");
  await expect(page.getByRole("alert")).toHaveCount(0);
  answers.isAway = false;
  await expect.poll(linesLater).toEqual([1, 0]);
});

test("an incident list with old readings is read again until they are renewed @responsive", async ({ page }) => {
  await openIncidents(page, { incidents: FixtureIncidentCollectionState.AgedForNow });
  const line = page.locator('[data-ui="aged-readings"]');
  await expect(line).toContainText("Nothing has been read from the engine since");
  await expect(line).toHaveCount(0, { timeout: 15_000 });
  await expect(page.locator('[data-ui="incident-collection"]').getByRole("button", { name: /^View incident/u })).toHaveCount(2);
});

test("incident collection and full-width detail remain contained and focus-safe @responsive", async ({ page }) => {
  await openIncidents(page);
  const workspace = page.locator('[data-ui="operations-workspace"]');
  const collection = page.locator('[data-ui="incident-collection"]');
  const table = page.getByRole("table", { name: "Current incidents" });
  await expect(page.getByRole("heading", { name: "Current incidents" })).toBeVisible();
  await expect(table.getByRole("row")).toHaveCount(3);
  await expect(table).toContainText(operationsFixtureLabels.process);
  await expect(table).toContainText(operationsFixtureLabels.element);
  await expect(table).toContainText(operationsFixtureLabels.processModel);
  await expect(table.locator("tbody td").evaluateAll((cells) =>
    cells.flatMap((cell, index) =>
      getComputedStyle(cell).overflowWrap === "anywhere" ? [] : [index]
    )
  ), "every incident cell must wrap identifier-shaped content").resolves.toEqual([]);

  await assertNoOverflow(page.locator("html"), "document");
  await assertNoOverflow(page.locator("main"), "workspace");
  await assertNoOverflow(workspace, "Operations workspace");
  await assertNoOverflow(page.getByRole("tablist", { name: "Operations" }), "Operations tabs");
  await assertNoOverflow(collection, "incident collection");
  await assertNoOverflow(collection.locator('[data-ui="data-table-collection"]'), "incident table owner");
  const rows = table.getByRole("row");
  for (let index = 1; index < await rows.count(); index += 1) {
    await assertNoOverflow(rows.nth(index), `incident row ${index}`);
  }
  await assertOwnedActionsFit(collection);
  const selection = incidentSelection(page);
  await selection.click();
  const heading = page.getByRole("heading", {
    name: `Incident ${operationsFixtureLabels.element}`,
  });
  await expect(heading).toBeFocused();
  const detail = page.locator('[data-ui="incident-detail"]');
  await expect(detail).toContainText(operationsFixtureLabels.process);
  const detailTabs = page.getByRole("tablist", { name: "Incident detail" });
  await expect(detailTabs.getByRole("tab")).toHaveCount(3);
  await expect(detailTabs.getByRole("tab", { name: "Overview" })).toHaveAttribute(
    "aria-selected",
    "true",
  );
  const widths = await Promise.all([
    workspace.evaluate((element) => element.getBoundingClientRect().width),
    detail.evaluate((element) => element.getBoundingClientRect().width),
  ]);
  expect(widths[1], "detail must occupy the Operations content width").toBeGreaterThanOrEqual(
    widths[0] * 0.98,
  );
  await assertNoOverflow(detail, "incident detail");
  await assertNoOverflow(page.locator('[data-ui="incident-overview"]'), "incident overview");
  await assertOwnedActionsFit(page.locator('[data-ui="incident-overview"]'));

  await page.getByRole("button", { name: "Back to incidents" }).click();
  await expect(selection).toBeFocused();
});

test("incident Diagram shows a step in a called process on the diagram of that process's file, though the caller has a step with the same ID @responsive", async ({ page }) => {
  const drawn: string[] = [];
  page.on("request", (request) => { if (request.url().endsWith("/presentation")) drawn.push(new URL(request.url()).pathname); });
  await openIncidents(page, { incidents: FixtureIncidentCollectionState.Called });
  await page.getByRole("button", { name: `${operationsFixtureLabels.element} activation 1 generation 1` }).click();
  await page.getByRole("tab", { name: "Diagram" }).click();
  await waitForStableUi(page, { diagram: true });
  const detail = page.locator('[data-ui="incident-detail"]');
  await expect(detail).toContainText("The called process Payment, version 4, has a file of its own, shown here. The file is listed under Definitions as Payment, version 2.");
  await expect(page.getByLabel(`BPMN diagram for Payment, version 2, highlighting ${operationsFixtureLabels.element}`, { exact: true })).toBeVisible();
  await expect(detail.locator(`.djs-element[data-element-id="${operationsFixtureLabels.element}"].bpmn-platform-incident`)).toHaveCount(1);
  expect(new Set(drawn)).toEqual(new Set(["/api/v1/definitions/Payment/versions/2/presentation"]));
  await assertNoOverflow(detail, "Diagram of a called file");
});

test("incident Diagram shows the exact highlighted element and reduced motion @responsive", async ({ page }) => {
  await openIncident(page);
  await page.getByRole("tab", { name: "Diagram" }).click();
  await waitForStableUi(page, { diagram: true });
  const detail = page.locator('[data-ui="incident-detail"]');
  const diagramSurface = page.locator('[data-ui="definition-diagram-surface"]');
  await expect(diagramSurface).toBeVisible();
  await expect(page.getByLabel(
    `BPMN diagram for ${operationsFixtureLabels.processModel}, version 1, highlighting ${operationsFixtureLabels.element}`,
    { exact: true },
  )).toBeVisible();
  await expect(diagramSurface.locator(
    `.djs-element[data-element-id="${operationsFixtureLabels.element}"].bpmn-platform-incident`,
  )).toHaveCount(1);
  await expect(diagramSurface.getByText("Generated layout", { exact: true })).toBeVisible();
  await expect(diagramSurface.getByText("Derived presentation copy, not admitted source.")).toBeVisible();
  await assertNoOverflow(detail, "Diagram detail");
  await assertNoOverflow(diagramSurface, "Diagram surface");
  await assertOwnedActionsFit(diagramSurface);

  expect(await page.evaluate(() => matchMedia("(prefers-reduced-motion: reduce)").matches))
    .toBe(true);
  const motion = await page.getByRole("tablist", { name: "Incident detail" }).evaluate(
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

test("Cancel confirmation is safe, dismissible, and retains processClosed rejection", async ({ page }) => {
  await openIncident(page);
  const cancel = page.getByRole("button", { name: "Cancel Process", exact: true });
  await cancel.focus();
  await cancel.click();
  const dialog = page.getByRole("dialog", { name: "Cancel root Process?" });
  await expect(dialog).toBeVisible();
  await expect(dialog.getByRole("button", { name: "Keep Process running" })).toBeFocused();
  await assertNoOverflow(dialog, "Cancel dialog");
  await assertOwnedActionsFit(dialog);
  await page.keyboard.press("Escape");
  await expect(dialog).toHaveCount(0);
  await expect(cancel).toBeFocused();

  await cancel.click();
  await dialog.getByRole("button", { name: "Cancel root Process" }).click();
  const rejected = page.getByRole("status").filter({
    hasText: "Rejected, no longer current. The root Process is cancelled.",
  });
  await expect(rejected).toBeFocused();
  await expect(page.getByText(
    "Return to Incidents to refresh the complete current snapshot.",
    { exact: true },
  )).toBeVisible();
  await expect(page.getByRole("button", { name: "Cancel Process", exact: true })).toHaveCount(0);
});

test("pending Retry blocks duplicates and returns focus after commitment", async ({ page }) => {
  await openIncident(page, { actions: FixtureIncidentActionState.Pending });
  const retry = page.getByRole("button", { name: "Retry", exact: true });
  await retry.click({ noWaitAfter: true });
  const pending = page.getByRole("status").filter({ hasText: "Retry pending." });
  await expect(pending).toBeFocused();
  await expect(retry).toBeDisabled();
  await expect(page.getByRole("heading", { name: "Current incidents" })).toBeFocused();
});

test("a repeated Retry says first that the handler runs again, and names the later generation @responsive", async ({ page }) => {
  const capture = await openIncident(page);
  const warning = page.getByText(
    "This step failed again after an earlier Retry. Another Retry calls its handler again, and anything the handler writes outside this Process can be written again.",
    { exact: true },
  );
  await expect(warning).toHaveCount(0);
  await page.getByRole("button", { name: "Back to incidents" }).click();
  await page.getByRole("button", {
    name: `View incident ${operationsFixtureLabels.secondProcess} ${operationsFixtureLabels.secondElement} activation 1 generation 2`,
  }).click();
  await expect(warning).toBeVisible();
  const overview = page.locator('[data-ui="incident-overview"]');
  await assertNoOverflow(overview, "repeated incident overview");
  await assertOwnedActionsFit(overview);
  const retry = page.getByRole("button", { name: "Retry", exact: true });
  await expect(retry).toHaveAccessibleDescription(await warning.innerText());
  await retry.click();
  await expect(page.getByRole("heading", { name: "Current incidents" })).toBeFocused();
  expect(capture.actions.map(({ body }) => JSON.parse(body).incidentId.generation)).toEqual([2]);
});

test("response-loss Retry keeps exact public bytes and private facts absent", async ({ page }) => {
  const consoleMessages: string[] = [];
  page.on("console", (message) => { consoleMessages.push(message.text()); });
  const capture = await openIncident(page, {
    actions: FixtureIncidentActionState.RetryResponseLoss,
  });
  await page.getByRole("button", { name: "Retry", exact: true }).click();
  const transportFailure = page.getByRole("status").filter({
    hasText: "Retry outcome is unknown after a transport failure.",
  });
  await expect(transportFailure).toBeFocused();

  const exactRetry = page.getByRole("button", { name: "Submit Retry again" });
  await exactRetry.click();
  const indeterminate = page.getByRole("status").filter({
    hasText: "the platform goes on sending it by itself, at the latest after its next start at which the engine answers. Other Retries and permissions for this Process instance may go first.",
  });
  await expect(indeterminate).toBeFocused();
  await page.getByRole("button", { name: "Submit Retry again" }).click();
  await expect(page.getByRole("heading", { name: "Current incidents" })).toBeFocused();

  expect(capture.actions).toHaveLength(3);
  expect(new Set(capture.actions.map(({ url }) => url)).size).toBe(1);
  expect(new Set(capture.actions.map(({ body }) => body)).size).toBe(1);

  await page.getByRole("tab", { name: "Action history" }).click();
  await expect(page.getByRole("heading", { name: "Action history" })).toBeVisible();
  const publicBrowserState = await page.evaluate(() => ({
    dom: document.documentElement.outerHTML,
    forms: Array.from(document.forms, (form) => ({
      data: Array.from(new FormData(form).entries()),
      fields: Array.from(form.elements, (element) => ({
        name: element instanceof HTMLInputElement || element instanceof HTMLSelectElement
          ? element.name
          : "",
        value: element instanceof HTMLInputElement || element instanceof HTMLSelectElement
          ? element.value
          : "",
      })),
    })),
    history: { state: history.state, url: location.href },
    storage: {
      local: Object.fromEntries(Object.entries(localStorage)),
      session: Object.fromEntries(Object.entries(sessionStorage)),
    },
  }));
  expect(privateSurfaceFindings({
    browser: publicBrowserState,
    console: consoleMessages,
    publicTransport: capture.actions,
  })).toEqual([]);
});

test("a Retry nobody can tell the outcome of any more ends as unknown and leaves the step open to a new one", async ({ page }) => {
  const capture = await openIncident(page, { actions: FixtureIncidentActionState.OutcomeUnknown });
  await page.getByRole("button", { name: "Retry", exact: true }).click();
  await page.getByRole("button", { name: "Submit Retry again" }).click();
  const actionId = decodeURIComponent(new URL(capture.actions[0]!.url).pathname.split("/").at(-1)!);
  const unknown = page.getByRole("status").filter({
    hasText: `The outcome of Retry action ${actionId} on generation 1 is unknown. The engine's answer was lost and is no longer held, so the action may have taken effect. Look at the step's current state. This incident is still current.`,
  });
  await expect(unknown).toBeFocused();
  await expect(page.getByRole("button", { name: "Submit Retry again" })).toHaveCount(0);
  await expect(page.getByRole("button", { name: "Back to incidents" })).toBeEnabled();
  await page.getByRole("button", { name: "Retry", exact: true }).click();
  await expect.poll(() => new Set(capture.actions.map(({ url }) => url)).size).toBe(2);
});

test("top history filtering and paging preserve incident context @responsive", async ({ page }) => {
  await openOperations(page, { audit: FixtureIncidentAuditState.Loading });
  await page.getByRole("tab", { name: "Action history" }).click();
  const audit = page.getByRole("region", { name: "Action history", exact: true });
  const incidents = audit.getByRole("region", { name: "Operator actions", exact: true });
  await expect(incidents.getByRole("status")).toHaveText("Loading operator actions…");
  await expect(incidents).toContainText("Recorded operator actions do not indicate whether an incident is still current.");
  await expect(incidents.getByRole("table", { name: "Operator actions" })).toBeVisible();
  await audit.getByLabel("Activity type").selectOption("incidents");
  await audit.getByLabel("Process instance ID", { exact: true }).fill(operationsFixtureLabels.process);
  await audit.getByRole("button", { name: "Apply filters" }).click();
  await incidents.getByRole("button", { name: "Load more operator actions" }).click();
  await expect(incidents.getByRole("status")).toBeFocused();
  await expect(incidents.getByRole("status")).toHaveText("2 recorded events shown.");
  await assertNoOverflow(audit, "top history");
  await assertNoOverflow(audit.locator("form"), "history filters");
  const rows = incidents.getByRole("table").getByRole("row");
  for (let index = 1; index < await rows.count(); index += 1) {
    await assertNoOverflow(rows.nth(index), `history row ${index}`);
  }
  await assertOwnedActionsFit(audit);
});

for (const stateCase of [{
  name: "loading",
  state: FixtureIncidentCollectionState.Loading,
  role: "status",
  message: "Loading current incidents…",
}, {
  name: "empty",
  state: FixtureIncidentCollectionState.Empty,
  role: null,
  message: "No current incidents.",
}, {
  name: "error",
  state: FixtureIncidentCollectionState.Error,
  role: "alert",
  message: "The incident request could not be completed.",
}, {
  name: "unavailable",
  state: FixtureIncidentCollectionState.Unavailable,
  role: "alert",
  message: "The current incident snapshot is unavailable.",
}] as const) {
  test(`${stateCase.name} incident snapshots are explicit`, async ({ page }) => {
    await openOperations(page, { incidents: stateCase.state });
    await page.getByRole("tab", { name: "Incidents" }).click();
    const owner = page.locator('[data-ui="incident-collection"]');
    const target = stateCase.role === null
      ? owner.getByText(stateCase.message, { exact: true })
      : owner.getByRole(stateCase.role).filter({ hasText: stateCase.message });
    await expect(target).toBeVisible();
    await assertNoOverflow(owner, `${stateCase.name} incident state`);
  });
}

test("an old and long incident list says how old it is and how much of it is shown @responsive", async ({ page }) => {
  await openIncidents(page, { incidents: FixtureIncidentCollectionState.Aged });
  const owner = page.locator('[data-ui="incident-collection"]');
  await expect(owner.locator('[data-ui="aged-readings"]')).toContainText("1 of 512 open Process instances was read some time ago, the oldest at");
  await expect(owner.locator('[data-ui="omitted-entries"]')).toContainText("2 of 42 incidents are shown.");
  await expect(owner.getByRole("button", { name: /^View incident/u })).toHaveCount(2);
  await expect(owner.getByRole("alert")).toHaveCount(0);
  await assertNoOverflow(owner, "aged incident collection");
});

test("reading the incidents again moves nothing that can be pressed", async ({ page }) => {
  await openOperations(page);
  await page.getByRole("tab", { name: "Incidents" }).click();
  const owner = page.locator('[data-ui="incident-collection"]');
  const row = owner.getByRole("button", { name: /^View incident/u }).first();
  const reading = owner.getByRole("status").filter({ hasText: "Loading current incidents…" });
  await expect(row).toBeVisible();
  await page.waitForLoadState("networkidle");
  await expect(reading).toHaveCount(0);
  const settled = await row.boundingBox();
  const held = Promise.withResolvers<void>();
  await page.route("**/api/v1/incidents", async (route) => {
    await held.promise;
    await route.fallback();
  });
  try {
    await page.getByRole("tab", { name: "Process instances" }).click();
    await page.getByRole("tab", { name: "Incidents" }).click();
    await expect(reading).toBeVisible();
    expect(await row.boundingBox()).toEqual(settled);
  } finally { held.resolve(); }
  await expect(reading).toHaveCount(0);
  expect(await row.boundingBox()).toEqual(settled);
});

test("an empty incident snapshot is not told again after a failed reading before the next one answers", async ({ page }) => {
  await openOperations(page, { incidents: FixtureIncidentCollectionState.Empty });
  const owner = page.locator('[data-ui="incident-collection"]');
  const incidents = page.getByRole("tab", { name: "Incidents" });
  const others = page.getByRole("tab", { name: "Process instances" });
  const none = owner.getByText("No current incidents.", { exact: true });
  await incidents.click();
  await expect(none).toBeVisible();
  let fails = true;
  const held = Promise.withResolvers<void>();
  await page.route("**/api/v1/incidents", async (route) => {
    if (fails) return route.abort("connectionreset");
    await held.promise;
    return route.fallback();
  });
  await others.click();
  await incidents.click();
  await expect(owner.getByRole("alert")).toBeVisible();
  await expect(none).toHaveCount(0);
  fails = false;
  try {
    await others.click();
    await incidents.click();
    await expect(owner.getByRole("status").filter({ hasText: "Loading current incidents…" })).toBeVisible();
    await expect(owner.getByRole("alert")).toBeVisible();
    await expect(none).toHaveCount(0);
  } finally { held.resolve(); }
  await expect(none).toBeVisible();
  await expect(owner.getByRole("alert")).toHaveCount(0);
});

test("empty and error audit states are explicit", async ({ browser }) => {
  for (const stateCase of [{
    state: FixtureIncidentAuditState.Empty,
    role: null,
    message: "No operator actions match these filters.",
  }, {
    state: FixtureIncidentAuditState.Error,
    role: "alert",
    message: "Incident audit is unavailable.",
  }] as const) {
    const page = await browser.newPage();
    await page.emulateMedia({ reducedMotion: "reduce" });
    await openOperations(page, { audit: stateCase.state });
    await page.getByRole("tab", { name: "Action history" }).click();
    const audit = page.getByRole("region", { name: "Action history", exact: true });
    const target = stateCase.role === null
      ? audit.getByText(stateCase.message, { exact: true })
      : audit.getByRole(stateCase.role).filter({ hasText: stateCase.message });
    await expect(target).toBeVisible();
    await assertNoOverflow(audit, "explicit audit state");
    await page.close();
  }
});

async function openOperations(
  page: import("@playwright/test").Page,
  options: OperationsFixtureOptions = {},
) {
  const capture = await installOperationsApiFixtures(page, options);
  await page.goto("/");
  await page.getByRole("link", { name: "Operations", exact: true }).click();
  await expect(page.getByRole("heading", { name: "Operations", level: 1 })).toBeVisible();
  return capture;
}

async function openIncidents(
  page: import("@playwright/test").Page,
  options: OperationsFixtureOptions = {},
) {
  const capture = await openOperations(page, options);
  await page.getByRole("tab", { name: "Incidents" }).click();
  await expect(page.locator('[data-ui="incident-collection"]')).toBeVisible();
  return capture;
}

async function openIncident(
  page: import("@playwright/test").Page,
  options: OperationsFixtureOptions = {},
) {
  const capture = await openIncidents(page, options);
  await incidentSelection(page).click();
  await expect(page.locator('[data-ui="incident-detail"]')).toBeVisible();
  return capture;
}

function incidentSelection(page: import("@playwright/test").Page) {
  return page.getByRole("button", {
    name: `View incident ${operationsFixtureLabels.process} ${operationsFixtureLabels.element} activation 1 generation 1`,
  });
}

async function assertNoOverflow(
  locator: import("@playwright/test").Locator,
  label: string,
) {
  const findings = await horizontalOverflowFindings(locator);
  expect(findings, `${label} must not scroll horizontally`).toEqual([]);
}

const forbiddenPrivateSurface = [
  /locator/iu,
  /workflow[\s_-]*id/iu,
  /run[\s_-]*id/iu,
  /task[\s_-]*queue/iu,
  /event[\s_-]*history/iu,
  /activity[\s_-]*attempt/iu,
  /retry[\s_-]*count/iu,
  /cause/iu,
  /exception/iu,
  /stack(?:[\s_-]*trace)?/iu,
  /transport[\s_-]*command[\s_-]*payload/iu,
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
