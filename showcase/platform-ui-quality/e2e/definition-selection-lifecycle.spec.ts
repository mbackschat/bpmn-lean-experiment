import { expect, test } from "@playwright/test";
import type { Page } from "@playwright/test";
import { fileURLToPath } from "node:url";
import { buildProcessShowcaseCatalog } from "../../../scripts/rc-showcase-catalog.ts";
import { installPublicApiFixtures } from "./fixtures.ts";

const definition = {
  processId: "Process_Responsive_Human_Work_Review", version: 7,
  source: { kind: "bpmnSource", id: "responsive-human-work-review.bpmn", sha256: "a".repeat(64), byteLength: 815, declaredEncoding: "UTF-8", decodedAs: "UTF-8" },
  semanticProfile: "cibseven-2.2.0",
  sourceOverlay: null,
  startCapabilities: { messageStarts: [], timerStarts: [] },
};

async function openDefinitions(page: Page): Promise<void> {
  await page.goto("/");
  await page.getByRole("navigation", { name: "Primary navigation" }).getByRole("link", { name: "Definitions", exact: true }).click();
  await expect(page.getByRole("combobox", { name: "Version", exact: true })).toHaveValue("7");
}

test("Add BPMN uses a modal with explicit dismissal and focus return @responsive", async ({ page }) => {
  await installPublicApiFixtures(page);
  await openDefinitions(page);
  const add = page.getByRole("button", { name: "Add BPMN definition", exact: true });
  const selection = page.getByRole("region", { name: "Definition selection", exact: true });
  await expect(selection.getByRole("button", { name: "Add BPMN definition", exact: true })).toHaveCount(0);
  const alternative = page.getByRole("region", { name: "Add a new definition", exact: true });
  await expect(alternative.getByRole("button", { name: "Add BPMN definition", exact: true })).toBeVisible();
  const selectionBounds = (await selection.boundingBox())!;
  expect((await alternative.boundingBox())!.y - selectionBounds.y - selectionBounds.height).toBeGreaterThanOrEqual(16);
  const dialog = page.getByRole("dialog", { name: "Add BPMN definition", exact: true });
  await add.click();
  await expect(dialog).toBeVisible();
  await expect(dialog.getByLabel("BPMN XML file")).toBeFocused();
  await dialog.getByRole("button", { name: "Deploy definition", exact: true }).focus();
  await page.keyboard.press("Tab");
  await expect(dialog.getByLabel("BPMN XML file")).toBeFocused();
  const box = (await dialog.boundingBox())!;
  expect(box.width).toBeLessThan(page.viewportSize()!.width);
  expect(box.height).toBeLessThan(page.viewportSize()!.height);
  await page.keyboard.press("Escape");
  await expect(dialog).toHaveCount(0);
  await expect(add).toBeFocused();
  await add.click();
  await dialog.getByRole("button", { name: "Cancel", exact: true }).click();
  await expect(dialog).toHaveCount(0);
  await expect(add).toBeFocused();
  await add.click();
  await page.mouse.click(5, 5);
  await expect(dialog).toHaveCount(0);
  await expect(add).toBeFocused();
});

test("deployment modal keeps errors and input visible and closes only after success", async ({ page }) => {
  await installPublicApiFixtures(page);
  const pending = Promise.withResolvers<void>();
  const requested = Promise.withResolvers<void>();
  let deployments = 0;
  await page.route("**/api/v1/definitions?*", async (route) => {
    deployments++;
    if (deployments === 1) {
      requested.resolve();
      await pending.promise;
      await route.fulfill({ status: 503, json: { error: { code: "internalFailure", message: "Deployment unavailable. Try again." } } });
    } else await route.fulfill({ status: 201, json: { status: "deployed", definition, notices: [], historyDays: { kind: "none" }, timerStart: null } });
  });
  await openDefinitions(page);
  const add = page.getByRole("button", { name: "Add BPMN definition", exact: true });
  await add.click();
  const dialog = page.getByRole("dialog", { name: "Add BPMN definition", exact: true });
  await dialog.getByLabel("BPMN XML file").setInputFiles({ name: "review.bpmn", mimeType: "application/xml", buffer: Buffer.from("<definitions/>") });
  await dialog.getByLabel("Semantic profile ID").fill(definition.semanticProfile);
  await dialog.getByRole("button", { name: "Deploy definition", exact: true }).click();
  await requested.promise;
  try {
    await expect(dialog.getByRole("button", { name: "Cancel", exact: true })).toBeDisabled();
    await page.keyboard.press("Escape");
    await expect(dialog).toBeVisible();
    await expect(dialog.getByRole("status")).toContainText("Deploying");
  } finally { pending.resolve(); }
  await expect(dialog.getByRole("alert")).toContainText("Deployment unavailable");
  await expect(dialog.getByLabel("Semantic profile ID")).toHaveValue(definition.semanticProfile);
  await expect(dialog.getByLabel("BPMN XML file")).toHaveValue(/review.bpmn$/);
  await dialog.getByRole("button", { name: "Deploy definition", exact: true }).click();
  await expect(dialog).toHaveCount(0);
  await expect(page.getByText("Admitted and deployed", { exact: true })).toBeVisible();
  await expect(add).toBeFocused();
  expect(deployments).toBe(2);
});

test("latest definition selection wins over delayed version requests", async ({ page }) => {
  await installPublicApiFixtures(page);
  const second = { ...definition, processId: "Process_Second" };
  const third = { ...definition, processId: "Process_Third" };
  await page.route("**/api/v1/definitions", (route) => route.fulfill({ json: { definitions: [definition, second, third] } }));
  const pending = Promise.withResolvers<void>();
  const requested = Promise.withResolvers<void>();
  await page.route("**/Process_Second/versions", async (route) => {
    requested.resolve();
    await pending.promise;
    await route.fulfill({ json: { processId: second.processId, versions: [second] } });
  });
  await page.route("**/Process_Third/versions", (route) => route.fulfill({ json: { processId: third.processId, versions: [third] } }));
  await openDefinitions(page);
  const selection = page.getByRole("combobox", { name: "Definition", exact: true });
  await selection.selectOption(second.processId);
  await requested.promise;
  await selection.selectOption(third.processId);
  await expect(selection).toHaveValue(third.processId);
  const response = page.waitForResponse("**/Process_Second/versions");
  pending.resolve();
  await response;
  await page.waitForLoadState("networkidle");
  await expect(selection).toHaveValue(third.processId);
});

test("pending definition selection cannot reselect the preceding definition through its versions", async ({ page }) => {
  await installPublicApiFixtures(page);
  const second = { ...definition, processId: "Process_Second", version: 2 };
  await page.route("**/api/v1/definitions", (route) => route.fulfill({ json: { definitions: [definition, second] } }));
  const pending = Promise.withResolvers<void>();
  const requested = Promise.withResolvers<void>();
  await page.route("**/Process_Second/versions", async (route) => {
    requested.resolve();
    await pending.promise;
    await route.fulfill({ json: { processId: second.processId, versions: [second] } });
  });
  await openDefinitions(page);
  const selection = page.getByRole("combobox", { name: "Definition", exact: true });
  const versions = page.getByRole("combobox", { name: "Version", exact: true });
  try {
    await selection.selectOption(second.processId);
    await requested.promise;
    await expect(page).toHaveURL(/process=Process_Second/);
    await expect(versions).toBeDisabled();
    await expect(versions.getByRole("option", { name: "Version 7", exact: true })).toHaveCount(0);
    await expect(page.getByRole("button", { name: /^Start version/u })).toHaveCount(0);
    pending.resolve();
    await expect(selection).toHaveValue(second.processId);
    await expect(versions).toHaveValue("2");
    await expect(versions).toBeEnabled();
    await expect(page.getByRole("button", { name: "Start version 2", exact: true })).toBeVisible();
  } finally { pending.resolve(); }
});

test("same exact definition selection preserves an in-flight return refresh", async ({ page }) => {
  await installPublicApiFixtures(page);
  await openDefinitions(page);
  const refreshing = page.getByRole("status").filter({ hasText: "Refreshing definitions" });
  await expect(refreshing).toHaveCount(0);
  const selectedUrl = page.url();
  const pending = Promise.withResolvers<void>();
  const requested = Promise.withResolvers<void>();
  await page.route("**/api/v1/definitions", async (route) => {
    requested.resolve();
    await pending.promise;
    await route.fulfill({ json: { definitions: [definition] } });
  });
  const navigation = page.getByRole("navigation", { name: "Primary navigation" });
  await navigation.getByRole("link", { name: "About", exact: true }).click();
  await navigation.getByRole("link", { name: "Definitions", exact: true }).click();
  await requested.promise;
  try {
    await expect(refreshing).toBeVisible();
    await page.getByRole("combobox", { name: "Definition", exact: true }).selectOption(definition.processId);
    const response = page.waitForResponse("**/api/v1/definitions");
    pending.resolve();
    await response;
    const versions = page.getByRole("combobox", { name: "Version", exact: true });
    await expect(versions).toBeEnabled();
    await expect(versions).toHaveValue("7");
    await expect(refreshing).toHaveCount(0);
    await expect(page.getByRole("button", { name: "Start version 7", exact: true })).toBeVisible();
    await expect(page).toHaveURL(selectedUrl);
  } finally { pending.resolve(); }
});

test("opening the definitions reads and draws the diagram of the selected version once", async ({ page }) => {
  await installPublicApiFixtures(page);
  let presentations = 0;
  page.on("request", (request) => { if (request.url().endsWith("/presentation")) presentations += 1; });
  await openDefinitions(page);
  await expect(page.locator('[data-ui="definition-diagram-surface"]')).toHaveAttribute("data-diagram-status", "ready");
  await page.waitForLoadState("networkidle");
  expect(presentations).toBe(1);
});

test("same exact definition selection preserves settled version choices", async ({ page }) => {
  await installPublicApiFixtures(page);
  await openDefinitions(page);
  const refreshing = page.getByRole("status").filter({ hasText: "Refreshing definitions" });
  await expect(refreshing).toHaveCount(0);
  const selectedUrl = page.url();
  await page.getByRole("combobox", { name: "Definition", exact: true }).selectOption(definition.processId);
  const versions = page.getByRole("combobox", { name: "Version", exact: true });
  await expect(versions).toBeEnabled();
  await expect(versions).toHaveValue("7");
  await expect(refreshing).toHaveCount(0);
  await expect(page.getByRole("button", { name: "Start version 7", exact: true })).toBeVisible();
  await expect(page).toHaveURL(selectedUrl);
});

test("another version or process asks before it takes a half-filled start away, and whoever stays still has it", async ({ page }) => {
  await installPublicApiFixtures(page);
  const newer = { ...definition, version: 8 };
  const other = { ...definition, processId: "Process_Other" };
  await page.route("**/api/v1/definitions", (route) => route.fulfill({ json: { definitions: [newer, other] } }));
  await page.route("**/Process_Responsive_Human_Work_Review/versions", (route) => route.fulfill({ json: { processId: definition.processId, versions: [definition, newer] } }));
  await page.route("**/Process_Other/versions", (route) => route.fulfill({ json: { processId: other.processId, versions: [other] } }));
  await page.goto(`/#/definitions?process=${definition.processId}&version=7`);
  const key = page.getByRole("region", { name: "Ready to start", exact: true }).getByLabel("Business key (optional)", { exact: true });
  const versions = page.getByRole("combobox", { name: "Version", exact: true });
  const processes = page.getByRole("combobox", { name: "Definition", exact: true });
  await key.fill("Order 4711");
  let [asked, goesOn] = [0, false];
  page.on("dialog", (question) => {
    asked += 1;
    void (goesOn ? question.accept() : question.dismiss());
  });
  await versions.selectOption("8");
  await expect.poll(() => asked).toBe(1);
  await expect(versions).toHaveValue("7");
  await processes.selectOption(other.processId);
  await expect.poll(() => asked).toBe(2);
  await expect(processes).toHaveValue(definition.processId);
  await expect(key).toHaveValue("Order 4711");
  goesOn = true;
  await versions.selectOption("8");
  await expect(page.getByRole("button", { name: "Start version 8", exact: true })).toBeVisible();
  await expect(key).toHaveValue("");
  await versions.selectOption("7");
  await expect(page.getByRole("button", { name: "Start version 7", exact: true })).toBeVisible();
  expect(asked).toBe(3);
});

test("start results stay with the exact version that was started", async ({ page }) => {
  await installPublicApiFixtures(page);
  const newer = { ...definition, version: 8 };
  await page.route("**/Process_Responsive_Human_Work_Review/versions", (route) => route.fulfill({ json: { processId: definition.processId, versions: [definition, newer] } }));
  const pending = Promise.withResolvers<void>();
  const requested = Promise.withResolvers<void>();
  const startIds: string[] = [];
  await page.route("**/versions/7/starts/*", async (route) => {
    startIds.push(new URL(route.request().url()).pathname);
    requested.resolve();
    await pending.promise;
    await route.fulfill({ status: 201, json: { status: "started", contentCompared: true, instance: { processInstanceId: "instance-version-7", definition } } });
  });
  await page.goto("/");
  await page.getByRole("navigation", { name: "Primary navigation" }).getByRole("link", { name: "Definitions", exact: true }).click();
  await page.getByRole("combobox", { name: "Version", exact: true }).selectOption("7");
  await page.getByRole("button", { name: "Start version 7" }).click();
  await requested.promise;
  await page.getByRole("combobox", { name: "Version", exact: true }).selectOption("8");
  await expect(page.getByRole("button", { name: "Start version 8" })).toBeVisible();
  const response = page.waitForResponse("**/versions/7/starts/*");
  pending.resolve();
  await response;
  await page.waitForLoadState("networkidle");
  await expect(page.getByTestId("started-instance-id")).toHaveCount(0);
  await expect(page.getByRole("button", { name: "Start version 8" })).toBeEnabled();
  // Nobody saw the answer, so the start stands open for its version, and the same values ask after it.
  await page.getByRole("combobox", { name: "Version", exact: true }).selectOption("7");
  await expect(page.getByText("no final answer for the start sent at", { exact: false })).toBeVisible();
  await page.getByRole("button", { name: "Start version 7" }).click();
  await expect(page.getByTestId("started-instance-id")).toHaveText("instance-version-7");
  expect(startIds).toHaveLength(2);
  expect(startIds[1]).toBe(startIds[0]);
});

test("a deployment that succeeded closes its form and shows its version while the lists cannot be read", async ({ page }) => {
  await installPublicApiFixtures(page);
  await openDefinitions(page);
  await page.route("**/api/v1/definitions", (route) => route.abort());
  await page.route("**/api/v1/definitions?*", (route) => route.fulfill({ status: 201, json: { status: "deployed", definition: { ...definition, version: 8 }, notices: [], historyDays: { kind: "none" }, timerStart: null } }));
  await page.getByRole("button", { name: "Add BPMN definition", exact: true }).click();
  const dialog = page.getByRole("dialog", { name: "Add BPMN definition", exact: true });
  await dialog.getByLabel("BPMN XML file").setInputFiles({ name: "review.bpmn", mimeType: "application/xml", buffer: Buffer.from("<definitions/>") });
  await dialog.getByLabel("Semantic profile ID").fill(definition.semanticProfile);
  await dialog.getByRole("button", { name: "Deploy definition", exact: true }).click();
  await expect(dialog).toHaveCount(0);
  await expect(page.getByText("Admitted and deployed", { exact: true })).toBeVisible();
  const versions = page.getByRole("combobox", { name: "Version", exact: true });
  await expect(versions).toHaveValue("8");
  await expect(versions.getByRole("option", { name: "Version 7", exact: true })).toHaveCount(1);
  await expect(page.locator('[data-ui="not-read-again"]')).toContainText("The list of definitions and versions could not be read again since", { timeout: 15_000 });
  await expect(versions).toHaveValue("8");
});

test("deployment keeps its exact returned version when a newer version is listed", async ({ page }) => {
  await installPublicApiFixtures(page);
  const newer = { ...definition, version: 8 };
  await page.route("**/Process_Responsive_Human_Work_Review/versions", (route) => route.fulfill({ json: { processId: definition.processId, versions: [definition, newer] } }));
  await page.route("**/api/v1/definitions?*", (route) => route.fulfill({ status: 201, json: { status: "deployed", definition, notices: [], historyDays: { kind: "none" }, timerStart: null } }));
  await page.goto("/");
  await page.getByRole("navigation", { name: "Primary navigation" }).getByRole("link", { name: "Definitions", exact: true }).click();
  await expect(page.getByRole("combobox", { name: "Version", exact: true })).toHaveValue("8");
  await page.getByText("Add BPMN definition", { exact: true }).click();
  await page.getByLabel("BPMN XML file").setInputFiles({ name: "review.bpmn", mimeType: "application/xml", buffer: Buffer.from("<definitions/>") });
  await page.getByLabel("Semantic profile ID").fill(definition.semanticProfile);
  await page.getByRole("button", { name: "Deploy definition", exact: true }).click();
  await expect(page.getByText("Admitted and deployed", { exact: true })).toBeVisible();
  await expect(page.getByRole("combobox", { name: "Version", exact: true })).toHaveValue("7");
});

test("failed next-version diagram never exposes the preceding diagram", async ({ page }) => {
  await installPublicApiFixtures(page);
  const older = { ...definition, version: 6 };
  await page.route("**/Process_Responsive_Human_Work_Review/versions", (route) => route.fulfill({ json: { processId: definition.processId, versions: [older, definition] } }));
  await page.route("**/versions/6/presentation", (route) => route.fulfill({ status: 404, json: { error: { code: "notFound", message: "No diagram presentation is available." } } }));
  await openDefinitions(page);
  await expect(page.locator(".djs-container")).toBeVisible();
  await page.getByRole("combobox", { name: "Version", exact: true }).selectOption("6");
  await expect(page.getByRole("alert")).toContainText("Diagram view is unavailable");
  await expect(page.locator(".djs-container")).not.toBeVisible();
});

test("a delayed route selection suppresses the preceding version's start action", async ({ page }) => {
  await installPublicApiFixtures(page);
  const older = { ...definition, version: 6 };
  await page.route("**/Process_Responsive_Human_Work_Review/versions", (route) => route.fulfill({ json: { processId: definition.processId, versions: [older, definition] } }));
  await openDefinitions(page);
  await expect(page.getByRole("button", { name: "Start version 7" })).toBeVisible();
  const pending = Promise.withResolvers<void>();
  const requested = Promise.withResolvers<void>();
  await page.route("**/Process_Responsive_Human_Work_Review/versions", async (route) => {
    requested.resolve();
    await pending.promise;
    await route.fulfill({ json: { processId: definition.processId, versions: [older, definition] } });
  });
  try {
    await page.getByRole("combobox", { name: "Version", exact: true }).selectOption("6");
    await requested.promise;
    await expect(page).toHaveURL(/version=6/);
    await expect(page.getByRole("button", { name: "Start version 7" })).toHaveCount(0);
    pending.resolve();
    await expect(page.getByRole("button", { name: "Start version 6" })).toBeVisible();
  } finally { pending.resolve(); }
});

enum GuidedStartDestination {
  Current = "current selection",
  Version = "another version",
  Definition = "another definition",
  Workspace = "another workspace",
  WorkspaceReturn = "workspace leave and return",
  CatalogReturn = "description leave and return",
}

for (const destination of Object.values(GuidedStartDestination)) {
  test(`guided Start response respects navigation ownership after ${destination}`, async ({ page }) => {
    await installPublicApiFixtures(page);
    const entries = await buildProcessShowcaseCatalog(fileURLToPath(new URL("../../../", import.meta.url)));
    const model = entries.find((entry) => entry.id === "external-service-recording")!;
    const startedDefinition = {
      ...definition, processId: "Prepared_Showcase", version: 3,
      source: { ...definition.source, sha256: model.sha256, byteLength: Buffer.byteLength(model.xml) },
      semanticProfile: model.profile,
    };
    const newer = { ...startedDefinition, version: 4 };
    const other = { ...startedDefinition, processId: "Another_Showcase" };
    await page.route("**/api/v1/definitions", (route) => route.fulfill({ json: { definitions: [newer, other] } }));
    await page.route("**/Prepared_Showcase/versions", (route) => route.fulfill({ json: { processId: startedDefinition.processId, versions: [startedDefinition, newer] } }));
    await page.route("**/Another_Showcase/versions", (route) => route.fulfill({ json: { processId: other.processId, versions: [other] } }));
    const pending = Promise.withResolvers<void>();
    const requested = Promise.withResolvers<void>();
    let starts = 0;
    await page.route("**/Prepared_Showcase/versions/3/starts/*", async (route) => {
      starts++;
      requested.resolve();
      await pending.promise;
      await route.fulfill({ status: 201, json: { status: "started", contentCompared: true, instance: { processInstanceId: "guided-instance", definition: startedDefinition } } });
    });
    await page.goto("/#/definitions?process=Prepared_Showcase&version=3");
    await expect(page.getByText("Automatic demonstration", { exact: true })).toBeVisible();
    await page.getByRole("button", { name: "Start version 3", exact: true }).click();
    await requested.promise;
    const navigation = page.getByRole("navigation", { name: "Primary navigation" });
    try {
      switch (destination) {
        case GuidedStartDestination.Version:
          await page.getByRole("combobox", { name: "Version", exact: true }).selectOption("4");
          await expect(page.getByRole("button", { name: "Start version 4", exact: true })).toBeVisible();
          break;
        case GuidedStartDestination.Definition:
          await page.getByRole("combobox", { name: "Definition", exact: true }).selectOption(other.processId);
          await expect(page.getByRole("region", { name: "Ready to start", exact: true })).toContainText("version 3");
          await expect(page).toHaveURL(/process=Another_Showcase/);
          break;
        case GuidedStartDestination.Workspace:
        case GuidedStartDestination.WorkspaceReturn:
          await navigation.getByRole("link", { name: "About", exact: true }).click();
          await expect(page).toHaveURL(/#\/about$/);
          if (destination === GuidedStartDestination.WorkspaceReturn) {
            await navigation.getByRole("link", { name: "Definitions", exact: true }).click();
            await expect(page.getByRole("button", { name: "Starting…", exact: true })).toBeVisible();
          }
          break;
        case GuidedStartDestination.CatalogReturn:
          await page.getByRole("link", { name: "Process description", exact: true }).click();
          await expect(page.getByRole("heading", { name: model.title, exact: true })).toBeVisible();
          await page.goBack();
          await expect(page.getByRole("button", { name: "Starting…", exact: true })).toBeVisible();
          break;
        case GuidedStartDestination.Current:
          break;
      }
      const selectedUrl = page.url();
      const response = page.waitForResponse("**/Prepared_Showcase/versions/3/starts/*");
      pending.resolve();
      await response;
      await page.waitForLoadState("networkidle");
      if (destination === GuidedStartDestination.Current) {
        await expect(page).toHaveURL(/#\/operations\?instance=guided-instance$/);
        // Back from the instance, the result stands there and the button is ready for another.
        await page.goBack();
        await expect(page.getByTestId("started-instance-id")).toHaveText("guided-instance");
        await expect(page.getByRole("button", { name: "Start version 3", exact: true })).toBeEnabled();
      } else {
        await expect(page).toHaveURL(selectedUrl);
        if (destination === GuidedStartDestination.Workspace) {
          await navigation.getByRole("link", { name: "Definitions", exact: true }).click();
        }
        if (destination === GuidedStartDestination.Version || destination === GuidedStartDestination.Definition) {
          await expect(page.getByTestId("started-instance-id")).toHaveCount(0);
        } else {
          await expect(page.getByTestId("started-instance-id")).toHaveText("guided-instance");
        }
      }
      expect(starts).toBe(1);
      if (destination === GuidedStartDestination.WorkspaceReturn) {
        // One more click starts one more instance.
        await page.getByRole("button", { name: "Start version 3", exact: true }).click();
        await expect(page).toHaveURL(/#\/operations\?instance=guided-instance$/);
        expect(starts).toBe(2);
      }
    } finally { pending.resolve(); }
  });
}
