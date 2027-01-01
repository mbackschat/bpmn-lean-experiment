import { expect, test } from "@playwright/test";
import type { Locator, Page } from "@playwright/test";

import { installPublicApiFixtures, waitForStableUi } from "./fixtures.ts";
import { assertOwnedActionsFit, horizontalOverflowFindings } from "./geometry.ts";

const definition = {
  processId: "Process_Responsive_Human_Work_Review", version: 7,
  source: { kind: "bpmnSource", id: "responsive-human-work-review.bpmn", sha256: "a".repeat(64), byteLength: 815, declaredEncoding: "UTF-8", decodedAs: "UTF-8" },
  semanticProfile: "cibseven-2.2.0",
  sourceOverlay: null,
  startCapabilities: { messageStarts: [], timerStarts: [] },
} as const;

const overlayId = "business-invoice-human-work-" + "exact-source-binding-".repeat(8);
const overlaySha256 = "b".repeat(64);
const overlayJson = '{"kind":"humanWorkSourceOverlay","version":1}';

async function openDefinitions(page: Page): Promise<void> {
  await page.goto("/#/definitions");
  await expect(page.getByRole("combobox", { name: "Version", exact: true })).toHaveValue("7");
  await expect(page.getByRole("button", { name: "Start version 7", exact: true })).toBeVisible();
}

async function fillDeployment(dialog: Locator): Promise<void> {
  await dialog.getByLabel("BPMN XML file", { exact: true }).setInputFiles({
    name: "business-invoice-review-with-an-exact-human-work-source-binding.bpmn",
    mimeType: "application/xml", buffer: Buffer.from("<definitions/>"),
  });
  await dialog.getByLabel("Semantic profile ID", { exact: true }).fill(definition.semanticProfile);
  await dialog.getByLabel("DMN files (optional)", { exact: true }).setInputFiles(["discount", "approval-limit"].map((name) => ({
    name: `business-invoice-review-with-an-exact-human-work-${name}.dmn`, mimeType: "application/xml", buffer: Buffer.from("<definitions/>"),
  })));
  await dialog.getByLabel("Source overlay JSON file (optional)", { exact: true }).setInputFiles({
    name: "business-invoice-review-with-an-exact-human-work-source-binding.json",
    mimeType: "application/json", buffer: Buffer.from(overlayJson),
  });
  await dialog.getByLabel("Source overlay ID", { exact: true }).fill(overlayId);
}

async function expectKeyboardFocus(control: Locator): Promise<void> {
  await expect(control).toBeFocused();
  await expect(control).toHaveCSS("outline-style", "solid");
  await expect(control).toHaveCSS("outline-width", "2px");
}

async function expectContainedControls(page: Page, owner: Locator): Promise<void> {
  expect(await horizontalOverflowFindings(page.locator("html"))).toEqual([]);
  expect(await horizontalOverflowFindings(owner)).toEqual([]);
  expect(await horizontalOverflowFindings(owner.locator("form, fieldset, label"))).toEqual([]);
  await assertOwnedActionsFit(owner);
  const tooShort = await owner.locator("button, input").evaluateAll((controls) =>
    controls.filter((control) => control.getBoundingClientRect().height < 44)
      .map((control) => control.getAttribute("aria-label") ?? control.getAttribute("name") ?? control.tagName));
  expect(tooShort).toEqual([]);
}

test("DMN and source overlay fields follow the modal keyboard loop and fit their owner @responsive", async ({ page }, testInfo) => {
  await installPublicApiFixtures(page);
  await openDefinitions(page);
  const add = page.getByRole("button", { name: "Add BPMN definition", exact: true });
  await add.focus();
  await page.keyboard.press("Enter");
  const dialog = page.getByRole("dialog", { name: "Add BPMN definition", exact: true });
  const source = dialog.getByLabel("BPMN XML file", { exact: true });
  const profile = dialog.getByLabel("Semantic profile ID", { exact: true });
  const timer = dialog.getByRole("combobox", { name: "Timer, if the process has one" });
  const overlay = dialog.getByLabel("Source overlay JSON file (optional)", { exact: true });
  const decisionFiles = dialog.getByLabel("DMN files (optional)", { exact: true });
  const id = dialog.getByLabel("Source overlay ID", { exact: true });
  const sha256 = dialog.getByLabel("Source overlay SHA-256", { exact: true });
  await expect(source).toBeFocused();
  await expect(timer).toHaveValue("");
  await expect(timer).toHaveAccessibleDescription(/^A held timer stays held/u);
  await expect(decisionFiles).toHaveValue("");
  await expect(overlay).toHaveValue("");
  await expect(id).toHaveValue("");
  await expect(sha256).toHaveValue("");
  for (const control of [profile, timer, decisionFiles, overlay, id, sha256,
    dialog.getByRole("button", { name: "Cancel", exact: true }),
    dialog.getByRole("button", { name: "Deploy definition", exact: true }), source]) {
    await page.keyboard.press("Tab");
    await expectKeyboardFocus(control);
  }
  await fillDeployment(dialog);
  await sha256.fill(overlaySha256);
  await waitForStableUi(page);
  await expectContainedControls(page, dialog);
  await expect(dialog).toBeInViewport({ ratio: 1 });
  await expect(dialog.getByRole("button", { name: "Deploy definition", exact: true })).toBeInViewport({ ratio: 1 });
  await page.screenshot({ path: testInfo.outputPath("source-overlay-form.png") });
  await page.keyboard.press("Escape");
  await expect(dialog).toHaveCount(0);
  await expect(add).toBeFocused();
});

test("a lost version is named above the button, fits the form and is restored under its number @responsive", async ({ page }) => {
  await installPublicApiFixtures(page);
  await page.route("**/api/v1/definitions/lost-versions", (route) => route.fulfill({ json: {
    versions: [9, 8].map((version) => ({
      processId: definition.processId, version, deployment: version + 20, sourceSha256: "c".repeat(64), semanticProfile: definition.semanticProfile,
      sourceOverlayId: overlayId, decisionFiles: ["d".repeat(64), "e".repeat(64)], current: version === 9,
    })),
    unreadableDeployments: [4],
  } }));
  const sent: string[] = [];
  await page.route("**/api/v1/definitions?*", async (route) => {
    sent.push(new URL(route.request().url()).searchParams.get("asVersion") ?? "none");
    await route.fulfill({ status: 201, json: { status: "deployed", definition, notices: [], timerStart: null } });
  });
  await openDefinitions(page);
  await page.getByRole("button", { name: "Add BPMN definition", exact: true }).click();
  const dialog = page.getByRole("dialog", { name: "Add BPMN definition", exact: true });
  const choice = dialog.getByRole("combobox", { name: "Store the file as", exact: true });
  await expect(choice).toHaveValue("");
  await expectContainedControls(page, dialog);
  await expect(dialog.getByRole("button", { name: "Deploy definition", exact: true })).toBeInViewport({ ratio: 1 });
  await fillDeployment(dialog);
  await dialog.getByLabel("Source overlay SHA-256", { exact: true }).fill(overlaySha256);
  await choice.selectOption({ label: `Restore as version 8 of ${definition.processId}` });
  await dialog.getByRole("button", { name: "Deploy definition", exact: true }).click();
  await expect(dialog).toBeHidden();
  expect(sent).toEqual(["8"]);
});

test("source overlay validation and failed deployment retain the complete draft and block pending edits", async ({ page }) => {
  await installPublicApiFixtures(page);
  const pending = Promise.withResolvers<void>();
  const requested = Promise.withResolvers<void>();
  const deployments: string[] = [];
  await page.route("**/api/v1/definitions?*", async (route) => {
    deployments.push(route.request().postData() ?? "");
    if (deployments.length === 1) {
      requested.resolve();
      await pending.promise;
      await route.fulfill({ status: 503, json: { error: { code: "internalFailure", message: "Overlay deployment unavailable. Try again." } } });
    } else {
      await route.fulfill({ status: 201, json: { status: "deployed", definition, notices: [], timerStart: null } });
    }
  });
  await openDefinitions(page);
  await page.getByRole("button", { name: "Add BPMN definition", exact: true }).click();
  const dialog = page.getByRole("dialog", { name: "Add BPMN definition", exact: true });
  const deploy = dialog.getByRole("button", { name: "Deploy definition", exact: true });
  await fillDeployment(dialog);
  await deploy.click();
  await expect(dialog.getByRole("alert")).toHaveText("Supply the source overlay file, ID and SHA-256 together.");
  expect(deployments).toEqual([]);
  await dialog.getByLabel("Source overlay SHA-256", { exact: true }).fill(overlaySha256);
  const overlay = dialog.getByLabel("Source overlay JSON file (optional)", { exact: true });
  const id = dialog.getByLabel("Source overlay ID", { exact: true });
  const sha256 = dialog.getByLabel("Source overlay SHA-256", { exact: true });
  for (const invalid of [
    { bytes: Buffer.alloc(0), id: overlayId, sha256: overlaySha256,
      error: "Choose a nonempty source overlay file of at most 65536 bytes." },
    { bytes: Buffer.alloc(65_537), id: overlayId, sha256: overlaySha256,
      error: "Choose a nonempty source overlay file of at most 65536 bytes." },
    { bytes: Buffer.from(overlayJson), id: "🚀".repeat(257), sha256: overlaySha256,
      error: "Source overlay ID must contain 1–256 well-formed Unicode characters." },
    { bytes: Buffer.from(overlayJson), id: overlayId, sha256: overlaySha256.toUpperCase(),
      error: "Source overlay SHA-256 must contain exactly 64 lowercase hexadecimal characters." },
  ]) {
    await overlay.setInputFiles({ name: "invalid-source-overlay.json", mimeType: "application/json", buffer: invalid.bytes });
    await id.fill(invalid.id);
    await sha256.fill(invalid.sha256);
    await deploy.click();
    await expect(dialog.getByRole("alert")).toHaveText(invalid.error);
    expect(deployments).toEqual([]);
    await expect(dialog).toBeVisible();
    await expect(dialog.getByLabel("BPMN XML file", { exact: true })).toHaveValue(/exact-human-work-source-binding.bpmn$/u);
    await expect(dialog.getByLabel("Semantic profile ID", { exact: true })).toHaveValue(definition.semanticProfile);
    await expect(overlay).toHaveValue(/invalid-source-overlay.json$/u);
    expect(await overlay.evaluate((input: HTMLInputElement) => input.files?.[0]?.size)).toBe(invalid.bytes.length);
    await expect(id).toHaveValue(invalid.id);
    await expect(sha256).toHaveValue(invalid.sha256);
    await expect(deploy).toBeEnabled();
  }
  await fillDeployment(dialog);
  await sha256.fill(overlaySha256);
  await deploy.click();
  await requested.promise;
  try {
    for (const label of ["BPMN XML file", "Semantic profile ID", "DMN files (optional)", "Source overlay JSON file (optional)", "Source overlay ID", "Source overlay SHA-256"]) {
      await expect(dialog.getByLabel(label, { exact: true })).toBeDisabled();
    }
    await expect(deploy).toBeDisabled();
    await expect(dialog.getByRole("button", { name: "Cancel", exact: true })).toBeDisabled();
    await page.keyboard.press("Enter");
    await page.keyboard.press("Space");
    await page.keyboard.press("Escape");
    await expect(dialog).toBeVisible();
    await expect(dialog.getByRole("status")).toContainText("Deploying");
    expect(deployments).toHaveLength(1);
  } finally { pending.resolve(); }
  await expect(dialog.getByRole("alert")).toContainText("Overlay deployment unavailable");
  await expect(dialog.getByLabel("BPMN XML file", { exact: true })).toHaveValue(/exact-human-work-source-binding.bpmn$/u);
  await expect(dialog.getByLabel("Source overlay JSON file (optional)", { exact: true })).toHaveValue(/exact-human-work-source-binding.json$/u);
  await expect(dialog.getByLabel("Semantic profile ID", { exact: true })).toHaveValue(definition.semanticProfile);
  await expect(dialog.getByLabel("Source overlay ID", { exact: true })).toHaveValue(overlayId);
  await expect(dialog.getByLabel("Source overlay SHA-256", { exact: true })).toHaveValue(overlaySha256);
  await expect(dialog.getByLabel("Source overlay ID", { exact: true })).toBeEnabled();
  await deploy.click();
  await expect(dialog).toHaveCount(0);
  expect(deployments).toHaveLength(2);
  for (const body of deployments) {
    expect(body.match(/name="dmn"/gu)).toHaveLength(2);
    expect(body).toContain(overlayJson);
    expect(body).toContain(overlayId);
    expect(body).toContain(overlaySha256);
  }
});

test("explicit String rows start empty, use keyboard focus and fit their owner @responsive", async ({ page }, testInfo) => {
  await installPublicApiFixtures(page);
  await openDefinitions(page);
  const start = page.getByRole("region", { name: "Ready to start", exact: true });
  const add = start.getByRole("button", { name: "Add input", exact: true });
  await expect(start.getByRole("group")).toHaveCount(0);
  await add.focus();
  await page.keyboard.press("Enter");
  const first = start.getByRole("group", { name: "Input 1 · String", exact: true });
  const name = first.getByLabel("Name", { exact: true });
  const value = first.getByLabel("String value", { exact: true });
  await expectKeyboardFocus(name);
  await expect(name).toHaveValue("");
  await expect(value).toHaveValue("");
  await page.keyboard.type("request");
  await page.keyboard.press("Tab");
  await expectKeyboardFocus(value);
  await page.keyboard.type(" Invoice 17 · Delta ");
  await page.keyboard.press("Tab");
  await expectKeyboardFocus(first.getByRole("button", { name: "Remove input 1", exact: true }));
  await page.keyboard.press("Space");
  await expect(start.getByRole("group")).toHaveCount(0);
  await expectKeyboardFocus(add);
  await page.keyboard.press("Enter");
  await first.getByLabel("Name", { exact: true }).fill("business-request-correlation-".repeat(5));
  await first.getByLabel("String value", { exact: true }).fill("Long literal business input with spaces and punctuation · ".repeat(6));
  await add.focus();
  await page.keyboard.press("Enter");
  const second = start.getByRole("group", { name: "Input 2 · String", exact: true });
  await expectKeyboardFocus(second.getByLabel("Name", { exact: true }));
  await expect(second.getByLabel("Name", { exact: true })).toHaveValue("");
  await expect(second.getByLabel("String value", { exact: true })).toHaveValue("");
  await second.getByLabel("Name", { exact: true }).fill("request");
  await second.getByLabel("String value", { exact: true }).fill("Invoice 17");
  await expect(first.getByLabel("Name", { exact: true })).toHaveValue("business-request-correlation-".repeat(5));
  await waitForStableUi(page);
  await expectContainedControls(page, start);
  await assertOwnedActionsFit(first);
  await assertOwnedActionsFit(second);
  await page.screenshot({ path: testInfo.outputPath("string-start-rows.png"), fullPage: true });
});

test("a Start whose outcome is open says so while the page asks again, with the same start ID", async ({ page }) => {
  await installPublicApiFixtures(page);
  const starts: string[] = [];
  await page.route("**/versions/7/starts/*", async (route) => {
    starts.push(new URL(route.request().url()).pathname);
    if (starts.length === 1) {
      await route.fulfill({ status: 503, headers: { "retry-after": "5" }, json: { error: { code: "startUndecided", message: "It cannot be confirmed yet." } } });
    } else {
      await route.fulfill({ status: 201, json: { status: "started", contentCompared: true, instance: { processInstanceId: "decided-instance", definition } } });
    }
  });
  await openDefinitions(page);
  const panel = page.getByRole("region", { name: "Ready to start", exact: true });
  await panel.getByRole("button", { name: "Start version 7", exact: true }).click();
  const asking = panel.getByText("It is not known yet whether the instance was started. The page is asking again.", { exact: true });
  await expect(asking).toBeVisible();
  await expect(panel.getByRole("button", { name: "Starting…", exact: true })).toBeDisabled();
  await expect(page.getByTestId("started-instance-id")).toHaveText("decided-instance", { timeout: 15_000 });
  await expect(asking).toHaveCount(0);
  expect(starts).toEqual([starts[0], starts[0]]);
});

test("String drafts survive permitted navigation and a failed Start without edits or duplicate submission pending", async ({ page }) => {
  await installPublicApiFixtures(page);
  const pending = Promise.withResolvers<void>();
  const requested = Promise.withResolvers<void>();
  const commands: unknown[] = [];
  const startIds: string[] = [];
  await page.route("**/versions/7/starts/*", async (route) => {
    startIds.push(new URL(route.request().url()).pathname);
    commands.push(route.request().postDataJSON());
    if (commands.length === 1) {
      requested.resolve();
      await pending.promise;
      await route.fulfill({ status: 503, json: { error: { code: "internalFailure", message: "Start unavailable. Try again." } } });
    } else {
      await route.fulfill({ status: 201, json: { status: "started", contentCompared: true, instance: { processInstanceId: "literal-input-instance", definition } } });
    }
  });
  await openDefinitions(page);
  const panel = page.getByRole("region", { name: "Ready to start", exact: true });
  const add = panel.getByRole("button", { name: "Add input", exact: true });
  await add.click();
  const first = panel.getByRole("group", { name: "Input 1 · String", exact: true });
  await panel.getByRole("button", { name: "Start version 7", exact: true }).click();
  await expect(panel.getByRole("alert")).toContainText("name must not be empty");
  expect(commands).toEqual([]);
  await first.getByLabel("Name", { exact: true }).fill("request");
  await first.getByLabel("String value", { exact: true }).fill(" Invoice 17 · Δ ");
  await add.click();
  const second = panel.getByRole("group", { name: "Input 2 · String", exact: true });
  await second.getByLabel("String value", { exact: true }).fill("second literal value");
  for (const duplicateName of ["request", " request "]) {
    await first.getByLabel("Name", { exact: true }).fill(duplicateName);
    await second.getByLabel("Name", { exact: true }).fill(duplicateName);
    await panel.getByRole("button", { name: "Start version 7", exact: true }).click();
    await expect(panel.getByRole("alert")).toHaveText("Input names must be unique.");
    expect(commands).toEqual([]);
    await expect(first.getByLabel("Name", { exact: true })).toHaveValue(duplicateName);
    await expect(first.getByLabel("String value", { exact: true })).toHaveValue(" Invoice 17 · Δ ");
    await expect(second.getByLabel("Name", { exact: true })).toHaveValue(duplicateName);
    await expect(second.getByLabel("String value", { exact: true })).toHaveValue("second literal value");
  }
  await first.getByLabel("Name", { exact: true }).fill("request");
  await second.getByLabel("Name", { exact: true }).fill("correlationId");
  await second.getByLabel("String value", { exact: true }).fill("");
  const businessKey = panel.getByLabel("Business key (optional)", { exact: true });
  await businessKey.fill(" Order 4711 ");
  const navigation = page.getByRole("navigation", { name: "Primary navigation" });
  await navigation.getByRole("link", { name: "About", exact: true }).click();
  await navigation.getByRole("link", { name: "Definitions", exact: true }).click();
  await page.getByRole("button", { name: "Explore process showcases", exact: true }).click();
  await page.getByRole("button", { name: "Back to definitions", exact: true }).click();
  await expect(page.getByRole("combobox", { name: "Version", exact: true })).toHaveValue("7");
  await expect(first.getByLabel("Name", { exact: true })).toHaveValue("request");
  await expect(first.getByLabel("String value", { exact: true })).toHaveValue(" Invoice 17 · Δ ");
  await expect(second.getByLabel("Name", { exact: true })).toHaveValue("correlationId");
  await expect(second.getByLabel("String value", { exact: true })).toHaveValue("");
  await panel.getByRole("button", { name: "Start version 7", exact: true }).click();
  await requested.promise;
  try {
    await expect(businessKey).toBeDisabled();
    for (const row of [first, second]) {
      await expect(row.getByLabel("Name", { exact: true })).toBeDisabled();
      await expect(row.getByLabel("String value", { exact: true })).toBeDisabled();
      await expect(row.getByRole("button", { name: /^Remove input/u })).toBeDisabled();
    }
    await expect(add).toBeDisabled();
    await expect(panel.getByRole("button", { name: "Starting…", exact: true })).toBeDisabled();
    await page.keyboard.press("Enter");
    await page.keyboard.press("Space");
    expect(commands).toHaveLength(1);
  } finally { pending.resolve(); }
  await expect(panel.getByRole("alert")).toContainText("Start unavailable");
  await expect(first.getByLabel("String value", { exact: true })).toHaveValue(" Invoice 17 · Δ ");
  await expect(second.getByLabel("Name", { exact: true })).toHaveValue("correlationId");
  await expect(first.getByLabel("Name", { exact: true })).toBeEnabled();
  await expect(add).toBeEnabled();
  await panel.getByRole("button", { name: "Start version 7", exact: true }).click();
  await expect(page.getByTestId("started-instance-id")).toHaveText("literal-input-instance");
  const expected = { businessKey: "Order 4711", initialVariables: [
    { name: "correlationId", value: { kind: "string", value: "" } },
    { name: "request", value: { kind: "string", value: " Invoice 17 · Δ " } },
  ] };
  expect(commands).toEqual([expected, expected]);
  // What the answer, and then the removal, moved takes no pointer for half a second.
  await page.waitForTimeout(600);
  await panel.getByRole("button", { name: "Remove input 1", exact: true }).click();
  await page.waitForTimeout(600);
  await panel.getByRole("button", { name: "Remove input 1", exact: true }).click();
  await expect(panel.getByRole("group")).toHaveCount(0);
  await businessKey.fill("");
  await panel.getByRole("button", { name: "Start version 7", exact: true }).click();
  await expect.poll(() => commands.length).toBe(3);
  expect(commands[2]).toEqual({ initialVariables: [] });
  // The repeat of the failed start is the same start; the one after its answer is another.
  expect(startIds[1]).toBe(startIds[0]);
  expect(startIds[2]).not.toBe(startIds[0]);
});

test("a double click starts one instance, and a start whose answer was lost is asked after once the page is loaded again", async ({ page }) => {
  await installPublicApiFixtures(page);
  const startIds: string[] = [];
  let loseAnswer = false;
  await page.route("**/versions/7/starts/*", async (route) => {
    startIds.push(new URL(route.request().url()).pathname);
    if (loseAnswer) {
      loseAnswer = false;
      await route.abort();
    } else {
      await route.fulfill({ status: 201, json: { status: "started", contentCompared: true, instance: { processInstanceId: "one-instance", definition } } });
    }
  });
  await openDefinitions(page);
  const panel = page.getByRole("region", { name: "Ready to start", exact: true });
  const start = panel.getByRole("button", { name: "Start version 7", exact: true });
  const box = (await start.boundingBox())!;
  const middle = [box.x + box.width / 2, box.y + box.height / 2] as const;
  await page.mouse.dblclick(...middle);
  await expect(page.getByTestId("started-instance-id")).toHaveText("one-instance");
  // The second click of a slower pair, after the answer, and a key on the button that keeps the focus.
  await page.mouse.click(...middle, { clickCount: 2 });
  await start.focus();
  await page.keyboard.press("Enter");
  await expect(start).toBeDisabled();
  await expect(start).toBeFocused();
  expect(startIds).toHaveLength(1);

  // “Start another” starts at once. The second click of its pair starts nothing, before the answer and after it.
  const another = panel.getByRole("button", { name: "Start another", exact: true });
  const beside = (await another.boundingBox())!;
  await page.mouse.dblclick(beside.x + beside.width / 2, beside.y + beside.height / 2);
  await expect.poll(() => startIds.length).toBe(2);
  await expect(another).toBeEnabled();
  await page.mouse.down({ clickCount: 2 });
  await page.mouse.up({ clickCount: 2 });
  // A held key is one press.
  await another.focus();
  for (let repeat = 0; repeat < 3; repeat += 1) await page.keyboard.down("Enter");
  await page.keyboard.up("Enter");
  await expect.poll(() => startIds.length).toBe(3);
  await expect(another).toBeEnabled();

  loseAnswer = true;
  // A press that is meant comes more than half a second after the last one the button took.
  await page.waitForTimeout(600);
  await another.click();
  await expect(panel.getByRole("alert")).toContainText("start again here with the same version, business key and values");
  await expect(another).toHaveCount(0);
  await expect(start).toBeFocused();
  await page.reload();
  const open = panel.getByText("no final answer for the start sent at", { exact: false });
  await expect(open).toBeVisible();
  await start.click();
  await expect(page.getByTestId("started-instance-id")).toHaveText("one-instance");
  await expect(open).toHaveCount(0);
  expect(startIds).toHaveLength(5);
  expect(startIds[4]).toBe(startIds[3]);
  expect(new Set(startIds).size).toBe(4);
});

test("publications without an answer stand there after a reload, and a double click on “Forget it” forgets one", async ({ page }) => {
  await installPublicApiFixtures(page);
  const published = {
    ...definition,
    startCapabilities: { messageStarts: [{ startEventId: "Start", channel: { kind: "operationMessage", interfaceId: "Orders", interfaceOperationId: "receive", messageId: "Order" } }], timerStarts: [] },
  };
  await page.route("**/api/v1/definitions", (route) => route.fulfill({ json: { definitions: [published] } }));
  await page.route(`**/api/v1/definitions/${definition.processId}/versions`, (route) => route.fulfill({ json: { processId: definition.processId, versions: [published] } }));
  await page.route("**/api/v1/message-start-publications/*", (route) => route.abort());
  await openDefinitions(page);
  await page.getByRole("button", { name: "Show Triggers", exact: true }).click();
  const panel = page.getByRole("region", { name: "Message Start publication", exact: true });
  const forget = panel.getByRole("button", { name: "Forget it: a further publication is a new one", exact: true });
  for (const [sent, businessKey] of ["4711", "4712"].entries()) {
    await panel.getByLabel("Business key (optional)", { exact: true }).fill(businessKey);
    await panel.getByRole("button", { name: "Publish Message Start", exact: true }).click();
    await expect(forget).toHaveCount(sent + 1);
  }
  await page.reload();
  await expect(forget).toHaveCount(2);
  // The second click lands where the first was, on the button that has moved up there.
  await forget.first().dblclick();
  await expect(forget).toHaveCount(1);
  // The press of that second click may move the focus on to the button it landed on.
  const notice = panel.getByRole("status").filter({ hasText: "no final answer" });
  await expect.poll(() => notice.evaluate((node) => node.contains(document.activeElement))).toBe(true);
  await panel.getByRole("button", { name: "Forget another", exact: true }).click();
  // The button has moved within the last half second, in which it takes no pointer.
  await page.waitForTimeout(600);
  await forget.click();
  await expect(forget).toHaveCount(0);
  await expect(panel.getByRole("textbox", { name: /^Publication ID/u })).toBeFocused();
});

test("where the browser stores nothing for the page, an open start lasts as long as the page, and the page says so", async ({ page }) => {
  await installPublicApiFixtures(page);
  await page.addInitScript(() => {
    const store = Storage.prototype.setItem;
    Storage.prototype.setItem = function (key: string, value: string) {
      if (key === "bpmnLean.openRequests") throw new DOMException("The quota has been exceeded.", "QuotaExceededError");
      store.call(this, key, value);
    };
  });
  await page.route("**/versions/7/starts/*", (route) => route.abort());
  await openDefinitions(page);
  const panel = page.getByRole("region", { name: "Ready to start", exact: true });
  const start = panel.getByRole("button", { name: "Start version 7", exact: true });
  await start.click();
  await expect(panel.getByText("only until it is reloaded or closed", { exact: false })).toBeVisible();
  await page.reload();
  await expect(start).toBeVisible();
  await expect(panel.getByText("no final answer", { exact: false })).toHaveCount(0);
});

/** Two planned starts, the first of which can only be removed from the list and the second cancelled, and what was cancelled. */
async function openSchedules(page: Page): Promise<string[]> {
  await installPublicApiFixtures(page);
  const timerStart = { startEventId: "TimerStart", durationMs: 60_000 };
  const planned = { ...definition, startCapabilities: { messageStarts: [], timerStarts: [timerStart] } };
  const entry = (scheduleId: string, status: string) => ({ scheduleId, definition: planned, timerStart, dueAt: "2030-01-01T00:00:00.000Z", status, instance: null });
  const cancelled: string[] = [];
  await page.route("**/api/v1/definitions", (route) => route.fulfill({ json: { definitions: [planned] } }));
  await page.route(`**/api/v1/definitions/${definition.processId}/versions`, (route) => route.fulfill({ json: { processId: definition.processId, versions: [planned] } }));
  await page.route("**/versions/7/schedules", (route) => route.fulfill({ json: { definition: planned, schedules: [entry("first", "outcomeUnknown"), entry("second", "scheduled")] } }));
  await page.route("**/versions/7/schedule-occurrences*", (route) => route.fulfill({ json: { definition: planned, timerStart, occurrences: [] } }));
  await page.route("**/versions/7/schedules/*", async (route) => {
    const scheduleId = new URL(route.request().url()).pathname.split("/").at(-1)!;
    // A second click of a pair can land on “Refresh”, which only reads.
    const isCancel = route.request().method() === "DELETE";
    if (isCancel) cancelled.push(scheduleId);
    await route.fulfill({ json: entry(scheduleId, scheduleId === "first" ? "outcomeUnknown" : isCancel ? "cancelled" : "scheduled") });
  });
  await openDefinitions(page);
  await page.getByRole("button", { name: "Show Triggers", exact: true }).click();
  await expect(page.getByRole("list", { name: "Definition schedules", exact: true }).getByRole("listitem")).toHaveCount(2);
  // The folded section reads the list and then the dates as soon as the version is shown. The dates move the list, so wait for
  // what the person sees of them; what they moved takes no pointer for half a second.
  await expect(page.getByText("No later occurrence of this Timer Start remains.", { exact: true })).toBeVisible();
  await page.waitForTimeout(600);
  return cancelled;
}

async function centreOf(button: Locator): Promise<readonly [number, number]> {
  await button.scrollIntoViewIfNeeded();
  const box = (await button.boundingBox())!;
  return [box.x + box.width / 2, box.y + box.height / 2];
}

test("a double click on “Remove from the list” cancels no other planned start", async ({ page }) => {
  const cancelled = await openSchedules(page);
  const list = page.getByRole("list", { name: "Definition schedules", exact: true });
  const remove = await centreOf(list.getByRole("button", { name: "Remove from the list", exact: true }));
  await page.mouse.click(...remove);
  await expect(list.getByRole("listitem")).toHaveCount(1);
  // For whoever reads the run: whether the next entry's button has come to where the second click of the pair goes.
  const under = await page.evaluate(([x, y]) => document.elementFromPoint(x, y)?.closest("button")?.textContent ?? "no button", remove);
  console.log(`under the pointer after the entry went: ${under}`);
  await page.mouse.down({ clickCount: 2 });
  await page.mouse.up({ clickCount: 2 });
  // A single click right after the entry went is not taken either, and is told at its button.
  const cancel = list.getByRole("button", { name: "Cancel", exact: true });
  await expect(list.getByRole("alert")).toHaveCount(0);
  await expect(cancel).toBeEnabled();
  await page.mouse.click(...await centreOf(cancel));
  await expect(list.getByRole("alert")).toHaveText("The list had just changed, so this click was not taken. Press again.");
  // And a second click of a pair on the button itself, wherever the style sheets put it, later than any rule of time holds it.
  await page.waitForTimeout(600);
  await page.mouse.move(...await centreOf(cancel));
  await page.mouse.down({ clickCount: 2 });
  await page.mouse.up({ clickCount: 2 });
  await page.waitForTimeout(300);
  const question = page.getByRole("dialog", { name: "Cancel this planned start?", exact: true });
  await expect(question).toHaveCount(0);
  await cancel.click();
  await expect(question.getByText(`version ${definition.version}`, { exact: false })).toContainText("2030-01-01T00:00:00.000Z");
  await question.getByRole("button", { name: "Keep it planned", exact: true }).click();
  await expect(question).toHaveCount(0);
  expect(cancelled).toEqual(["first"]);
  await cancel.click();
  await question.getByRole("button", { name: "Cancel planned start", exact: true }).click();
  await expect.poll(() => cancelled).toEqual(["first", "second"]);
  await expect(list.getByRole("alert")).toHaveCount(0);
});

test("a double click on “Start another” whose start fails at once forgets nothing", async ({ page }) => {
  await installPublicApiFixtures(page);
  let isAway = false;
  await page.route("**/versions/7/starts/*", async (route) => {
    if (isAway) await route.abort();
    else await route.fulfill({ status: 201, json: { status: "started", contentCompared: true, instance: { processInstanceId: "one-instance", definition } } });
  });
  await openDefinitions(page);
  const panel = page.getByRole("region", { name: "Ready to start", exact: true });
  await panel.getByRole("button", { name: "Start version 7", exact: true }).click();
  const another = panel.getByRole("button", { name: "Start another", exact: true });
  const beside = (await another.boundingBox())!;
  const middle = [beside.x + beside.width / 2, beside.y + beside.height / 2] as const;
  isAway = true;
  await page.mouse.click(...middle);
  const forget = panel.getByRole("button", { name: "Forget it: a further start is a new one", exact: true });
  await expect(forget).toBeVisible();
  // For whoever reads the run: whether the notice has moved its button to where the second click of the pair goes.
  const under = await page.evaluate(([x, y]) => document.elementFromPoint(x, y)?.closest("button")?.textContent ?? "no button", middle);
  console.log(`under the pointer after the failed start: ${under}`);
  await page.mouse.down({ clickCount: 2 });
  await page.mouse.up({ clickCount: 2 });
  // And on the button itself, wherever the style sheets put it, later than any rule of time holds it.
  await page.waitForTimeout(600);
  const at = (await forget.boundingBox())!;
  await page.mouse.move(at.x + at.width / 2, at.y + at.height / 2);
  await page.mouse.down({ clickCount: 2 });
  await page.mouse.up({ clickCount: 2 });
  await expect(forget).toHaveCount(1);
  await expect(panel.getByText("no final answer for the start sent at", { exact: false })).toBeVisible();
});

test.describe("on a touch screen", () => {
  test.use({ hasTouch: true });

  test("a second tap right after “Remove from the list” cancels no other planned start", async ({ page }) => {
    const cancelled = await openSchedules(page);
    const list = page.getByRole("list", { name: "Definition schedules", exact: true });
    await page.touchscreen.tap(...await centreOf(list.getByRole("button", { name: "Remove from the list", exact: true })));
    await expect(list.getByRole("listitem")).toHaveCount(1);
    await page.touchscreen.tap(...await centreOf(list.getByRole("button", { name: "Cancel", exact: true })));
    // Nothing is to happen, which only time shows.
    await page.waitForTimeout(600);
    await expect(page.getByRole("dialog")).toHaveCount(0);
    expect(cancelled).toEqual(["first"]);
  });

  test("two quick taps on “Start” and on “Start another” start one instance each", async ({ page }) => {
    await installPublicApiFixtures(page);
    let starts = 0;
    await page.route("**/versions/7/starts/*", async (route) => {
      starts += 1;
      await route.fulfill({ status: 201, json: { status: "started", contentCompared: true, instance: { processInstanceId: "one-instance", definition } } });
    });
    // For whoever reads the run: how the browser counts each tap, which decides whether the count alone would do.
    const taps: string[] = [];
    page.on("console", (message) => {
      if (!message.text().startsWith("tap:")) return;
      taps.push(message.text());
      console.log(message.text());
    });
    await page.addInitScript(() => {
      document.addEventListener("click", (event) => {
        const on = (event.target as Element).closest("button")?.textContent;
        console.log(`tap: detail ${event.detail} at ${Math.round(event.timeStamp)} ms on ${on}`);
      }, true);
    });
    await openDefinitions(page);
    const panel = page.getByRole("region", { name: "Ready to start", exact: true });
    const middleOf = async (button: Locator) => {
      const box = (await button.boundingBox())!;
      return [box.x + box.width / 2, box.y + box.height / 2] as const;
    };

    const start = await middleOf(panel.getByRole("button", { name: "Start version 7", exact: true }));
    await page.touchscreen.tap(...start);
    await expect(page.getByTestId("started-instance-id")).toHaveText("one-instance");
    await page.touchscreen.tap(...start);
    await expect.poll(() => taps.length).toBe(2);

    const another = panel.getByRole("button", { name: "Start another", exact: true });
    const beside = await middleOf(another);
    // The answer is there before the second tap, and no wait of the test lies between the two.
    const answered = page.waitForResponse("**/versions/7/starts/*");
    await page.touchscreen.tap(...beside);
    await answered;
    await expect(another).toBeEnabled();
    await page.touchscreen.tap(...beside);
    await expect.poll(() => taps.length).toBe(4);
    // Nothing is to happen, which only time shows.
    await page.waitForTimeout(600);
    expect(starts).toBe(2);
    // A tap that is meant then starts one more.
    await page.touchscreen.tap(...beside);
    await expect.poll(() => starts).toBe(3);
  });
});
