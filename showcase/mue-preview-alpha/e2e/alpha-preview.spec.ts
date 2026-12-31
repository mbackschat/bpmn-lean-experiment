import { fileURLToPath } from "node:url";

import { expect, test } from "@playwright/test";
import type { Page } from "@playwright/test";
import {
  ProcessInstanceStartStatus,
  decodeProcessInstanceStartResult,
} from "@bpmn-lean/platform-contracts";
import type { PublicProcessInstanceIdentity } from "@bpmn-lean/platform-contracts";

import { MuePreviewAlphaShowcaseRuntime } from "../src/showcase-runtime.ts";
import {
  AlphaDemoLandmark,
  alphaDemoFallbackFrame,
  alphaDemoLandmarkLabel,
  readAlphaDemoCaptureEnabled,
  readAlphaDemoPauseMs,
} from "../src/audience-pacing.ts";
import {
  exactNaturalResults,
  processId,
  semanticProfile,
} from "../test/fixture.ts";

const modelPath = fileURLToPath(new URL(
  "../../../scenarios/sequential-multi-instance/process.bpmn",
  import.meta.url,
));
let runtime: MuePreviewAlphaShowcaseRuntime;
const audiencePauseMs = readAlphaDemoPauseMs(process.env);
const captureFallbackFrames = readAlphaDemoCaptureEnabled(process.env);

test.beforeAll(async () => {
  runtime = await MuePreviewAlphaShowcaseRuntime.create();
  await runtime.start();
  // Deploying registers the version with the population ingress and a start resolves its deployment there, so the
  // Worker polls before the first deploy and stays for both starts.
  await runtime.startWorker();
});

test.afterAll(async () => {
  await runtime.close();
});

test("shows both exact Alpha branches through the production browser and replays every Run", async ({ page }) => {
  await page.setViewportSize({ width: 1_600, height: 900 });
  await page.goto("/");
  await deployExactDefinition(page);

  const natural = await startExactDefinition(page);
  await openInitialExecution(page, natural);
  const naturalPreview = preview(page);
  await expectRunningWithoutCommittedOutcome(naturalPreview);
  await runtime.runNatural(natural);
  await expect(page.locator('[data-ui="execution-overview"]')).toContainText("completed");
  await expect(naturalPreview.getByText("Committed terminal output", { exact: true })).toBeVisible();
  await expect(timerFirings(naturalPreview)).toHaveCount(0);
  await expect(
    naturalPreview.getByRole("list").last().getByRole("listitem"),
  ).toHaveText([...exactNaturalResults]);
  await presentAudienceLandmark(page, AlphaDemoLandmark.NaturalCompleted);

  await navigate(page, "Definitions");
  const interrupted = await startExactDefinition(page);
  await openInitialExecution(page, interrupted);
  const interruptedPreview = preview(page);
  await expectRunningWithoutCommittedOutcome(interruptedPreview);

  const escalationReady = Promise.withResolvers<void>();
  const escalationRelease = Promise.withResolvers<void>();
  const interruptedActor = runtime.runInterrupted(interrupted, {
    onEscalationReady: () => { escalationReady.resolve(); },
    waitForEscalationRelease: async () => { await escalationRelease.promise; },
  });
  try {
    await escalationReady.promise;
    await expect(timerFirings(interruptedPreview)).toContainText("timerFire");
    // The actor signals readiness only once the committed state publishes the open UserTask_Escalation wait.
    await expect(timerFirings(interruptedPreview).getByRole("listitem")).toHaveCount(1);
    await expect(interruptedPreview.getByText("Committed terminal output", { exact: true })).toHaveCount(0);
    await presentAudienceLandmark(page, AlphaDemoLandmark.InterruptionReady);
  } finally {
    escalationRelease.resolve();
  }
  await interruptedActor;
  await expect(page.locator('[data-ui="execution-overview"]')).toContainText("completed");
  await expect(interruptedPreview).toContainText(
    "No output collection is present in this committed terminal state.",
  );
  await presentAudienceLandmark(page, AlphaDemoLandmark.InterruptedCompleted);

  await page.setViewportSize({ width: 1_280, height: 800 });
  expect(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)).toBe(true);
  await expect(interruptedPreview).toBeVisible();
  await expect(page.getByText(/MUE complete/iu)).toHaveCount(0);

  const evidence = await runtime.verifyAndReplay(
    natural.processInstanceId,
    interrupted.processInstanceId,
  );
  expect(evidence.natural).toMatchObject({
    status: "completed",
    committedUpdates: 3,
    timerFirings: 0,
    timerCancellations: 1,
  });
  expect(evidence.interrupted).toMatchObject({
    status: "completed",
    committedUpdates: 2,
    timerFirings: 1,
    timerCancellations: 0,
  });
  expect(evidence.natural.replayedRuns).toBe(evidence.natural.runs);
  expect(evidence.interrupted.replayedRuns).toBe(evidence.interrupted.runs);
  expect(evidence.natural.runs).toBeGreaterThan(0);
  expect(evidence.interrupted.runs).toBeGreaterThan(0);
});

async function deployExactDefinition(page: Page): Promise<void> {
  await navigate(page, "Definitions");
  await page.getByText("Add BPMN definition", { exact: true }).click();
  await page.getByLabel("BPMN XML file").setInputFiles(modelPath);
  await page.getByLabel("Semantic profile ID").fill(semanticProfile);
  await page.getByRole("button", { name: "Deploy definition", exact: true }).click();
  await expect(page.getByText("Admitted and deployed", { exact: true })).toBeVisible();
}

async function startExactDefinition(page: Page): Promise<PublicProcessInstanceIdentity> {
  await navigate(page, "Definitions");
  await page.getByRole("combobox", { name: "Definition", exact: true })
    .selectOption(processId);
  await expect(page.getByTestId("mue-preview-alpha-start-input")).toContainText(
    "contract, invoice, receipt",
  );
  const responsePromise = page.waitForResponse((response) =>
    response.request().method() === "PUT" &&
    /\/starts\/[^/]+$/u.test(new URL(response.url()).pathname)
  );
  await page.getByRole("button", { name: /Start version \d+/u }).click();
  const result = decodeProcessInstanceStartResult(await (await responsePromise).json());
  expect(result.status).toBe(ProcessInstanceStartStatus.Started);
  if (result.status !== ProcessInstanceStartStatus.Started) {
    throw new Error(`Alpha exact start did not happen: ${JSON.stringify(result)}`);
  }
  await expect(page).toHaveURL(/#\/operations\?instance=/u);
  await expect(page.locator('[data-ui="process-execution-detail"]'))
    .toHaveAttribute("data-instance-id", result.instance.processInstanceId);
  return result.instance;
}

async function openInitialExecution(
  page: Page,
  instance: PublicProcessInstanceIdentity,
): Promise<void> {
  await page.getByRole("button", { name: "Back to Process instances" }).click();
  await page.getByLabel("Process-instance ID").fill(instance.processInstanceId);
  await page.getByRole("button", { name: "Search", exact: true }).click();
  const details = page.getByRole("button", {
    name: `View details ${instance.processInstanceId}`,
  });
  await expect(details).toBeVisible();
  await details.click();
  await expect(preview(page)).toBeVisible();
  await expect(preview(page).getByRole("heading", {
    name: "Committed progress",
  })).toBeVisible();
}

function preview(page: Page) {
  return page.locator('[data-ui="mue-preview-alpha"]');
}

function timerFirings(alphaPreview: ReturnType<typeof preview>) {
  return alphaPreview.getByRole("list", { name: "Committed Timer firings" });
}

/**
 * The preview of a just-started instance: its observed committed revision is running, no Timer has fired and no
 * terminal output is committed. The kernel publishes no per-iteration progress (b3fd2b627); the exact terminal output
 * pins the item order and count.
 */
async function expectRunningWithoutCommittedOutcome(alphaPreview: ReturnType<typeof preview>): Promise<void> {
  await expect(alphaPreview.getByRole("list", { name: "Observed committed revisions" }).getByRole("listitem").first())
    .toHaveText(/^Revision \d+: running$/u);
  await expect(timerFirings(alphaPreview)).toHaveCount(0);
  await expect(alphaPreview.getByText("Committed terminal output", { exact: true })).toHaveCount(0);
}

async function presentAudienceLandmark(
  page: Page,
  landmark: AlphaDemoLandmark,
): Promise<void> {
  if (captureFallbackFrames) {
    const frame = alphaDemoFallbackFrame(landmark);
    await preview(page).evaluate((element) => {
      element.scrollIntoView({ block: "start" });
    });
    await page.screenshot({
      animations: "disabled",
      path: test.info().outputPath(frame.filename),
    });
    process.stdout.write(`ALPHA_DEMO_CAPTURE ${frame.filename}\n`);
  }
  if (audiencePauseMs === 0) return;
  const label = alphaDemoLandmarkLabel(landmark);
  process.stdout.write(`ALPHA_DEMO_LANDMARK ${landmark} label=${label}\n`);
  await page.waitForTimeout(audiencePauseMs);
}

async function navigate(
  page: Page,
  workspace: "Definitions" | "Operations",
): Promise<void> {
  const button = page.getByRole("navigation", { name: "Primary navigation" })
    .getByRole("link", { name: workspace, exact: true });
  if (await button.getAttribute("aria-current") !== "page") await button.click();
  await expect(page.getByRole("heading", { name: workspace, level: 1 })).toBeVisible();
}
