import { expect, test } from "@playwright/test";
import type { Page } from "@playwright/test";

import { metadataProfile } from "../test/fixture.ts";
import { navigate } from "./workspace-navigation.ts";

const model = (processId: string, assignment: string) => ({
  name: `${processId}.bpmn`,
  mimeType: "application/xml",
  buffer: Buffer.from(`<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="Definitions" targetNamespace="urn:without-form">
  <bpmn:process id="${processId}" isExecutable="true">
    <bpmn:startEvent id="Start"/><bpmn:userTask id="Check" name="Check the delivery" ${assignment}/><bpmn:endEvent id="End"/>
    <bpmn:sequenceFlow id="In" sourceRef="Start" targetRef="Check"/><bpmn:sequenceFlow id="Out" sourceRef="Check" targetRef="End"/>
  </bpmn:process>
</bpmn:definitions>`),
});

test("a person claims and completes a task that has no form", async ({ page }) => {
  await page.goto("/", { timeout: 10_000 });
  await navigate(page, "Definitions");
  await deploy(page, "Process_WithoutForm", 'camunda:candidateGroups="reviewers"');
  await expect(page.getByText("the model names no group")).toHaveCount(0);
  await startAndComplete(page, "reviewers");
});

test("an operator claims and completes a task for which the model names no group, and the deployment says so beforehand", async ({ page }) => {
  await page.goto("/", { timeout: 10_000 });
  await navigate(page, "Definitions");
  await deploy(page, "Process_WithoutGroup", "");
  await expect(page.getByRole("list", { name: "1 notice about this model" })).toContainText("the model names no group for it, so only members of the operations group see it in Tasks");
  await startAndComplete(page, "The model names no group");
});

async function startAndComplete(page: Page, group: string): Promise<void> {
  await page.getByRole("button", { name: "Start version 1", exact: true }).click();
  await expect(page.getByText("Process instance started", { exact: true })).toBeVisible();

  await navigate(page, "Work");
  const tasks = page.getByRole("region", { name: "Tasks" });
  const row = tasks.getByRole("table", { name: "Current tasks" }).getByRole("row").filter({ hasText: "Check the delivery" });
  await expect(row).toContainText(group);
  await row.getByRole("button", { name: "Claim", exact: true }).click();
  await expect(row).toContainText("Claimed by demo-user");
  await row.getByRole("button", { name: "Edit task: Check the delivery", exact: true }).click();
  await expect(tasks.getByText("This task asks for no entries.", { exact: true })).toBeVisible();
  await tasks.getByRole("button", { name: "Complete task", exact: true }).click();
  await expect(tasks.getByRole("heading", { name: "Tasks", exact: true })).toBeVisible();
  await expect(row).toHaveCount(0);
}

async function deploy(page: Page, processId: string, assignment: string): Promise<void> {
  await page.getByRole("button", { name: "Add BPMN definition", exact: true }).click();
  const dialog = page.getByRole("dialog", { name: "Add BPMN definition" });
  await dialog.getByLabel("BPMN XML file").setInputFiles(model(processId, assignment));
  await dialog.getByLabel("Semantic profile ID").fill(metadataProfile);
  await dialog.getByRole("button", { name: "Deploy definition", exact: true }).click();
  await expect(page.getByRole("heading", { name: `${processId}, version 1`, level: 2 })).toBeVisible();
}
