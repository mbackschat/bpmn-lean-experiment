/** A changed decision table in the browser: the instance that is running keeps the table it started with, and a new one gets the new. */
import { readFile } from "node:fs/promises";
import { fileURLToPath } from "node:url";

import { expect, test } from "@playwright/test";
import type { Page } from "@playwright/test";

import { metadataProfile } from "../test/fixture.ts";
import { navigate } from "./workspace-navigation.ts";

const modelPath = fileURLToPath(new URL("../models/discount.bpmn", import.meta.url));
const tablePath = new URL("../models/discount.dmn", import.meta.url);

test("a changed decision table reaches new instances and leaves the running one its own", async ({ page }) => {
  const table = await readFile(tablePath, "utf8");
  const changed = table.replace("5 percent", "10 percent");
  expect(changed).not.toBe(table);

  await page.goto("/", { timeout: 10_000 });
  await navigate(page, "Definitions");
  await deploy(page, table, 1);
  await start(page, 1);
  await deploy(page, changed, 2);

  await navigate(page, "Work");
  await completeTask(page, "Register the order", "customerClass", { shown: "", entered: "gold" });
  await completeTask(page, "Confirm the discount", "discount", { shown: "5 percent" });

  await navigate(page, "Definitions");
  await start(page, 2);
  await navigate(page, "Work");
  await completeTask(page, "Register the order", "customerClass", { shown: "", entered: "gold" });
  await completeTask(page, "Confirm the discount", "discount", { shown: "10 percent" });
});

async function deploy(page: Page, table: string, version: number): Promise<void> {
  await page.getByRole("button", { name: "Add BPMN definition", exact: true }).click();
  const dialog = page.getByRole("dialog", { name: "Add BPMN definition" });
  await dialog.getByLabel("BPMN XML file").setInputFiles(modelPath);
  await dialog.getByLabel("Semantic profile ID").fill(metadataProfile);
  await dialog.getByLabel("DMN files (optional)", { exact: true })
    .setInputFiles({ name: "discount.dmn", mimeType: "application/octet-stream", buffer: Buffer.from(table, "utf8") });
  await dialog.getByRole("button", { name: "Deploy definition", exact: true }).click();
  await expect(page.getByRole("heading", { name: `Process_Discount, version ${version}`, level: 2 })).toBeVisible();
  const arriving = page.waitForEvent("download");
  await page.getByRole("region", { name: "Decision tables" }).getByRole("button", { name: "Download discount.dmn", exact: true }).click();
  const download = await arriving;
  expect(download.suggestedFilename()).toBe("discount.dmn");
  expect(await readFile((await download.path())!, "utf8")).toBe(table);
}

async function start(page: Page, version: number): Promise<void> {
  await page.getByRole("button", { name: `Start version ${version}`, exact: true }).click();
  await expect(page.getByText("Process instance started", { exact: true })).toBeVisible();
}

/** Claims the one open task, checks what its form shows and completes it, with another value if one is entered. */
async function completeTask(page: Page, name: string, field: string, value: Readonly<{ shown: string; entered?: string }>): Promise<void> {
  const tasks = page.getByRole("region", { name: "Tasks" });
  const row = tasks.getByRole("table", { name: "Current tasks" }).getByRole("row").filter({ has: page.getByText(name, { exact: true }) });
  await expect(async () => {
    await tasks.getByRole("button", { name: "Refresh", exact: true }).click();
    await expect(row).toHaveCount(1, { timeout: 1_000 });
  }).toPass({ timeout: 10_000 });
  await row.getByRole("button", { name: "Claim", exact: true }).click();
  await row.getByRole("button", { name: `Edit task: ${name}`, exact: true }).click();
  const input = tasks.getByLabel(field, { exact: true });
  await expect(input).toHaveValue(value.shown);
  if (value.entered !== undefined) await input.fill(value.entered);
  await tasks.getByRole("button", { name: "Complete task", exact: true }).click();
  await expect(tasks.getByRole("button", { name: "Refresh", exact: true })).toBeVisible();
}
