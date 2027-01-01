import { expect, test } from "@playwright/test";

import { humanWorkSources, metadataProfile } from "../test/fixture.ts";
import { deployDefinition, startDefinition } from "../test/http-support.ts";

const apiOrigin = requireApiOrigin();
const instances = 101;

// Its instances stay open, so this file must run after the others, which end with an empty list. Playwright runs files by name.
test("one of 101 open instances is worked on from the list, by its link and after a reload", async ({ page }) => {
  test.setTimeout(120_000);
  const token = crypto.randomUUID().slice(0, 8);
  const { metadata } = await humanWorkSources(token);
  const { value: definition } = await deployDefinition(apiOrigin, { bytes: metadata, sourceId: `many-${token}.bpmn`, semanticProfile: metadataProfile });
  for (let started = 0; started < instances; started += 10) {
    await Promise.all(Array.from({ length: Math.min(10, instances - started) }, async () => await startDefinition(apiOrigin, definition)));
  }

  await page.goto("/#/work");
  const tasks = page.getByRole("region", { name: "Tasks" });
  const rows = tasks.getByRole("table", { name: "Current tasks" }).getByRole("row").filter({ hasText: `Review request ${token}` });
  // One look asks the engine for 100 instances. The page reads again by itself until it has them all.
  await expect(rows).toHaveCount(instances, { timeout: 20_000 });
  await expect(page.getByRole("alert")).toHaveCount(0);

  // The task list takes a pointer half a second after it last changed, so each such click ends that much later.
  await rows.first().getByRole("button", { name: "Claim", exact: true }).click({ delay: 600 });
  const edit = tasks.getByRole("button", { name: `Edit task: Review request ${token}`, exact: true });
  await expect(edit).toHaveCount(1);
  await edit.click();
  await expect(tasks.getByRole("button", { name: "Complete task", exact: true })).toBeVisible();

  const link = page.url();
  await page.goto("about:blank");
  await page.goto(link);
  await expect(tasks.getByRole("button", { name: "Complete task", exact: true })).toBeVisible();
  await page.reload();
  await tasks.getByRole("radio", { name: "True", exact: true }).press("Space");
  await tasks.getByRole("button", { name: "Complete task", exact: true }).click();
  await expect(rows).toHaveCount(instances - 1, { timeout: 20_000 });
  await expect(edit).toHaveCount(0);
});

function requireApiOrigin(): string {
  const value = process.env.PLATFORM_API_ORIGIN;
  if (value === undefined) throw new Error("Playwright config must provide PLATFORM_API_ORIGIN.");
  return value;
}
