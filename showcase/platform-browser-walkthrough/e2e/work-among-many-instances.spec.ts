import { readFile } from "node:fs/promises";

import { expect, test } from "@playwright/test";
import type { APIRequestContext, Locator, Page } from "@playwright/test";

const taskSourceUrl = new URL("../../../scenarios/user-task-assignment-form-metadata/process.bpmn", import.meta.url);
const incidentSourceUrl = new URL("../../../scenarios/service-task-effect/process.bpmn", import.meta.url);
/** Recovery reads the instances again every few seconds, and a round over 500 of them takes some of its own. */
const nextListMs = 90_000;
/** The server answers each start within 30 s, if only by telling that it does not know the outcome yet. */
const startAnswerMs = 35_000;
/** As the page does (`undecidedStartRepeats`). */
const startRepeats = 3;
/** A start that takes longer is worth a look, though it breaks nothing here. */
const slowStartMs = 10_000;

// Its instances stay open, so this file must run after the capture, which counts on lists of its own. Playwright runs files by name.
test("one person works from both lists, by link and after a reload at 101 and at more than 500 open instances", async ({ page, request }) => {
  test.setTimeout(900_000);
  const token = crypto.randomUUID().slice(0, 8);
  const taskSource = (await readFile(taskSourceUrl, "utf8"))
    .replaceAll("Process_UserTaskMetadata", `Process_Many_${token}`)
    .replace('name="Approve"', `name="Review request ${token}"`);
  const startTask = await deploy(request, taskSource, `Process_Many_${token}`);
  const startIncident = await deploy(
    request,
    (await readFile(incidentSourceUrl, "utf8")).replaceAll("Process_ServiceTaskEffectProbe", `Process_ManyIncident_${token}`),
    `Process_ManyIncident_${token}`,
  );
  const tasks = page.getByRole("region", { name: "Tasks" });
  const rows = tasks.getByRole("table", { name: "Current tasks" }).getByRole("row").filter({ hasText: `Review request ${token}` });

  const [first] = await startMany(startIncident, 1);
  await startMany(startTask, 100);
  await page.goto("/#/work");
  await expect(rows).toHaveCount(100, { timeout: nextListMs });
  await expect(page.getByRole("alert")).toHaveCount(0);
  await workOnOne(page, tasks, rows, token);
  await expect(rows).toHaveCount(99);
  await repeatIncident(page, first!);

  const [second] = await startMany(startIncident, 1);
  await startMany(startTask, 403);
  await page.goto("/#/work");
  await expect(tasks.getByText("100 of 502 tasks are shown.")).toBeVisible({ timeout: nextListMs });
  await expect(rows).toHaveCount(100);
  await workOnOne(page, tasks, rows, token);
  await expect(tasks.getByText("100 of 501 tasks are shown.")).toBeVisible();
  await turnThroughAll(page, tasks, rows);
  await repeatIncident(page, second!);
});

/** Turns from the first page to the last. Nobody works meanwhile, so the pages together have every task once. */
async function turnThroughAll(page: Page, tasks: Locator, rows: Locator): Promise<void> {
  const idsOf = ({ tasks: some }: WorkTaskSnapshot): readonly string[] => some.map(({ task }) => JSON.stringify(task.id));
  let shown = await (await page.request.get("/api/v1/work-tasks")).json() as WorkTaskSnapshot;
  const seen = [...idsOf(shown)];
  for (const many of [100, 100, 100, 100, 1]) {
    const place = shown.nextPage;
    expect(place).toBeDefined();
    const answer = page.waitForResponse((response) => response.ok() && new URL(response.url()).pathname === "/api/v1/work-tasks" && new URL(response.url()).searchParams.get("after") === place);
    await tasks.getByRole("button", { name: "Next page", exact: true }).click();
    shown = await (await answer).json() as WorkTaskSnapshot;
    seen.push(...idsOf(shown));
    await expect(tasks.getByText(`${String(many)} of 501 tasks are shown.`)).toBeVisible();
    await expect(rows).toHaveCount(many);
  }
  expect(shown.nextPage).toBeUndefined();
  expect(seen).toHaveLength(501);
  expect(new Set(seen).size).toBe(501);
}

/** Claims a task in the list, opens it, comes back by its link, reloads it, and completes it. The next look at the list has it no more. */
async function workOnOne(page: Page, tasks: Locator, rows: Locator, token: string): Promise<void> {
  const edit = tasks.getByRole("button", { name: `Edit task: Review request ${token}`, exact: true });
  const complete = tasks.getByRole("button", { name: "Complete task", exact: true });
  await rows.getByRole("button", { name: "Claim", exact: true }).first().click();
  await edit.click();
  await expect(complete).toBeVisible();
  const { tasks: before } = await (await page.request.get("/api/v1/work-tasks")).json() as WorkTaskSnapshot;
  const completed = before.find(({ task, claim }) => claim !== null && task.name === `Review request ${token}`)?.task.id;
  expect(completed).toBeDefined();
  await reopen(page, complete);
  await page.reload();
  await tasks.getByRole("radio", { name: "True", exact: true }).press("Space");
  await complete.click();
  // An answer that takes too long leaves the same completion to be sent again, and the list comes back with the answer.
  const list = tasks.getByRole("button", { name: "Refresh", exact: true });
  const again = tasks.getByRole("button", { name: /^(?:Retry completion|Ask again)$/u });
  await expect(async () => {
    if (await again.isVisible()) await again.click();
    await expect(list).toBeVisible({ timeout: 2_000 });
  }).toPass({ timeout: 60_000 });
  // Only the claimed task has this button, which would also be gone where the completed task came back unclaimed.
  await expect(edit).toHaveCount(0);
  const { tasks: left } = await (await page.request.get("/api/v1/work-tasks")).json() as WorkTaskSnapshot;
  expect(left.map(({ task }) => task.id)).not.toContainEqual(completed);
}

/** Opens the instance's incident from the list, comes back by its link, and sends Retry. */
async function repeatIncident(page: Page, processInstanceId: string): Promise<void> {
  const open = page.getByRole("button", { name: `View incident ${processInstanceId} ServiceTask_Record activation 1 generation 1`, exact: true });
  await expect(async () => {
    await page.goto("about:blank");
    await page.goto("/#/operations?tab=incidents");
    await expect(open).toBeVisible({ timeout: 5_000 });
  }).toPass({ timeout: nextListMs });
  await expect(page.getByRole("alert")).toHaveCount(0);
  await open.click();
  const retry = page.getByRole("button", { name: "Retry", exact: true });
  await expect(retry).toBeVisible();
  await reopen(page, retry);
  await retry.click();
  const list = page.getByRole("heading", { name: "Current incidents", level: 2 });
  const again = page.getByRole("button", { name: "Submit Retry again", exact: true });
  await expect(async () => {
    if (await again.isVisible()) await again.click();
    await expect(list).toBeVisible({ timeout: 2_000 });
  }).toPass({ timeout: 60_000 });
  await expect(open).toHaveCount(0);
}

/** Leaves the page and comes back by the address that somebody would send. */
async function reopen(page: Page, expected: Locator): Promise<void> {
  const link = page.url();
  await page.goto("about:blank");
  await page.goto(link);
  await expect(expected).toBeVisible();
}

type WorkTaskSnapshot = Readonly<{ tasks: readonly Readonly<{ task: Readonly<{ id: unknown; name: string | null }>; claim: unknown }>[]; nextPage?: string }>;

type Start = () => Promise<string>;

async function deploy(request: APIRequestContext, source: string, processId: string): Promise<Start> {
  const deployed = await request.post("/api/v1/definitions", {
    params: { sourceId: `${processId}.bpmn`, semanticProfile: "cibseven-2.2.0" },
    headers: { "content-type": "application/bpmn+xml" },
    data: Buffer.from(source),
  });
  expect(deployed.status(), await deployed.text()).toBe(201);
  return async () => {
    const address = `/api/v1/definitions/${encodeURIComponent(processId)}/versions/1/starts/${crypto.randomUUID()}`;
    const ask = async () => await request.put(address, { headers: { "content-type": "application/json" }, data: '{"initialVariables":[]}', timeout: startAnswerMs });
    const begunMs = performance.now();
    let started = await ask();
    // As every caller is told to: the same address never starts a second instance. Temporal can hold a start up for 30 s (TD-011 in the ledger of its defects).
    for (let repeats = 0; repeats < startRepeats && started.status() === 503 && (await started.text()).includes('"startUndecided"'); repeats += 1) {
      console.warn(`::warning::a start was not decided within 30 s and is asked for again: ${address}`);
      await new Promise((resolve) => { setTimeout(resolve, Number(started.headers()["retry-after"]) * 1_000); });
      started = await ask();
    }
    const tookMs = Math.round(performance.now() - begunMs);
    if (tookMs > slowStartMs) console.warn(`::warning::a start took ${String(tookMs)} ms: ${address}`);
    // 200 where the recovery Worker sent the start before this request did.
    expect([200, 201], await started.text()).toContain(started.status());
    const { instance } = await started.json() as Readonly<{ instance: Readonly<{ processInstanceId: string }> }>;
    return instance.processInstanceId;
  };
}

/** Starts `count` instances, ten at a time. */
async function startMany(start: Start, count: number): Promise<readonly string[]> {
  const started: string[] = [];
  while (started.length < count) {
    started.push(...await Promise.all(Array.from({ length: Math.min(10, count - started.length) }, start)));
  }
  return started;
}
