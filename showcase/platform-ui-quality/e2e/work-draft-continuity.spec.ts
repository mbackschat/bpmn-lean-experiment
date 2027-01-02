import { expect, test } from "@playwright/test";
import type { Page } from "@playwright/test";

import type { PublicStructuredTaskFormV1, PublicTaskDetail, PublicWorkTask } from "../../../platform/contracts/src/work-tasks.ts";

for (const kind of ["boolean", "string"] as const) {
  test(`legacy ${kind} draft survives Form–Diagram–Form and resets for another task @responsive`, async ({ page }) => {
    const details = [legacyDetail(kind, 1), legacyDetail(kind, 2)];
    await installWorkFixtures(page, details);
    await page.goto("/");
    await page.getByRole("button", { name: "Edit task: Review 1", exact: true }).click();
    if (kind === "boolean") await page.getByRole("radio", { name: "False", exact: true }).press("Space");
    else await page.getByRole("textbox", { name: "decision", exact: true }).fill("Keep my exact draft");

    await visitDiagramAndReturn(page);
    if (kind === "boolean") await expect(page.getByRole("radio", { name: "False", exact: true })).toBeChecked();
    else await expect(page.getByRole("textbox", { name: "decision", exact: true })).toHaveValue("Keep my exact draft");

    page.once("dialog", (question) => { void question.accept(); });
    await page.getByRole("button", { name: "Back to tasks" }).click();
    await page.getByRole("button", { name: "Edit task: Review 2", exact: true }).click();
    if (kind === "boolean") {
      await expect(page.getByRole("radio", { name: "False", exact: true })).not.toBeChecked();
      await expect(page.getByRole("radio", { name: "True", exact: true })).not.toBeChecked();
    } else await expect(page.getByRole("textbox", { name: "decision", exact: true })).toHaveValue("");
  });
}

test("a text above what the engine stores is told at its field while one types, is not sent, and is taken once shortened @responsive", async ({ page }) => {
  const requests = await installWorkFixtures(page, [legacyDetail("string", 1)]);
  await page.goto("/");
  await page.getByRole("button", { name: "Edit task: Review 1", exact: true }).click();
  const field = page.getByRole("textbox", { name: "decision", exact: true });
  await expect(field).toHaveAccessibleDescription(/Room for 8,192 more characters/u);
  await field.fill("ä".repeat(4_097));
  await expect(field).toHaveValue("ä".repeat(4_097));
  await expect(page.getByText("Too long by 1 character. Shorten the text.")).toBeVisible();
  await page.getByRole("button", { name: "Complete task", exact: true }).click();
  await expect(field).toBeFocused();
  expect(requests).toHaveLength(0);
  await field.fill("ä".repeat(4_096));
  await expect(page.getByText("Room for 0 more characters.")).toBeVisible();
  await page.getByRole("button", { name: "Complete task", exact: true }).click();
  await expect.poll(() => requests.length).toBe(1);
});

test("a completion the engine refuses tells the person why, and the task can be completed again @responsive", async ({ page }) => {
  await installWorkFixtures(page, [legacyDetail("string", 1)]);
  const submitted: unknown[] = [];
  await page.route("**/api/v1/work-task-completions/**", (route) => {
    const { taskId, submittedValues } = route.request().postDataJSON() as { taskId: unknown; submittedValues: unknown };
    submitted.push(submittedValues);
    const actionId = decodeURIComponent(new URL(route.request().url()).pathname.split("/").at(-1)!);
    return route.fulfill({
      contentType: "application/json",
      body: JSON.stringify(submitted.length > 1 ? { state: "committed", actionId, taskId } : {
        state: "rejected", actionId, taskId, engineResult: { kind: "semantic", outcome: "unsupported", reason: "tooMuchData" },
      }),
    });
  });
  await page.goto("/");
  await page.getByRole("button", { name: "Edit task: Review 1", exact: true }).click();
  const field = page.getByRole("textbox", { name: "decision", exact: true });
  await field.fill("Keep my exact draft");
  await page.getByRole("button", { name: "Complete task", exact: true }).click();
  await expect(page.getByRole("alert")).toContainText("Nothing was changed, and the task stays open. Shorter texts can help");
  await expect(page.getByRole("button", { name: "Back to tasks" })).toBeEnabled();
  await expect(field).toBeEnabled();
  await expect(field).toHaveValue("Keep my exact draft");
  await field.fill("Shorter");
  await page.getByRole("button", { name: "Complete task", exact: true }).click();
  await expect.poll(() => submitted).toEqual(["Keep my exact draft", "Shorter"].map((value) => [{ key: "decision", value: { kind: "string", value } }]));
});

test("structured resolution buttons stay content-sized in narrow containers @responsive", async ({ page }) => {
  await installWorkFixtures(page, [structuredDetail(1)]);
  await page.goto("/");
  await page.locator("main").evaluate((element) => { element.style.maxWidth = "740px"; });
  await page.getByRole("button", { name: "Edit task: Review 1", exact: true }).click();
  for (const name of ["Approve", "Request changes"]) {
    const button = page.getByRole("button", { name, exact: true });
    await expect(button).toBeVisible();
    expect((await button.boundingBox())!.width).toBeLessThan(220);
    expect((await button.boundingBox())!.height).toBeGreaterThanOrEqual(44);
  }
});

test("Work draft survives primary navigation away and back @responsive", async ({ page }) => {
  await installWorkFixtures(page, [structuredDetail(1)]);
  await page.goto("/");
  await page.getByRole("button", { name: "Edit task: Review 1", exact: true }).click();
  await page.getByRole("textbox", { name: "Reference", exact: true }).fill("Workspace draft");
  await page.getByRole("radio", { name: "False", exact: true }).press("Space");
  await page.getByRole("button", { name: "Request changes", exact: true }).click();
  await page.getByRole("textbox", { name: "Reason", exact: true }).fill("Keep the selected action");
  await page.getByRole("link", { name: "Definitions", exact: true }).click();
  await expect(page.getByRole("textbox", { name: "Reference", exact: true })).toHaveCount(0);
  await page.getByRole("link", { name: "Work", exact: true }).click();
  await expect(page.getByRole("textbox", { name: "Reference", exact: true })).toHaveValue("Workspace draft");
  await expect(page.getByRole("radio", { name: "False", exact: true })).toBeChecked();
  await expect(page.getByRole("textbox", { name: "Reason", exact: true })).toHaveValue("Keep the selected action");
});

test("a file that an update took away costs only its part of an open page, not what was entered @responsive", async ({ page }) => {
  await installWorkFixtures(page, [legacyDetail("string", 1)]);
  await page.goto("/");
  await page.getByRole("button", { name: "Edit task: Review 1", exact: true }).click();
  await page.getByRole("textbox", { name: "decision", exact: true }).fill("Keep my exact draft");
  await page.route(/\/assets\/(?:definition-diagram|deferred-definition-workspace)-[^/]*\.js$/u, (route) => route.fulfill({ status: 404 }));

  await page.getByRole("tab", { name: "Diagram", exact: true }).click();
  await expect(page.getByRole("tabpanel", { name: "Diagram", exact: true }).getByRole("alert")).toContainText("This part of the page could not be loaded.");
  await page.getByRole("tab", { name: "Form", exact: true }).click();
  await expect(page.getByRole("textbox", { name: "decision", exact: true })).toHaveValue("Keep my exact draft");

  await page.getByRole("link", { name: "Definitions", exact: true }).click();
  await expect(page.getByRole("alert").filter({ visible: true })).toContainText("This part of the page could not be loaded.");
  await page.getByRole("link", { name: "Work", exact: true }).click();
  await expect(page.getByRole("textbox", { name: "decision", exact: true })).toHaveValue("Keep my exact draft");
});

test("half a date is refused at its field and never sent as a blank one @responsive", async ({ page }) => {
  const detail = structuredDetail(1);
  const form = detail.form as PublicStructuredTaskFormV1;
  const { form: definition } = form.taskDefinition;
  const fields = definition.fields.map((field) => field.key === "attachments"
    ? { key: "due", label: "Due", kind: "date" as const, defaultValue: null, helpText: null, visibleForActions: "all" as const, requiredForActions: [] } : field);
  const requests = await installWorkFixtures(page, [{ ...detail, form: {
    ...form, taskDefinition: { ...form.taskDefinition, form: { ...definition, fields } },
    fields: form.fields.map((field) => field.key === "attachments" ? { ...field, key: "due" } : field),
  } }]);
  await page.goto("/");
  await page.getByRole("button", { name: "Edit task: Review 1", exact: true }).click();
  await page.getByRole("textbox", { name: "Reference", exact: true }).fill("Draft-4711");
  await page.locator('input[name="due"]').pressSequentially("12");
  await page.getByRole("button", { name: "Approve", exact: true }).click();
  await expect(page.getByRole("alert")).toContainText("Enter a valid calendar date.");
  expect(requests).toHaveLength(0);
  await page.locator('input[name="due"]').fill("2026-12-30");
  await page.locator('input[name="due"]').fill("");
  await page.getByRole("button", { name: "Approve", exact: true }).click();
  await expect.poll(() => requests.length).toBe(1);
  expect(requests[0]!.body).toMatchObject({ fields: { due: null } });
});

test("a value that changes under an open form is shown before anything is submitted, also when the first submission was lost @responsive", async ({ page }) => {
  const shown = structuredDetail(1);
  const holding = (reference: string, version: string): PublicTaskDetail => {
    const form = shown.form as PublicStructuredTaskFormV1;
    return { ...shown, form: { ...form,
      fields: form.fields.map((field) => field.key === "reference" ? { ...field, currentValue: { kind: "string", value: reference } } : field),
      valueVersions: [version, ...form.valueVersions.slice(1)],
    } } as PublicTaskDetail;
  };
  let detail = holding("Offer 500", "A".repeat(22));
  const requests: { path: string; body: Readonly<{ taskId: unknown; shownVersions: readonly string[]; fields: unknown }> }[] = [];
  await page.route("**/api/v1/**", (route) => {
    const request = route.request();
    const path = new URL(request.url()).pathname;
    const json = (body: unknown, status = 200) => route.fulfill({ status, contentType: "application/json", body: JSON.stringify(body) });
    if (request.method() === "GET" && path === "/api/v1/work-tasks") return json({ tasks: [detail.workTask] });
    if (request.method() === "GET" && path.startsWith("/api/v1/work-tasks/")) return json(detail);
    if (request.method() !== "PUT") return json({ error: { code: "notFound", message: "Not in this fixture." } }, 404);
    const body = request.postDataJSON() as typeof requests[number]["body"];
    requests.push({ path, body });
    if (requests.length === 1) return route.abort("connectionfailed");
    return body.shownVersions[0] === detail.form?.valueVersions[0]
      ? json({ state: "committed", actionId: decodeURIComponent(path.split("/").at(-1)!), taskId: body.taskId })
      : json({ error: { code: "formValidationFailed", message: "The form was not accepted.", issues: [{ code: "currentValueChanged", target: { kind: "field", key: "reference" } }] } }, 422);
  });
  await page.goto("/");
  await page.getByRole("button", { name: "Edit task: Review 1", exact: true }).click();
  const reference = page.getByRole("textbox", { name: "Reference", exact: true });
  await expect(reference).toHaveValue("Offer 500");
  await page.getByRole("radio", { name: "False", exact: true }).press("Space");
  await page.getByRole("button", { name: "Approve", exact: true }).click();
  await expect(page.getByRole("button", { name: "Retry completion" })).toBeVisible();

  detail = holding("Offer 5000", "B".repeat(22));
  await page.getByRole("button", { name: "Retry completion" }).click();
  await expect(page.getByRole("alert")).toContainText("Reference was changed while you had this form open. Compare the values, then submit again.");
  await expect(page.getByText("When you opened it: “Offer 500”. Stored now: “Offer 5000”.")).toBeVisible();
  await expect(page.getByText("Your first submission got no answer.")).toBeVisible();
  await expect(page.getByRole("button", { name: "Back to tasks" })).toBeEnabled();
  await expect(reference).toHaveValue("Offer 5000");
  await expect(page.getByRole("radio", { name: "False", exact: true })).toBeChecked();
  expect(requests).toHaveLength(2);
  expect(requests[1]).toEqual(requests[0]);

  await page.getByRole("button", { name: "Approve", exact: true }).click();
  await expect(page.getByRole("table", { name: "Current tasks" })).toBeVisible();
  expect(requests).toHaveLength(3);
  expect(requests[2]!.path).not.toBe(requests[0]!.path);
  expect(requests[2]!.body).toMatchObject({ fields: { reference: "Offer 5000", notify: false } });
  expect(requests[2]!.body.shownVersions[0]).toBe("B".repeat(22));
});

test("retained completion makes radio and checkbox choices visibly unavailable @responsive", async ({ page }) => {
  await installWorkFixtures(page, [structuredDetail(1)]);
  await page.goto("/");
  await page.getByRole("button", { name: "Edit task: Review 1", exact: true }).click();
  await page.getByRole("textbox", { name: "Reference", exact: true }).fill("Pending delivery");
  await page.getByRole("checkbox", { name: "Receipt", exact: true }).press("Space");
  await page.getByRole("button", { name: "Approve", exact: true }).click();
  await expect(page.getByRole("button", { name: "Retry completion" })).toBeVisible();
  await expect(page.getByRole("button", { name: "Back to tasks" })).toBeDisabled();
  for (const control of [page.getByRole("radio", { name: "True", exact: true }), page.getByRole("checkbox", { name: "Receipt", exact: true })]) {
    await expect(control).toBeDisabled();
    const label = control.locator("xpath=ancestor::label[1]");
    await expect(label).toHaveCSS("cursor", "not-allowed");
    expect(await label.evaluate((element) => getComputedStyle(element).color)).toBe("rgb(82, 100, 95)");
  }
});

test("structured input and selected resolution survive tabs, including exact completion retry @responsive", async ({ page }) => {
  const requests = await installWorkFixtures(page, [structuredDetail(1), structuredDetail(2)]);
  await page.goto("/");
  await page.getByRole("button", { name: "Edit task: Review 1", exact: true }).click();
  await page.getByRole("textbox", { name: "Reference", exact: true }).fill("Draft-4711");
  await page.getByRole("radio", { name: "False", exact: true }).press("Space");
  await page.getByRole("button", { name: "Request changes", exact: true }).click();
  await page.getByRole("textbox", { name: "Reason", exact: true }).fill("Retain this explanation");
  await visitDiagramAndReturn(page);
  await expect(page.getByRole("textbox", { name: "Reference", exact: true })).toHaveValue("Draft-4711");
  await expect(page.getByRole("radio", { name: "False", exact: true })).toBeChecked();
  await expect(page.getByRole("textbox", { name: "Reason", exact: true })).toHaveValue("Retain this explanation");
  expect(requests).toHaveLength(0);

  await page.getByRole("button", { name: "Request changes", exact: true }).click();
  await expect(page.getByRole("button", { name: "Retry completion" })).toBeVisible();
  expect(requests).toHaveLength(1);
  expect(requests[0]!.body).toMatchObject({
    resolutionActionId: "changes", fields: { reference: "Draft-4711", notify: false, reason: "Retain this explanation" },
  });
  await visitDiagramAndReturn(page);
  await expect(page.getByRole("textbox", { name: "Reference", exact: true })).toHaveValue("Draft-4711");
  await expect(page.getByRole("textbox", { name: "Reason", exact: true })).toHaveValue("Retain this explanation");
  await expect(page.getByRole("textbox", { name: "Reference", exact: true })).toBeDisabled();
  await page.getByRole("button", { name: "Retry completion" }).click();
  await expect(page.getByRole("table", { name: "Current tasks" })).toBeVisible();
  expect(requests).toHaveLength(2);
  expect(requests[1]).toEqual(requests[0]);

  await page.getByRole("button", { name: "Edit task: Review 2", exact: true }).click();
  await expect(page.getByRole("textbox", { name: "Reference", exact: true })).toHaveValue("");
  await expect(page.getByRole("radio", { name: "True", exact: true })).toBeChecked();
  await expect(page.getByRole("textbox", { name: "Reason", exact: true })).toHaveCount(0);
});

test("a stored value that does not fit a structured Boolean is told beside the empty choice, which its actions require @responsive", async ({ page }) => {
  const requests = await installWorkFixtures(page, [structuredDetail(1, true)]);
  await page.goto("/");
  await page.getByRole("button", { name: "Edit task: Review 1", exact: true }).click();
  const panel = page.getByRole("tabpanel", { name: "Form", exact: true });
  await expect(panel.getByRole("note")).toContainText("Stored here: “false”, which is neither true nor false. Enter a value.");
  await expect(panel.getByRole("radio", { name: "False", exact: true })).not.toBeChecked();
  await expect(panel.getByRole("radio", { name: "True", exact: true })).not.toBeChecked();
  await panel.getByRole("textbox", { name: "Reference", exact: true }).fill("Draft-4711");
  await panel.getByRole("button", { name: "Approve", exact: true }).click();
  await expect(panel.getByRole("alert")).toContainText("Enter a value for this required field.");
  expect(requests).toHaveLength(0);
  await panel.getByRole("radio", { name: "False", exact: true }).press("Space");
  await panel.getByRole("button", { name: "Approve", exact: true }).click();
  await expect(page.getByRole("button", { name: "Retry completion" })).toBeVisible();
  expect(requests[0]!.body).toMatchObject({ resolutionActionId: "approve", fields: { reference: "Draft-4711", notify: false } });
});

test("a double click on Keep about a stored value that no form can show does not go on to remove it", async ({ page }) => {
  const shown = structuredDetail(1);
  const hiding = (version: string): PublicTaskDetail => {
    const form = shown.form as PublicStructuredTaskFormV1;
    return { ...shown, form: { ...form,
      fields: form.fields.map((field) => field.key === "attachments" ? { ...field, currentValue: { kind: "unsupported" }, compatibility: "incompatible" } : field),
      valueVersions: [...form.valueVersions.slice(0, 2), version, ...form.valueVersions.slice(3)],
    } } as PublicTaskDetail;
  };
  let detail = hiding("A".repeat(22));
  await page.route("**/api/v1/**", (route) => {
    const request = route.request();
    const path = new URL(request.url()).pathname;
    const json = (body: unknown, status = 200) => route.fulfill({ status, contentType: "application/json", body: JSON.stringify(body) });
    if (request.method() === "GET" && path === "/api/v1/work-tasks") return json({ tasks: [detail.workTask] });
    if (request.method() === "GET" && path.startsWith("/api/v1/work-tasks/")) return json(detail);
    if (request.method() !== "PUT") return json({ error: { code: "notFound", message: "Not in this fixture." } }, 404);
    detail = hiding("B".repeat(22));
    return json({ error: { code: "formValidationFailed", message: "The form was not accepted.", issues: [{ code: "currentValueChanged", target: { kind: "field", key: "attachments" } }] } }, 422);
  });
  await page.goto("/");
  await page.getByRole("button", { name: "Edit task: Review 1", exact: true }).click();
  const panel = page.getByRole("tabpanel", { name: "Form", exact: true });
  await panel.getByRole("textbox", { name: "Reference", exact: true }).fill("Draft-4711");
  await panel.getByRole("button", { name: "Approve", exact: true }).click();

  const note = panel.getByRole("note").filter({ hasText: "Stored here" });
  const keep = note.getByRole("button", { name: "Keep what is stored now", exact: true });
  const remove = note.getByRole("button", { name: "Remove the stored value", exact: true });
  await expect(keep).toBeEnabled();
  await keep.scrollIntoViewIfNeeded();
  const box = (await keep.boundingBox())!;
  const [x, y] = [box.x + box.width / 2, box.y + box.height / 2];
  await page.mouse.click(x, y);
  await expect(keep).toHaveCount(0);
  // The case under test: the button that removes now stands where the pressed one was.
  const there = (await remove.boundingBox())!;
  expect(x >= there.x && x <= there.x + there.width && y >= there.y && y <= there.y + there.height).toBe(true);
  await page.mouse.down({ clickCount: 2 });
  await page.mouse.up({ clickCount: 2 });
  await expect(note).toContainText("If you enter nothing, it stays.");
  await expect(remove).toBeVisible();

  await remove.click();
  await expect(note).toContainText("It is removed if you submit.");
});

async function visitDiagramAndReturn(page: Page): Promise<void> {
  await page.getByRole("tab", { name: "Diagram", exact: true }).click();
  await expect(page.getByRole("tabpanel", { name: "Diagram", exact: true })).toBeVisible();
  await expect(page.getByRole("textbox")).toHaveCount(0);
  await expect(page.getByRole("radio")).toHaveCount(0);
  await page.keyboard.press("Tab");
  expect(await page.evaluate(() => {
    const panel = document.activeElement?.closest('[role="tabpanel"]');
    return panel === null || panel === undefined || !panel.querySelector('input[name="decision"], input[name="reference"]');
  })).toBe(true);
  await page.getByRole("tab", { name: "Form", exact: true }).click();
}

function task(activation: number): PublicWorkTask {
  return {
    task: { id: { processInstanceId: "draft-instance", elementId: "Review", activation },
      name: `Review ${activation}`, state: "active",
      metadata: { assignment: { candidates: [{ kind: "group", id: "reviewers" }] } } },
    hostingInstance: { processInstanceId: "draft-instance", definition: {
      processId: "DraftReview", version: 1, semanticProfile: "bpmn-2.0.2",
      source: { kind: "bpmnSource", id: "draft-review", sha256: "a".repeat(64), byteLength: 100,
        declaredEncoding: "UTF-8", decodedAs: "UTF-8" },
      sourceOverlay: null,
      startCapabilities: { messageStarts: [], timerStarts: [] },
    } },
    claimGeneration: 1, claim: { actorId: "demo-user", generation: 1 }, claimableByCurrentActor: true,
  };
}

function legacyDetail(type: "boolean" | "string", activation: number): PublicTaskDetail {
  const workTask = task(activation);
  return {
    workTask: { ...workTask, task: { ...workTask.task, metadata: {
      assignment: { candidates: [{ kind: "group", id: "reviewers" }] },
      form: { fields: [{ key: "decision", type }] },
    } } },
    form: { fields: [{ key: "decision", type, currentValue: { kind: "absent" }, compatibility: "compatible" }], valueVersions: ["RBNvo1WzZ4oRRq0W9-hkng"] },
  };
}

function structuredDetail(activation: number, incompatible = false): PublicTaskDetail {
  const workTask = task(activation);
  const form: PublicStructuredTaskFormV1 = {
    schemaVersion: "bpmn-lean-structured-task-form/v1",
    catalogIdentity: { processId: "DraftReview", version: 1, sourceSha256: "a".repeat(64),
      semanticProfile: workTask.hostingInstance.definition.semanticProfile },
    taskDefinition: { elementId: "Review", description: "Review the request and explain any changes.", worklistPriority: 50,
      form: { schemaVersion: "bpmn-lean-structured-form/v1", resolutionVariable: "resolution",
        actions: [
          { id: "approve", label: "Approve", intent: "primary", resolutionValue: "approved" },
          { id: "changes", label: "Request changes", intent: "neutral", resolutionValue: "changes-requested" },
        ],
        fields: [
          { key: "reference", label: "Reference", kind: "text", multiline: false, minLength: 1, maxLength: 200,
            defaultValue: null, helpText: null, visibleForActions: "all", requiredForActions: ["approve", "changes"] },
          { key: "notify", label: "Notify submitter", kind: "boolean", defaultValue: true, helpText: null,
            visibleForActions: "all", requiredForActions: ["approve", "changes"] },
          { key: "attachments", label: "Attachments", kind: "multipleChoice", defaultValue: [], helpText: null,
            visibleForActions: "all", requiredForActions: [], options: [{ value: "receipt", label: "Receipt" }], maxItems: 1 },
          { key: "reason", label: "Reason", kind: "text", multiline: true, minLength: 1, maxLength: 200,
            defaultValue: null, helpText: null, visibleForActions: ["changes"], requiredForActions: ["changes"] },
        ],
      } },
    fields: [
      { key: "reference", currentValue: { kind: "absent" }, compatibility: "compatible" },
      { key: "notify", currentValue: incompatible ? { kind: "string", value: "false" } : { kind: "absent" },
        compatibility: incompatible ? "incompatible" : "compatible" },
      { key: "attachments", currentValue: { kind: "absent" }, compatibility: "compatible" },
      { key: "reason", currentValue: { kind: "absent" }, compatibility: "compatible" },
    ],
    valueVersions: Array<string>(4).fill("RBNvo1WzZ4oRRq0W9-hkng"),
  };
  return { workTask: { ...workTask, catalogPresentation: { worklistPriority: 50 } }, form };
}

async function installWorkFixtures(page: Page, details: readonly PublicTaskDetail[]) {
  const requests: { path: string; body: unknown }[] = [];
  await page.route("**/api/v1/**", async (route) => {
    const request = route.request();
    const path = new URL(request.url()).pathname;
    const json = (body: unknown, status = 200) => route.fulfill({ status, contentType: "application/json", body: JSON.stringify(body) });
    if (request.method() === "GET" && path === "/api/v1/work-tasks") return json({ tasks: details.map((detail) => detail.workTask) });
    if (request.method() === "GET" && path.startsWith("/api/v1/work-tasks/")) {
      const detail = details.find(({ workTask }) => path.endsWith(`/Review/${workTask.task.id.activation}`));
      if (detail !== undefined) return json(detail);
    }
    if (request.method() === "PUT" && path.startsWith("/api/v1/work-task-completions/")) {
      const body = request.postDataJSON() as { taskId: unknown };
      requests.push({ path, body });
      if (requests.length === 1) return route.abort("connectionfailed");
      return json({ state: "committed", actionId: decodeURIComponent(path.split("/").at(-1)!), taskId: body.taskId });
    }
    return json({ error: { code: "notFound", message: "No diagram presentation is available in this fixture." } }, 404);
  });
  return requests;
}
