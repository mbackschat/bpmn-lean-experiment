import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";

import type {
  HumanTaskCatalogV1,
  StructuredWorkCompletionRequestV1,
  WorkAuditEvent,
} from "@bpmn-lean/platform-contracts";
import {
  decodeWorkCompletionRequest,
  parseStrictJson,
  withoutPerson,
} from "@bpmn-lean/platform-contracts";
import {
  FakeActorResolver,
  OperationsAuthorizationPolicy,
  TaskAuthorizationPolicy,
} from "@bpmn-lean/platform-identity-policy";
import {
  SqliteWorkRepository,
  WorkAuditOutboxService,
  WorkMutationService,
  WorkService,
  WorkTaskDetailService,
} from "@bpmn-lean/platform-work";
import type { EngineInputVariable } from "@bpmn-lean/platform-work";

const definition = {
  processId: "ExpenseReview",
  version: 3,
  source: {
    kind: "bpmnSource" as const,
    id: "expense-review.bpmn",
    sha256: "a".repeat(64),
    byteLength: 512,
    declaredEncoding: null,
    decodedAs: "UTF-8" as const,
  },
  semanticProfile: "bpmn-2.0.2",
  startCapabilities: { messageStarts: [], timerStarts: [] },
  sourceOverlay: null,
};

const task = {
  id: { processInstanceId: "host-1", elementId: "ReviewExpense", activation: 1 },
  name: "Review expense",
  state: "active" as const,
  metadata: {
    assignment: { candidates: [{ kind: "group" as const, id: "reviewers" }] as const },
  },
};

const catalog = {
  schemaVersion: "bpmn-lean-human-task-catalog/v1",
  processId: definition.processId,
  semanticProfile: definition.semanticProfile,
  sourceSha256: definition.source.sha256,
  tasks: [{
    elementId: task.id.elementId,
    description: "Review the exception and select a resolution.",
    worklistPriority: 80,
    form: {
      schemaVersion: "bpmn-lean-structured-form/v1",
      fields: [{
        key: "riskFlags",
        label: "Risk flags",
        helpText: null,
        defaultValue: null,
        visibleForActions: "all",
        requiredForActions: [],
        kind: "multipleChoice",
        options: [
          { value: "high", label: "High" },
          { value: "low", label: "Low" },
        ],
        maxItems: 2,
      }, {
        key: "resolutionReason",
        label: "Resolution reason",
        helpText: null,
        defaultValue: null,
        visibleForActions: ["abort"],
        requiredForActions: ["abort"],
        kind: "text",
        multiline: true,
        minLength: 1,
        maxLength: 1_000,
      }],
      actions: [{
        id: "approve",
        label: "Approve",
        intent: "primary",
        resolutionValue: "approved",
      }, {
        id: "abort",
        label: "Abort",
        intent: "destructive",
        resolutionValue: "aborted",
      }],
      resolutionVariable: "resolution",
    },
  }],
} as const;

test("Abort without resolutionReason is rejected before engine dispatch", async () => {
  const harness = await createHarness();
  try {
    await claim(harness);
    const before = harness.audit.length;
    const result = await harness.service.completeTask(
      "abort-1",
      structuredRequest("abort", { riskFlags: [] }),
    );
    assert.deepEqual(result, {
      kind: "formValidationFailed",
      issues: [{
        code: "requiredFieldMissing",
        target: { kind: "field", key: "resolutionReason" },
      }],
    });
    assert.equal(harness.completionCalls, 0);
    assert.equal(harness.audit.length, before);
  } finally {
    await harness.close();
  }
});

test("multiple-choice permutations share one canonical retained identity", async () => {
  const harness = await createHarness();
  try {
    await claim(harness);
    const first = await harness.service.completeTask(
      "approve-1",
      structuredRequest("approve", { riskFlags: ["low", "high"] }),
    );
    const retry = await harness.service.completeTask(
      "approve-1",
      structuredRequest("approve", { riskFlags: ["high", "low"] }),
    );
    assert.deepEqual(retry, first);
    assert.equal(harness.completionCalls, 1);
    assert.deepEqual(harness.lastSubmittedValues, [{
      name: "resolution",
      value: { kind: "string", value: "approved" },
    }, {
      name: "resolutionReason",
      value: { kind: "kept" },
    }, {
      name: "riskFlags",
      value: { kind: "stringList", value: ["high", "low"] },
    }]);
  } finally {
    await harness.close();
  }
});

test("invalid structured input reserves nothing and calls the gateway zero times", async () => {
  const harness = await createHarness();
  try {
    await claim(harness);
    const beforeAudit = structuredClone(harness.audit);
    const result = await harness.service.completeTask(
      "invalid-1",
      structuredRequest("approve", { unexpected: "secret" }),
    );
    assert.deepEqual(result, {
      kind: "formValidationFailed",
      issues: [{
        code: "unknownField",
        target: { kind: "field", key: "unexpected" },
      }],
    });
    assert.equal(harness.completionCalls, 0);
    assert.equal(await harness.repository.getCompletionAction("invalid-1"), null);
    assert.deepEqual(harness.audit, beforeAudit);
  } finally {
    await harness.close();
  }
});

test("a value that does not fit its field stays under every action, and a repeat of one that left it is the same request", async () => {
  for (const [action, fields] of [["approve", { riskFlags: [] }], ["abort", { resolutionReason: "Duplicate" }]] as const) {
    const harness = await createHarness({
      inputVariables: [{ name: "resolutionReason", value: { kind: "integer", value: 7 } }, { name: "riskFlags", value: { kind: "string", value: "high" } }],
    });
    try {
      await claim(harness);
      const request = structuredRequest(action, fields);
      const first = await harness.service.completeTask("action-1", request);
      assert.ok(first.kind === "result" && first.result.state === "committed", JSON.stringify(first));
      const kept = action === "approve" ? "resolutionReason" : "riskFlags";
      assert.deepEqual((harness.lastSubmittedValues as readonly Readonly<{ name: string }>[]).find(({ name }) => name === kept),
        { name: kept, value: { kind: "kept" } });
      assert.deepEqual(await harness.service.completeTask("action-1", request), first);
      assert.deepEqual(await harness.service.completeTask("action-1", structuredRequest(action, { ...fields, [kept]: null })), { kind: "conflict" });
      assert.equal(harness.completionCalls, 1);
    } finally {
      await harness.close();
    }
  }
});

const reason = (value: string): EngineInputVariable => ({ name: "resolutionReason", value: { kind: "string", value } });
const high: EngineInputVariable = { name: "riskFlags", value: { kind: "stringList", value: ["high"] } };

test("a field that another step changed since it was shown stops the completion, touched or not, until its new value was shown", async () => {
  for (const fields of [{ riskFlags: ["high"] }, { riskFlags: ["low"] }, {}]) {
    const harness = await createHarness({ inputVariables: [high] });
    try {
      await claim(harness);
      const shown = await harness.versions();
      const before = structuredClone(harness.audit);
      harness.store([{ name: "riskFlags", value: { kind: "stringList", value: ["high", "low"] } }]);
      const request = structuredRequest("approve", fields);
      assert.deepEqual(await harness.service.completeTask("approve-1", { ...request, shownVersions: shown }), {
        kind: "formValidationFailed", issues: [{ code: "currentValueChanged", target: { kind: "field", key: "riskFlags" } }],
      });
      assert.deepEqual([harness.completionCalls, await harness.repository.getCompletionAction("approve-1"), harness.audit], [0, null, before]);
      const again = await harness.service.completeTask("approve-2", { ...request, shownVersions: await harness.versions() });
      assert.equal(again.kind, "result", JSON.stringify(again));
      assert.equal(harness.completionCalls, 1);
    } finally {
      await harness.close();
    }
  }
});

test("a value that changes again after the stop is stopped again, until the last one was shown", async () => {
  const flags = (...value: string[]): EngineInputVariable => ({ name: "riskFlags", value: { kind: "stringList", value } });
  const harness = await createHarness({ inputVariables: [high] });
  try {
    await claim(harness);
    const send = async (actionId: string, shownVersions: readonly string[]) => {
      const result = await harness.service.completeTask(actionId, { ...structuredRequest("approve", { riskFlags: ["high"] }), shownVersions });
      return result.kind;
    };
    const opened = await harness.versions();
    harness.store([flags("low")]);
    assert.equal(await send("first", opened), "formValidationFailed");
    const shown = await harness.versions();
    harness.store([flags("high", "low")]);
    assert.equal(await send("second", shown), "formValidationFailed");
    assert.equal(harness.completionCalls, 0);
    assert.equal(await send("third", await harness.versions()), "result");
  } finally {
    await harness.close();
  }
});

test("a repeat that is stopped for a changed value was not carried out, and a first submission that arrives later is stopped too", async () => {
  const harness = await createHarness({ inputVariables: [high] });
  try {
    await claim(harness);
    const request = { ...structuredRequest("approve", { riskFlags: ["high"] }), shownVersions: await harness.versions() };
    harness.store([{ name: "riskFlags", value: { kind: "stringList", value: ["low"] } }]);
    for (const sent of ["the repeat", "the first one, late"]) {
      assert.equal((await harness.service.completeTask("complete-1", request)).kind, "formValidationFailed", sent);
      assert.equal(await harness.repository.getCompletionAction("complete-1"), null, sent);
    }
    assert.equal(harness.completionCalls, 0);
  } finally {
    await harness.close();
  }
});

test("a first submission that was compared before the change is still carried out after its repeat was stopped", async () => {
  const harness = await createHarness({ inputVariables: [high] });
  try {
    await claim(harness);
    const request = { ...structuredRequest("approve", { riskFlags: ["high"] }), shownVersions: await harness.versions() };
    let go = (): void => undefined;
    const reached = new Promise<void>((resolve) => {
      harness.holdReservations(async () => { resolve(); await new Promise<void>((release) => { go = release; }); });
    });
    const first = harness.service.completeTask("complete-1", request);
    await reached;
    harness.store([{ name: "riskFlags", value: { kind: "stringList", value: ["low"] } }]);
    assert.equal((await harness.service.completeTask("complete-1", request)).kind, "formValidationFailed");
    harness.holdReservations(async () => undefined);
    go();
    const result = await first;
    assert.equal(result.kind === "result" && result.result.state, "committed", "so no page may say that nothing is to come");
    assert.equal(harness.completionCalls, 1);
  } finally {
    await harness.close();
  }
});

test("a changed field that the action hides stops nothing and is kept", async () => {
  const harness = await createHarness({ inputVariables: [reason("first")] });
  try {
    await claim(harness);
    const shownVersions = await harness.versions();
    harness.store([reason("second")]);
    assert.equal((await harness.service.completeTask("approve-1", { ...structuredRequest("approve", { riskFlags: [] }), shownVersions })).kind, "result");
    assert.deepEqual(harness.lastSubmittedValues[1], { name: "resolutionReason", value: { kind: "kept" } });
  } finally {
    await harness.close();
  }
});

test("a repeat and a recovery of a completion that wrote its own values are not stopped by them", async () => {
  const harness = await createHarness({ inputVariables: [high] });
  try {
    await claim(harness);
    const request = { ...structuredRequest("approve", { riskFlags: ["low"] }), shownVersions: await harness.versions() };
    harness.loseAnswers(true);
    const lost = await harness.service.completeTask("approve-1", request);
    assert.ok(lost.kind === "result" && lost.result.state === "indeterminate", JSON.stringify(lost));
    harness.store([{ name: "riskFlags", value: { kind: "stringList", value: ["low"] } }]);
    assert.deepEqual(await harness.service.completeTask("approve-1", request), lost);
    harness.loseAnswers(false);
    assert.equal((await harness.service.recoverCompletion("approve-1"))?.state, "committed");
    const repeat = await harness.service.completeTask("approve-1", request);
    assert.ok(repeat.kind === "result" && repeat.result.state === "committed", JSON.stringify(repeat));
  } finally {
    await harness.close();
  }
});

/** The task's form with sixteen texts that it shows and one blank field, and what the instance stores in them. */
const longForm = () => {
  const [longTask] = catalog.tasks;
  const text = longTask.form.fields[1];
  const keys = Array.from({ length: 16 }, (_, index) => `text${String(index).padStart(2, "0")}`);
  const fields = [...keys, "agreed"].map((key) => ({ ...text, key, visibleForActions: "all" as const, requiredForActions: key === "agreed" ? [] : ["approve"], maxLength: 8_192 }));
  const stored = (letter: string): EngineInputVariable[] => keys.map((name) => ({ name, value: { kind: "string", value: letter.repeat(8_192) } }));
  return {
    catalog: { ...catalog, tasks: [{ ...longTask, form: { ...longTask.form, fields } }] } as HumanTaskCatalogV1, stored,
    entries: (letter: string) => Object.fromEntries(keys.map((key) => [key, letter.repeat(8_192)])),
  };
};

test("a repeat of a completion that kept long texts is the same request, also when they have changed since, and another text is not", async () => {
  const { catalog: withLongForm, stored, entries } = longForm();
  for (const shown of [entries("a"), {}]) {
    const harness = await createHarness({ catalog: withLongForm, inputVariables: stored("a") });
    try {
      await claim(harness);
      const request = { ...structuredRequest("approve", { ...shown, agreed: "yes" }), shownVersions: await harness.versions() };
      const first = await harness.service.completeTask("approve-1", request);
      assert.ok(first.kind === "result" && first.result.state === "committed", JSON.stringify(first).slice(0, 300));
      const kept = (harness.lastSubmittedValues as readonly Readonly<{ value: Readonly<{ kind: string }> }>[]).filter(({ value }) => value.kind === "kept");
      assert.equal(kept.length, 9);
      const binding = (await harness.repository.getCompletionAction("approve-1"))?.binding;
      assert.ok(binding !== undefined && "structuredCompletion" in binding);
      assert.deepEqual(binding.structuredCompletion.shownVersions, request.shownVersions, "the only record of which kept texts were approved");
      harness.store(stored("z"));
      assert.deepEqual(await harness.service.completeTask("approve-1", request), first);
      for (const other of [{ text00: "other" }, { text15: "other" }, { agreed: "no" }]) {
        assert.deepEqual(await harness.service.completeTask("approve-1", { ...request, fields: { ...request.fields, ...other } }), { kind: "conflict" }, JSON.stringify(other));
      }
      assert.equal(harness.completionCalls, 1);
    } finally {
      await harness.close();
    }
  }
});

test("a long text that another step changed since it was shown stops the completion and is not kept unseen", async () => {
  const { catalog: withLongForm, stored } = longForm();
  const harness = await createHarness({ catalog: withLongForm, inputVariables: stored("a") });
  try {
    await claim(harness);
    const request = { ...structuredRequest("approve", { agreed: "yes" }), shownVersions: await harness.versions() };
    harness.store([...stored("a").slice(0, 15), { name: "text15", value: { kind: "string", value: "changed" } }]);
    assert.deepEqual(await harness.service.completeTask("approve-1", request), {
      kind: "formValidationFailed", issues: [{ code: "currentValueChanged", target: { kind: "field", key: "text15" } }],
    });
    assert.equal(harness.completionCalls, 0);
  } finally {
    await harness.close();
  }
});

test("unknown __proto__ input remains visible to validation and mutates nothing", async () => {
  const harness = await createHarness();
  try {
    await claim(harness);
    const beforeAudit = structuredClone(harness.audit);
    const result = await harness.service.completeTask(
      "unknown-proto-1",
      decodedStructuredRequest("approve", `{"__proto__":"secret"}`),
    );
    assert.deepEqual(result, {
      kind: "formValidationFailed",
      issues: [{
        code: "unknownField",
        target: { kind: "field", key: "__proto__" },
      }],
    });
    assert.equal(harness.completionCalls, 0);
    assert.equal(await harness.repository.getCompletionAction("unknown-proto-1"), null);
    assert.deepEqual(harness.audit, beforeAudit);
  } finally {
    await harness.close();
  }
});

test("catalog-bound __proto__ input reaches the canonical engine patch as data", async () => {
  const protoCatalog: HumanTaskCatalogV1 = {
    ...catalog,
    tasks: [{
      ...catalog.tasks[0],
      form: {
        ...catalog.tasks[0].form,
        fields: [{
          key: "__proto__",
          label: "Prototype review",
          helpText: null,
          defaultValue: null,
          visibleForActions: "all",
          requiredForActions: ["approve"],
          kind: "text",
          multiline: false,
          minLength: 1,
          maxLength: 100,
        }],
      },
    }],
  };
  const harness = await createHarness({ catalog: protoCatalog });
  try {
    await claim(harness);
    const result = await harness.service.completeTask(
      "valid-proto-1",
      decodedStructuredRequest("approve", `{"__proto__":"reviewed"}`),
    );
    assert.equal(result.kind, "result");
    assert.equal(harness.completionCalls, 1);
    assert.deepEqual(harness.lastSubmittedValues, [{
      name: "__proto__",
      value: { kind: "string", value: "reviewed" },
    }, {
      name: "resolution",
      value: { kind: "string", value: "approved" },
    }]);
  } finally {
    await harness.close();
  }
});

test("a repeat under one action that submits other fields is a conflict, whatever values they resolve to", async () => {
  const reason = { resolutionReason: "Duplicate" };
  for (const [first, repeat] of [
    [{ ...reason, riskFlags: ["high"] }, reason],
    [reason, { ...reason, riskFlags: null }],
  ]) {
    const harness = await createHarness();
    try {
      await claim(harness);
      assert.equal((await harness.service.completeTask("abort-1", structuredRequest("abort", first!))).kind, "result");
      assert.deepEqual(await harness.service.completeTask("abort-1", structuredRequest("abort", repeat!)), { kind: "conflict" });
      assert.equal(harness.completionCalls, 1);
    } finally {
      await harness.close();
    }
  }
});

test("a repeat of an action whose named fields an upgrade could not know is a conflict", async () => {
  const [earlier, harness] = [await createHarness(), await createHarness()];
  const request = structuredRequest("abort", { resolutionReason: "Duplicate", riskFlags: ["high"] });
  try {
    await claim(earlier);
    await earlier.service.completeTask("abort-1", request);
    const binding = (await earlier.repository.getCompletionAction("abort-1"))?.binding;
    if (binding === undefined || !("structuredCompletion" in binding)) assert.fail("the structured action is stored");
    await claim(harness);
    // As migration 0027 leaves it: the resolution variable is among the names, which no request can send.
    const submittedKeys = binding.structuredCompletion.submittedValues.map(({ key }) => key);
    assert.deepEqual(submittedKeys, ["resolution", "resolutionReason", "riskFlags"]);
    assert.equal((await harness.repository.reserveCompletion({
      binding: { ...binding, structuredCompletion: { ...binding.structuredCompletion, submittedKeys } },
      audit: {
        eventId: "reserved-1", actorId: binding.actorId, recordedAt: "2026-08-16T10:00:00.000Z",
        hostingProcessInstanceId: binding.task.hostingProcessInstanceId, taskId: binding.task.taskId,
        action: { kind: "completion", actionId: "abort-1", outcome: "reserved" },
      },
    })).kind, "reserved");
    assert.deepEqual(await harness.service.completeTask("abort-1", request), { kind: "conflict" });
    assert.equal(harness.completionCalls, 0);
  } finally {
    await earlier.close();
    await harness.close();
  }
});

test("a repeat that names the same fields in another order is the same request", async () => {
  const harness = await createHarness();
  try {
    await claim(harness);
    const first = await harness.service.completeTask("abort-1",
      structuredRequest("abort", { resolutionReason: "Duplicate", riskFlags: ["low", "high"] }));
    assert.equal(first.kind, "result");
    assert.deepEqual(await harness.service.completeTask("abort-1",
      structuredRequest("abort", { riskFlags: ["high", "low"], resolutionReason: "Duplicate" })), first);
    assert.equal(harness.completionCalls, 1);
  } finally {
    await harness.close();
  }
});

async function createHarness(options: Readonly<{
  catalog?: HumanTaskCatalogV1;
  inputVariables?: readonly EngineInputVariable[];
}> = {}) {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-structured-work-red-"));
  const repository = new SqliteWorkRepository(join(root, "work.sqlite"));
  await repository.recordConfirmedProcessInstance({
    instance: { processInstanceId: "host-1", definition },
    locator: "private:host-1",
  });
  const audit: WorkAuditEvent[] = [];
  let inputVariables = options.inputVariables ?? [];
  let isAnswerLost = false;
  let beforeReservation = async (): Promise<void> => undefined;
  let completionCalls = 0;
  let lastSubmittedValues: readonly unknown[] = [];
  let eventOrdinal = 0;
  const actors = new FakeActorResolver({ id: "demo-user", groups: ["reviewers"] });
  const outbox = new WorkAuditOutboxService(repository, {
    record: async ({ event }) => {
      audit.push(structuredClone(event));
      return audit.length;
    },
  });
  const reserveCompletion = repository.reserveCompletion.bind(repository);
  repository.reserveCompletion = async (input) => { await beforeReservation(); return await reserveCompletion(input); };
  const gateway = {
    observeOpenWork: async () => ({
      status: "open" as const,
      openUserTasks: [structuredClone(task)],
      unsupportedTasks: [],
    }),
    readWorkDetail: async () => ({
      status: "found" as const,
      detail: {
        task: structuredClone(task),
        inputVariables: structuredClone(inputVariables),
      },
    }),
    completeWork: async (request: Readonly<{
      stimulus: Readonly<{ commandId: string; submittedValues: readonly unknown[] }>;
    }>) => {
      completionCalls += 1;
      lastSubmittedValues = structuredClone(request.stimulus.submittedValues);
      if (isAnswerLost) throw new Error("the answer was lost");
      return {
        kind: "semantic" as const,
        commandId: request.stimulus.commandId,
        outcome: "committed" as const,
      };
    },
  };
  const work = new WorkService({
    ends: { hasKnownEnd: async () => false },
    hasUnrecordedInstances: async () => false,
    repository,
    gateway,
    actors,
    authorization: new TaskAuthorizationPolicy("operators"),
    operationsAuthorization: new OperationsAuthorizationPolicy("operators"),
    limits: { maxProcesses: 10, maxTasks: 10 },
    reportUnread: (failure) => assert.fail(failure),
    catalogs: {
      readHumanTaskCatalog: async () => structuredClone(options.catalog ?? catalog),
      readCalledDefinition: async () => null,
    },
  });
  const details = new WorkTaskDetailService({ work, gateway });
  const service = new WorkMutationService({
    inPersonsTime: withoutPerson,
    work,
    details,
    actors,
    operationsAuthorization: new OperationsAuthorizationPolicy("operators"),
    repository,
    gateway,
    outbox,
    reportFailure: () => undefined,
    auditEvents: {
      create: (input: Omit<WorkAuditEvent, "eventId" | "recordedAt">): WorkAuditEvent => ({
        eventId: `structured-event-${++eventOrdinal}`,
        recordedAt: "2026-08-16T10:00:00.000Z",
        ...structuredClone(input),
      }),
    },
  });
  return {
    repository,
    audit,
    service,
    /** Another step of the instance stores `variables` in place of what the task's form showed. */
    store: (variables: readonly EngineInputVariable[]) => { inputVariables = variables; },
    /** Holds each completion between its reading of the task and its reservation until `until` is over. */
    holdReservations: (until: () => Promise<void>) => { beforeReservation = until; },
    loseAnswers: (isLost: boolean) => { isAnswerLost = isLost; },
    /** What a person who opens the form now sends back as the versions they saw. */
    versions: async () => {
      const form = (await details.getTaskDetail(task.id))?.form ?? assert.fail("the task has a form");
      return form.valueVersions;
    },
    get completionCalls() { return completionCalls; },
    get lastSubmittedValues() { return lastSubmittedValues; },
    close: async () => {
      await repository.close();
      await rm(root, { recursive: true, force: true });
    },
  };
}

async function claim(harness: Awaited<ReturnType<typeof createHarness>>): Promise<void> {
  assert.equal((await harness.service.claimTask(task.id, {
    actionId: "claim-1",
    expectedGeneration: 0,
  })).kind, "claimed");
}

function structuredRequest(
  resolutionActionId: string,
  fields: Readonly<Record<string, unknown>>,
): StructuredWorkCompletionRequestV1 {
  return {
    schemaVersion: "bpmn-lean-structured-work-completion/v1",
    taskId: structuredClone(task.id),
    expectedClaimGeneration: 1,
    resolutionActionId,
    fields: structuredClone(fields),
  };
}

function decodedStructuredRequest(
  resolutionActionId: string,
  fieldsJson: string,
): StructuredWorkCompletionRequestV1 {
  const bytes = new TextEncoder().encode(
    `{"schemaVersion":"bpmn-lean-structured-work-completion/v1","taskId":{"processInstanceId":"${task.id.processInstanceId}","elementId":"${task.id.elementId}","activation":${task.id.activation}},"expectedClaimGeneration":1,"resolutionActionId":"${resolutionActionId}","fields":${fieldsJson}}`,
  );
  const decoded = decodeWorkCompletionRequest(parseStrictJson(bytes));
  if (!("fields" in decoded)) throw new TypeError("structured request expected");
  return decoded;
}
