import assert from "node:assert/strict";
import { test } from "node:test";

import {
  type PublicWorkTask,
} from "@bpmn-lean/platform-contracts";
import {
  FakeActorResolver,
  OperationsAuthorizationPolicy,
  TaskAuthorizationPolicy,
} from "@bpmn-lean/platform-identity-policy";

import {
  WorkService,
  WorkSnapshotUnavailableError,
  WorkTaskDetailService,
} from "@bpmn-lean/platform-work";
import type { EngineInputVariable } from "@bpmn-lean/platform-work";

const definition = {
  processId: "Review_Process",
  version: 1,
  source: {
    kind: "bpmnSource" as const,
    id: "review.bpmn",
    sha256: "a".repeat(64),
    byteLength: 42,
    declaredEncoding: null,
    decodedAs: "UTF-8" as const,
  },
  semanticProfile: "profile-1",
  startCapabilities: { messageStarts: [], timerStarts: [] },
  sourceOverlay: null,
};

const task = {
  id: { processInstanceId: "called-1", elementId: "Review", activation: 1 },
  name: "Review",
  state: "active" as const,
  metadata: {
    assignment: { candidates: [{ kind: "group" as const, id: "reviewers" }] as const },
    form: { fields: [{ key: "approved", type: "boolean" as const }] as const },
  },
};

test("preserves absent, null, Boolean false, and string false without coercion", async () => {
  const values = [
    [],
    [{ name: "approved", value: { kind: "null" } }],
    [{ name: "approved", value: { kind: "boolean", value: false } }],
    [{ name: "approved", value: { kind: "string", value: "false" } }],
  ] as const;
  const expected = [
    { kind: "absent" },
    { kind: "null" },
    { kind: "boolean", value: false },
    { kind: "string", value: "false" },
  ] as const;
  for (let index = 0; index < values.length; index += 1) {
    const detail = createDetailService(values[index]!).service;
    const result = await detail.getTaskDetail(task.id);
    assert.deepEqual(result?.form?.fields[0].currentValue, expected[index]);
    assert.equal(
      result?.form?.fields[0].compatibility,
      index === 3 ? "incompatible" : "compatible",
    );
  }
});

test("keeps why a current value could not be read as the cause", async () => {
  const { service } = createDetailService([
    { name: "approved", value: { kind: "integer", value: "125" } },
  ]);
  await assert.rejects(service.getTaskDetail(task.id), (error: unknown) => {
    assert.ok(error instanceof WorkSnapshotUnavailableError);
    assert.ok(error.cause instanceof TypeError);
    assert.doesNotMatch(error.cause.message, /125/u);
    return true;
  });
});

test("preserves Boolean false as incompatible with a string declaration", async () => {
  const stringTask: PublicWorkTask["task"] = {
    ...task,
    metadata: {
      ...task.metadata,
      form: { fields: [{ key: "approved", type: "string" }] },
    },
  };
  const booleanDetail = createDetailService(
    [{ name: "approved", value: { kind: "boolean", value: false } }],
    stringTask,
    stringTask,
  ).service;
  const stringDetail = createDetailService(
    [{ name: "approved", value: { kind: "string", value: "false" } }],
    stringTask,
    stringTask,
  ).service;

  assert.deepEqual((await booleanDetail.getTaskDetail(task.id))?.form?.fields[0], {
    key: "approved",
    type: "string",
    currentValue: { kind: "boolean", value: false },
    compatibility: "incompatible",
  });
  assert.deepEqual((await stringDetail.getTaskDetail(task.id))?.form?.fields[0], {
    key: "approved",
    type: "string",
    currentValue: { kind: "string", value: "false" },
    compatibility: "compatible",
  });
});

test("tells detail values nobody expects, which carry a cause, from a task that only changed", async () => {
  const causeOf = async (service: WorkTaskDetailService): Promise<unknown> => {
    let cause: unknown;
    await assert.rejects(service.getTaskDetail(task.id), (error: unknown) => {
      assert.ok(error instanceof WorkSnapshotUnavailableError);
      cause = error.cause;
      return true;
    });
    return cause;
  };
  const approved = { name: "approved", value: { kind: "null" } };
  for (const values of [[approved, approved], [{ name: "other", value: { kind: "null" } }], [{ name: "approved", value: 1 }]]) {
    assert.ok(await causeOf(createDetailService(values).service) instanceof TypeError, JSON.stringify(values));
  }
  const formless = { ...task, metadata: { assignment: task.metadata.assignment } } as PublicWorkTask["task"];
  assert.ok(await causeOf(createDetailService([approved], formless, formless).service) instanceof TypeError);
  assert.equal(await causeOf(createDetailService([], { ...task, name: "Changed" }).service), undefined);
});

test("projects exact catalog-ordered structured current values without applying defaults", async () => {
  const structuredTask = {
    id: { ...task.id, processInstanceId: "host-1" },
    name: task.name,
    state: task.state,
    metadata: { assignment: task.metadata.assignment },
  };
  const catalog = {
    schemaVersion: "bpmn-lean-human-task-catalog/v1" as const,
    processId: definition.processId,
    semanticProfile: definition.semanticProfile,
    sourceSha256: definition.source.sha256,
    tasks: [{
      elementId: task.id.elementId,
      description: "Review the request.",
      worklistPriority: 75,
      form: {
        schemaVersion: "bpmn-lean-structured-form/v1" as const,
        fields: [{
          key: "amount",
          label: "Amount",
          helpText: null,
          defaultValue: 7,
          visibleForActions: "all" as const,
          requiredForActions: [],
          kind: "integer" as const,
          minimum: 0,
          maximum: 100,
        }, {
          key: "flags",
          label: "Flags",
          helpText: null,
          defaultValue: ["high"],
          visibleForActions: "all" as const,
          requiredForActions: [],
          kind: "multipleChoice" as const,
          options: [{ value: "high", label: "High" }, { value: "low", label: "Low" }],
          maxItems: 2,
        }],
        actions: [{
          id: "approve",
          label: "Approve",
          intent: "primary" as const,
          resolutionValue: "approved",
        }, {
          id: "abort",
          label: "Abort",
          intent: "destructive" as const,
          resolutionValue: "aborted",
        }],
        resolutionVariable: "resolution",
      },
    }],
  };
  const requestedNames: string[][] = [];
  let flags: EngineInputVariable["value"] = { kind: "stringList", value: ["low", "high"] };
  const registration = {
    instance: { processInstanceId: "host-1", definition },
    locator: "private:host-1",
    observation: "active" as const,
  };
  const work = new WorkService({
    ends: { hasKnownEnd: async () => false },
    hasUnrecordedInstances: async () => false,
    repository: {
      listNonclosed: async () => [{ ...registration, place: 1 }],
      listUnreadable: async () => [],
      getProcessRegistration: async (id) => id === "host-1" ? registration : null,
      recordObservation: async () => undefined,
      getClaim: async () => ({ claimGeneration: 0, claim: null }),
    },
    gateway: {
      observeOpenWork: async () => ({ status: "open" as const, openUserTasks: [structuredTask], unsupportedTasks: [] }),
    },
    actors: new FakeActorResolver({ id: "demo-user", groups: ["reviewers"] }),
    authorization: new TaskAuthorizationPolicy("operators"),
    operationsAuthorization: new OperationsAuthorizationPolicy("operators"),
    catalogs: { readHumanTaskCatalog: async () => catalog, readCalledDefinition: async () => null },
    limits: { maxProcesses: 10, shownTasks: 10, countedTasks: 1_000 },
    reportUnread: (failure) => assert.fail(failure),
  });
  const service = new WorkTaskDetailService({
    work,
    gateway: {
      readWorkDetail: async ({ inputVariableNames }) => {
        requestedNames.push([...inputVariableNames]);
        return {
          status: "found" as const,
          detail: {
            task: structuredTask,
            inputVariables: [{ name: "flags", value: flags }],
          },
        };
      },
    },
  });

  const detail = await service.getTaskDetail(structuredTask.id);
  assert.deepEqual(requestedNames, [["amount", "flags"]]);
  assert.ok(detail !== null && detail.form !== null && "schemaVersion" in detail.form);
  if (detail === null || detail.form === null || !("schemaVersion" in detail.form)) return;
  assert.deepEqual(detail.form.fields, [{
    key: "amount",
    currentValue: { kind: "absent" },
    compatibility: "compatible",
  }, {
    key: "flags",
    currentValue: { kind: "stringList", value: ["low", "high"] },
    compatibility: "incompatible",
  }]);
  assert.deepEqual(detail.form.taskDefinition, catalog.tasks[0]);

  flags = { kind: "stringList", value: "high" };
  await assert.rejects(service.getTaskDetail(structuredTask.id), (error: unknown) => {
    assert.ok(error instanceof WorkSnapshotUnavailableError);
    assert.ok(error.cause instanceof TypeError);
    return true;
  });
});

test("fails closed when detail drifts from the freshly observed occurrence", async () => {
  const { service } = createDetailService([], {
    ...task,
    name: "Changed by another projection",
  });

  await assert.rejects(service.getTaskDetail(task.id), WorkSnapshotUnavailableError);
});

test("rechecks a metadata-free projected task through the exact current detail read", async () => {
  const metadataFreeTask: PublicWorkTask["task"] = {
    id: task.id,
    name: task.name,
    state: task.state,
  };
  let detailCalls = 0;
  const registration = {
    instance: { processInstanceId: "host-1", definition },
    locator: "private:host-1",
    observation: "active" as const,
  };
  const current = {
    registration,
    task: metadataFreeTask,
    storedClaim: { claimGeneration: 0, claim: null },
    structuredTask: null,
    publicTask: {
      task: metadataFreeTask,
      hostingInstance: registration.instance,
      claimGeneration: 0,
      claim: null,
      claimableByCurrentActor: false,
    },
  };
  const service = new WorkTaskDetailService({
    work: { findVisibleTask: async () => structuredClone(current), readStructuredTask: async () => null, readFormOf: async () => null },
    gateway: {
      readWorkDetail: async () => {
        detailCalls += 1;
        return {
          status: "found",
          detail: { task: structuredClone(metadataFreeTask), inputVariables: [] },
        };
      },
    },
  });

  assert.deepEqual(await service.getTaskDetail(task.id), {
    workTask: {
      task: metadataFreeTask,
      hostingInstance: { processInstanceId: "host-1", definition },
      claimGeneration: 0,
      claim: null,
      claimableByCurrentActor: false,
    },
    form: null,
    emptyCompletion: { kind: "notKnown" },
  });
  assert.equal(detailCalls, 1);
});

function createDetailService(
  inputVariables: readonly unknown[],
  detailTask: PublicWorkTask["task"] = task,
  observedTask: PublicWorkTask["task"] = task,
): { service: WorkTaskDetailService } {
  const registration = {
    instance: { processInstanceId: "host-1", definition },
    locator: "private:host-1",
    observation: "active" as const,
  };
  const work = new WorkService({
    ends: { hasKnownEnd: async () => false },
    hasUnrecordedInstances: async () => false,
    repository: {
      listNonclosed: async () => [{ ...structuredClone(registration), place: 1 }],
      listUnreadable: async () => [],
      getProcessRegistration: async (id) => id === "host-1" ? structuredClone(registration) : null,
      recordObservation: async () => undefined,
      getClaim: async () => ({ claimGeneration: 0, claim: null }),
    },
    gateway: {
      observeOpenWork: async () => ({ status: "open", openUserTasks: [structuredClone(observedTask)], unsupportedTasks: [] }),
    },
    actors: new FakeActorResolver({ id: "demo-user", groups: ["reviewers"] }),
    authorization: new TaskAuthorizationPolicy("operators"),
    operationsAuthorization: new OperationsAuthorizationPolicy("operators"),
    catalogs: { readHumanTaskCatalog: async () => null, readCalledDefinition: async () => null },
    limits: { maxProcesses: 10, shownTasks: 10, countedTasks: 1_000 },
    reportUnread: (failure) => assert.fail(failure),
  });
  return {
    service: new WorkTaskDetailService({
      work,
      gateway: {
        readWorkDetail: async () => ({
          status: "found",
          detail: {
            task: structuredClone(detailTask),
            inputVariables: structuredClone(inputVariables) as readonly EngineInputVariable[],
          },
        }),
      },
    }),
  };
}
