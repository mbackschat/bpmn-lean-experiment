import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import {
  FakeActorResolver,
  OperationsAuthorizationPolicy,
  TaskAuthorizationPolicy,
} from "@bpmn-lean/platform-identity-policy";

import { decodeWorkTaskSnapshot, DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type { ListCeiling } from "@bpmn-lean/platform-contracts";

import {
  SqliteWorkRepository,
  WorkService,
  WorkSnapshotUnavailableError,
  WorkTaskNotKnownError,
} from "@bpmn-lean/platform-work";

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

test("keeps the readable tasks beside one it cannot present and tells only operations of that one", async () => {
  const notice = { processInstanceId: "called-a", elementId: "Assigned", reason: "assignee" };
  const observations: Record<string, WorkObservation> = {
    "host-a": { status: "open", openUserTasks: [openTask("Review", "reviewers", 1)], unsupportedTasks: [notice] },
    "host-b": { status: "open", openUserTasks: [], unsupportedTasks: [{ ...notice, processInstanceId: "host-b" }, notice] },
  };
  const operations = await createService(observations, { actorGroups: ["reviewers", "operators"] }).listTasks();
  assert.deepEqual(operations.tasks.map(({ task }) => task.id.elementId), ["Review"]);
  assert.deepEqual(operations.unsupportedTasks?.map(({ hostingInstance, entry }) => [hostingInstance.processInstanceId, entry]), [
    ["host-a", notice],
    ["host-b", notice],
    ["host-b", { ...notice, processInstanceId: "host-b" }],
  ]);
  assert.deepEqual(decodeWorkTaskSnapshot(JSON.parse(JSON.stringify(operations)) as unknown), operations);

  const reviewer = await createService(observations).listTasks();
  assert.deepEqual(reviewer, { tasks: operations.tasks });

  const limited = createService(observations, { limits: { maxProcesses: 10, maxTasks: 3 } });
  await assert.rejects(limited.listTasks(), exceeding({ counted: "entries", limit: 3 }));
  const unknownReason = createService({
    "host-a": { status: "open", openUserTasks: [], unsupportedTasks: [{ ...notice, reason: "weather" }] },
  }, { registrations: [registration("host-a")], reported: [] });
  assert.deepEqual((await unknownReason.observeSystemTasks()).unread.map(({ cause }) => cause), ["unreadable"]);
});

test("tells a host that does not answer beside the tasks of the others, and knows no absent task to be absent", async () => {
  const observations: Record<string, WorkObservation> = {
    "host-a": {
      status: "open",
      openUserTasks: [{
        id: { processInstanceId: "called-a", elementId: "Review", activation: 1 },
        name: "Review",
        state: "active",
        metadata: {
          assignment: { candidates: [{ kind: "group", id: "reviewers" }] },
          form: { fields: [{ key: "approved", type: "boolean" }] },
        },
      }],
    },
    "host-b": { status: "unavailable" },
  };
  const service = createService(observations);

  const { tasks, unread } = await service.listTasks();
  assert.deepEqual(tasks.map(({ task }) => task.id.elementId), ["Review"]);
  assert.deepEqual(unread?.causes.map(({ cause, processInstances }) => [cause, processInstances]), [["unanswered", 1]]);
  assert.equal("instances" in unread!, false);
  assert.equal((await service.findVisibleTask(tasks[0]!.task.id))?.task.name, "Review");
  const absent = { ...tasks[0]!.task.id, activation: 2 };
  await assert.rejects(service.findVisibleTask(absent), WorkSnapshotUnavailableError);
  observations["host-b"] = { status: "open", openUserTasks: [] };
  assert.equal(await service.findVisibleTask(absent), null);
});

test("reports the instance whose tasks could not be read once and keeps the cause", async () => {
  const unnamed = openTask("Review", "reviewers", 1);
  const reported: DiagnosedFailure[] = [];
  const service = createService({
    "host-a": { status: "open", openUserTasks: [] },
    "host-b": { status: "open", openUserTasks: [{ ...unnamed, id: { ...unnamed.id, elementId: "" } }] },
  }, { reported });

  for (let read = 0; read < 2; read += 1) assert.equal((await service.listTasks()).unread?.causes[0].cause, "unreadable");
  assert.deepEqual(reported.map(({ diagnosis, processInstanceId }) => [diagnosis, processInstanceId]), [[FailureDiagnosis.OpenTasksUnreadable, "host-b"]]);
  assert.ok(reported[0]?.cause instanceof TypeError);
});

test("tells damage in what the engine published apart from an engine that does not answer", async () => {
  const reported: DiagnosedFailure[] = [];
  const damaged = createService({ "host-a": { status: "unavailable" }, "host-b": { status: "unreadable", cause: new TypeError("damaged") } }, { reported });
  const system = await damaged.observeSystemTasks();
  assert.deepEqual(system.unread.map(({ hostingInstance, cause }) => [hostingInstance.processInstanceId, cause]), [["host-b", "unreadable"], ["host-a", "unanswered"]]);
  assert.deepEqual(reported.map(({ processInstanceId, cause }) => [processInstanceId, (cause as Error).message]), [["host-b", "damaged"]]);
  assert.ok(!JSON.stringify(system.unread).includes("damaged"));
  await assert.rejects(createService({ "host-a": { status: "unavailable" }, "host-b": { status: "unavailable" } }).listTasks(), WorkSnapshotUnavailableError);
});

test("an instance the engine does not know leaves the list once its end is known, and only then", async () => {
  const observations: Record<string, WorkObservation> = {
    "host-a": { status: "open", openUserTasks: [] }, "host-b": { status: "unknown" }, "host-c": { status: "unavailable" },
  };
  const registrations = Object.keys(observations).map((id) => registration(id));
  const failure = new Error("the other store is away");
  for (const [answer, told, reports] of [
    [async () => true, [["host-c", "unanswered"]], 0],
    [async () => false, [["host-b", "unknown"], ["host-c", "unanswered"]], 0],
    [async () => { throw failure; }, [["host-b", "unknown"], ["host-c", "unanswered"]], 1],
    [() => { throw failure; }, [["host-b", "unknown"], ["host-c", "unanswered"]], 1],
  ] as const) {
    const asked: string[] = [];
    const recorded: unknown[] = [];
    const reported: Error[] = [];
    const service = createService(observations, {
      registrations, reported,
      recordObservation: async (id: string, observation: string) => { recorded.push([id, observation]); },
      hasKnownEnd: (id) => { asked.push(id); return answer(); },
    });
    for (let read = 1; read <= 2; read += 1) {
      const { unread } = await service.observeSystemTasks();
      assert.deepEqual(unread.map(({ hostingInstance, cause }) => [hostingInstance.processInstanceId, cause]), told);
      assert.deepEqual(asked, Array.from({ length: read }, () => "host-b"));
    }
    assert.deepEqual(recorded.slice(0, 3), [["host-a", "active"], ["host-b", told.length === 1 ? "closed" : "indeterminate"], ["host-c", "indeterminate"]]);
    assert.deepEqual(reported.map(({ cause }) => cause), Array.from({ length: reports }, () => failure), "a lasting failure is told once");
  }
});

test("the ends of a hundred unknown instances are asked for at the same time", { timeout: 5_000 }, async () => {
  const registrations = Array.from({ length: 100 }, (_, index) => registration(`host-${String(index).padStart(3, "0")}`));
  let asked = 0;
  let open = () => {};
  const all = new Promise<void>((resolve) => { open = resolve; });
  const service = createService({}, {
    registrations, limits: { maxProcesses: 100, maxTasks: 20 },
    observe: async () => ({ status: "unknown" }),
    hasKnownEnd: async () => {
      asked += 1;
      if (asked === registrations.length) open();
      await all;
      return true;
    },
  });
  assert.deepEqual(await service.listTasks(), { tasks: [] });
  assert.equal(asked, 100);
});

test("known ends bring a list below its ceiling again", async () => {
  await withRepository(async (repository) => {
    for (const id of ["host-a", "host-b", "host-c"]) {
      const { instance, locator } = registration(id);
      await repository.recordConfirmedProcessInstance({ instance, locator });
    }
    let known = false;
    const service = createService({ "host-a": { status: "unknown" }, "host-b": { status: "unknown" }, "host-c": { status: "open", openUserTasks: [openTask("Review", "reviewers", 1)] } },
      { repository, limits: { maxProcesses: 2, maxTasks: 20 }, hasKnownEnd: async () => known });
    await assert.rejects(service.listTasks(), WorkSnapshotUnavailableError);
    known = true;
    assert.equal((await service.listTasks()).tasks.length, 1);
  });
});

test("projects actor-visible tasks only after exact system aggregation", async () => {
  const service = createService({
    "host-a": {
      status: "open",
      openUserTasks: [
        openTask("eligible", "reviewers", 2),
        openTask("ineligible", "managers", 1),
        { id: { processInstanceId: "called-a", elementId: "plain", activation: 3 }, name: null, state: "active" },
      ],
    },
    "host-b": { status: "open", openUserTasks: [openTask("first", "reviewers", 1)] },
  });

  const system = await service.observeSystemTasks();
  assert.equal(system.tasks.length, 4);
  const snapshot = await service.listTasks();
  assert.deepEqual(snapshot.tasks.map(({ hostingInstance, task }) => [
    hostingInstance.processInstanceId,
    task.id.elementId,
  ]), [
    ["host-a", "eligible"],
    ["host-b", "first"],
  ]);
  assert.equal("locator" in snapshot.tasks[0]!, false);
});

test("joins only an exact source-bound catalog and orders its Product 2 priorities", async () => {
  const catalog = humanTaskCatalog([
    humanTaskDefinition("low", 20),
    humanTaskDefinition("high", 90),
  ]);
  const service = createService({
    "host-a": {
      status: "open",
      openUserTasks: [structuredOpenTask("low", 1), structuredOpenTask("high", 2)],
    },
  }, {
    registrations: [registration("host-a")],
    readHumanTaskCatalog: async () => catalog,
  });

  const snapshot = await service.listTasks();
  assert.deepEqual(snapshot.tasks.map(({ task, catalogPresentation }) => [
    task.id.elementId,
    catalogPresentation?.worklistPriority,
  ]), [["high", 90], ["low", 20]]);

  const mismatched = createService({
    "host-a": { status: "open", openUserTasks: [structuredOpenTask("high", 1)] },
  }, {
    registrations: [registration("host-a")],
    readHumanTaskCatalog: async () => ({ ...catalog, sourceSha256: "b".repeat(64) }),
  });
  const unjoined = await mismatched.listTasks();
  assert.equal(unjoined.tasks[0]?.catalogPresentation, undefined);
  assert.deepEqual(unjoined.tasks[0]?.task, structuredOpenTask("high", 1));
});

test("gives a called process's task neither the form nor the priority of the caller's task of the same id", async () => {
  const service = createService({
    "host-a": { status: "open", openUserTasks: [structuredOpenTask("review", 1, "called-a"), structuredOpenTask("review", 1)] },
  }, {
    registrations: [registration("host-a")],
    readHumanTaskCatalog: async () => humanTaskCatalog([humanTaskDefinition("review", 90)]),
  });

  const { tasks } = await service.observeSystemTasks();
  assert.deepEqual(tasks.map(({ task, structuredTask }) => [task.id.processInstanceId, structuredTask?.taskDefinition.elementId]),
    [["called-a", undefined], ["host-a", "review"]]);
  assert.deepEqual((await service.listTasks()).tasks.map(({ task, catalogPresentation }) =>
    [task.id.processInstanceId, catalogPresentation?.worklistPriority]), [["host-a", 90], ["called-a", undefined]]);
});

test("classifies every registration state without producing a partial snapshot", async () => {
  const cases = [
    {
      name: "an active host with zero tasks stays active",
      registrations: [registration("host-a", "active")],
      observations: { "host-a": { status: "open" as const, openUserTasks: [] } },
      expected: { tasks: 0, observations: [["host-a", "active"]] },
    },
    {
      name: "a positively closed host is not queried",
      registrations: [registration("host-a", "closed")],
      observations: {},
      expected: { tasks: 0, observations: [] },
    },
    {
      name: "a gateway-closed host becomes positively closed",
      registrations: [registration("host-a", "active")],
      observations: { "host-a": { status: "closed" as const } },
      expected: { tasks: 0, observations: [["host-a", "closed"]] },
    },
    {
      name: "an indeterminate host recovers to active",
      registrations: [registration("host-a", "indeterminate")],
      observations: {
        "host-a": { status: "open" as const, openUserTasks: [openTask("recovered", "reviewers", 1)] },
      },
      expected: { tasks: 1, observations: [["host-a", "active"]] },
    },
  ] as const;
  for (const example of cases) {
    const recorded: [string, string][] = [];
    const service = createService(example.observations, {
      registrations: example.registrations,
      recordObservation: async (processInstanceId, observation) => {
        recorded.push([processInstanceId, observation]);
      },
    });
    assert.equal((await service.observeSystemTasks()).tasks.length, example.expected.tasks, example.name);
    assert.deepEqual(recorded, example.expected.observations, example.name);
  }

  const recorded: [string, string][] = [];
  const unknown = createService({ "host-a": { status: "unknown" } }, {
    registrations: [registration("host-a", "active")],
    recordObservation: async (processInstanceId, observation) => {
      recorded.push([processInstanceId, observation]);
    },
  });
  await assert.rejects(unknown.observeSystemTasks(), WorkSnapshotUnavailableError);
  assert.deepEqual(recorded, [["host-a", "indeterminate"]]);
});

test("enforces both configured aggregation ceilings", async () => {
  const cases = [
    {
      name: "Process ceiling",
      registrations: [registration("host-a"), registration("host-b")],
      observations: { "host-a": { status: "open" as const, openUserTasks: [] }, "host-b": { status: "open" as const, openUserTasks: [] } },
      limits: { maxProcesses: 1, maxTasks: 10 },
      ceiling: { counted: "openInstances", limit: 1 },
    },
    {
      name: "task ceiling",
      registrations: [registration("host-a")],
      observations: {
        "host-a": {
          status: "open" as const,
          openUserTasks: [openTask("first", "reviewers", 1), openTask("second", "reviewers", 2)],
        },
      },
      limits: { maxProcesses: 1, maxTasks: 1 },
      ceiling: { counted: "entries", limit: 1 },
    },
  ] as const;
  for (const example of cases) {
    const service = createService(example.observations, {
      registrations: example.registrations,
      limits: example.limits,
    });
    await assert.rejects(service.observeSystemTasks(), exceeding(example.ceiling), example.name);
  }
});

/** The refusal of a list that holds more than `ceiling`, or of one that names no ceiling, which no failure caused. */
function exceeding(ceiling: ListCeiling | null): (error: unknown) => boolean {
  return (error) => {
    assert.ok(error instanceof WorkSnapshotUnavailableError);
    assert.deepEqual([error.ceiling, error.cause], [ceiling, undefined]);
    return true;
  };
}

test("a list above its ceiling keeps the answer nobody could read as the cause, and names no ceiling while the engine is silent", async () => {
  const cause = new TypeError("damaged");
  const read = async (observation: WorkObservation) => await createService({ "host-a": observation, "host-b": observation },
    { registrations: [registration("host-a"), registration("host-b")], limits: { maxProcesses: 1, maxTasks: 10 } }).observeSystemTasks();
  await assert.rejects(read({ status: "unreadable", cause }), (error: unknown) => {
    assert.ok(error instanceof WorkSnapshotUnavailableError && error.cause instanceof DiagnosedFailure);
    assert.deepEqual([error.ceiling, error.cause.cause], [{ counted: "openInstances", limit: 1 }, cause]);
    return true;
  });
  await assert.rejects(read({ status: "unavailable" }), exceeding(null));
});

test("one hundred and one open registrations over the default ceiling recover by themselves once one instance has ended", async () => {
  await withRepository(async (repository) => {
    const ids = Array.from({ length: 101 }, (_, index) => `host-${String(index).padStart(3, "0")}`);
    for (const id of ids) {
      const { instance, locator } = registration(id);
      await repository.recordConfirmedProcessInstance({ instance, locator });
    }
    let ended = "nobody";
    let asked: string[] = [];
    const service = createService({}, {
      repository,
      limits: { maxProcesses: 100, maxTasks: 1_000 },
      observe: async (id) => {
        asked.push(id);
        return id === ended ? { status: "closed" } : { status: "open", openUserTasks: [] };
      },
    });
    await assert.rejects(service.listTasks(), WorkSnapshotUnavailableError);
    assert.deepEqual(asked, ids.slice(0, 100));
    ended = "host-099";
    asked = [];
    await assert.rejects(service.listTasks(), WorkSnapshotUnavailableError);
    assert.deepEqual(asked, [ids[100], ...ids.slice(0, 99)]);
    asked = [];
    assert.deepEqual((await service.listTasks()).tasks, []);
    assert.deepEqual(asked, [ended, ...ids.filter((id) => id !== ended)]);
  });
});

test("a task is found by its own instance at one hundred and one open ones, and nobody else is asked", async () => {
  const ids = Array.from({ length: 101 }, (_, index) => `host-${String(index).padStart(3, "0")}`);
  const asked: string[] = [];
  const recorded: [string, string][] = [];
  const task = { ...openTask("Review", "reviewers", 1), id: { processInstanceId: "host-050", elementId: "Review", activation: 1 } };
  let answer: () => Promise<WorkObservation> = async () => ({ status: "open", openUserTasks: [task] });
  const service = createService({}, {
    registrations: [...ids.map((id) => registration(id)), registration("host-over", "closed")],
    limits: { maxProcesses: 100, maxTasks: 1_000 },
    observe: async (id) => { asked.push(id); return await answer(); },
    recordObservation: async (id, observation) => { recorded.push([id, observation]); },
  });

  const found = await service.findVisibleTask(task.id);
  assert.deepEqual([found?.task, found?.registration.instance.processInstanceId], [task, "host-050"]);
  assert.equal(await service.findVisibleTask({ ...task.id, activation: 2 }), null, "its instance answered and has no such task");
  assert.equal(await service.findVisibleTask({ ...task.id, processInstanceId: "host-over" }), null);
  assert.deepEqual(asked, ["host-050", "host-050"]);
  assert.deepEqual(recorded, []);

  const damage = new TypeError("damaged");
  const silences: [() => Promise<WorkObservation>, Error | undefined][] = [
    [async () => ({ status: "unavailable" }), undefined], [async () => ({ status: "unknown" }), undefined],
    [async () => ({ status: "unreadable", cause: damage }), damage], [async () => { throw damage; }, damage],
  ];
  for (const [silent, cause] of silences) {
    answer = silent;
    await assert.rejects(service.findVisibleTask(task.id), (error: unknown) => {
      assert.ok(error instanceof WorkTaskNotKnownError);
      const told = error.cause instanceof DiagnosedFailure ? error.cause.cause : error.cause;
      assert.equal((told as Error | undefined)?.message, cause?.message);
      return true;
    });
  }
  answer = async () => ({ status: "closed" });
  assert.equal(await service.findVisibleTask(task.id), null);
  assert.deepEqual(recorded, [["host-050", "closed"]]);
});

test("an instance that stays silent leaves its task unknown after the wait of a list, not for ever", async (t) => {
  t.mock.timers.enable({ apis: ["setTimeout"] });
  const asked = Promise.withResolvers<void>();
  const service = createService({}, { observe: () => { asked.resolve(); return new Promise<never>(() => undefined); } });
  const found = service.findVisibleTask({ processInstanceId: "host-a", elementId: "Review", activation: 1 });
  await asked.promise;
  t.mock.timers.tick(5_000);
  await assert.rejects(found, WorkTaskNotKnownError);
});

test("a task of an instance nobody has registered is gone only when every instance was read and none waits to be taken up", async () => {
  const absent = { processInstanceId: "called-a", elementId: "Review", activation: 9 };
  const observations: Record<string, WorkObservation> = {
    "host-a": { status: "open", openUserTasks: [openTask("Review", "reviewers", 1)] }, "host-b": { status: "open", openUserTasks: [] },
  };
  assert.equal(await createService(observations).findVisibleTask(absent), null);
  await assert.rejects(createService(observations, { unrecorded: true }).findVisibleTask(absent), WorkTaskNotKnownError);
  await assert.rejects(createService({ ...observations, "host-b": { status: "unavailable" } }).findVisibleTask(absent), WorkTaskNotKnownError);
  assert.equal((await createService(observations, { unrecorded: true }).findVisibleTask({ ...absent, activation: 1 }))?.registration.instance.processInstanceId, "host-a");
});

test("counts only the hosts that are not closed toward the Process ceiling", async () => {
  const service = createService({ "host-c": { status: "open", openUserTasks: [openTask("Review", "reviewers", 1)] } }, {
    registrations: [registration("host-a", "closed"), registration("host-b", "closed"), registration("host-c")],
    limits: { maxProcesses: 1, maxTasks: 10 },
  });
  assert.equal((await service.listTasks()).tasks.length, 1);
});

test("narrows an engine-observed task to the fields the Work contract owns", async () => {
  const service = createService({
    "host-a": {
      status: "open",
      openUserTasks: [{
        ...openTask("Review", "reviewers", 1),
        // Published by the engine for the Activity data-input family. Work presents no Activity
        // data, and the browser re-decodes this snapshot strictly, so carrying an engine field the
        // Work contract does not own would refuse the whole page rather than ignore one value.
        inputs: [{
          name: "DataInput_ReviewContext",
          value: { kind: "string", value: "invoice-4711" },
        }],
      }],
    },
  }, { registrations: [registration("host-a")] });

  const snapshot = await service.listTasks();

  assert.deepEqual(snapshot.tasks.map(({ task }) => task), [openTask("Review", "reviewers", 1)]);
  assert.deepEqual(
    decodeWorkTaskSnapshot(JSON.parse(JSON.stringify(snapshot)) as unknown),
    snapshot,
  );
});

type WorkObservation =
  | { status: "open"; openUserTasks: readonly unknown[]; unsupportedTasks?: readonly unknown[] }
  | { status: "unreadable"; cause: Error }
  | { status: "closed" | "unknown" | "unavailable" };

type ServiceOptions = Readonly<{
  registrations?: readonly ReturnType<typeof registration>[];
  recordObservation?: (
    processInstanceId: string,
    observation: "active" | "closed" | "indeterminate",
  ) => Promise<void>;
  limits?: Readonly<{ maxProcesses: number; maxTasks: number }>;
  actorGroups?: string[];
  /** Where the reported failures go; without it a report fails the test. */
  reported?: Error[];
  readHumanTaskCatalog?: () => Promise<ReturnType<typeof humanTaskCatalog> | null>;
  repository?: SqliteWorkRepository;
  observe?: (hostingProcessInstanceId: string) => Promise<WorkObservation>;
  hasKnownEnd?: (processInstanceId: string) => Promise<boolean>;
  unrecorded?: boolean;
}>;

async function withRepository(run: (repository: SqliteWorkRepository) => Promise<void>): Promise<void> {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-work-service-"));
  const repository = new SqliteWorkRepository(join(root, "work.sqlite"));
  try {
    await run(repository);
  } finally {
    repository.close();
    await rm(root, { recursive: true, force: true });
  }
}

function createService(
  observations: Record<string, WorkObservation>,
  options: ServiceOptions = {},
): WorkService {
  const registrations = options.registrations ?? [registration("host-b"), registration("host-a")];
  return new WorkService({
    repository: options.repository ?? {
      listNonclosed: async (limit, after) => {
        const open = registrations.filter(({ observation }) => observation !== "closed");
        const from = open.findIndex(({ instance }) => instance.processInstanceId === after?.instance.processInstanceId) + 1;
        return structuredClone(open.slice(from, from + limit));
      },
      getProcessRegistration: async (id) => structuredClone(registrations.find(({ instance }) => instance.processInstanceId === id) ?? null),
      recordObservation: options.recordObservation ?? (async () => undefined),
      getClaim: async () => ({ claimGeneration: 0, claim: null }),
    },
    gateway: {
      observeOpenWork: async ({ hostingProcessInstanceId }: { hostingProcessInstanceId: string }) =>
        structuredClone(withNotices(options.observe === undefined
          ? observations[hostingProcessInstanceId] : await options.observe(hostingProcessInstanceId))) as never,
    },
    ends: { hasKnownEnd: options.hasKnownEnd ?? (async () => false) },
    hasUnrecordedInstances: async () => options.unrecorded ?? false,
    actors: new FakeActorResolver({ id: "demo-user", groups: options.actorGroups ?? ["reviewers"] }),
    authorization: new TaskAuthorizationPolicy(),
    operationsAuthorization: new OperationsAuthorizationPolicy("operators"),
    catalogs: {
      readHumanTaskCatalog: options.readHumanTaskCatalog ?? (async () => null),
    },
    limits: options.limits ?? { maxProcesses: 10, maxTasks: 20 },
    reportUnread: (failure) => { (options.reported ?? assert.fail(failure)).push(failure); },
  });
}

function withNotices(observation: WorkObservation | undefined) {
  return observation?.status === "open" ? { unsupportedTasks: [], ...observation } : observation;
}

function registration(
  processInstanceId: string,
  observation: "active" | "closed" | "indeterminate" = "indeterminate",
) {
  return {
    instance: { processInstanceId, definition },
    locator: `private:${processInstanceId}`,
    observation,
  };
}

function openTask(elementId: string, group: string, activation: number) {
  return {
    id: { processInstanceId: "called-a", elementId, activation },
    name: elementId,
    state: "active",
    metadata: {
      assignment: { candidates: [{ kind: "group", id: group }] },
      form: { fields: [{ key: "approved", type: "boolean" }] },
    },
  };
}

function structuredOpenTask(elementId: string, activation: number, processInstanceId = "host-a") {
  return {
    id: { processInstanceId, elementId, activation },
    name: elementId,
    state: "active" as const,
    metadata: {
      assignment: { candidates: [{ kind: "group" as const, id: "reviewers" }] as const },
    },
  };
}

function humanTaskDefinition(elementId: string, worklistPriority: number) {
  return {
    elementId,
    description: `Review ${elementId}`,
    worklistPriority,
    form: {
      schemaVersion: "bpmn-lean-structured-form/v1" as const,
      fields: [{
        key: "approved",
        label: "Approved",
        helpText: null,
        defaultValue: null,
        visibleForActions: "all" as const,
        requiredForActions: [],
        kind: "boolean" as const,
      }],
      actions: [{
        id: "approve",
        label: "Approve",
        intent: "primary" as const,
        resolutionValue: "approved",
      }, {
        id: "reject",
        label: "Reject",
        intent: "neutral" as const,
        resolutionValue: "rejected",
      }],
      resolutionVariable: "resolution",
    },
  };
}

function humanTaskCatalog(tasks: readonly ReturnType<typeof humanTaskDefinition>[]) {
  return {
    schemaVersion: "bpmn-lean-human-task-catalog/v1" as const,
    processId: definition.processId,
    semanticProfile: definition.semanticProfile,
    sourceSha256: definition.source.sha256,
    tasks: [...tasks],
  };
}
