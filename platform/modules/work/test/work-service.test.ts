import assert from "node:assert/strict";
import { test } from "node:test";

import {
  FakeActorResolver,
  OperationsAuthorizationPolicy,
  TaskAuthorizationPolicy,
} from "@bpmn-lean/platform-identity-policy";

import { decodeWorkTaskSnapshot, DiagnosedFailure, FailureDiagnosis, UndecodableValueError } from "@bpmn-lean/platform-contracts";

import {
  WorkService,
  WorkSnapshotUnavailableError,
  WorkTaskNotFoundError,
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

test("counts an open instance whose own registration is damaged without a name, and knows no absent task to be absent", async () => {
  const reported: Error[] = [];
  const service = createService({ "host-a": { status: "open", openUserTasks: [] }, "host-b": { status: "open", openUserTasks: [] } }, { damaged: ["host-c"], reported });
  for (const snapshot of [await service.listTasks(), await service.listTasks()]) {
    assert.deepEqual(snapshot.unread?.causes.map(({ cause, processInstances }) => [cause, processInstances]), [["unreadable", 1]]);
  }
  await assert.rejects(service.findVisibleTask({ processInstanceId: "called", elementId: "Task", activation: 0 }), WorkTaskNotFoundError);
  assert.deepEqual(reported.map((failure) => [(failure as DiagnosedFailure).diagnosis, (failure as DiagnosedFailure).processInstanceId]), [[FailureDiagnosis.OpenTasksUnreadable, "host-c"]]);
});

test("tells a mistake at a registration apart from damage, and lists the tasks of the others", async () => {
  const reported: Error[] = [];
  const damage = new RangeError("a mistake in a decoder");
  const service = createService({ "host-a": { status: "open", openUserTasks: [openTask("Review", "reviewers", 1)] }, "host-b": { status: "open", openUserTasks: [] } }, { damaged: ["host-c"], damage, reported });
  for (const { tasks, unread } of [await service.listTasks(), await service.listTasks()]) assert.deepEqual([tasks.length, unread?.causes.map(({ processInstances }) => processInstances)], [1, [1]]);
  assert.deepEqual(reported.map((failure) => [(failure as DiagnosedFailure).diagnosis, (failure as DiagnosedFailure).processInstanceId, failure.cause]), [[FailureDiagnosis.RecordNotUnderstood, "host-c", damage]]);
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
    registrations, limits: { maxProcesses: 100, shownTasks: 20, countedTasks: 1_000 },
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
    ["host-b", "first"],
    ["host-a", "eligible"],
  ], "the instance registered first comes first");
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

test("shows as many tasks as a page may, the actor's own ones first, and counts all of them", async () => {
  const tasks = ["a", "b", "c", "d"].map((elementId) => openTask(elementId, "reviewers", 1));
  const listed = async (own: Partial<ServiceOptions>) => {
    const service = createService({ "host-a": { status: "open", openUserTasks: tasks } }, { registrations: [registration("host-a")], limits: { maxProcesses: 10, shownTasks: 2, countedTasks: 1_000 }, ...own });
    const { tasks: shown, allTasks } = await service.listTasks();
    return [shown.map(({ task }) => task.id.elementId), allTasks];
  };
  assert.deepEqual(await listed({}), [["a", "b"], { counted: 4 }]);
  assert.deepEqual(await listed({ claimedElement: "d" }), [["d", "a"], { counted: 4 }]);
  const exact = createService({ "host-a": { status: "open", openUserTasks: [openTask("a", "reviewers", 1)] } }, { registrations: [registration("host-a")], limits: { maxProcesses: 1, shownTasks: 1, countedTasks: 1_000 } });
  assert.equal("allTasks" in await exact.listTasks(), false);
  for (const limits of [{ maxProcesses: 0, shownTasks: 1, countedTasks: 1_000 }, { maxProcesses: 1, shownTasks: 0, countedTasks: 1_000 }, { maxProcesses: 1, shownTasks: 1, countedTasks: 0 }]) assert.throws(() => createService({}, { limits }), /positive safe integer/u);
});

test("a new instance's task takes the place of none that waits with the same priority", async () => {
  const observe = async (id: string): Promise<WorkObservation> => ({
    status: "open", openUserTasks: [{ ...openTask("Review", "reviewers", 1), id: { processInstanceId: id, elementId: "Review", activation: 1 } }],
  });
  const listed = async (...ids: readonly string[]) => {
    const { tasks, allTasks } = await createService({}, { observe, registrations: ids.map((id) => registration(id)), limits: { maxProcesses: 10, shownTasks: 2, countedTasks: 1_000 } }).listTasks();
    return [tasks.map(({ task }) => task.id.processInstanceId), allTasks?.counted];
  };
  assert.deepEqual(await listed("m", "z"), [["m", "z"], undefined]);
  assert.deepEqual(await listed("m", "z", "a", "n"), [["m", "z"], 4]);
  assert.deepEqual(await listed("z", "a", "n"), [["z", "a"], 3], "the one that waited longest follows the one that is done");
});

test("an engine that falls silent leaves the last list, which says how old it is, and none where nobody was ever read", async (t) => {
  t.mock.timers.enable({ apis: ["Date"], now: 1_000_000 });
  let isSilent = false;
  const service = createService({}, {
    observe: async () => isSilent ? { status: "unavailable" } : { status: "open", openUserTasks: [openTask("Review", "reviewers", 1)] },
    registrations: [registration("host-a")],
  });
  assert.equal("aged" in await service.listTasks(), false);
  isSilent = true;
  t.mock.timers.tick(30_000);
  assert.equal("aged" in await service.listTasks(), false);
  t.mock.timers.tick(1);
  const old = await service.listTasks();
  assert.equal(old.tasks.length, 1);
  assert.deepEqual(old.aged, { processInstances: 1, ofProcessInstances: 1, oldestEpochMs: 1_000_000, nothingReadSinceEpochMs: 1_000_000 });
  assert.equal(old.unread, undefined);
  await assert.rejects(service.findVisibleTask({ ...old.tasks[0]!.task.id, activation: 9 }), WorkTaskNotFoundError, "an old list proves no task gone");
  await assert.rejects(createService({ "host-a": { status: "unavailable" } }, { registrations: [registration("host-a")] }).listTasks(), WorkSnapshotUnavailableError);
});

test("two looks bring the tasks of one hundred and one open instances, and the first says that one is not read yet", async () => {
  const ids = Array.from({ length: 101 }, (_, index) => `host-${String(index).padStart(3, "0")}`);
  const service = createService({}, {
    registrations: ids.map((id) => registration(id)), limits: { maxProcesses: 100, shownTasks: 500, countedTasks: 1_000 },
    observe: async (id) => ({ status: "open", openUserTasks: [{ ...openTask("Review", "reviewers", 1), id: { processInstanceId: id, elementId: "Review", activation: 1 } }] }),
  });
  const first = await service.listTasks();
  assert.equal(first.tasks.length, 100);
  assert.deepEqual(first.unread?.causes.map(({ cause, processInstances }) => [cause, processInstances]), [["notReadYet", 1]]);
  const second = await service.listTasks();
  assert.deepEqual([second.tasks.length, second.unread, second.allTasks], [101, undefined, undefined]);
});

test("a task of a called instance is found and proved gone above the number that one look asks", async () => {
  const ids = Array.from({ length: 250 }, (_, index) => `host-${String(index).padStart(3, "0")}`);
  const asked = new Map<string, number>();
  const called = openTask("Review", "reviewers", 1);
  let isGone = false;
  const service = createService({}, {
    registrations: ids.map((id) => registration(id)), limits: { maxProcesses: 100, shownTasks: 500, countedTasks: 1_000 },
    observe: async (id) => {
      asked.set(id, (asked.get(id) ?? 0) + 1);
      return { status: "open", openUserTasks: id === "host-249" && !isGone ? [called] : [] };
    },
  });
  assert.equal((await service.findVisibleTask(called.id))?.registration.instance.processInstanceId, "host-249");
  assert.deepEqual([asked.size, asked.get("host-000")], [250, 2], "three looks, whose last one had room for the oldest again");
  assert.equal(await service.findVisibleTask({ ...called.id, activation: 9 }), null);
  isGone = true;
  assert.equal(await service.findVisibleTask(called.id), null, "the last reading still has the task, and the instance itself has not");
});

test("a task is found by its own instance at one hundred and one open ones, and nobody else is asked", async () => {
  const ids = Array.from({ length: 101 }, (_, index) => `host-${String(index).padStart(3, "0")}`);
  const asked: string[] = [];
  const recorded: [string, string][] = [];
  const task = { ...openTask("Review", "reviewers", 1), id: { processInstanceId: "host-050", elementId: "Review", activation: 1 } };
  let answer: () => Promise<WorkObservation> = async () => ({ status: "open", openUserTasks: [task] });
  const service = createService({}, {
    registrations: [...ids.map((id) => registration(id)), registration("host-over", "closed")],
    limits: { maxProcesses: 100, shownTasks: 1_000, countedTasks: 1_000 },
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

test("asks only the hosts that are not closed", async () => {
  const service = createService({ "host-c": { status: "open", openUserTasks: [openTask("Review", "reviewers", 1)] } }, {
    registrations: [registration("host-a", "closed"), registration("host-b", "closed"), registration("host-c")],
    limits: { maxProcesses: 1, shownTasks: 10, countedTasks: 1_000 },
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
  limits?: Readonly<{ maxProcesses: number; shownTasks: number; countedTasks: number }>;
  actorGroups?: string[];
  /** Where the reported failures go; without it a report fails the test. */
  reported?: Error[];
  readHumanTaskCatalog?: () => Promise<ReturnType<typeof humanTaskCatalog> | null>;
  observe?: (hostingProcessInstanceId: string) => Promise<WorkObservation>;
  hasKnownEnd?: (processInstanceId: string) => Promise<boolean>;
  unrecorded?: boolean;
  /** The IDs of open instances whose own registration cannot be read. */
  damaged?: readonly string[];
  /** Why they cannot be read; without it, by damage. */
  damage?: Error;
  /** The element whose tasks demo-user has claimed. */
  claimedElement?: string;
}>;

function createService(
  observations: Record<string, WorkObservation>,
  options: ServiceOptions = {},
): WorkService {
  const registrations = options.registrations ?? [registration("host-b"), registration("host-a")];
  return new WorkService({
    repository: {
      listNonclosed: async (limit, after) => {
        const open = registrations.filter(({ observation }) => observation !== "closed");
        const from = open.findIndex(({ instance }) => instance.processInstanceId === after?.instance.processInstanceId) + 1;
        return structuredClone(open.slice(from, from + limit).map((listed) => ({ ...listed, place: registrations.indexOf(listed) + 1 })));
      },
      listUnreadable: async () => (options.damaged ?? []).map((processInstanceId) => ({ processInstanceId, cause: options.damage ?? new UndecodableValueError("cut") })),
      getProcessRegistration: async (id) => structuredClone(registrations.find(({ instance }) => instance.processInstanceId === id) ?? null),
      recordObservation: options.recordObservation ?? (async () => undefined),
      getClaim: async ({ taskId }) => taskId.elementId === options.claimedElement
        ? { claimGeneration: 1, claim: { actorId: "demo-user", generation: 1 } } : { claimGeneration: 0, claim: null },
    },
    gateway: {
      observeOpenWork: async ({ hostingProcessInstanceId }: { hostingProcessInstanceId: string }) =>
        structuredClone(withNotices(options.observe === undefined
          ? observations[hostingProcessInstanceId] : await options.observe(hostingProcessInstanceId))) as never,
    },
    ends: { hasKnownEnd: options.hasKnownEnd ?? (async () => false) },
    hasUnrecordedInstances: async () => options.unrecorded ?? false,
    actors: new FakeActorResolver({ id: "demo-user", groups: options.actorGroups ?? ["reviewers"] }),
    authorization: new TaskAuthorizationPolicy("operators"),
    operationsAuthorization: new OperationsAuthorizationPolicy("operators"),
    catalogs: {
      readHumanTaskCatalog: options.readHumanTaskCatalog ?? (async () => null),
      readCalledDefinition: async () => null,
    },
    limits: options.limits ?? { maxProcesses: 10, shownTasks: 20, countedTasks: 1_000 },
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

test("a search among one hundred and one open instances says that one is not read yet, and the next one finds its task", async () => {
  const ids = Array.from({ length: 101 }, (_, index) => `host-${String(index).padStart(3, "0")}`);
  const service = createService({}, {
    registrations: ids.map((id) => registration(id)), limits: { maxProcesses: 100, shownTasks: 500, countedTasks: 1_000 },
    observe: async (id) => ({ status: "open", openUserTasks: [{ ...openTask("Review", "reviewers", 1), id: { processInstanceId: id, elementId: "Review", activation: 1 } }] }),
  });
  const search = async () => await service.listTasks({ search: async (entries) => ({ matches: entries.map(({ processInstanceId }) => processInstanceId === "host-100"), hasAllKeys: true }) });
  const { tasks, unread } = await search();
  assert.deepEqual([tasks, unread?.causes.map(({ cause, processInstances }) => [cause, processInstances])], [[], [["notReadYet", 1]]]);
  assert.equal((await search()).tasks.length, 1);
});
