/** In shared mode a task is found by its own key, whatever state the whole list is in, and is gone only where that is certain. */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { PublicWorkTask } from "@bpmn-lean/platform-contracts";
import { FakeActorResolver, OperationsAuthorizationPolicy, TaskAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";
import {
  ExactCurrentWorkTaskReader,
  PostgresqlWorkSnapshotService,
  PostgresqlWorkTaskLookup,
  WorkSnapshotUnavailableError,
  WorkTaskDetailService,
  WorkTaskNotFoundError,
  WorkTaskNotRecordedYetError,
  WorkTaskNotKnownError,
} from "@bpmn-lean/platform-work";
import type { ExactCurrentWorkTaskGateway, SystemWorkTask } from "@bpmn-lean/platform-work";

import { publication } from "./support/work-repository-contract.ts";

type Task = PublicWorkTask["task"];
type Observation = "active" | "closed" | "indeterminate";

const registration = (processInstanceId: string, observation: Observation = "active") =>
  ({ instance: { ...publication.instance, processInstanceId }, locator: `private:${processInstanceId}`, observation });

const taskOf = (processInstanceId: string, field = "approved"): Task => ({
  id: { processInstanceId, elementId: "Review", activation: 1 },
  name: "Review",
  state: "active",
  metadata: { assignment: { candidates: [{ kind: "group", id: "reviewers" }] }, form: { fields: [{ key: field, type: "boolean" }] } },
});

const storedItem = (hosting: string, task: Task, observation: Observation = "active"): SystemWorkTask =>
  ({ registration: registration(hosting, observation), task, storedClaim: { claimGeneration: 0, claim: null }, structuredTask: null });

type Setup = Readonly<{
  stored?: SystemWorkTask;
  registered?: ReturnType<typeof registration>;
  /** The instances through which `called` was called. */
  callers?: readonly string[];
  /** What the engine has; a status instead of a task is its answer to every question. */
  engine?: Task | "notFound" | "closed" | "unknown" | "unavailable";
  /** What the engine tells of an instance without a registration. */
  withoutRecord?: "none" | "running" | "unknown" | "tooEarly";
}>;

/** There is no list at all: whoever reads it here fails. */
function tasks({ stored, registered, callers = [], engine = "notFound", withoutRecord }: Setup) {
  const askedFor: string[] = [];
  const asked: { hosting: string; names: readonly string[] }[] = [];
  const gateway: ExactCurrentWorkTaskGateway = {
    readWorkDetail: async ({ hostingProcessInstanceId, inputVariableNames }) => {
      asked.push({ hosting: hostingProcessInstanceId, names: inputVariableNames });
      return typeof engine === "string" ? { status: engine } : {
        status: "found",
        detail: { task: structuredClone(engine), inputVariables: inputVariableNames.map((name) => ({ name, value: { kind: "boolean", value: true } })) },
      };
    },
  };
  const policies = { actors: new FakeActorResolver({ id: "demo-user", groups: ["reviewers"] }), authorization: new TaskAuthorizationPolicy("operators") };
  const exact = new ExactCurrentWorkTaskReader({
    ...policies,
    gateway,
    catalogs: { readHumanTaskCatalog: async () => null, readCalledDefinition: async () => null },
    candidates: new PostgresqlWorkSnapshotService({
      shownTasks: 10, countedTasks: 1_000,
      ...policies,
      operationsAuthorization: new OperationsAuthorizationPolicy("operators"),
      reader: { read: async () => { throw new WorkSnapshotUnavailableError(); } },
      lookup: { find: async () => stored ?? null },
      registrations: {
        getProcessRegistration: async (id) => registered?.instance.processInstanceId === id ? registered : null,
        getClaim: async () => ({ claimGeneration: 3, claim: null }),
      },
      callersOf: (id) => id === "called" ? callers : [],
      withoutRecord: async (id) => { askedFor.push(id); return withoutRecord ?? assert.fail("the instance has a record"); },
    }),
  });
  return { exact, details: new WorkTaskDetailService({ work: exact, gateway: gateway as ConstructorParameters<typeof WorkTaskDetailService>[0]["gateway"] }), asked, askedFor };
}

test("a stored task is opened and acted on while there is no list", async () => {
  for (const hosting of ["host", "caller"]) {
    const task = taskOf(hosting === "host" ? "host" : "called");
    const { exact, details, asked } = tasks({ stored: storedItem(hosting, task), engine: task });
    assert.equal((await exact.findVisibleTask(task.id))?.registration.instance.processInstanceId, hosting);
    const detail = await details.getTaskDetail(task.id);
    assert.deepEqual([detail?.workTask.hostingInstance.processInstanceId, detail?.form?.fields[0]],
      [hosting, { key: "approved", type: "boolean", currentValue: { kind: "boolean", value: true }, compatibility: "compatible" }]);
    assert.deepEqual(asked, [{ hosting, names: [] }, { hosting, names: ["approved"] }]);
  }
});

test("what an old list stored of a task gives way to what the engine has now", async () => {
  const now = taskOf("host", "accepted");
  const { exact, details, asked } = tasks({ stored: storedItem("host", taskOf("host")), engine: now });
  assert.deepEqual((await exact.findVisibleTask(now.id))?.publicTask.task, now);
  assert.equal((await details.getTaskDetail(now.id))?.form?.fields[0].key, "accepted");
  assert.deepEqual(asked.map(({ names }) => names), [[], ["approved"], ["accepted"]]);
  assert.equal(await tasks({ stored: storedItem("host", now), engine: "notFound" }).exact.findVisibleTask(now.id), null);
  assert.equal(await tasks({ stored: storedItem("host", now, "closed"), engine: now }).exact.findVisibleTask(now.id), null);
});

test("a task of a registered instance that is not stored is asked of the engine, which alone says that it is gone", async () => {
  const task = taskOf("host");
  const registered = registration("host");
  const { exact, details, asked } = tasks({ registered, engine: task });
  assert.equal((await exact.findVisibleTask(task.id))?.storedClaim.claimGeneration, 3);
  assert.equal((await details.getTaskDetail(task.id))?.form?.fields[0].key, "approved");
  assert.deepEqual(asked.map(({ names }) => names), [[], [], ["approved"]]);
  for (const engine of ["notFound", "closed"] as const) assert.equal(await tasks({ registered, engine }).exact.findVisibleTask(task.id), null);
  for (const engine of ["unknown", "unavailable"] as const) {
    await assert.rejects(tasks({ registered, engine }).exact.findVisibleTask(task.id), WorkTaskNotKnownError, engine);
    await assert.rejects(tasks({ stored: storedItem("host", task), engine }).exact.findVisibleTask(task.id), WorkTaskNotKnownError, engine);
  }
  const over = tasks({ registered: registration("host", "closed"), engine: task });
  assert.equal(await over.exact.findVisibleTask(task.id), null);
  assert.deepEqual(over.asked, []);
});

test("a task of a called instance that is not stored is asked of the one that hosts it, and nothing but its answer says that it is gone", async () => {
  const task = taskOf("called");
  const registered = registration("host");
  const callers = ["between", "host"];
  const { exact, asked } = tasks({ registered, callers, engine: task });
  assert.equal((await exact.findVisibleTask(task.id))?.registration.instance.processInstanceId, "host");
  assert.deepEqual(asked, [{ hosting: "host", names: [] }]);
  for (const engine of ["notFound", "closed"] as const) assert.equal(await tasks({ registered, callers, engine }).exact.findVisibleTask(task.id), null);
  await assert.rejects(tasks({ registered, callers, engine: "unavailable" }).exact.findVisibleTask(task.id), WorkTaskNotKnownError);
  assert.equal(await tasks({ registered: registration("host", "closed"), callers }).exact.findVisibleTask(task.id), null);

});

test("whether an instance without a record has a task is told by the engine, which knows a called one by its outermost caller", async () => {
  const task = taskOf("called");
  for (const [callers, named] of [[[], "called"], [["between", "host"], "host"]] as const) {
    const find = async (withoutRecord: NonNullable<Setup["withoutRecord"]>) => {
      const { exact, asked, askedFor } = tasks({ callers, withoutRecord });
      try {
        return await exact.findVisibleTask(task.id);
      } finally {
        assert.deepEqual([asked, askedFor], [[], [named]]);
      }
    };
    assert.equal(await find("none"), null, "mistyped, over or gone");
    await assert.rejects(find("running"), WorkTaskNotRecordedYetError);
    for (const [told, isTooEarly] of [["unknown", false], ["tooEarly", true]] as const) {
      await assert.rejects(find(told), (error) => error instanceof WorkTaskNotFoundError && error.isTooEarly === isTooEarly);
    }
  }
});

test("one stored task is decoded alone, and damage in its row is told with its cause", async () => {
  const task = taskOf("called");
  const { instance, locator, observation } = registration("caller");
  const bytes = (text: string) => Buffer.from(text, "utf8");
  const row = {
    process_instance_id: bytes("caller"), public_instance_json: JSON.stringify(instance), work_locator: bytes(locator), observation,
    task_process_instance_id: bytes("called"), element_id: bytes("Review"), activation: "1",
    task_json: JSON.stringify(task), structured_task_json: null, worklist_priority: null, claim_generation: "2", actor_id: bytes("ann"),
  };
  const lookup = (rows: readonly object[]) => new PostgresqlWorkTaskLookup({ query: async () => ({ rows }) } as never);
  assert.deepEqual(await lookup([row]).find(task.id),
    { ...storedItem("caller", task), storedClaim: { claimGeneration: 2, claim: { actorId: "ann", generation: 2 } } });
  assert.equal(await lookup([]).find(task.id), null);
  for (const damaged of [[row, row], [{ ...row, activation: "2" }], [{ ...row, task_json: "{}" }], [{ ...row, public_instance_json: null }]]) {
    await assert.rejects(lookup(damaged).find(task.id), (error: unknown) => error instanceof WorkSnapshotUnavailableError && error.cause !== undefined);
  }
});
