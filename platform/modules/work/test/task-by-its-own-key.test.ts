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
  ({ registration: registration(hosting, observation), task, claim: { claimGeneration: 0, claim: null }, structuredTask: null });

type Setup = Readonly<{
  stored?: SystemWorkTask;
  registered?: ReturnType<typeof registration>;
  knownAbsent?: boolean;
  unrecorded?: boolean;
  /** What the engine has; a status instead of a task is its answer to every question. */
  engine?: Task | "notFound" | "closed" | "unknown" | "unavailable";
}>;

/** The whole list is above its ceiling and too old all the time: whoever reads it here fails. */
function tasks({ stored, registered, knownAbsent = false, unrecorded = false, engine = "notFound" }: Setup) {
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
  const policies = { actors: new FakeActorResolver({ id: "demo-user", groups: ["reviewers"] }), authorization: new TaskAuthorizationPolicy() };
  const exact = new ExactCurrentWorkTaskReader({
    ...policies,
    gateway,
    catalogs: { readHumanTaskCatalog: async () => null },
    candidates: new PostgresqlWorkSnapshotService({
      ...policies,
      operationsAuthorization: new OperationsAuthorizationPolicy("operators"),
      reader: { read: async () => { throw new WorkSnapshotUnavailableError(undefined, { counted: "openInstances", limit: 100 }); } },
      lookup: { find: async () => stored ?? null, isKnownAbsent: async () => knownAbsent },
      registrations: {
        getProcessRegistration: async (id) => registered?.instance.processInstanceId === id ? registered : null,
        getClaim: async () => ({ claimGeneration: 3, claim: null }),
      },
      hasUnrecordedInstances: async () => unrecorded,
    }),
  });
  return { exact, details: new WorkTaskDetailService({ work: exact, gateway: gateway as ConstructorParameters<typeof WorkTaskDetailService>[0]["gateway"] }), asked };
}

test("a stored task is opened and acted on while the whole list is above its ceiling or too old", async () => {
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
  assert.equal((await exact.findVisibleTask(task.id))?.claim.claimGeneration, 3);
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

test("a task of an instance nobody has registered is gone only when every open instance was read in time", async () => {
  const { id } = taskOf("called");
  assert.equal(await tasks({ knownAbsent: true }).exact.findVisibleTask(id), null);
  for (const setup of [{ knownAbsent: false }, { knownAbsent: true, unrecorded: true }]) {
    const { exact, asked } = tasks(setup);
    await assert.rejects(exact.findVisibleTask(id), WorkTaskNotKnownError);
    assert.deepEqual(asked, []);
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
  const lookup = (rows: readonly object[]) => new PostgresqlWorkTaskLookup({ runtime: { query: async () => ({ rows }) } as never, maxAgeMs: 1 });
  assert.deepEqual(await lookup([row]).find(task.id),
    { ...storedItem("caller", task), claim: { claimGeneration: 2, claim: { actorId: "ann", generation: 2 } } });
  assert.equal(await lookup([]).find(task.id), null);
  for (const damaged of [[row, row], [{ ...row, activation: "2" }], [{ ...row, task_json: "{}" }], [{ ...row, public_instance_json: null }]]) {
    await assert.rejects(lookup(damaged).find(task.id), (error: unknown) => error instanceof WorkSnapshotUnavailableError && error.cause !== undefined);
  }
  for (const [rows, known] of [[[{ known_absent: true }], true], [[{ known_absent: false }], false], [[], false]] as const) {
    assert.equal(await lookup(rows).isKnownAbsent(task.id), known);
  }
});
