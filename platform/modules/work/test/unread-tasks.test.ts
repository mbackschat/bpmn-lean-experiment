/** What a task list tells of the open instances it could not read, and to whom. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { FakeActorResolver, OperationsAuthorizationPolicy, TaskAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";
import { PostgresqlWorkSnapshotRecoveryStep, PostgresqlWorkSnapshotService, WorkSnapshotUnavailableError } from "@bpmn-lean/platform-work";
import type { PostgresqlWorkSnapshotReader } from "@bpmn-lean/platform-work";

import { publication } from "./support/work-repository-contract.ts";

type SystemWorkSnapshot = Awaited<ReturnType<PostgresqlWorkSnapshotReader["read"]>>["value"];

const hostingInstance = { ...publication.instance, processInstanceId: "damaged" };
const unread = [{ hostingInstance, cause: "unreadable", sinceEpochMs: 1_000 }] as const;
const causes = [{ cause: "unreadable", processInstances: 1, sinceEpochMs: 1_000 }];

function service(value: SystemWorkSnapshot, group: string, read: () => SystemWorkSnapshot = () => value, registered: readonly string[] = []) {
  return new PostgresqlWorkSnapshotService({
    reader: { read: async () => ({ value: read(), freshness: null }) },
    registrations: { getProcessRegistration: async (id) => registered.includes(id) ? { ...publication, observation: "active" } : null },
    actors: new FakeActorResolver({ id: "demo-user", groups: [group] }),
    authorization: new TaskAuthorizationPolicy(),
    operationsAuthorization: new OperationsAuthorizationPolicy("operators"),
  });
}

test("everybody learns that instances are missing, only the operations group learns which", async () => {
  const system = { tasks: [], unsupportedTasks: [], unread };
  assert.deepEqual((await service(system, "reviewers").listTasks()).value, { tasks: [], unread: { causes } });
  assert.deepEqual((await service(system, "operators").listTasks()).value, { tasks: [], unread: { causes, instances: unread } });
  assert.deepEqual((await service({ ...system, unread: [] }, "operators").listTasks()).value, { tasks: [] });
});

test("recovery asks for the end of an instance the engine does not know, and an end it cannot learn stays undecided", async () => {
  const id = hostingInstance.processInstanceId;
  const registered = { public_instance_json: JSON.stringify(hostingInstance), work_locator: Buffer.from("locator"), observation: "active" };
  const row = {
    generation: "1", population_ordinal: "1", current_population_ordinal: "1", item_process_instance_id: Buffer.from(id), process_instance_id: Buffer.from(id),
    expected_public_instance_json: registered.public_instance_json, expected_work_locator: registered.work_locator, expected_observation: "active",
    item_state: "pending", item_observed_at: null, ...registered,
  };
  const failure = new Error("the other store is away");
  const attempt = async (status: "unknown" | "unavailable", hasKnownEnd: () => Promise<boolean>) => {
    let asked = 0;
    const { kind, cause } = await new PostgresqlWorkSnapshotRecoveryStep({
      runtime: { query: async () => ({ rows: [row] }) } as never,
      gateway: { observeOpenWork: async () => ({ status }) },
      catalogs: { readHumanTaskCatalog: async () => null },
      ends: { hasKnownEnd: async () => { asked += 1; return await hasKnownEnd(); } },
      maxTasks: 10,
    }).prepare(new TextEncoder().encode(id), { deadlineEpochMs: Date.now() + 200 });
    return [kind, asked, cause === null ? null : cause.error];
  };
  assert.deepEqual(await attempt("unknown", async () => true), ["complete", 1, null]);
  assert.deepEqual(await attempt("unknown", async () => false), ["undecided", 1, null]);
  assert.deepEqual(await attempt("unknown", async () => { throw failure; }), ["undecided", 1, failure]);
  assert.deepEqual(await attempt("unavailable", async () => true), ["undecided", 0, null]);
  const [kind, asked, cause] = await attempt("unknown", async () => await new Promise<never>(() => undefined));
  assert.deepEqual([kind, asked, cause instanceof Error], ["undecided", 1, true], "within the attempt");
});

test("a task absent from an incomplete list is not known to be absent", async () => {
  const taskId = { processInstanceId: "damaged", elementId: "Review", activation: 1 };
  const system = { tasks: [], unsupportedTasks: [], unread };
  await assert.rejects(service(system, "reviewers").findTaskCandidate(taskId), WorkSnapshotUnavailableError);
  assert.equal(await service({ ...system, unread: [] }, "reviewers").findTaskCandidate(taskId), null);
});

test("a task that is gone from an instance that was read is absent, whatever else was not read yet", async () => {
  const read = { tasks: [], unsupportedTasks: [], unread: [{ hostingInstance, cause: "notReadYet", sinceEpochMs: 1_000 }] } as const;
  const find = async (processInstanceId: string, registered: readonly string[], reads: readonly SystemWorkSnapshot[] = [read]) => {
    let asked = 0;
    return await service(read, "reviewers", () => reads[Math.min(asked++, reads.length - 1)]!, registered).findTaskCandidate({ processInstanceId, elementId: "Review", activation: 1 });
  };
  assert.equal(await find("read", ["read", "damaged"]), null);
  await assert.rejects(find("damaged", ["read", "damaged"]), WorkSnapshotUnavailableError, "it was not read itself");
  await assert.rejects(find("called", ["read", "damaged"]), WorkSnapshotUnavailableError, "nobody knows which instance hosts a called one");
  const since = { ...read, unread: [{ ...read.unread[0], hostingInstance: { ...hostingInstance, processInstanceId: "registered since" } }] };
  await assert.rejects(find("registered since", ["registered since"], [read, since]), WorkSnapshotUnavailableError, "the list was read before the registration");
});
