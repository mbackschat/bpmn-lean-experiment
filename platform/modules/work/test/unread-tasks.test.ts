/** What a task list tells of the open instances it could not read, and to whom. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { FakeActorResolver, OperationsAuthorizationPolicy, TaskAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";
import { PostgresqlWorkSnapshotService, WorkSnapshotUnavailableError } from "@bpmn-lean/platform-work";
import type { PostgresqlWorkSnapshotReader } from "@bpmn-lean/platform-work";

import { publication } from "./support/work-repository-contract.ts";

type SystemWorkSnapshot = Awaited<ReturnType<PostgresqlWorkSnapshotReader["read"]>>["value"];

const hostingInstance = { ...publication.instance, processInstanceId: "damaged" };
const unread = [{ hostingInstance, cause: "unreadable", sinceEpochMs: 1_000 }] as const;
const causes = [{ cause: "unreadable", processInstances: 1, sinceEpochMs: 1_000 }];

function service(value: SystemWorkSnapshot, group: string) {
  return new PostgresqlWorkSnapshotService({
    reader: { read: async () => ({ value, freshness: null }) },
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

test("a task absent from an incomplete list is not known to be absent", async () => {
  const taskId = { processInstanceId: "damaged", elementId: "Review", activation: 1 };
  const system = { tasks: [], unsupportedTasks: [], unread };
  await assert.rejects(service(system, "reviewers").findTaskCandidate(taskId), WorkSnapshotUnavailableError);
  assert.equal(await service({ ...system, unread: [] }, "reviewers").findTaskCandidate(taskId), null);
});
