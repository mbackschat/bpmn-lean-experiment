/** What a task list tells of the open instances it could not read, and to whom. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { FakeActorResolver, OperationsAuthorizationPolicy, TaskAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";
import { PostgresqlOpenTasks, PostgresqlWorkSnapshotService } from "@bpmn-lean/platform-work";
import type { PostgresqlWorkSnapshotReader } from "@bpmn-lean/platform-work";

import { noForms, noKeys } from "./support/stored-open-tasks.ts";
import { publication } from "./support/work-repository-contract.ts";

type SystemWorkSnapshot = Awaited<ReturnType<PostgresqlWorkSnapshotReader["read"]>>["value"];

const hostingInstance = { ...publication.instance, processInstanceId: "damaged" };
const unread = [{ hostingInstance, cause: "unreadable", sinceEpochMs: 1_000 }] as const;
const causes = [{ cause: "unreadable", processInstances: 1, sinceEpochMs: 1_000 }];

function service(value: SystemWorkSnapshot, group: string) {
  return new PostgresqlWorkSnapshotService({
    shownTasks: 10, countedTasks: 1_000,
    reader: { read: async () => ({ value, freshness: null }) },
    lookup: { find: async () => assert.fail("a list looks for no task") },
    registrations: { getProcessRegistration: async () => assert.fail("nor for its instance"), getClaim: async () => assert.fail("nor for its claim") },
    callersOf: () => [],
    withoutRecord: async () => assert.fail("every instance here has a record"),
    actors: new FakeActorResolver({ id: "demo-user", groups: [group] }),
    authorization: new TaskAuthorizationPolicy("operators"),
    operationsAuthorization: new OperationsAuthorizationPolicy("operators"),
  });
}

test("everybody learns that instances are missing, only the operations group learns which", async () => {
  const system = { tasks: [], unsupportedTasks: [], unread };
  assert.deepEqual((await service(system, "reviewers").listTasks()).value, { tasks: [], unread: { causes } });
  assert.deepEqual((await service(system, "operators").listTasks()).value, { tasks: [], unread: { causes, instances: unread } });
  assert.deepEqual((await service({ ...system, unread: [] }, "operators").listTasks()).value, { tasks: [] });
  const unnamed = { ...system, unread: [], unnamedSinceEpochMs: [1_000] };
  assert.deepEqual((await service(unnamed, "reviewers").listTasks()).value, { tasks: [], unread: { causes } });
  assert.deepEqual((await service(unnamed, "operators").listTasks()).value, { tasks: [], unread: { causes, unnamed: 1 } });
});

test("an instance the engine does not know is over only where its end is known, and one with damaged stored rows names the damage", async () => {
  const openTasks = new PostgresqlOpenTasks({ maxTasks: 10, catalogs: noForms, ...noKeys });
  const registration = { instance: hostingInstance, locator: "locator" as never, observation: "active" } as const;
  for (const [status, isKnownEnd, isWhole] of [["unknown", true, true], ["unknown", false, false], ["closed", false, true]] as const) {
    const part = await openTasks.prepare(registration, { status }, isKnownEnd);
    assert.deepEqual([part.isWhole, part.cause], [isWhole, null], `${status} ${String(isKnownEnd)}`);
  }
  const damaged = await openTasks.registered({ query: async () => ({ rows: [{ public_instance_json: "{" }], rowCount: 1 }) } as never, "damaged");
  assert.ok(damaged !== null && "damage" in damaged && damaged.damage instanceof Error);
});
