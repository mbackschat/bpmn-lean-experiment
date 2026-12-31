/** What a task list tells of the open instances it could not read, and to whom. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { FakeActorResolver, OperationsAuthorizationPolicy, TaskAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";
import { PostgresqlWorkSnapshotRecoveryStep, PostgresqlWorkSnapshotService } from "@bpmn-lean/platform-work";
import type { PostgresqlWorkSnapshotReader } from "@bpmn-lean/platform-work";

import { publication } from "./support/work-repository-contract.ts";

type SystemWorkSnapshot = Awaited<ReturnType<PostgresqlWorkSnapshotReader["read"]>>["value"];

const hostingInstance = { ...publication.instance, processInstanceId: "damaged" };
const unread = [{ hostingInstance, cause: "unreadable", sinceEpochMs: 1_000 }] as const;
const causes = [{ cause: "unreadable", processInstances: 1, sinceEpochMs: 1_000 }];

function service(value: SystemWorkSnapshot, group: string) {
  return new PostgresqlWorkSnapshotService({
    shownTasks: 10,
    reader: { read: async () => ({ value, freshness: null }) },
    lookup: { find: async () => assert.fail("a list looks for no task"), isKnownAbsent: async () => assert.fail("a list looks for no task") },
    registrations: { getProcessRegistration: async () => assert.fail("nor for its instance"), getClaim: async () => assert.fail("nor for its claim") },
    hasUnrecordedInstances: async () => false,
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
  const unnamed = { ...system, unread: [], unnamedSinceEpochMs: [1_000] };
  assert.deepEqual((await service(unnamed, "reviewers").listTasks()).value, { tasks: [], unread: { causes } });
  assert.deepEqual((await service(unnamed, "operators").listTasks()).value, { tasks: [], unread: { causes, unnamed: 1 } });
});

test("recovery tries an instance with damaged stored rows again and names the damage, so that it comes back once repaired", async () => {
  const { kind, cause, ...rest } = await new PostgresqlWorkSnapshotRecoveryStep({
    runtime: { query: async () => ({ rows: [{ public_instance_json: "{" }] }) } as never,
    gateway: { observeOpenWork: async () => assert.fail("damaged rows name nobody to ask") },
    catalogs: { readHumanTaskCatalog: async () => null, readCalledDefinition: async () => null }, ends: { hasKnownEnd: async () => false }, maxTasks: 10,
  }).prepare(new TextEncoder().encode("damaged"), { deadlineEpochMs: Date.now() + 200 });
  assert.deepEqual([kind, cause?.error instanceof Error, rest], ["undecided", true, {}]);
});

test("recovery asks for the end of an instance the engine does not know, and an end it cannot learn stays undecided", async () => {
  const id = hostingInstance.processInstanceId;
  const registered = { public_instance_json: JSON.stringify(hostingInstance), work_locator: Buffer.from("locator"), observation: "active" };
  const row = {
    audit_head: "0", generation: "1", population_ordinal: "1", current_population_ordinal: "1", item_process_instance_id: Buffer.from(id), process_instance_id: Buffer.from(id),
    expected_public_instance_json: registered.public_instance_json, expected_work_locator: registered.work_locator, expected_observation: "active",
    item_state: "pending", item_observed_at: null, work_action_head: "0", operate_action_head: "0", ...registered,
  };
  const failure = new Error("the other store is away");
  const attempt = async (status: "unknown" | "unavailable", hasKnownEnd: () => Promise<boolean>) => {
    let asked = 0;
    const { kind, cause } = await new PostgresqlWorkSnapshotRecoveryStep({
      runtime: { query: async () => ({ rows: [row] }) } as never,
      gateway: { observeOpenWork: async () => ({ status }) },
      catalogs: { readHumanTaskCatalog: async () => null, readCalledDefinition: async () => null },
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
