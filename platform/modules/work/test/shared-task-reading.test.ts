/** What a person gets of a reading of the open tasks that others share: only the own part of it, and never without the own last action. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { FakeActorResolver, OperationsAuthorizationPolicy, TaskAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";
import { PostgresqlWorkSnapshotReader, PostgresqlWorkSnapshotService } from "@bpmn-lean/platform-work";

import { publication } from "./support/work-repository-contract.ts";

type Claim = Readonly<{ generation: number; actor: string | null }>;

/** A store with one task for each of `groups`, in the instances `task-1`, `task-2` and so on, and how often its tasks were read whole. */
function store(...groups: readonly string[]) {
  const state = {
    generation: "7", readings: 0, isAway: false,
    claims: new Map<string, Claim>(), ended: new Set<string>(), damagedClaims: new Set<string>(),
    /** Runs while the store reads the tasks, after it has decided what it returns. */
    during: async (): Promise<void> => undefined,
  };
  const ids = groups.map((_, index) => `task-${String(index + 1)}`);
  const claimOf = (id: string) => {
    const claim = state.claims.get(id);
    return { claim_generation: claim === undefined ? null : String(claim.generation), actor_id: state.damagedClaims.has(id) ? "" : claim?.actor == null ? null : Buffer.from(claim.actor) };
  };
  const taskColumns = (id: string) => ({ task_process_instance_id: Buffer.from(id), element_id: Buffer.from("Review"), activation: "1" });
  const tasks = () => {
    const open = ids.filter((id) => !state.ended.has(id));
    const context = {
      sound: true, now_epoch_ms: "1000", population_head: String(ids.length), served_generation: state.generation, target_population_head: String(ids.length),
      completed_at: new Date(999), registration_count: String(ids.length), open_item_count: String(open.length), not_read_yet_count: "0", task_count: String(open.length),
      observed_after_at: new Date(999), last_reading_at: new Date(999), not_read_yet: false, told_population_ordinal: null, task_json: null,
    };
    return open.length === 0 ? [context] : open.map((id) => {
      const [ordinal, instance] = [String(ids.indexOf(id) + 1), JSON.stringify({ ...publication.instance, processInstanceId: id })];
      return {
        ...context, told_population_ordinal: ordinal, current_population_ordinal: ordinal, item_population_ordinal: ordinal,
        item_process_instance_id: Buffer.from(id), expected_public_instance_json: instance, expected_work_locator: Buffer.from("private"), expected_observation: "active",
        item_state: "succeeded", item_observed_at: new Date(999), unsupported_tasks_json: "[]", unread_cause: null, unread_since_at: null,
        process_instance_id: Buffer.from(id), public_instance_json: instance, work_locator: Buffer.from("private"), observation: "active",
        task_json: JSON.stringify({ id: { processInstanceId: id, elementId: "Review", activation: 1 }, name: "Review", state: "active",
          metadata: { assignment: { candidates: [{ kind: "group", id: groups[ids.indexOf(id)] }] } } }),
        structured_task_json: null, worklist_priority: null, ...taskColumns(id), ...claimOf(id),
      };
    });
  };
  const changes = () => {
    const none = { process_instance_id: null, task_process_instance_id: null, element_id: null, activation: null, claim_generation: null, actor_id: null };
    // An ended instance and a claim whose stored identity is damaged keep nobody from the list.
    const damaged = { ...none, process_instance_id: Buffer.of(0xff) };
    const rows = [
      none, damaged, { ...damaged, claim_generation: "1" },
      ...ids.filter((id) => state.ended.has(id)).map((id) => ({ ...none, process_instance_id: Buffer.from(id) })),
      ...[...state.claims.keys()].map((id) => ({ process_instance_id: Buffer.from(id), ...taskColumns(id), ...claimOf(id) })),
    ];
    return rows.map((row) => ({ served_generation: state.generation, ...row }));
  };
  const reader = new PostgresqlWorkSnapshotReader({
    runtime: { query: async ({ text }: { text: string }) => {
      if (!text.includes("task_json")) return { rows: changes() };
      state.readings += 1;
      const [rows, isAway] = [tasks(), state.isAway];
      await state.during();
      if (isAway) throw new Error("the store is away");
      return { rows };
    } } as never,
    maxAgeMs: 60_000, sharedForMs: 60_000, reportUnread: () => undefined,
  });
  const refuse = async () => assert.fail("a list asks for no single task");
  const seenBy = (id: string, group: string) => {
    const service = new PostgresqlWorkSnapshotService({
      shownTasks: 10, reader, lookup: { find: refuse, isKnownAbsent: refuse }, registrations: { getProcessRegistration: refuse, getClaim: refuse },
      hasUnrecordedInstances: async () => false, actors: new FakeActorResolver({ id, groups: [group] }), authorization: new TaskAuthorizationPolicy(),
      operationsAuthorization: new OperationsAuthorizationPolicy("operators"),
    });
    return async () => (await service.listTasks()).value.tasks.map(({ task, claim, claimGeneration }) => [task.id.processInstanceId, claim?.actorId ?? null, claimGeneration]);
  };
  return { state, seenBy };
}

test("persons of different groups who look at once share one reading, and each gets the own tasks alone", async () => {
  const { state, seenBy } = store("reviewers", "accountants", "reviewers");
  const [ada, bob, cleo] = [seenBy("ada", "reviewers"), seenBy("bob", "accountants"), seenBy("cleo", "visitors")];
  const own = [[["task-1", null, 0], ["task-3", null, 0]], [["task-2", null, 0]], []];
  assert.deepEqual(await Promise.all([ada(), bob(), cleo()]), own);
  assert.deepEqual([await ada(), await bob(), await cleo()], own);
  assert.equal(state.readings, 1);
});

test("a claim, a release and an ended instance are seen by the next look of whoever caused them, and a claim by nobody who may not see it", async () => {
  const { state, seenBy } = store("reviewers", "reviewers");
  const [ada, bob] = [seenBy("ada", "reviewers"), seenBy("bob", "reviewers")];
  const free = ["task-2", null, 0];
  await ada();
  state.claims.set("task-1", { generation: 1, actor: "ada" });
  assert.deepEqual(await ada(), [["task-1", "ada", 1], free]);
  assert.deepEqual(await bob(), [free], "it is hers now");
  state.claims.set("task-1", { generation: 2, actor: null });
  assert.deepEqual(await ada(), [["task-1", null, 2], free]);
  assert.deepEqual(await bob(), [["task-1", null, 2], free]);
  state.ended.add("task-1");
  assert.deepEqual(await ada(), [free], "its instance has ended");
  assert.equal(state.readings, 1);
});

test("a claim made while a reading runs is seen by who joins that reading afterwards", async () => {
  const { state, seenBy } = store("reviewers");
  const [ada, bob] = [seenBy("ada", "reviewers"), seenBy("bob", "reviewers")];
  const [begun, goOn] = [Promise.withResolvers<void>(), Promise.withResolvers<void>()];
  state.during = async () => { begun.resolve(); await goOn.promise; };
  const first = bob();
  await begun.promise;
  state.claims.set("task-1", { generation: 1, actor: "ada" });
  const joined = ada();
  goOn.resolve();
  await first;
  assert.deepEqual(await joined, [["task-1", "ada", 1]]);
  assert.equal(state.readings, 1);
});

test("reads again where another generation is served or a claim is damaged", async () => {
  const { state, seenBy } = store("reviewers", "reviewers");
  const ada = seenBy("ada", "reviewers");
  await ada();
  for (const [generation, readings] of [["8", 2], ["9", 3], ["10", 4]] as const) {
    state.generation = generation;
    await ada();
    await ada();
    assert.equal(state.readings, readings);
  }
  state.claims.set("task-1", { generation: 1, actor: "ada" });
  state.damagedClaims.add("task-1");
  const others = [["task-2", null, 0]];
  assert.deepEqual(await ada(), others, "the damage takes its own instance only");
  assert.deepEqual(await ada(), others);
  assert.equal(state.readings, 5, "and is shared as well");
});

test("a failed reading reaches only those who waited for it", async () => {
  const { state, seenBy } = store("reviewers");
  const [ada, bob] = [seenBy("ada", "reviewers"), seenBy("bob", "reviewers")];
  state.isAway = true;
  for (const result of await Promise.allSettled([ada(), bob()])) assert.equal(result.status, "rejected");
  assert.equal(state.readings, 1);
  state.isAway = false;
  assert.equal((await ada()).length, 1);
});
