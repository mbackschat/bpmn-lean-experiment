/** What is stored of the open tasks of one instance and how the list gives it back. The life of the whole list is in `open-lists-contract.ts` of the recovery Worker. */
import assert from "node:assert/strict";
import { after, before, beforeEach, test } from "node:test";

import { FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type { DiagnosedFailure } from "@bpmn-lean/platform-contracts";
import { FakeActorResolver, OperationsAuthorizationPolicy, TaskAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { PostgresqlWorkRepository, PostgresqlWorkSnapshotReader, PostgresqlWorkSnapshotService, PostgresqlWorkTaskLookup } from "@bpmn-lean/platform-work";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { lookAtList } from "../../../../foundation/recovery-runtime/test/support/stored-reading.ts";
import { claimInput, releaseInput } from "../support/work-repository-contract.ts";
import { beginTaskReading, emptyWork, noForms, storeOpenTasks } from "../support/stored-open-tasks.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("the stored open tasks require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const database = migratedDatabase(baseUrl, "open-tasks");
  const { runtime } = database;
  const repository = new PostgresqlWorkRepository(runtime);
  before(async () => {
    await database.createMigrated();
  });
  after(async () => { await database.drop(); });
  beforeEach(async () => { await runtime.query({ text: emptyWork }); });

  const reader = (reported?: unknown[], over = runtime) => new PostgresqlWorkSnapshotReader({
    runtime: over, maxAgeMs: 30_000, reportUnread: (failure: DiagnosedFailure) => { (reported ?? assert.fail("no stored row is damaged")).push(failure); },
  });

  test("tasks come with their forms and claims in the order of the start, by one query, and what cannot be shown is told to operators alone", async () => {
    const [first, second] = ["é😀\u0000z", "a\u0000z"];
    for (const id of [first, second]) await repository.recordConfirmedProcessInstance(publication(id));
    const notice = { processInstanceId: "called\u0000process", elementId: "Assigned", reason: "assignee" };
    const task = openTask(first, "Review\u0000task", 1);
    await storeOpenTasks(runtime, second, [openTask(second, "Other", 1)]);
    await (await beginTaskReading(runtime, first, { status: "open", openUserTasks: [task], unsupportedTasks: [notice] }, {
      catalogs: { ...noForms, readHumanTaskCatalog: async () => catalog("Review\u0000task") },
    }))();
    await runtime.query({
      text: `
        INSERT INTO bpmn_platform.work_claims (hosting_process_instance_id, task_process_instance_id, element_id, activation, claim_generation, actor_id)
        VALUES ($1, $1, $2, 1, 1, convert_to('demo-user', 'UTF8'))
      `,
      values: [Buffer.from(first), Buffer.from("Review\u0000task")],
    });

    const asked: PostgresqlQuery[] = [];
    const counting = { query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => { asked.push(query); return await runtime.query<Row>(query); } } as unknown as PostgresqlRuntime;
    const read = await reader(undefined, counting).read();
    assert.equal(asked.length, 1);
    assert.deepEqual(read.value.tasks.map(({ registration }) => registration.instance.processInstanceId), [first, second]);
    assert.deepEqual([read.value.tasks[0]?.task, read.value.tasks[0]?.storedClaim.claim?.actorId, read.value.tasks[0]?.structuredTask?.taskDefinition.worklistPriority], [task, "demo-user", 90]);

    const listedBy = async (groups: readonly string[]) => (await new PostgresqlWorkSnapshotService({
      shownTasks: 500, countedTasks: 1_000, reader: reader(), lookup: new PostgresqlWorkTaskLookup(runtime), registrations: repository, callersOf: () => [],
      withoutRecord: async () => assert.fail("every instance here has a record"),
      actors: new FakeActorResolver({ id: "demo-user", groups }), authorization: new TaskAuthorizationPolicy("operators"), operationsAuthorization: new OperationsAuthorizationPolicy("operators"),
    }).listTasks()).value;
    const reviewer = await listedBy(["reviewers"]);
    assert.deepEqual([reviewer.tasks.length, reviewer.tasks[0]?.catalogPresentation?.worklistPriority, "unsupportedTasks" in reviewer], [2, 90, false]);
    const operator = await listedBy(["operators"]);
    assert.deepEqual([operator.tasks, operator.unsupportedTasks?.map(({ hostingInstance, entry }) => [hostingInstance.processInstanceId, entry])], [[], [[first, notice]]]);
  });

  test("a stored task that names a person is theirs, and its group's once its claim was freed", async () => {
    await repository.recordConfirmedProcessInstance(publication("a"));
    const task = { ...openTask("a", "Review", 1), namedPerson: "anna" };
    await storeOpenTasks(runtime, "a", [task]);
    const shown = async (id: string, groups: readonly string[]) => (await new PostgresqlWorkSnapshotService({
      shownTasks: 500, countedTasks: 1_000, reader: reader(), lookup: new PostgresqlWorkTaskLookup(runtime), registrations: repository, callersOf: () => [],
      withoutRecord: async () => assert.fail("every instance here has a record"),
      actors: new FakeActorResolver({ id, groups }), authorization: new TaskAuthorizationPolicy("operators"), operationsAuthorization: new OperationsAuthorizationPolicy("operators"),
    }).listTasks()).value.tasks.map(({ claim, claimGeneration }) => [claim?.actorId, claimGeneration]);
    const stored = async () => [(await reader().read()).value.tasks[0], await new PostgresqlWorkTaskLookup(runtime).find(task.id)].map((item) => item?.task);
    assert.deepEqual(await stored(), [task, task]);
    assert.deepEqual([await shown("anna", []), await shown("ben", ["reviewers"])], [[["anna", 1]], []]);
    await runtime.query({
      text: "INSERT INTO bpmn_platform.work_claims (hosting_process_instance_id, task_process_instance_id, element_id, activation, claim_generation, actor_id) VALUES ('a', 'a', 'Review', 1, 2, NULL)",
    });
    assert.deepEqual([await shown("anna", []), await shown("ben", ["reviewers"])], [[], [[undefined, 2]]]);
  });

  test("a called task is stored and read back with the form of its own file, and one of a file that is not there without any", async () => {
    await repository.recordConfirmedProcessInstance(publication("order"));
    const ofFile = (sha: string, version: number) => ({ processId: "Check", version, sourceSha256: sha.repeat(64) });
    const uploaded = { ...ofFile("c", 7), semanticProfile: "profile-1" };
    const known = { ...openTask("order/check", "Review", 1), calledProcess: ofFile("c", 3) };
    const lost = { ...openTask("order/check", "Review", 2), calledProcess: ofFile("d", 4) };
    await storeOpenTasks(runtime, "order", [known, lost], {
      catalogs: {
        readHumanTaskCatalog: async ({ processId, version }) => processId === "Check" && version === 7
          ? { ...catalog("Review"), processId, sourceSha256: uploaded.sourceSha256 } : catalog("Review"),
        readCalledDefinition: async (_hosting, called) => called.sourceSha256 === uploaded.sourceSha256 ? uploaded : null,
      },
    });
    const { tasks } = (await reader().read()).value;
    const read = new Map(tasks.map((item) => [item.task.id.activation, item]));
    assert.deepEqual([read.get(1)?.task.calledProcess, read.get(1)?.structuredTask?.catalogIdentity], [known.calledProcess, uploaded]);
    assert.deepEqual([read.get(2)?.task.calledProcess, read.get(2)?.structuredTask], [lost.calledProcess, null]);
    const found = await new PostgresqlWorkTaskLookup(runtime).find(known.id);
    assert.deepEqual(found?.structuredTask?.catalogIdentity, uploaded);
  });

  test("stored rows that contradict each other make their instance alone unreadable, which is reported", async () => {
    for (const damage of [
      "UPDATE bpmn_platform.work_open_tasks SET task_json = '{ ' || substr(task_json, 2)",
      "UPDATE bpmn_platform.work_open_tasks SET element_id = 'drifted'",
      "UPDATE bpmn_platform.work_instance_readings SET unsupported_tasks_json = '[ ]'",
      "UPDATE bpmn_platform.work_instance_readings SET unread_cause = 'unreadable', unread_since_epoch_ms = 1",
      "UPDATE bpmn_platform.work_processes SET public_instance_json = replace(public_instance_json, 'profile-1', 'profile-2') || ' '",
    ]) {
      await runtime.query({ text: emptyWork });
      for (const id of ["damaged", "good"]) {
        await repository.recordConfirmedProcessInstance(publication(id));
        await storeOpenTasks(runtime, id, [openTask(id, "Review", 1)]);
      }
      await runtime.query({ text: `${damage} WHERE process_instance_id = 'damaged'` });
      const reported: DiagnosedFailure[] = [];
      const { value } = await reader(reported).read();
      assert.deepEqual([value.tasks.map(({ task }) => task.id.processInstanceId), value.unread.length + (value.unnamedSinceEpochMs?.length ?? 0), reported.map(({ diagnosis }) => diagnosis)], [["good"], 1, [FailureDiagnosis.OpenTasksUnreadable]], damage);
    }
  });

  test("an answer from before a later reading changes nothing, and one from before the end of its instance only takes out what was stored", async () => {
    await repository.recordConfirmedProcessInstance(publication("a"));
    const names = async () => (await reader().read()).value.tasks.map(({ task }) => task.id.elementId);
    const answer = (elementId: string) => ({ status: "open", openUserTasks: [openTask("a", elementId, 1)], unsupportedTasks: [] }) as const;
    const early = await beginTaskReading(runtime, "a", answer("Early"));
    await repository.recordObservation("a", "active");
    await early();
    await lookAtList(runtime);
    assert.deepEqual(await names(), ["Early"], "somebody else who finds the instance active changes nothing of its tasks");
    const slow = await beginTaskReading(runtime, "a", answer("Slow"));
    await runtime.query({ text: "SELECT pg_sleep(0.005)" });
    await storeOpenTasks(runtime, "a", [openTask("a", "Second", 1)]);
    await slow();
    assert.deepEqual(await names(), ["Second"]);
    const late = await beginTaskReading(runtime, "a", answer("Late"));
    await repository.recordObservation("a", "closed");
    await late();
    assert.deepEqual([await names(), (await repository.getProcessRegistration("a"))?.observation], [[], "closed"], "closed is final");
    assert.deepEqual((await runtime.query({ text: "SELECT 1 FROM bpmn_platform.work_open_tasks" })).rows, []);
  });

  test("whichever of a claim and a reading of its instance is stored first, the holder stands beside the task, and neither waits for the other for ever", { timeout: 30_000 }, async () => {
    const ids = Array.from({ length: 12 }, (_, index) => `met-${String(index)}`);
    for (const id of ids) {
      await repository.recordConfirmedProcessInstance(publication(id));
      await storeOpenTasks(runtime, id, [openTask(id, "Review", 1)]);
    }
    const holders = async () => (await runtime.query({
      text: `
        SELECT convert_from(task.process_instance_id, 'UTF8') AS id, convert_from(task.holder, 'UTF8') AS stored, convert_from(claim.actor_id, 'UTF8') AS claimed
        FROM bpmn_platform.work_open_tasks AS task LEFT JOIN bpmn_platform.work_claims AS claim
          ON claim.hosting_process_instance_id = task.process_instance_id AND claim.element_id = task.element_id AND claim.activation = task.activation
        WHERE task.element_id = 'Review' ORDER BY task.place
      `,
    })).rows.map(Object.values);
    // Ada claims, somebody frees it, and Ben claims.
    for (const [round, actor] of (["ada", null, "ben"] as const).entries()) {
      const readings = await Promise.all(ids.map(async (id) => await beginTaskReading(runtime, id, { status: "open", openUserTasks: [openTask(id, "Review", 1), openTask(id, `Later_${String(round)}`, 1)], unsupportedTasks: [] })));
      await Promise.all(ids.flatMap((id, index) => {
        const action = `${id}-${String(round)}`;
        const task = { hostingProcessInstanceId: id, taskId: openTask(id, "Review", 1).id };
        const own = <Events extends object>(events: Events) => Object.fromEntries(Object.entries(events).map(([name, event]) => [name, { ...event, ...task }])) as Events;
        const claim = claimInput(action, actor ?? "ada", round, action);
        const release = releaseInput(action, "ada", 1, action);
        const act = async () => actor !== null ? await repository.claimTask({ ...claim, task, audit: own(claim.audit) }) : await repository.releaseTask({ ...release, task, audit: own(release.audit) });
        return index % 2 === 0 ? [act(), readings[index]!()] : [readings[index]!(), act()];
      }));
      assert.deepEqual(await holders(), ids.map((id) => [id, actor, actor]));
    }
  });
}

function publication(processInstanceId: string) {
  return {
    instance: {
      processInstanceId,
      definition: {
        processId: "Review_Process", version: 1,
        source: { kind: "bpmnSource" as const, id: "review.bpmn", sha256: "a".repeat(64), byteLength: 42, declaredEncoding: null, decodedAs: "UTF-8" as const },
        semanticProfile: "profile-1", startCapabilities: { messageStarts: [], timerStarts: [] }, sourceOverlay: null,
      },
    },
    locator: `private:${processInstanceId}`,
  };
}

function openTask(processInstanceId: string, elementId: string, activation: number) {
  return {
    id: { processInstanceId, elementId, activation }, name: elementId, state: "active" as const,
    metadata: { assignment: { candidates: [{ kind: "group" as const, id: "reviewers" }] as const } },
  };
}

function catalog(elementId: string) {
  return {
    schemaVersion: "bpmn-lean-human-task-catalog/v1" as const, processId: "Review_Process", semanticProfile: "profile-1", sourceSha256: "a".repeat(64),
    tasks: [{
      elementId, description: "Review the request", worklistPriority: 90,
      form: {
        schemaVersion: "bpmn-lean-structured-form/v1" as const,
        fields: [{ key: "approved", label: "Approved", helpText: null, defaultValue: null, visibleForActions: "all" as const, requiredForActions: [], kind: "boolean" as const }],
        actions: [
          { id: "approve", label: "Approve", intent: "primary" as const, resolutionValue: "approved" }, { id: "reject", label: "Reject", intent: "neutral" as const, resolutionValue: "rejected" },
        ],
        resolutionVariable: "resolution",
      },
    }],
  };
}
