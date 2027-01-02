/** The local task list beside stored claims that cannot be read. */
import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import { FakeActorResolver, OperationsAuthorizationPolicy, TaskAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";
import { SqliteWorkRepository, WorkService } from "@bpmn-lean/platform-work";

import { noForms } from "./support/stored-open-tasks.ts";
import { publication } from "./support/work-repository-contract.ts";

const elementId = "Review";

test("a claim that cannot be read leaves out its own instance alone, which the list counts and the log names once while it lasts", async (t) => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-damaged-claims-"));
  const file = join(root, "work.sqlite");
  const repository = new SqliteWorkRepository(file);
  const database = new DatabaseSync(file);
  t.after(async () => { database.close(); await repository.close(); await rm(root, { recursive: true, force: true }); });
  database.exec("PRAGMA ignore_check_constraints = ON");
  const hosts = ["host-a", "host-b", "host-c"];
  for (const processInstanceId of hosts) {
    await repository.recordConfirmedProcessInstance({ ...publication, instance: { ...publication.instance, processInstanceId } });
    database.prepare("INSERT INTO work_claims VALUES (?, ?, ?, 1, 1, 'demo-user')").run(processInstanceId, processInstanceId, elementId);
  }
  const reported: DiagnosedFailure[] = [];
  const service = new WorkService({
    repository,
    gateway: {
      observeOpenWork: async ({ hostingProcessInstanceId }: { hostingProcessInstanceId: string }) => ({ status: "open", openUserTasks: [openTask(hostingProcessInstanceId)], unsupportedTasks: [] }),
    },
    ends: { hasKnownEnd: async () => false },
    hasUnrecordedInstances: async () => false,
    actors: new FakeActorResolver({ id: "demo-user", groups: ["reviewers"] }),
    authorization: new TaskAuthorizationPolicy("operators"),
    operationsAuthorization: new OperationsAuthorizationPolicy("reviewers"),
    catalogs: noForms,
    limits: { maxProcesses: 10, shownTasks: 20, countedTasks: 1_000 },
    reportUnread: (failure) => { reported.push(failure as DiagnosedFailure); },
  });
  const listed = async () => {
    const value = await service.listTasks();
    return [value.tasks.map(({ hostingInstance }) => hostingInstance.processInstanceId).toSorted(), value.unread?.causes.map(({ cause, processInstances }) => [cause, processInstances]),
      value.unread?.instances?.map(({ hostingInstance }) => hostingInstance.processInstanceId)];
  };
  assert.deepEqual(await listed(), [hosts, undefined, undefined]);

  const generation = (value: number | bigint) => { database.prepare("UPDATE work_claims SET claim_generation = ? WHERE hosting_process_instance_id = 'host-b'").run(value); };
  const without = [["host-a", "host-c"], [["unreadable", 1]], ["host-b"]];
  for (const damaged of [-1, 2n ** 60n]) {
    generation(damaged);
    assert.deepEqual([await listed(), await listed()], [without, without]);
    assert.deepEqual(reported.splice(0).map(({ diagnosis, processInstanceId }) => [diagnosis, processInstanceId]), [[FailureDiagnosis.OpenTasksUnreadable, "host-b"]], String(damaged));
    await assert.rejects(service.findVisibleTask({ processInstanceId: "host-b", elementId, activation: 1 }), { diagnosis: FailureDiagnosis.OpenTasksUnreadable });
    generation(1);
    assert.deepEqual(await listed(), [hosts, undefined, undefined]);
  }

  await repository.close();
  await assert.rejects(service.listTasks(), (error) => !(error instanceof DiagnosedFailure), "a store that does not answer fails the list");
});

function openTask(processInstanceId: string) {
  return { id: { processInstanceId, elementId, activation: 1 }, name: elementId, state: "active", metadata: { assignment: { candidates: [{ kind: "group", id: "reviewers" }] } } };
}
