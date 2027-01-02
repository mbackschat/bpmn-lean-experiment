import { withoutPerson } from "@bpmn-lean/platform-contracts";
import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

import type { WorkAuditEvent } from "@bpmn-lean/platform-contracts";
import {
  SqliteWorkRepository,
  WorkAuditOutboxService,
  WorkCompletionReconciliationService,
  WorkMutationService,
  WorkRepositoryStoredValueError,
} from "@bpmn-lean/platform-work";
import type {
  WorkCompletionBinding,
  WorkCompletionServiceOptions,
} from "@bpmn-lean/platform-work";

import { textBeforeFieldNames, upgradedStructuredBinding } from "./support/structured-completion-before-field-names.ts";
import {
  claimInput,
  completionAudit,
  completionBinding,
  publication,
  releaseInput,
  task,
} from "./support/work-repository-contract.ts";

type EngineAnswer = Awaited<ReturnType<WorkCompletionServiceOptions["gateway"]["completeWork"]>>;
type TaskReading = "found" | "notFound" | "closed" | "unknown" | "unavailable" | "unreadable" | "throws";
type Engine = (commandId: string, call: number) => Promise<EngineAnswer>;

const committed = async (commandId: string): Promise<EngineAnswer> => ({ kind: "semantic", commandId, outcome: "committed" });
const lost = async (): Promise<EngineAnswer> => { throw new Error("response lost"); };
const refused = async (commandId: string): Promise<EngineAnswer> => ({ kind: "semantic", commandId, outcome: "rejected" });
const closed = async (commandId: string): Promise<EngineAnswer> =>
  ({ kind: "processClosed", commandId, receipt: { processInstanceId: task.hostingProcessInstanceId } });

test("a completion whose answer was lost is decided at the next start without its user", async () => {
  await withPlatform(async ({ claim, reserve, start, audited, repository }) => {
    await claim();
    const binding = await reserve("complete-1");
    await start(lost);
    assert.equal((await repository.getCompletionAction("complete-1"))?.state, "indeterminate");

    const restarted = await start(committed);
    assert.equal(restarted.requests.length, 1);
    assert.deepEqual(restarted.requests[0], {
      locator: publication.locator,
      hostingProcessInstanceId: task.hostingProcessInstanceId,
      stimulus: {
        kind: "completeUserTaskInstance",
        commandId: "complete-1",
        taskId: task.taskId,
        submittedValues: [{ name: "approved", value: { kind: "boolean", value: true } }],
      },
    });
    assert.deepEqual(await repository.getCompletionAction("complete-1"), {
      binding,
      state: "committed",
      result: { state: "committed", actionId: "complete-1", taskId: task.taskId },
    });
    assert.deepEqual(await repository.getClaim(task), { claimGeneration: 2, claim: null });
    assert.deepEqual(audited(), [["actor\u0000a", "claimed"], ["actor\u0000a", "reserved"],
      ["actor\u0000a", "indeterminate"], ["actor\u0000a", "committed"]]);

    assert.equal((await start(committed)).requests.length, 0);
    assert.equal(audited().length, 4);
  });
});

test("a start sends the open completions although none of their events can be read, and the history gets them all once they can", async () => {
  await withPlatform(async ({ databaseFile, claim, reserve, start, audited, repository }) => {
    await claim();
    await reserve("complete-1");
    await start(lost);
    const swap = (from: string, to: string) => {
      const database = new DatabaseSync(databaseFile);
      database.prepare("UPDATE work_audit_outbox SET delivered = 0, event_json = replace(event_json, ?, ?) WHERE ordinal <= 3").run(from, to);
      database.close();
    };
    swap("{", "[");
    const before = audited().length;
    assert.equal((await start(committed)).requests.length, 1);
    assert.equal((await repository.getCompletionAction("complete-1"))?.state, "committed");
    assert.equal(audited().length, before, "nothing is passed over");
    swap("[", "{");
    assert.equal((await start(committed)).requests.length, 0);
    assert.deepEqual(audited().slice(before).map(([, outcome]) => outcome), ["claimed", "reserved", "indeterminate", "committed"]);
  });
});

test("a start takes over a submission that stopped in the middle as one whose answer was lost", async () => {
  await withPlatform(async ({ claim, reserve, start, repository }) => {
    await claim();
    const binding = await reserve("complete-1");
    await repository.beginCompletionSubmission("complete-1", binding);
    await start(async (commandId) => ({ kind: "notTaken", commandId }));
    assert.equal((await repository.getCompletionAction("complete-1"))?.state, "indeterminate");
    await start(committed);
    assert.equal((await repository.getCompletionAction("complete-1"))?.state, "committed");
  });
});

for (const [answer, engine] of [["refuses it", refused], ["has closed its instance", closed]] as const) {
  for (const first of ["its answer was lost", "its server stopped in the middle"] as const) {
    test(`a completion that may have committed is not recorded as rejected when ${first} and the engine ${answer} later`, async () => {
      await withPlatform(async ({ claim, reserve, start, audited, repository }) => {
        await claim();
        const binding = await reserve("complete-1");
        if (first === "its answer was lost") await start(lost);
        else await repository.beginCompletionSubmission("complete-1", binding);
        // The first submission committed, and the engine has forgotten it since.
        await start(engine);
        const undecided = await repository.getCompletionAction("complete-1");
        assert.deepEqual([undecided?.state, undecided?.result?.state], ["indeterminate", "indeterminate"]);
        assert.deepEqual((await repository.getClaim(task)).claim, { actorId: "actor\u0000a", generation: 1 });
        assert.equal((await repository.releaseTask(releaseInput("release", "actor\u0000a", 1, "release"))).kind, "completionUnderway");
        assert.equal((await start(engine)).requests.length, 1, "it is asked for again");
        assert.deepEqual(audited().map(([, outcome]) => outcome), ["claimed", "reserved", "indeterminate", "conflict"]);
      });
    });
  }
  test(`a completion sent once is rejected when the engine ${answer}`, async () => {
    await withPlatform(async ({ claim, reserve, start, repository, reads }) => {
      await claim();
      await reserve("complete-1");
      await start(engine);
      assert.equal((await repository.getCompletionAction("complete-1"))?.state, "rejected");
      assert.equal(reads(), 0);
    });
  });
}

for (const outcome of ["rejected", "rolledBack", "semanticFailure", "unsupported"] as const) {
  test(`a completion the engine answers with ${outcome} while its task is still open never committed and gives its place free`, async () => {
    await withPlatform(async ({ claim, reserve, start, repository, show }) => {
      await claim();
      await reserve("complete-1");
      await start(lost);
      show("found");
      await start(async (commandId) => ({ kind: "semantic", commandId, outcome }));
      const action = await repository.getCompletionAction("complete-1");
      assert.deepEqual(action?.result?.state === "rejected" ? action.result.engineResult : action?.state, { kind: "semantic", outcome });
      await reserve("complete-2");
    });
  });
}

for (const status of ["closed", "unknown", "unavailable", "unreadable", "throws"] as const) {
  test(`a refusal proves nothing while the read of the task answers ${status}`, async () => {
    await withPlatform(async ({ claim, reserve, start, repository, show, reported }) => {
      await claim();
      await reserve("complete-1");
      await start(lost);
      show(status);
      await start(refused);
      assert.equal((await repository.getCompletionAction("complete-1"))?.state, "indeterminate");
      assert.deepEqual(reported, []);
    });
  });
}

test("a start sends a completion of a released instance no more, and leaves it as it is", async () => {
  await withPlatform(async ({ claim, reserve, start, audited, repository, released }) => {
    await claim();
    await reserve("complete-1");
    released.add(task.hostingProcessInstanceId);
    assert.equal((await start(committed)).requests.length, 0);
    assert.equal((await repository.getCompletionAction("complete-1"))?.state, "reserved");
    released.clear();
    await start(lost);
    released.add(task.hostingProcessInstanceId);
    const before = audited().length;
    assert.equal((await start(committed)).requests.length, 0);
    assert.deepEqual([(await repository.getCompletionAction("complete-1"))?.state, audited().length], ["indeterminate", before]);
  });
});

test("a completion never sent is sent only while its user still holds the claim", async () => {
  await withPlatform(async ({ claim, reserve, start, repository }) => {
    await claim();
    await reserve("complete-1");
    await repository.releaseTask(releaseInput("release", "actor\u0000a", 1, "release"));
    assert.equal((await start(committed)).requests.length, 0);
    assert.equal((await repository.getCompletionAction("complete-1"))?.state, "reserved");

    await repository.claimTask(claimInput("claim-again", "actor\u0000a", 2, "claim-again"));
    await reserve("complete-2", 3);
    const restarted = await start(committed);
    assert.deepEqual(restarted.requests.map(({ stimulus }) => stimulus.commandId), ["complete-2"]);
    assert.equal((await repository.getCompletionAction("complete-2"))?.state, "committed");
  });
});

test("an action nobody can decide is asked once a start and holds up no other", async () => {
  await withPlatform(async ({ claim, reserve, start, repository }) => {
    await claim();
    await reserve("complete-unknown");
    const other = await reserve("complete-other", 1, "other-task");
    const answers: Engine = async (commandId) => commandId === "complete-unknown"
      ? { kind: "processUnknown", commandId, processInstanceId: task.hostingProcessInstanceId }
      : committed(commandId);
    // The engine answers nobody before it was asked for both, which a start that asks one by one never does.
    let bothAsked = (): void => undefined;
    const both = new Promise<void>((resolve) => { bothAsked = resolve; });
    assert.equal((await start(async (commandId, call) => {
      if (call === 2) bothAsked();
      await both;
      return answers(commandId, call);
    })).requests.length, 2);
    assert.equal((await repository.getCompletionAction("complete-unknown"))?.state, "indeterminate");
    assert.deepEqual((await repository.getClaim(task)).claim, { actorId: "actor\u0000a", generation: 1 });
    assert.equal((await repository.getCompletionAction(other.actionId))?.state, "committed");
    assert.equal((await start(answers)).requests.length, 1);
  });
});

test("a start does not wait for an engine that is silent, and still records its late answer", async () => {
  await withPlatform(async ({ claim, reserve, start, repository, reported }) => {
    await claim();
    await reserve("complete-1");
    let answer = (_: EngineAnswer): void => undefined;
    const started = await start(() => new Promise((resolve) => { answer = resolve; }), 20);
    assert.equal((await repository.getCompletionAction("complete-1"))?.state, "submitting");
    answer(await committed("complete-1"));
    for (let turn = 0; turn < 50 && started.pending() > 0; turn += 1) await new Promise((resolve) => setImmediate(resolve));
    assert.equal((await repository.getCompletionAction("complete-1"))?.state, "committed");
    assert.deepEqual(reported, []);
  });
});

test("an action that cannot be recovered is reported and keeps neither the start nor another one", async () => {
  await withPlatform(async ({ claim, reserve, start, repository, reported }) => {
    await claim();
    await reserve("complete-1");
    await reserve("complete-astray", 1, "other-task", "nowhere");
    await start(committed);
    assert.equal((await repository.getCompletionAction("complete-1"))?.state, "committed");
    assert.equal((await repository.getCompletionAction("complete-astray"))?.state, "reserved");
    assert.deepEqual(reported.map((error) => (error as Error).name), ["WorkCompletionIntegrityError"]);
  });
});

for (const [identity, sql] of [
  ["is empty", "''"],
  // SQLite's text answers a replacement character for such a byte, under which no row is found.
  ["is no UTF-8", "CAST(X'63FF' AS TEXT)"],
] as const) test(`an action whose identity ${identity} is reported and keeps neither the start nor another one`, async () => {
  await withPlatform(async ({ databaseFile, claim, reserve, start, repository, reported }) => {
    await claim();
    await reserve("complete-1");
    await reserve("complete-nameless", 1, "other-task");
    const database = new DatabaseSync(databaseFile);
    try {
      database.exec(`UPDATE work_completions SET action_id = ${sql} WHERE action_id = 'complete-nameless'`);
    } finally {
      database.close();
    }
    await start(committed);
    assert.equal((await repository.getCompletionAction("complete-1"))?.state, "committed");
    assert.equal(reported.length, 1);
  });
});

for (const [column, value] of [
  ["action_id", "'moved'"],
  ["actor_id", "'somebody-else'"],
  ["hosting_process_instance_id", "'elsewhere'"],
  ["task_process_instance_id", "'elsewhere'"],
  ["element_id", "CAST(X'63FF' AS TEXT)"],
  ["activation", "activation + 1"],
  ["claim_generation", "claim_generation + 1"],
] as const) test(`an action whose ${column} says otherwise than its binding is reported and keeps neither the start nor another one`, async () => {
  await withPlatform(async ({ databaseFile, claim, reserve, start, repository, reported }) => {
    await claim();
    await reserve("complete-1");
    await reserve("complete-damaged", 1, "other-task");
    const database = new DatabaseSync(databaseFile);
    try {
      database.exec(`UPDATE work_completions SET ${column} = ${value} WHERE action_id = 'complete-damaged'`);
    } finally {
      database.close();
    }
    assert.deepEqual((await start(committed)).requests.map(({ stimulus }) => stimulus.commandId), ["complete-1"]);
    assert.equal((await repository.getCompletionAction("complete-1"))?.state, "committed");
    assert.equal(reported.length, 1);
  });
});

test("a structured completion stored without its field names is readable after the upgrade and is recovered", async () => {
  await withPlatform(async ({ claim, start, repository, databaseFile }) => {
    await claim();
    const binding = upgradedStructuredBinding("complete-1");
    assert.equal((await repository.reserveCompletion({ binding, audit: completionAudit(binding, "reserved") })).kind, "reserved");
    const earlier = new DatabaseSync(databaseFile);
    earlier.prepare("UPDATE work_completions SET binding_json = ?").run(textBeforeFieldNames(binding));
    // Damage is told when its row is read, and does not keep the store from opening.
    earlier.prepare(`
      INSERT INTO work_completions
      SELECT 'damaged', actor_id, hosting_process_instance_id, task_process_instance_id, element_id, activation,
        claim_generation, ?, 'rejected', NULL
      FROM work_completions
    `).run(textBeforeFieldNames(binding).slice(0, -40));
    earlier.exec(`
      INSERT INTO work_completions
      SELECT 'empty', actor_id, hosting_process_instance_id, task_process_instance_id, element_id, activation,
        claim_generation, '', state, result_json
      FROM work_completions WHERE action_id = 'damaged'
    `);
    earlier.exec("PRAGMA user_version = 4");
    earlier.close();
    await assert.rejects(repository.getCompletionAction("complete-1"), WorkRepositoryStoredValueError);

    await new SqliteWorkRepository(databaseFile).close();
    assert.deepEqual(await repository.getCompletionAction("complete-1"), { binding, state: "reserved", result: null });
    await assert.rejects(repository.getCompletionAction("damaged"), WorkRepositoryStoredValueError);
    await assert.rejects(repository.getCompletionAction("empty"), WorkRepositoryStoredValueError);
    const { requests } = await start(committed);
    assert.deepEqual(requests.map(({ stimulus }) => stimulus.submittedValues),
      [binding.structuredCompletion.submittedValues.map(({ key, value }) => ({ name: key, value }))]);
    assert.equal((await repository.getCompletionAction("complete-1"))?.state, "committed");
    assert.deepEqual(await repository.getClaim(task), { claimGeneration: 2, claim: null });
  });
});

async function withPlatform(
  run: (platform: Readonly<{
    databaseFile: string;
    repository: SqliteWorkRepository;
    reported: unknown[];
    /** The instances that an operator released. */
    released: Set<string>;
    claim(): Promise<void>;
    reserve(actionId: string, claimGeneration?: number, elementId?: string, hostingProcessInstanceId?: string): Promise<WorkCompletionBinding>;
    start(engine: Engine, answerWaitMs?: number): Promise<Readonly<{
      requests: Parameters<WorkCompletionServiceOptions["gateway"]["completeWork"]>[0][];
      pending(): number;
    }>>;
    audited(): readonly (readonly [string, string])[];
    /** What the engine answers from now on when it is asked for the task itself, at first that it has none. */
    show(status: TaskReading): void;
    reads(): number;
  }>) => Promise<void>,
): Promise<void> {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-work-recovery-"));
  const databaseFile = join(root, "work.sqlite");
  const repository = new SqliteWorkRepository(databaseFile);
  const audit: WorkAuditEvent[] = [];
  const reported: unknown[] = [];
  const released = new Set<string>();
  let events = 0;
  let reading: TaskReading = "notFound";
  let reads = 0;
  try {
    await repository.recordConfirmedProcessInstance(publication);
    await run({
      databaseFile,
      repository,
      reported,
      released,
      claim: async () => {
        assert.equal((await repository.claimTask(claimInput("claim", "actor\u0000a", 0, "claim"))).kind, "claimed");
      },
      reserve: async (actionId, claimGeneration = 1, elementId = task.taskId.elementId, hostingProcessInstanceId = task.hostingProcessInstanceId) => {
        const binding: WorkCompletionBinding = {
          ...completionBinding(actionId),
          claimGeneration,
          task: { hostingProcessInstanceId, taskId: { ...task.taskId, elementId } },
        };
        if (elementId !== task.taskId.elementId) await claimFor(repository, binding);
        assert.equal((await repository.reserveCompletion({ binding, audit: completionAudit(binding, "reserved") })).kind, "reserved");
        return binding;
      },
      start: async (engine, answerWaitMs = 5_000) => {
        const requests: Parameters<WorkCompletionServiceOptions["gateway"]["completeWork"]>[0][] = [];
        let pending = 0;
        const outbox = new WorkAuditOutboxService(repository, {
          record: async ({ event }) => audit.push(structuredClone(event)),
        });
        const nobody = async (): Promise<never> => assert.fail("recovery asks for no actor, task or form");
        const mutations = new WorkMutationService({
          inPersonsTime: withoutPerson,
          work: { findTask: nobody, findVisibleTask: nobody, readStructuredTask: nobody, readFormOf: nobody },
          details: { findVisibleTaskDetail: nobody },
          actors: { resolveActor: () => assert.fail("recovery resolves no actor") },
          operationsAuthorization: { decide: () => assert.fail("recovery asks for no right") },
          reportFailure: () => undefined,
          isReleased: async (processInstanceId) => released.has(processInstanceId),
          repository,
          gateway: {
            completeWork: async (request) => {
              requests.push(structuredClone(request) as typeof request);
              pending += 1;
              try {
                return await engine(request.stimulus.commandId, requests.length);
              } finally {
                pending -= 1;
              }
            },
            readWorkDetail: async (request) => {
              reads += 1;
              assert.deepEqual(request, {
                locator: publication.locator, hostingProcessInstanceId: task.hostingProcessInstanceId, taskId: task.taskId, inputVariableNames: [],
              });
              if (reading === "throws") throw new Error("no Worker answers");
              return { status: reading };
            },
          },
          outbox,
          auditEvents: {
            create: (seed) => ({ ...structuredClone(seed), eventId: `recovered-${events += 1}`, recordedAt: "2026-12-27T10:00:00.000Z" }),
          },
        });
        await new WorkCompletionReconciliationService({
          repository, mutations, reportFailure: (error) => reported.push(error), answerWaitMs,
        }).reconcileAll();
        return { requests, pending: () => pending };
      },
      audited: () => audit.map(({ actorId, action }) => [actorId, action.outcome] as const),
      show: (status) => { reading = status; },
      reads: () => reads,
    });
  } finally {
    await repository.close();
    await rm(root, { recursive: true, force: true });
  }
}

/** A claim of the binding's own task, which the shared inputs of the repository contract do not name. */
async function claimFor(repository: SqliteWorkRepository, binding: WorkCompletionBinding): Promise<void> {
  const input = claimInput(`claim-${binding.actionId}`, binding.actorId, 0, `claim-${binding.actionId}`);
  const { hostingProcessInstanceId, taskId } = binding.task;
  const own = <Event extends WorkAuditEvent>(event: Event): Event => ({ ...event, hostingProcessInstanceId, taskId });
  assert.equal((await repository.claimTask({
    ...input,
    task: binding.task,
    audit: { claimed: own(input.audit.claimed), idempotent: own(input.audit.idempotent), conflict: own(input.audit.conflict) },
  })).kind, "claimed");
}
