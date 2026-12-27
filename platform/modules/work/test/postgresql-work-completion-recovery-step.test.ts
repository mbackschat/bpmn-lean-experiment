import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import { LeaseMutationResult, RecoveryHandlerOutcomeKind } from "@bpmn-lean/platform-recovery-runtime";
import type { RecoveryDatabase } from "@bpmn-lean/platform-recovery-runtime";
import {
  PostgresqlWorkCompletionRecoveryStep,
  SqliteWorkRepository,
} from "@bpmn-lean/platform-work";
import type { WorkCompletionServiceOptions } from "@bpmn-lean/platform-work";

import { claimInput, completionAudit, completionBinding, publication, task } from "./support/work-repository-contract.ts";

type Gateway = WorkCompletionServiceOptions["gateway"];
type EngineAnswer = Awaited<ReturnType<Gateway["completeWork"]>>;

const committed = async (commandId: string): Promise<EngineAnswer> => ({ kind: "semantic", commandId, outcome: "committed" });
const unknown = async (commandId: string): Promise<EngineAnswer> =>
  ({ kind: "processUnknown", commandId, processInstanceId: task.hostingProcessInstanceId });

test("a decided action ends its lease, and its outcome stands beside the user's own request", async () => {
  await withStep(async ({ repository, handle, outcomes }) => {
    const binding = completionBinding("complete-1");
    const outcome = await handle(async (commandId) => {
      // The user's request on another server gets the answer first.
      await repository.recordCompletionOutcome({ binding, outcome: { kind: "committed" }, audit: completionAudit(binding, "committed") });
      return committed(commandId);
    });
    assert.equal(outcome.kind, RecoveryHandlerOutcomeKind.Complete);
    assert.equal((await repository.getCompletionAction("complete-1"))?.state, "committed");
    assert.deepEqual(await repository.getClaim(task), { claimGeneration: 2, claim: null });
    assert.deepEqual(await outcomes(), ["claimed", "reserved", "committed"]);

    const again = await handle(async () => assert.fail("a final action is not sent"));
    assert.equal(again.kind, RecoveryHandlerOutcomeKind.Complete);
  });
});

test("an action nobody can decide waits longer after every attempt", async () => {
  await withStep(async ({ repository, handle, outcomes }) => {
    const delays: (number | undefined)[] = [];
    for (const attempt of [1, 2, 3, 40]) {
      const outcome = await handle(unknown, { attempt });
      assert.equal(outcome.kind, RecoveryHandlerOutcomeKind.Retry);
      delays.push(outcome.kind === RecoveryHandlerOutcomeKind.Retry ? outcome.retryDelayMs : undefined);
    }
    assert.deepEqual(delays, [1_000, 2_000, 4_000, 900_000]);
    assert.equal((await repository.getCompletionAction("complete-1"))?.state, "indeterminate");
    assert.deepEqual((await repository.getClaim(task)).claim, { actorId: "actor\u0000a", generation: 1 });
    assert.deepEqual(await outcomes(), ["claimed", "reserved", "indeterminate"]);
  });
});

test("a silent engine counts as a lost answer before the attempt itself runs out", async () => {
  await withStep(async ({ repository, handle }) => {
    const started = Date.now();
    const outcome = await handle(() => new Promise(() => undefined), { deadlineMs: 200 });
    assert.equal(outcome.kind, RecoveryHandlerOutcomeKind.Retry);
    assert.ok(Date.now() - started < 200);
    assert.equal((await repository.getCompletionAction("complete-1"))?.state, "indeterminate");
  });
});

test("an attempt that lost its lease writes nothing more", async () => {
  await withStep(async ({ repository, handle, lose }) => {
    const outcome = await handle(async (commandId) => {
      lose();
      return committed(commandId);
    });
    assert.equal(outcome.kind, RecoveryHandlerOutcomeKind.Complete);
    assert.equal((await repository.getCompletionAction("complete-1"))?.state, "submitting");
    let sent = 0;
    await handle(async (commandId) => {
      sent += 1;
      return committed(commandId);
    });
    assert.equal(sent, 0);
  });
});

test("an action whose hosting registration is gone fails for good with its reason", async () => {
  await withStep(async ({ handle }) => {
    const outcome = await handle(async () => assert.fail("nobody knows the address"), { registered: false });
    assert.equal(outcome.kind, RecoveryHandlerOutcomeKind.Fail);
    if (outcome.kind !== RecoveryHandlerOutcomeKind.Fail) return;
    assert.equal(outcome.failureCode, "work-completion-integrity");
    assert.deepEqual(JSON.parse(new TextDecoder().decode(outcome.failureEvidence)),
      ["WorkCompletionIntegrityError", "completion action has no exact hosting registration"]);
  });
});

type Handle = (
  engine: (commandId: string) => Promise<EngineAnswer>,
  options?: Readonly<{ attempt?: number; deadlineMs?: number; registered?: boolean }>,
) => ReturnType<PostgresqlWorkCompletionRecoveryStep["handle"]>;

/** Runs over one reserved action. The SQLite transitions stand in for the PostgreSQL ones, each behind the step's fence. */
async function withStep(run: (harness: Readonly<{
  repository: SqliteWorkRepository;
  handle: Handle;
  lose(): void;
  outcomes(): Promise<string[]>;
}>) => Promise<void>): Promise<void> {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-work-recovery-step-"));
  const repository = new SqliteWorkRepository(join(root, "work.sqlite"));
  let owned = true;
  let events = 0;
  try {
    await repository.recordConfirmedProcessInstance(publication);
    await repository.claimTask(claimInput("claim", "actor\u0000a", 0, "claim"));
    const binding = completionBinding("complete-1");
    await repository.reserveCompletion({ binding, audit: completionAudit(binding, "reserved") });
    await run({
      repository,
      lose: () => { owned = false; },
      outcomes: async () => (await repository.listUndeliveredAuditEvents()).map(({ event }) => event.action.outcome),
      handle: (engine, { attempt = 1, deadlineMs = 5_000, registered = true } = {}) => {
        const step = new PostgresqlWorkCompletionRecoveryStep({
          runtime: { query: () => assert.fail("unused"), transaction: () => assert.fail("unfenced") } as unknown as RecoveryDatabase,
          gateway: { completeWork: ({ stimulus }) => engine(stimulus.commandId) },
          auditEvents: {
            create: (seed) => ({ ...structuredClone(seed), eventId: `recovered-${events += 1}`, recordedAt: "2026-12-27T10:00:00.000Z" }),
          },
          retryDelayMs: 1_000,
          repository: (database) => ({
            getCompletionAction: (actionId) => repository.getCompletionAction(actionId),
            getClaim: (of) => repository.getClaim(of),
            getProcessRegistration: async (id) => registered ? repository.getProcessRegistration(id) : null,
            beginCompletionSubmission: (...of) => database.transaction(() => repository.beginCompletionSubmission(...of)),
            resumeCompletionSubmission: (...of) => database.transaction(() => repository.resumeCompletionSubmission(...of)),
            recordCompletionOutcome: (input) => database.transaction(() => repository.recordCompletionOutcome(input)),
          }),
        });
        return step.handle({ itemKey: new TextEncoder().encode("complete-1"), attempt }, {
          deadlineEpochMs: Date.now() + deadlineMs,
          applyWhileOwned: async (apply) => {
            if (!owned) return LeaseMutationResult.LeaseLost;
            await apply({ query: () => assert.fail("unused") } as never);
            return LeaseMutationResult.Applied;
          },
        });
      },
    });
  } finally {
    await repository.close();
    await rm(root, { recursive: true, force: true });
  }
}
