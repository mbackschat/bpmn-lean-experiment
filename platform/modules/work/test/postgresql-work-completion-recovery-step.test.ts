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

test("an action nobody can decide stays undecided with its claim, however often it is asked for", async () => {
  await withStep(async ({ repository, handle, outcomes }) => {
    for (let attempt = 1; attempt <= 3; attempt += 1) {
      const { kind, cause } = await handle(unknown);
      assert.deepEqual([kind, cause], [RecoveryHandlerOutcomeKind.Undecided, null]);
    }
    assert.equal((await repository.getCompletionAction("complete-1"))?.state, "indeterminate");
    assert.deepEqual((await repository.getClaim(task)).claim, { actorId: "actor\u0000a", generation: 1 });
    assert.deepEqual(await outcomes(), ["claimed", "reserved", "indeterminate"]);
  });
});

test("a refusal after a lost answer stays undecided unless the task is still open", async () => {
  await withStep(async ({ repository, handle }) => {
    const refused = async (commandId: string): Promise<EngineAnswer> => ({ kind: "semantic", commandId, outcome: "rejected" });
    const lost = new Error("response lost");
    assert.equal((await handle(async () => { throw lost; })).cause?.error, lost);
    assert.equal((await handle(refused)).kind, RecoveryHandlerOutcomeKind.Undecided);
    assert.equal((await repository.getCompletionAction("complete-1"))?.state, "indeterminate");
    assert.equal((await handle(refused, { read: async () => ({ status: "found" }) })).kind, RecoveryHandlerOutcomeKind.Complete);
    assert.equal((await repository.getCompletionAction("complete-1"))?.state, "rejected");
  });
});

test("an engine that refuses and is then silent about the task leaves the action undecided within the attempt", async (context) => {
  await withStep(async ({ repository, handle }) => {
    await handle(async () => { throw new Error("response lost"); });
    context.mock.timers.enable({ apis: ["setTimeout", "Date"], now: 0 });
    const outcome = await handle(async (commandId) => ({ kind: "semantic", commandId, outcome: "rejected" }), {
      deadlineMs: 200,
      read: () => {
        setImmediate(() => context.mock.timers.tick(150));
        return new Promise(() => undefined);
      },
    });
    assert.equal(outcome.kind, RecoveryHandlerOutcomeKind.Undecided);
    assert.match(String(outcome.cause?.error), /did not answer/u);
    assert.equal((await repository.getCompletionAction("complete-1"))?.state, "indeterminate");
  });
});

test("a silent engine counts as a lost answer before the attempt itself runs out", async (context) => {
  await withStep(async ({ repository, handle }) => {
    context.mock.timers.enable({ apis: ["setTimeout", "Date"], now: 0 });
    const outcome = await handle(() => {
      setImmediate(() => context.mock.timers.tick(150));
      return new Promise(() => undefined);
    }, { deadlineMs: 200 });
    assert.equal(outcome.kind, RecoveryHandlerOutcomeKind.Undecided);
    assert.match(String(outcome.cause?.error), /did not answer/u);
    assert.equal(Date.now(), 150);
    assert.equal((await repository.getCompletionAction("complete-1"))?.state, "indeterminate");
  });
});

test("the engine is told to send nothing once the attempt stops waiting, or once the action passes to somebody else", async (context) => {
  await withStep(async ({ handle }) => {
    context.mock.timers.enable({ apis: ["setTimeout", "Date"], now: 0 });
    const told: number[] = [];
    const engine = async (commandId: string, sendBeforeEpochMs: number): Promise<EngineAnswer> => {
      told.push(sendBeforeEpochMs);
      return unknown(commandId);
    };
    await handle(engine, { deadlineMs: 200 });
    await handle(engine, { deadlineMs: 600_000 });
    assert.deepEqual(told, [150, 60_000]);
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
    assert.ok(outcome.cause?.error instanceof Error);
    assert.equal(outcome.failureCode, "work-completion-integrity");
    assert.deepEqual(JSON.parse(new TextDecoder().decode(outcome.failureEvidence)),
      ["WorkCompletionIntegrityError", "completion action has no exact hosting registration"]);
  });
});

type Handle = (
  engine: (commandId: string, sendBeforeEpochMs: number) => Promise<EngineAnswer>,
  options?: Readonly<{ deadlineMs?: number; registered?: boolean; read?: Gateway["readWorkDetail"] }>,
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
      handle: (engine, { deadlineMs = 5_000, registered = true, read = async () => ({ status: "notFound" as const }) } = {}) => {
        const step = new PostgresqlWorkCompletionRecoveryStep({
          runtime: { query: () => assert.fail("unused"), transaction: () => assert.fail("unfenced") } as unknown as RecoveryDatabase,
          gateway: { completeWork: ({ stimulus }, sendBeforeEpochMs) => engine(stimulus.commandId, sendBeforeEpochMs), readWorkDetail: read },
          auditEvents: {
            create: (seed) => ({ ...structuredClone(seed), eventId: `recovered-${events += 1}`, recordedAt: "2026-12-27T10:00:00.000Z" }),
          },
          repository: (database) => ({
            getCompletionAction: (actionId) => repository.getCompletionAction(actionId),
            getProcessRegistration: async (id) => registered ? repository.getProcessRegistration(id) : null,
            beginCompletionSubmission: (...of) => database.transaction(() => repository.beginCompletionSubmission(...of)),
            resumeCompletionSubmission: (...of) => database.transaction(() => repository.resumeCompletionSubmission(...of)),
            recordCompletionOutcome: (input) => database.transaction(() => repository.recordCompletionOutcome(input)),
          }),
        });
        return step.handle({ itemKey: new TextEncoder().encode("complete-1") }, {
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
