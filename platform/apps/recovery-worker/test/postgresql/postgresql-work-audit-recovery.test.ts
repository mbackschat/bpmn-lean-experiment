import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { after, before, test } from "node:test";
import { fileURLToPath } from "node:url";

import {
  createPostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";
import type {
  PostgresqlRuntime,
  PostgresqlSession,
} from "@bpmn-lean/platform-postgresql-runtime";
import {
  runPostgresqlMigrations,
} from "@bpmn-lean/platform-postgresql-runtime/migrations";
import {
  PostgresqlWorkRecoveryCandidateSource,
  PostgresqlWorkRepository,
  WorkPostgresqlRecoveryFamily,
} from "@bpmn-lean/platform-work";
import type {
  WorkClaimTransitionInput,
  WorkTaskReference,
} from "@bpmn-lean/platform-work";

import {
  ActionHistoryCheck,
  AuditEventFactory,
  PostgresqlAuditRepository,
} from "@bpmn-lean/platform-audit";
import {
  PostgresqlRecoveryLeaseStore,
  RecoveryCandidatePager,
  RecoveryLoop,
} from "@bpmn-lean/platform-recovery-runtime";
import {
  PostgresqlWorkAuditRecoveryStep,
  PostgresqlWorkCompletionRecoveryStep,
} from "@bpmn-lean/platform-work";
import {
  claimInput,
  completionAudit,
  completionBinding,
  publication,
  releaseInput,
  task,
} from "../../../../modules/work/test/support/work-repository-contract.ts";

const { handleActionHistoryCheck, RecoveryWorkerFamily } = await import(new URL("../../dist/family-loops.js", import.meta.url).href) as
  typeof import("../../src/family-loops.ts");

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("PostgreSQL Work audit recovery requires the explicit real-database witness", {
    skip: "BPMN_TEST_POSTGRES_URL is not set",
  });
} else {
  const runtime = createTestRuntime(baseUrl);

  before(async () => {
    await runPostgresqlMigrations({
      connectionString: baseUrl,
      migrationDirectories: [
        fileURLToPath(new URL("../../../../foundation/artifact-store/migrations", import.meta.url)),
        fileURLToPath(new URL("../../../../modules/definitions/migrations", import.meta.url)),
        fileURLToPath(new URL("../../../../modules/operate/migrations", import.meta.url)),
        fileURLToPath(new URL("../../../../modules/work/migrations", import.meta.url)),
        fileURLToPath(new URL("../../../../foundation/audit/migrations", import.meta.url)),
        fileURLToPath(new URL("../../../../foundation/recovery-runtime/migrations", import.meta.url)),
      ],
    });
  });

  after(async () => {
    await runtime.close();
  });

  test("applies a bounded Work audit prefix atomically behind the caller transaction", async () => {
    await resetDatabase(runtime);
    const source = new PostgresqlWorkRepository(runtime);
    const sink = new PostgresqlAuditRepository(runtime);
    await source.recordConfirmedProcessInstance(publication);
    for (let ordinal = 1; ordinal <= 3; ordinal += 1) {
      assert.equal((await source.claimTask(workClaim(ordinal))).kind, "claimed");
    }
    const exactFirst = structuredClone((await source.listUndeliveredAuditEvents())[0]!);
    assert.match(exactFirst.event.eventId, /\u0000/u);
    const mutableFirst = structuredClone(exactFirst);
    await runtime.transaction(async (session) => {
      const acknowledgement = source.applyAuditAcknowledgement(session, mutableFirst);
      (mutableFirst.event as { eventId: string }).eventId = "mutated-after-invocation";
      await acknowledgement;
    });
    await runtime.transaction(async (session) => {
      await source.applyAuditAcknowledgement(session, exactFirst);
    });
    await runtime.query({
      text: "UPDATE bpmn_platform.work_audit_outbox SET delivered = false WHERE ordinal = 1",
    });

    const leaseLost = await new PostgresqlWorkAuditRecoveryStep({ source, sink })
      .prepare(streamKey, 2);
    assert.equal((await auditStatus(runtime)).sinkCount, 0);
    assert.deepEqual(
      (await source.listUndeliveredAuditEvents()).map(({ ordinal }) => ordinal),
      [1, 2, 3],
    );
    void leaseLost;

    let sinkCalls = 0;
    const rollback = await new PostgresqlWorkAuditRecoveryStep({
      source,
      sink: {
        applyAuditRecord: async (session, item) => {
          sinkCalls += 1;
          if (sinkCalls === 2) throw new Error("forced second Work audit failure");
          return await sink.applyAuditRecord(session, item);
        },
      },
    }).prepare(streamKey, 2);
    await assert.rejects(
      runtime.transaction(rollback.apply),
      /forced second Work audit failure/u,
    );
    assert.deepEqual(await auditStatus(runtime), { sinkHead: 0, sinkCount: 0 });
    assert.deepEqual(
      (await source.listUndeliveredAuditEvents()).map(({ ordinal }) => ordinal),
      [1, 2, 3],
    );

    const firstPrefix = await new PostgresqlWorkAuditRecoveryStep({ source, sink })
      .prepare(streamKey, 2);
    await runtime.transaction(firstPrefix.apply);
    assert.deepEqual(await auditStatus(runtime), { sinkHead: 2, sinkCount: 2 });
    assert.deepEqual(
      (await source.listUndeliveredAuditEvents()).map(({ ordinal }) => ordinal),
      [3],
    );
    assert.deepEqual(
      (await new PostgresqlWorkRecoveryCandidateSource(runtime).listCandidateKeys(
        WorkPostgresqlRecoveryFamily.WorkAudit,
        1,
      )).map((key) => new TextDecoder().decode(key)),
      ["stream"],
    );

    const suffix = await new PostgresqlWorkAuditRecoveryStep({ source, sink })
      .prepare(streamKey, 2);
    await runtime.transaction(suffix.apply);
    assert.deepEqual(await auditStatus(runtime), { sinkHead: 3, sinkCount: 3 });
    assert.deepEqual(await source.listUndeliveredAuditEvents(), []);
    assert.deepEqual(
      await new PostgresqlWorkRecoveryCandidateSource(runtime).listCandidateKeys(
        WorkPostgresqlRecoveryFamily.WorkAudit,
        1,
      ),
      [],
    );
    await runtime.query({
      text: `
        UPDATE bpmn_platform.work_audit_outbox
        SET event_json = ' ' || event_json WHERE ordinal = 1
      `,
    });
    await assert.rejects(
      runtime.transaction(async (session) => {
        await source.applyAuditAcknowledgement(session, exactFirst);
      }),
      { name: "WorkRepositoryStoredValueError" },
    );
  });

  test("of two Workers at one daily check only the holder of the lease stores what it found", async () => {
    await resetDatabase(runtime);
    const ask = async (text: string) => (await runtime.query({ text })).rows;
    await ask("DELETE FROM bpmn_platform.action_history_checks");
    await ask("DELETE FROM bpmn_platform.action_history_damage");
    const source = new PostgresqlWorkRepository(runtime);
    await source.recordConfirmedProcessInstance(publication);
    for (let ordinal = 1; ordinal <= 3; ordinal += 1) assert.equal((await source.claimTask(workClaim(ordinal))).kind, "claimed");
    const { apply } = await new PostgresqlWorkAuditRecoveryStep({ source, sink: new PostgresqlAuditRepository(runtime) }).prepare(streamKey, 3);
    await runtime.transaction(apply);
    await ask("CREATE TABLE lost_entry AS SELECT * FROM bpmn_platform.work_audit_outbox WHERE ordinal = 2");
    await ask("DELETE FROM bpmn_platform.work_audit_outbox WHERE ordinal = 2");

    const check = new ActionHistoryCheck(runtime);
    /** A Worker that does `meanwhile` between its reading and its writing. */
    const worker = (name: string, meanwhile: () => Promise<void> = async () => undefined) => new RecoveryLoop(new PostgresqlRecoveryLeaseStore(runtime), {
      family: RecoveryWorkerFamily.ActionsHistoryCheck, workerId: new TextEncoder().encode(name), batchSize: 1, leaseDurationMs: 30_000, itemDeadlineMs: 10_000, retryDelayMs: 1_000,
      concurrency: 1, pollingDelayMs: 100, createLeaseToken: randomUUID, listCandidateKeys: async () => await new RecoveryCandidatePager().singleton(runtime, new TextEncoder().encode("work"), "SELECT 1"), reportFailure: () => undefined,
      handle: async ({ itemKey }, context) => {
        const outcome = await handleActionHistoryCheck(check, itemKey, context);
        await meanwhile();
        return outcome;
      },
    });
    const nothing = { claimed: 0, completed: 0, retried: 0, permanentlyFailed: 0, leaseLost: 0, errors: 0 };
    try {
      const first = worker("first", async () => {
        assert.deepEqual(await worker("second").runOnce(), nothing, "a check that somebody holds is not taken");
        // What the first has read is no longer so, and its lease runs out.
        await ask("INSERT INTO bpmn_platform.work_audit_outbox SELECT * FROM lost_entry");
        await ask(`UPDATE bpmn_platform.recovery_leases SET lease_expires_at = clock_timestamp() - interval '1 second' WHERE family = '${RecoveryWorkerFamily.ActionsHistoryCheck}'`);
        assert.deepEqual(await worker("second").runOnce(), { ...nothing, claimed: 1, completed: 1 });
      });
      assert.deepEqual(await first.runOnce(), { ...nothing, claimed: 1, leaseLost: 1 });
      assert.deepEqual(await ask("SELECT result_entries::integer AS entries, result_damaged::integer AS damaged FROM bpmn_platform.action_history_checks"), [{ entries: 3, damaged: 0 }]);
      assert.deepEqual(await ask("SELECT ordinal FROM bpmn_platform.action_history_damage"), []);
    } finally {
      await ask("DROP TABLE lost_entry");
      await ask("DELETE FROM bpmn_platform.action_history_checks");
    }
  });

  test("the user's request, a second server and the worker give one completion one outcome", async () => {
    await resetDatabase(runtime);
    const work = new PostgresqlWorkRepository(runtime);
    const binding = await reserveCompletion(work, "complete-1");
    assert.equal((await work.beginCompletionSubmission("complete-1", binding)).kind, "acquired");
    const answer = async (): Promise<string> => (await work.recordCompletionOutcome({
      binding, outcome: { kind: "committed" }, audit: completionAudit(binding, "committed"),
    })).kind;
    const recorded: Promise<string>[] = [];
    await agePastGrace(runtime);
    const loop = completionLoop(runtime, async (commandId) => {
      assert.equal((await work.resumeCompletionSubmission("complete-1", binding)).kind, "acquired");
      recorded.push(answer(), answer());
      return { kind: "semantic", commandId, outcome: "committed" };
    });
    assert.deepEqual(await loop.runOnce(), {
      claimed: 1, completed: 1, retried: 0, permanentlyFailed: 0, leaseLost: 0, errors: 0,
    });
    assert.ok((await Promise.all(recorded)).every((kind) => kind === "recorded" || kind === "retained"));
    assert.equal((await work.getCompletionAction("complete-1"))?.state, "committed");
    assert.deepEqual(await work.getClaim(task), { claimGeneration: 2, claim: null });
    assert.deepEqual(await outcomesOf(work), ["claimed", "reserved", "committed"]);
    assert.equal((await loop.runOnce()).claimed, 0);
  });

  test("recovery leaves every submission a minute to the process that began it, however old the action is", async () => {
    await resetDatabase(runtime);
    const work = new PostgresqlWorkRepository(runtime);
    const binding = await reserveCompletion(work, "complete-1");
    const loop = completionLoop(runtime, async () => assert.fail("the submission belongs to another process"));
    assert.equal((await loop.runOnce()).claimed, 0);
    await agePastGrace(runtime);
    assert.equal((await work.beginCompletionSubmission("complete-1", binding)).kind, "acquired");
    assert.equal((await loop.runOnce()).claimed, 0);
    await agePastGrace(runtime);
    assert.equal((await work.resumeCompletionSubmission("complete-1", binding)).kind, "acquired");
    assert.equal((await loop.runOnce()).claimed, 0);
  });

  test("recovery leaves an action alone that its user sent again after the page was read", async () => {
    await resetDatabase(runtime);
    const work = new PostgresqlWorkRepository(runtime);
    const binding = await reserveCompletion(work, "complete-1");
    assert.equal((await work.beginCompletionSubmission("complete-1", binding)).kind, "acquired");
    await work.recordCompletionOutcome({ binding, outcome: { kind: "indeterminate" }, audit: completionAudit(binding, "indeterminate") });
    const loop = completionLoop(runtime, async () => assert.fail("the submission belongs to the user's request"), async () => {
      assert.equal((await work.beginCompletionSubmission("complete-1", binding)).kind, "acquired");
    });
    assert.deepEqual(await loop.runOnce(), {
      claimed: 1, completed: 0, retried: 1, permanentlyFailed: 0, leaseLost: 0, errors: 0,
    });
    assert.equal((await work.getCompletionAction("complete-1"))?.state, "submitting");
    assert.deepEqual(await outcomesOf(work), ["claimed", "reserved", "indeterminate"]);
  });

  test("while the worker's request is on its way nobody else gets the claim, and its commit ends the right one", async () => {
    await resetDatabase(runtime);
    const work = new PostgresqlWorkRepository(runtime);
    await reserveCompletion(work, "complete-1");
    await agePastGrace(runtime);
    const loop = completionLoop(runtime, async (commandId) => {
      assert.deepEqual(await work.releaseTask(releaseInput("release", "actor\u0000a", 1, "release")), { kind: "completionUnderway" });
      assert.deepEqual(await work.claimTask(claimInput("claim-b", "actor-b", 1, "claim-b")), { kind: "conflict" });
      return { kind: "semantic", commandId, outcome: "committed" };
    });
    assert.equal((await loop.runOnce()).completed, 1);
    assert.equal((await work.getCompletionAction("complete-1"))?.state, "committed");
    assert.deepEqual(await work.getClaim(task), { claimGeneration: 2, claim: null });
    assert.deepEqual(await outcomesOf(work), ["claimed", "reserved", "conflict", "conflict", "committed"]);
  });

  test("a worker that lost its lease while the engine answered writes nothing", async () => {
    await resetDatabase(runtime);
    const work = new PostgresqlWorkRepository(runtime);
    await reserveCompletion(work, "complete-1");
    await agePastGrace(runtime);
    const loop = completionLoop(runtime, async (commandId) => {
      await runtime.query({
        text: "UPDATE bpmn_platform.recovery_leases SET lease_token = gen_random_uuid() WHERE family = $1",
        values: [WorkPostgresqlRecoveryFamily.WorkCompletion],
      });
      return { kind: "semantic", commandId, outcome: "committed" };
    });
    assert.deepEqual(await loop.runOnce(), {
      claimed: 1, completed: 0, retried: 0, permanentlyFailed: 0, leaseLost: 1, errors: 0,
    });
    assert.equal((await work.getCompletionAction("complete-1"))?.state, "submitting");
    assert.equal((await work.getClaim(task)).claim?.generation, 1);
    assert.deepEqual(await outcomesOf(work), ["claimed", "reserved"]);
  });

  test("a completion of an instance nobody knows waits for its next turn and keeps its claim", async () => {
    await resetDatabase(runtime);
    const work = new PostgresqlWorkRepository(runtime);
    await reserveCompletion(work, "complete-1");
    await agePastGrace(runtime);
    let asked = 0;
    const loop = completionLoop(runtime, async (commandId) => {
      asked += 1;
      return { kind: "processUnknown", commandId, processInstanceId: task.hostingProcessInstanceId };
    });
    assert.equal((await loop.runOnce()).retried, 1);
    assert.equal((await loop.runOnce()).claimed, 0);
    assert.equal(asked, 1);
    assert.equal((await work.getCompletionAction("complete-1"))?.state, "indeterminate");
    assert.equal((await work.getClaim(task)).claim?.generation, 1);
    assert.deepEqual(await outcomesOf(work), ["claimed", "reserved", "indeterminate"]);
  });
}

/** Lets the minute pass that a submission's own process has for itself. */
async function agePastGrace(runtime: PostgresqlRuntime): Promise<void> {
  await runtime.query({
    text: "UPDATE bpmn_platform.work_completions SET submission_started_at = submission_started_at - interval '61 seconds'",
  });
}

type CompletionGateway = ConstructorParameters<typeof PostgresqlWorkCompletionRecoveryStep>[0]["gateway"];
type CompletionAnswer = Awaited<ReturnType<CompletionGateway["completeWork"]>>;

/** One worker's loop over the Work completion family, with the leases and the fence of the running worker. */
function completionLoop(
  runtime: PostgresqlRuntime,
  engine: (commandId: string) => Promise<CompletionAnswer>,
  pageRead: () => Promise<void> = async () => undefined,
): RecoveryLoop {
  const candidates = new PostgresqlWorkRecoveryCandidateSource(runtime);
  const step = new PostgresqlWorkCompletionRecoveryStep({
    runtime,
    gateway: {
      completeWork: async ({ stimulus }) => await engine(stimulus.commandId),
      readWorkDetail: async () => ({ status: "notFound" }),
    },
    auditEvents: new AuditEventFactory({ generateId: randomUUID, now: () => new Date() }),
  });
  return new RecoveryLoop(new PostgresqlRecoveryLeaseStore(runtime), {
    family: WorkPostgresqlRecoveryFamily.WorkCompletion,
    workerId: new TextEncoder().encode("completion-worker"),
    batchSize: 10,
    leaseDurationMs: 30_000,
    itemDeadlineMs: 10_000,
    retryDelayMs: 60_000,
    concurrency: 2,
    pollingDelayMs: 100,
    createLeaseToken: randomUUID,
    listCandidateKeys: async () => {
      const page = await candidates.listCandidateKeys(WorkPostgresqlRecoveryFamily.WorkCompletion, 10);
      await pageRead();
      return page;
    },
    handle: step.handle.bind(step),
    reportFailure: () => undefined,
  });
}

async function reserveCompletion(work: PostgresqlWorkRepository, actionId: string) {
  await work.recordConfirmedProcessInstance(publication);
  assert.equal((await work.claimTask(claimInput("claim", "actor\u0000a", 0, "claim"))).kind, "claimed");
  const binding = completionBinding(actionId);
  assert.equal((await work.reserveCompletion({ binding, audit: completionAudit(binding, "reserved") })).kind, "reserved");
  return binding;
}

async function outcomesOf(work: PostgresqlWorkRepository): Promise<readonly string[]> {
  return (await work.listUndeliveredAuditEvents()).map(({ event }) => event.action.outcome);
}

const streamKey = new TextEncoder().encode("stream");

function workClaim(ordinal: number): WorkClaimTransitionInput {
  const base = claimInput(
    `work-action-${ordinal}`,
    `work-actor-${ordinal}`,
    0,
    `work-event\u0000${ordinal}`,
  );
  const exactTask: WorkTaskReference = {
    hostingProcessInstanceId: task.hostingProcessInstanceId,
    taskId: {
      processInstanceId: `work-task-${ordinal}`,
      elementId: `Review-${ordinal}`,
      activation: 1,
    },
  };
  const retarget = <Event extends typeof base.audit.claimed>(event: Event): Event => ({
    ...event,
    taskId: exactTask.taskId,
  });
  return {
    ...base,
    task: exactTask,
    audit: {
      claimed: retarget(base.audit.claimed),
      idempotent: retarget(base.audit.idempotent),
      conflict: retarget(base.audit.conflict),
    },
  };
}

function createTestRuntime(connectionString: string): PostgresqlRuntime {
  return createPostgresqlRuntime({
    connectionString,
    applicationName: "work-audit-recovery-test",
    maxConnections: 4,
    connectionTimeoutMs: 2_000,
    idleTimeoutMs: 2_000,
    queryTimeoutMs: 4_000,
    statementTimeoutMs: 4_000,
    lockTimeoutMs: 2_000,
    idleInTransactionSessionTimeoutMs: 4_000,
  });
}

async function auditStatus(
  session: PostgresqlSession,
): Promise<Readonly<{ sinkHead: number; sinkCount: number }>> {
  const result = await session.query({
    text: `
      SELECT head::text AS sink_head,
        (SELECT COUNT(*) FROM bpmn_platform.audit_work_events)::text AS sink_count
      FROM bpmn_platform.audit_work_sink_head WHERE singleton = true
    `,
  });
  return {
    sinkHead: Number(result.rows[0]?.sink_head),
    sinkCount: Number(result.rows[0]?.sink_count),
  };
}

async function resetDatabase(runtime: PostgresqlRuntime): Promise<void> {
  await runtime.query({
    text: `
      TRUNCATE
        bpmn_platform.recovery_leases,
        bpmn_platform.audit_work_events,
        bpmn_platform.work_open_tasks,
        bpmn_platform.work_instance_readings,
        bpmn_platform.work_audit_outbox,
        bpmn_platform.work_completions,
        bpmn_platform.work_actions,
        bpmn_platform.work_claims,
        bpmn_platform.work_processes
    `,
  });
  await runtime.query({
    text: `
      UPDATE bpmn_platform.audit_work_sink_head SET head = 0 WHERE singleton = true;
      UPDATE bpmn_platform.work_audit_source_head SET head = 0 WHERE singleton = true;
      UPDATE bpmn_platform.work_snapshot_control SET population_head = 0 WHERE singleton = true
    `,
  });
}
