import assert from "node:assert/strict";
import { after, before, test } from "node:test";
import { fileURLToPath } from "node:url";

import { DamagedEntryKind, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import {
  createPostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";
import type {
  PostgresqlQuery,
  PostgresqlQueryResult,
  PostgresqlRow,
  PostgresqlRuntime,
  PostgresqlSession,
} from "@bpmn-lean/platform-postgresql-runtime";
import {
  runPostgresqlMigrations,
} from "@bpmn-lean/platform-postgresql-runtime/migrations";
import {
  PostgresqlWorkRepository,
  WorkRepositoryStoredValueError,
} from "@bpmn-lean/platform-work";
import type {
  WorkClaimTransitionInput,
  WorkTaskReference,
} from "@bpmn-lean/platform-work";

import { emptyWork } from "../support/stored-open-tasks.ts";
import {
  claimInput,
  completionAudit,
  completionBinding,
  publication,
  releaseInput,
  registerWorkRepositoryContract,
  task,
} from "../support/work-repository-contract.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("PostgreSQL Work repository requires the explicit real-database witness", {
    skip: "BPMN_TEST_POSTGRES_URL is not set",
  });
} else {
  const runtime = createTestRuntime(baseUrl, "work-contract", 24);

  before(async () => {
    await runPostgresqlMigrations({
      connectionString: baseUrl,
      migrationDirectories: [
        fileURLToPath(new URL("../../../../foundation/artifact-store/migrations", import.meta.url)),
        fileURLToPath(new URL("../../../definitions/migrations", import.meta.url)),
        fileURLToPath(new URL("../../../operate/migrations", import.meta.url)),
        fileURLToPath(new URL("../../migrations", import.meta.url)),
        fileURLToPath(new URL("../../../../foundation/audit/migrations", import.meta.url)),
        fileURLToPath(new URL("../../../../foundation/recovery-runtime/migrations", import.meta.url)),
      ],
    });
  });

  after(async () => {
    await runtime.close();
  });

  registerWorkRepositoryContract("PostgreSQL Work repository", async () => {
    await runtime.query({ text: emptyWork });
    return {
      first: new PostgresqlWorkRepository(runtime),
      second: new PostgresqlWorkRepository(runtime),
      ask: async (text) => (await runtime.query({ text })).rows,
      dispose: async () => undefined,
    };
  });

  test("rolled-back Work action consumes no audit ordinal and no state", async () => {
    await runtime.query({ text: emptyWork });
    const repository = new PostgresqlWorkRepository(runtime);
    await repository.recordConfirmedProcessInstance(publication);
    await runtime.query({
      text: `
        CREATE OR REPLACE FUNCTION bpmn_platform.reject_work_outbox_insert()
        RETURNS trigger LANGUAGE plpgsql AS $$
        BEGIN
          RAISE EXCEPTION 'injected Work outbox failure';
        END
        $$
      `,
    });
    await runtime.query({
      text: `
        CREATE TRIGGER reject_work_outbox_insert
        BEFORE INSERT ON bpmn_platform.work_audit_outbox
        FOR EACH ROW EXECUTE FUNCTION bpmn_platform.reject_work_outbox_insert()
      `,
    });
    try {
      await assert.rejects(
        repository.claimTask(claimInput("rollback-action", "rollback-actor", 0, "rollback")),
        /injected Work outbox failure/u,
      );
    } finally {
      await runtime.query({
        text: "DROP TRIGGER reject_work_outbox_insert ON bpmn_platform.work_audit_outbox",
      });
    }
    assert.deepEqual(await repository.getClaim(task), { claimGeneration: 0, claim: null });
    assert.equal(await repository.getClaimReleaseAction("rollback-action"), null);
    assert.deepEqual(await repository.listUndeliveredAuditEvents(), []);
    assert.equal(await readAuditSourceHead(runtime), 0);
    assert.equal(
      (await repository.claimTask(claimInput("after-rollback", "actor", 0, "after"))).kind,
      "claimed",
    );
    assert.deepEqual(
      (await repository.listUndeliveredAuditEvents()).map(({ ordinal }) => ordinal),
      [1],
    );
    assert.equal(await readAuditSourceHead(runtime), 1);
  });

  test("duplicate and rolled-back registrations consume no population ordinal", async () => {
    await runtime.query({ text: emptyWork });
    const repository = new PostgresqlWorkRepository(runtime);
    await repository.recordConfirmedProcessInstance(publication);
    await repository.recordConfirmedProcessInstance(structuredClone(publication));
    assert.deepEqual(await populationState(runtime), { head: 1, ordinals: [1] });

    await assert.rejects(
      runtime.transaction(async (session) => {
        await repository.recordConfirmedProcessInstance(
          session,
          withProcessInstanceId("rolled-back"),
        );
        throw new Error("forced outer rollback");
      }),
      /forced outer rollback/u,
    );
    assert.deepEqual(await populationState(runtime), { head: 1, ordinals: [1] });

    await repository.recordConfirmedProcessInstance(withProcessInstanceId("after-rollback"));
    assert.deepEqual(await populationState(runtime), { head: 2, ordinals: [1, 2] });
  });

  test("concurrent distinct registrations allocate one gap-free population", async () => {
    await runtime.query({ text: emptyWork });
    const publications = Array.from({ length: 12 }, (_, index) =>
      withProcessInstanceId(`population-${index}`));
    await Promise.all(publications.map(async (item) =>
      await new PostgresqlWorkRepository(runtime).recordConfirmedProcessInstance(item)));
    assert.deepEqual(
      await populationState(runtime),
      { head: publications.length, ordinals: publications.map((_, index) => index + 1) },
    );
  });

  test("concurrent committed actions append one exact audit prefix", async () => {
    await runtime.query({ text: emptyWork });
    const repository = new PostgresqlWorkRepository(runtime);
    await repository.recordConfirmedProcessInstance(publication);
    const inputs = Array.from({ length: 12 }, (_, index) =>
      claimForTask(index));
    const results = await Promise.all(
      inputs.map(async (input) =>
        await new PostgresqlWorkRepository(runtime).claimTask(input)),
    );
    assert.ok(results.every(({ kind }) => kind === "claimed"));
    assert.deepEqual(
      (await repository.listUndeliveredAuditEvents()).map(({ ordinal }) => ordinal),
      Array.from({ length: inputs.length }, (_, index) => index + 1),
    );
    assert.equal(await readAuditSourceHead(runtime), inputs.length);
  });

  test("concurrent exact action retries classify from the retained winner", async () => {
    await runtime.query({ text: emptyWork });
    const claimRuntime = missingReadBarrier(runtime, "work_actions");
    const first = new PostgresqlWorkRepository(claimRuntime);
    const second = new PostgresqlWorkRepository(claimRuntime);
    await first.recordConfirmedProcessInstance(publication);
    const claim = claimInput("exact-claim", "actor", 0, "exact-claim");
    assert.deepEqual(
      (await Promise.all([first.claimTask(claim), second.claimTask(claim)]))
        .map(({ kind }) => kind).sort(),
      ["claimed", "idempotent"],
    );
    const release = releaseInput("exact-release", "actor", 1, "exact-release");
    const releaseRuntime = missingReadBarrier(runtime, "work_actions");
    assert.deepEqual(
      (await Promise.all([
        new PostgresqlWorkRepository(releaseRuntime).releaseTask(release),
        new PostgresqlWorkRepository(releaseRuntime).releaseTask(release),
      ]))
        .map(({ kind }) => kind).sort(),
      ["idempotent", "released"],
    );

    await runtime.query({ text: emptyWork });
    await first.recordConfirmedProcessInstance(publication);
    await first.claimTask(claimInput("completion-claim", "actor\u0000a", 0, "completion-claim"));
    const binding = completionBinding("exact-completion");
    const reservation = {
      binding,
      audit: completionAudit(binding, "reserved"),
    };
    const completionRuntime = missingReadBarrier(runtime, "work_completions");
    assert.deepEqual(
      (await Promise.all([
        new PostgresqlWorkRepository(completionRuntime).reserveCompletion(reservation),
        new PostgresqlWorkRepository(completionRuntime).reserveCompletion(reservation),
      ])).map(({ kind }) => kind).sort(),
      ["reserved", "retained"],
    );
  });

  test("two repeats of one release that both find no entry yet record it once", { timeout: 20_000 }, async () => {
    await runtime.query({ text: emptyWork });
    const repository = new PostgresqlWorkRepository(runtime);
    await repository.recordConfirmedProcessInstance(publication);
    assert.equal((await repository.claimTask(claimInput("claim", "actor", 0, "claim"))).kind, "claimed");
    const release = releaseInput("release", "actor", 1, "release");
    assert.equal((await repository.releaseTask(release)).kind, "released");
    // Repeats of a claim that was taken wait for each other at the claim's row. Those of a release hold no row until they record it.
    const meeting = missingReadBarrier(runtime, "work_audit_outbox");
    assert.deepEqual(
      (await Promise.all([
        new PostgresqlWorkRepository(meeting).releaseTask(release),
        new PostgresqlWorkRepository(meeting).releaseTask(release),
      ])).map(({ kind }) => kind),
      ["idempotent", "idempotent"],
    );
    assert.deepEqual(
      (await repository.listUndeliveredAuditEvents()).map(({ ordinal, event }) => [ordinal, event.action.outcome]),
      [[1, "claimed"], [2, "released"], [3, "idempotent"]],
    );
    assert.equal(await readAuditSourceHead(runtime), 3);
  });

  test("identical claims that meet on the claim and its action do not deadlock", { timeout: 20_000 }, async () => {
    await runtime.query({ text: emptyWork });
    const repository = new PostgresqlWorkRepository(runtime);
    await repository.recordConfirmedProcessInstance(publication);
    const claim = claimInput("claim", "actor", 0, "claim");
    const [lateLooked, committed, lateHoldsClaim, retryFound] =
      Array.from({ length: 4 }, () => Promise.withResolvers<void>()) as [Gate, Gate, Gate, Gate];
    // `late` looks for the action before it exists and then takes the claim; only then does `retry` find the action.
    const late = new PostgresqlWorkRepository(pausingAfterRead(runtime, {
      work_actions: async () => { lateLooked.resolve(); await committed.promise; },
      work_claims: async () => { lateHoldsClaim.resolve(); await retryFound.promise; },
    })).claimTask(claim);
    await lateLooked.promise;
    assert.equal((await repository.claimTask(claim)).kind, "claimed");
    committed.resolve();
    await lateHoldsClaim.promise;
    const retry = new PostgresqlWorkRepository(pausingAfterRead(runtime, {
      work_actions: async () => { retryFound.resolve(); },
    })).claimTask(claim);
    assert.deepEqual((await Promise.all([late, retry])).map(({ kind }) => kind), ["idempotent", "idempotent"]);
    assert.deepEqual(await repository.getClaim(task), { claimGeneration: 1, claim: { actorId: "actor", generation: 1 } });
  });

  test("a task is freed at the very moment of another step on it, and the one that comes first decides", { timeout: 60_000 }, async () => {
    type Step = (repository: PostgresqlWorkRepository) => Promise<Readonly<{ kind: string }>>;
    const repository = new PostgresqlWorkRepository(runtime);
    const binding = completionBinding("complete");
    const held = { actorId: "actor\u0000a", generation: 1 };
    const free: Step = async (on) => await on.releaseTask(releaseInput("free", "olga", 1, "free", held.actorId));
    const claimBy = (actorId: string): Step => async (on) => await on.claimTask(claimInput("claim-next", actorId, 2, "claim-next"));
    const reserve: Step = async (on) => await on.reserveCompletion({ binding, audit: completionAudit(binding, "reserved") });
    const send: Step = async (on) => await on.beginCompletionSubmission(binding.actionId, binding);
    const giveBack: Step = async (on) => await on.releaseTask(releaseInput("give-back", held.actorId, 1, "give-back"));
    /** `first` has the task's lock in its open transaction while `second` waits for it in another. */
    const meeting = async (first: Step, second: Step): Promise<readonly string[]> => {
      const [hasLock, goesOn] = [Promise.withResolvers<void>(), Promise.withResolvers<void>()];
      const one = first(new PostgresqlWorkRepository(pausingAfterRead(runtime, {
        work_claims: async () => { hasLock.resolve(); await goesOn.promise; },
      })));
      await Promise.race([hasLock.promise, one]);
      const other = second(repository);
      try {
        await someoneWaitsForALock(runtime);
      } finally {
        goesOn.resolve();
      }
      return (await Promise.all([one, other])).map(({ kind }) => kind);
    };
    for (const [before, first, second, kinds, claim] of [
      [[], free, claimBy("actor-b"), ["released", "claimed"], { actorId: "actor-b", generation: 3 }],
      [[], claimBy("actor-b"), free, ["conflict", "released"], null],
      // The holder gives the task back and claims it again: the operator was shown the earlier claim.
      [[giveBack], free, claimBy(held.actorId), ["notFound", "claimed"], { ...held, generation: 3 }],
      [[giveBack], claimBy(held.actorId), free, ["claimed", "conflict"], { ...held, generation: 3 }],
      [[], free, reserve, ["released", "notFound"], null],
      [[], reserve, free, ["reserved", "released"], null],
      [[reserve], free, send, ["released", "claimLost"], null],
      [[reserve], send, free, ["acquired", "completionUnderway"], held],
    ] as const) {
      await runtime.query({ text: emptyWork });
      await repository.recordConfirmedProcessInstance(publication);
      await repository.claimTask(claimInput("claim", held.actorId, 0, "claim"));
      for (const step of before) await step(repository);
      assert.deepEqual(await meeting(first, second), kinds);
      assert.deepEqual((await repository.getClaim(task)).claim, claim, kinds.join(" "));
    }
  });

  test("a submission racing a release, and final outcomes racing each other, have one winner", async () => {
    const repositories = [new PostgresqlWorkRepository(runtime), new PostgresqlWorkRepository(runtime)] as const;
    const reserved = async (actionId: string) => {
      await runtime.query({ text: emptyWork });
      await repositories[0].recordConfirmedProcessInstance(publication);
      await repositories[0].claimTask(claimInput("claim", "actor\u0000a", 0, "claim"));
      const binding = completionBinding(actionId);
      await repositories[0].reserveCompletion({ binding, audit: completionAudit(binding, "reserved") });
      return binding;
    };
    for (let round = 0; round < 5; round += 1) {
      const binding = await reserved("racing-a-release");
      const [submission, release] = await Promise.all([
        repositories[0].beginCompletionSubmission(binding.actionId, binding),
        repositories[1].releaseTask(releaseInput("release", "actor\u0000a", 1, "release")),
      ]);
      assert.ok(["acquired completionUnderway", "claimLost released"].includes(`${submission.kind} ${release.kind}`), `${submission.kind} ${release.kind}`);
    }
    for (const other of ["indeterminate", "rejected"] as const) {
      for (let round = 0; round < 5; round += 1) {
        const binding = await reserved("racing-outcomes");
        await repositories[0].beginCompletionSubmission(binding.actionId, binding);
        await repositories[1].resumeCompletionSubmission(binding.actionId, binding);
        const [commit] = await Promise.all([
          repositories[0].recordCompletionOutcome({
            binding, outcome: { kind: "committed" }, audit: completionAudit(binding, "committed"),
          }),
          repositories[1].recordCompletionOutcome({
            binding,
            outcome: other === "rejected" ? { kind: "semanticRejected", outcome: "rejected" } : { kind: "indeterminate" },
            audit: completionAudit(binding, other),
          }),
        ]);
        const state = (await repositories[0].getCompletionAction(binding.actionId))?.state;
        const { claim } = await repositories[0].getClaim(task);
        if (commit.kind === "recorded") {
          assert.equal(state, "committed");
          assert.equal(claim, null);
        } else {
          assert.deepEqual([other, commit.kind, state, claim?.generation], ["rejected", "conflict", "rejected", 1]);
        }
      }
    }
  });

  test("privileged canonical JSON and redundant-column corruption fail closed", async () => {
    await runtime.query({ text: emptyWork });
    const repository = new PostgresqlWorkRepository(runtime);
    await repository.recordConfirmedProcessInstance(publication);
    await runtime.query({
      text: `
        UPDATE bpmn_platform.work_processes
        SET public_instance_json = regexp_replace(public_instance_json, '^\\{', '{ ')
        WHERE process_instance_id = $1
      `,
      values: [Buffer.from(publication.instance.processInstanceId, "utf8")],
    });
    await assert.rejects(
      repository.getProcessRegistration(publication.instance.processInstanceId),
      WorkRepositoryStoredValueError,
    );

    await runtime.query({ text: emptyWork });
    await repository.recordConfirmedProcessInstance(publication);
    await repository.claimTask(claimInput("corrupt-action", "actor", 0, "corrupt"));
    await runtime.query({
      text: `
        UPDATE bpmn_platform.work_actions
        SET result_json = regexp_replace(result_json, '^\\{', '{ ')
        WHERE action_id = $1
      `,
      values: [Buffer.from("corrupt-action", "utf8")],
    });
    await assert.rejects(
      repository.getClaimReleaseAction("corrupt-action"),
      WorkRepositoryStoredValueError,
    );

    await runtime.query({ text: emptyWork });
    await repository.recordConfirmedProcessInstance(publication);
    await repository.claimTask(claimInput("completion-claim", "actor\u0000a", 0, "completion-claim"));
    const binding = completionBinding("corrupt-completion");
    await repository.reserveCompletion({
      binding,
      audit: completionAudit(binding, "reserved"),
    });
    await runtime.query({
      text: `
        UPDATE bpmn_platform.work_completions
        SET binding_json = regexp_replace(binding_json, '^\\{', '{ ')
        WHERE action_id = $1
      `,
      values: [Buffer.from(binding.actionId, "utf8")],
    });
    await assert.rejects(
      repository.getCompletionAction(binding.actionId),
      WorkRepositoryStoredValueError,
    );

    await runtime.query({ text: emptyWork });
    await repository.recordConfirmedProcessInstance(publication);
    await repository.claimTask(claimInput("corrupt-outbox", "actor", 0, "corrupt-outbox"));
    await runtime.query({
      text: `
        UPDATE bpmn_platform.work_audit_outbox
        SET event_json = regexp_replace(event_json, '^\\{', '{ ')
        WHERE ordinal = 1
      `,
    });
    await assert.rejects(
      repository.listUndeliveredAuditEvents(),
      firstEventDamaged,
    );

    await runtime.query({ text: emptyWork });
    await repository.recordConfirmedProcessInstance(publication);
    await repository.claimTask(claimInput("redundant-action", "actor", 0, "redundant"));
    await runtime.query({
      text: `
        UPDATE bpmn_platform.work_audit_outbox
        SET action_id = $1
        WHERE ordinal = 1
      `,
      values: [Buffer.from("redundant-drift", "utf8")],
    });
    await assert.rejects(
      repository.listUndeliveredAuditEvents(),
      firstEventDamaged,
    );
  });
}

/** The delivery names an event that it cannot read and that stands first. */
const firstEventDamaged = { message: FailureDiagnosis.AuditEventDamaged, entry: { kind: DamagedEntryKind.WorkAuditEvent, ordinal: 1 } };

type Gate = PromiseWithResolvers<void>;

/** Runs a pause inside the transaction once its first read of the relation has answered, with the locks that read took. */
function pausingAfterRead(
  runtime: PostgresqlRuntime,
  pauses: Readonly<Partial<Record<"work_actions" | "work_claims", () => Promise<void>>>>,
): Pick<PostgresqlRuntime, "query" | "transaction"> {
  return {
    query: runtime.query.bind(runtime),
    transaction: async (run) => await runtime.transaction(async (session) => {
      const pending = new Map(Object.entries(pauses));
      return await run({
        query: async (query) => {
          const result = await session.query(query);
          for (const [relation, pause] of pending) {
            if (!query.text.includes(`FROM bpmn_platform.${relation}`)) continue;
            pending.delete(relation);
            await pause();
          }
          return result as never;
        },
      });
    }),
  };
}

/** Comes back once a statement of this database waits for the lock of another transaction, and fails after two seconds without one. */
async function someoneWaitsForALock(runtime: PostgresqlRuntime): Promise<void> {
  for (let look = 0; look < 200; look += 1) {
    const { rows } = await runtime.query({ text: "SELECT 1 FROM pg_stat_activity WHERE datname = current_database() AND wait_event_type = 'Lock'" });
    if (rows.length > 0) return;
    await new Promise((resolve) => { setTimeout(resolve, 10); });
  }
  assert.fail("no transaction waited for the other");
}

function missingReadBarrier(
  runtime: PostgresqlRuntime,
  relation: "work_actions" | "work_audit_outbox" | "work_completions",
): PostgresqlRuntime {
  let arrivals = 0;
  let release: (() => void) | undefined;
  const barrier = new Promise<void>((resolve) => {
    release = resolve;
  });
  const wrap = (session: PostgresqlSession): PostgresqlSession => {
    let intercepted = false;
    return {
      query: async <Row extends PostgresqlRow = PostgresqlRow>(
        query: PostgresqlQuery,
      ): Promise<PostgresqlQueryResult<Row>> => {
        const result = await session.query<Row>(query);
        if (!intercepted &&
            result.rows.length === 0 &&
            query.text.includes(`FROM bpmn_platform.${relation}`)) {
          intercepted = true;
          arrivals += 1;
          if (arrivals === 2) release?.();
          await barrier;
        }
        return result;
      },
    };
  };
  return {
    query: async <Row extends PostgresqlRow = PostgresqlRow>(
      query: PostgresqlQuery,
    ): Promise<PostgresqlQueryResult<Row>> => await runtime.query<Row>(query),
    transaction: async <Result>(
      run: (session: PostgresqlSession) => Promise<Result>,
    ): Promise<Result> => await runtime.transaction(async (session) => await run(wrap(session))),
    withDedicatedSession: async <Result>(
      run: (session: PostgresqlSession) => Promise<Result>,
    ): Promise<Result> => await runtime.withDedicatedSession(run),
    databaseClockEpochMs: async (): Promise<number> => await runtime.databaseClockEpochMs(),
    close: async (): Promise<void> => await runtime.close(),
  };
}

function createTestRuntime(
  connectionString: string,
  applicationName: string,
  maxConnections: number,
): PostgresqlRuntime {
  return createPostgresqlRuntime({
    connectionString,
    applicationName,
    maxConnections,
    connectionTimeoutMs: 2_000,
    idleTimeoutMs: 2_000,
    queryTimeoutMs: 5_000,
    statementTimeoutMs: 5_000,
    lockTimeoutMs: 3_000,
    idleInTransactionSessionTimeoutMs: 5_000,
  });
}

async function readAuditSourceHead(runtime: PostgresqlRuntime): Promise<number> {
  const result = await runtime.query({
    text: `
      SELECT head::text AS head
      FROM bpmn_platform.work_audit_source_head
      WHERE singleton = true
    `,
  });
  const head = result.rows[0]?.head;
  if (typeof head !== "string") throw new TypeError("Work audit source head is missing");
  return Number(head);
}

async function populationState(runtime: PostgresqlRuntime) {
  const result = await runtime.query({
    text: `
      SELECT
        (SELECT population_head FROM bpmn_platform.work_snapshot_control
          WHERE singleton = true)::text AS head,
        COALESCE(json_agg(process.population_ordinal ORDER BY process.population_ordinal), '[]')::text
          AS ordinals
      FROM bpmn_platform.work_processes AS process
    `,
  });
  return {
    head: Number(result.rows[0]?.head),
    ordinals: JSON.parse(String(result.rows[0]?.ordinals)) as number[],
  };
}

function withProcessInstanceId(processInstanceId: string) {
  return {
    ...structuredClone(publication),
    instance: {
      ...structuredClone(publication.instance),
      processInstanceId,
    },
    locator: `${publication.locator}-${processInstanceId}`,
  };
}

function claimForTask(index: number): WorkClaimTransitionInput {
  const exactTask: WorkTaskReference = {
    hostingProcessInstanceId: task.hostingProcessInstanceId,
    taskId: {
      processInstanceId: `${task.taskId.processInstanceId}-${index}`,
      elementId: `${task.taskId.elementId}-${index}`,
      activation: 1,
    },
  };
  const input = claimInput(`parallel-${index}`, `actor-${index}`, 0, `parallel-${index}`);
  return {
    ...input,
    task: exactTask,
    audit: {
      claimed: { ...input.audit.claimed, taskId: exactTask.taskId },
      idempotent: { ...input.audit.idempotent, taskId: exactTask.taskId },
      conflict: { ...input.audit.conflict, taskId: exactTask.taskId },
    },
  };
}
