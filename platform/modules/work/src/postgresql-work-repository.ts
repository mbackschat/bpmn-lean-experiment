import { DamagedEntryKind, readableAuditEvents } from "@bpmn-lean/platform-contracts";
import type {
  PostgresqlRuntime,
  PostgresqlSession,
} from "@bpmn-lean/platform-postgresql-runtime";

import { WorkRepositoryIntegrityError } from "./work-contracts.js";
import type {
  ConfirmedProcessWorkPublication,
  StoredWorkClaimReleaseAction,
  StoredWorkCompletionAction,
  WorkAuditOutboxItem,
  WorkClaimSnapshot,
  WorkClaimTransitionInput,
  WorkClaimTransitionResult,
  WorkCompletionBinding,
  WorkCompletionOutcomeInput,
  WorkCompletionOutcomeResult,
  WorkCompletionReservationInput,
  WorkCompletionReservationResult,
  WorkCompletionSubmissionResult,
  WorkProcessObservation,
  WorkProcessRegistration,
  WorkReleaseTransitionInput,
  WorkReleaseTransitionResult,
  WorkTaskReference,
} from "./work-contracts.js";
import { removeFinishedTask, removeTasksOfClosed } from "./postgresql-finished-tasks.js";
import {
  applyPostgresqlWorkAuditAcknowledgement,
} from "./postgresql-work-audit-recovery-storage.js";
import {
  decodePostgresqlClaim,
  decodePostgresqlOutbox,
  decodePostgresqlRegistration,
  encodePostgresqlWorkText,
  taskSqlValues,
  numeric,
} from "./postgresql-work-values.js";
import {
  applyRetainedClaim,
  applyRetainedRelease,
  claimSelectSql,
  insertAction,
  lockClaim,
  readAction,
  readCompletion,
  readRegistration,
  retryIdentityRace,
  mayHaveBeenSent,
  taskPredicate,
  writeClaim,
  writeOutbox,
} from "./postgresql-work-storage.js";
import {
  completionResult,
  isStoredWorkDamage,
  requireObservation,
  requirePositiveSafeInteger,
  requireString,
  sameJson,
  snapshotCompletionBinding,
  snapshotPublication,
  snapshotTaskReference,
} from "./work-repository-values.js";
import {
  holdsClaim,
  outcomeDisposition,
  releaseHindrance,
  releaseResult,
  requireCompletionAudit,
  settledCompletion,
  validateCompletionOutcome,
  validateClaimInput,
  validateReleaseInput,
} from "./work-transition-values.js";
import { requireWorkAuditDeliveryLimit } from "./work-audit-delivery-values.js";

/** Shared PostgreSQL Work persistence over a runtime owned by its composition root, or over one recovery attempt's fence. */
export class PostgresqlWorkRepository {
  /**
   * `submissionOwnedForMs` is how long, by the database's clock, a submission stays with the process that began it before
   * this repository's owner may take it over. A user who asks again waits for nobody.
   */
  constructor(
    private readonly runtime: Pick<PostgresqlRuntime, "query" | "transaction">,
    private readonly submissionOwnedForMs = 0,
  ) {}

  async recordConfirmedProcessInstance(
    publication: ConfirmedProcessWorkPublication,
  ): Promise<void>;
  async recordConfirmedProcessInstance(
    session: PostgresqlSession,
    publication: ConfirmedProcessWorkPublication,
  ): Promise<void>;
  async recordConfirmedProcessInstance(
    publicationOrSession: ConfirmedProcessWorkPublication | PostgresqlSession,
    publicationValue?: ConfirmedProcessWorkPublication,
  ): Promise<void> {
    if (publicationValue !== undefined) {
      await this.#recordConfirmedProcessInstance(
        publicationOrSession as PostgresqlSession,
        snapshotPublication(publicationValue),
      );
      return;
    }
    const exact = snapshotPublication(
      publicationOrSession as ConfirmedProcessWorkPublication,
    );
    await this.runtime.transaction(async (session) =>
      await this.#recordConfirmedProcessInstance(session, exact));
  }

  async #recordConfirmedProcessInstance(
    session: PostgresqlSession,
    exact: ConfirmedProcessWorkPublication,
  ): Promise<void> {
    const control = await session.query({
      text: `
        SELECT population_head
        FROM bpmn_platform.work_snapshot_control
        WHERE singleton = true
        FOR UPDATE
      `,
    });
    const populationHead = requirePositiveOrZero(
      control.rows[0]?.population_head,
      "Work population head",
    );
    const nextOrdinal = populationHead + 1;
    if (!Number.isSafeInteger(nextOrdinal)) {
      throw new WorkRepositoryIntegrityError("Work population ordinal space is exhausted");
    }
    const inserted = await session.query({
      text: `
        INSERT INTO bpmn_platform.work_processes (
          process_instance_id, public_instance_json, work_locator,
          observation, population_ordinal
        ) VALUES ($1, $2, $3, 'indeterminate', $4)
        ON CONFLICT (process_instance_id) DO NOTHING
        RETURNING population_ordinal
      `,
      values: [
        text(exact.instance.processInstanceId, "processInstanceId"),
        JSON.stringify(exact.instance),
        text(exact.locator, "locator"),
        nextOrdinal,
      ],
    });
    if (inserted.rowCount === 1) {
      const changed = await session.query({
        text: `
          UPDATE bpmn_platform.work_snapshot_control
          SET population_head = $1
          WHERE singleton = true AND population_head = $2
        `,
        values: [nextOrdinal, populationHead],
      });
      if (changed.rowCount !== 1) {
        throw new WorkRepositoryIntegrityError("Work population head lost its allocation");
      }
    }
    const retained = await session.query({
      text: `
        SELECT process.*, EXISTS (SELECT 1 FROM bpmn_platform.work_instance_readings AS part WHERE part.process_instance_id = process.process_instance_id) AS has_earlier_part
        FROM bpmn_platform.work_processes AS process
        WHERE process.process_instance_id = $1
        FOR UPDATE OF process
      `,
      values: [text(exact.instance.processInstanceId, "processInstanceId")],
    });
    const retainedRow = retained.rows[0];
    if (retainedRow === undefined) {
      throw new WorkRepositoryIntegrityError("confirmed Work registration disappeared");
    }
    // One that was deleted since was registered as well.
    const registration = decodePostgresqlRegistration(retainedRow.observation === "deleted" ? { ...retainedRow, observation: "closed" } : retainedRow);
    const ordinal = requirePositiveSafeInteger(
      numeric(retainedRow.population_ordinal),
      "population_ordinal",
    );
    if (!sameJson(registration.instance, exact.instance) ||
        registration.locator !== exact.locator ||
        ordinal > (inserted.rowCount === 1 ? nextOrdinal : populationHead)) {
      throw new WorkRepositoryIntegrityError(
        `confirmed Work registration ${exact.instance.processInstanceId} conflicts`,
      );
    }
    if (inserted.rowCount === 1 && retainedRow.has_earlier_part === true) await takeOverTasks(session, registration, ordinal);
  }

  async getProcessRegistration(processInstanceId: string): Promise<WorkProcessRegistration | null> {
    return await readRegistration(
      this.runtime,
      requireString(processInstanceId, "processInstanceId"),
      false,
    );
  }

  async recordObservation(
    processInstanceId: string,
    observation: WorkProcessObservation,
  ): Promise<void> {
    const exactId = requireString(processInstanceId, "processInstanceId");
    const exactObservation = requireObservation(observation);
    const result = await this.runtime.query({
      text: `
        UPDATE bpmn_platform.work_processes
        SET observation = CASE
          WHEN observation IN ('closed', 'deleted') THEN observation
          ELSE $1
        END
        WHERE process_instance_id = $2
        RETURNING observation
      `,
      values: [exactObservation, text(exactId, "processInstanceId")],
    });
    if (result.rowCount !== 1) {
      throw new WorkRepositoryIntegrityError(`unknown Work registration ${exactId}`);
    }
  }

  async getClaim(task: WorkTaskReference): Promise<WorkClaimSnapshot> {
    const exact = snapshotTaskReference(task);
    const result = await this.runtime.query({
      text: `${claimSelectSql} WHERE ${taskPredicate(1)}`,
      values: taskSqlValues(exact),
    });
    const row = result.rows[0];
    return row === undefined
      ? { claimGeneration: 0, claim: null }
      : decodePostgresqlClaim(row);
  }

  async getClaimReleaseAction(
    actionId: string,
  ): Promise<StoredWorkClaimReleaseAction | null> {
    return await readAction(this.runtime, requireString(actionId, "actionId"));
  }

  async claimTask(input: WorkClaimTransitionInput): Promise<WorkClaimTransitionResult> {
    const task = snapshotTaskReference(input.task);
    validateClaimInput(input, task);
    return await retryIdentityRace(async () =>
      await this.runtime.transaction(async (session) => {
        const retained = await readAction(session, input.actionId);
        if (retained !== null) {
          return await applyRetainedClaim(session, input, task, retained);
        }
        const current = await lockClaim(session, task, input.namedPerson);
        const concurrent = await readAction(session, input.actionId);
        if (concurrent !== null) {
          return await applyRetainedClaim(session, input, task, concurrent, current);
        }
        if (current.claim !== null || current.claimGeneration !== input.expectedGeneration) {
          await writeOutbox(session, input.audit.conflict);
          return { kind: "conflict" };
        }
        const generation = current.claimGeneration + 1;
        const result = {
          taskId: task.taskId,
          claim: { actorId: input.actorId, generation },
        };
        await writeClaim(session, task, generation, input.actorId);
        await insertAction(
          session,
          input.actionId,
          "claim",
          input.actorId,
          task,
          input.expectedGeneration,
          result,
        );
        await writeOutbox(session, input.audit.claimed);
        return { kind: "claimed", result };
      }),
    );
  }

  async releaseTask(input: WorkReleaseTransitionInput): Promise<WorkReleaseTransitionResult> {
    const task = snapshotTaskReference(input.task);
    validateReleaseInput(input, task);
    return await retryIdentityRace(async () =>
      await this.runtime.transaction(async (session) => {
        const retained = await readAction(session, input.actionId);
        if (retained !== null) {
          return await applyRetainedRelease(session, input, task, retained);
        }
        const current = await lockClaim(session, task, input.namedPerson);
        const concurrent = await readAction(session, input.actionId);
        if (concurrent !== null) {
          return await applyRetainedRelease(session, input, task, concurrent);
        }
        const hindrance = releaseHindrance(current, input) ?? (await mayHaveBeenSent(session, task, input.generation) ? "completionUnderway" : null);
        if (hindrance !== null) {
          if (hindrance !== "notFound") await writeOutbox(session, input.audit.conflict);
          return { kind: hindrance };
        }
        const result = releaseResult(input, task);
        await writeClaim(session, task, result.claimGeneration, null);
        await insertAction(
          session,
          input.actionId,
          "release",
          input.actorId,
          task,
          input.generation,
          result,
        );
        await writeOutbox(session, input.audit.released);
        return { kind: "released", result };
      }),
    );
  }

  async getCompletionAction(actionId: string): Promise<StoredWorkCompletionAction | null> {
    return await readCompletion(
      this.runtime,
      requireString(actionId, "actionId"),
      false,
    );
  }

  async reserveCompletion(
    input: WorkCompletionReservationInput,
  ): Promise<WorkCompletionReservationResult> {
    const binding = snapshotCompletionBinding(input.binding);
    requireCompletionAudit(input.audit, binding, "reserved");
    return await retryIdentityRace(async () =>
      await this.runtime.transaction(async (session) => {
        const retained = await readCompletion(session, binding.actionId, true);
        if (retained !== null) {
          return sameJson(retained.binding, binding)
            ? { kind: "retained", action: retained }
            : { kind: "conflict" };
        }
        const claim = await lockClaim(session, binding.task, input.namedPerson);
        const concurrent = await readCompletion(session, binding.actionId, true);
        if (concurrent !== null) {
          return sameJson(concurrent.binding, binding)
            ? { kind: "retained", action: concurrent }
            : { kind: "conflict" };
        }
        if (!holdsClaim(claim, binding)) return { kind: "notFound" };
        const active = await session.query({
          text: `
            SELECT action_id FROM bpmn_platform.work_completions
            WHERE ${taskPredicate(1)} AND claim_generation = $5
              AND state IN ('reserved', 'submitting', 'indeterminate')
            FOR UPDATE
          `,
          values: [...taskSqlValues(binding.task), binding.claimGeneration],
        });
        if (active.rows.length !== 0) return { kind: "completionUnderway" };
        await session.query({
          text: `
            INSERT INTO bpmn_platform.work_completions (
              action_id, actor_id, hosting_process_instance_id,
              task_process_instance_id, element_id, activation,
              claim_generation, binding_json, state, result_json, submission_started_at
            ) VALUES ($1, $2, $3, $4, $5, $6, $7, $8, 'reserved', NULL, clock_timestamp())
          `,
          values: [
            text(binding.actionId, "actionId"),
            text(binding.actorId, "actorId"),
            ...taskSqlValues(binding.task),
            binding.claimGeneration,
            JSON.stringify(binding),
          ],
        });
        await writeOutbox(session, input.audit);
        return {
          kind: "reserved",
          action: { binding, state: "reserved", result: null },
        };
      }),
    );
  }

  async beginCompletionSubmission(
    actionId: string,
    expectedBinding: WorkCompletionBinding,
  ): Promise<WorkCompletionSubmissionResult> {
    return await this.#acquireSubmission(actionId, expectedBinding, false);
  }

  /** Takes over a submission nobody answers for any more, and stores that its answer was lost. */
  async resumeCompletionSubmission(
    actionId: string,
    expectedBinding: WorkCompletionBinding,
  ): Promise<WorkCompletionSubmissionResult> {
    return await this.#acquireSubmission(actionId, expectedBinding, true);
  }

  async #acquireSubmission(
    actionId: string,
    expectedBinding: WorkCompletionBinding,
    interrupted: boolean,
  ): Promise<WorkCompletionSubmissionResult> {
    const binding = snapshotCompletionBinding(expectedBinding);
    if (binding.actionId !== actionId) return { kind: "conflict" };
    return await this.runtime.transaction(async (session) => {
      const observed = await readCompletion(session, actionId, false);
      if (observed === null || !sameJson(observed.binding, binding)) return { kind: "conflict" };
      // The claim's lock comes before the action's, as everywhere; an action that was sent once needs no claim any more.
      // Its reservation has stored who holds the task, so nobody has to be named for it.
      const claim = observed.state === "reserved" ? await lockClaim(session, binding.task, undefined) : null;
      const action = await readCompletion(session, actionId, true);
      if (action === null || !sameJson(action.binding, binding)) return { kind: "conflict" };
      if (action.state === "reserved" && (claim === null || !holdsClaim(claim, binding))) {
        return { kind: "claimLost" };
      }
      switch (action.state) {
        case "reserved":
        case "indeterminate":
          await session.query({
            text: `
              UPDATE bpmn_platform.work_completions
              SET state = 'submitting', submission_started_at = clock_timestamp()
              WHERE action_id = $1
            `,
            values: [text(actionId, "actionId")],
          });
          return { kind: "acquired", action: { ...action, state: "submitting" } };
        case "submitting": {
          if (!interrupted) return { kind: "retained", action };
          const result = completionResult(binding, { kind: "indeterminate" });
          const taken = await session.query({
            text: `
              UPDATE bpmn_platform.work_completions
              SET result_json = $1, submission_started_at = clock_timestamp()
              WHERE action_id = $2
                AND submission_started_at <= clock_timestamp() - ($3::bigint * interval '1 millisecond')
            `,
            values: [JSON.stringify(result), text(actionId, "actionId"), this.submissionOwnedForMs],
          });
          if (taken.rowCount === 0) return { kind: "retained", action };
          return { kind: "acquired", action: { ...action, result } };
        }
        case "committed":
        case "rejected":
          return { kind: "retained", action };
      }
    });
  }

  async recordCompletionOutcome(
    input: WorkCompletionOutcomeInput,
  ): Promise<WorkCompletionOutcomeResult> {
    const binding = snapshotCompletionBinding(input.binding);
    validateCompletionOutcome(input, binding);
    return await this.runtime.transaction(async (session) => {
      const observed = await readCompletion(session, binding.actionId, false);
      if (observed === null || !sameJson(observed.binding, binding)) return { kind: "conflict" };
      const claim = await lockClaim(session, binding.task, undefined);
      const current = await readCompletion(session, binding.actionId, true);
      if (current === null || !sameJson(current.binding, binding)) return { kind: "conflict" };
      const { result, audit } = settledCompletion(input, binding, current);
      switch (outcomeDisposition(current, result)) {
        case "conflict":
          return { kind: "conflict" };
        case "retain":
          return { kind: "retained", action: current };
        case "record":
          break;
      }
      await session.query({
        text: `
          UPDATE bpmn_platform.work_completions
          SET state = $1, result_json = $2
          WHERE action_id = $3
        `,
        values: [result.state, JSON.stringify(result), text(binding.actionId, "actionId")],
      });
      if (result.state === "committed" ||
          (result.state === "rejected" && result.engineResult.kind === "processClosed")) {
        if (claim.claim !== null) {
          await writeClaim(session, binding.task, claim.claimGeneration + 1, null);
        }
      }
      if (result.state === "committed") await removeFinishedTask(session, binding.task);
      if (result.state === "rejected" && result.engineResult.kind === "processClosed") {
        const changed = await session.query({
          text: `
            UPDATE bpmn_platform.work_processes SET observation = CASE observation WHEN 'deleted' THEN observation ELSE 'closed' END
            WHERE process_instance_id = $1
          `,
          values: [text(binding.task.hostingProcessInstanceId, "processInstanceId")],
        });
        if (changed.rowCount !== 1) {
          throw new WorkRepositoryIntegrityError("completion refers to an unknown registration");
        }
        await removeTasksOfClosed(session, binding.task.hostingProcessInstanceId);
      }
      await writeOutbox(session, audit);
      return { kind: "recorded", action: { binding, state: result.state, result } };
    });
  }

  /** The next events in their order, up to the first that cannot be read. That one is thrown where it is the next, named by its place. */
  async listUndeliveredAuditEvents(limitValue?: number): Promise<ReadonlyArray<WorkAuditOutboxItem>> {
    const limit = requireWorkAuditDeliveryLimit(limitValue);
    const result = await this.runtime.query({
      text: `
        SELECT * FROM bpmn_platform.work_audit_outbox
        WHERE delivered = false ORDER BY ordinal ASC
        ${limit === undefined ? "" : "LIMIT $1"}
      `,
      ...(limit === undefined ? {} : { values: [limit] }),
    });
    return readableAuditEvents(DamagedEntryKind.WorkAuditEvent, result.rows, decodePostgresqlOutbox, isStoredWorkDamage);
  }

  async acknowledgeAuditEvent(eventId: string): Promise<void> {
    const result = await this.runtime.query({
      text: `
        UPDATE bpmn_platform.work_audit_outbox
        SET delivered = true WHERE event_id = $1
      `,
      values: [text(eventId, "eventId")],
    });
    if (result.rowCount !== null && result.rowCount > 1) {
      throw new WorkRepositoryIntegrityError("audit acknowledgement changed multiple rows");
    }
  }

  /** Revalidates and acknowledges an exact prepared item in the caller transaction. */
  async applyAuditAcknowledgement(
    session: PostgresqlSession,
    item: WorkAuditOutboxItem,
  ): Promise<void> {
    await applyPostgresqlWorkAuditAcknowledgement(session, item);
  }
}

function text(value: string, label: string): Buffer {
  return encodePostgresqlWorkText(value, label);
}

function requirePositiveOrZero(value: unknown, label: string): number {
  const numericValue = numeric(value);
  if (typeof numericValue !== "number" ||
      !Number.isSafeInteger(numericValue) || numericValue < 0) {
    throw new WorkRepositoryIntegrityError(`${label} is invalid`);
  }
  return numericValue;
}

/**
 * Gives the tasks that an earlier reading stored the place of a registration that was made anew after the first one was lost. The lists find the
 * registration of a task by its place. So the tasks are shown at once as they were read, also while the engine is silent, and the instance is due.
 *
 * The identity of an instance belongs to one engine for good, and a deleted one is not recorded again. But where its version was lost as well and brought
 * back, that can have another number. Tasks that name another version than the registration go, and the instance counts as not read yet.
 */
async function takeOverTasks(session: PostgresqlSession, { instance }: WorkProcessRegistration, place: number): Promise<void> {
  const [key, named] = [text(instance.processInstanceId, "processInstanceId"), JSON.stringify(instance)];
  await session.query({
    text: `
      DELETE FROM bpmn_platform.work_instance_readings
      WHERE process_instance_id = $1 AND EXISTS (SELECT 1 FROM bpmn_platform.work_open_tasks AS task WHERE task.process_instance_id = $1 AND strpos(task.shown_json, $2) = 0)
    `,
    values: [key, named],
  });
  await session.query({ text: "UPDATE bpmn_platform.work_open_tasks SET place = $2 WHERE process_instance_id = $1", values: [key, place] });
}
