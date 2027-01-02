import type { WorkAuditEvent } from "@bpmn-lean/platform-contracts";
import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

import { WorkRepositoryIntegrityError } from "./work-contracts.js";
import type {
  StoredWorkClaimReleaseAction,
  StoredWorkCompletionAction,
  WorkClaimSnapshot,
  WorkClaimTransitionInput,
  WorkClaimTransitionResult,
  WorkProcessRegistration,
  WorkReleaseTransitionInput,
  WorkReleaseTransitionResult,
  WorkTaskReference,
} from "./work-contracts.js";
import {
  decodePostgresqlAction,
  decodePostgresqlClaim,
  decodePostgresqlCompletion,
  decodePostgresqlRegistration,
  encodePostgresqlWorkText,
  taskSqlValues,
} from "./postgresql-work-values.js";
import {
  decodeStoredAuditEvent,
  requireString,
  sameJson,
  snapshotAuditEvent,
} from "./work-repository-values.js";
import {
  claimInForce,
  isStoredClaimAction,
  isStoredReleaseAction,
  releaseBinding,
  isToldBy,
} from "./work-transition-values.js";

export const claimSelectSql = `
  SELECT claim_generation, actor_id
  FROM bpmn_platform.work_claims
`;

export function taskPredicate(start: number): string {
  return `hosting_process_instance_id = $${start}
    AND task_process_instance_id = $${start + 1}
    AND element_id = $${start + 2}
    AND activation = $${start + 3}`;
}

export async function readRegistration(
  session: PostgresqlSession,
  processInstanceId: string,
  lock: boolean,
): Promise<WorkProcessRegistration | null> {
  const result = await session.query({
    text: `
      SELECT * FROM bpmn_platform.work_processes
      WHERE process_instance_id = $1 AND observation <> 'deleted'${lock ? " FOR UPDATE" : ""}
    `,
    values: [text(processInstanceId, "processInstanceId")],
  });
  return result.rows[0] === undefined ? null : decodePostgresqlRegistration(result.rows[0]);
}

/**
 * An action row is written once and never changes, so it is read without a lock. Locked, it deadlocked identical claims:
 * a late one held the claim and wanted the row, while a retry held the row it had found and wanted the claim.
 */
export async function readAction(
  session: PostgresqlSession,
  actionId: string,
): Promise<StoredWorkClaimReleaseAction | null> {
  const result = await session.query({
    text: `
      SELECT * FROM bpmn_platform.work_actions
      WHERE action_id = $1
    `,
    values: [text(actionId, "actionId")],
  });
  return result.rows[0] === undefined ? null : decodePostgresqlAction(result.rows[0]);
}

export async function readCompletion(
  session: PostgresqlSession,
  actionId: string,
  lock: boolean,
): Promise<StoredWorkCompletionAction | null> {
  const result = await session.query({
    text: `
      SELECT * FROM bpmn_platform.work_completions
      WHERE action_id = $1${lock ? " FOR UPDATE" : ""}
    `,
    values: [text(actionId, "actionId")],
  });
  return result.rows[0] === undefined ? null : decodePostgresqlCompletion(result.rows[0]);
}

/**
 * The claim as it stands until the transaction ends. Where the model names a person and nothing was done with the claim yet, it becomes
 * theirs here, so that nothing that comes later and knows no name, such as a recovery, takes the task for a free one.
 */
export async function lockClaim(
  session: PostgresqlSession,
  task: WorkTaskReference,
  namedPerson: string | undefined,
): Promise<WorkClaimSnapshot> {
  await session.query({
    text: `
      INSERT INTO bpmn_platform.work_claims (
        hosting_process_instance_id, task_process_instance_id, element_id,
        activation, claim_generation, actor_id
      ) VALUES ($1, $2, $3, $4, 0, NULL)
      ON CONFLICT DO NOTHING
    `,
    values: taskSqlValues(task),
  });
  const result = await session.query({
    text: `${claimSelectSql} WHERE ${taskPredicate(1)} FOR UPDATE`,
    values: taskSqlValues(task),
  });
  const row = result.rows[0];
  if (row === undefined) throw new WorkRepositoryIntegrityError("claim row disappeared");
  const stored = decodePostgresqlClaim(row);
  const claim = claimInForce(stored, namedPerson);
  if (claim !== stored) await writeClaim(session, task, claim.claimGeneration, claim.claim?.actorId ?? null);
  return claim;
}

/**
 * Whether the engine may still act on a completion of this claim, whose values would then meet the next holder's task.
 * The caller holds the claim's lock, without which no completion of it is sent or decided.
 */
export async function mayHaveBeenSent(
  session: PostgresqlSession,
  task: WorkTaskReference,
  claimGeneration: number,
): Promise<boolean> {
  const open = await session.query({
    text: `
      SELECT 1 FROM bpmn_platform.work_completions
      WHERE ${taskPredicate(1)} AND claim_generation = $5
        AND state IN ('submitting', 'indeterminate')
    `,
    values: [...taskSqlValues(task), claimGeneration],
  });
  return open.rows.length !== 0;
}

/**
 * Writes the claim, and who holds the task into its stored row, by which the lists find it. This is the only place that changes either, so a claim,
 * a release, a freeing and a completion cannot forget the second. The registration is locked after the claim, as a completion does: a reading of
 * the instance stores its tasks under that lock, and would else store the task as a free one beside a claim that it could not see.
 */
export async function writeClaim(
  session: PostgresqlSession,
  task: WorkTaskReference,
  generation: number,
  actorId: string | null,
): Promise<void> {
  const result = await session.query({
    text: `
      UPDATE bpmn_platform.work_claims
      SET claim_generation = $5, actor_id = $6
      WHERE ${taskPredicate(1)}
    `,
    values: [
      ...taskSqlValues(task),
      generation,
      actorId === null ? null : text(actorId, "actorId"),
    ],
  });
  if (result.rowCount !== 1) throw new WorkRepositoryIntegrityError("claim update lost its row");
  await lockRegistration(session, task.hostingProcessInstanceId);
  await session.query({
    text: `
      UPDATE bpmn_platform.work_open_tasks SET holder = $5
      WHERE process_instance_id = $1 AND task_process_instance_id = $2 AND element_id = $3 AND activation = $4
    `,
    values: [...taskSqlValues(task), actorId === null ? null : text(actorId, "actorId")],
  });
}

/** Holds off every reading of the instance until the transaction ends. */
export async function lockRegistration(session: PostgresqlSession, processInstanceId: string): Promise<void> {
  await session.query({
    text: "SELECT 1 FROM bpmn_platform.work_processes WHERE process_instance_id = $1 FOR UPDATE",
    values: [text(processInstanceId, "processInstanceId")],
  });
}

export async function insertAction(
  session: PostgresqlSession,
  actionId: string,
  kind: "claim" | "release",
  actorId: string,
  task: WorkTaskReference,
  generation: number,
  result: unknown,
): Promise<void> {
  await session.query({
    text: `
      INSERT INTO bpmn_platform.work_actions (
        action_id, action_kind, actor_id, hosting_process_instance_id,
        task_process_instance_id, element_id, activation, input_generation, result_json
      ) VALUES ($1, $2, $3, $4, $5, $6, $7, $8, $9)
    `,
    values: [
      text(actionId, "actionId"),
      kind,
      text(actorId, "actorId"),
      ...taskSqlValues(task),
      generation,
      JSON.stringify(result),
    ],
  });
}

export async function applyRetainedClaim(
  session: PostgresqlSession,
  input: WorkClaimTransitionInput,
  task: WorkTaskReference,
  retained: StoredWorkClaimReleaseAction,
  lockedCurrent?: WorkClaimSnapshot,
): Promise<WorkClaimTransitionResult> {
  const expected = {
    actionId: input.actionId,
    actorId: input.actorId,
    task,
    kind: "claim" as const,
    expectedGeneration: input.expectedGeneration,
  };
  if (!isStoredClaimAction(retained) || !sameJson(retained.binding, expected)) {
    await writeOutbox(session, input.audit.conflict);
    return { kind: "conflict" };
  }
  const current = lockedCurrent ?? await lockClaim(session, task, input.namedPerson);
  const generation = retained.result.claim.generation;
  if (current.claim === null ||
      current.claim.actorId !== retained.binding.actorId ||
      current.claim.generation !== generation ||
      current.claimGeneration !== generation) {
    return { kind: "conflict" };
  }
  await writeOutbox(session, input.audit.idempotent);
  return { kind: "idempotent", result: retained.result };
}

export async function applyRetainedRelease(
  session: PostgresqlSession,
  input: WorkReleaseTransitionInput,
  task: WorkTaskReference,
  retained: StoredWorkClaimReleaseAction,
): Promise<WorkReleaseTransitionResult> {
  if (!isStoredReleaseAction(retained) || !sameJson(retained.binding, releaseBinding(input, task))) {
    await writeOutbox(session, input.audit.conflict);
    return { kind: "conflict" };
  }
  await writeOutbox(session, input.audit.idempotent);
  return { kind: "idempotent", result: retained.result };
}

export async function writeOutbox(
  session: PostgresqlSession,
  event: WorkAuditEvent,
): Promise<void> {
  const exact = snapshotAuditEvent(event);
  const encoded = JSON.stringify(exact);
  // Of the trial alone: the row that gives the numbers is taken last and held for one statement and the end of the transaction, in place of four statements more.
  const takesHeadLast = process.env.TRIAL_TAKES_HEAD_LAST === "yes";
  if (!takesHeadLast) await session.query({
    text: `
      SELECT head FROM bpmn_platform.work_audit_source_head
      WHERE singleton = true FOR UPDATE
    `,
  });
  const existing = await session.query({
    text: `
      SELECT event_json FROM bpmn_platform.work_audit_outbox
      WHERE event_id = $1
    `,
    values: [text(exact.eventId, "eventId")],
  });
  if (existing.rows[0] !== undefined) {
    if (requireString(existing.rows[0].event_json, "stored event_json") !== encoded) {
      throw new WorkRepositoryIntegrityError(`audit event ${exact.eventId} conflicts`);
    }
    return;
  }
  const logical = await session.query({
    text: `
      SELECT event_json FROM bpmn_platform.work_audit_outbox
      WHERE action_id = $1 AND action_outcome = $2
    `,
    values: [text(exact.action.actionId, "actionId"), exact.action.outcome],
  });
  if (logical.rows[0] !== undefined) {
    const retained = decodeStoredAuditEvent(logical.rows[0].event_json);
    if (!isToldBy(retained, exact)) {
      throw new WorkRepositoryIntegrityError(
        `audit outcome ${exact.action.actionId}/${exact.action.outcome} conflicts`,
      );
    }
    return;
  }
  if (takesHeadLast) {
    await session.query({
      text: `
        WITH allocated AS (UPDATE bpmn_platform.work_audit_source_head SET head = head + 1 WHERE singleton = true RETURNING head)
        INSERT INTO bpmn_platform.work_audit_outbox (ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id)
        SELECT head, $1, $2, $3, $4, false, $5 FROM allocated
      `,
      values: [text(exact.eventId, "eventId"), text(exact.action.actionId, "actionId"), exact.action.outcome, encoded, text(exact.hostingProcessInstanceId, "hostingProcessInstanceId")],
    });
    return;
  }
  const allocation = await session.query({
    text: `
      UPDATE bpmn_platform.work_audit_source_head
      SET head = head + 1
      WHERE singleton = true
      RETURNING head AS ordinal
    `,
  });
  const ordinal = allocation.rows[0]?.ordinal;
  if (ordinal === undefined) {
    throw new WorkRepositoryIntegrityError("Work audit source head is missing");
  }
  await session.query({
    text: `
      INSERT INTO bpmn_platform.work_audit_outbox (
        ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id
      ) VALUES ($1, $2, $3, $4, $5, false, $6)
    `,
    values: [
      ordinal,
      text(exact.eventId, "eventId"),
      text(exact.action.actionId, "actionId"),
      exact.action.outcome,
      encoded,
      text(exact.hostingProcessInstanceId, "hostingProcessInstanceId"),
    ],
  });
}

export async function retryIdentityRace<Result>(
  run: () => Promise<Result>,
): Promise<Result> {
  try {
    return await run();
  } catch (error: unknown) {
    if (postgresqlCode(error) !== "23505") throw error;
    return await run();
  }
}

function text(value: string, label: string): Buffer {
  return encodePostgresqlWorkText(value, label);
}

function postgresqlCode(error: unknown): string | undefined {
  return typeof error === "object" && error !== null && "code" in error
    ? String(error.code)
    : undefined;
}
