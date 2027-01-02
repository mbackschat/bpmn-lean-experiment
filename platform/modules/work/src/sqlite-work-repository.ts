import { DatabaseSync } from "node:sqlite";
import type { SQLOutputValue } from "node:sqlite";

import { DamagedEntryKind, readableAuditEvents } from "@bpmn-lean/platform-contracts";
import type { WorkAuditEvent } from "@bpmn-lean/platform-contracts";
import { exactRows, readableItems, withExactTexts } from "@bpmn-lean/platform-recovery-runtime";

import {
  WorkRepositoryIntegrityError,
} from "./work-contracts.js";
import type {
  ConfirmedProcessWorkPublication,
  WorkAuditOutboxItem,
  WorkClaimSnapshot,
  WorkClaimTransitionInput,
  WorkClaimTransitionResult,
  StoredWorkClaimReleaseAction,
  StoredWorkCompletionAction,
  WorkCompletionBinding,
  WorkCompletionOutcomeInput,
  WorkCompletionOutcomeResult,
  WorkCompletionReservationInput,
  WorkCompletionReservationResult,
  WorkCompletionSubmissionResult,
  WorkProcessObservation,
  ListedWorkRegistration,
  WorkProcessRegistration,
  WorkReleaseTransitionInput,
  WorkReleaseTransitionResult,
  WorkTaskReference,
} from "./work-contracts.js";
import {
  decodeStoredPublicInstance,
  decodeStoredAuditEvent,
  decodeStoredClaimReleaseAction,
  completionResult,
  decodeStoredCompletionAction,
  isStoredWorkDamage,
  leftOutTasks,
  requireCompletionColumns,
  requireNonnegativeSafeInteger,
  requireObservation,
  requirePositiveSafeInteger,
  requireString,
  sameJson,
  snapshotAuditEvent,
  snapshotCompletionBinding,
  snapshotPublication,
  snapshotTaskReference,
} from "./work-repository-values.js";
import {
  claimInForce,
  holdsClaim,
  isStoredClaimAction,
  isStoredReleaseAction,
  outcomeDisposition,
  releaseBinding,
  releaseHindrance,
  releaseResult,
  requireCompletionAudit,
  settledCompletion,
  validateCompletionOutcome,
  isToldBy,
  validateClaimInput,
  validateReleaseInput,
} from "./work-transition-values.js";
import { initializeWorkSchema } from "./work-sqlite-schema.js";
import { requireWorkAuditDeliveryLimit } from "./work-audit-delivery-values.js";

const defaultBusyTimeoutMs = 5_000;

/** Owns the M3 platform state and audit outbox, never semantic task truth. */
export class SqliteWorkRepository {
  readonly #database: DatabaseSync;
  /** Why the registration of an instance is not the one of its confirmed start or was not compared with it, by the ID, as the start of this process found it. */
  readonly #refused = new Map<string, unknown>();

  constructor(databaseFile: string, busyTimeoutMs = defaultBusyTimeoutMs) {
    requirePositiveSafeInteger(busyTimeoutMs, "busyTimeoutMs");
    this.#database = new DatabaseSync(databaseFile);
    this.#database.exec(`PRAGMA busy_timeout = ${busyTimeoutMs}`);
    try {
      initializeWorkSchema(this.#database);
    } catch (error: unknown) {
      this.#database.close();
      throw error;
    }
  }

  get isOpen(): boolean {
    return this.#database.isOpen;
  }

  async recordConfirmedProcessInstance(publication: ConfirmedProcessWorkPublication): Promise<void> {
    const exact = snapshotPublication(publication);
    this.#transaction(() => {
      const existing = this.#database.prepare(`
        SELECT public_instance_json, work_locator, observation FROM work_processes
        WHERE process_instance_id = ?
      `).get(exact.instance.processInstanceId);
      if (existing !== undefined) {
        const decoded = decodeRegistrationRow(exact.instance.processInstanceId, existing);
        if (!sameJson(decoded.instance, exact.instance) || decoded.locator !== exact.locator) {
          throw new WorkRepositoryIntegrityError(`confirmed Work registration ${exact.instance.processInstanceId} conflicts`);
        }
        return;
      }
      this.#database.prepare(`
        INSERT INTO work_processes (
          process_instance_id, public_instance_json, work_locator, observation
        ) VALUES (?, ?, ?, 'indeterminate')
      `).run(exact.instance.processInstanceId, JSON.stringify(exact.instance), exact.locator);
    });
  }

  /**
   * Compares the registration of an instance with its confirmed start and records nothing, which the delivery does. It tells what is
   * wrong where the registration says something else, with what it says, or could not be compared; `mayBeSound` tells a mistake in the
   * program from damage. A failure of the database rejects.
   */
  async replayConfirmed({ instance, locator }: ConfirmedProcessWorkPublication): Promise<Readonly<{ damage: unknown; held?: ConfirmedProcessWorkPublication; mayBeSound?: boolean }> | null> {
    const { processInstanceId } = instance;
    const row = this.#registrationRow(processInstanceId);
    if (row === undefined) return null;
    try {
      const exact = snapshotPublication({ instance, locator });
      const stored = decodeRegistrationRow(processInstanceId, row);
      if (sameJson(stored.instance, exact.instance) && stored.locator === exact.locator) return null;
      const damage = new WorkRepositoryIntegrityError(`Work registration ${processInstanceId} contradicts its confirmed start`);
      return { damage, held: { instance: stored.instance, locator: stored.locator } };
    } catch (damage: unknown) {
      return isStoredWorkDamage(damage) ? { damage } : { damage, mayBeSound: true };
    }
  }

  async recorded(processInstanceId: string): Promise<ConfirmedProcessWorkPublication | null> {
    const row = this.#registrationRow(processInstanceId);
    const read = row === undefined ? undefined : this.#readRegistrationRow(row);
    return read === undefined || "cause" in read ? null : { instance: read.instance, locator: read.locator };
  }

  /**
   * A registration that contradicts its start, or that nobody could compare with it, could be read as right, so this object refuses it from
   * now on like one that cannot be read, for the reason `damage`.
   */
  refuse(processInstanceId: string, damage: unknown): void {
    this.#refused.set(processInstanceId, damage);
  }

  /** At most `limit` registrations that are not closed and can be read, as they were registered, from the one behind `after` on. */
  async listNonclosed(limit: number, after?: WorkProcessRegistration): Promise<ReadonlyArray<ListedWorkRegistration>> {
    requirePositiveSafeInteger(limit, "limit");
    const readable: ListedWorkRegistration[] = [];
    // The limit counts what can be read, since a page that is not full is taken for the last one.
    for (const row of this.#nonclosedRows(after)) {
      const read = this.#readRegistrationRow(row);
      if ("cause" in read) continue;
      readable.push({ ...read, place: requirePositiveSafeInteger(row.place, "place") });
      if (readable.length === limit) break;
    }
    return readable;
  }

  async listUnreadable(): Promise<ReadonlyArray<UnreadableRegistration>> {
    return [...this.#nonclosedRows()].map((row) => this.#readRegistrationRow(row)).filter((read) => "cause" in read);
  }

  #nonclosedRows(after?: WorkProcessRegistration): Iterable<Record<string, SQLOutputValue>> {
    return this.#database.prepare(`
      SELECT process_instance_id, public_instance_json, work_locator, observation, rowid AS place
      FROM work_processes
      WHERE observation != 'closed' ${after === undefined ? "" : "AND rowid > (SELECT rowid FROM work_processes WHERE process_instance_id = ?)"}
      ORDER BY rowid
    `).iterate(...(after === undefined ? [] : [after.instance.processInstanceId]));
  }

  #registrationRow(processInstanceId: string): Record<string, SQLOutputValue> | undefined {
    return this.#database.prepare(`
      SELECT process_instance_id, public_instance_json, work_locator, observation FROM work_processes
      WHERE process_instance_id = ?
    `).get(processInstanceId);
  }

  #readRegistrationRow(row: Record<string, SQLOutputValue>): WorkProcessRegistration | UnreadableRegistration {
    const { process_instance_id: key } = row;
    const processInstanceId = typeof key === "string" ? key : "";
    const refusal = this.#refused.get(processInstanceId);
    if (refusal !== undefined) return { processInstanceId, cause: refusal };
    try {
      return decodeRegistrationRow(requireString(key, "process_instance_id"), row);
    } catch (cause: unknown) {
      return { processInstanceId, cause };
    }
  }

  #decodeRegistration(processInstanceId: string, row: Record<string, SQLOutputValue>): WorkProcessRegistration {
    const refusal = this.#refused.get(processInstanceId);
    if (refusal !== undefined) throw refusal;
    return decodeRegistrationRow(processInstanceId, row);
  }

  async getProcessRegistration(processInstanceId: string): Promise<WorkProcessRegistration | null> {
    const exactId = requireString(processInstanceId, "processInstanceId");
    const row = this.#registrationRow(exactId);
    return row === undefined ? null : this.#decodeRegistration(exactId, row);
  }

  async recordObservation(
    processInstanceId: string,
    observation: WorkProcessObservation,
  ): Promise<void> {
    this.#recordObservation(processInstanceId, observation);
  }

  #recordObservation(processInstanceId: string, observation: WorkProcessObservation): void {
    const exactId = requireString(processInstanceId, "processInstanceId");
    const exactObservation = requireObservation(observation);
    const retained = this.#database.prepare(`
      UPDATE work_processes
      SET observation = CASE
        WHEN observation = 'closed' THEN 'closed'
        ELSE ?
      END
      WHERE process_instance_id = ?
      RETURNING observation
    `).get(exactObservation, exactId);
    if (retained === undefined) {
      throw new WorkRepositoryIntegrityError(`unknown Work registration ${exactId}`);
    }
  }

  /** Rejects with a `DiagnosedFailure` where the stored claim cannot be read, and with another error where the database fails. */
  async getClaim(task: WorkTaskReference): Promise<WorkClaimSnapshot> {
    const row = this.#claimRow(snapshotTaskReference(task));
    try {
      return readClaim(row);
    } catch (cause: unknown) {
      throw leftOutTasks(task.hostingProcessInstanceId, cause);
    }
  }

  #getClaim(task: WorkTaskReference): WorkClaimSnapshot {
    return readClaim(this.#claimRow(snapshotTaskReference(task)));
  }

  /**
   * The claim as it stands within the transaction. Where the model names a person and nothing was done with the claim yet, it becomes
   * theirs here, so that nothing that comes later and knows no name, such as a recovery, takes the task for a free one.
   */
  #lockedClaim(task: WorkTaskReference, namedPerson: string | undefined): WorkClaimSnapshot {
    const stored = this.#getClaim(task);
    const claim = claimInForce(stored, namedPerson);
    if (claim !== stored) this.#upsertClaim(task, claim.claimGeneration, claim.claim?.actorId ?? null);
    return claim;
  }

  async getClaimReleaseAction(actionId: string): Promise<StoredWorkClaimReleaseAction | null> {
    return this.#getClaimReleaseAction(actionId);
  }

  #getClaimReleaseAction(actionId: string): StoredWorkClaimReleaseAction | null {
    const row = this.#readAction(requireString(actionId, "actionId"));
    return row === undefined ? null : decodeActionRow(row);
  }

  async claimTask(input: WorkClaimTransitionInput): Promise<WorkClaimTransitionResult> {
    const task = snapshotTaskReference(input.task);
    validateClaimInput(input, task);
    return this.#transaction(() => {
      const retained = this.#getClaimReleaseAction(input.actionId);
      if (retained !== null) {
        const expectedBinding = {
          actionId: input.actionId,
          actorId: input.actorId,
          task,
          kind: "claim" as const,
          expectedGeneration: input.expectedGeneration,
        };
        if (!isStoredClaimAction(retained) || !sameJson(retained.binding, expectedBinding)) {
          this.#outbox(input.audit.conflict);
          return { kind: "conflict" };
        }
        const current = this.#lockedClaim(task, input.namedPerson);
        const retainedGeneration = retained.result.claim.generation;
        if (
          current.claim === null ||
          current.claim.actorId !== retained.binding.actorId ||
          current.claim.generation !== retainedGeneration ||
          current.claimGeneration !== retainedGeneration
        ) {
          return { kind: "conflict" };
        }
        this.#outbox(input.audit.idempotent);
        return { kind: "idempotent", result: retained.result };
      }
      const current = this.#lockedClaim(task, input.namedPerson);
      if (current.claim !== null || current.claimGeneration !== input.expectedGeneration) {
        this.#outbox(input.audit.conflict);
        return { kind: "conflict" };
      }
      const generation = current.claimGeneration + 1;
      const result = {
        taskId: task.taskId,
        claim: { actorId: input.actorId, generation },
      };
      this.#upsertClaim(task, generation, input.actorId);
      this.#insertAction(
        input.actionId,
        "claim",
        input.actorId,
        task,
        input.expectedGeneration,
        result,
      );
      this.#outbox(input.audit.claimed);
      return { kind: "claimed", result };
    });
  }

  async releaseTask(input: WorkReleaseTransitionInput): Promise<WorkReleaseTransitionResult> {
    const task = snapshotTaskReference(input.task);
    validateReleaseInput(input, task);
    return this.#transaction(() => {
      const retained = this.#getClaimReleaseAction(input.actionId);
      if (retained !== null) {
        if (!isStoredReleaseAction(retained) || !sameJson(retained.binding, releaseBinding(input, task))) {
          this.#outbox(input.audit.conflict);
          return { kind: "conflict" };
        }
        this.#outbox(input.audit.idempotent);
        return { kind: "idempotent", result: retained.result };
      }
      const hindrance = releaseHindrance(this.#lockedClaim(task, input.namedPerson), input) ?? (this.#mayHaveBeenSent(task, input.generation) ? "completionUnderway" : null);
      if (hindrance !== null) {
        if (hindrance !== "notFound") this.#outbox(input.audit.conflict);
        return { kind: hindrance };
      }
      const result = releaseResult(input, task);
      this.#upsertClaim(task, result.claimGeneration, null);
      this.#insertAction(input.actionId, "release", input.actorId, task, input.generation, result);
      this.#outbox(input.audit.released);
      return { kind: "released", result };
    });
  }

  /** Whether the engine may still act on a completion of this claim, whose values would then meet the next holder's task. */
  #mayHaveBeenSent(task: WorkTaskReference, claimGeneration: number): boolean {
    return this.#database.prepare(`
      SELECT 1 FROM work_completions
      WHERE hosting_process_instance_id = ? AND task_process_instance_id = ?
        AND element_id = ? AND activation = ? AND claim_generation = ?
        AND state IN ('submitting', 'indeterminate')
    `).get(...taskKey(task), claimGeneration) !== undefined;
  }

  async getCompletionAction(actionId: string): Promise<StoredWorkCompletionAction | null> {
    return this.#getCompletionAction(actionId);
  }

  #getCompletionAction(actionId: string): StoredWorkCompletionAction | null {
    const row = this.#readCompletionAction(requireString(actionId, "actionId"));
    return row === undefined ? null : decodeCompletionRow(row);
  }

  /** Every action without a final outcome, for the recovery at a start; an identity that cannot be read is reported. */
  async listOpenCompletionActionIds(reportUnreadable: (error: unknown) => void): Promise<readonly string[]> {
    return readableItems(this.#database.prepare(`
      SELECT CAST(action_id AS BLOB) AS action_id FROM work_completions
      WHERE state IN ('reserved', 'submitting', 'indeterminate')
      ORDER BY action_id COLLATE BINARY ASC
    `).all(), (row) => requireString(withExactTexts(row, "action_id").action_id, "action_id"), reportUnreadable);
  }

  async reserveCompletion(
    input: WorkCompletionReservationInput,
  ): Promise<WorkCompletionReservationResult> {
    const binding = snapshotCompletionBinding(input.binding);
    requireCompletionAudit(input.audit, binding, "reserved");
    return this.#transaction(() => {
      const retained = this.#readCompletionAction(binding.actionId);
      if (retained !== undefined) {
        const action = decodeCompletionRow(retained);
        return sameJson(action.binding, binding)
          ? { kind: "retained", action }
          : { kind: "conflict" };
      }
      if (!holdsClaim(this.#lockedClaim(binding.task, input.namedPerson), binding)) return { kind: "notFound" };
      try {
        this.#database.prepare(`
          INSERT INTO work_completions (
            action_id, actor_id, hosting_process_instance_id,
            task_process_instance_id, element_id, activation,
            claim_generation, binding_json, state, result_json
          ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, 'reserved', NULL)
        `).run(
          binding.actionId,
          binding.actorId,
          ...taskKey(binding.task),
          binding.claimGeneration,
          JSON.stringify(binding),
        );
      } catch (error: unknown) {
        // No action has this ID, as read above, so only the one open completion that each claim may have is in the way.
        if (isUniqueConstraint(error)) return { kind: "completionUnderway" };
        throw error;
      }
      this.#outbox(input.audit);
      return {
        kind: "reserved",
        action: { binding, state: "reserved", result: null },
      };
    });
  }

  async beginCompletionSubmission(
    actionId: string,
    expectedBinding: WorkCompletionBinding,
  ): Promise<WorkCompletionSubmissionResult> {
    return this.#acquireSubmission(actionId, expectedBinding, false);
  }

  /** Takes over a submission nobody answers for any more, and stores that its answer was lost. */
  async resumeCompletionSubmission(
    actionId: string,
    expectedBinding: WorkCompletionBinding,
  ): Promise<WorkCompletionSubmissionResult> {
    return this.#acquireSubmission(actionId, expectedBinding, true);
  }

  #acquireSubmission(
    actionId: string,
    expectedBinding: WorkCompletionBinding,
    interrupted: boolean,
  ): WorkCompletionSubmissionResult {
    const binding = snapshotCompletionBinding(expectedBinding);
    if (binding.actionId !== actionId) return { kind: "conflict" };
    return this.#transaction(() => {
      const row = this.#readCompletionAction(actionId);
      if (row === undefined) return { kind: "conflict" };
      const action = decodeCompletionRow(row);
      if (!sameJson(action.binding, binding)) return { kind: "conflict" };
      if (action.state === "reserved" && !holdsClaim(this.#getClaim(binding.task), binding)) {
        return { kind: "claimLost" };
      }
      switch (action.state) {
        case "reserved":
        case "indeterminate":
          this.#database.prepare(`
            UPDATE work_completions SET state = 'submitting'
            WHERE action_id = ? AND state = ?
          `).run(actionId, action.state);
          return { kind: "acquired", action: { ...action, state: "submitting" } };
        case "submitting": {
          if (!interrupted) return { kind: "retained", action };
          const result = completionResult(binding, { kind: "indeterminate" });
          this.#database.prepare(`
            UPDATE work_completions SET result_json = ? WHERE action_id = ?
          `).run(JSON.stringify(result), actionId);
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
    return this.#transaction(() => {
      const row = this.#readCompletionAction(binding.actionId);
      if (row === undefined) return { kind: "conflict" };
      const current = decodeCompletionRow(row);
      if (!sameJson(current.binding, binding)) return { kind: "conflict" };
      const { result, audit } = settledCompletion(input, binding, current);
      switch (outcomeDisposition(current, result)) {
        case "conflict":
          return { kind: "conflict" };
        case "retain":
          return { kind: "retained", action: current };
        case "record":
          break;
      }
      const state = result.state;
      this.#database.prepare(`
        UPDATE work_completions SET state = ?, result_json = ? WHERE action_id = ?
      `).run(state, JSON.stringify(result), binding.actionId);
      if (state === "committed" ||
          (state === "rejected" && result.engineResult.kind === "processClosed")) {
        const claim = this.#getClaim(binding.task);
        if (claim.claim !== null) {
          this.#upsertClaim(binding.task, claim.claimGeneration + 1, null);
        }
      }
      if (state === "rejected" && result.engineResult.kind === "processClosed") {
        this.#recordObservation(binding.task.hostingProcessInstanceId, "closed");
      }
      this.#outbox(audit);
      return {
        kind: "recorded",
        action: { binding, state, result },
      };
    });
  }

  /** The next events in their order, up to the first that cannot be read. That one is thrown where it is the next, named by its place. */
  async listUndeliveredAuditEvents(limitValue?: number): Promise<ReadonlyArray<WorkAuditOutboxItem>> {
    const limit = requireWorkAuditDeliveryLimit(limitValue);
    const statement = this.#database.prepare(`
      SELECT ordinal, event_id, event_json FROM work_audit_outbox
      WHERE delivered = 0 ORDER BY ordinal ASC
      ${limit === undefined ? "" : "LIMIT ?"}
    `);
    const rows = limit === undefined ? statement.all() : statement.all(limit);
    return readableAuditEvents(DamagedEntryKind.WorkAuditEvent, rows, (row) => {
      const event = decodeStoredAuditEvent(row.event_json);
      if (event.eventId !== row.event_id) throw new WorkRepositoryIntegrityError("a stored audit event disagrees with its key");
      return { ordinal: requirePositiveSafeInteger(row.ordinal, "outbox ordinal"), event };
    }, isStoredWorkDamage);
  }

  async acknowledgeAuditEvent(eventId: string): Promise<void> {
    const changed = this.#database.prepare(`
      UPDATE work_audit_outbox SET delivered = 1 WHERE event_id = ?
    `).run(requireString(eventId, "eventId")).changes;
    if (changed > 1) throw new WorkRepositoryIntegrityError("audit acknowledgement changed multiple rows");
  }

  async close(): Promise<void> {
    if (this.#database.isOpen) this.#database.close();
  }

  #transaction<T>(run: () => T): T {
    const nested = this.#database.isTransaction;
    if (!nested) this.#database.exec("BEGIN IMMEDIATE");
    try {
      const result = run();
      if (!nested) this.#database.exec("COMMIT");
      return result;
    } catch (error: unknown) {
      if (!nested && this.#database.isTransaction) this.#database.exec("ROLLBACK");
      throw error;
    }
  }

  #claimRow(task: WorkTaskReference): Record<string, SQLOutputValue> | undefined {
    return exactRows(this.#database.prepare(`
      SELECT claim_generation, actor_id FROM work_claims
      WHERE hosting_process_instance_id = ? AND task_process_instance_id = ?
        AND element_id = ? AND activation = ?
    `), ...taskKey(task))[0];
  }

  #upsertClaim(task: WorkTaskReference, generation: number, actorId: string | null): void {
    this.#database.prepare(`
      INSERT INTO work_claims (
        hosting_process_instance_id, task_process_instance_id, element_id,
        activation, claim_generation, actor_id
      ) VALUES (?, ?, ?, ?, ?, ?)
      ON CONFLICT (hosting_process_instance_id, task_process_instance_id, element_id, activation)
      DO UPDATE SET claim_generation = excluded.claim_generation, actor_id = excluded.actor_id
    `).run(...taskKey(task), generation, actorId);
  }

  #readAction(actionId: string): Record<string, SQLOutputValue> | undefined {
    return this.#database.prepare(`SELECT * FROM work_actions WHERE action_id = ?`).get(actionId);
  }

  #readCompletionAction(actionId: string): Record<string, SQLOutputValue> | undefined {
    return this.#database.prepare(`
      SELECT
        CAST(action_id AS BLOB) AS action_id,
        CAST(actor_id AS BLOB) AS actor_id,
        CAST(hosting_process_instance_id AS BLOB) AS hosting_process_instance_id,
        CAST(task_process_instance_id AS BLOB) AS task_process_instance_id,
        CAST(element_id AS BLOB) AS element_id,
        activation,
        claim_generation,
        binding_json,
        state,
        result_json
      FROM work_completions WHERE action_id = ?
    `).get(actionId);
  }

  #insertAction(actionId: string, kind: string, actorId: string, task: WorkTaskReference, generation: number, result: unknown): void {
    this.#database.prepare(`
      INSERT INTO work_actions (
        action_id, action_kind, actor_id, hosting_process_instance_id,
        task_process_instance_id, element_id, activation, input_generation, result_json
      ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
    `).run(actionId, kind, actorId, ...taskKey(task), generation, JSON.stringify(result));
  }

  #outbox(event: WorkAuditEvent): void {
    const exact = snapshotAuditEvent(event);
    const encoded = JSON.stringify(exact);
    const existing = this.#database.prepare(`
      SELECT event_json FROM work_audit_outbox WHERE event_id = ?
    `).get(exact.eventId);
    if (existing !== undefined) {
      if (requireString(existing.event_json, "stored event_json") !== encoded) {
        throw new WorkRepositoryIntegrityError(`audit event ${exact.eventId} conflicts`);
      }
      return;
    }
    const logical = this.#database.prepare(`
      SELECT event_json FROM work_audit_outbox
      WHERE action_id = ? AND action_outcome = ?
    `).get(exact.action.actionId, exact.action.outcome);
    if (logical !== undefined) {
      const retained = decodeStoredAuditEvent(logical.event_json);
      if (!isToldBy(retained, exact)) {
        throw new WorkRepositoryIntegrityError(
          `audit outcome ${exact.action.actionId}/${exact.action.outcome} conflicts`,
        );
      }
      return;
    }
    this.#database.prepare(`
      INSERT INTO work_audit_outbox (
        event_id, action_id, action_outcome, event_json, delivered
      ) VALUES (?, ?, ?, ?, 0)
    `).run(exact.eventId, exact.action.actionId, exact.action.outcome, encoded);
  }
}

function decodeCompletionRow(row: Record<string, SQLOutputValue>): StoredWorkCompletionAction {
  const action = decodeStoredCompletionAction(
    row.binding_json,
    row.state,
    row.result_json,
  );
  const { action_id, actor_id, hosting_process_instance_id, task_process_instance_id, element_id } = withExactTexts(
    row, "action_id", "actor_id", "hosting_process_instance_id", "task_process_instance_id", "element_id",
  );
  requireCompletionColumns(action.binding, {
    action_id,
    actor_id,
    hosting_process_instance_id,
    task_process_instance_id,
    element_id,
    activation: row.activation,
    claim_generation: row.claim_generation,
  });
  return action;
}

function decodeActionRow(
  row: Record<string, SQLOutputValue>,
): StoredWorkClaimReleaseAction {
  return decodeStoredClaimReleaseAction(
    row.action_id,
    row.action_kind,
    row.actor_id,
    row.hosting_process_instance_id,
    row.task_process_instance_id,
    row.element_id,
    row.activation,
    row.input_generation,
    row.result_json,
  );
}

type UnreadableRegistration = Readonly<{ processInstanceId: string; cause: unknown }>;

function decodeRegistrationRow(processInstanceId: string, row: Record<string, SQLOutputValue>): WorkProcessRegistration {
  const instance = decodeStoredPublicInstance(row.public_instance_json);
  if (instance.processInstanceId !== processInstanceId) throw new WorkRepositoryIntegrityError("stored Process identity disagrees with key");
  return {
    instance,
    locator: requireString(row.work_locator, "work_locator"),
    observation: requireObservation(row.observation),
  };
}

function readClaim(row: Record<string, SQLOutputValue> | undefined): WorkClaimSnapshot {
  if (row === undefined) return { claimGeneration: 0, claim: null };
  const generation = requireNonnegativeSafeInteger(row.claim_generation, "claim_generation");
  const actorId = row.actor_id;
  return {
    claimGeneration: generation,
    claim: actorId === null ? null : { actorId: requireString(actorId, "actor_id"), generation },
  };
}

function taskKey(task: WorkTaskReference): [string, string, string, number] {
  return [task.hostingProcessInstanceId, task.taskId.processInstanceId, task.taskId.elementId, task.taskId.activation];
}

function isUniqueConstraint(error: unknown): boolean {
  return error instanceof Error && /UNIQUE constraint failed/u.test(error.message);
}
