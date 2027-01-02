import type {
  AuthorizedIncidentActor,
  BoundHeldStepRelease,
  BoundIncidentAction,
  BoundInstanceCancellation,
  CancelInstanceInteraction,
  IncidentActionBinding,
  IncidentActionRecoveryRepository,
  IncidentActionRepository,
  IncidentActionRequest,
  IncidentActionResult,
  IncidentAuditEvent,
  IncidentAuditEventFactory,
  IncidentMutationResult,
  IncidentOperationStimulus,
  IncidentOperationsGateway,
  StoredIncidentAction,
} from "./incident-contracts.js";
import { withoutPerson } from "@bpmn-lean/platform-contracts";
import type { InPersonsTime } from "@bpmn-lean/platform-contracts";
import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { answerOrSilence, answerWithinAttempt, deliverBesideAction, guardedFailureReport } from "@bpmn-lean/platform-recovery-runtime";
import type { FailureReport, RecoveryCause, RecoveryHandlerContext } from "@bpmn-lean/platform-recovery-runtime";
import { OperateIncidentIntegrityError } from "./incident-contracts.js";
import type { IncidentAggregationService } from "./incident-aggregation-service.js";
import type { IncidentActionAuditOutboxService } from "./incident-audit-outbox-service.js";
import { incidentIdsEqual } from "./incident-subjects.js";
import type { PublishedInteraction } from "./incident-subjects.js";
import {
  auditSubject,
  requireNonemptyString,
  sameJson,
  snapshotAuditEvent,
  snapshotIncidentActionRequest,
  snapshotObservationResult,
} from "./incident-values.js";

export type IncidentMutationAggregation = Pick<
  IncidentAggregationService,
  "publishedSubject" | "registration"
>;

export const IncidentMutationDeliveryMode = Object.freeze({
  Immediate: "immediate",
  BackgroundRecovery: "backgroundRecovery",
} as const);

export type IncidentMutationDeliveryMode =
  typeof IncidentMutationDeliveryMode[keyof typeof IncidentMutationDeliveryMode];

export type IncidentMutationServiceOptions = Readonly<{
  aggregation: IncidentMutationAggregation;
  repository: IncidentActionRepository;
  gateway: Pick<IncidentOperationsGateway, "observeIncidents" | "submitIncidentOperation" | "releaseHeldStep" | "cancelInstance">;
  outbox: Pick<IncidentActionAuditOutboxService, "reconcileAll">;
  auditEvents: IncidentAuditEventFactory;
  recovery?: IncidentActionRecoveryRepository;
  deliveryMode?: IncidentMutationDeliveryMode;
  /** Ends the wait of the person who acts. Absent where nobody waits. */
  inPersonsTime?: InPersonsTime;
  /** Told why the engine gave no answer to a request, which the action records only as `indeterminate`. */
  reportFailure: FailureReport;
  /** Whether an operator released the instance, which the engine did not know: it is asked for no more, and nobody learns what became of the action. */
  isReleased?(processInstanceId: string): Promise<boolean>;
  /** Throws `InstanceDeletedError` where the instance ended and its data was deleted. Nothing is stored for it then, not even that somebody asked again. */
  refuseDeleted?(processInstanceId: string): Promise<void>;
}>;

/** The part of a recovery attempt that bounds how long the engine is asked. */
export type IncidentActionRecoveryAttempt = Pick<RecoveryHandlerContext, "deadlineEpochMs">;

/**
 * `submission` applies the step to `submitting` before it `continue`s to the engine, both under one lease: an attempt
 * that ended after the step would lose the count by which an `undecided` action waits longer.
 */
export type IncidentActionRecoveryResult =
  | Readonly<{
      kind: "submission";
      apply: (session: PostgresqlSession) => Promise<void>;
      continue: () => Promise<IncidentActionRecoveryResult>;
    }>
  | Readonly<{
      kind: "complete" | "undecided";
      apply: (session: PostgresqlSession) => Promise<void>;
      cause: RecoveryCause;
    }>;

/** What is known of the submissions of one action before the present one. */
const EarlierSubmission = Object.freeze({
  None: "none",
  Uncertain: "uncertain",
} as const);

type EarlierSubmission = typeof EarlierSubmission[keyof typeof EarlierSubmission];

type IncidentActionRefusal = Extract<IncidentActionResult, { state: "rejected" }>["engineResult"];

type IncidentMutationSuccess = Extract<IncidentMutationResult, { kind: "result" }>;

const unknownInstance = "unknownInstance";

/** Coordinates the durable exact binding of an action with its audit event, the delivery of the events in local mode, and Product 1 submission. */
export class IncidentMutationService {
  readonly #options: IncidentMutationServiceOptions;
  readonly #reportFailure: FailureReport;
  readonly #active = new Map<string, Promise<IncidentMutationSuccess>>();

  constructor(options: IncidentMutationServiceOptions) {
    this.#options = options;
    this.#reportFailure = guardedFailureReport(options.reportFailure);
  }

  async submitAuthorized(
    actor: AuthorizedIncidentActor,
    actionIdValue: string,
    interactionValue: IncidentActionRequest,
  ): Promise<IncidentMutationResult> {
    const actorId = requireNonemptyString(actor.actorId, "actorId");
    const actionId = requireNonemptyString(actionIdValue, "actionId");
    const interaction = snapshotIncidentActionRequest(interactionValue);
    const retained = await this.#options.repository.get(actionId);
    if (retained !== null) {
      if (retained.binding.actorId !== actorId) return { kind: "forbidden" };
      if (!sameJson(retained.binding.interaction, interaction)) {
        return { kind: "conflict" };
      }
      await this.#options.refuseDeleted?.(retained.binding.hostingInstance.processInstanceId);
      return this.#requestedResult(retained);
    }

    const subject = interaction.kind === "cancelInstance"
      ? await this.#instanceSubject(interaction)
      : await this.#publishedSubject(interaction);
    if (subject === unknownInstance) return { kind: "notFound" };
    if (subject === null) return { kind: "conflict" };
    const binding: IncidentActionBinding = { actionId, actorId, ...subject };
    const reservation = await this.#options.repository.reserve(
      binding,
      this.#audit(binding, "reserved"),
    );
    switch (reservation.kind) {
      case "forbidden":
      case "conflict":
        return { kind: reservation.kind };
      case "cancelUnderway":
        this.#takeCancellationsFurther(reservation.cancellations);
        return { kind: "cancelUnderway" };
      case "reserved":
      case "retained":
        return this.#requestedResult(reservation.action);
    }
  }

  /** The incident or held step that `interaction` names, `null` where none such stands. */
  async #publishedSubject(interaction: PublishedInteraction) {
    const published = await this.#options.aggregation.publishedSubject(interaction);
    if (published === null) return null;
    const { registration: { instance, locator }, subject } = published;
    return { hostingInstance: structuredClone(instance), locator, ...subject };
  }

  /**
   * The registered instance itself, `null` where it is known to be over; one that is not registered may still run. No snapshot is read, so an instance whose
   * incidents cannot be read is cancelled too; one that ended unnoticed is answered by the engine.
   */
  async #instanceSubject(interaction: CancelInstanceInteraction) {
    const registration = await this.#options.aggregation.registration(interaction.processInstanceId);
    if (registration === null) {
      await this.#options.refuseDeleted?.(interaction.processInstanceId);
      return unknownInstance;
    }
    if (registration.observation === "closed") return null;
    return { hostingInstance: registration.instance, locator: registration.locator, interaction };
  }

  async #requestedResult(
    action: StoredIncidentAction,
  ): Promise<IncidentMutationSuccess> {
    switch (this.#options.deliveryMode ?? IncidentMutationDeliveryMode.Immediate) {
      case IncidentMutationDeliveryMode.Immediate:
        return await this.#inTime(action.binding, async () => {
          try {
            return await this.#advance(action.binding.actionId);
          } finally {
            // Once, for all events of the action: while the history's file is locked, each delivery holds up the whole local server.
            await this.deliverEvents();
          }
        });
      case IncidentMutationDeliveryMode.BackgroundRecovery:
        switch (action.state) {
          case "committed":
          case "rejected":
          case "outcomeUnknown":
            return { kind: "result", result: requireResult(action) };
          case "reserved":
          case "submitting":
          case "indeterminate":
            return { kind: "result", result: indeterminateResult(action.binding) };
        }
    }
  }

  /**
   * Asks the engine again for cancellations that hold an action back. Without recovery Workers nobody else does before the server starts anew, and the page
   * that sent one may be gone, so the action would be declined all that time. Its sender does not wait for it.
   */
  #takeCancellationsFurther(actionIds: readonly string[]): void {
    switch (this.#options.deliveryMode ?? IncidentMutationDeliveryMode.Immediate) {
      case IncidentMutationDeliveryMode.BackgroundRecovery:
        return;
      case IncidentMutationDeliveryMode.Immediate:
        void Promise.all(actionIds.map(async (actionId) => await this.#advance(actionId).catch(this.#reportFailure))).then(async () => { await this.deliverEvents(); });
    }
  }

  /** What `submit` comes to, or that its end is open once the person must be told something: it is stored, goes on and records its end by itself. */
  async #inTime(binding: IncidentActionBinding, submit: () => Promise<IncidentMutationSuccess>): Promise<IncidentMutationSuccess> {
    let isTold = false;
    return await (this.#options.inPersonsTime ?? withoutPerson)(async () => {
      try {
        return await submit();
      } catch (error: unknown) {
        if (isTold) this.#reportFailure(error);
        throw error;
      }
    }, () => {
      isTold = true;
      return { kind: "result", result: indeterminateResult(binding) };
    });
  }

  /** Delivers the events that wait, whatever becomes of it. */
  async deliverEvents(): Promise<void> {
    await deliverBesideAction(this.#options.outbox, this.#reportFailure);
  }

  /**
   * Takes an open action further after a restart; its caller delivers the events. One that was only reserved was never sent, though the page told its
   * user that the platform would.
   */
  async reconcileRetained(actionId: string): Promise<IncidentMutationResult> {
    return this.#advance(actionId);
  }

  /** Prepares one lease-fenced shared-worker step without mutating PostgreSQL. */
  async prepareRecoveryCandidate(
    actionIdValue: string,
    attempt: IncidentActionRecoveryAttempt,
  ): Promise<IncidentActionRecoveryResult> {
    return this.#prepareRecovery(
      requireNonemptyString(actionIdValue, "actionId"),
      attempt,
      EarlierSubmission.Uncertain,
    );
  }

  async #prepareRecovery(
    actionId: string,
    attempt: IncidentActionRecoveryAttempt,
    earlier: EarlierSubmission,
  ): Promise<IncidentActionRecoveryResult> {
    const retained = await this.#options.repository.get(actionId);
    if (retained === null) return completeWithoutMutation();
    switch (retained.state) {
      case "committed":
      case "rejected":
      case "outcomeUnknown":
        return completeWithoutMutation();
      case "reserved":
      case "submitting":
      case "indeterminate":
        break;
    }
    const recovery = this.#requireRecovery();
    switch (retained.state) {
      case "reserved":
      case "indeterminate": {
        let moved = false;
        return {
          kind: "submission",
          apply: async (session) => {
            moved = await recovery.applyRecoverySubmission(session, retained);
          },
          continue: () => this.#prepareRecovery(
            actionId,
            attempt,
            moved && retained.state === "reserved" ? EarlierSubmission.None : EarlierSubmission.Uncertain,
          ),
        };
      }
      case "submitting": {
        const { result, cause } = await this.#requestOutcome(retained.binding, earlier, attempt);
        const auditEvent = snapshotAuditEvent(
          this.#audit(retained.binding, result.state),
        );
        return {
          kind: result.state === "indeterminate" ? "undecided" : "complete",
          cause,
          apply: async (session) => {
            await recovery.applyRecoveryOutcome(
              session,
              retained,
              result,
              auditEvent,
            );
          },
        };
      }
    }
  }

  /** Takes an action as far as the engine answers. Requests that meet share one submission, so each knows what went before. */
  #advance(actionId: string): Promise<IncidentMutationSuccess> {
    const active = this.#active.get(actionId);
    if (active !== undefined) return active;
    const tracked = this.#advanceOwned(actionId).finally(() => {
      if (this.#active.get(actionId) === tracked) this.#active.delete(actionId);
    });
    this.#active.set(actionId, tracked);
    return tracked;
  }

  async #advanceOwned(actionId: string): Promise<IncidentMutationSuccess> {
    const action = await this.#options.repository.get(actionId);
    if (action?.binding.actionId !== actionId) {
      throw new OperateIncidentIntegrityError("incident action is not stored under its own identity");
    }
    switch (action.state) {
      case "committed":
      case "rejected":
      case "outcomeUnknown":
        return { kind: "result", result: requireResult(action) };
      case "submitting":
        return this.#submitOwned(action.binding, EarlierSubmission.Uncertain);
      case "reserved":
      case "indeterminate":
        break;
    }
    const submission = await this.#options.repository.beginSubmission(actionId, action.binding);
    switch (submission.kind) {
      case "conflict":
        throw new OperateIncidentIntegrityError("incident action changed before submission");
      case "acquired":
        return this.#submitOwned(
          submission.action.binding,
          submission.from === "reserved" ? EarlierSubmission.None : EarlierSubmission.Uncertain,
        );
      case "retained":
        switch (submission.action.state) {
          case "committed":
          case "rejected":
          case "outcomeUnknown":
            return { kind: "result", result: requireResult(submission.action) };
          case "submitting":
            return this.#submitOwned(submission.action.binding, EarlierSubmission.Uncertain);
          case "reserved":
          case "indeterminate":
            throw new OperateIncidentIntegrityError("incident action retained an impossible submission state");
        }
    }
  }

  async #submitOwned(
    binding: IncidentActionBinding,
    earlier: EarlierSubmission,
  ): Promise<IncidentMutationSuccess> {
    const { result, cause } = await this.#requestOutcome(binding, earlier);
    if (cause !== null) this.#reportFailure(cause.error);
    const recorded = await this.#options.repository.recordOutcome(
      binding,
      result,
      this.#audit(binding, result.state),
    );
    switch (recorded.kind) {
      case "conflict":
        throw new OperateIncidentIntegrityError("incident action outcome conflicted");
      case "recorded":
      case "retained":
        return { kind: "result", result: requireResult(recorded.action) };
    }
  }

  /**
   * A refusal tells how the first and only submission ended. After an uncertain one it tells only that the engine does not
   * remember a commit: its memory of an instance's inputs is bounded, so the earlier submission may still have committed. Only
   * of a Cancel can the instance itself tell more.
   */
  async #requestOutcome(
    binding: IncidentActionBinding,
    earlier: EarlierSubmission,
    attempt?: IncidentActionRecoveryAttempt,
  ): Promise<Readonly<{ result: IncidentActionResult; cause: RecoveryCause }>> {
    const ask = (sendBeforeEpochMs: number) => {
      if ("incident" in binding) return this.#submit(binding, sendBeforeEpochMs);
      return isCancellation(binding) ? this.#cancel(binding, sendBeforeEpochMs) : this.#release(binding, sendBeforeEpochMs);
    };
    try {
      if (await this.#options.isReleased?.(binding.hostingInstance.processInstanceId) === true) {
        return { result: { state: "outcomeUnknown", actionId: binding.actionId, interaction: structuredClone(binding.interaction) }, cause: null };
      }
      // No limit: a user's request has the action for no stated time, and whoever takes it over expects a late one (`EarlierSubmission`).
      const result = attempt === undefined ? await ask(Infinity) : await answerWithinAttempt(ask, attempt);
      return {
        result: result.state === "rejected" && earlier === EarlierSubmission.Uncertain && !await this.#hasCancelledNothing(binding, result.engineResult, attempt)
          ? { state: "outcomeUnknown", actionId: result.actionId, interaction: result.interaction }
          : result,
        cause: null,
      };
    } catch (error: unknown) {
      return { result: indeterminateResult(binding), cause: { error } };
    }
  }

  /**
   * Whether the engine itself shows that no submission of this Cancel was carried out or ever will be: the instance runs, which a
   * Cancel would have ended, and the incident that it names is over and never comes back. Throws where the instance gives no answer
   * at all, which decides nothing, so the action stays open and is looked at again after the next refusal. A repeat is refused
   * without this question once the instance has ended, so at the latest then it is decided.
   */
  async #hasCancelledNothing(binding: IncidentActionBinding, refusal: IncidentActionRefusal, attempt?: IncidentActionRecoveryAttempt): Promise<boolean> {
    if (binding.interaction.kind !== "cancelIncidentProcess" || refusal.kind !== "semantic") return false;
    const { locator, hostingInstance: { processInstanceId }, interaction: { incidentId } } = binding;
    const look = () => this.#options.gateway.observeIncidents({ locator, hostingProcessInstanceId: processInstanceId });
    const answer = attempt === undefined ? await answerOrSilence(look) : await answerWithinAttempt(look, attempt);
    let observed: ReturnType<typeof snapshotObservationResult> | null;
    try {
      observed = answer === null ? null : snapshotObservationResult(answer, processInstanceId);
    } catch (error: unknown) {
      this.#reportFailure(error);
      return false;
    }
    if (observed === null || observed.status === "unavailable") throw new Error("the instance did not say whether a refused Cancel had cancelled it");
    const { effectId } = incidentId;
    return observed.status === "observed" && !observed.incidents.some(({ incident }) => incidentIdsEqual(incident.id, incidentId)) &&
      !observed.unsupportedIncidents.some((entry) => entry.processInstanceId === effectId.processInstanceId && entry.elementId === effectId.elementId);
  }

  async #submit(binding: BoundIncidentAction, sendBeforeEpochMs: number): Promise<IncidentActionResult> {
    return classifyEngineResult(await this.#options.gateway.submitIncidentOperation({
      locator: binding.locator,
      hostingProcessInstanceId: binding.hostingInstance.processInstanceId,
      stimulus: stimulusFor(binding),
    }, sendBeforeEpochMs), binding);
  }

  async #release(binding: BoundHeldStepRelease, sendBeforeEpochMs: number): Promise<IncidentActionResult> {
    return classifyReleaseResult(await this.#options.gateway.releaseHeldStep({
      locator: binding.locator,
      hostingProcessInstanceId: binding.hostingInstance.processInstanceId,
      commandId: binding.actionId,
      heldStepId: structuredClone(binding.interaction.heldStepId),
    }, sendBeforeEpochMs), binding);
  }

  async #cancel(binding: BoundInstanceCancellation, sendBeforeEpochMs: number): Promise<IncidentActionResult> {
    return classifyEngineResult(await this.#options.gateway.cancelInstance({
      locator: binding.locator,
      hostingProcessInstanceId: binding.hostingInstance.processInstanceId,
      commandId: binding.actionId,
    }, sendBeforeEpochMs), binding);
  }

  #requireRecovery(): IncidentActionRecoveryRepository {
    if (this.#options.recovery === undefined) {
      throw new OperateIncidentIntegrityError(
        "incident-action recovery repository is not configured",
      );
    }
    return this.#options.recovery;
  }

  #audit(
    binding: IncidentActionBinding,
    outcome: IncidentAuditEvent["outcome"],
  ): IncidentAuditEvent {
    return this.#options.auditEvents.create({
      actorId: binding.actorId,
      hostingProcessInstanceId: binding.hostingInstance.processInstanceId,
      ...structuredClone(auditSubject(binding)),
      actionId: binding.actionId,
      outcome,
    });
  }
}

function completeWithoutMutation(): IncidentActionRecoveryResult {
  return { kind: "complete", apply: async () => undefined, cause: null };
}

/** What of the snapshot `interaction` names exactly, with the instance that hosts it. */
function isCancellation(binding: BoundHeldStepRelease | BoundInstanceCancellation): binding is BoundInstanceCancellation {
  return binding.interaction.kind === "cancelInstance";
}

function stimulusFor(binding: BoundIncidentAction): IncidentOperationStimulus {
  switch (binding.interaction.kind) {
    case "retryIncident":
      return {
        kind: "retryIncident",
        commandId: binding.actionId,
        incidentId: structuredClone(binding.interaction.incidentId),
      };
    case "cancelIncidentProcess":
      return {
        kind: "cancelIncidentProcess",
        commandId: binding.actionId,
        processInstanceId: binding.interaction.processInstanceId,
        incidentId: structuredClone(binding.interaction.incidentId),
      };
  }
}

function classifyEngineResult(
  value: unknown,
  binding: IncidentActionBinding,
): IncidentActionResult {
  if (!isRecord(value) || value.commandId !== binding.actionId || typeof value.kind !== "string") {
    return indeterminateResult(binding);
  }
  switch (value.kind) {
    case "semantic":
      // The public result names the outcome class and not the engine's refusal code.
      if (!hasOnlyKeys(value, ["kind", "commandId", "outcome", "code"]) ||
          (value.code !== null && typeof value.code !== "string")) {
        return indeterminateResult(binding);
      }
      switch (value.outcome) {
        case "committed":
          return {
            state: "committed",
            actionId: binding.actionId,
            interaction: structuredClone(binding.interaction),
          };
        case "rolledBack":
        case "rejected":
        case "semanticFailure":
        case "unsupported":
          return {
            state: "rejected",
            actionId: binding.actionId,
            interaction: structuredClone(binding.interaction),
            engineResult: { kind: "semantic", outcome: value.outcome },
          };
        default:
          return indeterminateResult(binding);
      }
    case "tooManyOpenSteps":
      return binding.interaction.kind === "cancelInstance" && hasOnlyKeys(value, ["kind", "commandId"])
        ? {
            state: "rejected",
            actionId: binding.actionId,
            interaction: structuredClone(binding.interaction),
            engineResult: { kind: "tooManyOpenSteps" },
          }
        : indeterminateResult(binding);
    case "processClosed":
      return classifyClosedProcess(value, binding);
    // A full instance took nothing, but recovery submits an open action again without being asked, while a rejection would end it.
    case "notTaken":
    default:
      return indeterminateResult(binding);
  }
}

/**
 * What the engine's answer to a release proves. A refused release was never taken and would be refused alike again, so it
 * ends the action instead of being sent for ever. Of the others only that the hold is over and that the Process closed do.
 */
function classifyReleaseResult(value: unknown, binding: IncidentActionBinding): IncidentActionResult {
  if (!isRecord(value) || value.commandId !== binding.actionId) return indeterminateResult(binding);
  const of = { actionId: binding.actionId, interaction: structuredClone(binding.interaction) };
  switch (value.kind) {
    case "released":
      return hasOnlyKeys(value, ["kind", "commandId", "revision"]) ? { state: "committed", ...of } : indeterminateResult(binding);
    case "over":
      return hasOnlyKeys(value, ["kind", "commandId"])
        ? { state: "rejected", ...of, engineResult: { kind: "heldStepOver" } }
        : indeterminateResult(binding);
    case "refused":
      return hasOnlyKeys(value, ["kind", "commandId", "code"]) && typeof value.code === "string"
        ? { state: "rejected", ...of, engineResult: { kind: "semantic", outcome: "rejected" } }
        : indeterminateResult(binding);
    case "processClosed":
      return classifyClosedProcess(value, binding);
    default:
      return indeterminateResult(binding);
  }
}

/**
 * What the end of the instance proves. The engine gives this answer only for good: of an instance that ended or was halted,
 * neither of which it takes back, and of a chain whose last Run closed without a successor; only a Temporal Reset,
 * which the host does not support, could revive one. So a last status of `running` says that the instance stopped without a BPMN end. A status that could not be read may be told to a later sending.
 */
function classifyClosedProcess(value: Record<string, unknown>, binding: IncidentActionBinding): IncidentActionResult {
  if (!hasOnlyKeys(value, ["kind", "commandId", "receipt"]) ||
      !isRecord(value.receipt) ||
      !hasOnlyKeys(value.receipt, ["processInstanceId", "status"]) ||
      value.receipt.processInstanceId !== binding.hostingInstance.processInstanceId) {
    return indeterminateResult(binding);
  }
  const { status } = value.receipt;
  const of = { actionId: binding.actionId, interaction: structuredClone(binding.interaction) };
  switch (status) {
    case "completed":
    case "cancelled":
    case "failed":
    case "terminated":
      return { state: "rejected", ...of, engineResult: { kind: "processClosed", status } };
    case "running":
      return { state: "rejected", ...of, engineResult: { kind: "processStopped" } };
    default:
      return indeterminateResult(binding);
  }
}

function indeterminateResult(binding: IncidentActionBinding): IncidentActionResult {
  return {
    state: "indeterminate",
    actionId: binding.actionId,
    interaction: structuredClone(binding.interaction),
  };
}

function requireResult(action: StoredIncidentAction): IncidentActionResult {
  if (action.result === null) {
    throw new OperateIncidentIntegrityError("terminal incident action has no result");
  }
  return structuredClone(action.result);
}

function isRecord(value: unknown): value is Record<string, unknown> {
  return typeof value === "object" && value !== null && !Array.isArray(value);
}

function hasOnlyKeys(value: Record<string, unknown>, keys: readonly string[]): boolean {
  const actual = Object.keys(value).toSorted();
  const expected = [...keys].toSorted();
  return actual.length === expected.length && actual.every((key, index) => key === expected[index]);
}
