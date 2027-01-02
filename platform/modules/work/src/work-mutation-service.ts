import { deliverBesideAction } from "@bpmn-lean/platform-recovery-runtime";
import type {
  PublicWorkTaskId,
  WorkAuditAction,
  WorkAuditEvent,
  WorkClaimRequest,
  WorkClaimResult,
  WorkCompletionRequest,
  WorkCompletionResult,
  WorkFreeRequest,
  WorkReleaseRequest,
  WorkReleaseResult,
} from "@bpmn-lean/platform-contracts";
import type { ActorResolver, OperationsAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";

import type {
  StoredWorkClaimReleaseAction,
  WorkAuditEventFactory,
  WorkClaimTransitionInput,
  WorkClaimTransitionResult,
  WorkReleaseTransitionInput,
  WorkReleaseTransitionResult,
  WorkTaskReference,
} from "./work-contracts.js";
import {
  WorkCompletionService,
} from "./work-completion-service.js";
import type {
  WorkCompletionServiceOptions,
  WorkCompletionServiceResult,
} from "./work-completion-service.js";
import type {
  SystemWorkTask,
  WorkTaskAccess,
  WorkTaskReader,
} from "./work-service.js";
import { holdingOf, requireClaimOverseer } from "./work-task-projection.js";

export type WorkClaimServiceResult =
  | Readonly<{ kind: "claimed" | "idempotent"; result: WorkClaimResult }>
  | Readonly<{ kind: "conflict" | "notFound" }>;

export type WorkReleaseServiceResult =
  | Readonly<{ kind: "released" | "idempotent"; result: WorkReleaseResult }>
  | Readonly<{ kind: "completionUnderway" | "conflict" | "notFound" }>;

export type { WorkCompletionServiceResult } from "./work-completion-service.js";
export type {
  WorkAuditEventFactory,
  WorkAuditEventSeed,
} from "./work-contracts.js";

type WorkMutationRepository = Readonly<{
  getClaimReleaseAction(actionId: string): Promise<StoredWorkClaimReleaseAction | null>;
  claimTask(input: WorkClaimTransitionInput): Promise<WorkClaimTransitionResult>;
  releaseTask(input: WorkReleaseTransitionInput): Promise<WorkReleaseTransitionResult>;
}> & WorkCompletionServiceOptions["repository"];

type WorkMutationServiceOptions = Omit<
  WorkCompletionServiceOptions,
  "actors" | "repository" | "work"
> & Readonly<{
  work: WorkTaskAccess & WorkTaskReader;
  actors: ActorResolver;
  operationsAuthorization: Pick<OperationsAuthorizationPolicy, "decide">;
  repository: WorkMutationRepository;
}>;

export class WorkMutationIntegrityError extends Error {
  constructor(message: string) {
    super(message);
    this.name = "WorkMutationIntegrityError";
  }
}

/** Coordinates claim/release policy and delegates completion to its cohesive owner. */
export class WorkMutationService {
  readonly #completion: WorkCompletionService;

  constructor(private readonly options: WorkMutationServiceOptions) {
    this.#completion = new WorkCompletionService(options);
  }

  /** Delivers the events that wait, whatever becomes of it. */
  async deliverEvents(): Promise<void> {
    await deliverBesideAction(this.options.outbox, this.options.reportFailure);
  }

  async claimTask(
    taskId: PublicWorkTaskId,
    request: WorkClaimRequest,
  ): Promise<WorkClaimServiceResult> {
    const actorId = this.options.actors.resolveActor().id;
    const retained = await this.options.repository.getClaimReleaseAction(request.actionId);
    if (retained !== null) {
      if (retained.binding.actorId !== actorId) return { kind: "notFound" };
      await this.options.refuseDeleted?.(retained.binding.task.hostingProcessInstanceId);
      return this.#claim(actorId, taskReferenceForRetained(retained, taskId), request);
    }
    const visible = await this.options.work.findVisibleTask(structuredClone(taskId));
    if (visible === null) return { kind: "notFound" };
    return this.#claim(actorId, referenceFor(visible), request, visible.task.namedPerson);
  }

  async releaseTask(
    taskId: PublicWorkTaskId,
    request: WorkReleaseRequest,
  ): Promise<WorkReleaseServiceResult> {
    const actorId = this.options.actors.resolveActor().id;
    const retained = await this.options.repository.getClaimReleaseAction(request.actionId);
    if (retained !== null) {
      if (retained.binding.actorId !== actorId) return { kind: "notFound" };
      await this.options.refuseDeleted?.(retained.binding.task.hostingProcessInstanceId);
      return this.#release(actorId, taskReferenceForRetained(retained, taskId), request);
    }
    const visible = await this.options.work.findVisibleTask(structuredClone(taskId));
    if (visible === null || holdingOf(visible).claim === null) return { kind: "notFound" };
    return this.#release(actorId, referenceFor(visible), request, { namedPerson: visible.task.namedPerson });
  }

  /**
   * Takes the claim from whoever holds it, for an operator, since a person who is ill or has left cannot give it back. It is a release by
   * another actor in everything else: the same action store, the same rising generation and one event of the history, which names both.
   */
  async freeTask(actionId: string, { taskId, heldBy, generation }: WorkFreeRequest): Promise<WorkReleaseServiceResult> {
    requireClaimOverseer(this.options);
    const actorId = this.options.actors.resolveActor().id;
    const request = { actionId, generation };
    const retained = await this.options.repository.getClaimReleaseAction(actionId);
    if (retained !== null) {
      if (retained.binding.actorId !== actorId) return { kind: "notFound" };
      await this.options.refuseDeleted?.(retained.binding.task.hostingProcessInstanceId);
      return this.#release(actorId, taskReferenceForRetained(retained, taskId), request, { heldBy });
    }
    const task = await this.options.work.findTask(structuredClone(taskId));
    if (task === null || holdingOf(task).claim === null) return { kind: "notFound" };
    return this.#release(actorId, referenceFor(task), request, { heldBy, namedPerson: task.task.namedPerson });
  }

  completeTask(
    actionId: string,
    request: WorkCompletionRequest,
  ): Promise<WorkCompletionServiceResult> {
    return this.#completion.completeTask(actionId, request);
  }

  recoverCompletion(actionId: string): Promise<WorkCompletionResult | null> {
    return this.#completion.recoverCompletion(actionId);
  }

  async #claim(
    actorId: string,
    task: WorkTaskReference,
    request: WorkClaimRequest,
    namedPerson?: string,
  ): Promise<WorkClaimServiceResult> {
    const result = await this.options.repository.claimTask({
      actionId: request.actionId,
      actorId,
      task,
      namedPerson,
      expectedGeneration: request.expectedGeneration,
      audit: {
        claimed: this.#audit(actorId, task, {
          kind: "claim",
          actionId: request.actionId,
          outcome: "claimed",
        }),
        idempotent: this.#audit(actorId, task, {
          kind: "claim",
          actionId: request.actionId,
          outcome: "idempotent",
        }),
        conflict: this.#audit(actorId, task, {
          kind: "claim",
          actionId: request.actionId,
          outcome: "conflict",
        }),
      },
    });
    await this.deliverEvents();
    switch (result.kind) {
      case "claimed":
      case "idempotent":
        return result;
      case "conflict":
        return { kind: "conflict" };
      case "notFound":
        await this.options.refuseDeleted?.(task.hostingProcessInstanceId);
        return { kind: "notFound" };
    }
  }

  async #release(
    actorId: string,
    task: WorkTaskReference,
    request: WorkReleaseRequest,
    { heldBy, namedPerson }: Readonly<{ heldBy?: string; namedPerson?: string | undefined }> = {},
  ): Promise<WorkReleaseServiceResult> {
    const { actionId, generation } = request;
    const holder = heldBy === undefined ? {} : { heldBy };
    const event = (outcome: "released" | "idempotent" | "conflict") => this.#audit(actorId, task, { kind: "release", actionId, outcome, ...holder });
    const result = await this.options.repository.releaseTask({
      actionId, actorId, task, generation, namedPerson, ...holder,
      audit: { released: event("released"), idempotent: event("idempotent"), conflict: event("conflict") },
    });
    await this.deliverEvents();
    if (result.kind === "notFound") await this.options.refuseDeleted?.(task.hostingProcessInstanceId);
    return result;
  }

  #audit(
    actorId: string,
    task: WorkTaskReference,
    action: WorkAuditAction,
  ): WorkAuditEvent {
    return this.options.auditEvents.create({
      actorId,
      hostingProcessInstanceId: task.hostingProcessInstanceId,
      taskId: structuredClone(task.taskId),
      action,
    });
  }
}

function referenceFor(task: SystemWorkTask): WorkTaskReference {
  return {
    hostingProcessInstanceId: task.registration.instance.processInstanceId,
    taskId: structuredClone(task.task.id),
  };
}

function taskReferenceForRetained(
  retained: StoredWorkClaimReleaseAction,
  taskId: PublicWorkTaskId,
): WorkTaskReference {
  return {
    hostingProcessInstanceId: retained.binding.task.hostingProcessInstanceId,
    taskId: structuredClone(taskId),
  };
}
