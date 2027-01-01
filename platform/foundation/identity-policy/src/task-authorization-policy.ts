import type { DeepReadonly } from "@bpmn-lean/contract-types";

import type { ActorContext } from "./actor-context.js";

export type TaskAuthorizationFacts = DeepReadonly<{
  /** `null` where the model names no group. */
  candidateGroupId: string | null;
  claimActorId: string | null;
  /** Whom the model names for the task. */
  namedPersonId?: string | undefined;
}>;

export enum TaskAuthorizationDecision {
  Hidden = "hidden",
  VisibleClaimable = "visibleClaimable",
  VisibleClaimedByCurrentActor = "visibleClaimedByCurrentActor",
}

export enum AuditActorSelectionDecision {
  Permitted = "permitted",
  Forbidden = "forbidden",
}

/**
 * Applies the selected exact-group, self-claim, and self-audit policy. The operations group stands in where the model names no
 * group, since such a task would else wait until a program completes it or an operator cancels its instance. Whom the model names needs
 * no group for the task as long as they hold it; once it is freed, the name gives no right to it any more.
 */
export class TaskAuthorizationPolicy {
  readonly #operationsGroupId: string;

  constructor(operationsGroupId: string) {
    this.#operationsGroupId = operationsGroupId;
  }

  decideTask(
    actor: ActorContext,
    facts: TaskAuthorizationFacts,
  ): TaskAuthorizationDecision {
    const isNamedHolder = facts.claimActorId === actor.id && facts.namedPersonId === actor.id;
    if (!isNamedHolder && !actor.groups.includes(facts.candidateGroupId ?? this.#operationsGroupId)) {
      return TaskAuthorizationDecision.Hidden;
    }
    if (facts.claimActorId === null) {
      return TaskAuthorizationDecision.VisibleClaimable;
    }
    return facts.claimActorId === actor.id
      ? TaskAuthorizationDecision.VisibleClaimedByCurrentActor
      : TaskAuthorizationDecision.Hidden;
  }

  decideAuditActorSelection(
    actor: ActorContext,
    requestedActorId: string | undefined,
  ): AuditActorSelectionDecision {
    return requestedActorId === undefined || requestedActorId === actor.id
      ? AuditActorSelectionDecision.Permitted
      : AuditActorSelectionDecision.Forbidden;
  }
}

export function isTaskVisible(decision: TaskAuthorizationDecision): boolean {
  switch (decision) {
    case TaskAuthorizationDecision.Hidden:
      return false;
    case TaskAuthorizationDecision.VisibleClaimable:
    case TaskAuthorizationDecision.VisibleClaimedByCurrentActor:
      return true;
  }
}

export function isTaskClaimable(decision: TaskAuthorizationDecision): boolean {
  switch (decision) {
    case TaskAuthorizationDecision.VisibleClaimable:
      return true;
    case TaskAuthorizationDecision.Hidden:
    case TaskAuthorizationDecision.VisibleClaimedByCurrentActor:
      return false;
  }
}
