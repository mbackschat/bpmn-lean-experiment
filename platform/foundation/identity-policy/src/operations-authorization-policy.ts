import type { ActorContext } from "./actor-context.js";

export enum OperationsAuthorizationSurface {
  /** Deploying a process model with its decision files, also a lost version anew. */
  DefinitionDeployment = "definitionDeployment",
  /** Planning a start for a date, and cancelling or removing it. */
  PlannedStarts = "plannedStarts",
  /** Sending a Message to instances that wait for one; a Message that starts an instance is for everybody signed in. */
  WaitingInstanceMessages = "waitingInstanceMessages",
  IncidentList = "incidentList",
  IncidentDetail = "incidentDetail",
  IncidentAction = "incidentAction",
  IncidentAudit = "incidentAudit",
  ExecutionHistory = "executionHistory",
  ExecutionDiagram = "executionDiagram",
  ExecutionExport = "executionExport",
  FlowNodeMetrics = "flowNodeMetrics",
  OperatorAudit = "operatorAudit",
  UnsupportedTasks = "unsupportedTasks",
  /** Which tasks are claimed and by whom, and the freeing of one. */
  ClaimedTasks = "claimedTasks",
  Timers = "timers",
  UnknownInstanceList = "unknownInstanceList",
  UnknownInstanceRelease = "unknownInstanceRelease",
  BusinessKeys = "businessKeys",
  InstanceStarters = "instanceStarters",
  /** Sending a Message to an instance that waits, and seeing what became of one that another person sent. */
  Messages = "messages",
  /** Whether and after how long ended instances are deleted, and how many would go. */
  HistoryDeletion = "historyDeletion",
  HistoryDeletionChange = "historyDeletionChange",
  /** Sending a Signal, which reaches everybody who waits for it, and seeing which were sent. */
  Signals = "signals",
}

export enum OperationsAuthorizationDecision {
  Permitted = "permitted",
  Forbidden = "forbidden",
}

export class InvalidOperationsAuthorizationConfigurationError extends Error {}

/** Applies one exact configured-group rule uniformly to every Operations surface. */
export class OperationsAuthorizationPolicy {
  readonly #operationsGroupId: string;

  constructor(operationsGroupId: string) {
    if (
      typeof operationsGroupId !== "string" ||
      operationsGroupId.length === 0 ||
      !operationsGroupId.isWellFormed()
    ) {
      throw new InvalidOperationsAuthorizationConfigurationError(
        "operations group ID must be nonempty well-formed Unicode",
      );
    }
    this.#operationsGroupId = operationsGroupId;
  }

  decide(
    actor: ActorContext,
    surface: OperationsAuthorizationSurface,
  ): OperationsAuthorizationDecision {
    switch (surface) {
      case OperationsAuthorizationSurface.DefinitionDeployment:
      case OperationsAuthorizationSurface.PlannedStarts:
      case OperationsAuthorizationSurface.WaitingInstanceMessages:
      case OperationsAuthorizationSurface.IncidentList:
      case OperationsAuthorizationSurface.IncidentDetail:
      case OperationsAuthorizationSurface.IncidentAction:
      case OperationsAuthorizationSurface.IncidentAudit:
      case OperationsAuthorizationSurface.ExecutionHistory:
      case OperationsAuthorizationSurface.ExecutionDiagram:
      case OperationsAuthorizationSurface.ExecutionExport:
      case OperationsAuthorizationSurface.FlowNodeMetrics:
      case OperationsAuthorizationSurface.OperatorAudit:
      case OperationsAuthorizationSurface.UnsupportedTasks:
      case OperationsAuthorizationSurface.ClaimedTasks:
      case OperationsAuthorizationSurface.Timers:
      case OperationsAuthorizationSurface.UnknownInstanceList:
      case OperationsAuthorizationSurface.UnknownInstanceRelease:
      case OperationsAuthorizationSurface.BusinessKeys:
      case OperationsAuthorizationSurface.InstanceStarters:
      case OperationsAuthorizationSurface.Messages:
      case OperationsAuthorizationSurface.HistoryDeletion:
      case OperationsAuthorizationSurface.HistoryDeletionChange:
      case OperationsAuthorizationSurface.Signals:
        return actor.groups.includes(this.#operationsGroupId)
          ? OperationsAuthorizationDecision.Permitted
          : OperationsAuthorizationDecision.Forbidden;
    }
  }
}
