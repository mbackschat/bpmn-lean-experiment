/**
 * Kernel inputs, transcribed from `Kernel/State/Input.lean`: the inputs a host submits, the occurrence identities they
 * name and the start triggers and deliveries they carry, and the Signal broadcasts an instance hands the host to deliver to
 * the population. Part of `state.ts`, which re-exports it.
 */
import { type Bounds, type DefinitionRef, type ElementId, type FlowId, type Value } from "../il/types.js";
import { instanceText, issueNumber, type NamedRole, type OccurrenceName, roleMember, spelledRole } from "./key.js";
import { type Binding, InputTag, type Issuer, type MessageChannel, type SignalAddress } from "./wait.js";
import { type Answers, type VariableOp } from "./request.js";
/** Re-exported for `token.ts`, as Lean's `Kernel.State.Token` sees `Kernel.State.Wait` only through this module. */
export { type Binding };
/** Re-exported for `fired.ts`, as Lean's `Kernel.State.Fired` sees `Kernel.State.Key` only through `Kernel.State.Input`. */
export type { ScopeOccurrenceId } from "./key.js";

/**
 * The public identity of an occurrence: its process instance, the element, its activation number and the counter that
 * numbered it, so a Multi-Instance body and its first instance, which share element and activation, stay apart.
 */
export interface OccurrenceRef {
  readonly processInstanceId: string;
  readonly element: ElementId;
  readonly activation: number;
  /** Absent for the element's own counter (`NamedRole`), as on the wire. */
  readonly role?: NamedRole;
}

/** Lean's `OccurrenceName.toRef`: the public identity of the occurrence `name` names in a committed state. */
export function nameRef(name: OccurrenceName): OccurrenceRef {
  return {
    processInstanceId: instanceText(name.processInstanceId), element: name.element, activation: issueNumber(name.activation),
    ...roleMember(spelledRole(name)),
  };
}

// guard-exception(3): the start input's own statement of how it fired, not a second dispatch over `Trigger`.
export enum StartTriggerTag {
  None = "none",
  Timer = "timer",
  Message = "message",
  Signal = "signal",
  Condition = "condition",
}

export type StartTrigger =
  | { readonly tag: StartTriggerTag.None }
  | { readonly tag: StartTriggerTag.Timer; readonly logicalTimeMs: number }
  | { readonly tag: StartTriggerTag.Message; readonly channel: MessageChannel; readonly payload: Value | null }
  | { readonly tag: StartTriggerTag.Signal; readonly address: SignalAddress; readonly variables: readonly Binding[] }
  | { readonly tag: StartTriggerTag.Condition };

export const noStartTrigger: StartTrigger = { tag: StartTriggerTag.None };

/**
 * How a Signal delivery reached its occurrence. Only the population's fan-out builds `Broadcast`; the scenario wire and
 * every external ingress decode to `Targeted`, so no caller can set it (PC-SIGNAL-04).
 */
export enum SignalReach {
  /** A request naming one occurrence, admitted only under `signalDelivery = occurrenceTargeted` (CIB-EXT-0042). */
  Targeted = "targeted",
  /** One receiver of a broadcast or of a thrown Signal's intent, taken from the population's snapshot. */
  Broadcast = "broadcast",
  /**
   * A receiver in the thrower's own instance of a Signal thrown with `camunda:async` (R-35): an intermediate catch or an
   * Event-Based Gateway arm takes a delivery job instead (`scheduleDelivery` in `feature/subscriptions.ts`), as CIB
   * schedules one for each subscription that declares one (`EventSubscriptionEntity.java:108-121`); a boundary and an
   * Event Sub-Process start, which declare none, fire at once with the payload. Only a throw builds it.
   */
  Scheduled = "scheduled",
}

/** What a delivery delivers. An addressless Receive stays a delivery on the unspecified channel (CIB-INT-0004). */
export enum DeliveryTriggerTag { Message = "message", Signal = "signal" }

export type DeliveryTrigger =
  | { readonly tag: DeliveryTriggerTag.Message; readonly channel: MessageChannel }
  | { readonly tag: DeliveryTriggerTag.Signal; readonly address: SignalAddress; readonly reach: SignalReach };

export enum CriterionTargetTag {
  ProcessVariable = "processVariable",
  LocalVariable = "localVariable",
  BusinessKey = "businessKey",
  ProcessInstance = "processInstance",
}

export type CriterionTarget =
  | { readonly tag: CriterionTargetTag.ProcessVariable; readonly name: string }
  | { readonly tag: CriterionTargetTag.LocalVariable; readonly name: string }
  | { readonly tag: CriterionTargetTag.BusinessKey }
  | { readonly tag: CriterionTargetTag.ProcessInstance };

/**
 * One entry of an input's ranking of the Conditional items its closure finds true at one evaluation: a public element
 * identity, as an occurrence names it. Every payload carries the ranking as `conditionChoices` (`Input`).
 */
export interface ConditionChoice { readonly element: ElementId; }

/** A present null matches only a present null; an absent name matches nothing (PC-MESSAGE-08). */
export interface CorrelationMatch { readonly target: CriterionTarget; readonly expected: Value; }

/**
 * Which of an input's variable lists a mark names: its one list, whatever its form calls it, or one of the two further
 * targets of a correlation, the first of them a modification's start's too.
 */
export enum VariableTarget {
  Variables = "variables",
  LocalVariables = "localVariables",
  TriggeredScopeVariables = "triggeredScopeVariables",
}

/**
 * A variable an input sets for its transaction alone, as a typed value marked transient does in CIB
 * (`TypedValue#isTransient`): its name, the list that binds it, and in a modification the position of the instruction
 * that sets it. Every payload that sets variables carries its marks as `transients`, absent for none, which
 * `admitHeadThen` rejects until a profile selects them (`transient-variables-not-admitted`).
 */
export interface TransientMark {
  readonly name: string;
  readonly target: VariableTarget;
  readonly instruction: number | null;
}

/**
 * A Message or Signal delivered to the subscription `occurrence` names. `variables` are the delivery's own variables
 * beside its payload, which CIB installs in the receiving scope (CIB-EXT-0025); `step` rejects a non-empty list
 * (`delivery-variables-not-admitted`) unless the profile selects `DeliveryVariables.Installs`. CIB's three variable
 * targets are three lists, since one correlation may set all three (`EventHandlerImpl.java:56-70`): `variables` outward
 * from the receiving execution, `localVariables` on it, and `triggeredScopeVariables` on the scope the firing triggers;
 * where the last two land is the receiver's (`feature/subscriptions/delivery.ts#firedTargets`).
 */
export interface DeliveryInput {
  readonly occurrence: OccurrenceRef;
  readonly trigger: DeliveryTrigger;
  readonly correlation: readonly CorrelationMatch[];
  readonly payload: Value | null;
  readonly variables: readonly Binding[];
  readonly localVariables: readonly Binding[];
  readonly triggeredScopeVariables: readonly Binding[];
  /** The input's logical time (`Input.atMs`). */
  readonly atMs: number | null;
  /** The input's ranking of competing Conditional items (`Input.conditionChoices`). */
  readonly conditionChoices: readonly ConditionChoice[];
  /** The input's issuing user (`Input.issuer`). */
  readonly issuer: Issuer | null;
  /** The host's answers to the script requests of the input's closure (`Input.answers`). */
  readonly answers: Answers;
  /** The variables the input sets for its transaction alone (`TransientMark`). */
  readonly transients?: readonly TransientMark[];
}

/**
 * Lean's `SignalFiring`: what a Signal firing hands the item it fires, its delivery's trigger, payload and variables;
 * the item is the firing's own, so a throw within a closure stores no number its commit may still change (KD5).
 */
export interface SignalFiring {
  readonly trigger: DeliveryTrigger;
  readonly payload: Value | null;
  readonly variables: readonly Binding[];
}

// Inputs

/**
 * A start of an instance. `instructions` are CIB's instantiation instructions (`ProcessInstantiationBuilder#startBeforeActivity`,
 * `startAfterActivity`, `startTransition`), which start the instance at the elements they name in place of its start Event,
 * and `skipCustomListeners` and `skipIoMappings` the options of their execution (`ProcessInstantiationBuilder#execute(boolean,
 * boolean)`); CIB refuses either option without an instruction (`ProcessInstantiationBuilderImpl.java:152-156`). A restart is
 * such a start, whose instructions, variables and business key the host rebuilds from the historic instance
 * (`RestartProcessInstancesCmd.java:102-116`), so it has no input of its own. `admittedStartsFired` refuses the instructions
 * until they run (R-N1) and the options by their own codes (R-26). The three are absent when empty or unset.
 */
export interface StartInput {
  readonly instanceId: string;
  readonly startEvent: ElementId | null;
  readonly variables: readonly Binding[];
  readonly trigger: StartTrigger;
  readonly businessKey: string | null;
  /** The input's logical time (`Input.atMs`). */
  readonly atMs: number | null;
  /** The input's ranking of competing Conditional items (`Input.conditionChoices`). */
  readonly conditionChoices: readonly ConditionChoice[];
  /** The input's issuing user (`Input.issuer`). */
  readonly issuer: Issuer | null;
  /** The host's answers to the script requests of the input's closure (`Input.answers`). */
  readonly answers: Answers;
  /** The variables the input sets for its transaction alone (`TransientMark`). */
  readonly transients?: readonly TransientMark[];
  readonly instructions?: readonly ModifyInstruction[];
  readonly skipCustomListeners?: boolean;
  readonly skipIoMappings?: boolean;
}

export enum CommandActionTag {
  CompleteUserTask = "completeUserTask",
  RetryIncident = "retryIncident",
  CancelIncidentProcess = "cancelIncidentProcess",
  SetVariables = "setVariables",
  RemoveVariables = "removeVariables",
  RaiseError = "raiseError",
  RaiseEscalation = "raiseEscalation",
  Suspend = "suspend",
  Activate = "activate",
  Modify = "modify",
  SetJobDuedate = "setJobDuedate",
  RecalculateJobDuedate = "recalculateJobDuedate",
  DeleteJob = "deleteJob",
  CreateIncident = "createIncident",
  ResolveIncident = "resolveIncident",
  UpdateUserTask = "updateUserTask",
  Migrate = "migrate",
}

/**
 * Lean's `MigrationInstruction`, CIB's: the occurrences of the source definition's `source` move to the target
 * definition's `target`, and `updateEventTrigger` re-arms an Event's subscription from the target's definition.
 */
export interface MigrationInstruction {
  readonly source: ElementId;
  readonly target: ElementId;
  readonly updateEventTrigger: boolean;
}

/**
 * Lean's `MigrationPlan`: CIB's `MigrationPlan` with its execution's options, the definitions it maps from and to, its
 * instructions, the variables it sets on the instance's scope after the migration, and whether it skips custom listeners
 * and input/output mappings.
 */
export interface MigrationPlan {
  readonly source: DefinitionRef;
  readonly target: DefinitionRef;
  readonly instructions: readonly MigrationInstruction[];
  readonly variables: readonly Binding[];
  readonly skipCustomListeners: boolean;
  readonly skipIoMappings: boolean;
}

export enum UserTaskUpdateTag {
  Assign = "assign",
  Claim = "claim",
  SetOwner = "setOwner",
  Delegate = "delegate",
  Resolve = "resolve",
  SetLocals = "setLocals",
  RemoveLocals = "removeLocals",
}

/**
 * Lean's `UserTaskUpdate`: a host's change of an open User Task, each as CIB's `TaskService` call of its name: `assign` is
 * `setAssignee`, `claim` is `claim` and `null` its release, `setOwner` is `setOwner`, `delegate` is `delegateTask`,
 * `resolve` is `resolveTask` with its variables, and `setLocals` and `removeLocals` are `setVariablesLocal` and
 * `removeVariablesLocal` on the task. Only `feature/work.ts` reads it.
 */
export type UserTaskUpdate =
  | { readonly tag: UserTaskUpdateTag.Assign; readonly user: string | null }
  | { readonly tag: UserTaskUpdateTag.Claim; readonly user: string | null }
  | { readonly tag: UserTaskUpdateTag.SetOwner; readonly user: string | null }
  | { readonly tag: UserTaskUpdateTag.Delegate; readonly user: string | null }
  | { readonly tag: UserTaskUpdateTag.Resolve; readonly variables: readonly Binding[] }
  | { readonly tag: UserTaskUpdateTag.SetLocals; readonly values: readonly Binding[] }
  | { readonly tag: UserTaskUpdateTag.RemoveLocals; readonly names: readonly string[] };

export enum PlacementSiteTag { Before = "before", After = "after", Flow = "flow" }

/**
 * Where a modification or a deferred token places a begin: before an element, which enters it; after one, on its one
 * outgoing flow; or on a flow.
 */
export type PlacementSite =
  | { readonly tag: PlacementSiteTag.Before; readonly element: ElementId }
  | { readonly tag: PlacementSiteTag.After; readonly element: ElementId }
  | { readonly tag: PlacementSiteTag.Flow; readonly flow: FlowId };

export enum ModifyInstructionTag { Start = "start", Cancel = "cancel", CancelAll = "cancelAll" }

/**
 * One instruction of a modification (`CommandActionTag.Modify`). `Start` is CIB's `startBeforeActivity`,
 * `startAfterActivity` and `startTransition` with the ancestor instance they may name, its `variables` and `locals` what
 * `setVariables` and `setVariablesLocal` set on it. `Cancel` is `cancelActivityInstance` and `cancelTransitionInstance`,
 * whose job's occurrence carries the job's role. `CancelAll` is `cancelAllForActivity`: the occurrences there when the
 * instruction runs, those that earlier instructions started included, or under `current` the ones from before the
 * command, which only the modification of many instances asks for (`ProcessInstanceModificationCmd.java:114-134`).
 */
export type ModifyInstruction =
  | {
      readonly tag: ModifyInstructionTag.Start; readonly site: PlacementSite; readonly ancestor: OccurrenceRef | null;
      readonly variables: readonly Binding[]; readonly locals: readonly Binding[];
    }
  | { readonly tag: ModifyInstructionTag.Cancel; readonly occurrence: OccurrenceRef }
  | { readonly tag: ModifyInstructionTag.CancelAll; readonly element: ElementId; readonly current: boolean };

/**
 * An incident command names the incident's `generation` (`IncidentDetail.generation`) beside its occurrence, so a command
 * issued against an incident that has since been resolved or reopened is rejected rather than applied to another one. A
 * retry carries the retries CIB's `setJobRetries` sets and the due date it may move the job to; only one retry and no
 * due date are accepted (`step/inputs.ts`), since the kernel holds no job's retry count or due date (AD8).
 *
 * A variable command's `isLocal` is CIB's `setVariablesLocal`/`removeVariablesLocal` (`AbstractVariableScope.java:327-345`
 * is the non-local search): a local write targets the addressed occurrence's own scope occurrence, never a per-path frame.
 * `raiseError` and `raiseEscalation` are CIB's `TaskService.handleBpmnError`/`handleEscalation` on a User Task, which set
 * `variables` on the task's execution and then throw from it (`TaskEntity.java:1771-1805`). `command` refuses every form
 * but a current one until its stage (H3).
 *
 * `suspend` and `activate` are CIB's suspension of a process instance or a job and its reverse
 * (`RuntimeService#suspendProcessInstanceById`, `ManagementService#suspendJobById`), which `SuspensionState` records;
 * `command` refuses both until the owner scopes suspension's behaviour (O-S-2, recommended for P2).
 *
 * `modify` is CIB's modification of a process instance (`RuntimeService#createProcessInstanceModification`), its
 * instructions run in order, each to its waits; `command` refuses it until they run (R-N1). `skipCustomListeners` and
 * `skipIoMappings` are its execution's options (`ProcessInstanceModificationBuilder#execute`, `:174`), refused by their
 * own codes until their stage (R-26). `cancellationSourceExternal` is the builder's mark of an external cancellation
 * (`:143`), which CIB passes as `externallyTerminated` into each cancelled scope's `clearScope` and `deleteCascade`
 * (`ModifyProcessInstanceCmd.java:78`, `:89`): it fires the end listeners of an inactive scope execution too
 * (`PvmExecutionImpl.java:364`) and marks the history it ends externally terminated; refused by its own code until R-18
 * runs listeners.
 */
export type CommandAction =
  | { readonly tag: CommandActionTag.CompleteUserTask; readonly values: readonly Binding[] }
  | { readonly tag: CommandActionTag.RetryIncident; readonly generation: number; readonly retries: number; readonly dueMs: number | null }
  | { readonly tag: CommandActionTag.CancelIncidentProcess; readonly generation: number }
  | { readonly tag: CommandActionTag.SetVariables; readonly values: readonly Binding[]; readonly isLocal: boolean }
  | { readonly tag: CommandActionTag.RemoveVariables; readonly names: readonly string[]; readonly isLocal: boolean }
  | { readonly tag: CommandActionTag.RaiseError; readonly code: string; readonly message: string | null; readonly variables: readonly Binding[] }
  | { readonly tag: CommandActionTag.RaiseEscalation; readonly code: string; readonly variables: readonly Binding[] }
  | { readonly tag: CommandActionTag.Suspend }
  | { readonly tag: CommandActionTag.Activate }
  | {
    readonly tag: CommandActionTag.Modify; readonly instructions: readonly ModifyInstruction[];
    readonly skipCustomListeners: boolean; readonly skipIoMappings: boolean; readonly cancellationSourceExternal: boolean;
  }
  | { readonly tag: CommandActionTag.SetJobDuedate; readonly dueMs: number | null; readonly cascade: boolean }
  | { readonly tag: CommandActionTag.RecalculateJobDuedate; readonly creationDateBased: boolean }
  | { readonly tag: CommandActionTag.DeleteJob }
  | {
    readonly tag: CommandActionTag.CreateIncident; readonly incidentType: string; readonly configuration: string | null;
    readonly message: string | null;
  }
  | { readonly tag: CommandActionTag.ResolveIncident; readonly generation: number }
  | { readonly tag: CommandActionTag.UpdateUserTask; readonly update: UserTaskUpdate }
  | { readonly tag: CommandActionTag.Migrate; readonly plan: MigrationPlan };

export enum CommandSubjectTag {
  ProcessInstance = "processInstance",
  Occurrence = "occurrence",
}

/**
 * What a command addresses: a process instance, as CIB's runtime calls name one by its process instance's ID, or one
 * occurrence by its public identity, as they name an execution, task or job. Only the variable and suspension commands
 * and a modification, which names nothing else, act on an instance, and `command` refuses that form until its stage;
 * every other action names an occurrence.
 */
export type CommandSubject =
  | { readonly tag: CommandSubjectTag.ProcessInstance; readonly processInstanceId: string }
  | { readonly tag: CommandSubjectTag.Occurrence; readonly ref: OccurrenceRef };

export interface CommandInput {
  readonly subject: CommandSubject;
  readonly action: CommandAction;
  readonly atMs: number | null;
  readonly conditionChoices: readonly ConditionChoice[];
  /** The input's issuing user (`Input.issuer`). */
  readonly issuer: Issuer | null;
  /** The host's answers to the script requests of the input's closure (`Input.answers`). */
  readonly answers: Answers;
  /** The variables the input sets for its transaction alone (`TransientMark`). */
  readonly transients?: readonly TransientMark[];
}

export interface TimerInput {
  readonly occurrence: OccurrenceRef;
  readonly logicalTimeMs: number;
  readonly atMs: number | null;
  readonly conditionChoices: readonly ConditionChoice[];
  /** The input's issuing user (`Input.issuer`). */
  readonly issuer: Issuer | null;
  /** The host's answers to the script requests of the input's closure (`Input.answers`). */
  readonly answers: Answers;
}

export enum FailureCauseTag {
  Reported = "reported",
  Continuation = "continuation",
}

/**
 * Lean's `FailureCause`: who failed an effect, its host or worker (`Reported`), or the kernel, which under
 * `ContinuationFailure.Incident` turns a failed continuation of a success or business-failure result into the effect's
 * technical failure (`Continuation`, with the continuation's code; `step/jobs.ts` `effectContinuation`). Only the kernel
 * sets `Continuation`; no codec reads it, so a feature that owns the effect's work tells a job's failed run from a client
 * command's (CIB-DEV-0018).
 */
export type FailureCause =
  | { readonly tag: FailureCauseTag.Reported }
  | { readonly tag: FailureCauseTag.Continuation; readonly code: string };

export enum EffectOutcomeTag {
  Success = "success",
  BusinessFailure = "businessFailure",
  TechnicalFailure = "technicalFailure",
  Unsupported = "unsupported",
}

/**
 * An effect's result as its host reports it. `unsupported` reports a value or behavior the effect produced or needed that
 * the portable domain cannot represent, such as a result outside the value domain; the kernel ends the input as the
 * semantic outcome `unsupported` with that code and the state unchanged, for every effect kind alike. A host never
 * reports a transport or infrastructure failure through it: those are host outcomes, kept apart from semantic ones.
 */
/**
 * Lean's `WorkerReport`: an external task's worker's failure report beside its message (CIB's `ExternalTaskEntity.failed`,
 * R-N3); `retries` is the absolute retry count the worker sets, never a decrement, and `variables` and `locals` the
 * variables it writes, as a completion's outputs and locals.
 */
export interface WorkerReport {
  readonly retries: number;
  readonly variables: readonly Binding[];
  readonly locals: readonly Binding[];
}

export type EffectOutcome =
  /**
   * `locals` are an external task's worker's local variables (`complete(variables, localVariables)`, R-N3); `operations`
   * are what a Script Task's script did through `execution` before it returned (R-48), which a business failure never
   * carries, since a script reaches no `BpmnError` (SCRIPT-SEMANTICS-SPEC item 7).
   */
  | {
      readonly tag: EffectOutcomeTag.Success;
      readonly outputs: readonly Binding[];
      readonly locals: readonly Binding[];
      readonly operations: readonly VariableOp[];
    }
  | {
      readonly tag: EffectOutcomeTag.BusinessFailure;
      readonly code: string;
      readonly message: string | null;
      readonly outputs: readonly Binding[];
    }
  /** `worker` is an external task's worker's own report of the failure (R-N3); `null` for a host's failure of the effect. */
  | {
      readonly tag: EffectOutcomeTag.TechnicalFailure;
      readonly message: string | null;
      readonly worker: WorkerReport | null;
      readonly cause: FailureCause;
    }
  | { readonly tag: EffectOutcomeTag.Unsupported; readonly code: string };

export interface EffectInput {
  readonly occurrence: OccurrenceRef;
  readonly outcome: EffectOutcome;
  readonly atMs: number | null;
  readonly conditionChoices: readonly ConditionChoice[];
  /** The input's issuing user (`Input.issuer`). */
  readonly issuer: Issuer | null;
  /** The host's answers to the script requests of the input's closure (`Input.answers`). */
  readonly answers: Answers;
  /** The variables the input sets for its transaction alone (`TransientMark`). */
  readonly transients?: readonly TransientMark[];
}

/**
 * General cancellation of the process instance `processInstanceId` names (HD4, CIB-EXT-0077): an input of its own, since
 * an instance holding no published wait has no occurrence a command could address.
 */
export interface CancelInstanceInput {
  readonly processInstanceId: string;
  /** CIB's `skipSubprocesses`, which detaches the called instances; `step.ts` refuses it by its own code (R-66). */
  readonly skipSubprocesses: boolean;
  /**
   * The same call's options that skip the custom listeners and the input/output mappings of what the cancellation ends
   * (`RuntimeService.java:940`); `step.ts` refuses each by its own code (R-26).
   */
  readonly skipCustomListeners: boolean;
  readonly skipIoMappings: boolean;
  /**
   * The same call's mark of an external cancellation, `false` in its overloads without it (`RuntimeServiceImpl.java:176-178`,
   * `:246-248`), which CIB passes into the instance's `deleteCascade` and into the cancellation of a called instance's Call
   * (`AbstractDeleteProcessInstanceCmd.java:87-89`, `:100-103`), where it fires the end listeners of an inactive scope
   * execution too (`PvmExecutionImpl.java:364`), and records as the history's terminated state. CIB's REST interface
   * always sets it (`ProcessInstanceResourceImpl.java:69-81`), and only its `true` reads as cancelled in CIB's history, so
   * `step.ts` admits that value alone and refuses `false`, the default as in CIB's Java overloads, by its own code.
   */
  readonly externallyTerminated: boolean;
  readonly atMs: number | null;
  readonly conditionChoices: readonly ConditionChoice[];
  /** The input's issuing user (`Input.issuer`). */
  readonly issuer: Issuer | null;
  /** The host's answers to the script requests of the input's closure (`Input.answers`). */
  readonly answers: Answers;
}

/**
 * Guarded type: `step.ts` owns matching on it. Every payload carries `atMs`, the input's logical time in milliseconds:
 * the clock advances to it before the input's transition, so a timer armed by the input counts from it, and `null` leaves
 * the clock where it is. Logical time is an explicit input, never a wall clock.
 *
 * Every payload also carries `conditionChoices`, the explicit ranking by which the input decides Conditional items its
 * closure finds true together at one evaluation where firing one withdraws another (SUBSCRIPTIONS-SPEC "Conditions",
 * CIB-LIM-0053): the order of firings is a choice neither BPMN nor CIB makes, so the input states it; `[]` decides no
 * such contest, which stays `unsupported`.
 *
 * Every payload also carries `issuer`, the user the call is authenticated as (`Issuer`), `null` for an unauthenticated
 * call. `step.ts` rejects it on a Timer firing and an effect result (`issuer-not-admitted`): CIB fires a Timer in a job,
 * which runs unauthenticated, and continues a synchronous delegate in the command that reached it, whose issuer the
 * effect records (`EffectDetail.issuer`).
 */
export type Input =
  | { readonly tag: InputTag.Start; readonly payload: StartInput }
  | { readonly tag: InputTag.Command; readonly payload: CommandInput }
  | { readonly tag: InputTag.Deliver; readonly payload: DeliveryInput }
  | { readonly tag: InputTag.TimerFire; readonly payload: TimerInput }
  | { readonly tag: InputTag.EffectResult; readonly payload: EffectInput }
  | { readonly tag: InputTag.CancelInstance; readonly payload: CancelInstanceInput };

/** What an expression reads: the variables in view and the logical time, never a wall clock. */
export interface EvalContext {
  readonly variables: readonly Binding[];
  readonly nowMs: number;
  /** The program's value bounds (`ProfileOptions.bounds`), which a JUEL result's portable-domain check reads. */
  readonly bounds: Bounds;
  /**
   * Whether a JUEL result passes the portable-domain check before the site sees it, `true` when absent; the
   * Multi-Instance count and collection sites read it first (EXPRESSION-SEMANTICS-SPEC "Multi-Instance level", Results).
   */
  readonly domainChecked?: boolean;
  /** The host's answers to the script requests a site makes, `[]` when absent; `issuerContext` sets the input's. */
  readonly answers?: Answers;
}

/** A Signal thrown to the population, which the host publishes after the input commits (PC-SIGNAL-01, PC-SIGNAL-04). */
export interface BroadcastIntent {
  readonly address: SignalAddress;
  readonly variables: readonly Binding[];
  readonly businessKey: string | null;
  readonly origin: OccurrenceName;
  /**
   * The issuer of the unit that threw it (`ctxRecordedIssuer`), `null` for an asynchronous Signal, whose receivers CIB
   * reaches in jobs; the population passes it to the deliveries and starts of its cascade, which CIB runs in the
   * throwing command.
   */
  readonly issuer: Issuer | null;
}
