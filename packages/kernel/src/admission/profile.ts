/**
 * Admission of a program's profile options, transcribed from `Kernel/Admission/Profile.lean`. A refusal carries a
 * stable code.
 *
 * A profile may select only behaviour whose meaning is admitted. `Reach.terminatedScope` says whether the program's own
 * shape reaches the abnormal end `ProfileOptions.abnormalScopeEnd` governs (a Terminate in a Sub-Process or at a called
 * process's level, BPMN 2.0.2 §13.3.4, §13.5.6), and `Reach.interruptedScope` the one `ProfileOptions.interruptedScopeEnd`
 * governs (an interrupting Event Sub-Process, §10.5.6, §13.5.4); each standards reading refuses only those programs
 * (CIB-INT-0007). `errorExitCompensation` and `multiInstanceCompensation` are refused likewise only for the programs
 * their alternative would change.
 */
import {
  AbnormalScopeEnd, BranchSchedule, BusinessRuleTask, CallBindingTime, CalledElementResolution, CancelledInstanceCompensation, CollectionRead,
  CompensationHandlerFailureTag, CompensationOrder, CompensationReferenceScope, ConditionOrder, ConditionalRetrigger,
  ConditionalStart, ConfiguredTask, ContinuationFailure, DeliveryVariables, DeploymentErrors, ErrorCatchVariables,
  ErrorExitCompensation, ErrorPathOutputs, Evaluator, HandlerEscalation, ImplicitCompensation, InclusiveJoinReach,
  MalformedTimer, MessageCorrelation, MessageNames, MessageThrowForms, MultiInstanceBinding, MultiInstanceCompensation,
  MultiInstanceCount, MultiInstanceCounters, MultiInstanceFinalBody, MultiInstanceInputFailure, MultiInstanceOutputs,
  LocalValues, OutputContext, OvertakenFiring, RaisedCallOutputs, ScopeStart, ScriptTask, SignalDelivery, SignalNames, SignalPayload,
  SubmissionRule, TaskDescription, TechnicalFailure, SoleConditionalOutflow, EventOutflow, LevelEnd, LinkCatchInflow,
  GatewayFlows, ImplementationKeys, InterruptedScopeEnd, CalledBusinessKey, StartForm, Initiator, StructuredParameters, TaskOperations, TransactionMethods, UndeclaredWrite, UnhandledError, RootOutputsRerun, assertNever,
  type CompensationHandlerFailure, type ProfileOptions,
} from "../il/types.js";

function compensationHandlerFailure(selected: CompensationHandlerFailure): string | null {
  switch (selected.tag) {
    case CompensationHandlerFailureTag.FailsInstance:
    case CompensationHandlerFailureTag.PropagatesFromHandler:
      return null;
    case CompensationHandlerFailureTag.Selected:
      return "profile.compensationHandlerFailure.selected";
  }
  return assertNever(selected);
}

/** What the program's own shape reaches, for the options that govern only such programs. */
export interface Reach {
  /** A Terminate End Event in a Sub-Process or at a called process's level. */
  readonly terminatedScope: boolean;
  /** An interrupting Event Sub-Process. */
  readonly interruptedScope: boolean;
  /** A Multi-Instance loop. */
  readonly loops: boolean;
  /** A Sub-Process with compensable work that an Error can leave. */
  readonly errorExit: boolean;
  /** A Multi-Instance Task or Call with a compensation handler. */
  readonly loopedHandler: boolean;
  /** The profile's `defaultRetryCycle` is outside what the kernel reads (`retryCycleAdmitted`). */
  readonly defaultRetryCycleOutside: boolean;
}

/**
 * For a program with a Multi-Instance loop, the option combinations that would read a loop expression under two engines
 * at once: JUEL without CIB's counters or its input failure, CIB's counters beside the standards count, which exceeds
 * the Java `int` each counter is, and Simple Boolean with CIB's counters. A sequential re-read with aggregated outputs is
 * refused too: BPMN 2.0.2 §13.3.7 aggregates the output collection in the form of an input collection read once, which
 * a re-read no longer gives.
 */
function multiInstance(loops: boolean, selected: ProfileOptions): string | null {
  if (!loops) return null;
  if (selected.multiInstanceCollection === CollectionRead.SequentialReread &&
    selected.multiInstanceOutputs === MultiInstanceOutputs.Aggregates) {
    return "profile.multiInstanceCollection.sequentialReread";
  }
  if (selected.evaluator === Evaluator.Juel) {
    if (selected.multiInstanceCounters === MultiInstanceCounters.None) return "profile.multiInstanceCounters.none";
    if (selected.multiInstanceInputFailure === MultiInstanceInputFailure.Hold) return "profile.multiInstanceInputFailure.hold";
    if (selected.multiInstanceCount === MultiInstanceCount.Integer) return "profile.multiInstanceCount.integer";
    return null;
  }
  return selected.multiInstanceCounters === MultiInstanceCounters.CibLocals ? "profile.multiInstanceCounters.cibLocals" : null;
}

/**
 * One value a profile option can select other than its standards reading, with the schedule it needs: `needs` is that
 * schedule and the stable code admission refuses the value with under any other, `null` for a value every schedule admits. Each enumerated `ProfileOptions` field's
 * every non-default value is listed exactly once (the order-class guard in `scripts/kernel-guards-refusal.ts` reads this
 * table against the option record), so a new option value is classified when it is added.
 */
export interface OrderClass {
  readonly selects: (selected: ProfileOptions) => boolean;
  readonly needs: { readonly schedule: BranchSchedule; readonly code: string } | null;
}

/**
 * What a value needs whose meaning no argument shows to be the same in every run order: the fixed schedule, under one
 * code whatever the value (`Kernel.Admission.Profile.unclaimed`, which gives the reason).
 */
const unclaimed: OrderClass["needs"] = { schedule: BranchSchedule.DeclarationDepthFirst, code: "profile.branchSchedule.orderInvariant" };

/**
 * The profile option values by the schedule they need (DC28, probes P03, P09, P11 and P12 of K0.10b, KD3), transcribed
 * from `Kernel.Admission.Profile.orderClasses`, whose comment gives each order-dependent value's reason.
 */
const orderClasses: readonly OrderClass[] = [
  { selects: (selected) => selected.evaluator === Evaluator.Juel, needs: unclaimed },
  { selects: (selected) => selected.submission === SubmissionRule.InstallsVariables, needs: unclaimed },
  { selects: (selected) => selected.undeclaredWrite === UndeclaredWrite.AtInstanceRoot, needs: unclaimed },
  { selects: (selected) => selected.errorPathOutputs === ErrorPathOutputs.Mapped, needs: unclaimed },
  { selects: (selected) => selected.raisedCallOutputs === RaisedCallOutputs.AtCalledRoot,
    needs: { schedule: BranchSchedule.DeclarationDepthFirst, code: "profile.raisedCallOutputs.atCalledRoot.orderInvariant" } },
  { selects: (selected) => selected.technicalFailure === TechnicalFailure.Incident, needs: unclaimed },
  { selects: (selected) => selected.continuationFailure === ContinuationFailure.Incident, needs: unclaimed },
  { selects: (selected) => selected.conditionOrder === ConditionOrder.BeforeOutputs, needs: unclaimed },
  { selects: (selected) => selected.messageCorrelation === MessageCorrelation.ApiCriteria, needs: unclaimed },
  { selects: (selected) => selected.deliveryVariables === DeliveryVariables.Installs, needs: unclaimed },
  { selects: (selected) => selected.multiInstanceFinalBody === MultiInstanceFinalBody.ModeSpecific, needs: unclaimed },
  { selects: (selected) => selected.multiInstanceOutputs === MultiInstanceOutputs.None, needs: unclaimed },
  { selects: (selected) => selected.compensationOrder === CompensationOrder.AllAtOnce, needs: unclaimed },
  { selects: (selected) => selected.compensationHandlerFailure.tag === CompensationHandlerFailureTag.Selected,
    needs: unclaimed },
  { selects: (selected) => selected.compensationHandlerFailure.tag === CompensationHandlerFailureTag.PropagatesFromHandler,
    needs: unclaimed },
  { selects: (selected) => selected.implicitCompensation === ImplicitCompensation.EverySubProcess, needs: unclaimed },
  { selects: (selected) => selected.errorExitCompensation === ErrorExitCompensation.CompensatesContained, needs: unclaimed },
  { selects: (selected) => selected.multiInstanceCompensation === MultiInstanceCompensation.PerInstance, needs: unclaimed },
  { selects: (selected) => selected.cancelledInstanceCompensation === CancelledInstanceCompensation.Compensable, needs: unclaimed },
  { selects: (selected) => selected.transactionMethods === TransactionMethods.CompatibilityAsCompensate, needs: unclaimed },
  { selects: (selected) => selected.compensationReferenceScope === CompensationReferenceScope.EventSubProcessParent,
    needs: unclaimed },
  { selects: (selected) => selected.abnormalScopeEnd === AbnormalScopeEnd.CompletesNormally, needs: null },
  { selects: (selected) => selected.interruptedScopeEnd === InterruptedScopeEnd.Completed, needs: null },
  { selects: (selected) => selected.unhandledError === UnhandledError.EndsThrowingPath,
    needs: { schedule: BranchSchedule.DeclarationDepthFirst, code: "profile.unhandledError.endsThrowingPath.orderInvariant" } },
  { selects: (selected) => selected.rootOutputsRerun === RootOutputsRerun.RollsBack,
    needs: { schedule: BranchSchedule.DeclarationDepthFirst, code: "profile.rootOutputsRerun.rollsBack.orderInvariant" } },
  { selects: (selected) => selected.errorCatchVariables === ErrorCatchVariables.EventScope, needs: unclaimed },
  { selects: (selected) => selected.callBindingTime === CallBindingTime.Invocation, needs: unclaimed },
  { selects: (selected) => selected.multiInstanceBinding === MultiInstanceBinding.LoopReferences, needs: unclaimed },
  { selects: (selected) => selected.localValues === LocalValues.ActivityLocals, needs: unclaimed },
  { selects: (selected) => selected.outputContext === OutputContext.ActivityScope, needs: unclaimed },
  { selects: (selected) => selected.multiInstanceCounters === MultiInstanceCounters.CibLocals,
    needs: { schedule: BranchSchedule.DeclarationDepthFirst, code: "profile.multiInstanceCounters.cibLocals.orderInvariant" } },
  { selects: (selected) => selected.multiInstanceInputFailure === MultiInstanceInputFailure.Rollback, needs: unclaimed },
  { selects: (selected) => selected.multiInstanceCount === MultiInstanceCount.JavaInt, needs: unclaimed },
  { selects: (selected) => selected.multiInstanceCollection === CollectionRead.SequentialReread, needs: unclaimed },
  { selects: (selected) => selected.businessRuleTask === BusinessRuleTask.DecisionTable, needs: unclaimed },
  { selects: (selected) => selected.scriptTask === ScriptTask.Javascript, needs: unclaimed },
  { selects: (selected) => selected.configuredTask === ConfiguredTask.Refused, needs: unclaimed },
  { selects: (selected) => selected.inclusiveJoinReach === InclusiveJoinReach.OutgoingOnly,
    needs: { schedule: BranchSchedule.DeclarationDepthFirst, code: "profile.inclusiveJoinReach.outgoingOnly.orderInvariant" } },
  { selects: (selected) => {
    switch (selected.branchSchedule) {
      case BranchSchedule.OrderInvariant:
        return false;
      case BranchSchedule.DeclarationDepthFirst:
        return true;
    }
    return assertNever(selected.branchSchedule);
  }, needs: null },
  { selects: (selected) => selected.conditionalRetrigger === ConditionalRetrigger.EachWrite, needs: unclaimed },
  { selects: (selected) => selected.overtakenFiring === OvertakenFiring.Refused, needs: unclaimed },
  { selects: (selected) => selected.malformedTimer === MalformedTimer.RollsBackArming, needs: unclaimed },
  { selects: (selected) => selected.messageNames === MessageNames.Addresses,
    needs: { schedule: BranchSchedule.DeclarationDepthFirst, code: "profile.messageNames.addresses.orderInvariant" } },
  { selects: (selected) => selected.scopeStart === ScopeStart.Required, needs: unclaimed },
  { selects: (selected) => selected.signalNames === SignalNames.Addresses,
    needs: { schedule: BranchSchedule.DeclarationDepthFirst, code: "profile.signalNames.addresses.orderInvariant" } },
  { selects: (selected) => selected.signalPayload === SignalPayload.Variables, needs: unclaimed },
  { selects: (selected) => selected.signalDelivery === SignalDelivery.OccurrenceTargeted, needs: unclaimed },
  { selects: (selected) => selected.conditionalStart === ConditionalStart.SubmittedContext, needs: unclaimed },
  { selects: (selected) => selected.calledElementResolution === CalledElementResolution.CibKey, needs: unclaimed },
  { selects: (selected) => selected.messageThrowForms === MessageThrowForms.CibForms, needs: unclaimed },
  { selects: (selected) => selected.deploymentErrors === DeploymentErrors.CibDeployment, needs: unclaimed },
  { selects: (selected) => selected.handlerEscalation === HandlerEscalation.ReentersHandler, needs: unclaimed },
  { selects: (selected) => selected.taskDescription === TaskDescription.Published, needs: unclaimed },
  { selects: (selected) => selected.soleConditionalOutflow === SoleConditionalOutflow.Evaluated, needs: unclaimed },
  { selects: (selected) => selected.eventOutflow === EventOutflow.EndsPath, needs: unclaimed },
  { selects: (selected) => selected.levelEnd === LevelEnd.Implicit, needs: unclaimed },
  { selects: (selected) => selected.linkCatchInflow === LinkCatchInflow.PassesOn, needs: unclaimed },
  { selects: (selected) => selected.gatewayFlows === GatewayFlows.PassThrough, needs: unclaimed },
  { selects: (selected) => selected.implementationKeys === ImplementationKeys.Opaque, needs: unclaimed },
  { selects: (selected) => selected.calledBusinessKey === CalledBusinessKey.Evaluated, needs: unclaimed },
  { selects: (selected) => selected.startForm === StartForm.InitialMetadata, needs: unclaimed },
  { selects: (selected) => selected.initiator === Initiator.InstallsActor, needs: unclaimed },
  { selects: (selected) => selected.structuredParameters === StructuredParameters.Built, needs: unclaimed },
  { selects: (selected) => selected.taskOperations === TaskOperations.TaskService, needs: unclaimed },
];

/** Lean's `runsUnder`: whether a current schedule is the schedule needed, a table so that a new schedule decides its pairs here. */
const runsUnder: Readonly<Record<BranchSchedule, Readonly<Record<BranchSchedule, boolean>>>> = {
  [BranchSchedule.OrderInvariant]: { [BranchSchedule.OrderInvariant]: true, [BranchSchedule.DeclarationDepthFirst]: false },
  [BranchSchedule.DeclarationDepthFirst]: { [BranchSchedule.OrderInvariant]: false, [BranchSchedule.DeclarationDepthFirst]: true },
};

/** The first selected option value whose meaning needs another run order than `selected.branchSchedule`. */
function orderDependent(selected: ProfileOptions): string | null {
  for (const entry of orderClasses) {
    if (entry.needs !== null && entry.selects(selected) && !runsUnder[selected.branchSchedule][entry.needs.schedule]) return entry.needs.code;
  }
  return null;
}

/**
 * The refusals of the abnormal scope ends under their standards readings. CIB counts no terminated instance, so its
 * counters have no value after one.
 */
function abnormalEnds(reach: Reach, selected: ProfileOptions): string | null {
  const terminates = reach.terminatedScope && selected.abnormalScopeEnd === AbnormalScopeEnd.WithoutOutflow;
  const interrupts = reach.interruptedScope && selected.interruptedScopeEnd === InterruptedScopeEnd.Terminated;
  if (reach.loops && selected.multiInstanceCounters === MultiInstanceCounters.CibLocals && (terminates || interrupts)) {
    return "profile.multiInstanceCounters.cibLocals.abnormalEnd";
  }
  if (terminates) return "profile.abnormalScopeEnd.withoutOutflow";
  if (interrupts) return "profile.interruptedScopeEnd.terminated";
  return null;
}

export function options(reach: Reach, selected: ProfileOptions): string | null {
  if (selected.compensationOrder === CompensationOrder.AllAtOnce) return "profile.compensationOrder.allAtOnce";
  const handlerFailure = compensationHandlerFailure(selected.compensationHandlerFailure);
  if (handlerFailure !== null) return handlerFailure;
  if (reach.errorExit && selected.errorExitCompensation === ErrorExitCompensation.CompensatesContained) {
    return "profile.errorExitCompensation.compensatesContained";
  }
  if (reach.loopedHandler && selected.multiInstanceCompensation === MultiInstanceCompensation.PerInstance) {
    return "profile.multiInstanceCompensation.perInstance";
  }
  if (selected.callBindingTime === CallBindingTime.Invocation) return "profile.callBindingTime.invocation";
  if (selected.timerZone !== null) return "profile.timerZone";
  const ends = abnormalEnds(reach, selected);
  if (ends !== null) return ends;
  if (selected.handlerEscalation === HandlerEscalation.ReentersHandler) return "profile.handlerEscalation.reentersHandler";
  if (reach.defaultRetryCycleOutside) return "profile.defaultRetryCycle";
  const loops = multiInstance(reach.loops, selected);
  if (loops !== null) return loops;
  return orderDependent(selected);
}
