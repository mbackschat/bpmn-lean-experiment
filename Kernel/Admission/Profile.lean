module

public import Kernel.IL.Types

/-! # Admission of a program's profile options. A refusal carries a stable code.

A profile may select only behaviour whose meaning is admitted. `Reach.terminatedScope` says whether the program's own
shape reaches the abnormal end `ProfileOptions.abnormalScopeEnd` governs (a Terminate in a Sub-Process or at a called
process's level, BPMN 2.0.2 §13.3.4, §13.5.6), and `Reach.interruptedScope` the one `ProfileOptions.interruptedScopeEnd`
governs (an interrupting Event Sub-Process, §10.5.6, §13.5.4); each standards reading refuses only those programs
(CIB-INT-0007). `errorExitCompensation` and `multiInstanceCompensation` are refused likewise only for the programs
their alternative would change.
-/

public section

namespace Kernel.Admission.Profile

def compensationHandlerFailure : CompensationHandlerFailure → Option String
  | .failsInstance => none
  | .selected _ => some "profile.compensationHandlerFailure.selected"
  | .propagatesFromHandler => none

/-- What the program's own shape reaches, for the options that govern only such programs. -/
structure Reach where
  /-- A Terminate End Event in a Sub-Process or at a called process's level. -/
  terminatedScope : Bool
  /-- An interrupting Event Sub-Process. -/
  interruptedScope : Bool
  /-- A Multi-Instance loop. -/
  loops : Bool
  /-- A Sub-Process with compensable work that an Error can leave. -/
  errorExit : Bool
  /-- A Multi-Instance Task or Call with a compensation handler. -/
  loopedHandler : Bool
  /-- The profile's `defaultRetryCycle` is outside what the kernel reads (`Admission.Subscriptions.retryCycleAdmitted`). -/
  defaultRetryCycleOutside : Bool

/-- For a program with a Multi-Instance loop, the option combinations that would read a loop expression under two
engines at once ([Multi-Instance level](../../docs/kernel/semantics/EXPRESSION-SEMANTICS-SPEC.md#option-combinations)):
JUEL without CIB's counters or its input failure, CIB's counters beside the standards count, which exceeds the Java
`int` each counter is, and Simple Boolean with CIB's counters. A sequential re-read with aggregated outputs is refused
too: BPMN 2.0.2 §13.3.7 aggregates the output collection in the form of an input collection read once, which a re-read
no longer gives. -/
def multiInstance (loops : Bool) (selected : ProfileOptions) : Option String :=
  if !loops then none
  else if selected.multiInstanceCollection == .sequentialReread && selected.multiInstanceOutputs == .aggregates then
    some "profile.multiInstanceCollection.sequentialReread"
  else if selected.evaluator == .juel then
    if selected.multiInstanceCounters == .none then some "profile.multiInstanceCounters.none"
    else if selected.multiInstanceInputFailure == .hold then some "profile.multiInstanceInputFailure.hold"
    else if selected.multiInstanceCount == .integer then some "profile.multiInstanceCount.integer"
    else none
  else if selected.multiInstanceCounters == .cibLocals then some "profile.multiInstanceCounters.cibLocals"
  else none

/-- One value a profile option can select other than its standards reading, with the schedule it needs: `needs` is that
schedule and the stable code admission refuses the value with under any other, `none` for a value every schedule admits. Each enumerated `ProfileOptions` field's every
non-default value is listed exactly once (the order-class guard in `scripts/kernel-guards-refusal.ts` reads this table
against the option record), so a new option value is classified when it is added. -/
structure OrderClass where
  selects : ProfileOptions → Bool
  needs : Option (BranchSchedule × String)

/-- What a value needs whose meaning no argument shows to be the same in every run order: the fixed schedule, under one
code whatever the value. The order checks (`Kernel.Admission.Flow.Concurrency`) and the order-invariance argument
(`Kernel.Laws.Admission.Profile`) read the standards options only. No shipped profile selects another value beside
`orderInvariant`, and where one was drawn there the checks missed a race: a User Task's submission under
`submission = installsVariables` writes names its model does not state (#353, 2026-12-16). -/
def unclaimed : Option (BranchSchedule × String) := some (.declarationDepthFirst, "profile.branchSchedule.orderInvariant")

/-- The profile option values by the schedule they need (DC28, probes P03, P09, P11 and P12 of K0.10b, KD3). The ones
known to depend on the run order, each under its own code:

- `unhandledError = endsThrowingPath`: ending only the throwing path, whether that ends the instance rests on the other
  branches' progress (P03). Admitting it under `orderInvariant` needs more than this table: the IL's `Unhandled` region
  (`Kernel.Laws.Flow.Unhandled`, `Kernel.Admission.Flow.unhandled`) has no issuer for an Error a failing compensation
  handler raises (P12 F1), so the removal such an Error makes is outside every unit's account.
- `raisedCallOutputs = atCalledRoot` and `rootOutputsRerun = rollsBack`: `Ctx.lastPath` reads whether anything else
  stands in the scope occurrence, which the other branches' progress decides (P03).
- `messageNames` and `signalNames = addresses`: an address may be an expression over the variables the other branches
  write, evaluated when the subscription opens or the throw runs (DC27; P09: the premise is not free).
- `multiInstanceCounters = cibLocals`: each completion writes counters that carry the completed count, so the order of
  completions shows (P11).
- `inclusiveJoinReach = outgoingOnly`: a boundary token outside the reach fires the join a second time, so the join is
  not confluent (KD3, T4a F6).

`branchSchedule = declarationDepthFirst` is the run order itself. `abnormalScopeEnd = completesNormally` and
`interruptedScopeEnd = completed` are the two other values every schedule admits: while the standards readings are refused
(`profile.abnormalScopeEnd.withoutOutflow`, `profile.interruptedScopeEnd.terminated`), only they bring a scope's Terminate
End and an interrupting Event Sub-Process to the order checks, the schedule oracle draws both under them, and the
order-invariance argument has to cover what they withdraw either way. -/
-- guard-exception(6): a classification table, not an IL or state literal; guard 12 reads it as one declaration
def orderClasses : List OrderClass := [
  ⟨(·.evaluator == .juel), unclaimed⟩,
  ⟨(·.submission == .installsVariables), unclaimed⟩,
  ⟨(·.undeclaredWrite == .atInstanceRoot), unclaimed⟩,
  ⟨(·.errorPathOutputs == .mapped), unclaimed⟩,
  ⟨(·.raisedCallOutputs == .atCalledRoot), some (.declarationDepthFirst, "profile.raisedCallOutputs.atCalledRoot.orderInvariant")⟩,
  ⟨(·.technicalFailure == .incident), unclaimed⟩,
  ⟨(·.continuationFailure == .incident), unclaimed⟩,
  ⟨(·.conditionOrder == .beforeOutputs), unclaimed⟩,
  ⟨(·.messageCorrelation == .apiCriteria), unclaimed⟩,
  ⟨(·.deliveryVariables == .installs), unclaimed⟩,
  ⟨(·.multiInstanceFinalBody == .modeSpecific), unclaimed⟩,
  ⟨(·.multiInstanceOutputs == .none), unclaimed⟩,
  ⟨(·.compensationOrder == .allAtOnce), unclaimed⟩,
  ⟨(·.compensationHandlerFailure matches .selected _), unclaimed⟩,
  ⟨(·.compensationHandlerFailure == .propagatesFromHandler), unclaimed⟩,
  ⟨(·.implicitCompensation == .everySubProcess), unclaimed⟩,
  ⟨(·.errorExitCompensation == .compensatesContained), unclaimed⟩,
  ⟨(·.multiInstanceCompensation == .perInstance), unclaimed⟩,
  ⟨(·.cancelledInstanceCompensation == .compensable), unclaimed⟩,
  ⟨(·.transactionMethods == .compatibilityAsCompensate), unclaimed⟩,
  ⟨(·.compensationReferenceScope == .eventSubProcessParent), unclaimed⟩,
  ⟨(·.abnormalScopeEnd == .completesNormally), none⟩,
  ⟨(·.interruptedScopeEnd == .completed), none⟩,
  ⟨(·.unhandledError == .endsThrowingPath), some (.declarationDepthFirst, "profile.unhandledError.endsThrowingPath.orderInvariant")⟩,
  ⟨(·.rootOutputsRerun == .rollsBack), some (.declarationDepthFirst, "profile.rootOutputsRerun.rollsBack.orderInvariant")⟩,
  ⟨(·.errorCatchVariables == .eventScope), unclaimed⟩,
  ⟨(·.callBindingTime == .invocation), unclaimed⟩,
  ⟨(·.multiInstanceBinding == .loopReferences), unclaimed⟩,
  ⟨(·.localValues == .activityLocals), unclaimed⟩,
  ⟨(·.outputContext == .activityScope), unclaimed⟩,
  ⟨(·.multiInstanceCounters == .cibLocals), some (.declarationDepthFirst, "profile.multiInstanceCounters.cibLocals.orderInvariant")⟩,
  ⟨(·.multiInstanceInputFailure == .rollback), unclaimed⟩,
  ⟨(·.multiInstanceCount == .javaInt), unclaimed⟩,
  ⟨(·.multiInstanceCollection == .sequentialReread), unclaimed⟩,
  ⟨(·.businessRuleTask == .decisionTable), unclaimed⟩,
  ⟨(·.scriptTask == .javascript), unclaimed⟩,
  ⟨(·.configuredTask == .refused), unclaimed⟩,
  ⟨(·.inclusiveJoinReach == .outgoingOnly), some (.declarationDepthFirst, "profile.inclusiveJoinReach.outgoingOnly.orderInvariant")⟩,
  ⟨(match ·.branchSchedule with | .orderInvariant => false | .declarationDepthFirst => true), none⟩,
  ⟨(·.conditionalRetrigger == .eachWrite), unclaimed⟩,
  ⟨(·.overtakenFiring == .refused), unclaimed⟩,
  ⟨(·.malformedTimer == .rollsBackArming), unclaimed⟩,
  ⟨(·.messageNames == .addresses), some (.declarationDepthFirst, "profile.messageNames.addresses.orderInvariant")⟩,
  ⟨(·.scopeStart == .required), unclaimed⟩,
  ⟨(·.signalNames == .addresses), some (.declarationDepthFirst, "profile.signalNames.addresses.orderInvariant")⟩,
  ⟨(·.signalPayload == .variables), unclaimed⟩,
  ⟨(·.signalDelivery == .occurrenceTargeted), unclaimed⟩,
  ⟨(·.conditionalStart == .submittedContext), unclaimed⟩,
  ⟨(·.calledElementResolution == .cibKey), unclaimed⟩,
  ⟨(·.messageThrowForms == .cibForms), unclaimed⟩,
  ⟨(·.deploymentErrors == .cibDeployment), unclaimed⟩,
  ⟨(·.handlerEscalation == .reentersHandler), unclaimed⟩,
  ⟨(·.taskDescription == .published), unclaimed⟩,
  ⟨(·.soleConditionalOutflow == .evaluated), unclaimed⟩,
  ⟨(·.startOutflow == .endsPath), unclaimed⟩,
  ⟨(·.levelEnd == .implicit), unclaimed⟩,
  ⟨(·.linkCatchInflow == .passesOn), unclaimed⟩,
  ⟨(·.gatewayFlows == .passThrough), unclaimed⟩,
  ⟨(·.implementationKeys == .opaque), unclaimed⟩,
  ⟨(·.calledBusinessKey == .evaluated), unclaimed⟩,
  ⟨(·.startForm == .initialMetadata), unclaimed⟩,
  ⟨(·.initiator == .installsActor), unclaimed⟩,
  ⟨(·.structuredParameters == .built), unclaimed⟩,
  ⟨(·.taskOperations == .taskService), unclaimed⟩]

/-- Whether `current` is the schedule `needed`, matched exhaustively so that a new schedule decides its pairs here. -/
def runsUnder (current needed : BranchSchedule) : Bool :=
  match current, needed with
  | .orderInvariant, .orderInvariant | .declarationDepthFirst, .declarationDepthFirst => true
  | .orderInvariant, .declarationDepthFirst | .declarationDepthFirst, .orderInvariant => false

/-- The first selected option value whose meaning needs another run order than `selected.branchSchedule`. -/
def orderDependent (selected : ProfileOptions) : Option String :=
  orderClasses.findSome? fun entry => match entry.needs with
    | some (schedule, code) =>
      if entry.selects selected && !runsUnder selected.branchSchedule schedule then some code else none
    | none => none

/-- The refusals of the abnormal scope ends under their standards readings. CIB counts no terminated instance, so its
counters have no value after one. -/
def abnormalEnds (reach : Reach) (selected : ProfileOptions) : Option String :=
  let terminates := reach.terminatedScope && selected.abnormalScopeEnd == .withoutOutflow
  let interrupts := reach.interruptedScope && selected.interruptedScopeEnd == .terminated
  if reach.loops && selected.multiInstanceCounters == .cibLocals && (terminates || interrupts) then
    some "profile.multiInstanceCounters.cibLocals.abnormalEnd"
  else if terminates then some "profile.abnormalScopeEnd.withoutOutflow"
  else if interrupts then some "profile.interruptedScopeEnd.terminated"
  else none

def options (reach : Reach) (selected : ProfileOptions) : Option String :=
  (if selected.compensationOrder == .allAtOnce then some "profile.compensationOrder.allAtOnce" else none) <|>
  compensationHandlerFailure selected.compensationHandlerFailure <|>
  (if reach.errorExit && selected.errorExitCompensation == .compensatesContained then
    some "profile.errorExitCompensation.compensatesContained" else none) <|>
  (if reach.loopedHandler && selected.multiInstanceCompensation == .perInstance then
    some "profile.multiInstanceCompensation.perInstance" else none) <|>
  (if selected.callBindingTime == .invocation then some "profile.callBindingTime.invocation" else none) <|>
  (if selected.timerZone.isSome then some "profile.timerZone" else none) <|>
  abnormalEnds reach selected <|>
  (if selected.handlerEscalation == .reentersHandler then some "profile.handlerEscalation.reentersHandler" else none) <|>
  (if reach.defaultRetryCycleOutside then some "profile.defaultRetryCycle" else none) <|>
  multiInstance reach.loops selected <|>
  orderDependent selected

end Kernel.Admission.Profile
