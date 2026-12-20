module

public import Kernel.Hooks
public import Kernel.Feature.Propagation.Candidates
public import Kernel.Feature.Propagation.Throws

/-! # Propagation: throw Events and the search for a catcher

Owns matching on `Throw` and `Raised`. What a throw Event does when it arrives (`arriveThrow`) is
`Kernel.Feature.Propagation.Throws`'s; an Error, Escalation or Cancel throw there queues a raise of its event from the
scope occurrence it ran in, which this module takes (`raise`). Which catchers each level of the search offers, and the
refusals that rest on where the raise runs, are `Kernel.Feature.Propagation.Candidates`'s.

The search for a catcher ([BPMN 2.0.2 §13.5.3, §13.5.4](../../docs/reference/bpmn-2.0.2/README.md)) visits, in order:
the boundaries of the Activity that raised it, if any; then, for each scope occurrence from the raising one outward,
the Event Sub-Processes the occurrence's element declares, then the boundaries on that element. At each of those
candidate sets the catch trigger with the lowest `Ctx.catches` precedence wins, document order breaking ties, so an
exact code is preferred over a catch-all at the same level (CIB `ErrorEventDefinition#getPrecedence`) but never over a
nearer catcher. Under `CompensationHandlerFailure.failsInstance` the search never passes the scope occurrence of a
compensation handler: what reaches it uncaught is the handler's outcome; under `propagatesFromHandler` it goes on through
the handler's model scopes, not the trigger's (`searchScopes`, CIB-INT-0038).
A Multi-Instance instance's scope occurrence offers no boundaries of its own: they belong to the
body, whose scope occurrence is the next one out (`BpmnParse:3291-3295`, BPMN 2.0.2 §13.5.3). A Sub-Process's Event
Sub-Processes are offered once, in its instance's scope occurrence, never again in a Multi-Instance instance's or body's
or a compensation context that wraps it (`wrapsOwnScope`).

A boundary that catches begins its occurrence and leaves on its flows. A caught Cancel hands its scope occurrence to
`Kernel.Feature.Compensation` through `Signal.compensate`, with what follows once its handlers have completed.

An Error that finds no catcher does what the profile selects (`UnhandledError`): the standards reading fails the
process instance, CIB ends only the throwing path, which the thrower's leave ends, and is refused for a thrower that is
an instance of its own Multi-Instance loop. An Escalation that finds no catcher lets its thrower leave and changes
nothing else; a Cancel that finds none has no selected meaning.
-/

public section

namespace Kernel.Feature.Propagation

/-- An Escalation's thrower leaves once the search has decided, unless its catcher interrupts and so cancels it with
the scope that holds it: CIB starts the catcher's handler and only then leaves the throw, and only when the catcher
does not interrupt (`ThrowEscalationEventActivityBehavior.java:44-48`). Only an Escalation's search calls this;
`arriveThrow` leaves an Error or a Cancel throw before raising it. -/
def throwerLeaves (ctx : Ctx) (origin : Origin) (state : State) : State :=
  let standing := origin.thrower.bind state.occurrence?
  match standing, (ctx.program.element? origin.element).bind (·.event?) with
  | some occurrence, some (_, payload) => state.signal (.complete occurrence.id (throwLeave payload) (.values []) .outward)
  | _, _ => state

/-- What Propagation asks of the features it may not import (ARCHITECTURE-SPEC "Modules and build shape"), which
`Kernel.Registry` fills. `mappedErrorOutputs` (`Work.mappedErrorOutputs`): what the Activity `origin.host`, still running
after its business Error, writes at once as it leaves, once the search has decided, given the values its own boundary
installs through its frame. `writeCaught`: a catcher's code and message variables,
written at once from its event scope outward (`Data.writeOutputs`), so that the outputs that run next read them.
`callOutputs`: what a raised Error or Escalation that reaches the
root of a called instance writes into the caller, the Call's output mappings under CIB-EXT-0034
(`Work.raisedCallOutputs`; [scopes semantics](../../docs/kernel/semantics/SCOPES-SEMANTICS-SPEC.md), PC-SCOPE-06
item 2), applied before the search goes on so that an outer Call's pass reads it. `dropRuns`
(`Compensation.dropWithin`): the compensation runs inside a scope occurrence an interrupting catcher has decided to
interrupt go at once, as its items do (`State.withdrawOccurrence`), so that a handler's leave queued before
the interruption advances no run the interruption removes. `handlerRecord` (`Compensation.runningRecord`): the record
whose handler or group runs in a compensation handler's context, which the search reads there under
`propagatesFromHandler`. `handlerFailed` (`Compensation.handlerFailed`): the trigger and the handler an Error that
stopped at a handler's context names in the instance's failure, read from the state whose scope role stopped the
search. -/
structure PropagationHooks where
  mappedErrorOutputs : Ctx → Origin → List (String × Value) → State → Outcome := fun _ _ _ state => .ok state
  writeCaught : Ctx → ScopeOccurrenceId → List (String × Value) → State → Outcome := fun _ _ _ state => .ok state
  callOutputs : Ctx → ScopeOccurrence → State → Outcome := fun _ _ state => .ok state
  dropRuns : Ctx → ScopeOccurrenceId → State → State := fun _ _ state => state
  handlerRecord : Ctx → ScopeOccurrenceId → State → Option Compensable := fun _ _ _ => none
  handlerFailed : Ctx → ScopeOccurrenceId → Origin → State → Except Failure (List (String × OccurrenceName)) :=
    fun _ _ _ _ => .ok []
  /-- The innermost level an Error from the origin, caught at the scope occurrence, leaves that still retains records,
  the scope occurrence included when the flag says a boundary's catch interrupts it (`Compensation.exitRetained`). -/
  exitRetained : Ctx → Origin → ScopeOccurrenceId → Bool → State → Option ScopeOccurrenceId := fun _ _ _ _ _ => none
  /-- The job a caught boundary marked `asyncBefore` stands in the scope occurrence it fires in (`Flow.standBefore`,
  R-37). -/
  standBefore : Ctx → ElementId → Option FlowId → ScopeOccurrenceId → State → Outcome :=
    fun _ _ _ _ _ => .error (.semanticFailure .invariant "propagation-standBefore")

/-- R-37: a caught boundary marked `asyncBefore` stands its job in `scope`, the scope occurrence it fires in, after the
firing's writes and its host's cancellation, as CIB makes the boundary's start a job once the catch is decided
(`PvmExecutionImpl.java:632-648`) and as a boundary a subscription fires does (`Subscriptions.standBoundary`); the job's
run fires the boundary afresh (`Subscriptions.fireJob`). The job opens on no signal, so it commutes with the thrower's
leave a caller queues first. -/
def standCaught (hooks : PropagationHooks) (ctx : Ctx) (boundary : Boundary) (scope : ScopeOccurrenceId) (state : State) :
    Outcome :=
  if state.stands scope then hooks.standBefore ctx boundary.id none scope state
  else .error (.semanticFailure .invariant "boundary-scope-gone")

/-- A catch whose catcher carries none of the raise's unoffered writes (`Origin.offers`) to a begin: it stands as a job, waits
for a detour's re-raise or ends uncaught, so `Signal.raise` offers them itself (`Hooks.raise`). -/
def uncarried (outcome : Outcome) : Except Failure (State × Bool) := outcome.map (·, false)

/-- The cancellation of a caught interrupting boundary's host, as `Boundary.fire` cancels it. -/
def cancelHost (host : Option OccurrenceId) (state : State) : State :=
  match host with
  | some owner => state.signal (.cancel owner)
  | none => state

/-- R-22's detour at an interrupting catch of an Error under `compensatesContained`, the catch decided at `catcher` by
`element`, a boundary of its element (`inclusive`, leaving `catcher` too) or an Event Sub-Process it declares: the
innermost level the Error leaves that still retains records (`exitRetained`) fails first (`State.failExit`), and the
catch waits for its re-raise, which records this catch (`Laws.Propagation.exitDetour_records`). A re-raise is offered
only the catch it carries (`decidedOnly`), so every detour of one throw records the same one. -/
def exitDetour (hooks : PropagationHooks) (ctx : Ctx) (raised : Raised) (origin : Origin) (catcher : ScopeOccurrenceId)
    (element : ElementId) (inclusive : Bool) (state : State) : Option State :=
  match ctx.program.options.errorExitCompensation with
  | .drops => none
  | .compensatesContained =>
    match raised with
    | .error code message =>
      (hooks.exitRetained ctx origin catcher inclusive state).bind fun level =>
        let held := (hooks.dropRuns ctx level state).withdrawHeld level
        (held.exitOwner? level).map fun owner =>
          held.failExit ctx.positionLe level owner code message { scope := catcher, element }
    | .escalation _ => none
    | .cancel => none

/-- The leave of the Activity `host`, which raised: its completion as raised, with nothing left to write. -/
def raisedLeave (host : OccurrenceId) (state : State) : State := state.signal (.complete host .raised (.values []) .outward)

/-- The scope occurrence a raising Scope owns, while it stands: CIB runs a Sub-Process's start and end listeners on its own
scope execution and searches their error from there (`BpmnExceptionHandler.propagateException`), so the Sub-Process's
own Event Sub-Processes are offered first, before its boundaries, which follow at the same level since an Error Event
Sub-Process start precedes a boundary (`BpmnParse.java:1221`, `ErrorEventDefinition.comparator`). `none` for any other
raise, whose search starts at its scope occurrence, and for an Error exit's re-raise, whose catch its throw decided
outside the level the Error left (`Origin.decided`; no listener raise carries one). -/
def ownStart? (ctx : Ctx) (origin : Origin) (state : State) : Option ScopeOccurrenceId :=
  match origin.decided with
  | some _ => none
  | none => do
    let host ← origin.host
    let _ ← (ctx.program.element? origin.element).bind (·.scope?)
    let _ ← state.scopeOf? origin.scope
    state.localScope? host

/-- The Activity `origin.host` that raised a business Error leaves, with its Error-path outputs, once the search has
decided: after every Call output pass and the catcher's variables, before the interrupted host's outputs, the
catcher's start, a compensation handler's failure or the unhandled outcome; a raising Scope whose catcher removes its own
scope occurrence (`ownStart?`) does not leave, its own Event Sub-Process running inside it or its boundary taking it.
CIB's search starts at the task's own
execution, which a Service Task with output parameters is (`BpmnParse.java:4803-4814`), and destroys it only when the
catcher starts or the path ends: an interrupting boundary's `deleteCascade` destroys it before its host
(`PvmAtomicOperationCancelActivity.java:60`, `PvmAtomicOperationDeleteCascade.java:37-66`), an interrupting Event
Sub-Process's `clearScope` with its event scope's other children (`PvmAtomicOperationInterruptScope.java:30-48`,
`PvmExecutionImpl.java:345-359`), and an uncaught Error's `end(true)` after the walk
(`BpmnExceptionHandler.java:129-137`); each runs the task's output parameters as it destroys the execution
(`ExecutionEntity.java:521-525`, CIB-EXT-0016). A raise without a host has nothing to leave: a throw Event left
before raising, or leaves through `throwerLeaves`.

`removed` is the scope occurrence what follows the decision clears: the root when the instance ends, the event scope of
an interrupting catcher, `none` when nothing is cleared. An Activity inside it is cancelled with it, so it queues no
leave of its own, which would run first and advance a compensation run that ends with the region. -/
def hostLeaves (hooks : PropagationHooks) (ctx : Ctx) (origin : Origin) (removed : Option ScopeOccurrenceId)
    (state : State) : Outcome :=
  match origin.host with
  | none => .ok state
  | some host =>
    if removed.isSome && removed == ownStart? ctx origin state then .ok state
    else (hooks.mappedErrorOutputs ctx origin [] state).map fun written =>
      if removed.any (written.insideHas · origin.scope) then written else raisedLeave host written

/-- The failure an instance ends with that a handler of `raised` ends: an Error's, naming its thrower; any other event's none. -/
def handledFailure (state : State) (raised : Raised) (origin : Origin) : Option InstanceFailure :=
  match raised with
  | .error code message => some { code, message, occurrence := throwerRef state origin }
  | .escalation _ => none
  | .cancel => none

/-- An Error no catcher takes. BPMN 2.0.2 Table 10.88 leaves the outcome unspecified, "a common one being termination of
the Process instance": `failsInstance` ends the instance failed, naming the thrower. `endsThrowingPath` is CIB's
`execution.end(true)` (`BpmnExceptionHandler#propagateError`, CIB-INT-0013): the thrower's leave, already queued, ends its
path, and the instance goes on or completes as what remains says; a Sub-Process instance of a Multi-Instance loop then
completes normally and its loop counts it as completed, as a called instance returns normally. A thrower that is itself
an instance of its own loop is refused: its raised leave ends no occurrence that would complete the instance for its
loop, where CIB's `end(true)` does (`PvmAtomicOperationActivityEnd.java:91-106`). A thrower with output parameters ending
its instance's last path rolls the command back under `RootOutputsRerun.rollsBack` (`Ctx.rerunsOutputs`,
CIB-LIM-0006). -/
def unhandledError (hooks : PropagationHooks) (ctx : Ctx) (code : String) (message : Option String) (origin : Origin)
    (state : State) : Outcome :=
  match ctx.program.options.unhandledError with
  | .failsInstance => (hostLeaves hooks ctx origin (some State.root) state).map fun left =>
      left.signal (.endInstance .failed (some { code, message, occurrence := throwerRef left origin }))
  | .endsThrowingPath => do
    let state ← hostLeaves hooks ctx origin none state
    if ctx.runsAsInstance state origin.element origin.scope then
      .error (.unsupported "unhandled-error-leaves-multi-instance-instance") -- dynamic-only(extension CIB-INT-0013): what its effect reports
    else if !origin.thrower.any (ctx.rerunsOutputs state origin.element origin.scope) then .ok state
    else .error (.rolledBack "instance-end-reruns-outputs")

/-- The search found no catcher: it ended at `handler`, the scope occurrence of a compensation handler, which an Error
fails, or it passed its instance's root. Either way a raising Activity writes its outputs first, and leaves unless the
instance ends (`hostLeaves`). An Escalation that passed the root changes nothing but its thrower's leave (§10.5.1:
"execution continues at the location of throwing"; CIB-INT-0021), and so does one the search stopped with at a
compensation handler's context, a project interpretation (A4, cold-reviewed 2026-12-08): the stop is the profile's
(COMPH-FAIL-01), past which the search offers nothing, and failing the handler would make an Escalation critical; the
handler goes on and its run continues when it completes. A Cancel always finds a catcher: admission admits a Cancel End only directly in a Transaction with a Cancel boundary
(`throw.cancel.outsideTransaction`, `throw.cancel.uncaught`), which the search reaches first. -/
def exhausted (hooks : PropagationHooks) (ctx : Ctx) (raised : Raised) (origin : Origin)
    (handler : Option ScopeOccurrenceId) (state : State) : Outcome :=
  match raised, handler with
  | .error code message, some context => do
    let left ← hostLeaves hooks ctx origin (some State.root) state
    let related ← hooks.handlerFailed ctx context origin state
    .ok (left.signal (.endInstance .failed (some { code, message, occurrence := throwerRef left origin, related })))
  | .error code message, none => unhandledError hooks ctx code message origin state
  | .escalation _, _ => (hostLeaves hooks ctx origin none state).map (throwerLeaves ctx origin)
  | .cancel, _ => .error (.semanticFailure .invariant "cancel-uncaught")

/-- The search decided at a catcher whose event scope is `scope`: write its code and message variables from there
outward, at once, then let a raising Activity leave (`hostLeaves`). CIB sets the variables on the execution of the
boundary's host or of the Event Sub-Process's enclosing scope (`BpmnExceptionHandler.java:146-153`, CIB-EXT-0028)
before it destroys anything, so the outputs that run next read them where `setVariable` left them: in a local of their
name on the event scope's chain, else at the nearest owner or the root. A raising Activity's outputs therefore read
them behind its own locals and behind the locals of every scope between it and the event scope, and never when the
event scope lies in another instance, a Call's boundary or a catcher in a caller. Admission refuses the variables
unless the profile selects them. `removed` is what the catcher interrupts, if it does (`hostLeaves`). -/
def catchDecided (hooks : PropagationHooks) (ctx : Ctx) (origin : Origin) (scope : ScopeOccurrenceId)
    (writes : List (String × Value)) (removed : Option ScopeOccurrenceId) (state : State) : Outcome := do
  let state ← if writes.isEmpty then .ok state else hooks.writeCaught ctx scope writes state
  hostLeaves hooks ctx origin removed state

/-- Under `ErrorPathOutputs.mapped` a Scope an Error or Escalation boundary interrupts writes its output mappings, after
the catch variables and after a raising Activity inside it has left: CIB sets the variables on the Scope's execution and
then destroys the executions below it, leaf first, and the Scope's own last, each running its output parameters
(`BpmnExceptionHandler.java:146-153`, `PvmAtomicOperationDeleteCascade.java:37-66`, `ExecutionEntity.java:521-525`,
`OutputParameter.execute`, CIB-EXT-0016). Both writes have applied (`catchDecided`), so the mappings read the state as
they find it. `destroy` runs the same parameter list as a normal completion (`IoMapping.java:44-48`), so the outputs
read as `Scopes.completeScope`'s do: under `OutputContext.activityScope` a later one reads an earlier one's write. A
called root the Call's own boundary interrupts stands for the Call (R-56): the Call's output parameters run over its own
frame, after its raised output copies (`callOutputs`), as CIB's cancel destroys the Call's execution, with the Call as
the writer. -/
def interruptedOutputs (ctx : Ctx) (occurrence : ScopeOccurrence) (parent : ScopeOccurrenceId) (state : State) :
    Outcome :=
  let element := occurrence.element.bind ctx.program.element?
  let called := state.calledRoot occurrence.id
  let mappings := (if called then (element.bind (·.envelope?)).map (·.outputs)
    else (element.bind (·.scope?)).map (·.2.envelope.outputs)).getD []
  match ctx.program.options.errorPathOutputs with
  | .mapped =>
    if mappings.isEmpty then .ok state
    else
      let own := if called then ((occurrence.occurrence.bind state.localScope?).map state.ownVariables).getD []
        else state.ownVariables occurrence.id
      let source := if called then (occurrence.occurrence.map state.occurrenceSource).getD (state.scopeSource occurrence.id)
        else state.scopeSource occurrence.id
      let outer := (occurrence.parent.map (state.visible ctx.program)).getD []
      let reads := ctx.outputReads state.logicalTimeMs own [] outer
      (ctx.requireMappingsWith reads mappings).map fun outputs =>
        state.signal (.write parent outputs { rule := .outward, source })
  | .none => .ok state

/-- The scope occurrence a Cancel caught at `occurrence` rolls back (I15): the nearest scope occurrence of the
Transaction on the chain from the raise outward, which is `occurrence` itself, or, when `occurrence` is a
Multi-Instance Transaction's body, whose instances offer no boundaries, the cancelling instance's. The other instances
go on until its run completes; leaving the Activity then cancels them with their runs (D12) and drops the records
completed instances retained in the body, never compensated. -/
def cancelledScope (origin : Origin) (occurrence : ScopeOccurrence) (state : State) : ScopeOccurrenceId :=
  let rec nearest : Nat → ScopeOccurrenceId → ScopeOccurrenceId
    | 0, _ => occurrence.id
    | fuel + 1, current =>
      match state.scopeOf? current with
      | none => occurrence.id
      | some entry =>
        if entry.element == occurrence.element then entry.id
        else (entry.parent.map (nearest fuel)).getD occurrence.id
  nearest (state.scopeMap.size + 1) origin.scope

/-- Leave `occurrence`, held in `parent`, through its caught boundary. A Cancel boundary on a Transaction first
cancels the interior of the Transaction, or of its cancelling instance (`cancelledScope`), and runs the compensation
handlers retained there, and only then takes the boundary's flows
([BPMN 2.0.2 §10.3.5](../../docs/reference/bpmn-2.0.2/README.md) Transaction: the boundary "will direct the flow after
the Transaction has been rolled back and all compensation has been completed"); a Cancel raise has no host. From the
Cancel on, a Transaction it rolls back as a whole is Terminating, which has no "Activity Interrupted" edge (§13.3.2
Figure 13.2), so the items attached to its occurrence, its Timer, Message, Signal and Conditional boundaries, are
disarmed at once (I18), as CIB's Cancel End interrupt deletes their jobs and subscriptions
(`ExecutionEntity.java:575-588`); a Multi-Instance body's stay armed while one instance rolls back (D12). An
interrupting Error or Escalation boundary writes its catch variables from the host, lets a raising Activity leave
(`catchDecided`), and writes the host's output mappings (`interruptedOutputs`; CIB-EXT-0016 for both, as
`deleteCascade` destroys the host either way, `PvmAtomicOperationCancelActivity.java:60`); unless it stands as a job, its
occurrence carries the micro-step's unoffered writes, the catch variables among them, past the host's cancellation
(`State.carryUnoffered`, CIB-EXT-0028). A Call's host is its occurrence in the caller, not the called instance: CIB sets the variables on the execution of the boundary's event
scope, the Call's (`BpmnExceptionHandler.java:146-153`, CIB-EXT-0028), so they start from the Call's own frame
(`State.callerFrame`). Only an Escalation
boundary is non-interrupting (`boundary.error.nonInterrupting`): it writes its code variable from the host's parent,
CIB's flow scope of the boundary (`EscalationHandler.java:80-97`), and its thrower then leaves. -/
def leaveOccurrence (hooks : PropagationHooks) (ctx : Ctx) (raised : Raised) (origin : Origin)
    (occurrence : ScopeOccurrence) (parent : ScopeOccurrenceId) (boundary : Boundary) (writes : List (String × Value))
    (state : State) : Except Failure (State × Bool) := do
  if raised.isCancel then
    -- dynamic-only(mechanism CIB-LIM-0139): admission refuses every boundary's `asyncBefore` (`job.asynchronous.boundary`);
    -- a Cancel boundary takes its flows only as its compensation's resume, which names no job.
    if boundary.envelope.asyncBefore then .error (.unsupported "job.asynchronous.cancelBoundary") else
    let thrown := throwerRef state origin
    let rolledBack := cancelledScope origin occurrence state
    let terminating := match occurrence.occurrence with
      | some activity => if rolledBack == occurrence.id then state.disarm activity else state
      | none => state
    .ok ((terminating.clearInside ctx.positionLe rolledBack).signal (.compensate rolledBack none thrown occurrence.occurrence
      (some (.occur boundary.id parent (.flows boundary.outgoing)))), false)
  else if boundary.interrupting then
    match exitDetour hooks ctx raised origin occurrence.id boundary.id true state with
    | some detoured => .ok (detoured, false)
    | none =>
    let host := if state.calledRoot occurrence.id then state.callerFrame occurrence parent else occurrence.id
    let state ← catchDecided hooks ctx origin host writes (some occurrence.id)
      ((hooks.dropRuns ctx occurrence.id state).withdrawHeld occurrence.id)
    if boundary.envelope.asyncBefore then
      uncarried (interruptedOutputs ctx occurrence parent state >>= fun written =>
        standCaught hooks ctx boundary parent (cancelHost occurrence.occurrence written))
    else (interruptedOutputs ctx occurrence parent state).map fun written =>
      let carried := written.carryUnoffered origin.offers
      (boundary.fire occurrence.occurrence none parent [] carried.2 carried.1, true)
  else
    let state ← catchDecided hooks ctx origin parent writes none state
    if boundary.envelope.asyncBefore then uncarried (standCaught hooks ctx boundary parent (throwerLeaves ctx origin state))
    else .ok (throwerLeaves ctx origin (boundary.fire occurrence.occurrence none parent [] origin.offers state), true)

/-- Whether the thrower of `origin` is one CIB makes a scope, read off its own IL facts (CIB-EXT-0034): it carries
`camunda:inputOutput` parameters of any kind (`Element.parameters`, `BpmnParse.java:4799-4814`) or a boundary other than
a compensation one (`:3290-3301`, where a compensation boundary takes the Activity as its event scope without making it
one). A Multi-Instance thrower raises in its instance's scope occurrence, never directly at the root. -/
def throwerIsScope (ctx : Ctx) (origin : Origin) : Bool :=
  (ctx.program.element? origin.element).any fun element =>
    !element.parameters.1.isEmpty || !element.parameters.2.isEmpty ||
      element.envelope?.any (·.boundaries.any (!·.subscription.trigger.isCompensation))

/-- Under `RaisedCallOutputs.atCalledRoot` (CIB-EXT-0034) a called root the search visits passes its Call's outputs,
except where the root's own Event Sub-Process `catches` a raise of a thrower that is no scope (`throwerIsScope`) running
directly at the root beside another path (`Ctx.lastPath`). CIB's walk then starts at the thrower's concurrent execution,
not the process-instance execution (`tree/ActivityExecutionHierarchyWalker.java:52-54`), and stops at that catch before
its propagator (`tree/OutputVariablesPropagator.java:34-48`) sees the root (`BpmnExceptionHandler.java:111-117`), so
nothing passes (retained `error-caught-at-busy-root`). A thrower CIB makes a scope starts the walk at its own
execution, whose flow scope maps onto the process-instance execution (`:55-58`), so the outputs pass; so do they for
a thrower alone at the root, which runs on that execution, and for a catcher further out, the Call's own boundary
included (retained `caught-at-busy-called-root`). An Error End Event has left before its raise; an Escalation throw and
a raising Activity still stand, and `lastPath` passes them. -/
def passCallOutputs (hooks : PropagationHooks) (ctx : Ctx) (origin : Origin) (catches : Bool) (occurrence : ScopeOccurrence)
    (state : State) : Outcome :=
  match ctx.program.options.raisedCallOutputs with
  | .atCalledRoot =>
    if !state.calledRoot occurrence.id then .ok state
    else if catches && origin.scope == occurrence.id && !throwerIsScope ctx origin &&
        !origin.thrower.any (ctx.lastPath state occurrence.id) then .ok state
    else hooks.callOutputs ctx occurrence state
  | .none => .ok state

/-- Whether a search passes a compensation handler's context on through the handler's model scopes. -/
def propagatesFromHandler (ctx : Ctx) : Bool :=
  match ctx.program.options.compensationHandlerFailure with
  | .propagatesFromHandler => true
  | .failsInstance => false
  | .selected _ => false

/-- A non-interrupting boundary of a compensated subject that caught at its handler's context writes its catch
variables from `scope`, the scope occurrence holding the subject's record, which declares the subject and is no
compensation context (`contextCatcher`), fires into it, and the thrower leaves, as `leaveOccurrence` lets one write from
and leave into its host's parent. -/
def contextFires (hooks : PropagationHooks) (ctx : Ctx) (origin : Origin) (scope : ScopeOccurrenceId)
    (boundary : Boundary) (writes : List (String × Value)) (state : State) : Except Failure (State × Bool) := do
  let state ← catchDecided hooks ctx origin scope writes none state
  if boundary.envelope.asyncBefore then uncarried (standCaught hooks ctx boundary scope (throwerLeaves ctx origin state))
  else .ok (throwerLeaves ctx origin (boundary.fire none none scope [] origin.offers state), true)

/-- Search outward from `current`; `fuel` bounds the walk by the number of scope occurrences, and `jumped` is
`some raising` when the search reached `current` from a compensation handler's context, with the handler the raise runs
in. The search ends at the scope occurrence of a compensation handler (COMPH-FAIL-01), except under
`propagatesFromHandler`, where it goes on through the handler's model scopes (CIB-INT-0038): CIB runs the handler in a
compensating execution under the throwing one, which carries its variables (`CompensationUtil.java:62-75`), but walks
the handler's model flow scopes, each mapped onto an execution (`tree/ActivityExecutionHierarchyWalker.java:44-73`).
So the context offers what `contextCatcher` offers of the completed subject, and the search goes on from the scope
occurrence holding the subject's record (`Compensable.scope`), where every Event Sub-Process is a candidate
(`jumpCandidates`), never from the context's parent, the trigger's scope occurrence; a group's context passes on the
handler it was reached from. That scope occurrence is the subject's parent's, a group's context or, for a
Multi-Instance instance's record, the body's, unless `ImplicitCompensation.refused` moved the record outward when a
Sub-Process without a handler completed; no profile selects both. A Multi-Instance instance contributes no
boundaries. Each called root it visits passes the Call's outputs (`passCallOutputs`) before any catcher there or further
out begins, caught or not (CIB registers `tree/OutputVariablesPropagator.java:34-43` as a pre-visitor of both
searches). An interrupting Event Sub-Process carries the micro-step's unoffered writes, the catch variables among them, to
its begin, which offers them once it has withdrawn what it interrupts (`State.carryUnoffered`, CIB-EXT-0028). -/
def searchScopes (hooks : PropagationHooks) (ctx : Ctx) (raised : Raised) (origin : Origin) (state : State) :
    Nat → Option (Option ElementId) → Option ScopeOccurrenceId → Except Failure (State × Bool)
  | 0, _, _ => uncarried (exhausted hooks ctx raised origin none state)
  | _, _, none => uncarried (exhausted hooks ctx raised origin none state)
  | fuel + 1, jumped, some current =>
    match state.scopeOf? current with
    | none => .error (.semanticFailure .invariant "raise-from-missing-scope")
    | some occurrence =>
      let role := ctx.scopeRole state occurrence.id
      if role == .compensationHandler then
        if !propagatesFromHandler ctx then uncarried (exhausted hooks ctx raised origin (some occurrence.id) state)
        else match hooks.handlerRecord ctx occurrence.id state with
          | none => .error (.semanticFailure .invariant "compensation-context-without-record")
          | some record => do
            let raising := record.handler.orElse fun _ => jumped.join
            match ← contextCatcher ctx raised state record raising with
            | some (boundary, writes) => contextFires hooks ctx origin record.scope boundary writes state
            | none => searchScopes hooks ctx raised origin state fuel (some raising) (some record.scope)
      else do
      let handlers := decidedOnly origin (· == occurrence.id) (·.1) (levelCandidates ctx origin state occurrence jumped)
      let handled := best? ctx raised (·.2.1.trigger) handlers
      let attached := decidedOnly origin (· == occurrence.id) (·.id) <| match occurrence.element, occurrence.parent with
        | some element, some _ => if role == .multiInstanceInstance then [] else boundariesOf ctx element
        | _, _ => []
      let bounded := best? ctx raised (·.subscription.trigger) attached
      let state ← passCallOutputs hooks ctx origin handled.isSome occurrence state
      match handled, bounded, occurrence.parent with
      | some ((element, _, interrupting), writes), _, _ =>
        match (if interrupting then exitDetour hooks ctx raised origin occurrence.id element false state else none) with
        | some detoured => .ok (detoured, false)
        | none =>
        let state := if interrupting then (hooks.dropRuns ctx occurrence.id state).withdrawHeld occurrence.id else state
        let decided ← catchDecided hooks ctx origin occurrence.id writes (if interrupting then some occurrence.id else none) state
        let carried := if interrupting then decided.carryUnoffered origin.offers else (decided, origin.offers)
        let begun := carried.1.signal
          (.begin { element, scope := occurrence.id, handled := handledFailure decided raised origin, offers := carried.2 })
        .ok (if interrupting then begun else throwerLeaves ctx origin begun, true)
      | none, some (boundary, writes), some parent =>
        leaveOccurrence hooks ctx raised origin occurrence parent boundary writes state
      | none, _, _ => searchScopes hooks ctx raised origin state fuel none occurrence.parent

/-- `Signal.raise`. An Activity that raised the event (`origin.host`) is still running: its own boundaries are searched
first, and a catching one installs its variables through the Activity's frame before the Activity leaves with its
mapped Error-path outputs, as CIB sets them on the task's execution before destroying it
(`BpmnExceptionHandler.java:146-154`, CIB-EXT-0028). Otherwise the search goes on outward with the Activity still
standing, and it leaves where the search decides (`hostLeaves`). An Error exit's re-raise searches the same way but
offers only the catch its throw decided (`decidedOnly`). A catcher that continues at once carries the writes the raise
left unoffered (`Origin.offers`), and an interrupting one the micro-step's own (`State.carryUnoffered`), to its begin
(`Boundary.fire`'s `Signal.occur`, an Event Sub-Process's `BeginRequest.offers`), where CIB dispatches them, at the
catcher's activity start (`PvmAtomicOperationActivityStart.java:30-34`);
the answer says whether one did, and any other exit leaves them to the raise (`uncarried`). -/
def raise (hooks : PropagationHooks) (ctx : Ctx) (raised : Raised) (origin : Origin) (state : State) :
    Except Failure (State × Bool) :=
  let hostBoundaries := decidedOnly origin (fun scope => (state.exitOwner? scope).any fun owner => origin.host == some owner.id)
    (·.id) <|
    if ctx.runsAsInstance state origin.element origin.scope || (ownStart? ctx origin state).isSome then []
    else boundariesOf ctx origin.element
  match origin.host, best? ctx raised (·.subscription.trigger) hostBoundaries with
  | some host, some (boundary, writes) =>
    if boundary.envelope.asyncBefore then
      uncarried (hooks.mappedErrorOutputs ctx origin (lastWrites writes) state >>= fun written =>
        standCaught hooks ctx boundary origin.scope (raisedLeave host written))
    else
      (hooks.mappedErrorOutputs ctx origin (lastWrites writes) state).map fun written =>
        let carried := written.carryUnoffered origin.offers
        (boundary.fire none none origin.scope [] carried.2 (raisedLeave host carried.1), true)
  | _, _ => searchScopes hooks ctx raised origin state (state.scopeMap.size + 1) none
      (some ((ownStart? ctx origin state).getD origin.scope))

end Kernel.Feature.Propagation
