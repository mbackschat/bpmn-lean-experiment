module

public import Kernel.Hooks

/-! # Scopes: Sub-Processes, Transactions and Event Sub-Processes

Owns matching on `ScopeKind`. Entering a Scope evaluates its input mappings against the variables visible from the
parent occurrence and makes them the new occurrence's local variables; its begin then arms the Scope's boundaries and
Event Sub-Process starts (R-69), and its behaviour begins its start Event inside the occurrence. A re-entered Scope is a fresh occurrence with a
fresh activation and freshly evaluated locals.

An idle Scope evaluates its output mappings against the variables visible inside the occurrence and completes through
the pipeline, which leaves the occurrence, writes the outputs from the parent outward and takes the Scope's outgoing
flows. A Transaction that completes normally completes like an embedded Sub-Process; its cancellation belongs to
`Kernel.Feature.Propagation` and `Kernel.Feature.Compensation`.
-/

public section

namespace Kernel.Feature.Scopes

/-- `Ctx.eventStart`: the start subscription and interrupting flag of an Event Sub-Process. -/
def eventStart (payload : ScopePayload) : Option (Subscription × Bool) :=
  match payload.kind with
  | .eventSubProcess start interrupting => some (start, interrupting)
  | .embedded => none
  | .transaction _ => none

/-- The start Event that begins an occurrence of `scope`: the triggered start of an Event Sub-Process, the none start
of any other Scope. -/
def innerStart? (ctx : Ctx) (scope : ElementId) (payload : ScopePayload) : Option ElementId :=
  let starts : List (Header × StartPayload) := (ctx.program.children (some scope)).filterMap Element.start?
  let chosen : Option (Header × StartPayload) := match payload.kind with
    | .eventSubProcess _ _ => starts.find? (·.2.subscription.isSome)
    | .embedded => starts.find? (·.2.subscription.isNone)
    | .transaction _ => starts.find? (·.2.subscription.isNone)
  chosen.map (·.1.id)

/-- The children that begin when a Scope without a start Event is entered (`Element.beginsImplicitly`). A Gateway or
Event among them is refused (`scope.implicitStart` at admission). -/
def implicitStart (ctx : Ctx) (scope : ElementId) : Except Failure (List ElementId) :=
  (ctx.program.children (some scope)).foldlM (fun begun child =>
    if !child.beginsImplicitly then .ok begun
    else if child.activity?.isSome || child.scope?.isSome then .ok (begun ++ [child.header.id])
    else .error (.unsupported "scope-implicit-start")) []

/-- Enter the Scope's occurrence with its input mappings as locals, answering the scope occurrence it entered, or, where
a Data Association's source is unavailable, do what `unavailable` says. Its boundaries and Event Sub-Process starts are
opened by its begin after the entry (R-69, `Step.scopeEntry`), its start Event begun by `behaveSubProcess` after them. -/
def enter (ctx : Ctx) (header : Header) (payload : ScopePayload) (occurrence : Occurrence)
    (unavailable : Except Failure (State × Option ScopeOccurrenceId)) (state : State) :
    Except Failure (State × Option ScopeOccurrenceId) := do
  let some locals ← ctx.evaluateMappings (state.evalContext ctx.program occurrence.scope) payload.envelope.inputs
    | unavailable
  let (state, scope) := (state.recordOwned occurrence locals).enterScope header.id occurrence.scope locals (some occurrence.id)
  .ok (state, some scope)

/-- `Hooks.behaveSubProcess`: begin the entered Scope's start Event inside the scope occurrence `scope` it entered, the
reservation `entry.inner` for a triggered Event Sub-Process, or the children a Scope without a start Event begins. -/
def behaveSubProcess (ctx : Ctx) (header : Header) (payload : ScopePayload) (entry : ScopeEntry) (scope : ScopeOccurrenceId)
    (state : State) : Outcome := do
  match innerStart? ctx header.id payload with
  | some start => .ok (state.signal (.begin { element := start, scope, reserved := entry.inner }))
  | none =>
    match ← implicitStart ctx header.id with
    | [] => .error (.semanticFailure .invariant "scope-without-start-event")
    | begun => .ok (begun.foldl (fun state element => state.signal (.begin { element, scope })) state)

/-- `Hooks.enterSubProcess`: a Scope's occurrence began. An interrupting Event Sub-Process first withdraws the boundaries of
the Sub-Process whose scope occurrence it interrupts (`State.withdrawHost`, CIB-INT-0044), then clears that occurrence,
its other Event Sub-Process starts included ([BPMN 2.0.2 §13.5.4](../../docs/reference/bpmn-2.0.2/README.md)), keeping
its own occurrence and its start Event's reservation. A triggered start's firing withdrew both already
(`Feature.Subscriptions.fireEventStart`); a start a raised Error or Escalation begins (`Feature.Propagation`) withdraws
them here. Whether it interrupts is `Ctx.eventStart`'s reading, never the IL's declared flag, which a Compensation
start does not apply (`Feature.Subscriptions.startInterrupts`). Under `InterruptedScopeEnd.terminated` the cleared
occurrence is marked, which is how the Sub-Process leaves once idle (`completeScope`). Where the handler's end ends the
instance (`Ctx.interruptionEndsInstance`), the Error that began it is recorded with the clearing (`State.handledError`),
so a second such begin that clears the first handler replaces its Error too, whichever was raised first. -/
def enterSubProcess (ctx : Ctx) (header : Header) (payload : ScopePayload) (occurrence : Occurrence) (entry : ScopeEntry)
    (state : State) : Except Failure (State × Option ScopeOccurrenceId) :=
  match payload.kind with
  | .embedded => enter ctx header payload occurrence (.ok (state.hold occurrence, none)) state
  | .transaction _ => enter ctx header payload occurrence (.ok (state.hold occurrence, none)) state
  | .eventSubProcess _ _ =>
    if occurrence.incoming.isSome then .error (.semanticFailure .invariant "flow-into-event-subprocess")
    else
      match ctx.eventStart payload with
      | none => .error (.semanticFailure .invariant "event-subprocess-without-start-reading")
      | some (_, interrupting) =>
        let cleared :=
          if interrupting then
            let cleared := (state.withdrawHost occurrence.scope).clearInside ctx.positionLe occurrence.scope
              (occurrence.id :: entry.inner.toList)
            let cleared := if ctx.interruptedEnds then cleared.interrupt occurrence.scope else cleared
            if ctx.interruptionEndsInstance occurrence.scope then cleared.handling entry.handled else cleared
          else state
        enter ctx header payload occurrence
          -- dynamic-only(mechanism PLAN:A5b): whether a source is set is the run's data; an Event Sub-Process cannot wait in Ready
          (.error (.unsupported "event-subprocess-input-unavailable")) cleared

/-- How an idle Scope's owner leaves: by its outgoing flows, but an instance of a loop whose work an interrupting Event
Sub-Process ended as a terminated one, which its body counts and passes over (BPMN 2.0.2 §13.3.7). -/
def leaveOf (owner : Occurrence) (interrupted : Bool) : Leave :=
  if interrupted && owner.continuation.body?.isSome then .raised else .outgoing

/-- An idle Scope's outputs read its own variables, then the parent's chain they are written into
(`Ctx.outputReads`). A Scope an interrupting Event Sub-Process ended (`State.interrupted`) runs none, since BPMN selects
an OutputSet upon completion and this Activity never completes (BPMN 2.0.2 §13.3.2). An interrupting Event Sub-Process
of the root whose end ends the instance (`Ctx.interruptionEndsInstance`) then ends it: failed with the Error it handled
(`State.handledError`), else terminated (BPMN 2.0.2 §13.5.4, §13.2). -/
def completeScope (ctx : Ctx) (_ : Header) (payload : ScopePayload) (scope : ScopeOccurrence) (owner : Occurrence)
    (state : State) : Outcome := do
  let outer := (scope.parent.map (state.visible ctx.program)).getD []
  let reads := ctx.outputReads state.logicalTimeMs (state.ownVariables scope.id) [] outer
  let outputs ← ctx.requireMappingsWith reads (if state.interrupted.contains scope.id then [] else payload.envelope.outputs)
  let left := state.signal (.complete owner.id (leaveOf owner (state.interrupted.contains scope.id)) outputs .outward)
  if (ctx.eventStart payload).any (·.2) && ctx.interruptionEndsInstance owner.scope then
    .ok (left.signal (match state.handledError with
      | some failure => .endInstance .failed (some failure)
      | none => .endInstance .terminated none))
  else .ok left

end Kernel.Feature.Scopes
