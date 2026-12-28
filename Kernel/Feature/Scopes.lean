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

/-- Enter the Scope's occurrence with its input mappings, read outside the Scope (`State.outsideContext`), as locals,
answering the scope occurrence it entered, or, where a Data Association's source is unavailable, do what `unavailable`
says. Its boundaries and Event Sub-Process starts are opened by its begin after the entry (R-69, `Step.scopeEntry`), its
start Event begun by `behaveSubProcess` after them. -/
def enter (ctx : Ctx) (header : Header) (payload : ScopePayload) (occurrence : Occurrence)
    (unavailable : Except Failure (State × Option ScopeOccurrenceId)) (state : State) :
    Except Failure (State × Option ScopeOccurrenceId) := do
  let some locals ← ctx.evaluateMappings (state.outsideContext ctx.program header.id occurrence.scope) payload.envelope.inputs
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

/-- An Event Sub-Process whose InputSet is unavailable at its trigger waits held on the state its interruption made,
which its release enters (R-24); the start Event's reservation goes with the hold, never carried across a commit, so the
release begins a fresh one. An interrupting one (`interrupts`) drops it here, by clearing its scope occurrence once more
of all but its own occurrence: queued, the cancellation would stand behind the work of a caller's handler of the same
Signal, which removes the called process and the reservation with it. An unbegun reservation goes without a journal entry
either way (`State.clearInside`, `State.cancelOccurrence`). Only a closed Timer hands a non-interrupting one a
reservation (`Feature.Subscriptions.afterFiring`), as its input's first work, so nothing stands ahead of the queued
cancellation. -/
def heldStart (ctx : Ctx) (interrupts : Bool) (occurrence : Occurrence) (inner : Option OccurrenceId) (state : State) : State :=
  match inner with
  | some reserved =>
    if interrupts then (state.clearInside ctx.positionLe occurrence.scope [occurrence.id]).hold occurrence
    else (state.hold occurrence).signal (.cancel reserved)
  | none => state.hold occurrence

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
        -- An Event Sub-Process that stands its `asyncBefore` begins only in its job's run, which follows the
        -- clearing its firing queued (R-06, `Subscriptions.standFired`).
        let interrupts := interrupting && !ctx.program.standsParent header.id
        let cleared :=
          if interrupts then
            ctx.interruptInside occurrence.scope (occurrence.id :: entry.inner.toList) entry.handled state
          else state
        enter ctx header payload occurrence (.ok (heldStart ctx interrupts occurrence entry.inner cleared, none)) cleared

/-- How an idle Scope's owner leaves: by its outgoing flows, but an instance of a loop whose work an interrupting Event
Sub-Process ended as a terminated one, which its body counts and passes over (BPMN 2.0.2 §13.3.7). -/
def leaveOf (owner : Occurrence) (interrupted : Bool) : Leave :=
  if interrupted && owner.continuation.body?.isSome then .raised else .outgoing

/-- An idle Scope completes through its owner, whose outputs `Step` resolves (`Outputs.scope`). An interrupting Event
Sub-Process of the root whose end ends the instance (`Ctx.interruptionEndsInstance`) then ends it: failed with the Error
it handled (`State.handledError`), else terminated (BPMN 2.0.2 §13.5.4, §13.2). -/
def completeScope (ctx : Ctx) (_ : Header) (payload : ScopePayload) (scope : ScopeOccurrence) (owner : Occurrence)
    (state : State) : Outcome := do
  let left := state.signal (.complete owner.id (leaveOf owner (state.interrupted.contains scope.id)) (.scope scope.id) .outward)
  if (ctx.eventStart payload).any (·.2) && ctx.interruptionEndsInstance owner.scope then
    .ok (left.signal (match state.handledError with
      | some failure => .endInstance .failed (some failure)
      | none => .endInstance .terminated none))
  else .ok left

end Kernel.Feature.Scopes
