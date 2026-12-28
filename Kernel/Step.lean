module

public import Kernel.Hooks
public import Kernel.Step.Commit
public import Kernel.Step.Idle
public import Kernel.Step.Order
public import Kernel.Step.Jobs
public import Kernel.Step.Stale
public import Kernel.Step.Inputs
public import Kernel.Step.Offer
public import Kernel.Step.OfferQueue
public import Kernel.Step.Finish
public import Kernel.Step.Context
public import Kernel.Step.Release
public import Kernel.Step.Deferred
public import Kernel.Step.Begin
public import Kernel.Step.Outputs
public import Kernel.Step.Root
public import Kernel.Step.Budget

/-! # Step

The single step function. It owns dispatch on element kind, event role, input kind, signal and continuation, the one
completion pipeline, and the order in which hooks run. An input's own transition comes first, then the closure: hand
the next signal to its hook; else route the next token to the element at the end of its flow, or dispatch the
deferred begin it is as its `begin` signal; else complete one idle scope occurrence; until none is left. A closure
that would run a unit beyond `closureBound` units after the input's own micro-step, or beyond `closureWorkBound` state
entries its units scan together (`spend`), is `unsupported`, never silently truncated. Each of those is one micro-step
and appends one `Transition` to the journal; a completion that is the only signal a micro-step enqueued runs inside
that micro-step, so a pass-through element begins and completes in one transition.

A scope occurrence is idle when it holds no token, no blocking open item, no begun occurrence and no child
occurrence, and no slot keeps it alive. An idle Scope element is completed by its hook, an idle called instance's root
by its Call Activity's, an idle Multi-Instance body by its feature; an idle process root completes the instance,
removing the passive items left in it. An Activity's local-variable scope occurrence has no completion of its own: the
completion pipeline disposes of it with its Activity.

How a micro-step's draft becomes a journalled transition is `Kernel.Step.Commit`; how a closure's failure becomes its
input's outcome where CIB runs the work in a job is `Kernel.Step.Jobs`; what becomes of a queued signal whose target an
interruption removed is `Kernel.Step.Stale`; what an input states besides its payload, and the transitions of a command
and an effect result, are `Kernel.Step.Inputs`; which parked joins a quiescent closure fires is `Kernel.Step.Offer`; the
context a hook reads is `Kernel.Step.Context`; what a deferred action does is `Kernel.Step.Deferred`; the counter a begun occurrence numbers on and the feature it is handed
to are `Kernel.Step.Begin`; what a start input runs in the fresh instance is `Kernel.Step.Root`.
-/

public section

namespace Kernel.Step

/-- The name a transition records for a signal. -/
def signalName : Signal → String
  | .raise _ _ => "raise"
  | .begin _ => "begin"
  | .complete _ _ _ _ => "complete"
  | .write _ _ _ => "write"
  | .remove _ _ _ => "remove"
  | .occur _ _ _ _ _ _ => "occur"
  | .cancel _ => "cancel"
  | .fire _ _ => "fire"
  | .endInstance _ _ => "endInstance"
  | .compensate _ _ _ _ _ => "compensate"
  | .compensationReady _ _ _ => "compensationReady"
  | .interrupt _ _ => "interrupt"
  | .release _ => "release"

/-- What follows an occurrence that left: its continuation, or, for one raised away, only a Multi-Instance body or a
compensation run, which learns that its instance or handler ended without completing (`Hooks.instanceEnded`,
`Hooks.handlerEnded`). A completed instance goes on only once its writes' offer (`Hooks.evaluateTaken`) removed nothing
of it: else the body's interrupt ends the loop, the instance stays completed and is only checked (CIB-INT-0042, the
multi-instance semantics' Interruption), as CIB dispatches them before the instance's leave goes on (`PvmExecutionImpl.java:2093-2111`). -/
def continueAfter (hooks : Hooks) (ctx : Ctx) (occurrence : Occurrence) (leave : Leave) (writes : List (String × Value))
    (state : State) : Outcome :=
  let raised := match leave with
    | .raised => true
    | .outgoing | .flows _ => false
  match occurrence.continuation with
  | .flow => if raised then .ok state else hooks.outflow ctx occurrence leave state
  | .multiInstance body =>
    if raised then hooks.instanceEnded ctx body occurrence state else do
    let (offered, interrupted) ← hooks.evaluateTaken ctx occurrence.scope (state.writes.drop state.draft.offered) state
    let marked := markOffered .ran state offered
    if interrupted then (fun _ => marked) <$> hooks.instanceCompleted ctx body occurrence writes .interrupted marked
    else hooks.instanceCompleted ctx body occurrence writes .counted marked
  | .compensation _ =>
    if raised then hooks.handlerEnded ctx occurrence state else hooks.handlerCompleted ctx occurrence state

/-- The one completion pipeline: disarm, select, run the end listeners (`Hooks.listen`), resolve the outputs, write,
retain, continue, remove and journal, in that order. CIB runs end listeners before the output mappings
(`PvmAtomicOperationTransitionNotifyListenerEnd.java:40-58`, then `ExecutionEntity.java:518-525`), so the outputs read
what the listeners wrote, which are offered to the open Conditionals first (`listenEnd`); a listener's raise ends the
completion, the raise's search taking the occurrence. The occurrence's
record and owned scope go before its continuation runs, so that a continuation leaving its instance or handler scope
does not cancel the occurrence that just completed. An occurrence raised away gets no retention, outflow or
continuation, only a body's or a compensation run's notice (`continueAfter`). A Sub-Process an interrupting Event
Sub-Process ended (`State.interruptedIn`) is journalled cancelled although its flow goes on, since it never completed
(CIB-INT-0007). A completion naming an occurrence that is gone is an invariant failure (`queued-work-occurrence-gone`),
never dropped, which `Step.gone` refuses first and argues no admitted schedule reaches (a 2026-11-11 probe catching one
throw at interrupting Signal boundaries on a Sub-Process and on a task inside it did not). Signals run first in, first
out, so a thrower's completion runs before any cancellation its receivers queue. The kernel thus completes a thrower its receiver then
removes, where CIB leaves it only after its receivers ran (`ThrowSignalEventActivityBehavior#execute`); the order
matters only once a per-activity end state is observed. A caught boundary's completion first offers the writes the raise it
caught left unoffered (`offers`, `offerCaught`), and leaves nothing where a firing they cause interrupts it. -/
def complete (hooks : Hooks) (ctx : Ctx) (id : OccurrenceId) (leave : Leave) (outputs : Outputs) (rule : WriteRule)
    (offers : List WriteEvent) (state : State) : Outcome := do
  let some occurrence := state.occurrence? id | .error (.semanticFailure .invariant "queued-work-occurrence-gone")
  let some sourceType := ctx.program.sourceType? occurrence.element | .error (.semanticFailure .invariant "complete-without-element")
  let (state, occurrence) := state.startReserved occurrence sourceType
  let (state, cut) ← offerCaught hooks ctx occurrence offers (state.closeOwnItems id)
  if cut then return state
  let state ← hooks.leave ctx occurrence state
  let leave ← hooks.select ctx occurrence leave state
  let (state, through) ← listenEnd hooks ctx occurrence leave state
  if !through then return state
  let writes ← resolveOutputs ctx occurrence outputs state
  let state ← hooks.writeOutputs ctx occurrence.scope writes { rule, source := .occurrence (state.keyOf occurrence) } state
  let key := state.keyOf occurrence
  let terminal := if state.interruptedIn id then .cancelled else .completed
  match leave with
  | .raised => continueAfter hooks ctx occurrence leave writes ((state.removeOccurrence ctx.positionLe id).recordEnd key .cancelled)
  | .outgoing | .flows _ =>
    let state ← hooks.completed ctx occurrence state
    let state := state.removeOccurrence ctx.positionLe id
    -- An `asyncAfter` boundary lies before the continuation, though the completion's fact is journalled after it.
    let state ← deferred ctx.program (state.recordEnd key terminal) <| continueAfter hooks ctx occurrence leave writes state
    .ok (state.recordEnd key terminal)

/-- A subscription an Activity opened goes back to its Activity; every other one, an asynchronous continuation's job
included, to `Hooks.trigger`. -/
def fireItem (hooks : Hooks) (ctx : Ctx) (item : OpenItem) (fired : Fired) (state : State) : Outcome :=
  if item.kind.view.job.isSome then hooks.trigger ctx item fired state else
  match (ctx.program.element? item.element).bind (·.activity?) with
  | some (header, payload) => hooks.triggerActivity ctx header payload item fired state
  | none => hooks.trigger ctx item fired state

/-- The one writer of `State.status`: everything left in the instance goes first, journalled in the order positions
`le` orders (`State.clearInside`). -/
def endInstance (le : Issue → Issue → Bool) (status : InstanceStatus) (failure : Option InstanceFailure) (state : State) :
    State :=
  { state.clearInside le State.root with status, failure }

/-- The process end listeners of an instance a micro-step stopped, marked cancelled for a cancelled instance (R-18),
run by `conclude` after the cancelled occurrences' end listeners, as CIB fires the process's end last
(`PvmAtomicOperationDeleteCascade.java:36-68`, `PvmAtomicOperationProcessEnd.java`); a running instance runs none. Only
the micro-step that stops the instance meets it stopped: settle runs none after, and an input to a stopped instance is
rejected. -/
def processEnd (hooks : Hooks) (ctx : Ctx) (state : State) : Outcome :=
  match state.status.endMark? with
  | none => .ok state
  | some cancelled => hooks.processListen ctx (.end cancelled) State.root state

/-- What a queued signal does, the targets it names and the element it runs for (`Kernel.Step.Stale`). A write, a removal,
a compensation and an instance's end name none: a failure of theirs is at the micro-step that queued them (`microStep`).
A raise offers the writes it carries (`Origin.offers`, `State.raiseCarrying`) once its catch has queued its removal and
continuation, so a firing they cause runs behind them, unless a catcher it queued carries them to its begin, as
`Hooks.raise` answers: one that stands as a job, an Error exit's detour and an uncaught raise carry none. -/
def signalWork (hooks : Hooks) (ctx : Ctx) : Signal → SignalWork
  | .raise event origin =>
    { subject := fun _ => some origin.element
      ends := fun _ => true, run := fun state => do
        let (raised, carried) ← hooks.raise ctx event origin state
        if carried then .ok raised else hooks.written ctx origin.offers raised }
  | .begin request =>
    { scopes := [request.scope], acts := beginActs request, subject := fun _ => some request.element, run := begin hooks ctx request }
  | .complete occurrence leave outputs rule =>
    { completion := true, acts := [occurrence], subject := fun state => (state.occurrence? occurrence).map (·.element)
      ends := fun state => (state.occurrence? occurrence).any (·.continuation.body?.isSome)
      run := complete hooks ctx occurrence leave outputs rule [] }
  | .write scope writes writer => { requires := [scope], changes := true, run := hooks.writeOutputs ctx scope writes writer }
  | .remove scope names source => { requires := [scope], changes := true, run := hooks.removeVariables ctx scope names source }
  | .occur element scope leave writes rule offers => { scopes := [scope], subject := fun _ => some element, run := fun state => do
    requireScope state scope
    let (state, occurrence) := state.reserve element scope
    complete hooks ctx occurrence.id leave (.values writes) rule offers state }
  | .cancel occurrence => { acts := [occurrence], run := fun state => .ok (state.cancelOccurrence ctx.positionLe occurrence) }
  | .fire item fired =>
    { subject := fun state => state.openItems[item]?.map (·.element)
      run := fun state =>
        match state.openItems[item]? with
        | some open_ => fireItem hooks ctx open_ fired state
        | none => .ok state }
  | .endInstance status failure =>
    { run := fun state => .ok (endInstance ctx.positionLe status failure state) }
  | .compensate scope activity trigger leave resume =>
    { requires := [scope], run := hooks.compensate ctx scope activity trigger leave resume }
  | .compensationReady scope trigger ordinal =>
    { requires := [scope], ready := some (scope, trigger, ordinal)
      run := hooks.compensationReady ctx scope trigger ordinal }
  | .interrupt scope element =>
    { requires := [scope], subject := fun _ => some element, run := fun state => .ok (interruptBehind ctx scope element state) }
  | .release occurrence =>
    { subject := fun state => (state.occurrence? occurrence).map (·.element), run := releaseHeld hooks ctx occurrence }

/-- Run a queued signal, refused when what it names is gone (`SignalWork.perform`). -/
def dispatchSignal (hooks : Hooks) (ctx : Ctx) (signal : Signal) (state : State) : Outcome :=
  (signalWork hooks ctx signal).perform state

/-- Run a completion when it is the only signal the micro-step enqueued, inside the micro-step, as `dispatchSignal` runs
it (`SignalWork.perform`); never a body's finish, which runs under its own root (`finishOf?`), nor an offered join
firing's, which runs as a unit of its own (`offerFiring`, DC22). -/
def absorb (hooks : Hooks) (ctx : Ctx) (before : Nat) (state : State) : Outcome :=
  match state.batchSignals.drop before with
  | [sole] =>
    let work := signalWork hooks ctx sole
    if work.completion && (finishOf? ctx state work).isNone && !offerFiring ctx state then
      work.perform { state with batchSignals := state.batchSignals.take before }
    else .ok state
  | _ => .ok state

/-- Tell the features what the micro-step removed and wrote, turn the draft, with what they add to it (a dropped
firing), into the transition of the unit `unit` (`journalDraft`), queue the releases its writes make (`queueReleases`,
behind the Conditional firings they offered), and queue the micro-step's batches under `unit` (`State.queueBatch`), a
body's finish and a compensation run's readiness under their group roots (`groupKey?`), each fresh (`groupsFresh`), and
refuse a batch that queues a variable change ahead of a raise or a loop instance's completion (`writeAheadOfEnd`).
`microStep` refused a unit key the closure already ran before its body, and nothing the body, the absorbed completion or
a feature told here runs writes a transition, so the journalled key is new (DC4). -/
def conclude (hooks : Hooks) (ctx : Ctx) (unit : UnitKey) (cause : Cause) (element : Option ElementId)
    (owner : ScopeOccurrenceId) (state : State) : Outcome := do
  let state ← state.draft.cancelled.foldlM (fun state occurrence => hooks.cancelled ctx occurrence state) state
  let state ← processEnd hooks ctx state
  let offered ← hooks.written ctx (state.writes.drop state.draft.offered) state
  let written := queueReleases ctx state.writes (journalDraft unit cause element owner offered)
  let groups ← written.batchSignals.mapM fun signal => groupKey? ctx written (signalWork hooks ctx signal)
  if !groupsFresh written groups then .error (.semanticFailure .invariant "group-key-collision") else
  if writeAheadOfEnd written (written.batchSignals.map (signalWork hooks ctx)) then .error (.semanticFailure .invariant "queued-write-ahead-of-end") else
  .ok { written.queueBatch unit (fun index => groups[index]?.join) with issuing := .ofRoot .seed, issueNext := 0 }

/-- One micro-step: run `body`, absorb its sole completion and record the transition. Each stage's failure is
`deferred` against the state it started from, so a boundary an earlier micro-step or stage crossed counts. Every
identity the micro-step issues is `unit`'s (DC12), numbered from 0. A unit key the closure already ran, or the seed's
reserved root, is an invariant failure before the body runs, never a second transition under one key (DC4): the issuer
reset needs `unit` to hold no issue yet (`Laws.State.IssuerFresh`), which a unit that never ran guarantees, so a command
that commits ran each unit once and its issues are fresh; a failed command's issues are discarded with its speculative
state. A failure no queued work located is at `element`, else at the element of the micro-step that queued this one
(`locate`). -/
def microStep (hooks : Hooks) (ctx : Ctx) (unit : UnitKey) (cause : Cause) (element : Option ElementId)
    (owner : ScopeOccurrenceId) (body : State → Outcome) (state : State) : Outcome :=
  let queuer := unit.parent?.bind fun (parent, _) => state.transitions[parent]?.bind (·.element)
  Except.mapError (locate (element <|> queuer)) do
  if state.transitions.contains unit || unit == .ofRoot .seed then
    .error (.semanticFailure .invariant "unit-key-reused") else
  let state := { state with issuing := unit, issueNext := 0 }
  let before := state.batchSignals.length
  let next ← deferred ctx.program state (body state)
  let absorbed ← deferred ctx.program next (absorb hooks ctx before next)
  deferred ctx.program absorbed (conclude hooks ctx unit cause element owner absorbed)

/-- Route a token on `flow`, left by the occurrence `source`, to the element at the end of it,
once the flow's take listeners let it go on (`takeFlow`): an element that stands its `asyncBefore` as a job
(`Element.jobBefore`) has the job opened in its place (`Hooks.standBefore`), which begins the element when it runs;
any other begins. -/
def arrive (hooks : Hooks) (ctx : Ctx) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource)
    (state : State) : Outcome :=
  match ctx.program.target? flow with
  | none => .error (.semanticFailure .invariant "flow-without-target")
  | some element => do
    let (state, goes) ← takeFlow hooks ctx flow scope source state
    if !goes then return state
    if (ctx.program.element? element).any (·.jobBefore) then do
      requireScope state scope
      hooks.standBefore ctx element (some flow) scope state
    else begin hooks ctx { element, scope, incoming := some flow } state

/-- Move one token in its own micro-step: route a flow token to the element at the end of its flow; dispatch a deferred
begin as the `begin` signal it was, with that signal's journal cause; run a deferred action (`runDeferred`). -/
def moveToken (hooks : Hooks) (ctx : Ctx) (unit : UnitKey) (token : Token) (state : State) : Outcome :=
  match token with
  | .flow flow scope source =>
    microStep hooks ctx unit (.arrive flow) (ctx.program.target? flow) scope (arrive hooks ctx flow scope source) state
  | .begin request =>
    let next := Signal.begin request
    microStep hooks ctx unit (.signal (signalName next)) none State.root (dispatchSignal hooks ctx next) state
  | .deferred scope action =>
    microStep hooks ctx unit (.signal "deferred") none scope (fun _ => runDeferred action) state

/-- Complete an idle scope occurrence through the occurrence that owns it: a Scope's by its hook, a called instance's
root by its Call Activity's, a Multi-Instance body by its feature. -/
def completeIdleScope (hooks : Hooks) (ctx : Ctx) (scope : ScopeOccurrence) (state : State) : Outcome :=
  let notScope : Outcome := .error (.semanticFailure .invariant "scope-occurrence-without-scope")
  let toElement (element : Element) (occurrence : Occurrence) : Outcome :=
    match element with
    | .scope header payload => hooks.completeScope ctx header payload scope occurrence state
    | .activity header payload =>
      if scope.calledInstance.isSome then hooks.completeCall ctx header payload scope occurrence state else notScope
    | .event _ _ => notScope
    | .gateway _ _ => notScope
    | .start _ _ => notScope
  match scope.occurrence.bind state.occurrence? with
  | none => notScope
  | some occurrence =>
    match ctx.program.element? occurrence.element with
    | none => notScope
    | some element =>
      match bodyLoop? element occurrence with
      | some (envelope, loop) => hooks.completeBody ctx element.header envelope loop occurrence state
      | none => toElement element occurrence

/-- The scope occurrence of least order position among `scopes` under `le`, the first of those tied (`mergeSort` is
stable), in the order `State.removeOccurrence` leaves owned scope occurrences in. -/
def leastPosition (le : Issue → Issue → Bool) (scopes : List ScopeOccurrence) : Option ScopeOccurrence :=
  (scopes.mergeSort fun a b => le a.position b.position).head?

/-- The scope occurrence of `idleChecks` of least order position (`Ctx.positionLe`, DC25), which the closure completes
through its owner. -/
def idleScope? (ctx : Ctx) (state : State) : Option ScopeOccurrence :=
  if !state.scopes.any (·.id != State.root) then none
  else leastPosition ctx.positionLe (idleChecks state)

/-- The token the closure moves next, and the rest: the oldest under `BranchSchedule.orderInvariant`, whose admitted
models no order changes (`flow.concurrentWrite`); the newest under `declarationDepthFirst` (CIB-OP-0016), where `Flow`
queues a split's flows reversed and `Feature.MultiInstance` a parallel body's instances, so each branch and each
instance runs to its next wait, join or end before the next one starts. Under `declarationDepthFirst` an idle scope
occurrence completes before any token moves, as CIB ends a Sub-Process in the operation that ends its last execution,
before its LIFO queue reaches a sibling branch (`PvmAtomicOperationActivityEnd:105`). -/
def nextToken (ctx : Ctx) (log : RunLog) (state : State) : Option (UnitKey × Token) :=
  match ctx.program.options.branchSchedule with
  | .orderInvariant => earliest log state.queuedTokens
  | .declarationDepthFirst => if (idleScope? ctx state).isSome then none else latest log state.queuedTokens

/-- Fire the join slot `slot` of a round in its turn, as the unit its offer runs under (`UnitKey.offerUnit?`), journalled
with the `idle` cause of the join's scope occurrence. Its offer is computed on `state`, where the round's earlier firings
left their own arrivals consumed and their completions queued; a slot that no longer fires there is an invariant failure,
since a firing takes no other slot's arrivals and adds no position. -/
def fireJoin (hooks : Hooks) (ctx : Ctx) (slot : SlotKey) (state : State) : Except Failure (UnitKey × State) := do
  match ← offerSlot hooks ctx state slot with
  | none => .error (.semanticFailure .invariant "ready-join-refused")
  | some (gateway, scope, occurrence, offered) =>
    match UnitKey.offerUnit? occurrence (offerRound state occurrence) with
    | none => .error (.semanticFailure .invariant "offer-unit-unkeyed")
    | some unit => do pure (unit, ← microStep hooks ctx unit (.idle scope) (some gateway) scope (fun _ => .ok offered) state)

/-- Signals first, in breadth-first key order (`firstBreadth`), then tokens (`nextToken`), then idle scope occurrences,
then the parked joins a quiescent closure offers again, then the instance's completion, once no signal is queued (DC5).
The joins ready at one rest are its round (`readyJoins`), and `round` holds those still to fire: they fire one a step,
each its own unit (`fireJoin`), before any signal they queue runs (DC16). Each unit runs under its unit key, and the run
log `log` records when it ran; the closure's queued work and transitions are content keyed by unit (DC4). Each step
empties the reach reports first, which only `settleIndexed` reads, once the micro-step that made them ran, so every
micro-step runs from a state that reports nothing (`Laws.Step.Unreported`), and a state settles as it does with its
reports emptied (`Laws.Step.settle_unreport`). -/
def settle (hooks : Hooks) (ctx : Ctx) : Nat → Nat → RunLog → List SlotKey → State → Except Failure (State × RunLog)
  | fuel, work, log, round, entered =>
    let state := { entered with reporting := [] }
    if !state.status.isRunning then .ok (state, log)
    else
      let more := match fuel with
        | 0 => none
        | fuel + 1 => some (settle hooks ctx fuel)
      -- every unit's body orders the closure's pending positions by the units `log` records (DC13)
      let body := settleCtx ctx log state
      match round with
      | slot :: round => spend more work state fun more work => do
        let (unit, after) ← fireJoin hooks body slot state
        more work (log.record unit) round after
      | [] =>
      match firstBreadth state.queuedSignals with
      | some (unit, next) => spend more work state fun more work => do
        let after ← microStep hooks body unit (Cause.signal (signalName next)) none State.root (dispatchSignal hooks body next)
          { state with queuedSignals := state.queuedSignals.erase unit }
        more work (log.record unit) [] after
      | none =>
        match nextToken ctx log state with
        | some (unit, token) => spend more work state fun more work => do
          let after ← moveToken hooks body unit token (state.takeToken unit)
          more work (log.record unit) [] after
        | none =>
          match idleScope? (settleCtx ctx log state) state with
          | some scope => spend more work state fun more work =>
            match UnitKey.idleUnit? scope.id with
            | none => .error (.semanticFailure .invariant "idle-unit-unkeyed")
            | some unit => do
              let after ← microStep hooks body unit (.idle scope.id) scope.element scope.id (completeIdleScope hooks body scope)
                state
              more work (log.record unit) [] after
          | none => do
            match ← readyJoins hooks body state with
            | slot :: round => spend more work state fun more work => do
              let (unit, after) ← fireJoin hooks body slot state
              more work (log.record unit) round after
            | [] =>
              if state.idle State.root && state.queuedSignals.isEmpty then spend more work state fun _ _ => do
                let unit := UnitKey.ofRoot (.idle [])
                return (← microStep hooks body unit (.idle State.root) none State.root
                  (fun state => .ok (endInstance body.positionLe .completed none state)) state, log.record unit)
              else .ok (state, log)

/-- Run the unit `enabled` names under its key, as `settle` runs a unit of its family. -/
def runEnabled (hooks : Hooks) (ctx : Ctx) (enabled : Enabled) (state : State) : Except Failure (UnitKey × State) :=
  match enabled with
  | .signal unit next _ => do
    let after ← microStep hooks ctx unit (Cause.signal (signalName next)) none State.root (dispatchSignal hooks ctx next)
      { state with queuedSignals := state.queuedSignals.erase unit }
    pure (unit, after)
  | .token unit token => do pure (unit, ← moveToken hooks ctx unit token (state.takeToken unit))
  | .idle scope =>
    match UnitKey.idleUnit? scope.id with
    | none => .error (.semanticFailure .invariant "idle-unit-unkeyed")
    | some unit => do
      pure (unit, ← microStep hooks ctx unit (.idle scope.id) scope.element scope.id (completeIdleScope hooks ctx scope) state)

/-- `settle` under the schedule `schedule` (K3): each unit a `Schedule.choose` picks (`chosenUnit`) runs as `settle`
runs it, `batch` naming the signal batch it is draining, a round fires its joins in the order it draws (`drawnRound`), and
otherwise the closure goes on in `settle`'s order. Under `Schedule.default` it is `settle`
(`Laws.Step.settleUnder_default`); no host runs another schedule, and K3's sweep (`schedule-sweep.integration-test.ts`)
runs the TypeScript transcription under `choose`. -/
def settleUnder (hooks : Hooks) (ctx : Ctx) (schedule : Schedule) :
    Option UnitKey → Nat → Nat → RunLog → List SlotKey → State → Except Failure (State × RunLog)
  | batch, fuel, work, log, round, entered =>
    let state := { entered with reporting := [] }
    if !state.status.isRunning then .ok (state, log)
    else
      let more := match fuel with
        | 0 => none
        | fuel + 1 => some (settleUnder hooks ctx schedule · fuel)
      let body := settleCtx ctx log state
      match drawnRound schedule fuel round with
      | slot :: round => spend more work state fun more work => do
        let (unit, after) ← fireJoin hooks body slot state
        more none work (log.record unit) round after
      | [] =>
      match chosenUnit ctx.program.options.branchSchedule schedule fuel batch state (idleChecks state) with
      | some enabled => spend more work state fun more work => do
        let (unit, after) ← runEnabled hooks body enabled state
        more enabled.batch? work (log.record unit) [] after
      | none =>
        match firstBreadth state.queuedSignals with
        | some (unit, next) => spend more work state fun more work => do
          let after ← microStep hooks body unit (Cause.signal (signalName next)) none State.root (dispatchSignal hooks body next)
            { state with queuedSignals := state.queuedSignals.erase unit }
          more none work (log.record unit) [] after
        | none =>
          match nextToken ctx log state with
          | some (unit, token) => spend more work state fun more work => do
            let after ← moveToken hooks body unit token (state.takeToken unit)
            more none work (log.record unit) [] after
          | none =>
            match idleScope? (settleCtx ctx log state) state with
            | some scope => spend more work state fun more work =>
              match UnitKey.idleUnit? scope.id with
              | none => .error (.semanticFailure .invariant "idle-unit-unkeyed")
              | some unit => do
                let after ← microStep hooks body unit (.idle scope.id) scope.element scope.id
                  (completeIdleScope hooks body scope) state
                more none work (log.record unit) [] after
            | none => do
              match drawnRound schedule fuel (← readyJoins hooks body state) with
              | slot :: round => spend more work state fun more work => do
                let (unit, after) ← fireJoin hooks body slot state
                more none work (log.record unit) round after
              | [] =>
                if state.idle State.root && state.queuedSignals.isEmpty then spend more work state fun _ _ => do
                  let unit := UnitKey.ofRoot (.idle [])
                  return (← microStep hooks body unit (.idle State.root) none State.root
                    (fun state => .ok (endInstance body.positionLe .completed none state)) state, log.record unit)
                else .ok (state, log)

/-- `idleScope?` read off the idle index `idle` (DC21, DC29), under the run log `log`: the least of its places whose
scope occurrence `idleScope?` would take, and the index without the places it dropped. -/
def idleIndexed (ctx : Ctx) (log : RunLog) (idle : IdleRanked)
    (state : State) : Option ScopeOccurrence × IdleRanked :=
  idle.pick ctx.program.options.branchSchedule log state fun entry => !entry.frame

/-- `nextToken` read off the token schedule index `queue` (DC21): the token it places first, last under
`declarationDepthFirst`, and the index without the places of tokens gone it skipped; whether an idle scope occurrence
completes first is read off the idle index `idle`. -/
def nextIndexed (ctx : Ctx) (log : RunLog) (queue : TokenQueue)
    (idle : IdleRanked) (state : State) :
    Option (UnitKey × Token) × TokenQueue × IdleRanked :=
  match ctx.program.options.branchSchedule with
  | .orderInvariant => let (found, queue) := queue.next state.queuedTokens false; (found, queue, idle)
  | .declarationDepthFirst =>
    let (ready, idle) := idleIndexed ctx log idle state
    if ready.isSome then (none, queue, idle)
    else let (found, queue) := queue.next state.queuedTokens true; (found, queue, idle)

/-- `settle` with the token schedule index `queue`, the idle index `idle`, the settle record of fresh arrivals `runs`
and the offer queue `offers` in its record beside the run log (DC21): the closure's next token, its next idle scope
occurrence and its round are read off the indexes (`nextIndexed`, `idleIndexed`,
`readyIndexed`), each body reads the record (`unitCtx`), and each micro-step adds the places of the tokens it queued
(`TokenQueue.ran`), of the scope occurrences it reported (`IdleRanked.reported`), the scope occurrences whose join slots
the next read marks (`OfferQueue.markReported`, which reads its reach reports before they are emptied), and re-reads
the arrivals it reported (`rereadRuns`). It runs as `settle` runs from a state the indexes and the record cover
(`Laws.Step.settleIndexed_eq`). -/
def settleIndexed (hooks : Hooks) (ctx : Ctx) :
    Nat → Nat → RunLog → List SlotKey → TokenQueue → IdleRanked → ParkedIndex → OfferQueue → State →
      Except Failure (State × RunLog)
  | fuel, work, log, round, queue, idle, runs, offers, state =>
    if !state.status.isRunning then .ok (state, log)
    else
      let more := match fuel with
        | 0 => none
        | fuel + 1 => some (settleIndexed hooks ctx fuel)
      let schedule := ctx.program.options.branchSchedule
      let body := unitCtx ctx log runs
      match round with
      | slot :: round => spend more work state fun more work => do
        let (unit, after) ← fireJoin hooks body slot state
        let runs := rereadRuns schedule runs (log.record unit) unit after
        more work (log.record unit) round (queue.ran (log.record unit) unit after.queuedTokens)
          (idle.reported schedule (log.record unit) unit after)
            runs
            (offers.markReported unit after) { after with reporting := [] }
      | [] =>
      match firstBreadth state.queuedSignals with
      | some (unit, next) => spend more work state fun more work => do
        let after ← microStep hooks body unit (Cause.signal (signalName next)) none State.root (dispatchSignal hooks body next)
          { state with queuedSignals := state.queuedSignals.erase unit }
        let runs := rereadRuns schedule runs (log.record unit) unit after
        more work (log.record unit) [] (queue.ran (log.record unit) unit after.queuedTokens)
          (idle.reported schedule (log.record unit) unit after)
            runs
            (offers.markReported unit after) { after with reporting := [] }
      | none =>
        match nextIndexed ctx log queue idle state with
        | (some (unit, token), queue, idle) => spend more work state fun more work => do
          let after ← moveToken hooks body unit token (state.takeToken unit)
          let runs := rereadRuns schedule runs (log.record unit) unit after
          more work (log.record unit) [] (queue.ran (log.record unit) unit after.queuedTokens)
            (idle.reported schedule (log.record unit) unit after)
              runs
              (offers.markReported unit after) { after with reporting := [] }
        | (none, queue, idle) =>
          match idleIndexed body log idle state with
          | (some scope, idle) => spend more work state fun more work =>
            match UnitKey.idleUnit? scope.id with
            | none => .error (.semanticFailure .invariant "idle-unit-unkeyed")
            | some unit => do
              let after ← microStep hooks body unit (.idle scope.id) scope.element scope.id
                (completeIdleScope hooks body scope) state
              let runs := rereadRuns schedule runs (log.record unit) unit after
              more work (log.record unit) [] (queue.ran (log.record unit) unit after.queuedTokens)
                (idle.reported schedule (log.record unit) unit after)
                  runs
                  (offers.markReported unit after) { after with reporting := [] }
          | (none, idle) => do
            let (found, offers) := readyIndexed hooks body log state offers
            match ← found with
            | slot :: round => spend more work state fun more work => do
              let (unit, after) ← fireJoin hooks body slot state
              let runs := rereadRuns schedule runs (log.record unit) unit after
              more work (log.record unit) round (queue.ran (log.record unit) unit after.queuedTokens)
                (idle.reported schedule (log.record unit) unit after)
                  runs
                  (offers.markReported unit after) { after with reporting := [] }
            | [] =>
              if state.idle State.root && state.queuedSignals.isEmpty then spend more work state fun _ _ => do
                let unit := UnitKey.ofRoot (.idle [])
                return (← microStep hooks body unit (.idle State.root) none State.root
                  (fun state => .ok (endInstance body.positionLe .completed none state)) state, log.record unit)
              else .ok (state, log)

/-- `settle` as the kernel runs it after the closure's first unit `unit` ran from `start` to `state`: `settleIndexed`
from the token schedule index of the queued tokens `state` holds, the idle index of the scope occurrences it reports, the
settle record of the arrivals it reports (DC21), and the offer queue with pending the commit's offer seed and that
unit's reports, read before they are emptied; it equals `settle` from there, for a state whose queued tokens the
closure's first unit queued, whose idle scope occurrences the commit or that unit reported, whose fresh arrivals that
unit reported, and whose join slots outside the seed `start` refuses (`Laws.Step.settleFrom_settle`). -/
def settleFrom (hooks : Hooks) (ctx : Ctx) (fuel work : Nat) (unit : UnitKey) (start state : State) :
    Except Failure (State × RunLog) :=
  let log := RunLog.record {} unit
  settleIndexed hooks ctx fuel work log [] (TokenQueue.ofQueued log state.queuedTokens)
    (IdleRanked.seeded ctx.program.options.branchSchedule log state) (seededRuns ctx.program.options.branchSchedule log state)
    (OfferQueue.markReported unit state { pending := start.offerSeed }) { state with reporting := [] }

/-- Run an input's transition on a running instance, then settle. The input starts from an empty per-input record
(journal, intents, draft and write log), and the records it completes take the position counter as it stands as their
closure stamp (`State.completionBase`). A committed state holds no draft, which the commit empties
(`orderJournal`), or write log, since every micro-step's `conclude` empties it and the registered `Hooks.cancelled` and
`Hooks.written` it then runs refill none, so emptying them here changes no run; it makes the input's journal its own by the step's construction rather than by a property of every
state a step is given. -/
def onRunning (hooks : Hooks) (ctx : Ctx) (input : Input) (before : Option State) (transition : State → Outcome) : Outcome :=
  match before with
  | none => .error (.rejected "instance-not-started")
  | some state =>
    if !state.status.isRunning then .error (.rejected "instance-not-running")
    else do
      let (tag, at?, _, _, transients) := inputHead input
      let start ← advanceClock at? { state with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := state.nextOrder }
      admitHead hooks ctx tag transients
      let unit := UnitKey.ofRoot .input
      boundIdentities ctx.program.options.bounds.instanceIdentityBytes =<< orderJournal ctx.program.options.branchSchedule start
        (settleFrom hooks ctx (closureBound ctx) (closureWorkBound ctx) unit start (← microStep hooks ctx unit (.input tag) none
          State.root transition start))

/-- The root starts a start input fires (`Hooks.startsFired`), its submitted values admitted first and its form
(`startForm`) next: values are admitted before any transition reads them, and a Conditional start's predicate reads the
submitted variables (`Feature.Subscriptions.conditionHolds`), so a value outside the domain rejects the input whole as
`value-outside-domain` (PBV-BOUND-01) before any start's trigger is asked, whatever the start choice would answer. The
start step and a population's Conditional start evaluation (`Population.conditionalStartVerdict`) both fire starts
through it. -/
def admittedStartsFired (hooks : Hooks) (ctx : Ctx) (input : StartInput) : Except Failure (List ElementId) :=
  admitValues ctx.program.options.bounds (input.variables.map (·.2)) *> (startForm input *> hooks.startsFired ctx input)

/-- One input. `none` is the state before the instance starts; only a start applies to it. The start Event's begin
runs once the root's Event Sub-Process starts are open (`Step.openRootStart`). Every hook of the input's closure reads its
ranking of competing Conditional items and evaluates as its issuer. -/
def step (hooks : Hooks) (program : Program) (before : Option State) (input : Input) : Outcome :=
  let ctx := { issuerContext hooks program (inputHead input).2.2.2.1 (inputAnswers input) with
    conditionChoices := (inputHead input).2.2.1 }
  match input with
  | .start payload =>
    match before with
    | some _ => .error (.rejected "instance-already-started")
    | none => do
      let start ← chooseStart payload.startEvent (← admittedStartsFired hooks ctx payload)
      let initial ← advanceClock payload.atMs
        ((State.initial payload.instanceId (startVariables program payload) payload.businessKey).queueBatch
          (.ofRoot .seed))
      admitHead hooks ctx .start payload.transients
      let unit := UnitKey.ofRoot .input
      boundIdentities ctx.program.options.bounds.instanceIdentityBytes =<< orderJournal ctx.program.options.branchSchedule initial
        (settleFrom hooks ctx (closureBound ctx) (closureWorkBound ctx)
        unit initial (← microStep hooks ctx unit
        (.input .start) (some start) State.root (beginRoot hooks ctx start payload.trigger)
        initial))
  | .command data =>
    let ctx := withTakeOrder ctx before .lastFirst (commandResumed? ctx · data)
    onRunning hooks ctx input before (command hooks ctx data)
  | .deliver data =>
    let ctx := withTakeOrder ctx before .lastFirst (deliveredResumed? hooks ctx data)
    onRunning hooks ctx input before fun state => do
      let (item, fired) ← hooks.delivered ctx data state
      fireItem hooks ctx item fired state
  | .timerFire data =>
    let ctx := withTakeOrder ctx before .lastFirst fun state => (timerItem? ctx state data.occurrence).bind (firedResumed? ctx state)
    let fired := onRunning hooks ctx input before fun state =>
      match timerItem? ctx state data.occurrence with
      | none => .error (.rejected "unknown-timer")
      | some item => fireItem hooks ctx item (.timer data.logicalTimeMs) state
    jobRun ctx.program.options.continuationFailure fired fun element code =>
      onRunning hooks ctx input before (jobFailure hooks ctx data element code)
  | .effectResult data =>
    let ctx := { withTakeOrder ctx before .declared (effectResumed? ctx · data) with userUnknown := true }
    effectContinuation ctx data fun data =>
      onRunning hooks ctx (.effectResult data) before (deliverEffectResult hooks ctx data)
  | .cancelInstance data => onRunning hooks ctx input before (cancelInstance hooks ctx data)

end Kernel.Step
