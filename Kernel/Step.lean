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

/-! # Step

The single step function. It owns dispatch on element kind, event role, input kind, signal and continuation, the one
completion pipeline, and the order in which hooks run. An input's own transition comes first, then the closure: hand
the next signal to its hook; else route the next token to the element at the end of its flow, or dispatch the
deferred begin it is as its `begin` signal; else complete one idle scope occurrence; until none is left. A closure
that does not settle within `closureBound` steps, or that issues more than `closureWorkBound` identities, is
`unsupported`, never silently truncated. Each of those is one micro-step and appends one `Transition` to
the journal; a completion that is the only signal a micro-step enqueued runs inside that micro-step, so a pass-through
element begins and completes in one transition.

A scope occurrence is idle when it holds no token, no blocking open item, no begun occurrence and no child
occurrence, and no slot keeps it alive. An idle Scope element is completed by its hook, an idle called instance's root
by its Call Activity's, an idle Multi-Instance body by its feature; an idle process root completes the instance,
removing the passive items left in it. An Activity's local-variable scope occurrence has no completion of its own: the
completion pipeline disposes of it with its Activity.

How a micro-step's draft becomes a journalled transition is `Kernel.Step.Commit`; how a closure's failure becomes its
input's outcome where CIB runs the work in a job is `Kernel.Step.Jobs`; what becomes of a queued signal whose target an
interruption removed is `Kernel.Step.Stale`; what an input states besides its payload, and the transitions of a command
and an effect result, are `Kernel.Step.Inputs`; which parked join a quiescent closure fires is `Kernel.Step.Offer`.
-/

public section

namespace Kernel.Step

/-- The name a transition records for a signal. -/
def signalName : Signal → String
  | .arm _ _ _ => "arm"
  | .armScope _ => "armScope"
  | .armGateway _ _ _ => "armGateway"
  | .raise _ _ => "raise"
  | .begin _ => "begin"
  | .complete _ _ _ _ => "complete"
  | .write _ _ _ => "write"
  | .remove _ _ => "remove"
  | .occur _ _ _ _ _ => "occur"
  | .cancel _ => "cancel"
  | .fire _ _ => "fire"
  | .endInstance _ _ => "endInstance"
  | .compensate _ _ _ _ _ => "compensate"
  | .compensationFailed _ _ _ _ => "compensationFailed"
  | .compensationReady _ _ _ => "compensationReady"

/-- The loop characteristics of a body occurrence, read from any element's envelope. -/
def bodyLoop? (element : Element) (occurrence : Occurrence) : Option (Envelope × MultiInstance) :=
  if occurrence.role == .multiInstanceBody then
    element.envelope?.bind fun envelope => envelope.multiInstance.map (envelope, ·)
  else none

/-- Dispatch a begun occurrence to its element's feature. The body of a Multi-Instance element goes to the
Multi-Instance hook; each of its instances runs as an ordinary occurrence of the element. -/
def dispatch (hooks : Hooks) (ctx : Ctx) (occurrence : Occurrence) (entry : ScopeEntry) (trigger : StartTrigger)
    (state : State) : Outcome :=
  let toElement (element : Element) : Outcome :=
    match element with
    | .activity header payload => hooks.arriveActivity ctx header payload occurrence state
    | .scope header payload => hooks.arriveScope ctx header payload occurrence entry state
    | .gateway header payload => hooks.arriveGateway ctx header payload occurrence state
    | .start header payload =>
      if occurrence.incoming.isSome then .error (.semanticFailure .invariant "flow-into-start-event")
      else hooks.arriveStart ctx header payload trigger occurrence state
    | .event header payload =>
      match payload.role with
      | .catch subscription => hooks.arriveCatch ctx header payload subscription occurrence state
      | .throw thrown => hooks.arriveThrow ctx header payload thrown occurrence state
      | .linkCatch _ => hooks.arriveLink ctx header payload occurrence state
      | .linkThrow _ => hooks.arriveLink ctx header payload occurrence state
  match ctx.program.element? occurrence.element with
  | none => .error (.semanticFailure .invariant "begin-without-element")
  | some element =>
    match bodyLoop? element occurrence with
    | some (envelope, loop) => hooks.arriveMultiInstance ctx element.header envelope loop occurrence state
    | none => toElement element

/-- The counter an occurrence numbers under: a Multi-Instance Activity's body apart from its instances. -/
def roleOf (program : Program) (request : BeginRequest) : ActivationRole :=
  let loops := (((program.element? request.element).bind (·.envelope?)).bind (·.multiInstance)).isSome
  if request.continuation.body?.isSome then .element else if loops then .multiInstanceBody else .element

/-- An Event Sub-Process start's values (`BeginRequest.writes`), written outward from the scope occurrence its begun
occurrence `occurrence` entered, never from the parent, so a name the Event Sub-Process declares an item for lands in
that item (BPMN 2.0.2 §10.4.2), any other at its nearest owner, as CIB's `setVariables` on the parent's execution does
(CIB-EXT-0025). They are written in the begin's own micro-step, after an interrupting start's clearing and the entry,
before any arming or begin the entry queued runs; a queued write would run after a removal an earlier firing queued and
fail as `gone` where the arming fails as `stale` (`Kernel.Step.Stale`). The entered scope occurrence exists because
admission refuses a looping Event Sub-Process (`scope.multiInstance`), whose begin would enter a Multi-Instance body
instead; admitting one makes `start-writes-without-scope` reachable. -/
def writeStart (hooks : Hooks) (ctx : Ctx) (occurrence : OccurrenceId) (writes : List (String × Value)) (state : State) : Outcome :=
  if writes.isEmpty then .ok state
  else match state.localScope? occurrence with
    | some scope => hooks.writeOutputs ctx scope writes .outward state
    | none => .error (.semanticFailure .invariant "start-writes-without-scope")

/-- Begin the occurrence `request` names, hand it to its feature (`requireScope`) and write its start's values
(`writeStart`). -/
def begin (hooks : Hooks) (ctx : Ctx) (request : BeginRequest) (state : State) : Outcome := do
  let some sourceType := ctx.program.sourceType? request.element | .error (.semanticFailure .invariant "begin-without-element")
  requireScope state request.scope
  let (state, occurrence) := state.beginOccurrence request (roleOf ctx.program request) sourceType
  deferred ctx.program state do
    let entered ← dispatch hooks ctx occurrence { inner := request.inner } request.trigger state
    writeStart hooks ctx occurrence.id request.writes entered

/-- What follows an occurrence that left: its continuation, or, for one raised away, only a compensation run, which
learns that its handler ended without completing (`Hooks.handlerEnded`). -/
def continueAfter (hooks : Hooks) (ctx : Ctx) (occurrence : Occurrence) (leave : Leave) (writes : List (String × Value))
    (state : State) : Outcome :=
  let raised := match leave with
    | .raised => true
    | .outgoing | .flows _ => false
  match occurrence.continuation with
  | .flow => if raised then .ok state else hooks.outflow ctx occurrence leave state
  | .multiInstance body => if raised then .ok state else hooks.instanceCompleted ctx body occurrence writes state
  | .compensation _ =>
    if raised then hooks.handlerEnded ctx occurrence state else hooks.handlerCompleted ctx occurrence state

/-- The one completion pipeline: disarm, write, retain, continue, remove and journal, in that order. The occurrence's
record and owned scope go before its continuation runs, so that a continuation leaving its instance or handler scope
does not cancel the occurrence that just completed. An occurrence raised away gets no retention, outflow or
continuation, only a compensation run's notice (`continueAfter`). A completion naming an occurrence that is gone is an
invariant failure (`queued-work-occurrence-gone`, as `Step.gone` refuses it first), never dropped, and no admitted
schedule reaches it (a 2026-11-11 probe catching one throw at interrupting Signal boundaries on a Sub-Process and on a
task inside it did not): signals run first in, first out, and an interrupting firing withdraws the items inside at once,
so a thrower's completion runs before any cancellation its receivers queue. The kernel thus completes a thrower its receiver then
removes, where CIB leaves it only after its receivers ran (`ThrowSignalEventActivityBehavior#execute`); the order
matters only once a per-activity end state is observed. -/
def complete (hooks : Hooks) (ctx : Ctx) (id : OccurrenceId) (leave : Leave) (writes : List (String × Value)) (rule : WriteRule)
    (state : State) : Outcome := do
  let some occurrence := state.occurrence? id | .error (.semanticFailure .invariant "queued-work-occurrence-gone")
  let some sourceType := ctx.program.sourceType? occurrence.element | .error (.semanticFailure .invariant "complete-without-element")
  let (state, occurrence) := state.startReserved occurrence sourceType
  let state ← hooks.leave ctx occurrence (state.closeOwnItems id)
  let leave ← hooks.select ctx occurrence leave state
  let state ← hooks.writeOutputs ctx occurrence.scope writes rule state
  let key := state.keyOf occurrence
  match leave with
  | .raised => continueAfter hooks ctx occurrence leave writes ((state.removeOccurrence ctx.positionLe id).recordEnd key .cancelled)
  | .outgoing | .flows _ =>
    let state ← hooks.completed ctx occurrence state
    let state := state.removeOccurrence ctx.positionLe id
    -- An `asyncAfter` boundary lies before the continuation, though the completion's fact is journalled after it.
    let state ← deferred ctx.program (state.recordEnd key .completed) <| continueAfter hooks ctx occurrence leave writes state
    .ok (state.recordEnd key .completed)

/-- A subscription an Activity opened goes back to its Activity; every other one to `Hooks.trigger`. -/
def fireItem (hooks : Hooks) (ctx : Ctx) (item : OpenItem) (fired : Fired) (state : State) : Outcome :=
  match (ctx.program.element? item.element).bind (·.activity?) with
  | some (header, payload) => hooks.triggerActivity ctx header payload item fired state
  | none => hooks.trigger ctx item fired state

/-- The one writer of `State.status`: everything left in the instance goes first, journalled in the order positions
`le` orders (`State.clearInside`). -/
def endInstance (le : Issue → Issue → Bool) (status : InstanceStatus) (failure : Option InstanceFailure) (state : State) :
    State :=
  { state.clearInside le State.root with status, failure }

/-- What a queued signal does and the targets it names (`Kernel.Step.Stale`). -/
def signalWork (hooks : Hooks) (ctx : Ctx) : Signal → SignalWork
  | .arm host element scope => { scopes := [scope], occurrences := [host], run := hooks.arm ctx host element scope }
  | .armScope scope => { scopes := [scope], run := hooks.armScope ctx scope }
  | .armGateway occurrence gateway scope =>
    { scopes := [scope], occurrences := [occurrence], run := hooks.armGateway ctx occurrence gateway scope }
  | .raise event origin => { run := hooks.raise ctx event origin }
  | .begin request => { scopes := [request.scope], run := begin hooks ctx request }
  | .complete occurrence leave writes rule =>
    { completion := true, acts := [occurrence], run := complete hooks ctx occurrence leave writes rule }
  | .write scope writes rule => { requires := [scope], run := hooks.writeOutputs ctx scope writes rule }
  | .remove scope names => { requires := [scope], run := hooks.removeVariables ctx scope names }
  | .occur element scope leave writes rule => { scopes := [scope], run := fun state => do
    requireScope state scope
    let (state, occurrence) := state.reserve element scope
    complete hooks ctx occurrence.id leave writes rule state }
  | .cancel occurrence => { acts := [occurrence], run := fun state => .ok (state.cancelOccurrence ctx.positionLe occurrence) }
  | .fire item fired =>
    { run := fun state =>
        match state.openItems[item]? with
        | some open_ => fireItem hooks ctx open_ fired state
        | none => .ok state }
  | .endInstance status failure =>
    { run := fun state => .ok (endInstance ctx.positionLe status failure state) }
  | .compensate scope activity trigger leave resume =>
    { requires := [scope], run := hooks.compensate ctx scope activity trigger leave resume }
  | .compensationFailed handler code message origin =>
    { requires := [handler], run := hooks.failCompensation ctx handler code message origin }
  | .compensationReady scope trigger ordinal =>
    { requires := [scope], ready := some (scope, trigger, ordinal)
      run := hooks.compensationReady ctx scope trigger ordinal }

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

/-- Turn the draft into the transition of the unit `unit` (`journalDraft`), tell the features what the micro-step
removed and wrote, and queue the micro-step's batches under `unit` (`State.queueBatch`), a body's finish and a
compensation run's readiness under their group roots (`groupKey?`), each fresh (`groupsFresh`). `microStep` refused a unit key the closure already ran before its body, and nothing the body
or the absorbed completion runs writes a transition, so the journalled key is new (DC4). -/
def conclude (hooks : Hooks) (ctx : Ctx) (unit : UnitKey) (cause : Cause) (element : Option ElementId)
    (owner : ScopeOccurrenceId) (state : State) : Outcome := do
  let journalled := journalDraft unit cause element owner state
  let journalled ← state.draft.cancelled.foldlM (fun state occurrence => hooks.cancelled ctx occurrence state) journalled
  let written ← hooks.written ctx state.writes journalled
  let groups ← written.batchSignals.mapM fun signal => groupKey? ctx written (signalWork hooks ctx signal)
  if !groupsFresh written groups then .error (.semanticFailure .invariant "group-key-collision") else
  .ok { written.queueBatch unit (fun index => groups[index]?.join) with issuing := .ofRoot .seed, issueNext := 0 }

/-- One micro-step: run `body`, absorb its sole completion and record the transition. Each stage's failure is
`deferred` against the state it started from, so a boundary an earlier micro-step or stage crossed counts. Every
identity the micro-step issues is `unit`'s (DC12), numbered from 0. A unit key the closure already ran, or the seed's
reserved root, is an invariant failure before the body runs, never a second transition under one key (DC4): the issuer
reset needs `unit` to hold no issue yet (`Laws.State.IssuerFresh`), which a unit that never ran guarantees, so a command
that commits ran each unit once and its issues are fresh; a failed command's issues are discarded with its speculative
state. -/
def microStep (hooks : Hooks) (ctx : Ctx) (unit : UnitKey) (cause : Cause) (element : Option ElementId)
    (owner : ScopeOccurrenceId) (body : State → Outcome) (state : State) : Outcome := do
  if state.transitions.contains unit || unit == .ofRoot .seed then
    .error (.semanticFailure .invariant "unit-key-reused") else
  let state := { state with issuing := unit, issueNext := 0 }
  let before := state.batchSignals.length
  let next ← deferred ctx.program state (body state)
  let absorbed ← deferred ctx.program next (absorb hooks ctx before next)
  deferred ctx.program absorbed (conclude hooks ctx unit cause element owner absorbed)

/-- Route a token on `flow` to the element at the end of it. -/
def arrive (hooks : Hooks) (ctx : Ctx) (flow : FlowId) (scope : ScopeOccurrenceId) (state : State) : Outcome :=
  match ctx.program.target? flow with
  | none => .error (.semanticFailure .invariant "flow-without-target")
  | some element => begin hooks ctx { element, scope, incoming := some flow } state

/-- Move one token in its own micro-step: route a flow token to the element at the end of its flow; dispatch a deferred
begin as the `begin` signal it was, with that signal's journal cause. -/
def moveToken (hooks : Hooks) (ctx : Ctx) (unit : UnitKey) (token : Token) (state : State) : Outcome :=
  match token with
  | .flow flow scope =>
    microStep hooks ctx unit (.arrive flow) (ctx.program.target? flow) scope (arrive hooks ctx flow scope) state
  | .begin request =>
    let next := Signal.begin request
    microStep hooks ctx unit (.signal (signalName next)) none State.root (dispatchSignal hooks ctx next) state

/-- An Activity's local-variable scope occurrence: owned by an Activity that is no Multi-Instance body and calls no
instance. -/
def activityLocal (ctx : Ctx) (state : State) (scope : ScopeOccurrence) : Bool :=
  scope.calledInstance.isNone && (scope.occurrence.bind state.occurrence?).any fun occurrence =>
    (ctx.program.element? occurrence.element).any (·.activity?.isSome) && occurrence.role == .element

/-- The scope occurrences an idle check may complete through their owners: idle by the busy index (`State.idle`), other
than the root and no Activity's local scope occurrence. Each check is enabled only once no signal is queued
(`enabledUnits`; `settle` reads idle checks only then), so no queued signal names the scope occurrence or one inside
it (DC5); an idle check beside a queued signal completes a scope the signal still needs (K3's sweep). -/
def idleChecks (ctx : Ctx) (state : State) : List ScopeOccurrence :=
  state.scopes.filter fun scope => scope.id != State.root && state.idle scope.id && !activityLocal ctx state scope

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

def closureBound : Nat := 100000

/-- The most identities a closure may issue (`State.issued`, which only grows within a closure, KD8): every scope
occurrence, occurrence, open item, order position and activation its micro-steps create, the entries by which a closure
grows its state; each token or signal it queues is run by a micro-step `closureBound` counts, or removed. Unlike the
size of the state each micro-step sees, which this bound charged before K3, the count is the same in every schedule,
since each micro-step's issues are fixed by its own reads. A closure that grows its state stays bounded by
`closureBound`, at the cost DC21 keeps per micro-step and per commit (a logarithm of the state's size,
`closure-work-bound.test.ts`). -/
def closureWorkBound : Nat := 10000000

/-- The scope occurrence of least order position among `scopes` under `le`, the first of those tied (`mergeSort` is
stable), in the order `State.removeOccurrence` leaves owned scope occurrences in. -/
def leastPosition (le : Issue → Issue → Bool) (scopes : List ScopeOccurrence) : Option ScopeOccurrence :=
  (scopes.mergeSort fun a b => le a.position b.position).head?

/-- The scope occurrence of `idleChecks` of least order position (`Ctx.positionLe`, DC25), which the closure completes
through its owner. -/
def idleScope? (ctx : Ctx) (state : State) : Option ScopeOccurrence :=
  if !state.scopes.any (·.id != State.root) then none
  else leastPosition ctx.positionLe (idleChecks ctx state)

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

/-- Signals first, in breadth-first key order (`firstBreadth`), then tokens (`nextToken`), then idle scope occurrences,
then the parked joins a quiescent closure offers again (`reoffer?`, journalled with the `idle` cause of the join's scope
occurrence), then the instance's completion, once no signal is queued (DC5). Each unit runs under its unit key, and the
run log `log` records when it ran; the closure's queued work and transitions are content keyed by unit (DC4). Each
step empties the reach reports first, which only `settleIndexed` reads, once the micro-step that made them ran, so every
micro-step runs from a state that reports nothing (`Laws.Step.Unreported`), and a state settles as it does with its
reports emptied (`Laws.Step.settle_unreport`). -/
def settle (hooks : Hooks) (ctx : Ctx) : Nat → Nat → RunLog → State → Except Failure (State × RunLog)
  | 0, _, _, _ => .error (.unsupported "closure-bound") -- dynamic-only: a closure's length depends on the run
  | fuel + 1, work, log, entered =>
    let state := { entered with reporting := [] }
    if work < state.issued.size then .error (.unsupported "closure-bound") -- dynamic-only: so does what it creates
    else if state.status != .running then .ok (state, log)
    else
      -- every unit's body orders the closure's pending positions by the units `log` records (DC13)
      let body := settleCtx ctx log state
      match firstBreadth state.queuedSignals with
      | some (unit, next) => do
        let cause := Cause.signal (signalName next)
        let after ← microStep hooks body unit cause none State.root (dispatchSignal hooks body next)
          { state with queuedSignals := state.queuedSignals.erase unit }
        settle hooks ctx fuel work (log.record unit) after
      | none =>
        match nextToken ctx log state with
        | some (unit, token) => do
          let after ← moveToken hooks body unit token (state.takeToken unit)
          settle hooks ctx fuel work (log.record unit) after
        | none =>
          match idleScope? (settleCtx ctx log state) state with
          | some scope =>
            match UnitKey.idleUnit? scope.id with
            | none => .error (.semanticFailure .invariant "idle-unit-unkeyed")
            | some unit => do
              let after ← microStep hooks body unit (.idle scope.id) scope.element scope.id (completeIdleScope hooks body scope)
                state
              settle hooks ctx fuel work (log.record unit) after
          | none => do
            match ← reoffer? hooks body state with
            | some (gateway, scope, occurrence, offered) =>
              match UnitKey.offerUnit? occurrence (offerRound state occurrence) with
              | none => .error (.semanticFailure .invariant "offer-unit-unkeyed")
              | some unit =>
                let after ← microStep hooks body unit (.idle scope) (some gateway) scope (fun _ => .ok offered) state
                settle hooks ctx fuel work (log.record unit) after
            | none =>
              if state.idle State.root && state.queuedSignals.isEmpty then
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
runs it, `batch` naming the signal batch it is draining, and otherwise the closure goes on in `settle`'s order. Under
`Schedule.default` it is `settle` (`Laws.Step.settleUnder_default`); no host runs another schedule, and K3's sweep
(`schedule-sweep.integration-test.ts`) runs the TypeScript transcription under `choose`. -/
def settleUnder (hooks : Hooks) (ctx : Ctx) (schedule : Schedule) :
    Option UnitKey → Nat → Nat → RunLog → State → Except Failure (State × RunLog)
  | _, 0, _, _, _ => .error (.unsupported "closure-bound") -- dynamic-only: a closure's length depends on the run
  | batch, fuel + 1, work, log, entered =>
    let state := { entered with reporting := [] }
    if work < state.issued.size then .error (.unsupported "closure-bound") -- dynamic-only: so does what it creates
    else if state.status != .running then .ok (state, log)
    else
      let body := settleCtx ctx log state
      match chosenUnit ctx.program.options.branchSchedule schedule (fuel + 1) batch state (idleChecks ctx state) with
      | some enabled => do
        let (unit, after) ← runEnabled hooks body enabled state
        settleUnder hooks ctx schedule enabled.batch? fuel work (log.record unit) after
      | none =>
        match firstBreadth state.queuedSignals with
        | some (unit, next) => do
          let cause := Cause.signal (signalName next)
          let after ← microStep hooks body unit cause none State.root (dispatchSignal hooks body next)
            { state with queuedSignals := state.queuedSignals.erase unit }
          settleUnder hooks ctx schedule none fuel work (log.record unit) after
        | none =>
          match nextToken ctx log state with
          | some (unit, token) => do
            let after ← moveToken hooks body unit token (state.takeToken unit)
            settleUnder hooks ctx schedule none fuel work (log.record unit) after
          | none =>
            match idleScope? (settleCtx ctx log state) state with
            | some scope =>
              match UnitKey.idleUnit? scope.id with
              | none => .error (.semanticFailure .invariant "idle-unit-unkeyed")
              | some unit => do
                let after ← microStep hooks body unit (.idle scope.id) scope.element scope.id
                  (completeIdleScope hooks body scope) state
                settleUnder hooks ctx schedule none fuel work (log.record unit) after
            | none => do
              match ← reoffer? hooks body state with
              | some (gateway, scope, occurrence, offered) =>
                match UnitKey.offerUnit? occurrence (offerRound state occurrence) with
                | none => .error (.semanticFailure .invariant "offer-unit-unkeyed")
                | some unit =>
                  let after ← microStep hooks body unit (.idle scope) (some gateway) scope (fun _ => .ok offered) state
                  settleUnder hooks ctx schedule none fuel work (log.record unit) after
              | none =>
                if state.idle State.root && state.queuedSignals.isEmpty then
                  let unit := UnitKey.ofRoot (.idle [])
                  return (← microStep hooks body unit (.idle State.root) none State.root
                    (fun state => .ok (endInstance body.positionLe .completed none state)) state, log.record unit)
                else .ok (state, log)

/-- `idleScope?` read off the idle index `idle` (DC21, DC29), under the run log `log`: the least of its places whose
scope occurrence `idleScope?` would take, and the index without the places it dropped. -/
def idleIndexed (ctx : Ctx) (log : RunLog) (idle : IdleRanked)
    (state : State) : Option ScopeOccurrence × IdleRanked :=
  idle.pick ctx.program.options.branchSchedule log state fun entry => !activityLocal ctx state entry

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
occurrence and the join slot it offers again are read off the indexes (`nextIndexed`, `idleIndexed`,
`reofferIndexed`), each body reads the record (`unitCtx`), and each micro-step adds the places of the tokens it queued
(`TokenQueue.ran`), of the scope occurrences it reported (`IdleRanked.reported`), the scope occurrences whose join slots
the next read marks (`OfferQueue.markReported`, which reads its reach reports before they are emptied), and re-reads
the arrivals it reported (`rereadRuns`). It runs as `settle` runs from a state the indexes and the record cover
(`Laws.Step.settleIndexed_eq`). -/
def settleIndexed (hooks : Hooks) (ctx : Ctx) :
    Nat → Nat → RunLog → TokenQueue → IdleRanked → ParkedIndex → OfferQueue → State →
      Except Failure (State × RunLog)
  | 0, _, _, _, _, _, _, _ => .error (.unsupported "closure-bound") -- dynamic-only: a closure's length depends on the run
  | fuel + 1, work, log, queue, idle, runs, offers, state =>
    if work < state.issued.size then .error (.unsupported "closure-bound") -- dynamic-only: so does what it creates
    else if state.status != .running then .ok (state, log)
    else
      let schedule := ctx.program.options.branchSchedule
      let body := unitCtx ctx log runs
      match firstBreadth state.queuedSignals with
      | some (unit, next) => do
        let cause := Cause.signal (signalName next)
        let after ← microStep hooks body unit cause none State.root (dispatchSignal hooks body next)
          { state with queuedSignals := state.queuedSignals.erase unit }
        let runs := rereadRuns schedule runs (log.record unit) unit after
        settleIndexed hooks ctx fuel work (log.record unit) (queue.ran (log.record unit) unit after.queuedTokens)
          (idle.reported schedule (log.record unit) unit after)
            runs
            (offers.markReported unit after) { after with reporting := [] }
      | none =>
        match nextIndexed ctx log queue idle state with
        | (some (unit, token), queue, idle) => do
          let after ← moveToken hooks body unit token (state.takeToken unit)
          let runs := rereadRuns schedule runs (log.record unit) unit after
          settleIndexed hooks ctx fuel work (log.record unit) (queue.ran (log.record unit) unit after.queuedTokens)
            (idle.reported schedule (log.record unit) unit after)
              runs
              (offers.markReported unit after) { after with reporting := [] }
        | (none, queue, idle) =>
          match idleIndexed body log idle state with
          | (some scope, idle) =>
            match UnitKey.idleUnit? scope.id with
            | none => .error (.semanticFailure .invariant "idle-unit-unkeyed")
            | some unit => do
              let after ← microStep hooks body unit (.idle scope.id) scope.element scope.id
                (completeIdleScope hooks body scope) state
              let runs := rereadRuns schedule runs (log.record unit) unit after
              settleIndexed hooks ctx fuel work (log.record unit) (queue.ran (log.record unit) unit after.queuedTokens)
                (idle.reported schedule (log.record unit) unit after)
                  runs
                  (offers.markReported unit after) { after with reporting := [] }
          | (none, idle) => do
            let (found, offers) := reofferIndexed hooks body log state offers
            match ← found with
            | some (gateway, scope, occurrence, offered) =>
              match UnitKey.offerUnit? occurrence (offerRound state occurrence) with
              | none => .error (.semanticFailure .invariant "offer-unit-unkeyed")
              | some unit => do
                let after ← microStep hooks body unit (.idle scope) (some gateway) scope (fun _ => .ok offered) state
                let runs := rereadRuns schedule runs (log.record unit) unit after
                settleIndexed hooks ctx fuel work (log.record unit) (queue.ran (log.record unit) unit after.queuedTokens)
                  (idle.reported schedule (log.record unit) unit after)
                    runs
                    (offers.markReported unit after) { after with reporting := [] }
            | none =>
              if state.idle State.root && state.queuedSignals.isEmpty then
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
  settleIndexed hooks ctx fuel work log (TokenQueue.ofQueued log state.queuedTokens)
    (IdleRanked.seeded ctx.program.options.branchSchedule log state) (seededRuns ctx.program.options.branchSchedule log state)
    (OfferQueue.markReported unit state { pending := start.offerSeed }) { state with reporting := [] }

/-- Run an input's transition on a running instance, then settle. The input starts from an empty per-input record
(journal, intents, draft and write log), and the records it completes take the compensation counter as it stands as
their closure stamp (`State.completionBase`). A committed state holds no draft, which the commit empties
(`orderJournal`), or write log, since every micro-step's `conclude` empties it and the registered `Hooks.cancelled` and
`Hooks.written` it then runs refill none, so emptying them here changes no run; it makes the input's journal its own by the step's construction rather than by a property of every
state a step is given. -/
def onRunning (hooks : Hooks) (ctx : Ctx) (input : Input) (before : Option State) (transition : State → Outcome) : Outcome :=
  match before with
  | none => .error (.rejected "instance-not-started")
  | some state =>
    if state.status != .running then .error (.rejected "instance-not-running")
    else do
      let (tag, at?, _) := inputHead input
      let start ← advanceClock at? { state with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := state.nextCompletion }
      admitChoices hooks ctx
      let unit := UnitKey.ofRoot .input
      boundIdentities ctx.program.options.bounds.instanceIdentityBytes =<< orderJournal ctx.program.options.branchSchedule start
        (settleFrom hooks ctx closureBound closureWorkBound unit start (← microStep hooks ctx unit (.input tag) none
          State.root transition start))

/-- `Ctx.scopeRole`: read from the slots, since the occurrences that ended there may be gone when an event arrives. -/
def scopeRole (state : State) (scope : ScopeOccurrenceId) : ScopeRole :=
  let ownedByInstance := (((state.scopeOf? scope).bind (·.occurrence)).bind state.occurrence?).any fun owner =>
    owner.continuation.body?.isSome
  if state.slots.compensation.held scope then .compensationHandler
  else if ownedByInstance || instanceRunning (fun body => (state.scopeOf? body).bind (·.occurrence))
      state.slots.multiInstanceMap scope then .multiInstanceInstance
  else .ordinary

/-- The context every hook of `program` reads, its queries filled from `hooks`. -/
def context (hooks : Hooks) (program : Program) : Ctx :=
  { program, evaluate := hooks.evaluate, catches := hooks.catches, eventStart := hooks.eventStart, scopeRole }

/-- The root starts a start input fires (`Hooks.startsFired`), its submitted values admitted first: values are admitted
before any transition reads them, and a Conditional start's predicate reads the submitted variables
(`Feature.Subscriptions.conditionHolds`), so a value outside the domain rejects the input whole as
`value-outside-domain` (PBV-BOUND-01) before any start's trigger is asked, whatever the start choice would answer. The
start step and a population's Conditional start evaluation (`Population.conditionalStartVerdict`) both fire starts
through it. -/
def admittedStartsFired (hooks : Hooks) (ctx : Ctx) (input : StartInput) : Except Failure (List ElementId) :=
  admitValues ctx.program.options.bounds (input.variables.map (·.2)) *> hooks.startsFired ctx input

/-- One input. `none` is the state before the instance starts; only a start applies to it. The root's Event
Sub-Process starts are armed before the start Event's tokens move. Every hook of the input's closure reads its
ranking of competing Conditional items. -/
def step (hooks : Hooks) (program : Program) (before : Option State) (input : Input) : Outcome :=
  let ctx := { context hooks program with conditionChoices := (inputHead input).2.2 }
  match input with
  | .start payload =>
    match before with
    | some _ => .error (.rejected "instance-already-started")
    | none => do
      let start ← chooseStart payload.startEvent (← admittedStartsFired hooks ctx payload)
      let initial ← advanceClock payload.atMs
        (((State.initial payload.instanceId payload.variables payload.businessKey).signal (.armScope State.root)).queueBatch
          (.ofRoot .seed))
      admitChoices hooks ctx
      let unit := UnitKey.ofRoot .input
      boundIdentities ctx.program.options.bounds.instanceIdentityBytes =<< orderJournal ctx.program.options.branchSchedule initial
        (settleFrom hooks ctx closureBound closureWorkBound
        unit initial (← microStep hooks ctx unit
        (.input .start) (some start) State.root (begin hooks ctx { element := start, scope := State.root, trigger := payload.trigger })
        initial))
  | .command data => onRunning hooks ctx input before (command hooks ctx data)
  | .deliver data => onRunning hooks ctx input before fun state => do
    let (item, fired) ← hooks.delivered ctx data state
    fireItem hooks ctx item fired state
  | .timerFire data => timerJob ctx.program.options.continuationFailure <| onRunning hooks ctx input before fun state =>
    match item? ctx state data.occurrence (·.deadlineMs) with
    | none => .error (.rejected "unknown-timer")
    | some item => fireItem hooks ctx item (.timer data.logicalTimeMs) state
  | .effectResult data =>
    effectContinuation ctx data fun data =>
      onRunning hooks ctx (.effectResult data) before (deliverEffectResult hooks ctx data)
  -- dynamic-only: an input, which no admission sees; general cancellation is HD4's, refused until its stage fills it
  | .cancelInstance _ => .error (.unsupported "cancel-instance")

end Kernel.Step
