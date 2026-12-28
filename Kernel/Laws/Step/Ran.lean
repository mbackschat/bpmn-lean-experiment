module

public import Kernel.Laws.Step.Contract

/-! # Laws of the step function: what a committed body ran

The shapes `Kernel.Laws.Step`'s decomposition states of `Kernel.Step`'s bodies, one constructor or alternative per
hook or state operation a committed body can have run: a closure's micro-step (`ClosureStep`), the micro-step of
either pick of queued work (`FireStep`), where a closure stops (`Quiescent`), the entries of its loop and how it fails at
one (`Enters`, `EntryFails`), a start and a running input's
transition (`StartRan`, `RunsTransition`), the end of the completion pipeline (`Finishes`), a begun occurrence's
dispatch (`Arrives`, `BodyArrives`), a queued signal's work (`Performed`) and a command (`Commands`).
They name bodies without reading them, so they sit below `Kernel.Laws.Step`, which proves them of the bodies, and keep
that module to its body equations; so does the decomposition of a committed bind (`bind_ok`). Nothing executable
imports this module.
-/

@[expose] public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step

/-- A committed bind committed both its parts, whatever the body it binds. -/
theorem bind_ok {α β ε : Type} {x : Except ε α} {f : α → Except ε β} {b : β} (ran : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error failure => exact absurd ran (by simp [bind, Except.bind])
  | ok a => exact ⟨a, by simp, by simpa [bind, Except.bind] using ran⟩

/-- Naming where a failure happened (`Step.locate`) changes no committed outcome and commits none. -/
theorem mapError_ok {f : Failure → Failure} {outcome : Outcome} {after : State} :
    outcome.mapError f = .ok after ↔ outcome = .ok after := by
  cases outcome <;> simp [Except.mapError]

/-- `ClosureStep hooks ctx log unit before after`: `after` is what one micro-step of `Step.settle` commits from `before`,
running as the unit `unit` after the units the run log `log` records, in the order `settle` picks it: the queued signal
first in breadth-first key order (`Step.firstBreadth`); else the next token (`Step.nextToken`); else an idle scope
occurrence (`Step.idleScope?`); else a parked join of the rest's round (`Step.readyJoins`), each firing in its turn
(`Step.fireJoin`) whatever the round's earlier firings queued; else, once the root is idle and no signal is queued, the
instance's completion. Each constructor names the micro-step's body, so a lane proves an
invariant of the closure one body at a time (`settle_induction`). -/
inductive ClosureStep (hooks : Hooks) (ctx : Ctx) : RunLog → UnitKey → State → State → Prop where
  | signal {log : RunLog} {unit : UnitKey} {state after : State} {next : Signal} :
      state.status = .running → firstBreadth state.queuedSignals = some (unit, next) →
      microStep hooks (settleCtx ctx log state) unit (.signal (signalName next)) none State.root (dispatchSignal hooks (settleCtx ctx log state) next)
        { state with queuedSignals := state.queuedSignals.erase unit } = .ok after → ClosureStep hooks ctx log unit state after
  | token {log : RunLog} {unit : UnitKey} {state after : State} {token : Token} :
      state.status = .running → firstBreadth state.queuedSignals = none → nextToken ctx log state = some (unit, token) →
      moveToken hooks (settleCtx ctx log state) unit token (state.takeToken unit) = .ok after →
      ClosureStep hooks ctx log unit state after
  | idle {log : RunLog} {state after : State} {scope : ScopeOccurrence} {unit : UnitKey} :
      state.status = .running → firstBreadth state.queuedSignals = none → nextToken ctx log state = none →
      idleScope? (settleCtx ctx log state) state = some scope → UnitKey.idleUnit? scope.id = some unit →
      microStep hooks (settleCtx ctx log state) unit (.idle scope.id) scope.element scope.id (completeIdleScope hooks (settleCtx ctx log state) scope)
        state = .ok after → ClosureStep hooks ctx log unit state after
  | join {log : RunLog} {state after offered : State} {slot : SlotKey} {gateway : ElementId} {scope : ScopeOccurrenceId}
      {occurrence : OccurrenceId} {unit : UnitKey} :
      state.status = .running → offerSlot hooks (settleCtx ctx log state) state slot = .ok (some (gateway, scope, occurrence, offered)) →
      UnitKey.offerUnit? occurrence (offerRound state occurrence) = some unit →
      microStep hooks (settleCtx ctx log state) unit (.idle scope) (some gateway) scope (fun _ => .ok offered) state = .ok after →
      ClosureStep hooks ctx log unit state after
  | finish {log : RunLog} {state after : State} :
      state.status = .running → firstBreadth state.queuedSignals = none → nextToken ctx log state = none →
      idleScope? (settleCtx ctx log state) state = none → readyJoins hooks (settleCtx ctx log state) state = .ok [] → state.idle State.root = true →
      state.queuedSignals.isEmpty = true →
      microStep hooks (settleCtx ctx log state) (.ofRoot (.idle [])) (.idle State.root) none State.root
        (fun s => .ok (endInstance (settleCtx ctx log state).positionLe .completed none s)) state = .ok after →
      ClosureStep hooks ctx log (.ofRoot (.idle [])) state after

/-- `FireStep pick hooks ctx unit before after`: `after` is what one micro-step of the closure commits from `before`
under the unit `unit`, the queued work taken under `pick`: a queued signal (`Pick.TakesSignal`); else, with no signal
queued, a queued token (`Pick.MovesToken`); an idle check of a scope occurrence that stands; the offer of a parked
arrival among parked ones; the instance's completion. It drops `ClosureStep`'s guards, so every micro-step of
`Step.settle` is one under any pick (`Laws.Step.ClosureStep.fire`) and every unit of the closure relation is one under
`free`, its reach reports then emptied but for the instance's completion (`Proofs.Concurrency.fire_keeps`): the walk that
carries an invariant over either is this one (`Laws.Step.fireStep_concludes`). -/
inductive FireStep (pick : Pick) (hooks : Hooks) (ctx : Ctx) : UnitKey → State → State → Prop where
  | signal {unit : UnitKey} {state after : State} {next : Signal} : pick.TakesSignal state.queuedSignals unit next →
      microStep hooks ctx unit (.signal (signalName next)) none State.root (dispatchSignal hooks ctx next)
        { state with queuedSignals := state.queuedSignals.erase unit } = .ok after → FireStep pick hooks ctx unit state after
  | token {unit : UnitKey} {state after : State} {token : Token} : firstBreadth state.queuedSignals = none →
      pick.MovesToken ctx.program state.queuedTokens unit token → moveToken hooks ctx unit token (state.takeToken unit) = .ok after →
      FireStep pick hooks ctx unit state after
  | idle {unit : UnitKey} {state after : State} {scope : ScopeOccurrence} : scope ∈ state.scopes →
      UnitKey.idleUnit? scope.id = some unit →
      microStep hooks ctx unit (.idle scope.id) scope.element scope.id (completeIdleScope hooks ctx scope) state = .ok after →
      FireStep pick hooks ctx unit state after
  | offer {unit : UnitKey} {state after offered : State} {waiting : Parked} {slot : List Parked} {gateway : ElementId}
      {scope : ScopeOccurrenceId} {occurrence : OccurrenceId} : (∀ w ∈ slot, w ∈ state.slots.parked) →
      offerParked hooks ctx state waiting slot = .ok (some (gateway, scope, occurrence, offered)) →
      UnitKey.offerUnit? occurrence (offerRound state occurrence) = some unit →
      microStep hooks ctx unit (.idle scope) (some gateway) scope (fun _ => .ok offered) state = .ok after →
      FireStep pick hooks ctx unit state after
  | finish {state after : State} :
      microStep hooks ctx (.ofRoot (.idle [])) (.idle State.root) none State.root
        (fun s => .ok (endInstance ctx.positionLe .completed none s)) state = .ok after →
      FireStep pick hooks ctx (.ofRoot (.idle [])) state after

/-- The closure has nothing left to run in `state` after the units `log` records but, once its root is idle and no
signal is queued, the instance's completion: no queued signal, no token to move, no idle scope occurrence and no parked
join that fires when it is offered again. -/
def Quiescent (hooks : Hooks) (ctx : Ctx) (log : RunLog) (state : State) : Prop :=
  firstBreadth state.queuedSignals = none ∧ nextToken ctx log state = none ∧ idleScope? (settleCtx ctx log state) state = none ∧
    readyJoins hooks (settleCtx ctx log state) state = .ok []

/-- The context `Step.step` gives every hook of `input`'s closure on `before`: the issuer context's, with the input's
Conditional choices, and, for an input that resumes an occurrence, its take order (`Step.withTakeOrder`), and for an effect
result that its user is unknown (`Ctx.userUnknown`). -/
def inputCtx (hooks : Hooks) (program : Program) (before : Option State) (input : Input) : Ctx :=
  let ctx := { issuerContext hooks program (inputHead input).2.2.2.1 (inputAnswers input) with
    conditionChoices := (inputHead input).2.2.1 }
  match input with
  | .command data => withTakeOrder ctx before .lastFirst (commandResumed? ctx · data)
  | .deliver data => withTakeOrder ctx before .lastFirst (deliveredResumed? hooks ctx data)
  | .timerFire data =>
    withTakeOrder ctx before .lastFirst fun state => (timerItem? ctx state data.occurrence).bind (firedResumed? ctx state)
  | .effectResult data => { withTakeOrder ctx before .declared (effectResumed? ctx · data) with userUnknown := true }
  | .start _ | .cancelInstance _ => ctx


/-- What a start input runs: its start Event's begin in a fresh instance, or that start's job (`Step.beginRoot`), as one
micro-step after the clock advanced to the input's time; then the closure. The start is the
one `chooseStart` picked among the starts the input fired (`admittedStartsFired`). -/
structure StartRan (hooks : Hooks) (program : Program) (payload : StartInput) (after : State) : Prop where
  ran : ∃ start initial moved settled,
    advanceClock payload.atMs
      ((State.initial payload.instanceId (startVariables program payload) payload.businessKey).queueBatch
        (.ofRoot .seed)) = .ok initial ∧
    microStep hooks (inputCtx hooks program none (.start payload)) (.ofRoot .input) (.input .start) (some start) State.root
      (beginRoot hooks (inputCtx hooks program none (.start payload)) start payload.trigger)
      initial = .ok moved ∧
    settleFrom hooks (inputCtx hooks program none (.start payload))
        (closureBound (inputCtx hooks program none (.start payload))) (closureWorkBound (inputCtx hooks program none (.start payload))) (.ofRoot .input) initial
      moved = .ok settled ∧
    orderJournal (inputCtx hooks program none (.start payload)).program.options.branchSchedule initial (.ok settled) = .ok after ∧
    ∃ fired, admittedStartsFired hooks (inputCtx hooks program none (.start payload)) payload = .ok fired ∧
      chooseStart payload.startEvent fired = .ok start

/-- What the transition of a committed input on a running instance (`Step.onRunning`'s argument) is made of: it is
`Step.command`'s, `Step.deliverEffectResult`'s, `Step.jobFailure`'s or `Step.cancelInstance`'s, or it fires, through
`Step.fireItem`, an open item it found or the one `Hooks.delivered` picked. -/
def RunsTransition (hooks : Hooks) (ctx : Ctx) (transition : State → Outcome) : Prop :=
  (∃ data, transition = command hooks ctx data) ∨ (∃ data, transition = deliverEffectResult hooks ctx data) ∨
    (∃ data element code, transition = jobFailure hooks ctx data element code) ∨
    (∃ data, transition = cancelInstance hooks ctx data) ∨ ∀ state after, transition state = .ok after → ∃ item fired,
      (item ∈ itemList state.openItems ∨ ∃ data, hooks.delivered ctx data state = .ok (item, fired)) ∧
      fireItem hooks ctx item fired state = .ok after


/-- How the completion pipeline goes on once the occurrence's writes are made: raised away, its record goes, it is
journalled cancelled and only a compensation run hears of it; otherwise `Hooks.completed` retains it, its record goes,
its continuation runs and it is journalled completed. Its key is read once its writes are made. -/
inductive Finishes (hooks : Hooks) (ctx : Ctx) (id : OccurrenceId) (occurrence : Occurrence) (writes : List (String × Value)) :
    Leave → State → State → Prop where
  | raised {state after : State} :
      continueAfter hooks ctx occurrence .raised writes
        ((state.removeOccurrence ctx.positionLe id).recordEnd (state.keyOf occurrence) .cancelled) = .ok after →
      Finishes hooks ctx id occurrence writes .raised state after
  | left {leave : Leave} {state retained continued : State} : leave ≠ .raised →
      hooks.completed ctx occurrence state = .ok retained →
      continueAfter hooks ctx occurrence leave writes (retained.removeOccurrence ctx.positionLe id) = .ok continued →
      Finishes hooks ctx id occurrence writes leave state (continued.recordEnd (state.keyOf occurrence)
        (if state.interruptedIn id then .cancelled else .completed))


/-- The Multi-Instance hook a begun body occurrence's dispatch ran (`Step.dispatch`, `Step.bodyLoop?`): the occurrence
is numbered as a body, and the header handed over names its element, whose envelope carries the loop handed over. -/
def BodyArrives (hooks : Hooks) (ctx : Ctx) (occurrence : Occurrence) (state after : State) : Prop :=
  ∃ header envelope loop, occurrence.role = .multiInstanceBody ∧ header.id = occurrence.element ∧
    ((ctx.program.element? header.id).bind (·.envelope?)).bind (·.multiInstance) = some loop ∧
    runStages hooks ctx occurrence (bodyEntry hooks ctx header envelope loop occurrence) state = .ok after

/-- The element hook or begin pipeline a begun occurrence's dispatch ran (`Step.dispatch`) when it is neither a start
Event's nor a Multi-Instance body's; only a Scope's begin writes start values. -/
inductive Arrives (hooks : Hooks) (ctx : Ctx) (occurrence : Occurrence) (entry : ScopeEntry)
    (writes : List (String × Value)) (state after : State) : Prop where
  | atActivity {header : Header} {payload : ActivityPayload} : header.id = occurrence.element →
      (ctx.program.element? occurrence.element).bind (·.activity?) = some (header, payload) →
      runStages hooks ctx occurrence (activityEntry hooks ctx header payload occurrence) state = .ok after →
      Arrives hooks ctx occurrence entry writes state after
  | atScope {header : Header} {payload : ScopePayload} : header.id = occurrence.element →
      runStages hooks ctx occurrence (scopeEntry hooks ctx header payload occurrence entry writes) state = .ok after →
      Arrives hooks ctx occurrence entry writes state after
  | atGateway {header : Header} {payload : GatewayPayload} :
      (ctx.program.element? occurrence.element).bind (·.gateway?) = some (header, payload) →
      runStages hooks ctx occurrence (gatewayEntry hooks ctx header payload occurrence) state = .ok after →
      Arrives hooks ctx occurrence entry writes state after
  | atCatch {header : Header} {payload : EventPayload} {subscription : Subscription} : header.id = occurrence.element →
      Laws.IL.Reservable ctx.program occurrence.element → (((ctx.program.element? occurrence.element).bind (·.event?)).bind (·.2.catch?)).isSome = true →
      payload.role = .catch subscription → runStages hooks ctx occurrence (eventEntry hooks ctx header payload occurrence) state = .ok after →
      Arrives hooks ctx occurrence entry writes state after
  | atThrow {header : Header} {payload : EventPayload} {thrown : Throw} : header.id = occurrence.element →
      ((ctx.program.element? occurrence.element).bind (·.event?)).isSome = true →
      payload.role = .throw thrown → runStages hooks ctx occurrence (eventEntry hooks ctx header payload occurrence) state = .ok after →
      Arrives hooks ctx occurrence entry writes state after
  | atLink {header : Header} {payload : EventPayload} :
      (∃ element, ctx.program.element? occurrence.element = some element ∧ element.header = header) →
      (∃ name, payload.role = .linkCatch name ∨ payload.role = .linkThrow name) →
      runStages hooks ctx occurrence (eventEntry hooks ctx header payload occurrence) state = .ok after →
      Arrives hooks ctx occurrence entry writes state after


/-- What a committed queued signal ran (`Step.signalWork`), with what `Step.stale` and `Step.gone` let it find standing:
an issued scope occurrence or occurrence it names, and the scope occurrence it acts from. -/
inductive Performed (hooks : Hooks) (ctx : Ctx) : Signal → State → State → Prop where
  | onRaise {event : Raised} {origin : Origin} {state raised after : State} {carried : Bool} :
      hooks.raise ctx event origin state = .ok (raised, carried) →
      (after = raised ∨ hooks.written ctx origin.offers raised = .ok after) →
      Performed hooks ctx (.raise event origin) state after
  | onBegin {request : BeginRequest} {state after : State} :
      begin hooks ctx request state = .ok after → Performed hooks ctx (.begin request) state after
  | onComplete {occurrence : OccurrenceId} {leave : Leave} {writes : Outputs} {rule : WriteRule} {state after : State} :
      complete hooks ctx occurrence leave writes rule [] state = .ok after →
      Performed hooks ctx (.complete occurrence leave writes rule) state after
  | onWrite {scope : ScopeOccurrenceId} {writes : List (String × Value)} {writer : Writer} {state after : State} :
      ScopeStands state scope → hooks.writeOutputs ctx scope writes writer state = .ok after →
      Performed hooks ctx (.write scope writes writer) state after
  | onRemove {scope : ScopeOccurrenceId} {names : List String} {source : WriteSource} {state after : State} :
      ScopeStands state scope → hooks.removeVariables ctx scope names source state = .ok after →
      Performed hooks ctx (.remove scope names source) state after
  | onOccur {element : ElementId} {scope : ScopeOccurrenceId} {leave : Leave} {writes : List (String × Value)}
      {rule : WriteRule} {offers : List WriteEvent} {state after : State} : ScopeStands state scope →
      complete hooks ctx (state.reserve element scope).2.id leave (.values writes) rule offers (state.reserve element scope).1 =
        .ok after →
      Performed hooks ctx (.occur element scope leave writes rule offers) state after
  | onCancel {occurrence : OccurrenceId} {state : State} :
      Performed hooks ctx (.cancel occurrence) state (state.cancelOccurrence ctx.positionLe occurrence)
  | onFire {item : ItemKey} {fired : Fired} {state after : State} :
      ((∃ open_ ∈ itemList state.openItems, fireItem hooks ctx open_ fired state = .ok after) ∨ after = state) →
      Performed hooks ctx (.fire item fired) state after
  | onEndInstance {status : InstanceStatus} {failure : Option InstanceFailure} {state : State} :
      Performed hooks ctx (.endInstance status failure) state (endInstance ctx.positionLe status failure state)
  | onCompensate {scope : ScopeOccurrenceId} {activity : Option ElementId} {trigger : OccurrenceName} {leave : Option OccurrenceId}
      {resume : Option Resume} {state after : State} : ScopeStands state scope →
      hooks.compensate ctx scope activity trigger leave resume state = .ok after →
      Performed hooks ctx (.compensate scope activity trigger leave resume) state after
  | onCompensationReady {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat} {state after : State} :
      ScopeStands state scope → hooks.compensationReady ctx scope trigger ordinal state = .ok after →
      Performed hooks ctx (.compensationReady scope trigger ordinal) state after
  | onInterrupt {scope : ScopeOccurrenceId} {element : ElementId} {state : State} :
      ScopeStands state scope → Performed hooks ctx (.interrupt scope element) state
        (ctx.interruptInside scope ((state.standingJobs element scope).map (·.id.occurrence)) none state)
  | onRelease {id : OccurrenceId} {state after : State} :
      releaseHeld hooks ctx id state = .ok after → Performed hooks ctx (.release id) state after


/-- What a committed variable, task or incident command ran (`Step.command`). -/
inductive Commands (hooks : Hooks) (ctx : Ctx) (state after : State) : Prop where
  | completeUserTask {header : Header} {payload : ActivityPayload} {item : OpenItem} {values : List (String × Value)} :
      item ∈ itemList state.openItems → item.kind.view.userTask.isSome = true →
      (ctx.program.element? item.element).bind (·.activity?) = some (header, payload) →
      hooks.completeUserTask ctx header payload item values state = .ok after →
      Commands hooks ctx state after
  | updateUserTask {item : OpenItem} {task : UserTaskDetail} {update : UserTaskUpdate} :
      item ∈ itemList state.openItems → item.kind.view.userTask = some task →
      hooks.updateUserTask ctx item task update state = .ok after →
      Commands hooks ctx state after
  | retryIncident {item : OpenItem} {detail : IncidentDetail} :
      item ∈ itemList state.openItems → item.kind.view.incident = some detail →
      hooks.retryIncident ctx item detail state = .ok after →
      Commands hooks ctx state after
  | retryJob {item : OpenItem} {retries : Nat} :
      item ∈ itemList state.openItems → hooks.setJobRetries ctx item retries none state = .ok after →
      Commands hooks ctx state after
  | cancelIncidentProcess :
      hooks.cancelIncidentProcess ctx state = .ok after → Commands hooks ctx state after
  | write {scope : ScopeOccurrenceId} {writes : List (String × Value)} :
      after = state.signal (.write scope writes { rule := .outward, source := .command }) → Commands hooks ctx state after
  | remove {scope : ScopeOccurrenceId} {names : List String} :
      after = state.signal (.remove scope names .command) → Commands hooks ctx state after

/-- What a monadic fold over `Option` keeps of the value it found. -/
theorem foldlM_finds {α β : Type} {f : Option β → α → Except Failure (Option β)} (property : β → Prop) (items : List α)
    (each : ∀ found a result, a ∈ items → (∀ b, found = some b → property b) → f found a = .ok result →
      ∀ b, result = some b → property b) :
    ∀ (init result : Option β), (∀ b, init = some b → property b) →
      items.foldlM f init = .ok result → ∀ b, result = some b → property b := by
  induction items with
  | nil =>
    intro init result kept ran
    simp only [List.foldlM_nil] at ran
    exact (Except.ok.inj ran) ▸ kept
  | cons a rest ih =>
    intro init result kept ran
    simp only [List.foldlM_cons] at ran
    obtain ⟨mid, stepped, ran⟩ := bind_ok ran
    exact ih (fun found x result member => each found x result (List.mem_cons_of_mem _ member)) mid result
      (each _ _ _ List.mem_cons_self kept stepped) ran

/-- The joins `Step.settle` fires next where it enters `state` with the joins `round` of a round still to fire: those, or,
once none is left and nothing else is to run, the round of the rest `state` is. -/
def Fires (hooks : Hooks) (ctx : Ctx) (log : RunLog) (round : List SlotKey) (state : State) (slots : List SlotKey) : Prop :=
  slots = round ∨ round = [] ∧ firstBreadth state.queuedSignals = none ∧ nextToken ctx log state = none ∧
    idleScope? (settleCtx ctx log state) state = none ∧ readyJoins hooks (settleCtx ctx log state) state = .ok slots

/-- `enabled` is the unit `Step.settle` runs next in `state`, after the units `log` records, where it has a signal, a token
or an idle check to run: the first signal in breadth order, else the next token, else the next idle scope occurrence. -/
def Picked (ctx : Ctx) (log : RunLog) (state : State) : Enabled → Prop
  | .signal unit next batch => batch = batchOf unit ∧ firstBreadth state.queuedSignals = some (unit, next)
  | .token unit token => firstBreadth state.queuedSignals = none ∧ nextToken ctx log state = some (unit, token)
  | .idle scope => firstBreadth state.queuedSignals = none ∧ nextToken ctx log state = none ∧
      idleScope? (settleCtx ctx log state) state = some scope

/-- What a join of a round commits in its turn (`Step.fireJoin`): its slot fires there, and its micro-step runs under the
unit its offer is keyed by. -/
inductive JoinFired (hooks : Hooks) (ctx : Ctx) (slot : SlotKey) (state : State) (unit : UnitKey) (after : State) : Prop
  | intro {gateway : ElementId} {scope : ScopeOccurrenceId} {occurrence : OccurrenceId} {offered : State}
      (fires : offerSlot hooks ctx state slot = .ok (some (gateway, scope, occurrence, offered)))
      (keyed : UnitKey.offerUnit? occurrence (offerRound state occurrence) = some unit)
      (stepped : microStep hooks ctx unit (.idle scope) (some gateway) scope (fun _ => .ok offered) state = .ok after)

/-- `Enters hooks ctx log round state log' round' state'`: the closure that enters `state` with the joins `round` still to
fire enters `state'` with `round'`, each entry running the join `Step.settle` fires next (`Fires`) or, with none left to
fire, the signal, token or idle check it picks (`Picked`). -/
inductive Enters (hooks : Hooks) (ctx : Ctx) : RunLog → List SlotKey → State → RunLog → List SlotKey → State → Prop where
  | refl (log : RunLog) (round : List SlotKey) (state : State) : Enters hooks ctx log round state log round state
  | join {log log' : RunLog} {round later round' : List SlotKey} {slot : SlotKey} {state after state' : State} {unit : UnitKey} :
      state.status = .running → Fires hooks ctx log round state (slot :: later) →
      fireJoin hooks (settleCtx ctx log state) slot state = .ok (unit, after) →
      Enters hooks ctx (log.record unit) later { after with reporting := [] } log' round' state' →
      Enters hooks ctx log round state log' round' state'
  | pick {log log' : RunLog} {round' : List SlotKey} {enabled : Enabled} {state after state' : State} {unit : UnitKey} :
      state.status = .running → Picked ctx log state enabled → ClosureStep hooks ctx log unit state after →
      runEnabled hooks (settleCtx ctx log state) enabled state = .ok (unit, after) →
      Enters hooks ctx (log.record unit) [] { after with reporting := [] } log' round' state' →
      Enters hooks ctx log [] state log' round' state'

/-- How the closure fails at an entry of its loop: the join it fires next does, or reading the round of the rest it stands
at; or the signal, token or idle check it picks; or the instance's completion. -/
inductive EntryFails (hooks : Hooks) (ctx : Ctx) (log : RunLog) : List SlotKey → State → Failure → Prop where
  | join {round later : List SlotKey} {slot : SlotKey} {state : State} {failure : Failure} :
      Fires hooks ctx log round state (slot :: later) →
      fireJoin hooks (settleCtx ctx log state) slot state = .error failure → EntryFails hooks ctx log round state failure
  | ready {state : State} {failure : Failure} : readyJoins hooks (settleCtx ctx log state) state = .error failure →
      EntryFails hooks ctx log [] state failure
  | pick {enabled : Enabled} {state : State} {failure : Failure} : Picked ctx log state enabled →
      runEnabled hooks (settleCtx ctx log state) enabled state = .error failure → EntryFails hooks ctx log [] state failure
  | finish {state : State} {failure : Failure} : Quiescent hooks ctx log state →
      microStep hooks (settleCtx ctx log state) (.ofRoot (.idle [])) (.idle State.root) none State.root
        (fun s => .ok (endInstance (settleCtx ctx log state).positionLe .completed none s)) state = .error failure →
      EntryFails hooks ctx log [] state failure

/-- A bind that fails does so at its first part or, that part given, at its second. -/
theorem bind_error {α β ε : Type} {x : Except ε α} {f : α → Except ε β} {failure : ε} (ran : (x >>= f) = .error failure) :
    x = .error failure ∨ ∃ a, x = .ok a ∧ f a = .error failure := by
  cases x with
  | error => cases ran; exact .inl rfl
  | ok a => exact .inr ⟨a, by simp, ran⟩

end Kernel.Laws.Step
