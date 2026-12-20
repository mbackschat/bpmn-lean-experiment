module

public import Kernel.Step.Begin
public import Kernel.Laws.Step.Ran
public import Kernel.Laws.Step.Jobs
public import Kernel.Laws.Step.Stale
import all Kernel.Step.Begin

/-! # Laws of the begin pipeline

What a committed stage of R-69's begin pipeline (`Kernel.Step.Begin`) ran: an entry, then, unless it held, the opening of
what the begun occurrence opens (`Hooks.openBegun`, `Hooks.openTimers`), its start listeners, its outer dispatch and first
evaluation (`Hooks.evaluateBegun`) and its
behaviour. `Kernel.Laws.Step` reads a begin through
these. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.Step

open Kernel
open Kernel.Step

/-- The end listeners ended the completion at `after`: one raised, or a firing of their writes' offer interrupts the
completing occurrence. -/
def ListensOut (hooks : Hooks) (ctx : Ctx) (occurrence : Occurrence) (leave : Leave) (left after : State) : Prop :=
  hooks.listen ctx occurrence (some leave) [] left = .ok (after, .raised) ∨
    ∃ heard evaluated, hooks.listen ctx occurrence (some leave) [] left = .ok (heard, .ran) ∧
      hooks.evaluateBegun ctx occurrence false none (heard.writes.drop heard.draft.offered) heard = .ok (evaluated, true) ∧
      after = markOffered .ran heard evaluated

/-- The end listeners let the completion go on from `offered`: none ran, or they ran and the offer of their writes
fired nothing that interrupts the completing occurrence. -/
def ListensThrough (hooks : Hooks) (ctx : Ctx) (occurrence : Occurrence) (leave : Leave) (left offered : State) :
    Prop :=
  hooks.listen ctx occurrence (some leave) [] left = .ok (offered, .silent) ∨
    ∃ heard evaluated, hooks.listen ctx occurrence (some leave) [] left = .ok (heard, .ran) ∧
      hooks.evaluateBegun ctx occurrence false none (heard.writes.drop heard.draft.offered) heard = .ok (evaluated, false) ∧
      offered = markOffered .ran heard evaluated

/-- What a committed `listenEnd` ran: listeners that ended the completion (`ListensOut`) or let it go on
(`ListensThrough`). -/
theorem listenEnd_ok {hooks : Hooks} {ctx : Ctx} {occurrence : Occurrence} {leave : Leave} {state after : State}
    {through : Bool} (ran : listenEnd hooks ctx occurrence leave state = .ok (after, through)) :
    (through = false ∧ ListensOut hooks ctx occurrence leave state after) ∨
      (through = true ∧ ListensThrough hooks ctx occurrence leave state after) := by
  unfold listenEnd at ran
  obtain ⟨⟨heard, listened⟩, listening, ran⟩ := bind_ok ran
  cases listened with
  | raised => cases ran; exact .inl ⟨rfl, .inl listening⟩
  | silent => cases ran; exact .inr ⟨rfl, .inl listening⟩
  | ran =>
    obtain ⟨⟨evaluated, interrupted⟩, evaluation, ran⟩ := bind_ok ran
    cases ran
    cases interrupted
    · exact .inr ⟨rfl, .inr ⟨heard, evaluated, listening, evaluation, rfl⟩⟩
    · exact .inl ⟨rfl, .inr ⟨heard, evaluated, listening, evaluation, rfl⟩⟩

/-- Listeners that let the completion go on let `listenEnd` go on from what they left. -/
theorem listenEnd_through {hooks : Hooks} {ctx : Ctx} {occurrence : Occurrence} {leave : Leave} {state after : State}
    (through : ListensThrough hooks ctx occurrence leave state after) :
    listenEnd hooks ctx occurrence leave state = .ok (after, true) := by
  unfold listenEnd
  rcases through with silent | ⟨heard, evaluated, rest⟩
  · simp [silent, bind, Except.bind]; rfl
  obtain ⟨listening, evaluation, rfl⟩ := rest
  simp [listening, evaluation, bind, Except.bind]; rfl

/-- A caught boundary's offer (`Step.offerCaught`) offers nothing where it carries none, else is `Hooks.evaluateBegun`'s
offer of what it carries. -/
theorem offerCaught_ok {hooks : Hooks} {ctx : Ctx} {occurrence : Occurrence} {offers : List WriteEvent}
    {state after : State} {cut : Bool} (ran : offerCaught hooks ctx occurrence offers state = .ok (after, cut)) :
    (offers = [] ∧ after = state ∧ cut = false) ∨ hooks.evaluateBegun ctx occurrence false none offers state = .ok (after, cut) := by
  unfold offerCaught at ran
  split at ran
  · rename_i empty
    cases ran
    exact .inl ⟨List.isEmpty_iff.mp empty, rfl, rfl⟩
  · exact .inr ran

/-- A completion that carries no offer offers nothing (`Step.offerCaught`). -/
theorem offerCaught_nil (hooks : Hooks) (ctx : Ctx) (occurrence : Occurrence) (state : State) :
    offerCaught hooks ctx occurrence [] state = .ok (state, false) := by
  simp [offerCaught]

/-- What a flow's take did (`Step.takeFlow`): the token's scope occurrence stood, and the take listeners raised, which
ends the arrival, were silent, or ran and the offer of their writes (`Hooks.evaluateTaken`) decided whether it goes on. -/
def TookTo (hooks : Hooks) (ctx : Ctx) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource)
    (state taken : State) (goes : Bool) : Prop :=
  ScopeStands state scope ∧
    ((hooks.take ctx flow scope source state = .ok (taken, .raised) ∧ goes = false) ∨
      (hooks.take ctx flow scope source state = .ok (taken, .silent) ∧ goes = true) ∨
      ∃ heard evaluated interrupted, hooks.take ctx flow scope source state = .ok (heard, .ran) ∧
        hooks.evaluateTaken ctx scope (heard.writes.drop heard.draft.offered) heard = .ok (evaluated, interrupted) ∧
        taken = markOffered .ran heard evaluated ∧ goes = !interrupted)

theorem takeFlow_ok {hooks : Hooks} {ctx : Ctx} {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource}
    {state taken : State} {goes : Bool} (ran : takeFlow hooks ctx flow scope source state = .ok (taken, goes)) :
    TookTo hooks ctx flow scope source state taken goes := by
  unfold takeFlow at ran
  obtain ⟨_, required, ran⟩ := bind_ok ran
  refine ⟨requireScope_stands required, ?_⟩
  obtain ⟨⟨heard, listened⟩, listening, ran⟩ := bind_ok ran
  cases listened with
  | raised => cases ran; exact .inl ⟨listening, rfl⟩
  | silent => cases ran; exact .inr (.inl ⟨listening, rfl⟩)
  | ran =>
    obtain ⟨⟨evaluated, interrupted⟩, evaluation, ran⟩ := bind_ok ran
    cases ran
    exact .inr (.inr ⟨heard, evaluated, interrupted, listening, evaluation, rfl, rfl⟩)

/-- A silent take lets the arrival go on from the state it ran on. -/
theorem tookTo_silent {hooks : Hooks} {ctx : Ctx} {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource}
    {state taken : State} {goes : Bool} (silent : hooks.take ctx flow scope source state = .ok (state, .silent))
    (took : TookTo hooks ctx flow scope source state taken goes) : taken = state ∧ goes = true := by
  obtain ⟨-, took⟩ := took
  rcases took with ⟨heard, -⟩ | ⟨heard, going⟩ | ⟨_, _, _, ⟨heard, -⟩⟩ <;> rw [silent] at heard <;> cases heard
  exact ⟨.refl _, going⟩

/-- What a committed `offerBegun` ran: `Hooks.written` on the writes no stage offered, then the marker. -/
theorem offerBegun_ok {hooks : Hooks} {ctx : Ctx} {state after : State} (ran : offerBegun hooks ctx state = .ok after) :
    ∃ offered, hooks.written ctx (state.writes.drop state.draft.offered) state = .ok offered ∧
      after = { offered with draft := { offered.draft with offered := state.writes.length } } := by
  unfold offerBegun at ran
  obtain ⟨offered, offering, ran⟩ := bind_ok ran
  exact ⟨offered, offering, (Except.ok.inj ran).symm⟩

/-- What a committed `offerEntry` ran: `Hooks.evaluateBegun` asked to offer the writes no stage offered and to open
nothing, then the marker. -/
theorem offerEntry_ok {hooks : Hooks} {ctx : Ctx} {occurrence : Occurrence} {state after : State}
    {interrupted : Bool} (ran : offerEntry hooks ctx occurrence state = .ok (after, interrupted)) :
    ∃ offered, hooks.evaluateBegun ctx occurrence false none (state.writes.drop state.draft.offered) state =
      .ok (offered, interrupted) ∧ after = { offered with draft := { offered.draft with offered := state.writes.length } } := by
  unfold offerEntry at ran
  obtain ⟨⟨offered, cut⟩, offering, ran⟩ := bind_ok ran
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
  exact ⟨offered, offering, rfl⟩

/-- What a committed `afterEntry` ran: the opening, or nothing to open; the Timers; the start listeners, a raise of
which ends it; then the behaviour, or the outer dispatch and first evaluation, the writes then marked offered, and the
behaviour unless a firing of it interrupts the occurrence. -/
theorem afterEntry_ok {hooks : Hooks} {ctx : Ctx} {occurrence : Occurrence} {next : Proceeds} {state after : State}
    (ran : afterEntry hooks ctx occurrence next state = .ok after) :
    ∃ opened timed heard listened,
      (opened = state ∨ hooks.openBegun ctx occurrence next.boundaries next.opened state = .ok opened) ∧
      next.timers opened = .ok timed ∧ hooks.listen ctx occurrence none next.carried timed = .ok (heard, listened) ∧
      ((listened = .raised ∧ after = heard) ∨ (listened ≠ .raised ∧ (next.behave heard = .ok after ∨
        ∃ evaluated interrupted, hooks.evaluateBegun ctx occurrence next.boundaries next.opened
            (next.carried ++ heard.writes.drop heard.draft.offered) heard = .ok (evaluated, interrupted) ∧
          (after = { evaluated with draft := { evaluated.draft with offered := heard.writes.length } } ∨
            next.behave { evaluated with draft := { evaluated.draft with offered := heard.writes.length } } = .ok after)))) := by
  unfold afterEntry at ran
  obtain ⟨opened, staging, ran⟩ := bind_ok ran
  obtain ⟨timed, timing, ran⟩ := bind_ok ran
  obtain ⟨⟨heard, listened⟩, listening, ran⟩ := bind_ok ran
  refine ⟨opened, timed, heard, listened, ?_, timing, listening, ?_⟩
  · unfold openStage at staging
    split at staging
    · exact .inl (Except.ok.inj staging).symm
    · exact .inr staging
  cases listened with
  | raised =>
    simp only [beq_iff_eq, ↓reduceIte] at ran
    exact .inl ⟨rfl, (Except.ok.inj ran).symm⟩
  | silent =>
    refine .inr ⟨nofun, ?_⟩
    simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte] at ran
    split at ran
    · exact .inl ran
    · obtain ⟨⟨evaluated, interrupted⟩, evaluation, ran⟩ := bind_ok ran
      refine .inr ⟨evaluated, interrupted, evaluation, ?_⟩
      split at ran
      · exact .inl (Except.ok.inj ran).symm
      · exact .inr ran
  | ran =>
    refine .inr ⟨nofun, .inr ?_⟩
    simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte] at ran
    split at ran
    · rename_i bad
      simp at bad
    obtain ⟨⟨evaluated, interrupted⟩, evaluation, ran⟩ := bind_ok ran
    refine ⟨evaluated, interrupted, evaluation, ?_⟩
    split at ran
    · exact .inl (Except.ok.inj ran).symm
    · exact .inr ran

/-- A state `afterEntry` hands the behaviour of a begin entered at `state`: past the opening, the Timers and start
listeners that did not raise, then, where the outer dispatch ran, past a dispatch that interrupted nothing, its writes
marked offered. -/
def BehavesAt (hooks : Hooks) (ctx : Ctx) (occurrence : Occurrence) (next : Proceeds) (state armed : State) : Prop :=
  ∃ (opened timed heard : State) (listened : Listened),
    (opened = state ∨ hooks.openBegun ctx occurrence next.boundaries next.opened state = .ok opened) ∧
    next.timers opened = .ok timed ∧ hooks.listen ctx occurrence none next.carried timed = .ok (heard, listened) ∧
    listened ≠ .raised ∧ (armed = heard ∨ ∃ evaluated, hooks.evaluateBegun ctx occurrence next.boundaries next.opened
      (next.carried ++ heard.writes.drop heard.draft.offered) heard = .ok (evaluated, false) ∧
      armed = { evaluated with draft := { evaluated.draft with offered := heard.writes.length } })

/-- **A begin's behaviour runs only where `afterEntry` hands it** (`BehavesAt`): what `afterEntry` answers, a failure
included, is the behaviour's answer at such a state, or an answer no behaviour changes. A check inside a behaviour that
no `BehavesAt` state reaches is therefore never reached. -/
theorem afterEntry_behaves (hooks : Hooks) (ctx : Ctx) (occurrence : Occurrence) (next : Proceeds) (state : State) :
    (∃ armed, BehavesAt hooks ctx occurrence next state armed ∧
        next.behave armed = afterEntry hooks ctx occurrence next state) ∨
      ∀ behave, afterEntry hooks ctx occurrence { next with behave } state = afterEntry hooks ctx occurrence next state := by
  have staged : ∀ behave, openStage hooks ctx occurrence { next with behave } state =
      openStage hooks ctx occurrence next state := fun _ => rfl
  unfold afterEntry
  simp only [staged]
  cases staging : openStage hooks ctx occurrence next state with
  | error _ => exact .inr fun _ => rfl
  | ok opened =>
  have opened' : opened = state ∨ hooks.openBegun ctx occurrence next.boundaries next.opened state = .ok opened := by
    unfold openStage at staging
    split at staging
    · exact .inl (Except.ok.inj staging).symm
    · exact .inr staging
  simp only [bind, Except.bind]
  cases timing : next.timers opened with
  | error _ => exact .inr fun _ => rfl
  | ok timed =>
  simp only
  cases listening : hooks.listen ctx occurrence none next.carried timed with
  | error _ => exact .inr fun _ => rfl
  | ok pair =>
  obtain ⟨heard, listened⟩ := pair
  simp only
  by_cases raised : listened = .raised
  · subst raised
    exact .inr fun _ => rfl
  have unraised : (listened == .raised) = false := beq_eq_false_iff_ne.mpr raised
  simp only [unraised, Bool.false_eq_true, ↓reduceIte]
  split
  · exact .inl ⟨heard, ⟨opened, timed, heard, listened, opened', timing, listening, raised, .inl rfl⟩, rfl⟩
  cases evaluation : hooks.evaluateBegun ctx occurrence next.boundaries next.opened
      (next.carried ++ heard.writes.drop heard.draft.offered) heard with
  | error _ => exact .inr fun _ => rfl
  | ok pair =>
  obtain ⟨evaluated, interrupted⟩ := pair
  simp only
  cases interrupted
  · exact .inl ⟨_, ⟨opened, timed, heard, listened, opened', timing, listening, raised,
      .inr ⟨evaluated, evaluation, rfl⟩⟩, rfl⟩
  · exact .inr fun _ => rfl

/-- **What a behaviour reads is what its entry left** where no start listener runs: from an entered state that keeps
`inv`, the opening, the Timers (`times`) and the outer dispatch keep what an evaluation reads
(`HookContract.openBegun`, `HookContract.evaluateBegun`, `Laws.State.ReadsKept`), so every state `afterEntry` hands the
behaviour (`BehavesAt`) reads as the entered one. -/
theorem BehavesAt.reads {hooks : Hooks} {hookWrites : PipelineWrites} {inv src : Program → State → Prop}
    (contract : HookContract hooks hookWrites inv src) {ctx : Ctx} {occurrence : Occurrence} {next : Proceeds}
    {state armed : State} (holds : inv ctx.program state) (member : occurrence ∈ state.occurrences)
    (begun : occurrence.begun = true) (standing : ScopeStands state occurrence.scope)
    (entered : ∀ scope, next.opened = some scope → ScopeStands state scope)
    (times : ∀ opened timed, inv ctx.program opened → BeginFrame state opened → next.timers opened = .ok timed →
      inv ctx.program timed ∧ Laws.State.ReadsKept opened timed)
    (silent : ∀ s, hooks.listen ctx occurrence none next.carried s = .ok (s, .silent))
    (at_ : BehavesAt hooks ctx occurrence next state armed) : Laws.State.ReadsKept state armed := by
  obtain ⟨opened, timed, heard, rest⟩ := at_
  obtain ⟨listened, opening, rest⟩ := rest
  obtain ⟨timing, listening, -, handed⟩ := rest
  obtain ⟨openedHolds, openedFrame, openedReads⟩ : inv ctx.program opened ∧ BeginFrame state opened ∧
      Laws.State.ReadsKept state opened := by
    rcases opening with rfl | opening
    · exact ⟨holds, .refl _, .refl _⟩
    exact contract.openBegun _ _ _ _ _ _ holds member begun standing entered opening
  obtain ⟨timedHolds, timedReads⟩ := times _ _ openedHolds openedFrame timing
  rw [silent] at listening
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Except.ok.inj listening)
  have heardReads := openedReads.trans timedReads
  rcases handed with rfl | ⟨evaluated, evaluation, rfl⟩
  · exact heardReads
  exact heardReads.trans ((contract.evaluateBegun _ _ _ _ _ _ _ _ timedHolds evaluation).2.2.2.trans ⟨rfl, rfl, rfl, rfl⟩)

/-- An entry that leaves no Timers of its own keeps what an evaluation reads where its Timers would open. -/
theorem untimed_reads {inv : Program → State → Prop} {program : Program} (state : State) :
    ∀ opened timed, inv program opened → BeginFrame state opened → (.ok opened : Outcome) = .ok timed →
      inv program timed ∧ Laws.State.ReadsKept opened timed :=
  fun _ _ holds _ same => by cases same; exact ⟨holds, .refl _⟩

/-- Marking the writes offered where a listener ran sets the marker and nothing else. -/
theorem markOffered_ran (heard state : State) :
    markOffered .ran heard state = { state with draft := { state.draft with offered := heard.writes.length } } := by
  simp [markOffered]

/-- Marking the writes offered changes nothing else. -/
theorem markOffered_cases (listened : Listened) (heard state : State) : markOffered listened heard state = state ∨
    markOffered listened heard state = { state with draft := { state.draft with offered := heard.writes.length } } := by
  unfold markOffered
  split
  · exact .inr rfl
  · exact .inl rfl

/-- **The begin unit, stated once over its stages**: a committed begin of any element kind ran its entry and, unless the
entry held the occurrence, the later stages. -/
theorem runStages_ok {hooks : Hooks} {ctx : Ctx} {occurrence : Occurrence}
    {enter : State → Except Failure (State × Option Proceeds)} {state after : State}
    (ran : runStages hooks ctx occurrence enter state = .ok after) :
    ∃ entered result, enter state = .ok (entered, result) ∧ ((result = none ∧ after = entered) ∨
      ∃ next, result = some next ∧ afterEntry hooks ctx occurrence next entered = .ok after) := by
  unfold runStages at ran
  obtain ⟨⟨entered, result⟩, entering, ran⟩ := bind_ok ran
  refine ⟨entered, result, entering, ?_⟩
  rcases result with _ | next
  · cases ran; exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨next, rfl, ran⟩

/-- A begin reads its entry at the begun state alone. -/
theorem runStages_congr {hooks : Hooks} {ctx : Ctx} {occurrence : Occurrence}
    {enter enter' : State → Except Failure (State × Option Proceeds)} {state : State} (same : enter state = enter' state) :
    runStages hooks ctx occurrence enter state = runStages hooks ctx occurrence enter' state := by
  unfold runStages; rw [same]

/-- `Step.openRootStart` restated. -/
theorem openRootStart_eq {hooks : Hooks} {ctx : Ctx} {payload : StartPayload} {trigger : StartTrigger}
    {state : State} : openRootStart hooks ctx payload trigger state = (requireScope state State.root >>= fun _ =>
      hooks.startValues ctx payload trigger state >>= fun (state, values) =>
      hooks.writeOutputs ctx State.root values { rule := .outward, source := state.scopeSource State.root } state >>= fun state =>
      hooks.openRoot ctx state) := by rfl

/-- `Step.offerDelayed` restated. -/
theorem offerDelayed_eq {hooks : Hooks} {ctx : Ctx} {occurrence : Occurrence} {arrive : State → Outcome} {state : State} :
    offerDelayed hooks ctx occurrence arrive state =
      (offerEntry hooks ctx occurrence state >>= fun (offered, cut) => if cut then .ok offered else arrive offered) := by
  rfl

/-- A start Event that starts its instance (`startsInstance`) begins in a scope occurrence the state finds. -/
theorem startsInstance_found {state : State} {scope : ScopeOccurrenceId} (starts : startsInstance state scope = true) :
    ∃ entry, state.scopeOf? scope = some entry := by
  unfold startsInstance at starts
  cases found : state.scopeOf? scope with
  | none => rw [found] at starts; cases starts
  | some entry => exact ⟨entry, rfl⟩

/-- `Step.openInstance` restated. -/
theorem openInstance_eq {hooks : Hooks} {ctx : Ctx} {root : ScopeOccurrenceId} {state : State} :
    openInstance hooks ctx root state = (hooks.processListen ctx .start root state >>= fun heard =>
      hooks.evaluateRoot ctx root heard >>= fun (evaluated, interrupted) =>
      .ok (if interrupted then markOffered .ran heard evaluated else evaluated, interrupted)) := by
  rfl

theorem startEntry_eq (hooks : Hooks) (ctx : Ctx) (header : Header) (payload : StartPayload)
    (occurrence : Occurrence) (state : State) : startEntry hooks ctx header payload occurrence state =
      if !startsInstance state occurrence.scope then .ok (state, some { behave := hooks.arriveStart ctx header payload occurrence })
      else if occurrence.scope == State.root && (ctx.program.standingStart? header.id).isNone then
        .ok (state, some { behave := offerDelayed hooks ctx occurrence (hooks.arriveStart ctx header payload occurrence) })
      else openInstance hooks ctx occurrence.scope state >>= fun (started, interrupted) =>
        .ok (started, if interrupted then none
          else some { behave := offerDelayed hooks ctx occurrence (hooks.arriveStart ctx header payload occurrence) }) := by
  unfold startEntry; rfl

theorem gatewayEntry_eq (hooks : Hooks) (ctx : Ctx) (header : Header) (payload : GatewayPayload) (occurrence : Occurrence)
    (state : State) : gatewayEntry hooks ctx header payload occurrence state =
      .ok (state, some { boundaries := hooks.opensArms ctx header payload occurrence
                         behave := hooks.arriveGateway ctx header payload occurrence }) := by
  unfold gatewayEntry; rfl

/-- A Gateway's begin that opens nothing and whose start listeners are silent is its behaviour. -/
theorem gatewayBegin_idle {hooks : Hooks} {ctx : Ctx} {header : Header} {payload : GatewayPayload} {occurrence : Occurrence}
    {state after : State} (idle : hooks.opensArms ctx header payload occurrence = false)
    (unheard : hooks.listen ctx occurrence none [] state = .ok (state, .silent))
    (ran : runStages hooks ctx occurrence (gatewayEntry hooks ctx header payload occurrence) state = .ok after) :
    hooks.arriveGateway ctx header payload occurrence state = .ok after := by
  unfold runStages gatewayEntry afterEntry openStage at ran
  simpa [idle, unheard, bind, Except.bind] using ran

/-- What a committed `activityEntry` ran: the entry hook, and what it leaves unless it held. -/
theorem activityEntry_ok {hooks : Hooks} {ctx : Ctx} {header : Header} {payload : ActivityPayload}
    {occurrence : Occurrence} {state entered : State} {result : Option Proceeds}
    (ran : activityEntry hooks ctx header payload occurrence state = .ok (entered, result)) :
    ∃ inputs, hooks.enterActivity ctx header payload occurrence state = .ok (entered, inputs) ∧
      result = inputs.map fun inputs => { boundaries := opensBoundaries payload.envelope
                                          timers := hooks.openTimers ctx payload occurrence
                                          behave := hooks.behaveActivity ctx header payload occurrence inputs state } := by
  unfold activityEntry at ran
  obtain ⟨⟨_, inputs⟩, entry, ran⟩ := bind_ok ran
  cases ran
  exact ⟨inputs, entry, rfl⟩

/-- An entered Scope's behaviour: the triggered scope's values installed, then its start's job where the start stands
one (R-37), else its start's begin. -/
theorem scopeBehave_eq {hooks : Hooks} {ctx : Ctx} {header : Header} {payload : ScopePayload} {entry : ScopeEntry}
    {scope : ScopeOccurrenceId} {state : State} : scopeBehave hooks ctx header payload entry scope state =
      (installLocals hooks ctx scope entry.locals state >>= fun installed =>
        match ctx.program.standingScopeStart? header.id with
        | some start => hooks.standBefore ctx start none scope installed
        | none => hooks.behaveSubProcess ctx header payload entry scope installed) := by
  unfold scopeBehave; rfl

/-- The triggered scope's values are none, or written as the entered scope occurrence's own. -/
theorem installLocals_ok {hooks : Hooks} {ctx : Ctx} {scope : ScopeOccurrenceId} {locals : List (String × Value)}
    {state after : State} (ran : installLocals hooks ctx scope locals state = .ok after) : after = state ∨
      hooks.writeOutputs ctx scope locals { rule := .own, source := state.scopeSource scope } state = .ok after := by
  unfold installLocals at ran
  split at ran
  · exact .inl (Except.ok.inj ran).symm
  · exact .inr ran

/-- What a committed `scopeEntry` ran: the entry hook, then the start values, kept with the held occurrence where it
held (`State.holdWrites`) and written otherwise. -/
theorem scopeEntry_ok {hooks : Hooks} {ctx : Ctx} {header : Header} {payload : ScopePayload}
    {occurrence : Occurrence} {entry : ScopeEntry} {writes : List (String × Value)} {state after : State}
    {result : Option Proceeds} (ran : scopeEntry hooks ctx header payload occurrence entry writes state = .ok (after, result)) :
    ∃ entered scope?, hooks.enterSubProcess ctx header payload occurrence entry state = .ok (entered, scope?) ∧
      ((scope? = none ∧ result = none ∧ after = entered.holdWrites occurrence.id writes) ∨ ∃ scope, scope? = some scope ∧
        writeStart hooks ctx occurrence.id writes entered = .ok after ∧
        result = some { boundaries := opensBoundaries payload.envelope, opened := some scope, carried := entry.offers
                        behave := scopeBehave hooks ctx header payload entry scope }) := by
  unfold scopeEntry at ran
  obtain ⟨⟨entered, scope?⟩, entering, ran⟩ := bind_ok ran
  refine ⟨entered, scope?, entering, ?_⟩
  rcases scope? with _ | scope
  · cases empty : entry.offers.isEmpty <;> simp only [empty, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at ran
    cases ran; exact .inl ⟨rfl, rfl, rfl⟩
  · obtain ⟨written, write, ran⟩ := bind_ok ran
    cases ran
    exact .inr ⟨scope, rfl, write, rfl⟩

/-- What a committed `bodyEntry` ran: the entry hook, and what it leaves unless it held the body. -/
theorem bodyEntry_ok {hooks : Hooks} {ctx : Ctx} {header : Header} {envelope : Envelope} {loop : MultiInstance}
    {occurrence : Occurrence} {state entered : State} {result : Option Proceeds}
    (ran : bodyEntry hooks ctx header envelope loop occurrence state = .ok (entered, result)) :
    ∃ scope, hooks.enterBody ctx header envelope loop occurrence state = .ok (entered, scope) ∧
      result = scope.map fun scope => { boundaries := !envelope.boundaries.isEmpty
                                        behave := hooks.behaveBody ctx header envelope loop occurrence scope } := by
  unfold bodyEntry at ran
  obtain ⟨⟨_, scope⟩, entry, ran⟩ := bind_ok ran
  cases ran
  exact ⟨scope, entry, rfl⟩

/-- What a committed catch Event's entry ran: the opening of its own item, unevaluated, and its frame's entry, in either
order. -/
theorem eventEntry_catch {hooks : Hooks} {ctx : Ctx} {header : Header} {payload : EventPayload} {subscription : Subscription}
    {occurrence : Occurrence} {state entered : State} {result : Option Proceeds} (role : payload.role = .catch subscription)
    (ran : eventEntry hooks ctx header payload occurrence state = .ok (entered, result)) :
    (∃ between, (hooks.enterEvent ctx header payload occurrence state = .ok between ∧
        hooks.openCatch ctx subscription occurrence between = .ok entered) ∨
      (hooks.openCatch ctx subscription occurrence state = .ok between ∧
        hooks.enterEvent ctx header payload occurrence between = .ok entered)) ∧
      result = some { behave := hooks.behaveCatch ctx occurrence } := by
  simp only [eventEntry, role] at ran
  split at ran
  · obtain ⟨between, entering, ran⟩ := bind_ok ran
    obtain ⟨_, opening, ran⟩ := bind_ok ran
    cases ran
    exact ⟨⟨between, .inl ⟨entering, opening⟩⟩, rfl⟩
  · obtain ⟨between, opening, ran⟩ := bind_ok ran
    obtain ⟨_, entering, ran⟩ := bind_ok ran
    cases ran
    exact ⟨⟨between, .inr ⟨opening, entering⟩⟩, rfl⟩

/-- What a committed throw Event's entry ran: its frame's entry. -/
theorem eventEntry_throw {hooks : Hooks} {ctx : Ctx} {header : Header} {payload : EventPayload} {thrown : Throw}
    {occurrence : Occurrence} {state entered : State} {result : Option Proceeds} (role : payload.role = .throw thrown)
    (ran : eventEntry hooks ctx header payload occurrence state = .ok (entered, result)) :
    hooks.enterEvent ctx header payload occurrence state = .ok entered ∧
      result = some { behave := hooks.arriveThrow ctx header payload thrown occurrence } := by
  simp only [eventEntry, role] at ran
  obtain ⟨_, entering, ran⟩ := bind_ok ran
  cases ran
  exact ⟨entering, rfl⟩

theorem eventEntry_link {hooks : Hooks} {ctx : Ctx} {header : Header} {payload : EventPayload}
    {occurrence : Occurrence} {state : State} (role : ∃ name, payload.role = .linkCatch name ∨ payload.role = .linkThrow name) :
    eventEntry hooks ctx header payload occurrence state =
      .ok (state, some { behave := hooks.arriveLink ctx header payload occurrence }) := by
  obtain ⟨name, role | role⟩ := role <;> simp only [eventEntry, role]

/-- A committed begin issued the occurrence `State.beginOccurrence` makes, numbered under `Step.roleOf`, and ran its
begin pipeline (`dispatch`), which writes its start's values. -/
theorem begin_ok {hooks : Hooks} {ctx : Ctx} {request : BeginRequest} {state next : State}
    (ran : begin hooks ctx request state = .ok next) :
    ∃ sourceType begun occurrence, ctx.program.sourceType? request.element = some sourceType ∧
      state.beginOccurrence request (roleOf ctx.program request) sourceType = (begun, occurrence) ∧
      dispatch hooks ctx occurrence
        { inner := request.inner, handled := request.handled, locals := request.locals, offers := request.offers }
        request.writes begun = .ok next := by
  unfold begin at ran
  split at ran
  · rename_i sourceType known
    obtain ⟨_, _, ran⟩ := bind_ok ran
    dsimp only at ran
    exact ⟨sourceType, _, _, known, by simp, deferred_ok ran⟩
  · simp at ran

/-- A begin writes no start values, or writes them outward from the scope occurrence its occurrence owns. -/
theorem writeStart_ok {hooks : Hooks} {ctx : Ctx} {occurrence : OccurrenceId} {writes : List (String × Value)} {state after : State}
    (ran : writeStart hooks ctx occurrence writes state = .ok after) : (writes = [] ∧ after = state) ∨ writes ≠ [] ∧
      ∃ scope, state.localScope? occurrence = some scope ∧ hooks.writeOutputs ctx scope writes
        { rule := .outward, source := state.occurrenceSource occurrence } state = .ok after := by
  unfold writeStart at ran
  split at ran
  · exact .inl ⟨List.isEmpty_iff.mp ‹_›, (Except.ok.inj ran).symm⟩
  · split at ran
    · exact .inr ⟨fun empty => by simp_all, _, ‹_›, ran⟩
    · simp at ran

/-- An Event's occurrence numbers under its element's counter: an Event has no envelope, so no Multi-Instance body. -/
theorem roleOf_event {program : Program} {request : BeginRequest}
    (event : ((program.element? request.element).bind (·.event?)).isSome = true) : roleOf program request = .element := by
  unfold roleOf
  cases found : program.element? request.element with
  | none => simp [found] at event
  | some element => cases element <;> split <;> simp_all [Laws.IL.envelope?_event, Laws.IL.event?_activity,
      Laws.IL.event?_scope, Laws.IL.event?_gateway, Laws.IL.event?_start]

/-- A begin never numbers on a job counter. -/
theorem roleOf_notJob {program : Program} {request : BeginRequest} : roleOf program request ≠ .job := by
  unfold roleOf
  dsimp only
  split
  · simp
  · split <;> simp

/-- A begin numbers a flow node: on the element's own counter or a body's. -/
theorem roleOf_isFlowNode {program : Program} {request : BeginRequest} : (roleOf program request).isFlowNode = true := by
  unfold roleOf
  dsimp only
  split
  · simp
  · split <;> simp

/-- A body numbers apart exactly for an element with a Multi-Instance envelope begun as no instance. -/
theorem roleOf_body {program : Program} {request : BeginRequest} : roleOf program request = .multiInstanceBody ↔
    (((program.element? request.element).bind (·.envelope?)).bind (·.multiInstance)).isSome = true ∧
      ∀ body, request.continuation ≠ .multiInstance body := by
  unfold roleOf
  dsimp only
  generalize (((program.element? request.element).bind (·.envelope?)).bind (·.multiInstance)).isSome = loops
  cases request.continuation <;> cases loops <;> simp

/-- An occurrence of a Gateway goes to its begin: a Gateway has no envelope, so no loop wraps it, and its begin carries no
start values. -/
theorem dispatch_gateway {hooks : Hooks} {ctx : Ctx} {occurrence : Occurrence} {entry : ScopeEntry}
    {state : State} {header : Header} {payload : GatewayPayload}
    (element : ctx.program.element? occurrence.element = some (.gateway header payload)) :
    dispatch hooks ctx occurrence entry [] state =
      runStages hooks ctx occurrence (gatewayEntry hooks ctx header payload occurrence) state := by
  unfold dispatch
  exact runStages_congr (by simp [entryOf, element, bodyLoop?, Laws.IL.envelope?_gateway])

/-- A committed begin began in a scope occurrence that stands (`Step.requireScope`). -/
theorem begin_scope {hooks : Hooks} {ctx : Ctx} {request : BeginRequest} {state next : State}
    (ran : begin hooks ctx request state = .ok next) : ScopeStands state request.scope := by
  unfold begin at ran
  split at ran
  · obtain ⟨_, required, _⟩ := bind_ok ran
    exact requireScope_stands required
  · simp at ran

/-- A committed dispatch ran a start Event's hook or a Multi-Instance body's begin, writing no start values, or the hook
or begin of its element (`Arrives`), which is no start Event and declares no Multi-Instance envelope if the occurrence is
numbered as a body. -/
theorem dispatch_unstarted {hooks : Hooks} {ctx : Ctx} {occurrence : Occurrence} {entry : ScopeEntry}
    {writes : List (String × Value)} {state after : State}
    (ran : dispatch hooks ctx occurrence entry writes state = .ok after) :
    (∃ header payload, runStages hooks ctx occurrence (startEntry hooks ctx header payload occurrence) state = .ok after) ∨
      BodyArrives hooks ctx occurrence state after ∨
      ((ctx.program.element? occurrence.element).bind (·.start?) = none ∧ (occurrence.role = .multiInstanceBody →
        ((ctx.program.element? occurrence.element).bind (·.envelope?)).bind (·.multiInstance) = none) ∧
        Arrives hooks ctx occurrence entry writes state after) := by
  unfold dispatch at ran
  -- a begin whose entry is `enter` at the begun state is the begin of `enter`
  have staged : ∀ {enter : State → Except Failure (State × Option Proceeds)},
      entryOf hooks ctx occurrence entry writes state = enter state →
      runStages hooks ctx occurrence enter state = .ok after := fun same => runStages_congr same ▸ ran
  obtain ⟨_, _, entering, -⟩ := runStages_ok ran
  unfold entryOf at entering staged
  dsimp only at entering staged
  have unwritten : ∀ {entered : Except Failure (State × Option Proceeds)} {found}, (if writes.isEmpty then entered
      else .error (.semanticFailure .invariant "start-writes-without-scope")) = .ok found → writes.isEmpty = true :=
    fun ran => by split at ran; assumption; cases ran
  cases known : ctx.program.element? occurrence.element with
  | none => simp [known] at entering
  | some element =>
    simp only [known] at entering staged
    cases loop : bodyLoop? element occurrence with
    | some pair =>
      simp only [loop] at entering staged
      simp only [unwritten entering, ite_true] at staged
      unfold bodyLoop? at loop; split at loop
      · obtain ⟨_, found, picked⟩ := Option.bind_eq_some_iff.mp loop
        obtain ⟨_, carried, rfl⟩ := Option.map_eq_some_iff.mp picked
        have named := Laws.IL.element?_header known
        exact .inr (.inl ⟨_, _, _, beq_iff_eq.mp ‹_›, named, by simp [named, known, found, carried], staged rfl⟩)
      · cases loop
    | none =>
      simp only [loop] at entering staged
      have single : occurrence.role = .multiInstanceBody →
          ((some element).bind (·.envelope?)).bind (·.multiInstance) = none := fun body => by
        simpa [bodyLoop?, body] using loop
      cases element with
      | start header payload =>
        dsimp only at entering staged
        split at entering
        · simp at entering
        · rename_i unflowed
          simp only [unflowed, unwritten entering, ite_true, Bool.false_eq_true, ite_false] at staged
          exact .inl ⟨_, _, staged rfl⟩
      | activity header payload =>
        simp only [unwritten entering, ite_true] at staged
        exact .inr (.inr ⟨by simp [Laws.IL.start?_activity], single, .atActivity (Laws.IL.header_activity header payload ▸
          Laws.IL.element?_header known) (by rw [known]; exact Laws.IL.activity?_activity header payload) (staged rfl)⟩)
      | scope header payload => exact .inr (.inr ⟨by simp [Laws.IL.start?_scope], single,
          .atScope (Laws.IL.header_scope header payload ▸ Laws.IL.element?_header known) (staged rfl)⟩)
      | gateway header payload =>
        simp only [unwritten entering, ite_true] at staged
        exact .inr (.inr ⟨by simp [Laws.IL.start?_gateway], single,
          .atGateway (by rw [known]; exact Laws.IL.gateway?_gateway header payload) (staged rfl)⟩)
      | event header payload =>
        refine .inr (.inr ⟨by simp [Laws.IL.start?_event], single, ?_⟩)
        simp only [unwritten entering, ite_true] at staged
        cases role : payload.role with
        | «catch» subscription =>
          exact .atCatch (Laws.IL.element?_event known) (.inr ⟨_, Laws.IL.element?_mem known, Laws.IL.element?_header known,
            Laws.IL.envelope?_event header payload, .inl (by simp [Laws.IL.event?_event, Laws.IL.catch?_catch role])⟩)
            (by simp [known, Laws.IL.event?_event, Laws.IL.catch?_catch role]) role (staged rfl)
        | «throw» thrown =>
          exact .atThrow (Laws.IL.element?_event known) (by rw [known, Option.bind_some, Laws.IL.event?_event]; rfl)
            role (staged rfl)
        | linkCatch name => exact .atLink ⟨_, known, Laws.IL.header_event _ _⟩ ⟨name, .inl role⟩ (staged rfl)
        | linkThrow name => exact .atLink ⟨_, known, Laws.IL.header_event _ _⟩ ⟨name, .inr role⟩ (staged rfl)

/-- The reservations a begin acts on (`Step.beginActs`): a Multi-Instance instance's release names its reservation. -/
theorem beginActs_eq (request : BeginRequest) :
    beginActs request = if request.continuation.body?.isSome then request.reserved.toList else [] := by
  unfold beginActs
  rfl

/-- The begin by a token of a catch Event that enters no frame opens its item (`Hooks.openCatch`), then runs its behaviour
(`Hooks.behaveCatch`). -/
theorem begin_catch {hooks : Hooks} {ctx : Ctx} {element : ElementId} {scope : ScopeOccurrenceId} {flow : FlowId} {header : Header}
    {payload : EventPayload} {subscription : Subscription} {sourceType : String} {state next : State} {occurrence : Occurrence}
    (found : ctx.program.element? element = some (.event header payload)) (role : payload.role = .catch subscription)
    (unframed : ∀ t, hooks.enterEvent ctx header payload occurrence t = .ok t)
    (silent : ∀ t, hooks.listen ctx occurrence none [] t = .ok (t, .silent))
    (typed : ctx.program.sourceType? element = some sourceType) (stands : state.stands scope = true)
    (begun : state.beginOccurrence { element, scope, incoming := some flow } .element sourceType = (next, occurrence)) (same : occurrence.element = element) :
    begin hooks ctx { element, scope, incoming := some flow } state =
      deferred ctx.program next ((hooks.openCatch ctx subscription occurrence next).bind (hooks.behaveCatch ctx occurrence)) := by
  have counts : roleOf ctx.program { element, scope, incoming := some flow } = .element := by simp [roleOf, found, Laws.IL.envelope?_event]
  unfold begin
  simp only [typed, requireScope_of stands, counts, begun, bind, Except.bind]
  simp only [dispatch, runStages, entryOf, same, found, bodyLoop?, Laws.IL.envelope?_event, Option.bind_none, ite_self, eventEntry, role, unframed, ite_self, bind, Except.bind, List.isEmpty_nil, ite_true]
  cases hooks.openCatch ctx subscription occurrence next with
  | error e => rfl
  | ok entered =>
    cases subscription.trigger.timer?.isSome <;>
      simp [afterEntry, openStage, silent, unframed, bind, Except.bind, pure, Except.pure]

end Kernel.Laws.Step
