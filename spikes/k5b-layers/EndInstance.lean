module

public import Kernel.Proofs.Concurrency.EqualTerminate
public import Kernel.Proofs.Concurrency.EqualFire
public import Kernel.Proofs.Concurrency.EqualComposed
import all Kernel.Step
import all Kernel.Step.Stale
import all Kernel.State
import all Kernel.State.Removal

/-! Scratch (K5b layers, task 2): calibration of one unbuilt unit kind, the `endInstance` signal a root Terminate End
queues beside its completion under `AbnormalScopeEnd.withoutOutflow` (`Feature.Propagation.arriveThrow`). `absorb` takes
only a sole completion, so this signal runs as a unit of its own and is the one that changes the status. Its run: the
whole instance cleared, the status and failure written, then the micro-step's end with the cancelled occurrences told. -/

namespace K5bLayers.EndInstance

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal

/-- The state the unit enters: its signal taken, its issuer set. -/
def entered (w : UnitKey) (s : State) : State := { s with queuedSignals := s.queuedSignals.erase w, issuing := w, issueNext := 0 }

/-- What the unit leaves. -/
def ended (ctx : Ctx) (w : UnitKey) (status : InstanceStatus) (failure : Option InstanceFailure) (s : State) : State :=
  { batchEnded w (.signal (signalName (.endInstance status failure))) none State.root
      (endInstance ctx.positionLe status failure (entered w s)) with reporting := [] }

/-- **The unit is its stages**: clear everything, write the status, end the micro-step. -/
theorem unitRun_endInstance {ctx : Ctx} {s : State} (at_ : Resting ctx.program s) (unmarked : Laws.State.Unmarked ctx.program)
    (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx) {w : UnitKey} (unseeded : w ≠ .ofRoot .seed)
    (fresh : s.transitions.contains w = false) {status : InstanceStatus} {failure : Option InstanceFailure} {batch : UnitKey} :
    unitRun Registry.hooks ctx (.signal w (.endInstance status failure) batch) s = .ok (ended ctx w status failure s) := by
  have run := at_.running
  simp only [runningOf, Prod.mk.injEq] at run
  obtain ⟨_, _, _, signals, _, unwritten, _⟩ := run
  have seed : (w == UnitKey.ofRoot .seed) = false := by simpa using unseeded
  have kept : ∀ t : State, (endInstance ctx.positionLe status failure t).batchSignals = t.batchSignals ∧
      (endInstance ctx.positionLe status failure t).writes = t.writes := fun t => by
    obtain ⟨draft, made⟩ := Laws.State.clearInside_eq (le := ctx.positionLe) t State.root []
    unfold endInstance
    rw [made]
    exact ⟨rfl, rfl⟩
  have body : ∀ t, dispatchSignal Registry.hooks ctx (.endInstance status failure) t = .ok (endInstance ctx.positionLe status failure t) := by
    intro t
    unfold dispatchSignal
    rw [Laws.Step.perform_run (by simp [stale, signalWork]) (by simp [gone, signalWork])]
    rfl
  have absorbed : ∀ (t : State) (n : Nat), t.batchSignals = [] → n = 0 → absorb Registry.hooks ctx n (endInstance ctx.positionLe status failure t) =
      .ok (endInstance ctx.positionLe status failure t) := by
    intro t n none_ zero
    unfold absorb
    rw [(kept t).1, none_, zero]
    rfl
  have concluded : ∀ t : State, t.batchSignals = [] → t.writes = [] →
      conclude Registry.hooks ctx w (.signal (signalName (.endInstance status failure))) none State.root (endInstance ctx.positionLe status failure t) =
        .ok (batchEnded w (.signal (signalName (.endInstance status failure))) none State.root (endInstance ctx.positionLe status failure t)) :=
    fun t none_ unwritten' => conclude_cancelled unoffered silent ((kept t).2.trans unwritten') ((kept t).1.trans none_)
  unfold unitRun runEnabled microStep
  simp (disch := simp [signals, unwritten]) only [fresh, seed, Bool.or_self, Bool.false_eq_true, ite_false, bind, Except.bind, pure,
    Except.pure, Laws.Step.deferred_unmarked unmarked, body, absorbed, concluded, Except.mapError, Except.map]
  rfl

/-! ## It is local -/

/-- The unit as stages: enter, clear the whole instance, write the status, end the micro-step, drop the report. -/
def endRun (ctx : Ctx) (w : UnitKey) (status : InstanceStatus) (failure : Option InstanceFailure) : State → Except Failure (State × Unit) :=
  andThen (fun s => .ok (entered w s, ())) fun _ =>
  andThen (fun s => .ok (s.clearInside ctx.positionLe State.root [], ())) fun _ =>
  andThen (fun s => .ok ({ s with status, failure }, ())) fun _ =>
  andThen (fun s => .ok (batchEnded w (.signal (signalName (.endInstance status failure))) none State.root s, ())) fun _ =>
  fun s => .ok ({ s with reporting := [] }, ())

/-- What it reads: its own cells, what the whole instance holds, and the status it ends. -/
inductive EndReads (w : UnitKey) (s : State) : Cell → Prop where
  | own {c} : Owns w c → EndReads w s c
  | cleared {c} : Cleared State.root s c → ¬ c.Scan → EndReads w s c
  | above {x} : Above State.root x → EndReads w s (.scope x)
  | instanceId : EndReads w s .instanceId
  | ended {c} : c = .status ∨ c = .failure → EndReads w s c

/-- What it writes: its own cells, what the whole instance holds, the status and the failure. -/
def EndWrites (w : UnitKey) (s : State) (c : Cell) : Prop := Owns w c ∨ Cleared State.root s c ∨ c = .status ∨ c = .failure

theorem end_covers {w : UnitKey} {s : State} (c : Cell) (writes : EndWrites w s c) (keyed : ¬ c.Scan) : EndReads w s c := by
  rcases writes with owned | cleared | ended
  · exact .own owned
  · exact .cleared cleared keyed
  · exact .ended ended

/-- Entering touches only its own signal and the micro-step's parts. -/
theorem entered_local {program : Program} {w : UnitKey} {s : State} :
    LocalAt (Resting program) (fun s => .ok (entered w s, ())) ⟨EndReads w s, EndWrites w s⟩ s := by
  refine LocalAt.step (w := fun s => (entered w s, ())) end_covers fun s' _ agree => ⟨rfl, fun c => ?_⟩
  have run := agree _ (.own .running)
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  dsimp only
  cases c
  case running => exact .inl ⟨.inl .running, fun _ => by simp [Cell.Agree, runningOf, entered, r3, r4, r5, r6, r7]⟩
  case signal k =>
    by_cases same : w = k
    · subst same; exact .inl ⟨.inl .taking, fun _ => by simp [Cell.Agree, entered]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, entered, Std.ExtTreeMap.getElem?_erase, same]
  all_goals exact .inr ⟨by simp [Cell.Agree, entered], by simp [Cell.Agree, entered]⟩

/-- What clearing the entered state reaches is its own, or stood before it entered. -/
theorem entered_clears {w : UnitKey} {s : State} {c : Cell} (clears : Clears State.root (entered w s) c) : Owns w c ∨ Cleared State.root s c := by
  cases clears with
  | running => exact .inl .running
  | idled => exact .inl .idled
  | reported => exact .inl .reported
  | run inside found => exact .inr ⟨nofun, nofun, .run inside found⟩
  | retained inside found => exact .inr ⟨nofun, nofun, .retained inside found⟩
  | scope inside found => exact .inr ⟨nofun, nofun, .scope inside found⟩
  | scopeOrdinal inside found => exact .inr ⟨nofun, nofun, .scopeOrdinal inside found⟩
  | occurrenceOrdinal inside found => exact .inr ⟨nofun, nofun, .occurrenceOrdinal inside found⟩
  | binding name inside found => exact .inr ⟨nofun, nofun, .binding name inside found⟩
  | bound inside found => exact .inr ⟨nofun, nofun, .bound inside found⟩
  | calls inside found => exact .inr ⟨nofun, nofun, .calls inside found⟩
  | owners inside found named => exact .inr ⟨nofun, nofun, .owners inside found named⟩
  | left inside found named => exact .inr ⟨nofun, nofun, .left inside found named⟩
  | body inside found => exact .inr ⟨nofun, nofun, .body inside found⟩
  | record inside found => exact .inr ⟨nofun, nofun, .record inside found⟩
  | itemOrdinal inside found => exact .inr ⟨nofun, nofun, .itemOrdinal inside found⟩
  | ref inside found =>
    rw [show Laws.State.key (entered w s) _ = Laws.State.key s _ from Laws.State.key_congr (Laws.State.instanceOf_congr (s := s) (t := entered w s) rfl rfl _)]
    exact .inr ⟨nofun, nofun, .ref inside found⟩
  | item inside found => exact .inr ⟨nofun, nofun, .item inside found⟩
  | itemsWhere inside found hit => exact .inr ⟨nofun, nofun, .itemsWhere inside found hit⟩
  | attached inside found named => exact .inr ⟨nofun, nofun, .attached inside found named⟩
  | token inside found => exact .inr ⟨nofun, nofun, .token inside found⟩
  | parked inside found => exact .inr ⟨nofun, nofun, .parked inside found⟩
  | held inside found => exact .inr ⟨nofun, nofun, .held inside found⟩
  | heldWhere inside found hit => exact .inr ⟨nofun, nofun, .heldWhere inside found hit⟩
  | interrupted inside found => exact .inr ⟨nofun, nofun, .interrupted inside found⟩
  | endRaised inside found => exact .inr ⟨nofun, nofun, .endRaised inside found⟩
  | holder member inside => exact .inr ⟨nofun, nofun, .holder member inside⟩

/-- Entering leaves what a clearing of the whole instance runs in. -/
theorem entered_clearable {program : Program} {w : UnitKey} {s s' : State} (formed : Laws.State.WellFormed program s') (same : SameInside State.root s s') :
    Clearable State.root (entered w s) (entered w s') where
  ready := ⟨formed.rangeKeyed.scopes, formed.rangeKeyed.occurrences, formed.rangeKeyed.occurrenceScopes, formed.rangeKeyed.items,
    formed.rangeKeyed.itemScopes, formed.rangeKeyed.held⟩
  tokens := formed.tokensIn
  records := formed.retainedIn
  holders := formed.holders
  standing := (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp (scopeMap_of_ids formed.distinct formed.rooted.1) : s'.scopeMap[State.root]?.isSome = true)
  same := ⟨same.scopes, same.records, same.items, same.tokens, same.parked, same.held, same.runs, same.retained, same.bodies⟩

/-- Writing the status and the failure touches nothing else. -/
theorem ended_local {Holds : State → Prop} {w : UnitKey} {s0 s : State} {status : InstanceStatus} {failure : Option InstanceFailure} :
    LocalAt Holds (fun s => .ok (({ s with status, failure } : State), ())) ⟨EndReads w s0, EndWrites w s0⟩ s :=
  LocalAt.step (w := fun s : State => (({ s with status, failure } : State), ())) end_covers fun _ _ _ => ⟨rfl, fun c => by
    cases c
    case status => exact .inl ⟨.inr (.inr (.inl rfl)), fun _ => rfl⟩
    case failure => exact .inl ⟨.inr (.inr (.inr rfl)), fun _ => rfl⟩
    all_goals exact .inr ⟨rfl, rfl⟩⟩

theorem cleared_issuing (le : Issue → Issue → Bool) (t : State) : (t.clearInside le State.root []).issuing = t.issuing := by
  obtain ⟨draft, made⟩ := Laws.State.clearInside_eq (le := le) t State.root []
  rw [made]

/-- **The `endInstance` unit is local**, at what it owns and what the whole instance holds, writing the status. -/
theorem endInstance_local {ctx : Ctx} (unmarked : Laws.State.Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx)
    {w : UnitKey} (unseeded : w ≠ .ofRoot .seed) {s : State} (at_ : Resting ctx.program s) (fresh : s.transitions.contains w = false)
    {status : InstanceStatus} {failure : Option InstanceFailure} {batch : UnitKey} :
    LocalAt (fun t => Resting ctx.program t ∧ SameInside State.root s t) (lift (unitRun Registry.hooks ctx (.signal w (.endInstance status failure) batch)))
      ⟨EndReads w s, EndWrites w s⟩ s := by
  have whole : Resting ctx.program s ∧ SameInside State.root s s := ⟨at_, .refl _ _⟩
  refine LocalAt.congr (f := endRun ctx w status failure) ?_ whole fun s' at' agree => ?_
  · unfold endRun
    refine LocalAt.next (Then := fun t => Clearable State.root (entered w s) t ∧ t.issuing = w) end_covers
      ((entered_local (program := ctx.program)).weaken fun _ both => both.1) whole
      (fun e _ ran => ?_) fun s' e _ at' _ ran => by cases ok_state ran; exact ⟨entered_clearable at'.1.formed at'.2, rfl⟩
    cases ok_state ran
    have clearable := entered_clearable (w := w) at_.formed (.refl State.root s)
    refine LocalAt.next (Then := fun t => t.issuing = w) end_covers
      (((clear_local clearable).weaken fun _ both => both.1).widen (fun c reads => ?_) (fun c written => ?_)
        fun c written keyed => .inr (end_covers c written keyed)) ⟨clearable, rfl⟩
      (fun a _ ran => ?_) fun s' a _ at' _ ran => by cases ok_state ran; exact (cleared_issuing _ _).trans at'.2
    · cases reads with
      | cleared written keyed => exact (entered_clears written).elim (fun owned => .own owned) fun cleared => .cleared cleared keyed
      | above above => exact .above above
      | instanceId => exact .instanceId
    · exact (entered_clears written).elim .inl fun cleared => .inr (.inl cleared)
    · cases ok_state ran
      have issuing : (((entered w s).clearInside ctx.positionLe State.root []) : State).issuing = w := cleared_issuing _ _
      refine LocalAt.next (Then := fun t => t.issuing = w) end_covers ended_local issuing (fun b _ ran => ?_) fun s' b _ at' _ ran => by
        cases ok_state ran; exact at'
      cases ok_state ran
      exact LocalAt.next (Then := fun _ => True) end_covers
        ((batchEnded_at (Holds := fun s => s.issuing = w) (by exact issuing) (by exact issuing)).widen (G := ⟨EndReads w s, EndWrites w s⟩) (fun c owned => .own owned) (fun c owned => .inl owned)
          fun c written keyed => .inr (end_covers c written keyed)) (by exact issuing)
        (fun _ _ _ => reported_local.widen (fun _ h => h.elim) (fun _ h => h.elim) fun c written keyed => .inr (end_covers c written keyed))
        fun _ _ _ _ _ _ => trivial
  · have ran := agree _ (.own .transition)
    simp only [Cell.Agree] at ran
    have fresh' : s'.transitions.contains w = false := by
      rw [← fresh, Std.ExtTreeMap.contains_eq_isSome_getElem?, Std.ExtTreeMap.contains_eq_isSome_getElem?, ran]
    unfold lift
    rw [unitRun_endInstance at'.1 unmarked unoffered silent unseeded fresh']
    rfl

/-! ## What its effect tells

The unit's effect is the Terminate End's own at the root (`terminateEffect State.root d entry s`): it removes everything
that stands below the root, which holds no element. So its soundness against the Terminate's account is
`terminate_sound` at the root, and what it owes the composition's `Owing.ends` is the removal of every standing place. -/

theorem standing_within {program : Program} {s : State} (formed : Laws.State.WellFormed program s) {x : ScopeOccurrenceId} (stands : x ∈ s.scopeMap) :
    Laws.State.Within s x State.root :=
  within_of_above formed stands (scopeMap_of_ids formed.distinct formed.rooted.1) above_root

theorem end_removes {program : Program} {s : State} (formed : Laws.State.WellFormed program s) {entry : ScopeOccurrence} (rootless : entry.element = none)
    (d : ElementId) : ∃ removed, (terminateEffect State.root d entry s).removes removed ∧ ∀ place : Bridge.Place, place.scope ∈ s.scopeMap → removed place :=
  ⟨_, rfl, fun _ stands => ⟨standing_within formed stands, by rw [rootless]; nofun⟩⟩

theorem end_told {program : Program} {w : UnitKey} {s : State} (formed : Laws.State.WellFormed program s) {entry : ScopeOccurrence}
    (found : s.scopeMap[State.root]? = some entry) (rootless : entry.element = none) {header : Header}
    (anchors : Removal.Anchors program (terminated header) entry) (d : ElementId) :
    Told program w s (terminateEffect State.root d entry s) ⟨EndReads w s, EndWrites w s⟩ := by
  have reaches := terminate_reaches (d := d) formed found anchors
  have stands : State.root ∈ s.scopeMap := scopeMap_of_ids formed.distinct formed.rooted.1
  obtain ⟨removed, removes, all⟩ := end_removes formed rootless d
  refine ⟨fun c writes => ?_, fun c reads => ?_⟩
  · rcases writes with owned | ⟨idled, reported, clears⟩ | ended
    · exact .own owned
    · exact .removed reaches idled reported clears
    · exact .ended (place := ⟨State.root, d⟩) removes all rfl stands ended
  · cases reads with
    | own owned => exact .own owned
    | cleared cleared keyed => exact .removing reaches keyed cleared.1 cleared.2.1 cleared.2.2
    | above above => exact .placed (place := ⟨State.root, d⟩) rfl stands (.scope above)
    | instanceId => exact .placed (place := ⟨State.root, d⟩) rfl stands .instanceId
    | ended ended => exact .ended (place := ⟨State.root, d⟩) removes all rfl stands ended

/-- Sound against the Terminate End's account: the Terminate's own, at the root. -/
theorem end_sound {program : Program} {unit : Laws.Flow.WorkUnit} {header : Header} {payload : EventPayload}
    (role : payload.role = .throw .terminate) {chain : List ElementId}
    (walked : Laws.Flow.Walked program unit (.enters (.event header payload)) chain) {s : State} (formed : Laws.State.WellFormed program s)
    (d : ElementId) {entry : ScopeOccurrence} (found : s.scopeMap[State.root]? = some entry) (anchors : Removal.Anchors program (terminated header) entry) :
    Bridge.Sound program (Removal.RunRemoves program s) (unit.account program) (terminateEffect State.root d entry s) :=
  terminate_sound role walked formed d found anchors

/-! ## What it leaves -/

theorem endRun_indexes {ctx : Ctx} {w : UnitKey} {status : InstanceStatus} {failure : Option InstanceFailure} {s : State}
    (at_ : Resting ctx.program s) : Compact (ended ctx w status failure s) ∧ VarsBound (ended ctx w status failure s) ∧
      runningOf (ended ctx w status failure s) = (.ofRoot .seed, 0, [], [], [], [], {}) := by
  have entered_ : Compact (entered w s) := at_.compact.congr rfl rfl rfl rfl rfl
  have compactA : Compact (endInstance ctx.positionLe status failure (entered w s)) := by
    unfold endInstance
    exact (clearInside_compact (le := ctx.positionLe) entered_ State.root []).congr (t := { (entered w s).clearInside ctx.positionLe State.root [] with status, failure })
      rfl rfl rfl rfl rfl
  have boundA : VarsBound (endInstance ctx.positionLe status failure (entered w s)) := by
    unfold endInstance
    exact clearInside_bound (le := ctx.positionLe) (s := entered w s) at_.bound at_.formed.distinct.scopesKeyed State.root []
  refine ⟨?_, ?_, ?_⟩
  · exact (((queueBatch_compact (journalDraft_compact compactA w _ none State.root) w fun _ => none).congr rfl rfl rfl rfl rfl :
      Compact (batchEnded w (.signal (signalName (.endInstance status failure))) none State.root _)).congr rfl rfl rfl rfl rfl)
  · exact ((boundA.frame (by simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq]) (by simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq]) :
      VarsBound (batchEnded w (.signal (signalName (.endInstance status failure))) none State.root _)).frame rfl rfl)
  · simp [ended, runningOf, batchEnded, queueBatch_grouped_eq, journalDraft_eq]

/-- **What the `endInstance` unit owes**, beside nothing: local at a footprint its effect tells, leaving what it found between
units. -/
theorem endInstance_owed {ctx : Ctx} (unmarked : Laws.State.Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx)
    {w batch : UnitKey} (unseeded : w ≠ .ofRoot .seed) {status : InstanceStatus} {failure : Option InstanceFailure} {s : State}
    (at_ : Settled ctx.program s) (fresh : s.transitions.contains w = false) {entry : ScopeOccurrence}
    (found : s.scopeMap[State.root]? = some entry) (rootless : entry.element = none) {header : Header}
    (anchors : Removal.Anchors ctx.program (terminated header) entry) (d : ElementId) :
    Owed Registry.hooks ctx (.signal w (.endInstance status failure) batch) w s (terminateEffect State.root d entry s) False where
  told := ⟨_, (endInstance_local unmarked unoffered silent unseeded at_.toResting fresh).weaken
      fun _ keeping => ⟨keeping.1, keeping.2 State.root (terminate_reaches at_.formed found anchors)⟩,
    end_told at_.formed found rootless anchors d, .own .taking, False.elim, fun {s' t} at' stands agree ran => by
      obtain ⟨⟨formed, between, quiet⟩, fresh', unseeded'⟩ := signalRun_formed at'.formed at'.between stands ran
      rw [unitRun_endInstance at'.toResting unmarked unoffered silent unseeded' fresh'] at ran
      cases ran
      obtain ⟨compact, bound, running⟩ := endRun_indexes (w := w) (status := status) (failure := failure) at'.toResting
      exact { formed, compact, quiet, running, bound, between }⟩
  fresh ran := ⟨fresh, unseeded⟩
  confined := False.elim

/-! ## What it owes the composition

`Owing` for the `endInstance` unit, with the facts a cover of this kind must supply taken as premises: the one account
that covers it (`cover`), where that account's Terminate End lies (`exposed`, `lies`), that the cover holds wherever the
unit reads the same (`stable`), and that no token stands under the signal's key (`untokened`). -/

theorem end_beside {program : Program} {w : UnitKey} {s : State} (formed : Laws.State.WellFormed program s) {entry : ScopeOccurrence}
    (found : s.scopeMap[State.root]? = some entry) (rootless : entry.element = none) {header : Header}
    (anchors : Removal.Anchors program (terminated header) entry) (d : ElementId) (untokened : s.queuedTokens[w]? = none) :
    Beside program w s (terminateEffect State.root d entry s) ⟨EndReads w s, EndWrites w s⟩ where
  stands _ places := by cases places; exact scopeMap_of_ids formed.distinct formed.rooted.1
  seat _ seated := by rw [untokened] at seated; cases seated
  named _ names := names.elim False.elim False.elim
  seen _ _ _ reads := by
    cases reads with
    | own owned => cases owned
    | cleared _ keyed => exact (keyed trivial).elim
    | ended is => rcases is with h | h <;> cases h
  outside _ places x _ above named _ := by
    cases places
    have root : x = State.root := by
      have none : x.segments <:+ [] := by simpa only [Above, State.root, ScopeOccurrenceId.ofSegments_segments] using above
      exact ScopeOccurrenceId.ext (by rw [List.suffix_nil.mp none, State.root, ScopeOccurrenceId.ofSegments_segments])
    subst root; rw [found] at named; cases named; rw [rootless]; nofun
  rooted _ _ := ⟨⟨State.root, d⟩, rfl, terminate_reaches formed found anchors, above_root⟩

theorem endInstance_owing {ctx : Ctx} {inv : State → Prop} {K : Cover} (unmarked : Laws.State.Unmarked ctx.program)
    (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx) {w batch : UnitKey} (unseeded : w ≠ .ofRoot .seed)
    {status : InstanceStatus} {failure : Option InstanceFailure} {s : State} (at_ : Settled ctx.program s)
    (fresh : s.transitions.contains w = false) {entry : ScopeOccurrence} (found : s.scopeMap[State.root]? = some entry)
    (rootless : entry.element = none) {unit : Laws.Flow.WorkUnit} {header : Header} {payload : EventPayload}
    (role : payload.role = .throw .terminate) {chain : List ElementId}
    (walked : Laws.Flow.Walked ctx.program unit (.enters (.event header payload)) chain)
    (anchors : Removal.Anchors ctx.program (terminated header) entry) (d : ElementId) (untokened : s.queuedTokens[w]? = none)
    (cover : ∀ {account}, K account s (.signal w (.endInstance status failure) batch) w → account = unit.account ctx.program)
    (exposed : (unit.account ctx.program).exposed d) (element : (ctx.program.element? d).isSome = true)
    (lies : Laws.State.PlacedIn ctx.program entry d)
    (stable : ∀ {s'}, inv s' → (∀ c, EndReads w s c → c ≠ .running → c.Agree s s') →
      ∀ account, K account s (.signal w (.endInstance status failure) batch) w → K account s' (.signal w (.endInstance status failure) batch) w) :
    Owing ctx inv K s (.signal w (.endInstance status failure) batch) w (terminateEffect State.root d entry s) ⟨EndReads w s, EndWrites w s⟩ where
  local_ := (endInstance_local unmarked unoffered silent unseeded at_.toResting fresh).weaken
    fun _ keeping => ⟨keeping.1, keeping.2 State.root (terminate_reaches at_.formed found anchors)⟩
  told := end_told at_.formed found rootless anchors d
  seat := .own .taking
  beside := end_beside at_.formed found rootless anchors d untokened
  settles {s' t} at' stands _ ran := by
    obtain ⟨⟨formed, between, quiet⟩, fresh', unseeded'⟩ := signalRun_formed at'.formed at'.between stands ran
    rw [unitRun_endInstance at'.toResting unmarked unoffered silent unseeded' fresh'] at ran
    cases ran
    obtain ⟨compact, bound, running⟩ := endRun_indexes (w := w) (status := status) (failure := failure) at'.toResting
    exact { formed, compact, quiet, running, bound, between }
  unrun := ⟨fresh, unseeded⟩
  confined _ _ _ _ gone := ((gone State.root (terminate_reaches at_.formed found anchors)) above_root).elim
  sound covers := by
    rw [cover covers]; exact end_sound role walked at_.formed d found anchors
  exposes covers := by
    rw [cover covers]
    intro place places
    cases places
    exact ⟨d, exposed, element, entry, by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩,
      at_.formed.distinct.scopesKeyed _ _ found, .inl ⟨rfl, lies⟩⟩
  placed := ⟨⟨State.root, d⟩, rfl⟩
  again inv' agree := ⟨stable inv' agree, fun failed => by
    rw [unitRun_endInstance at_.toResting unmarked unoffered silent unseeded fresh] at failed; cases failed⟩
  ends _ := .inr (end_removes at_.formed rootless d)

/-! ## What it keeps: the composition's fit -/

theorem ended_scopeMap {ctx : Ctx} {w : UnitKey} {status : InstanceStatus} {failure : Option InstanceFailure} (s : State) :
    (ended ctx w status failure s).scopeMap = s.scopeMap.filter fun key _ => !State.below State.root.segments key.segments := by
  obtain ⟨_, made⟩ := Laws.State.clearInside_eq (le := ctx.positionLe) (entered w s) State.root []
  simp only [ended, batchEnded, endInstance, made, queueBatch_grouped_eq, journalDraft_eq]
  rfl

theorem ended_found {ctx : Ctx} {w : UnitKey} {status : InstanceStatus} {failure : Option InstanceFailure} {s : State} {x : ScopeOccurrenceId}
    {entry : ScopeOccurrence} (found : (ended ctx w status failure s).scopeMap[x]? = some entry) : s.scopeMap[x]? = some entry := by
  rw [ended_scopeMap, Std.ExtTreeMap.getElem?_filter'] at found
  exact (Option.filter_eq_some_iff.mp found).1

theorem ended_scopes {ctx : Ctx} {w : UnitKey} {status : InstanceStatus} {failure : Option InstanceFailure} {s : State} {entry : ScopeOccurrence}
    (member : entry ∈ (ended ctx w status failure s).scopes) : entry ∈ s.scopes := by
  rw [scopes_eq] at member ⊢
  obtain ⟨k, found⟩ := mem_scopeList.mp member
  exact mem_scopeList.mpr ⟨k, ended_found found⟩

theorem ended_queued {ctx : Ctx} {w : UnitKey} {status : InstanceStatus} {failure : Option InstanceFailure} {s : State}
    (signals : s.batchSignals = []) : (ended ctx w status failure s).queuedSignals = s.queuedSignals.erase w := by
  obtain ⟨_, made⟩ := Laws.State.clearInside_eq (le := ctx.positionLe) (entered w s) State.root []
  have signals' : (entered w s).batchSignals = [] := signals
  simp only [ended, batchEnded, endInstance, made, queueBatch_grouped_eq, journalDraft_eq, signals', List.zipIdx_nil, List.foldl_nil]
  rfl

theorem endInstance_fits {ctx : Ctx} (unmarked : Laws.State.Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx)
    (silent : Unlistened ctx) {w batch : UnitKey} {status : InstanceStatus} {failure : Option InstanceFailure} {s t : State}
    (fit : Fit ctx.program s) (queued : s.queuedSignals[w]? = some (.endInstance status failure))
    (ran : unitRun Registry.hooks ctx (.signal w (.endInstance status failure) batch) s = .ok t) : Fit ctx.program t := by
  have at_ := fit.settled
  obtain ⟨⟨formed, between, quiet⟩, fresh, unseeded⟩ := signalRun_formed at_.formed at_.between queued ran
  have signals : s.batchSignals = [] := by
    have run := at_.running
    simp only [runningOf, Prod.mk.injEq] at run
    exact run.2.2.2.1
  rw [unitRun_endInstance at_.toResting unmarked unoffered silent unseeded fresh] at ran
  cases ran
  obtain ⟨compact, bound, running⟩ := endRun_indexes (w := w) (status := status) (failure := failure) at_.toResting
  refine ⟨{ formed, compact, quiet, running, bound, between }, fun child member holder held parent => ?_, fun x y one two name found found' called called' => ?_, fun k signal found root k' signal' found' => ?_⟩
  · exact fit.nested child (ended_scopes member) holder (ended_scopes held) parent
  · exact fit.called x y one two name (ended_found found) (ended_found found') called called'
  · -- The run only takes its own signal off the queue, so a root it leaves stood alone before.
    rw [ended_queued signals, Std.ExtTreeMap.getElem?_erase] at found found'
    split at found
    · cases found
    split at found'
    · cases found'
    exact fit.alone k signal found root k' signal' found'

end K5bLayers.EndInstance

#print axioms K5bLayers.EndInstance.unitRun_endInstance
#print axioms K5bLayers.EndInstance.endInstance_local
#print axioms K5bLayers.EndInstance.endInstance_owed
#print axioms K5bLayers.EndInstance.end_sound
#print axioms K5bLayers.EndInstance.end_removes
#print axioms K5bLayers.EndInstance.endInstance_owing
#print axioms K5bLayers.EndInstance.endInstance_fits
