module

public import Kernel.Proofs.Cancellation.Registered
public import Kernel.Proofs.Step
public import Kernel.Proofs.Concurrency.Paired
public import Kernel.Proofs.Concurrency.EqualBirth

/-! # Spike: a field of K5b's `Step` derived once, through the frame records every hook already fills

Task G's calibration of the redesign: the seat of an item a micro-step leaves queued, its queued signal or token, is the
one it was queued with (`SeatsFrom`). It is the fact `Step.covered` and `Step.inside` read of every item a unit leaves,
and it holds of every unit kind through the records `QueuedFrom` uses (`Kernel.Proofs.Frame`, DC21): no feature, kind
or shape is named. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Proofs.Frame
open Kernel.Laws.State (WellFormed QueuesKept)

section Seats

variable (b : State) (program : Program)

/-- Every queued signal and token `b` holds is, where `s` still holds its key, the same entry. -/
def SeatsFrom (s : State) : Prop :=
  (∀ (unit : UnitKey) (signal signal' : Signal), b.queuedSignals[unit]? = some signal → s.queuedSignals[unit]? = some signal' → signal' = signal) ∧
    ∀ (unit : UnitKey) (token token' : Token), b.queuedTokens[unit]? = some token → s.queuedTokens[unit]? = some token' → token' = token

variable {b} in
theorem SeatsFrom.kept {s t : State} (held : SeatsFrom b s) (kept : QueuesKept s t) : SeatsFrom b t :=
  ⟨fun unit _ _ was now => held.1 unit _ _ was (kept.queuedSignals unit _ now),
    fun unit _ _ was now => held.2 unit _ _ was (kept.queuedTokens unit _ now)⟩

theorem SeatsFrom.refl (s : State) : SeatsFrom s s :=
  ⟨fun _ _ _ was now => Option.some.inj (now.symm.trans was), fun _ _ _ was now => Option.some.inj (now.symm.trans was)⟩

/-- What `SeatsFrom` reads: the keyed queues. -/
def seatReads : List Clause := [.queuedTokens, .queuedSignals]

theorem seatsFrom_transfers : Transfers seatReads (SeatsFrom b) :=
  fun _ _ agree held =>
    have signals := agree .queuedSignals (by decide +kernel)
    have tokens := agree .queuedTokens (by decide +kernel)
    ⟨fun unit _ _ was now => held.1 unit _ _ was (by rw [← signals]; exact now),
      fun unit _ _ was now => held.2 unit _ _ was (by rw [← tokens]; exact now)⟩

/-- Only a reservation and the removals are stated as writing a queue, and each only keeps or drops entries. -/
theorem seatsFrom_frame : FrameAlongside program (SeatsFrom b) :=
  .derive seatReads (seatsFrom_transfers b)
    (reserve := .given fun s element scope _ _ _ _ held => held.kept (Laws.State.reserve_reserves s element scope).queues)
    (leaveScope := .given fun le _ _ formed present _ held => held.kept (Laws.State.leaveScope_left formed present).queues)
    (clearInside := .given fun le _ _ keep formed present _ held => held.kept (Laws.State.clearInside_cleared formed present keep).queues)
    (removeVariable := .given fun s target name _ held => held.kept (Laws.State.removeVariable_same s target name).queues)

theorem seatsFrom_body : BodyAlongside program (SeatsFrom b) :=
  { seatsFrom_frame b program with
    dequeue := fun _ _ _ _ held => held
    unqueue := fun _ _ _ held => ⟨fun unit _ _ was now => held.1 unit _ _ was (by
        rw [Std.ExtTreeMap.getElem?_erase] at now
        split at now
        · cases now
        · exact now), held.2⟩
    untoken := fun s unit _ _ held => by
      rw [Laws.State.takeToken_eq]
      exact ⟨held.1, fun key _ _ was now => held.2 key _ _ was (by
        rw [Std.ExtTreeMap.getElem?_erase] at now
        split at now
        · cases now
        · exact now)⟩
    begin := fun s request role sourceType formed _ _ _ _ held =>
      held.kept (Laws.State.beginOccurrence_begins (state := s) request (fun _ => formed.distinct.occurrencesKeyed) role sourceType).queues
    cancel := fun le s id formed held =>
      (seatsFrom_frame b program).cancelOccurrence le (fun t id _ _ kept => by rw [Laws.State.withoutRecord_eq]; exact kept)
        (fun _ _ _ kept => kept) formed held }

theorem seatsFrom_occurs : OccursAlongside program (SeatsFrom b) where
  reserve s element scope role continuation _ _ _ _ held :=
    held.kept (Laws.State.reserve_reserves s element scope role continuation).queues
  occur _ _ _ _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held
  compensate _ _ _ _ _ _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held
  throwCompensate _ _ _ _ _ _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held
  raise _ _ _ _ _ held := by rw [Laws.State.signal_eq]; exact held
  enterCalled _ _ _ _ _ formed _ _ _ _ _ held := by
    rw [Laws.State.enterCalled_eq _ _ _ _ _]; exact held

theorem seatsFrom_stores : StoresAlongside program (SeatsFrom b) :=
  { seatsFrom_frame b program with storeRuns := fun _ _ _ _ _ held _ _ => held }

theorem seatsFrom_alongside : Alongside program (SeatsFrom b) :=
  { seatsFrom_frame b program with
    instanceBegin := fun _ _ _ _ _ held => by rw [Laws.State.signal_eq]; exact held
    defer := fun _ _ _ _ _ held => by rw [Laws.State.deferBegins_eq]; exact held
    leaveInstance := fun le _ _ _ formed _ _ present held => held.kept (Laws.State.leaveScope_left formed present).queues
    runs := fun _ _ _ _ _ held => held }

/-- The completion pipeline keeps `WellFormed` and the seats of `b` beside it. -/
theorem seatsFrom_pipelinePhases (pipeline : Laws.Step.PipelinePhases WellFormed) :
    Laws.Step.PipelinePhases fun program s => WellFormed program s ∧ SeatsFrom b s where
  startReserved _ s occurrence sourceType holds member unnamed := by
    refine ⟨pipeline.startReserved _ _ occurrence sourceType holds.1 member unnamed, ?_⟩
    have started : SeatsFrom b (s.startReserved occurrence sourceType).1 := by
      cases begun : occurrence.begun
      · exact holds.2.kept (Laws.State.startReserved_starts s sourceType begun).queues
      · rw [Laws.State.startReserved_begun s sourceType begun]
        exact holds.2
    rw [Laws.State.closeOwnItems_def]
    exact started
  removeOccurrence _ le s occurrence holds member free :=
    have removed := pipeline.removeOccurrence _ le _ occurrence holds.1 member free
    ⟨⟨removed.1, (seatsFrom_frame b _).removeOccurrence le
      (fun t id _ _ kept => by rw [Laws.State.withoutRecord_eq]; exact kept) holds.1 holds.2⟩, removed.2⟩
  recordEnd _ _ key terminal holds := ⟨pipeline.recordEnd _ _ key terminal holds.1, by
    rw [Laws.State.recordEnd_eq]
    exact holds.2⟩

/-- **Every registered hook keeps the seats of `b`**, from the features' records of `WellFormed` alone: no hook, kind or
shape owes anything for it. -/
theorem seatsFrom_contract : Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites
    fun program s => WellFormed program s ∧ SeatsFrom b s :=
  have ops := Proofs.Cancellation.registeredOps_alongside Proofs.Step.registeredOps_wellFormed (seatsFrom_alongside b)
    (seatsFrom_stores b) (seatsFrom_occurs b)
  Proofs.Step.registered_contract_of ops.toFeatureOps (Proofs.Step.multiInstanceKeeps_of ops.multiInstance)
    (Proofs.Step.compensationKeeps_of ops.compensation ops.runs) Proofs.State.stateFacts

end Seats

section Inside


theorem within_head {t : State} {x y : ScopeOccurrenceId} (within : Laws.State.Within t x y) : x = y ∨ x ∈ Laws.State.scopeIds t := by
  cases within with
  | refl => exact .inl rfl
  | parent child _ _ member _ _ => exact .inr (List.mem_map_of_mem member)

/-- **What lay within a scope occurrence still does**, wherever it stands after any step that keeps `WellFormed`: a
parent is read off the key (`ScopeOccurrence.parent`), and every standing scope occurrence's parents stand (`Rooted`).
It is the fact `Step.inside` reads of every item a unit leaves, for every unit kind at once. -/
theorem within_standing {program : Program} {s t : State} (formed : WellFormed program t) {a b : ScopeOccurrenceId}
    (within : Laws.State.Within s a b) (stands : a ∈ Laws.State.scopeIds t) : Laws.State.Within t a b := by
  induction within with
  | refl => exact .refl _
  | parent child parent outer _ link _ ih =>
    obtain ⟨child', member', named⟩ := List.mem_map.mp stands
    have link' : child'.parent = some parent := by
      simp only [ScopeOccurrence.parent, named]
      exact link
    have up : parent ∈ Laws.State.scopeIds t := by
      have rooted := formed.rooted.2.2 child' member'
      generalize hx : child'.id = x at rooted
      generalize hr : State.root = r at rooted
      cases rooted with
      | refl =>
        have := (formed.rooted.2.1 child' member').mpr (hx.trans hr.symm)
        rw [this] at link'
        cases link'
      | parent other parent' _ member'' link'' rest =>
        cases Laws.State.scope_unique formed.distinct member'' member' hx.symm
        rw [link'] at link''
        cases link''
        subst hr
        rcases within_head rest with same | inside
        · exact same ▸ formed.rooted.1
        · exact inside
    exact named ▸ Laws.State.Within.parent child' parent outer member' link' (ih up)

end Inside

section Covered

open Kernel.Proofs.Concurrency.Paired (Item Active)

/-- What a queued item's work starts from: the entry it was queued with. -/
inductive QueueSeat where
  | signal (signal : Signal)
  | token (token : Token)

/-- The seat a queued item holds in `s`. -/
def queueSeatOf (s : State) : Item → Option QueueSeat
  | .signal key => s.queuedSignals[key]?.map .signal
  | .token key => s.queuedTokens[key]?.map .token
  | .idle _ => none
  | .parked _ => none

/-- **A cover read off the seat alone**: an account covers a queued item where it bounds the work its seat starts,
whatever else the state holds. `bound` is static, so no unit kind owes that it reads the seat only. -/
def SeatCover (bound : QueueSeat → Laws.Flow.Account → Prop) (s : State) (account : Laws.Flow.Account) (y : Item) : Prop :=
  ∃ seat, queueSeatOf s y = some seat ∧ bound seat account

/-- **`Step.covered` for every queued item and every unit kind**, from the seats every registered hook keeps
(`seatsFrom_contract`): an item live before and after the unit keeps its seat, so its cover. -/
theorem seat_covered {bound : QueueSeat → Laws.Flow.Account → Prop} {s after : State} (kept : SeatsFrom s after) {y : Item}
    (live : Active after y) {account : Laws.Flow.Account} (covered : SeatCover bound s account y) : SeatCover bound after account y := by
  obtain ⟨seat, seated, bounds⟩ := covered
  refine ⟨seat, ?_, bounds⟩
  cases y with
  | signal key =>
    obtain ⟨signal', now⟩ := live
    obtain ⟨signal, was, rfl⟩ := Option.map_eq_some_iff.mp seated
    simp only [queueSeatOf, now, kept.1 key signal signal' was now, Option.map_some]
  | token key =>
    obtain ⟨token', now⟩ := live
    obtain ⟨token, was, rfl⟩ := Option.map_eq_some_iff.mp seated
    simp only [queueSeatOf, now, kept.2 key token token' was now, Option.map_some]
  | idle _ => cases seated
  | parked _ => cases seated

end Covered

section Lies

open Kernel.Proofs.Concurrency.Paired (Item Active)

/-- **What `lies` owes of one unit kind, a Signal catch's firing**: every item live after it was live before, or is the
one token it queues, whose seat the walk of any unit that completes the catch enters next. Only the queued token is the
kind's own fact (`fire_lives`); the step of the walk is one per queuing mechanism (`fire_descends`). -/
theorem fire_lies {ctx : Ctx} (unmarked : Laws.State.Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx) {w batch : UnitKey} (absorbs : Absorbs ctx w)
    {item : OpenItem} {occurrence : Occurrence} {firing : SignalFiring} {header : Header} {payload : EventPayload} {subscription : Subscription}
    {out : FlowId} (plain : PlainFire ctx item occurrence firing header payload subscription out) {type_ : String}
    (typed : ctx.program.sourceType? item.element = some type_) {s t : State} (at_ : Settled ctx.program s) (waiting : Waiting item occurrence s)
    (queued : s.queuedSignals[w]? = some (.fire item.id (.signal firing)))
    (ran : unitRun Registry.hooks ctx (.signal w (.fire item.id (.signal firing)) batch) s = .ok t)
    (grows : ∀ u, s.transitions.contains u = true → t.transitions.contains u = true) {target : Element}
    (targets : Laws.Flow.Targets ctx.program out target) {unit : Laws.Flow.WorkUnit} {chain : List ElementId}
    (walked : Laws.Flow.Walked ctx.program unit (.completes (.event header payload)) chain) :
    ∀ y, Active t y → Active s y ∨ (y = .token (w.tokenUnit 0) ∧ t.queuedTokens[w.tokenUnit 0]? = some (.flow out occurrence.scope) ∧
      ∃ chain', Laws.Flow.Walked ctx.program unit (.enters target) chain') := by
  obtain ⟨_, token, lives⟩ := fire_lives unmarked unoffered absorbs plain typed at_ waiting queued ran grows
  intro y active
  rcases lives y active with was | named
  · exact .inl was
  · exact .inr ⟨named, token, fire_descends plain targets walked⟩

end Lies

end Kernel.Proofs.Concurrency.Equal
