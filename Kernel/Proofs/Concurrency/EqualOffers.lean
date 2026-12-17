module

public import Kernel.Proofs.Concurrency.EqualOffer
import all Kernel.State
import all Kernel.Hooks
import all Kernel.Feature.Subscriptions.Conditions

/-! # Spike: a unit's writes are offered alike from two states

`offerWrites` folds `offerOne` over the writes of one unit. From two states that hold the same asked items, read alike, it
fires the same items under the same signals, whatever other items either state holds. What a contest resolves to reads
more of the state, so it is a premise of its own (`Contests`), which no item that withdraws nothing needs. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Laws.State Kernel.Feature.Subscriptions

variable {asked : ElementId → Bool}

/-- An asked item that sits where an open item of `s` does. -/
def AskedIn (asked : ElementId → Bool) (s : State) (item : OpenItem) : Prop :=
  asked item.element = true ∧ ∃ (k : ItemKey) (was : OpenItem), s.openItems[k]? = some was ∧ Seat was item

/-- The contests of asked items resolve alike from what evaluations make of both states. -/
def Contests (ctx : Ctx) (asked : ElementId → Bool) (s s' : State) : Prop :=
  ∀ t t' earlier fired, Evaluated asked s t → Evaluated asked s' t' → (∀ i ∈ earlier, AskedIn asked s i) →
    (∀ i ∈ fired, AskedIn asked s i) → resolveContests ctx t' earlier fired = resolveContests ctx t earlier fired

/-- **Items whose firing withdraws nothing contest nothing**: a catch, a non-interrupting boundary or start. -/
theorem contests_quiet {ctx : Ctx} {s s' : State} (quiet : ∀ item : OpenItem, AskedIn asked s item → withdrawal ctx item = none) :
    Contests ctx asked s s' := by
  intro t t' earlier fired _ _ early late
  have none_ : ∀ i ∈ earlier ++ fired, withdrawal ctx i = none := fun i inside => by
    rcases List.mem_append.mp inside with h | h
    · exact quiet i (early i h)
    · exact quiet i (late i h)
  have overtakes_ : ∀ (u : State) (sequence : List OpenItem), (∀ i ∈ sequence, withdrawal ctx i = none) → overtakes ctx u sequence = false := by
    intro u sequence all
    unfold overtakes
    refine List.any_eq_false.mpr fun p inside => ?_
    have := all p.1 (List.fst_mem_of_mem_zipIdx inside)
    simp [this]
  exact resolveContests_congr (fun i inside => by simp only [withdrawnBy, none_ i inside]) fun sequence inside => by
    rw [overtakes_ t' _ fun i h => none_ i (inside i h), overtakes_ t _ fun i h => none_ i (inside i h)]

/-! ## One write -/

theorem offerOne_formed {ctx : Ctx} {s t : State} {earlier later : List OpenItem} {write : WriteEvent} (formed : WellFormed ctx.program s)
    (ran : offerOne ctx (s, earlier) write = .ok (t, later)) : WellFormed ctx.program t := by
  have ops := Proofs.Step.subscriptionsOps (program := ctx.program)
  unfold offerOne at ran
  obtain ⟨⟨evaluated, fired⟩, inner, ran⟩ := Laws.Step.bind_ok ran
  obtain ⟨firings, resolved, ran⟩ := Laws.Step.bind_ok ran
  cases ran
  have evaluated := Laws.foldlM_holds (holds := fun pair => (WellFormed ctx.program pair.1 ∧
    ∀ offer ∈ writeCandidates ctx s write, Laws.Subscriptions.Stored pair.1 offer.1) ∧
      ∀ item ∈ pair.2, item.kind.view.conditional.isSome = true ∧ Laws.Subscriptions.Stored pair.1 item) _ ?step _ _
    ⟨⟨formed, fun offer inside => ?candidate⟩, fun _ inside => by cases inside⟩ inner
  · refine Laws.Subscriptions.fireAll_keeps ops _ _ _ evaluated.1.1 fun item inside => ?_
    obtain ⟨source, member, same⟩ := Laws.Subscriptions.resolveContests_keys resolved item inside
    exact (evaluated.2 source member).2.fireable (evaluated.2 source member).1 same
  case step =>
    intro ⟨state, fired⟩ ⟨item, trigger⟩ next inside ⟨⟨kept, stored⟩, found⟩ stepped
    unfold offerStep at stepped
    obtain ⟨⟨evaluated, fires⟩, evaluation, stepped⟩ := Laws.Step.bind_ok stepped
    cases stepped
    have candidate := List.mem_mergeSort.mp inside
    refine ⟨⟨Laws.Subscriptions.evaluateItem_keeps ops kept (stored _ candidate) evaluation,
      fun other member => Laws.Subscriptions.evaluateItem_stored evaluation (stored other member)⟩, fun other member => ?_⟩
    split at member
    · rcases List.mem_append.mp member with old | new
      · exact ⟨(found other old).1, Laws.Subscriptions.evaluateItem_stored evaluation (found other old).2⟩
      · rw [List.mem_singleton.mp new]
        exact ⟨Laws.Subscriptions.evaluateItem_fires (‹fires = true› ▸ evaluation), Laws.Subscriptions.evaluateItem_stored evaluation (stored _ candidate)⟩
    · exact ⟨(found other member).1, Laws.Subscriptions.evaluateItem_stored evaluation (found other member).2⟩
  case candidate =>
    rw [Laws.Subscriptions.offered_eq ctx formed] at inside
    obtain ⟨item, member, made⟩ := List.mem_filterMap.mp inside
    rw [(offer_some made).1]
    exact .of_mem member

/-- What a write's offers find in a state whose other items are recorded. -/
theorem offered_of {ctx : Ctx} {s : State} (formed : WellFormed ctx.program s)
    (recorded : ∀ (k : ItemKey) item, s.openItems[k]? = some item → asked item.element = false → Recorded ctx s item) (write : WriteEvent) :
    Offered ctx asked s ((writeCandidates ctx s write).mergeSort (offerLe ctx s)) := by
  have stored : ∀ p ∈ (writeCandidates ctx s write).mergeSort (offerLe ctx s), s.openItems[p.1.id]? = some p.1 ∧ itemCondition? ctx p.1 = some p.2 := by
    intro p inside
    rw [List.mem_mergeSort, Laws.Subscriptions.offered_eq ctx formed] at inside
    obtain ⟨item, member, made⟩ := List.mem_filterMap.mp inside
    rw [(offer_some made).1]
    exact ⟨(mem_itemList_keyed formed.distinct.items).mp member, (offer_some made).2⟩
  exact ⟨fun p inside held item found => by rw [(stored p inside).1] at found; cases found; exact held,
    fun p inside other => ⟨(stored p inside).1, (stored p inside).2, recorded _ _ (stored p inside).1 other⟩⟩

/-- **One write is offered alike.** -/
theorem offerOne_same {ctx : Ctx} [Std.TransCmp ctx.issuerOrder] (edge : ctx.program.options.conditionalRetrigger = .edge) {b b' s s' t : State}
    (twinned : Twinned ctx asked s s') (contests : Contests ctx asked b b') (base : Evaluated asked b s) (base' : Evaluated asked b' s')
    {earlier later : List OpenItem} (early : ∀ i ∈ earlier, AskedIn asked b i) {write : WriteEvent} (ran : offerOne ctx (s, earlier) write = .ok (t, later)) :
    ∃ t', offerOne ctx (s', earlier) write = .ok (t', later) ∧ Twinned ctx asked t t' ∧ Evaluated asked s t ∧ Evaluated asked s' t' ∧
      (∀ i ∈ later, AskedIn asked b i) ∧
      ∃ more, t.batchSignals = s.batchSignals ++ more ∧ t'.batchSignals = s'.batchSignals ++ more := by
  have formed := offerOne_formed twinned.formed ran
  have whole := ran
  unfold offerOne at ran
  obtain ⟨⟨u, fired⟩, inner, ran⟩ := Laws.Step.bind_ok ran
  obtain ⟨firings, resolved, ran⟩ := Laws.Step.bind_ok ran
  cases ran
  obtain ⟨u', inner', items, made, made', fires⟩ := offerFold_same edge _ _ (offered_of twinned.formed twinned.recorded write)
    (offered_of twinned.formed' twinned.recorded' write) (ordered_asked twinned write) twinned.items (fun p inside held => by
      rw [List.mem_mergeSort, Laws.Subscriptions.offered_eq ctx twinned.formed] at inside
      obtain ⟨item, member, offered⟩ := List.mem_filterMap.mp inside
      obtain ⟨same, conditioned⟩ := offer_some offered
      rw [same] at held ⊢
      exact (twinned.alike _ item ((mem_itemList_keyed twinned.formed.distinct.items).mp member) held).reads _ conditioned) inner
  have late : ∀ i ∈ fired, AskedIn asked b i := fun i inside => by
    rcases fires i inside with h | ⟨p, listed, rfl, h⟩
    · cases h
    · rw [List.mem_mergeSort, Laws.Subscriptions.offered_eq ctx twinned.formed] at listed
      obtain ⟨item, member, offered⟩ := List.mem_filterMap.mp listed
      refine ⟨h, item.id, base.seats item.id _ ?_⟩
      rw [(offer_some offered).1]
      exact (mem_itemList_keyed twinned.formed.distinct.items).mp member
  have resolved' := (contests u u' earlier fired (base.trans made) (base'.trans made') early late).trans resolved
  have fireds : ∀ i ∈ firings, AskedIn asked b i := fun i inside => by
    rcases resolveContests_from resolved i inside with h | h
    · exact early i h
    · exact late i h
  have ran' : offerOne ctx (s', earlier) write = .ok (fireAll (some write) firings u', earlier ++ firings) := by
    unfold offerOne
    simp only [inner', bind, Except.bind, resolved']; rfl
  have end_ := made.trans (fireAll_evaluated (some write) firings u)
  have end' := made'.trans (fireAll_evaluated (asked := asked) (some write) firings u')
  refine ⟨_, ran', twinned.evaluated end_ end' formed (offerOne_formed twinned.formed' ran') (by rw [fireAll_eq, fireAll_eq]; exact items), end_, end',
    fun i inside => (List.mem_append.mp inside).elim (early i) (fireds i), firings.map fun item => .fire item.id (.condition (some write)), ?_, ?_⟩
  · rw [fireAll_eq]
    have : u.batchSignals = s.batchSignals := offerFold_signals inner
    simp only [this]
  · rw [fireAll_eq]
    have : u'.batchSignals = s'.batchSignals := offerFold_signals inner'
    simp only [this]

/-- **A unit's writes are offered alike**: the same asked items fire under the same signals, and every other item of either
state stays. -/
theorem offerWrites_same {ctx : Ctx} [Std.TransCmp ctx.issuerOrder] (edge : ctx.program.options.conditionalRetrigger = .edge) {writes : List WriteEvent}
    {s s' t : State} (twinned : Twinned ctx asked s s') (contests : Contests ctx asked s s') (ran : offerWrites ctx writes s = .ok t) :
    ∃ t', offerWrites ctx writes s' = .ok t' ∧ Twinned ctx asked t t' ∧ Evaluated asked s t ∧ Evaluated asked s' t' ∧
      ∃ more, t.batchSignals = s.batchSignals ++ more ∧ t'.batchSignals = s'.batchSignals ++ more := by
  have fold : ∀ (writes : List WriteEvent) {b b' s s' : State} {earlier : List OpenItem} {last : State × List OpenItem}, Twinned ctx asked s s' →
      Contests ctx asked b b' → Evaluated asked b s → Evaluated asked b' s' → (∀ i ∈ earlier, AskedIn asked b i) → writes.foldlM (offerOne ctx) (s, earlier) = .ok last →
      ∃ t', writes.foldlM (offerOne ctx) (s', earlier) = .ok (t', last.2) ∧ Twinned ctx asked last.1 t' ∧ Evaluated asked s last.1 ∧
        Evaluated asked s' t' ∧ ∃ more, last.1.batchSignals = s.batchSignals ++ more ∧ t'.batchSignals = s'.batchSignals ++ more := by
    intro writes
    induction writes with
    | nil => intro b b' s s' earlier last twinned _ _ _ _ ran; cases ran; exact ⟨s', rfl, twinned, .refl _, .refl _, [], by simp, by simp⟩
    | cons write rest ih =>
      intro b b' s s' earlier last twinned contests base base' early ran
      rw [List.foldlM_cons] at ran
      obtain ⟨⟨mid, later⟩, one, ran⟩ := Laws.Step.bind_ok ran
      obtain ⟨mid', one', twinned', made, made', early', more, signals, signals'⟩ := offerOne_same edge twinned contests base base' early one
      obtain ⟨t', ran', ended, made₂, made₂', more₂, signals₂, signals₂'⟩ := ih twinned' contests (base.trans made) (base'.trans made') early' ran
      exact ⟨t', by rw [List.foldlM_cons, one']; exact ran', ended, made.trans made₂, made'.trans made₂', more ++ more₂,
        by rw [signals₂, signals, List.append_assoc], by rw [signals₂', signals', List.append_assoc]⟩
  rw [offerWrites_eq] at ran ⊢
  cases folded : writes.foldlM (offerOne ctx) (s, []) with
  | error e => rw [folded] at ran; cases ran
  | ok last =>
    rw [folded] at ran; cases ran
    obtain ⟨t', ran', rest⟩ := fold writes twinned contests (.refl s) (.refl s') (fun _ h => by cases h) folded
    exact ⟨t', by rw [ran']; rfl, rest⟩

end Kernel.Proofs.Concurrency.Equal
