module

public import Kernel.Step.Offer
public import Kernel.Laws.Step.Ran
public import Kernel.Laws.State.Slots
public import Kernel.Laws.State.Issue
import all Kernel.Step.Offer

/-! # Laws of the step function: the parked joins a quiescent closure offers again

What `Kernel.Step.Offer` does, read from its bodies: a join offered again is offered an arrival parked on it, in its
scope occurrence, whatever order `offerSlots` takes the join slots in and whichever arrival `slotOffer` picks, and
runs its gateway's hook under the offer's unit (`reoffer_ok`). This is the one module that sees `Kernel.Step.Offer`'s
bodies; `Kernel.Laws.Step` re-exports it.
-/

public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step

/-- How many times the closure already offered a parked occurrence, read off the offer index, is the count of its offers
among the transitions (`Laws.State.RoundsCounted`). -/
theorem offerRound_eq {state : State} (counted : Laws.State.RoundsCounted state) (occurrence : OccurrenceId) :
    offerRound state occurrence = (state.transitions.filter fun unit _ => UnitKey.offers occurrence unit).size := by
  unfold offerRound
  cases base : UnitKey.offerUnit? occurrence 0 with
  | none =>
    have never : (fun (unit : UnitKey) (_ : Transition) => UnitKey.offers occurrence unit) = fun _ _ => false := by
      funext unit _
      cases offered : UnitKey.offers occurrence unit
      · rfl
      · obtain ⟨_, found, _⟩ := (Laws.State.offers_iff occurrence unit).mp offered
        rw [base] at found; cases found
    rw [never, ← Std.ExtTreeMap.length_toList, Std.ExtTreeMap.toList_filter,
      List.filter_eq_nil_iff.mpr fun _ _ => Bool.false_ne_true]
    rfl
  | some unit =>
    have same : (fun (key : UnitKey) (_ : Transition) => UnitKey.offers occurrence key) =
        fun key _ => key.offerBase? == some unit := by
      funext key _
      apply Bool.eq_iff_iff.mpr
      rw [Laws.State.offers_iff, base, beq_iff_eq]
      exact ⟨fun ⟨_, found, offered⟩ => by cases found; exact offered, fun offered => ⟨_, rfl, offered⟩⟩
    rw [same, ← counted unit]
    simp [Std.ExtTreeMap.getD_eq_getD_getElem?]

/-- `List.splitBy` cuts a list without losing or adding an element. -/
theorem flatten_splitBy {α : Type} (R : α → α → Bool) (l : List α) : (l.splitBy R).flatten = l := by
  cases l with
  | nil => rfl
  | cons a as =>
    suffices ∀ (rest : List α) (b : α) (r : List α) (acc : List (List α)),
        (List.splitBy.loop R rest b r acc).flatten = acc.reverse.flatten ++ (b :: r).reverse ++ rest by
      simpa [List.splitBy] using this as a [] []
    intro rest
    induction rest with
    | nil => intro b r acc; simp [List.splitBy.loop]
    | cons c cs ih =>
      intro b r acc
      unfold List.splitBy.loop
      split <;> simp [ih]

/-- The arrival `slotOffer` picks is one of the slot's. -/
theorem slotOffer_mem {ctx : Ctx} {slot : List Parked} {offered : Parked} (found : slotOffer ctx slot = some offered) :
    offered ∈ slot := by
  unfold slotOffer at found
  exact Laws.State.leastBy_mem found

/-- `joinSlots` groups only parked arrivals: each candidate is a live place's arrival (`State.placeArrival?`). -/
theorem mem_joinSlots {ctx : Ctx} {state : State} {slot : List Parked} {waiting : Parked}
    (grouped : slot ∈ joinSlots ctx state) (member : waiting ∈ slot) : waiting ∈ state.slots.parked := by
  unfold joinSlots at grouped
  obtain ⟨group, _, rfl⟩ := List.mem_map.mp grouped
  obtain ⟨first, _, candidate⟩ := List.mem_flatMap.mp member
  unfold bucketCandidates at candidate
  obtain ⟨place, _, found⟩ := List.mem_filterMap.mp candidate
  unfold State.placeArrival? at found
  split at found
  · rename_i live
    cases found
    simp only [ParkedPlace.live, Bool.and_eq_true, beq_iff_eq] at live
    exact Laws.State.mem_parkedList.mpr live.1
  · cases found

/-- `offerSlots` offers only parked arrivals. -/
theorem mem_offerSlots {ctx : Ctx} {state : State} {waiting : Parked} (offered : waiting ∈ offerSlots ctx state) :
    waiting ∈ state.slots.parked := by
  unfold offerSlots at offered
  obtain ⟨slot, ordered, picked⟩ := List.mem_filterMap.mp offered
  have grouped : slot ∈ joinSlots ctx state := by
    split at ordered
    · obtain ⟨pair, sorted, rfl⟩ := List.mem_map.mp ordered
      obtain ⟨group, grouped, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp sorted)
      exact grouped
    · exact ordered
  exact mem_joinSlots grouped (slotOffer_mem picked)

/-- A parked join offered again ran its gateway's hook on the state the closure reached, for an occurrence it found,
under the offer's unit as the issuer (DC12). -/
theorem reoffer_ok {hooks : Hooks} {ctx : Ctx} {state : State} {gateway : ElementId} {scope : ScopeOccurrenceId}
    {named : OccurrenceId} {offered : State} (ran : reoffer? hooks ctx state = .ok (some (gateway, scope, named, offered))) :
    ∃ id occurrence header payload, (∃ waiting ∈ state.slots.parked, waiting.occurrence = id ∧ ∃ element,
      (ctx.program.target? waiting.flow).bind ctx.program.element? = some element ∧
        element.gateway? = some (header, payload)) ∧
      state.occurrence? id = some occurrence ∧ occurrence.id = named ∧ ∃ unit,
        UnitKey.offerUnit? occurrence.id (offerRound state occurrence.id) = some unit ∧
          hooks.arriveGateway ctx header payload occurrence { state with issuing := unit, issueNext := 0 } = .ok offered := by
  unfold reoffer? at ran
  refine foldlM_finds (fun found => ∃ id occurrence header payload, (∃ waiting ∈ state.slots.parked,
    waiting.occurrence = id ∧ ∃ element, (ctx.program.target? waiting.flow).bind ctx.program.element? = some element ∧
      element.gateway? = some (header, payload)) ∧ state.occurrence? id = some occurrence ∧ occurrence.id = found.2.2.1 ∧
      ∃ unit, UnitKey.offerUnit? occurrence.id (offerRound state occurrence.id) = some unit ∧
        hooks.arriveGateway ctx header payload occurrence { state with issuing := unit, issueNext := 0 } = .ok found.2.2.2)
    _ (fun found slot result offeredSlot kept stepped => ?_) none _ (by simp) ran _ rfl
  have listed : ∀ x ∈ [slot], x ∈ state.slots.parked := fun x member => by
    rw [List.mem_singleton.mp member]; exact mem_offerSlots offeredSlot
  split at stepped
  · exact (Except.ok.inj stepped) ▸ kept
  unfold offerParked at stepped
  split at stepped
  · simp at stepped
  · rename_i element targeted
    split at stepped
    · rename_i occurrence isGateway lookup
      split at stepped
      rotate_left
      · simp at stepped
      rename_i unit keyed
      obtain ⟨offeredState, offering, made⟩ := bind_ok stepped
      obtain ⟨last, isLast, found⟩ := Option.bind_eq_some_iff.mp lookup
      have kept := List.mem_filter.mp (slotOffer_mem isLast)
      have sameTarget : ctx.program.target? last.flow = ctx.program.target? slot.flow := by
        have matched := kept.2
        simp only [Bool.and_eq_true, beq_iff_eq] at matched
        exact matched.2
      intro result same
      rw [← Except.ok.inj made] at same
      split at same
      · simp at same
      · rw [← Option.some.inj same]
        exact ⟨_, _, _, _, ⟨last, listed _ kept.1, rfl, element, sameTarget ▸ targeted, isGateway⟩, found, rfl, unit, keyed,
          offering⟩
    · simp at stepped

end Kernel.Laws.Step
