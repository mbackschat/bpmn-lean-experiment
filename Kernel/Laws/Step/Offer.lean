module

public import Kernel.Step.Offer
public import Kernel.Laws.Step.Ran
public import Kernel.Laws.State.Slots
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

/-- `joinSlots` groups only parked arrivals. -/
theorem mem_joinSlots {ctx : Ctx} {parked : List Parked} {slot : List Parked} {waiting : Parked}
    (grouped : slot ∈ joinSlots ctx parked) (member : waiting ∈ slot) : waiting ∈ parked := by
  unfold joinSlots at grouped
  obtain ⟨group, inGroups, rfl⟩ := List.mem_map.mp grouped
  obtain ⟨pair, inGroup, rfl⟩ := List.mem_map.mp member
  have sorted := List.mem_flatten.mpr ⟨group, inGroups, inGroup⟩
  rw [flatten_splitBy] at sorted
  obtain ⟨x, listed, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp sorted)
  exact listed

/-- `offerSlots` offers only parked arrivals. -/
theorem mem_offerSlots {ctx : Ctx} {state : State} {parked : List Parked} {slot : List Parked} {waiting : Parked}
    (offered : slot ∈ offerSlots ctx state parked) (member : waiting ∈ slot) : waiting ∈ parked := by
  unfold offerSlots at offered
  split at offered
  · obtain ⟨pair, sorted, rfl⟩ := List.mem_map.mp offered
    obtain ⟨group, grouped, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp sorted)
    rw [← flatten_splitBy _ parked]
    exact List.mem_flatten.mpr ⟨_, grouped, member⟩
  · exact mem_joinSlots offered member

/-- The arrival `slotOffer` picks is one of the slot's. -/
theorem slotOffer_mem {ctx : Ctx} {slot : List Parked} {offered : Parked} (found : slotOffer ctx slot = some offered) :
    offered ∈ slot := by
  unfold slotOffer at found
  exact Laws.State.leastBy_mem found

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
  have listed : ∀ x ∈ slot, x ∈ state.slots.parked := fun x member => mem_offerSlots offeredSlot member
  split at stepped
  · exact (Except.ok.inj stepped) ▸ kept
  rotate_left
  · intro _ same; rw [← Except.ok.inj stepped] at same; cases same
  rename_i waiting _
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
      have sameTarget : ctx.program.target? last.flow = ctx.program.target? waiting.flow := by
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
