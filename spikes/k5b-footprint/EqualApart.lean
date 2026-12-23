module

public import EqualReader
public import Kernel.Laws.Flow.Concurrent
import all Kernel.State
import all Kernel.IL.Types.Work
import all Kernel.Step.Release
import all Kernel.Laws.IL.Reads
import all EqualWrite

/-! # Spike: what admission proves keeps two units' footprints apart

A writing unit and a unit that begins an element share no cell but by a name one writes and the other reads: every other
cell is keyed under the unit that writes it (`owns_apart`) or stands before either ran. The names are kept apart by
`Laws.Flow.Apart` at the split that queued the two tokens. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step

/-! ## What stands before a unit runs is not the unit's -/

theorem scopeMap_of_ids {s : State} {x : ScopeOccurrenceId} (formed : Distinct s) (inside : x ∈ scopeIds s) : x ∈ s.scopeMap := by
  obtain ⟨entry, member, rfl⟩ := List.mem_map.mp inside
  rw [scopes_eq] at member
  obtain ⟨key, found⟩ := mem_scopeList.mp member
  have same := formed.scopesKeyed _ _ found
  rw [Std.ExtTreeMap.mem_iff_isSome_getElem?, same, found]; rfl

section Standing

variable {program : Program} {s : State} {w : UnitKey} {base : ScopeOccurrenceId}

/-- A scope occurrence at or above a standing one is no cell of a unit that issued nothing. -/
theorem above_unowned (formed : WellFormed program s) (untabled : Untabled w s) (stands : base ∈ s.scopeMap)
    {x : ScopeOccurrenceId} (above : Above base x) {c : Cell}
    (at_ : c = .scope x ∨ (∃ name, c = .binding x name) ∨ c = .bound x ∨ c = .calls x) : ¬ Owns w c := by
  rintro owned
  rcases at_ with rfl | ⟨name, rfl⟩ | rfl | rfl <;> cases owned <;>
    (rename_i own; exact above_untabled formed untabled stands above own)

theorem placed_unowned (formed : WellFormed program s) (untabled : Untabled w s) (stands : base ∈ s.scopeMap) {c : Cell}
    (placed : Placed s base c) : ¬ Owns w c := by
  cases placed with
  | scope above => exact above_unowned formed untabled stands above (.inl rfl)
  | owner above found owned =>
    intro own
    cases own with
    | record own =>
      obtain ⟨occurrence, member, rfl, _⟩ := formed.owned.scopeOwners _ (by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩) _ owned
      obtain ⟨key, stands⟩ := mem_occurrenceList.mp member
      have same := formed.distinct.occurrencesKeyed _ _ stands
      exact record_untabled formed untabled stands (by rw [← same]; exact own)
  | home above found owned stands' above' =>
    exact above_unowned formed untabled (scopeMap_of_ids formed.distinct
      (formed.owned.occurrenceScopes _ (mem_occurrenceList.mpr ⟨_, stands'⟩))) above' (.inl rfl)
  | instanceId => intro own; cases own
  | calls above => exact above_unowned formed untabled stands above (.inr (.inr (.inr rfl)))

theorem eval_unowned (formed : WellFormed program s) (untabled : Untabled w s) (stands : base ∈ s.scopeMap) {names : NameSet} {c : Cell}
    (reads : EvalAt base names c) : ¬ Owns w c := by
  cases reads with
  | seen reads => cases reads with
    | scope above => exact above_unowned formed untabled stands above (.inl rfl)
    | binding above _ => exact above_unowned formed untabled stands above (.inr (.inl ⟨_, rfl⟩))
  | clock => intro own; cases own

theorem landing_unowned (formed : WellFormed program s) (untabled : Untabled w s) (stands : base ∈ s.scopeMap) {names : NameSet} {c : Cell}
    (reads : LandingReads base names c) : ¬ Owns w c := by
  cases reads with
  | chain reads => exact eval_unowned formed untabled stands (.seen reads)
  | calls above => exact above_unowned formed untabled stands above (.inr (.inr (.inr rfl)))

theorem release_unowned {ctx : Ctx} {log : List WriteEvent} (formed : WellFormed program s) (untabled : Untabled w s) {c : Cell}
    (reads : ReleaseReads ctx log s c) : ¬ Owns w c := by
  cases reads with
  | held => intro own; cases own
  | record found _ =>
    intro own
    cases own with
    | record own => rw [unissued_held formed untabled own] at found; cases found
  | scope found _ above =>
    obtain ⟨same, stands, _⟩ := formed.covered.held _ _ found
    rw [same] at above
    exact above_unowned formed untabled (scopeMap_of_ids formed.distinct stands) above (.inl rfl)

end Standing

/-! ## The pair's footprints -/

/-- A write that may release the element writes a name its release reads. -/
theorem triggers_holds {program : Program} {e : ElementId} {element : Element} (found : program.element? e = some element)
    {name : String} (triggered : triggers program e name = true) : Laws.IL.Holds (releaseReads program element) name := by
  unfold triggers at triggered
  rw [found] at triggered
  exact Laws.IL.NameSet.meets_single_iff.mp triggered

end Kernel.Proofs.Concurrency.Equal
