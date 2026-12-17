module

public import Kernel.Laws.Step.CompactKeyed

/-! # Laws of the step function: multiplicity across the commit the kernel runs

`compact_sizes` and `compact_runs_size` keep every keyed map's number of entries across a compaction whose renaming
moves no two entries onto one key. For the commit `Step.orderJournal` runs on a well-formed settled closure both
premises hold: the touched keys cover the ordered state (`ordered_covers`), and the compensation runs rename apart
(`runs_renamed_apart`), since their scope occurrences stand and their triggers are counted (`RenameCovered`), which
the renaming keeps apart (`renameScope_apart`, `renameKey_apart`). Nothing executable imports this module.
-/

public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step Kernel.Laws.State

/-- **Multiplicity across the commit** (K0.14, the K0 review's Rec-3): `Step.orderJournal` on a well-formed settled
closure keeps the number of entries of every keyed map the commit renames, the compensation runs' included: no two
entries merge and none drops. -/
theorem orderJournal_sizes {schedule : BranchSchedule} {program : Program} {start state after : State} {log : RunLog}
    (formed : WellFormed program state) (counted : CountersFrom start state)
    (batches : state.batchSignals = [] ∧ state.batchTokens = [] ∧ state.batchIntents = [])
    (made : orderJournal schedule start (.ok (state, log)) = .ok after) :
    after.scopeMap.size = state.scopeMap.size ∧ after.variables.size = state.variables.size ∧
      after.occurrenceMap.size = state.occurrenceMap.size ∧ after.openItems.size = state.openItems.size ∧
      after.slots.parkedMap.size = state.slots.parkedMap.size ∧ after.slots.heldMap.size = state.slots.heldMap.size ∧
      after.slots.multiInstanceMap.size = state.slots.multiInstanceMap.size ∧
      after.slots.compensation.runMap.size = state.slots.compensation.runMap.size := by
  have ran := orderJournal_spec formed counted batches made
  have facts := ordered_facts log formed counted batches
  have apart := runs_renamed_apart (schedule := schedule) (log := log) facts.counted
    (ordered_activations formed.activations) facts.issued facts.rooted
    (ordered_covered formed.issued formed.settled formed.covered formed.triggers formed.activations
      ⟨facts.quietSignals, facts.quietTokens⟩)
  have sizes := compact_sizes ran (ordered_covers formed counted batches)
  exact ⟨sizes.1, sizes.2.1.trans Laws.State.size_durableVariables, sizes.2.2.1, sizes.2.2.2.1, sizes.2.2.2.2.1, sizes.2.2.2.2.2.1, sizes.2.2.2.2.2.2,
    compact_runs_size (u := ordered log state) ran (ordered_moved formed counted batches) apart⟩

end Kernel.Laws.Step
