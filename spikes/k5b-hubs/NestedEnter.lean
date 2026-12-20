module

public import Kernel.Laws.Step.Nested
public import Kernel.Laws.Scopes
public import Kernel.Proofs.Step.Scopes
public import Kernel.Proofs.Concurrency.EqualEffect
import Kernel.Laws.State.Claim

/-! Scratch (K5b hubs calibration, task 3): `NestedKey` preservation for one scope-opening kind, a Sub-Process entered by
its begun occurrence (`ScopesOps.enter`, `State.enterScope`), filled for `Laws.Step.NestedInv` from the `WellFormed` fill
(`Proofs.Step.scopesOps`) and the State writer law `enterScope_nests`. Two premises no record gives: `known`, the entered
element is the program's (Scopes' caller has it from its lookup, `ScopesOps.enter` does not carry it), and `occursIssued`,
every queued `occur` names an issued scope occurrence, which `WellFormed` does not record (`Laws.State.Nested`'s note) and
whose producers are the features that queue `Signal.occur`. `CalledOnce` for the same kind holds by the State writer
alone, since `State.enterScope` names no called instance (`enter_calledOnce`). -/

@[expose] public section

namespace K5bHubs.NestedEnter

open Kernel Kernel.Laws.State

variable {program : Program}

/-- What every queued `occur` names: an issued scope occurrence. -/
def OccursIssued (s : State) : Prop :=
  ∀ element scope leave writes rule offers, Signal.occur element scope leave writes rule offers ∈ allSignals s → ScopeIssued s scope

/-- **Scopes' `enter` keeps the pair**: the `WellFormed` fill's conclusion, with `Nests` from `enterScope_nests` placing
the entered element where its begun occurrence's work lies. -/
theorem enter_nested {state : State} {element : ElementId} {locals : List (String × Value)} {occurrence : Occurrence}
    {inner : Option OccurrenceId} (holds : Laws.Step.NestedInv program state) (member : occurrence ∈ state.occurrences)
    (begun : occurrence.begun = true) (named : element = occurrence.element)
    (claimable : ∀ id ∈ inner.toList, Beginnable state occurrence.scope id ∧ Unclaimed state id)
    (known : (program.element? element).isSome = true) (occursIssued : OccursIssued state) :
    Laws.Step.NestedInv program (state.enterScope element occurrence.scope locals (some occurrence.id)).1 ∧
      (state.enterScope element occurrence.scope locals (some occurrence.id)).1.occurrences = state.occurrences ∧
      (state.enterScope element occurrence.scope locals (some occurrence.id)).2 ∈
        scopeIds (state.enterScope element occurrence.scope locals (some occurrence.id)).1 ∧
      ∀ id ∈ inner.toList,
        Beginnable (state.enterScope element occurrence.scope locals (some occurrence.id)).1
          (state.enterScope element occurrence.scope locals (some occurrence.id)).2 id ∧
        Unclaimed (state.enterScope element occurrence.scope locals (some occurrence.id)).1 id := by
  obtain ⟨formed, rest⟩ := (Proofs.Step.scopesOps (program := program)).enter state element locals occurrence inner holds.1 member
    begun named claimable
  refine ⟨⟨formed, ?_⟩, rest⟩
  subst named
  exact enterScope_nests holds.1 holds.2 (holds.1.owned.occurrenceScopes occurrence member) known
    (fun holder held same => holds.2.2.occurrences occurrence member holder held same) occursIssued locals (some occurrence.id)

/-- **A plain scope occurrence keeps `CalledOnce`**: `State.enterScope` inserts an entry that names no called instance
under a key, and every other entry stays. -/
theorem enter_calledOnce {frame : Bool} {s : State} (called : Proofs.Concurrency.Equal.CalledOnce s) (element : ElementId)
    (parent : ScopeOccurrenceId) (locals : List (String × Value)) (owner : Option OccurrenceId) :
    Proofs.Concurrency.Equal.CalledOnce (s.enterScope element parent locals owner frame).1 := by
  rw [enterScope_eq]
  intro x y one two name foundX foundY namedX namedY
  simp only [Std.ExtTreeMap.getElem?_insert] at foundX foundY
  split at foundX
  · cases foundX; cases namedX
  · split at foundY
    · cases foundY; cases namedY
    · exact called x y one two name foundX foundY namedX namedY

end K5bHubs.NestedEnter
