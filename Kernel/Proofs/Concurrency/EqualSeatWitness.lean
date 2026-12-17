module

public import Kernel.Proofs.Concurrency.EqualSources
public import Kernel.Proofs.Concurrency.EqualWitness
import all Kernel.Proofs.Concurrency.EqualWitness

/-! # Spike: `Nests` holds at a reached state of an admitted program -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal.Witness

open Kernel Kernel.Laws.State Kernel.Laws.Step Kernel.Proofs.Concurrency.Bridge Kernel.Proofs.Concurrency.Seat

theorem holders1 (holder : ScopeOccurrence) (inside : holder ∈ s1.scopes) : holder.id = State.root ∧ holder.element = none := by
  rw [scopes_eq] at inside
  obtain ⟨k, found⟩ := mem_scopeList.mp inside
  have all : s1.scopeMap.toList.all (fun x => decide (x.2.id = State.root) && x.2.element.isNone) = true := by decide +kernel
  have := List.all_eq_true.mp all (k, holder) (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
  simpa using this

theorem nests1 : Nests throwing s1 := by
  have placed : ∀ {id : ElementId}, (∃ element ∈ throwing.children none, element.header.id = id) → PlacedAt throwing s1 State.root id :=
    fun top holder inside _ => .lies (.top (holders1 holder inside).2 top)
  have run := settled1.running
  simp only [runningOf, Prod.mk.injEq] at run
  have signals : allSignals s1 = [] := by
    have empty : s1.queuedSignals.isEmpty = true := by decide +kernel
    simp [allSignals, run, Std.ExtTreeMap.isEmpty_iff.mp empty]
  have tokens : ∀ token ∈ allQueuedTokens s1, token = .flow ⟨"t"⟩ State.root ∨ token = .flow ⟨"c"⟩ State.root := by
    intro token inside
    simp only [allQueuedTokens, run, List.append_nil] at inside
    obtain ⟨x, member, rfl⟩ := List.mem_map.mp inside
    have all : s1.queuedTokens.toList.all (fun x => isFlow ⟨"t"⟩ State.root (some x.2) || isFlow ⟨"c"⟩ State.root (some x.2)) = true := by decide +kernel
    rcases Bool.or_eq_true _ _ ▸ List.all_eq_true.mp all _ member with one | other
    · exact .inl (Option.some.inj (isFlow_eq one))
    · exact .inr (Option.some.inj (isFlow_eq other))
  refine ⟨fun child inside holder held linked => ?_, ⟨fun holder inside named => (holders1 holder inside).2, fun o inside => ?_,
    fun f scope inside target found => ?_, fun request queued => ?_, fun element scope leave writes rule inside => ?_⟩⟩
  · rw [ScopeOccurrence.parent, (holders1 child inside).1] at linked; cases linked
  · have empty : s1.occurrenceMap.isEmpty = true := by decide +kernel
    rw [occurrences_eq, Std.ExtTreeMap.isEmpty_iff.mp empty] at inside
    obtain ⟨k, found⟩ := mem_occurrenceList.mp inside
    simp at found
  · rcases tokens _ inside with same | same <;> cases same <;> cases found
    · exact placed ⟨.event throwHeader throwPayload, .tail _ (.tail _ (.head _)), rfl⟩
    · exact placed ⟨.event catchHeader catchPayload, .tail _ (.tail _ (.tail _ (.head _))), rfl⟩
  · rcases queued with signal | token
    · rw [signals] at signal; cases signal
    · rcases tokens _ token with same | same <;> cases same
  · rw [signals] at inside; cases inside

end Kernel.Proofs.Concurrency.Equal.Witness
