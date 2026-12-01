module

public import Kernel.Laws.State.Occurrence
public import Kernel.Laws.State.ItemIndex

/-! # Laws of the kernel state: an owner's scope occurrences

What `State.ownedBy` reads off the owner index (DC21): scope occurrences that stand and name the owner, whatever the
state (`mem_ownedBy`), and, wherever the index indexes the scope occurrences, exactly the filter of `State.scopes` by
owner in its order (`ownedBy_eq`), so a reader that replaced that filter, or a first match in it, reads what it read
(`ownedBy_find?`, `ownedBy_head?`). `Kernel.Laws.State.Invariant` imports this module; nothing executable does.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

/-- `State.ownedBy` reads what it finds standing and naming the owner, whatever the state. -/
theorem mem_ownedBy {s : State} {owner : OccurrenceId} {entry : ScopeOccurrence} (member : entry ∈ s.ownedBy owner) :
    entry ∈ s.scopes ∧ entry.occurrence = some owner := by
  obtain ⟨⟨scope, found⟩, named⟩ := mem_ownedIn member
  exact ⟨mem_scopeList.mpr ⟨scope, found⟩, named⟩

/-- **`State.ownedBy` is the filter of the scope occurrences by owner**, in the same order, wherever the owner index
indexes them (`OwnersIndexedBy`). -/
theorem ownedBy_eq {s : State} (indexed : OwnersIndexedBy s.owners s.scopeMap) (owner : OccurrenceId) :
    s.ownedBy owner = s.scopes.filter (·.occurrence == some owner) := by
  rw [State.ownedBy, ownedIn_eq indexed, scopes_eq, scopeList_eq]
  rfl

/-- The first owned scope occurrence `p` selects is the first scope occurrence of the owner that `p` selects. -/
theorem ownedBy_find? {s : State} (indexed : OwnersIndexedBy s.owners s.scopeMap) (owner : OccurrenceId)
    (p : ScopeOccurrence → Bool) :
    (s.ownedBy owner).find? p = s.scopes.find? fun entry => entry.occurrence == some owner && p entry := by
  rw [ownedBy_eq indexed, List.find?_filter]
  congr 1
  funext entry
  rw [Bool.beq_eq_decide_eq]
  simp

/-- The first owned scope occurrence is the first scope occurrence of the owner. -/
theorem ownedBy_head? {s : State} (indexed : OwnersIndexedBy s.owners s.scopeMap) (owner : OccurrenceId) :
    (s.ownedBy owner).head? = s.scopes.find? (·.occurrence == some owner) := by
  rw [ownedBy_eq indexed, List.head?_filter]

end Kernel.Laws.State
