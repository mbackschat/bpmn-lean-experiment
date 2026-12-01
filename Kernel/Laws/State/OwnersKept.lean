module

public import Kernel.Laws.State.ReachKept

/-! # Laws of the kernel state: the owner index's writers

Every State-layer writer of the scope occurrences keeps the owner index (`OwnersIndexed`, DC21) coherent with them:
entering one (`enterScope_owners`, `enterCalled_owners`), clearing inside one, which drops the entries below it from
under their owners as it reads them by key range (`clearInside_owners`), leaving one (`leaveScope_owners`) and removing an
occurrence with the scope occurrences it owns (`removeOccurrence_owners`). A clearing reads the entries it cuts as the
values of their keys, so its law takes the scope occurrences keyed (`RangeKeyed`); the others hold whatever the state.
The renaming's rebuild is `Kernel.Laws.State.Rename`'s (`renameState_owners`). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

variable {le : Issue → Issue → Bool}

open Kernel

theorem enterScope_owners {s : State} (indexed : OwnersIndexed s) (element : ElementId) (parent : ScopeOccurrenceId)
    (locals : List (String × Value)) (owner : Option OccurrenceId) :
    OwnersIndexed (s.enterScope element parent locals owner).1 := by
  rw [enterScope_eq]
  dsimp only [OwnersIndexed]
  exact indexed.enter _ ⟨_, _, _, owner, _⟩

theorem enterCalled_owners {s : State} (indexed : OwnersIndexed s) (program : Program) (call : Occurrence)
    (variables : List (String × Value)) (definition : DefinitionRef) :
    OwnersIndexed (s.enterCalled program call variables definition).1 := by
  rw [enterCalled_eq]
  dsimp only [OwnersIndexed]
  exact indexed.enter _ ⟨_, _, _, some call.id, _⟩

/-- The entries `State.scopesBelow` reads are those keyed strictly below the scope occurrence, each under its own key. -/
theorem mem_scopesBelow {s : State} (keyed : ScopesKeyed s.scopeMap) (scope : ScopeOccurrenceId) {entry : ScopeOccurrence} :
    entry ∈ s.scopesBelow scope ↔ s.scopeMap[entry.id]? = some entry ∧ State.below scope.segments entry.id.segments = true := by
  rw [scopesBelow_def, Range.rangeValues_eq_filter _ (RangeScopes.below_interval scope)]
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨key, found⟩, ⟨member, inside⟩, rfl⟩
    have at_ := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp member
    have named := keyed key found at_
    simp only at named inside
    subst named
    exact ⟨at_, inside⟩
  · rintro ⟨at_, inside⟩
    exact ⟨(entry.id, entry), ⟨Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr at_, inside⟩, rfl⟩

/-- Clearing inside a scope occurrence keeps the owner index coherent: it drops the entries it cuts from under their owners. -/
theorem clearInside_owners {s : State} (ready : RangeKeyed s) (indexed : OwnersIndexed s) (scope : ScopeOccurrenceId)
    (keep : List OccurrenceId) : OwnersIndexed (s.clearInside le scope keep) := by
  obtain ⟨_, made⟩ := clearInside_eq (le := le) s scope keep
  rw [made]
  exact indexed.cut (fun entry member => ((mem_scopesBelow ready.scopes scope).mp member).2)
    fun key entry found inside => by
      have named := ready.scopes key entry found
      subst named
      exact ⟨(mem_scopesBelow ready.scopes scope).mpr ⟨found, inside⟩, rfl⟩

theorem leaveScope_owners {s : State} (ready : RangeKeyed s) (indexed : OwnersIndexed s) (scope : ScopeOccurrenceId) :
    OwnersIndexed (s.leaveScope le scope) := by
  rw [(leaveScope_eq s scope).1]
  exact (clearInside_owners (le := le) ready indexed scope []).leave scope

theorem leaveAll_owners : ∀ (scopes : List ScopeOccurrence) (t : State), RangeKeyed t → OwnersIndexed t →
    OwnersIndexed (scopes.foldl (fun t entry => t.leaveScope le entry.id) t)
  | [], _, _, indexed => indexed
  | entry :: rest, _, ready, indexed =>
    leaveAll_owners rest _ (leaveScope_rangeKeyed ready entry.id) (leaveScope_owners ready indexed entry.id)

/-- Removing an occurrence keeps the owner index coherent: its record goes, and each scope occurrence it owns is left. -/
theorem removeOccurrence_owners {s : State} (ready : RangeKeyed s) (indexed : OwnersIndexed s) (id : OccurrenceId) :
    OwnersIndexed (s.removeOccurrence le id) := by
  rw [removeOccurrence_def]
  exact leaveAll_owners _ _ (withoutRecord_rangeKeyed ready id) (by rw [withoutRecord_eq]; exact indexed)

end Kernel.Laws.State
