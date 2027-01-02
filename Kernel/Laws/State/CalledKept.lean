module

public import Kernel.Laws.State.ReachKept
public import Kernel.Laws.State.Resumes

/-! # Laws of the kernel state: the called-instance and trigger indexes kept

`State.calledIn` counts the instances the scope occurrences call (`CalledIndexed`) and `Compensations.triggers` the
process instances the compensation runs throw in (`TriggersCounted`), the two families the commit reads to ask whether a
closure still names an instance (`Step.instanceLive`, DC24). Every writer of the scope occurrences is an owner primitive
of the State layer and every writer of the runs a compensation primitive (`scripts/kernel-effects.lean`), so each law
is kept once per primitive: each moves its index by the entries it adds and removes (`countMark_shift`), and a renaming
or a clearing moves it through the run primitives it calls. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel
open Kernel.Laws.State.Keyed

theorem filterMap_calledInstance (l : List ScopeOccurrence) :
    l.filterMap (·.calledInstance) = l.flatMap (·.calledInstance.toList) := by
  induction l with
  | nil => rfl
  | cons entry rest ih => cases h : entry.calledInstance <;> simp [h, ih]

/-! ## The called-instance index -/

/-- A writer that adds the called instances `added` and removes `removed`, and moves the index by them, keeps it
counted. -/
theorem CalledIndexed.shift {s t : State} (indexed : CalledIndexed s) (added removed : List InstanceName)
    (index : t.calledIn = countUnmark (countMark s.calledIn added) removed)
    (moved : ∀ x, (t.scopes.flatMap (·.calledInstance.toList)).count x + removed.count x =
      (s.scopes.flatMap (·.calledInstance.toList)).count x + added.count x) : CalledIndexed t := fun x => by
  rw [index]; exact countMark_shift indexed added removed moved x

/-- The index recounted from the scope occurrences counts them (`State.renameState`, and the host's decode in
TypeScript). -/
theorem CalledIndexed.recount (t : State) :
    CalledIndexed { t with calledIn := countMark ∅ (t.scopes.filterMap (·.calledInstance)) } := fun x => by
  show (countMark ∅ (t.scopes.filterMap (·.calledInstance))).getD x 0 = (t.scopes.flatMap (·.calledInstance.toList)).count x
  rw [countMark_empty, filterMap_calledInstance]

/-- A variable write keeps the index counted. -/
theorem SameButVariables.called {s t : State} (same : SameButVariables s t) (indexed : CalledIndexed s) : CalledIndexed t :=
  indexed.frame same.calledIn same.scopeMap

/-- A lookup's entries are some of a keyed map's. -/
theorem count_lookup_le {κ : Type} [DecidableEq κ] [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {ν : Type}
    {key : ν → κ} {m : TreeMap κ ν compare} (keyed : KeyedOn key m) (k : κ) {β : Type} [BEq β] [LawfulBEq β]
    (f : ν → List β) (x : β) : ((m[k]?).toList.flatMap f).count x ≤ ((values m).flatMap f).count x := by
  rw [← (List.Perm.flatMap_right f (values_filter_key keyed k)).count_eq]
  have := count_flatMap_filter (values m) (fun v => key v == k) f x
  omega

/-- Entering a scope occurrence, which calls no instance, removes the called instance of the entry it replaces. -/
theorem enterScope_called {frame : Bool} {s : State} (indexed : CalledIndexed s) (keyed : ScopesKeyed s.scopeMap) (element : ElementId)
    (parent : ScopeOccurrenceId) (locals : List (String × Value)) (occurrence : Option OccurrenceId) :
    CalledIndexed (s.enterScope element parent locals occurrence frame).1 := by
  rw [enterScope_eq]
  refine indexed.shift [] _ (by rw [countMark_nil] <;> rfl) fun x => ?_
  simp only [calledAt_def]
  have := count_flatMap_insert (key := ScopeOccurrence.id) keyed (k := parent.child element (.fresh s.issuing s.issueNext))
    (new := { id := parent.child element (.fresh s.issuing s.issueNext), element := some element,
              position := .fresh s.issuing (s.issueNext + 1), occurrence, frame }) rfl (·.calledInstance.toList) x
  simp only [scopeList_toList, values, filterMap_calledInstance, List.count_nil] at *
  simp only [Option.toList_none, List.count_nil] at this
  omega

/-- Entering a called instance adds the instance its root calls, less the one of the entry it replaces. -/
theorem enterCalled_called {s : State} (indexed : CalledIndexed s) (keyed : ScopesKeyed s.scopeMap) (program : Program)
    (call : Occurrence) (variables : List (String × Value)) (definition : DefinitionRef) (businessKey : Option String) :
    CalledIndexed (s.enterCalled program call variables definition businessKey).1 := by
  rw [enterCalled_eq]
  intro x
  refine countUnmark_shift indexed _ _ (fun y => ?_) (fun y => ?_) x
  · have := count_lookup_le (key := ScopeOccurrence.id) keyed (call.scope.child call.element (.fresh s.issuing s.issueNext))
      (·.calledInstance.toList) y
    simp only [scopeList_eq, filterMap_calledInstance] at *
    exact this
  · have := count_flatMap_insert (key := ScopeOccurrence.id) keyed (k := call.scope.child call.element (.fresh s.issuing s.issueNext))
      (new := { id := call.scope.child call.element (.fresh s.issuing s.issueNext), element := some call.element,
                position := .fresh s.issuing (s.issueNext + 1), occurrence := some call.id
                calledInstance := some ((s.instanceOf call.scope).calledBy (program.publicId call.element) call.activation) })
      rfl (·.calledInstance.toList) y
    simp only [scopeList_eq, filterMap_calledInstance] at *
    simp only [Option.toList_some] at this
    omega

/-- A fresh instance calls nothing: its one scope occurrence is its root. -/
theorem initial_called (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    CalledIndexed (State.initial instanceId variables businessKey) := by
  rw [initial_eq]
  intro x
  have root := ((toList_insert_perm_erase (m := (∅ : ScopeMap)) (unit := State.root)
    (value := { id := State.root, element := none, position := 0 })).map (·.2)).flatMap_right (·.calledInstance.toList)
  rw [scopes_eq, scopeList_toList, root.count_eq]
  simp

section Clearing

variable {le : Issue → Issue → Bool}

/-- Clearing the subtree of `scope` removes the instances its nested scope occurrences call. -/
theorem clearInside_called {s : State} (indexed : CalledIndexed s) (ready : RangeKeyed s) (scope : ScopeOccurrenceId)
    (keep : List OccurrenceId) : CalledIndexed (s.clearInside le scope keep) := by
  obtain ⟨draft, made⟩ := clearInside_eq_of (le := le) ready scope keep
  have nested : (s.scopesBelow scope).filter (((s.subtree le scope).filter (· != scope)).contains ·.id) =
      s.scopes.filter (((s.subtree le scope).filter (· != scope)).contains ·.id) :=
    scopesBelow_filter ready.scopes scope fun entry selected => by
      obtain ⟨member, other⟩ := List.mem_filter.mp (List.contains_iff_mem.mp selected)
      rcases (mem_subtree s le scope entry.id).mp member with same | below
      · simp [same] at other
      · exact ((mem_nestedKeys s scope entry.id).mp below).2
  -- Every entry of the key range below `scope` is a nested scope occurrence, so the range is the nested ones.
  have whole : (s.scopesBelow scope).filter (((s.subtree le scope).filter (· != scope)).contains ·.id) =
      s.scopesBelow scope := List.filter_eq_self.mpr fun entry member => by
    obtain ⟨found, beneath⟩ := (mem_scopesBelow ready.scopes scope).mp member
    have key : entry.id ∈ s.nestedKeys scope := (mem_nestedKeys s scope entry.id).mpr ⟨by simp [found], beneath⟩
    have other : entry.id ≠ scope := fun same => by have := below_length beneath; rw [same] at this; omega
    exact List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨(mem_subtree s le scope entry.id).mpr (.inr key), by simpa using other⟩)
  refine indexed.shift [] _ (by rw [made, countMark_nil] <;> rfl) fun x => ?_
  simp only [Laws.State.calledBelow_def]
  have scopes := count_flatMap_filter s.scopes (((s.subtree le scope).filter (· != scope)).contains ·.id)
    (·.calledInstance.toList) x
  rw [clearInside_scopes ready.scopes, ← whole, nested, filterMap_calledInstance]
  simp only [List.count_nil] at *
  omega

/-- Leaving `scope` removes what clearing it does, and the instance its own entry calls. -/
theorem leaveScope_called {s : State} (indexed : CalledIndexed s) (ready : RangeKeyed s) (scope : ScopeOccurrenceId) :
    CalledIndexed (s.leaveScope le scope) := by
  have cleared := clearInside_called (le := le) indexed ready scope []
  have made := (leaveScope_eq (le := le) s scope).1
  have keyed := clearInside_keyed (le := le) ready.scopes scope []
  refine cleared.shift [] (((s.clearInside le scope).scopes.filter fun (entry : ScopeOccurrence) => entry.id == scope).filterMap
    (·.calledInstance)) (by rw [made, calledAt_def, countMark_nil, scopes_eq, scopeList_eq,
      Keyed.values_filter_key (key := ScopeOccurrence.id) keyed] <;> rfl)
    fun x => ?_
  have split := count_flatMap_filter (s.clearInside le scope).scopes (·.id == scope) (·.calledInstance.toList) x
  rw [leaveScope_scopes ready.scopes, filterMap_calledInstance]
  simp only [List.count_nil, bne] at *
  omega

/-- Leaving scope occurrences one after another keeps the index counted. -/
theorem leaveAll_called : ∀ (scopes : List ScopeOccurrence) (t : State), CalledIndexed t → RangeKeyed t →
    CalledIndexed (scopes.foldl (fun state entry => state.leaveScope le entry.id) t)
  | [], _, indexed, _ => indexed
  | entry :: rest, _, indexed, ready =>
    leaveAll_called rest _ (leaveScope_called indexed ready entry.id) (leaveScope_rangeKeyed ready entry.id)

/-- Removing an occurrence leaves the index alone, then moves it by what leaving its scope occurrences does. -/
theorem removeOccurrence_called {s : State} (indexed : CalledIndexed s) (ready : RangeKeyed s) (id : OccurrenceId) :
    CalledIndexed (s.removeOccurrence le id) := by
  rw [removeOccurrence_def]
  exact leaveAll_called _ _ (indexed.frame (by rw [withoutRecord_eq]) (by rw [withoutRecord_eq]))
    (withoutRecord_rangeKeyed ready id)

end Clearing

/-! ## The trigger index cleared -/

section Clearing

variable {le : Issue → Issue → Bool}

/-- Clearing moves the trigger index with the runs it drops (`Compensations.dropScopes`). -/
theorem clearInside_triggers {s : State} (counted : TriggersCounted s.slots.compensation) (scope : ScopeOccurrenceId)
    (keep : List OccurrenceId) : TriggersCounted (s.clearInside le scope keep).slots.compensation := by
  obtain ⟨_, made⟩ := clearInside_eq (le := le) s scope keep
  rw [made]
  exact dropScopes_triggers counted _

/-- Leaving a scope occurrence keeps the trigger index its clearing keeps. -/
theorem leaveScope_triggers {s : State} (counted : TriggersCounted s.slots.compensation) (scope : ScopeOccurrenceId) :
    TriggersCounted (s.leaveScope le scope).slots.compensation := by
  rw [leaveScope_slots_eq, dropRetainedIn_eq]
  exact clearInside_triggers counted scope []

end Clearing

end Kernel.Laws.State
