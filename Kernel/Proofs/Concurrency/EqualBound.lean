module

public import Kernel.Proofs.Concurrency.EqualLocal
public import Kernel.Laws.State
public import Kernel.Laws.State.Removal
public import Kernel.Laws.State.Rename
public import Kernel.Laws.State.Called
import all Kernel.State
import all Kernel.State.Variables

/-! # Spike: every standing scope occurrence has a map of bindings

`Owned.variableScopes` states the converse: every map belongs to a standing scope occurrence. This direction is what makes
a first write of a name keep the cell `Cell.bound`: were a scope occurrence without a map, two writers of different names
in it would both write whether it has one. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Laws.State

/-- Every standing scope occurrence has a map of bindings, empty or not. -/
def VarsBound (s : State) : Prop := ∀ scope : ScopeOccurrenceId, scope ∈ s.scopeMap → scope ∈ s.variables

theorem VarsBound.isSome {s : State} (bound : VarsBound s) {scope : ScopeOccurrenceId} (stands : scope ∈ s.scopeMap) :
    (s.variables[scope]?).isSome = true := Std.ExtTreeMap.mem_iff_isSome_getElem?.mp (bound scope stands)

/-- A writer that keeps the scope occurrences' keys and drops no map keeps it: every operation but the five below. -/
theorem VarsBound.grow {s t : State} (bound : VarsBound s) (scopes : ∀ x, x ∈ t.scopeMap → x ∈ s.scopeMap)
    (variables : ∀ x, x ∈ s.variables → x ∈ t.variables) : VarsBound t :=
  fun x stands => variables x (bound x (scopes x stands))

theorem VarsBound.frame {s t : State} (bound : VarsBound s) (scopes : t.scopeMap = s.scopeMap)
    (variables : t.variables = s.variables) : VarsBound t :=
  bound.grow (fun _ h => scopes ▸ h) fun _ h => variables ▸ h

theorem initial_bound (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    VarsBound (State.initial instanceId variables businessKey) := fun x stands => by
  simp only [State.initial, Std.ExtTreeMap.mem_insert] at stands ⊢
  exact stands.imp_right fun h => absurd h Std.ExtTreeMap.not_mem_empty

theorem enterScope_bound {s : State} (bound : VarsBound s) (element : ElementId) (parent : ScopeOccurrenceId)
    (locals : List (String × Value)) (occurrence : Option OccurrenceId) :
    VarsBound (s.enterScope element parent locals occurrence).1 := fun x stands => by
  rw [enterScope_eq] at stands ⊢
  simp only [Std.ExtTreeMap.mem_insert] at stands ⊢
  exact stands.imp_right (bound x)

theorem enterCalled_bound {s : State} (bound : VarsBound s) (program : Program) (call : Occurrence)
    (variables : List (String × Value)) (definition : DefinitionRef) (businessKey : Option String) :
    VarsBound (s.enterCalled program call variables definition businessKey).1 := fun x stands => by
  rw [enterCalled_eq] at stands ⊢
  simp only [Std.ExtTreeMap.mem_insert] at stands ⊢
  exact stands.imp_right (bound x)

theorem setVariable_bound {s : State} (bound : VarsBound s) (target : ScopeOccurrenceId) (name : String) (value : Value) :
    VarsBound (s.setVariable target name value) :=
  bound.grow (fun _ h => h) fun x h => by
    rw [setVariable_variables, Std.ExtTreeMap.mem_insert]; exact .inr h

theorem bindLocals_bound {s : State} (bound : VarsBound s) (scope : ScopeOccurrenceId) (locals : List (String × Value)) :
    VarsBound (s.bindLocals scope locals) :=
  bound.grow (fun _ h => h) fun x h => by
    rw [bindLocals_variables, Std.ExtTreeMap.mem_insert]; exact .inr h

theorem removeVariable_bound {s : State} (bound : VarsBound s) (target : ScopeOccurrenceId) (name : String) :
    VarsBound (s.removeVariable target name) :=
  bound.grow (fun x h => by
      have same := (removeVariable_same s target name).scopeMap
      rw [same] at h; exact h)
    fun x h => by rw [removeVariable_variables, Std.ExtTreeMap.mem_modify]; exact h

theorem clearInside_bound {le : Issue → Issue → Bool} {s : State} (bound : VarsBound s) (keyed : ScopesKeyed s.scopeMap)
    (scope : ScopeOccurrenceId) (keep : List OccurrenceId) : VarsBound (s.clearInside le scope keep) := fun x stands => by
  obtain ⟨_, made⟩ := clearInside_eq (le := le) s scope keep
  rw [made] at stands ⊢
  simp only [Std.ExtTreeMap.mem_iff_isSome_getElem?, Std.ExtTreeMap.getElem?_filter'] at stands ⊢
  cases found : s.scopeMap[x]? with
  | none => rw [found] at stands; cases stands
  | some entry =>
    have map := bound.isSome (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl) : x ∈ s.scopeMap)
    obtain ⟨entries, held⟩ := Option.isSome_iff_exists.mp map
    have nested := RangeScopes.nested_contains s le scope x entry keyed found
    rw [keyed x entry found] at nested
    rw [found] at stands
    rw [held]
    simp only [Option.filter, nested] at stands ⊢
    split at stands <;> simp_all

theorem leaveScope_bound {le : Issue → Issue → Bool} {s : State} (bound : VarsBound s) (keyed : ScopesKeyed s.scopeMap)
    (scope : ScopeOccurrenceId) : VarsBound (s.leaveScope le scope) := fun x stands => by
  have cleared := clearInside_bound (le := le) bound keyed scope []
  rw [(leaveScope_eq (le := le) s scope).1] at stands ⊢
  simp only [Std.ExtTreeMap.mem_erase] at stands ⊢
  exact ⟨stands.1, cleared x stands.2⟩

/-- A key inserted into a map stays through later inserts. -/
theorem refold_mem {β γ : Type} (f : ScopeOccurrenceId → ScopeOccurrenceId) (v : β → γ) {x : ScopeOccurrenceId} :
    ∀ (entries : List (ScopeOccurrenceId × β)) (acc : Std.ExtTreeMap ScopeOccurrenceId γ compare),
      (x ∈ acc ∨ ∃ entry ∈ entries, f entry.1 = x) → x ∈ entries.foldl (fun m entry => m.insert (f entry.1) (v entry.2)) acc
  | [], _, h => h.elim id fun ⟨_, inside, _⟩ => (nomatch inside)
  | first :: rest, acc, h => by
    refine refold_mem f v rest _ ?_
    rcases h with old | ⟨entry, inside, named⟩
    · exact .inl (by rw [Std.ExtTreeMap.mem_insert]; exact .inr old)
    · rcases List.mem_cons.mp inside with rfl | later
      · exact .inl (by rw [Std.ExtTreeMap.mem_insert, named]; exact .inl Std.ReflCmp.compare_self)
      · exact .inr ⟨entry, later, named⟩

/-- The commit's renaming, its specification (`Laws.Step.compact_eq_spec`), keeps it, whatever the renaming: a map's key
is renamed exactly as its scope occurrence's. -/
theorem renameState_bound {s : State} (bound : VarsBound s) (keyed : ScopesKeyed s.scopeMap) (r p : Issue → Issue)
    (c : Continuation → Continuation) : VarsBound (renameState r p c s) := fun x stands => by
  have standing : x ∈ standingKeys (renameState r p c s) := by
    obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stands)
    refine List.mem_map.mpr ⟨entry, ?_, renameState_scopesKeyed r p c s x entry found⟩
    rw [scopes_eq]; exact mem_scopeList.mpr ⟨x, found⟩
  rw [renameState_keys] at standing
  obtain ⟨old, inside, rfl⟩ := List.mem_map.mp standing
  obtain ⟨entry, member, rfl⟩ := List.mem_map.mp inside
  rw [scopes_eq] at member
  obtain ⟨k, found⟩ := mem_scopeList.mp member
  have own := keyed k entry found
  obtain ⟨entries, held⟩ := Option.isSome_iff_exists.mp
    (bound.isSome (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl) : k ∈ s.scopeMap))
  rw [renameState_variables, Std.ExtTreeMap.foldl_eq_foldl_toList]
  exact refold_mem (renameScope r) id _ _ (.inr ⟨(k, entries), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr held, by rw [own]⟩)

/-! ## What the split buys -/

/-- What `State.setVariable` writes: one binding, the write log, and whether its scope occurrence has a map only where the
scope occurrence does not stand. -/
inductive SetWrites (target : ScopeOccurrenceId) (name : String) (s : State) : Cell → Prop where
  | running : SetWrites target name s .running
  | binding : SetWrites target name s (.binding target name)
  | bound : target ∉ s.scopeMap → SetWrites target name s (.bound target)

/-- What it reads: what it writes, and whether its scope occurrence stands. -/
inductive SetReads (target : ScopeOccurrenceId) (name : String) (s : State) : Cell → Prop where
  | own {c} : SetWrites target name s c → SetReads target name s c
  | stands : SetReads target name s (.scope target)

/-- A binding as its readers take it: an absent map reads as an empty one. -/
theorem binding_getD (s : State) (scope : ScopeOccurrenceId) (name : String) :
    (s.variables.getD scope ∅)[name]? = (s.variables[scope]?).bind (·[name]?) := by
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?]
  cases s.variables[scope]? <;> simp

theorem contains_getD (s : State) (scope : ScopeOccurrenceId) (name : String) :
    (s.variables.getD scope ∅).contains name = ((s.variables[scope]?).bind (·[name]?)).isSome := by
  rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, binding_getD]

/-- **One variable write is local at its own name.** Under `VarsBound`, a write in a standing scope occurrence touches no
other binding of it, nor whether it has a map. -/
theorem setVariable_local {Holds : State → Prop} (holds : ∀ s, Holds s → VarsBound s) (target : ScopeOccurrenceId)
    (name : String) (value : Value) :
    Local Holds (fun s => .ok (s.setVariable target name value, ())) fun s => ⟨SetReads target name s, SetWrites target name s⟩ := by
  refine Local.write fun s s' atS atS' agree => ?_
  have run := agree _ (.own .running)
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have was := agree _ (.own .binding)
  simp only [Cell.Agree] at was
  have stands := agree _ .stands
  simp only [Cell.Agree] at stands
  refine ⟨rfl, fun c => ?_⟩
  cases c
  case running =>
    exact ⟨fun _ => by
      simp only [Cell.Agree, runningOf, State.setVariable, r1, r2, r3, r4, r5, r6, r7, contains_getD, was], fun h => absurd .running h⟩
  case binding x other =>
    by_cases here : target = x
    · subst here
      by_cases same : name = other
      · subst same
        exact ⟨fun _ => by simp [Cell.Agree, State.setVariable], fun h => absurd .binding h⟩
      · refine ⟨fun h => (by cases h; exact absurd rfl same), fun _ => ⟨?_, ?_⟩⟩ <;>
          simp [Cell.Agree, State.setVariable, Std.ExtTreeMap.getElem?_insert, same, binding_getD]
    · refine ⟨fun h => (by cases h; exact absurd rfl here), fun _ => ⟨?_, ?_⟩⟩ <;>
        simp [Cell.Agree, State.setVariable, Std.ExtTreeMap.getElem?_insert, here]
  case bound x =>
    by_cases here : target = x
    · subst here
      refine ⟨fun _ => by simp [Cell.Agree, State.setVariable], fun out => ?_⟩
      have inS : target ∈ s.scopeMap := Classical.byContradiction fun no => out (.bound no)
      have inS' : target ∈ s'.scopeMap := by
        rw [Std.ExtTreeMap.mem_iff_isSome_getElem?, stands, ← Std.ExtTreeMap.mem_iff_isSome_getElem?]; exact inS
      constructor <;> simp [Cell.Agree, State.setVariable, (holds _ atS).isSome inS, (holds _ atS').isSome inS']
    · refine ⟨fun h => (by cases h; exact absurd rfl here), fun _ => ⟨?_, ?_⟩⟩ <;>
        simp [Cell.Agree, State.setVariable, Std.ExtTreeMap.getElem?_insert, here]
  all_goals exact ⟨fun h => (nomatch h), fun _ => ⟨rfl, rfl⟩⟩

end Kernel.Proofs.Concurrency.Equal
