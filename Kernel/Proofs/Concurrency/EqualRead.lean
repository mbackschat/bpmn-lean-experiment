module

public import Kernel.Proofs.Concurrency.EqualBound
public import Kernel.Proofs.Concurrency.EqualHook
public import Kernel.Laws.IL.Reads
public import Kernel.Laws.Hooks
import all Kernel.State
import all Kernel.Hooks
import all Kernel.Laws.IL.Reads

/-! # Spike: from the names a text declares to the cells an evaluation reads

`ReadsAt base names` are the cells an evaluation from `base` reads of which the account says `names`: the chain of scope
occurrences, and in each the bindings of the names the set holds, every binding for a set of every name.
`visible_sameAt` turns agreement on them into `Laws.IL.SameAt`, which the features' evaluation laws take. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Laws.State
open Kernel.Laws.IL (SameAt)

/-- The cells an evaluation from `base` reads that reads the names `names`. -/
inductive ReadsAt (base : ScopeOccurrenceId) (names : NameSet) : Cell → Prop where
  | scope {x} : Above base x → ReadsAt base names (.scope x)
  | binding {x name} : Above base x → Laws.IL.Holds names name → ReadsAt base names (.binding x name)

theorem ReadsAt.mono {base : ScopeOccurrenceId} {fewer names : NameSet} {c : Cell}
    (covers : ∀ name, Laws.IL.Holds fewer name → Laws.IL.Holds names name) (reads : ReadsAt base fewer c) : ReadsAt base names c := by
  cases reads with
  | scope above => exact .scope above
  | binding above held => exact .binding above (covers _ held)

/-- A name's first entry in a map listed in key order, some names hidden, is the map's own entry. -/
theorem find_filter_toList (m : Variables) (shown : String → Bool) (name : String) :
    (m.toList.filter fun entry => shown entry.1).find? (·.1 == name) = if shown name then (m[name]?).map (name, ·) else none := by
  rw [List.find?_filter]
  simp only [Bool.decide_and, Bool.decide_eq_true]
  by_cases visible : shown name = true
  · simp only [visible, ite_true]
    cases held : m[name]? with
    | none =>
      refine List.find?_eq_none.mpr fun entry inside => ?_
      have found := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (show (entry.1, entry.2) ∈ m.toList from inside)
      simp only [Bool.and_eq_true, beq_iff_eq, not_and]
      rintro - same
      rw [same, held] at found; cases found
    | some value =>
      have inside : (name, value) ∈ m.toList := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr held
      have some_ : (m.toList.find? fun entry => shown entry.1 && entry.1 == name).isSome = true :=
        List.find?_isSome.mpr ⟨_, inside, by simp [visible]⟩
      obtain ⟨entry, hit⟩ := Option.isSome_iff_exists.mp some_
      have named := List.find?_some hit
      have found := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (show (entry.1, entry.2) ∈ m.toList from List.mem_of_find?_eq_some hit)
      simp only [Bool.and_eq_true, beq_iff_eq] at named
      rw [named.2, held] at found
      rw [hit, Option.map_some]
      exact congrArg some (Prod.ext named.2 (Option.some.inj found).symm)
  · simp only [visible, Bool.false_eq_true, ite_false]
    refine List.find?_eq_none.mpr fun entry _ => ?_
    simp only [Bool.and_eq_true, beq_iff_eq, not_and]
    intro shows same
    exact visible (same ▸ shows)

/-- The same names in two frames: what each frame of a chain gives an evaluation of `names`. -/
theorem frame_sameAt {program : Program} {names : NameSet} {x : ScopeOccurrenceId} {s s' : State}
    (found : s'.scopeOf? x = s.scopeOf? x) (agree : ∀ name, Laws.IL.Holds names name → (Cell.binding x name).Agree s s') :
    SameAt names (s.frame program x) (s'.frame program x) := by
  have shows : s'.shows program x = s.shows program x := by
    funext name; simp only [State.shows, found]
  refine ⟨fun every => ?_, fun name held => ?_⟩
  · simp only [State.frame, State.ownVariables, shows, frame_ext fun name => agree name (.inl every)]
  · have at_ := agree name held
    simp only [Cell.Agree] at at_
    simp only [State.frame, State.ownVariables, shows]
    rw [find_filter_toList _ (s.shows program x), find_filter_toList _ (s.shows program x), binding_getD, binding_getD, at_]

/-- **Agreement on the declared names of the chain is reading alike at them.** For a set of every name the hypothesis asks
every binding of every scope occurrence of the chain, and the conclusion is equal lists. -/
theorem visible_sameAt {program : Program} {base : ScopeOccurrenceId} {names : NameSet} {s s' : State}
    (agree : ∀ c, ReadsAt base names c → c.Agree s s') : SameAt names (s.visible program base) (s'.visible program base) := by
  have found : ∀ x, Above base x → s'.scopeOf? x = s.scopeOf? x := fun x above => by
    have := agree _ (.scope above)
    simp only [Cell.Agree] at this
    simp only [State.scopeOf?, this]
  have frame : ∀ x, Above base x → SameAt names (s.frame program x) (s'.frame program x) := fun x above =>
    frame_sameAt (found x above) fun name held => agree _ (.binding above held)
  have walk : ∀ segments (x : ScopeOccurrenceId) (same : x.segments = segments), Above base x →
      SameAt names (State.visible.go s program segments x same) (State.visible.go s' program segments x same) := by
    intro segments
    induction segments with
    | nil =>
      intro x same above
      have : x = State.root := ScopeOccurrenceId.ext (by simp [same, State.root, ScopeOccurrenceId.ofSegments_segments])
      subst this
      simp only [State.visible.go]
      exact frame _ above
    | cons segment rest ih =>
      intro x same above
      have up : Above base (x.up same) := List.IsSuffix.trans ⟨[segment], by simp [same]⟩ above
      have next := ih (x.up same) rfl up
      simp only [State.visible.go, State.calledRoot, State.stands, found x above]
      refine Laws.Hooks.sameAt_append (frame x above) ?_
      by_cases called : ((s.scopeOf? x).bind fun x => x.calledInstance).isSome = true
      · simp only [called, ite_true]; exact .refl _ _
      · by_cases stands : (s.scopeOf? x).isSome = true
        · simp only [called, stands, ite_true, ite_false, Bool.false_eq_true]; exact next
        · simp only [called, stands, ite_false, Bool.false_eq_true]; exact .refl _ _
  exact walk _ _ rfl (List.suffix_refl _)

/-- The cells of a whole evaluation: what it reads at the declared names, and the clock. -/
inductive EvalAt (scope : ScopeOccurrenceId) (names : NameSet) : Cell → Prop where
  | seen {c} : ReadsAt scope names c → EvalAt scope names c
  | clock : EvalAt scope names .clock

/-- The evaluation context of the second state is the first's with variables that read alike, the form
`Laws.Hooks.Declared` takes. -/
theorem evalContext_sameAt {program : Program} {scope : ScopeOccurrenceId} {names : NameSet} {s s' : State}
    (agree : ∀ c, EvalAt scope names c → c.Agree s s') :
    ∃ variables, s'.evalContext program scope = { s.evalContext program scope with variables } ∧
      SameAt names (s.evalContext program scope).variables variables := by
  have clock := agree _ .clock
  simp only [Cell.Agree] at clock
  refine ⟨s'.visible program scope, ?_, ?_⟩
  · simp only [State.evalContext, clock]
  · simpa only [State.evalContext] using visible_sameAt (program := program) fun c reads => agree c (.seen reads)

/-- **A set of every name needs every shown binding**: at the root, equal lists force each shown binding to agree, so no
smaller footprint carries an evaluation whose account is every name. -/
theorem visible_every_needs {program : Program} {s s' : State} (same : SameAt { all := true } (s.visible program State.root)
    (s'.visible program State.root)) {name : String} (shown : s.shows program State.root name = true)
    (shown' : s'.shows program State.root name = true) : (Cell.binding State.root name).Agree s s' := by
  have top : ∀ t : State, t.visible program State.root = t.frame program State.root := fun t => by
    unfold State.visible
    have walk : ∀ segments (x : ScopeOccurrenceId) (same : x.segments = segments), segments = [] →
        State.visible.go t program segments x same = t.frame program State.root := by
      rintro _ x same rfl; simp only [State.visible.go]
    exact walk _ _ rfl (by simp [State.root, ScopeOccurrenceId.ofSegments_segments])
  have at_ := same.named name (.inl rfl)
  rw [top, top, State.frame, State.frame, State.ownVariables, State.ownVariables, find_filter_toList _ (s'.shows program State.root),
    find_filter_toList _ (s.shows program State.root), shown, shown', binding_getD, binding_getD] at at_
  simp only [ite_true] at at_
  simp only [Cell.Agree]
  exact Option.map_injective (fun _ _ h => (Prod.mk.inj h).2) at_

/-- A map listed in key order: a name's first entry is the map's own. -/
theorem find_toList (m : Variables) (name : String) : m.toList.find? (·.1 == name) = (m[name]?).map (name, ·) := by
  have listed := find_filter_toList m (fun _ => true) name
  rw [List.filter_eq_self.mpr fun _ _ => rfl] at listed
  simpa only [ite_true] using listed

/-- **The unfiltered own map reads alike** at the names whose bindings agree: unlike `frame_sameAt`, no flag hides a
name, and a scope occurrence without a map reads as an empty one (`State.ownVariables`), so the bindings settle it. -/
theorem ownVariables_sameAt {names : NameSet} {x : ScopeOccurrenceId} {s s' : State}
    (agree : ∀ name, Laws.IL.Holds names name → (Cell.binding x name).Agree s s') :
    SameAt names (s.ownVariables x) (s'.ownVariables x) := by
  have at_ : ∀ name, Laws.IL.Holds names name → (s'.variables.getD x ∅)[name]? = (s.variables.getD x ∅)[name]? := by
    intro name held
    have one := agree name held
    simp only [Cell.Agree] at one
    rw [binding_getD, binding_getD, one]
  refine ⟨fun every => ?_, fun name held => ?_⟩
  · have same : s'.variables.getD x ∅ = s.variables.getD x ∅ :=
      Std.ExtTreeMap.ext_getElem? fun name => at_ name (Laws.IL.holds_iff.mpr (.inl every))
    simp only [State.ownVariables, same]
  · simp only [State.ownVariables]
    rw [find_toList, find_toList, at_ name held]

/-- A signal changes no cell but the running micro-step's. -/
theorem signal_agree (c : Cell) (s : State) (signal : Signal) (other : c ≠ .running) : c.Agree s (s.signal signal) := by
  cases c <;> first | exact absurd rfl other | rfl

/-- The same signal on states whose running micro-steps agree leaves them agreeing. -/
theorem signal_running {s s' : State} {signal : Signal} (run : Cell.running.Agree s s') :
    Cell.running.Agree (s.signal signal) (s'.signal signal) := by
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run ⊢
  obtain ⟨r1, r2, r3, rest⟩ := run
  obtain ⟨r4, r5, r6, r7⟩ := rest
  simp [State.signal, r1, r2, r3, r4, r5, r6, r7]

/-- A signal leaves what the idle gate's cascade reads (`Tells`): busy counts, scope occurrences and queued tokens. -/
theorem signal_kept (s : State) (signal : Signal) :
    (s.signal signal).idle = s.idle ∧ (s.signal signal).scopes = s.scopes ∧ (s.signal signal).queuedTokens = s.queuedTokens :=
  ⟨Kernel.Laws.State.idle_congr rfl, Kernel.Laws.State.scopes_congr rfl, rfl⟩

end Kernel.Proofs.Concurrency.Equal
