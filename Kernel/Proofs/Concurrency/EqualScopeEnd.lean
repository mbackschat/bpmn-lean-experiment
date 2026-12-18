module

public import Kernel.Proofs.Concurrency.EqualLink
import all Kernel.State
import all Kernel.Hooks
import all Kernel.IL.Footprint

/-! # Spike: the heavy `HookSound` clause filled end to end, an idle Scope's completion

`Feature.Scopes.completeScope` reads the outputs of the Scope from its own variables and the chain of its parent, the
clock, and, when its end ends the instance, the Error the handler handled; it writes only the running micro-step's
batch. What it reads of the variables is the names its outputs' sources name (`Declared`), which is what the Scope's own
footprint reads, so the effect lies within the account of every unit whose walk completes the Scope. Nothing executable
imports this module. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Laws.Flow Kernel.Proofs.Concurrency.Bridge
open Kernel.Laws.IL (SameAt)
open Kernel.Laws.Hooks (Declared)

/-! ## Reading the same -/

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

/-- **Mappings read alike** where every context they read differs from another only in variables that agree at the
names their sources name: the twin of `completionOutputs_reads` for any reading. -/
theorem evaluateMappingsWith_reads {ctx : Ctx} (declared : Declared ctx) {mappings : List Mapping}
    {reads reads' : List (String × Value) → EvalContext}
    (same : ∀ made, reads' made = { reads made with variables := (reads' made).variables } ∧
      SameAt (mappingReads mappings) (reads made).variables (reads' made).variables) :
    ctx.evaluateMappingsWith reads' mappings = ctx.evaluateMappingsWith reads mappings := by
  unfold Ctx.evaluateMappingsWith
  rw [Laws.Hooks.foldlM_congr fun mapping inside made => ?_]
  obtain ⟨made, available⟩ := made
  have source : ctx.evaluateSource (reads' made) mapping.source = ctx.evaluateSource (reads made) mapping.source := by
    rw [(same made).1]
    exact Laws.Hooks.evaluateSource_reads declared ((same made).2.mapping inside)
  dsimp only
  rw [source]

/-! ## The completion's outputs -/

open Kernel.Laws.Scopes (scopeOutputs scopeEnded completeScope_eq)

/-- The names the outputs read, a variable's place: the Scope's own map or one of its parent's chain. -/
def ScopeReads (scope : ScopeOccurrence) (names : NameSet) (cell : ScopeOccurrenceId × String) : Prop :=
  (cell.1 = scope.id ∨ ∃ parent, scope.parent = some parent ∧ Above parent cell.1) ∧ Laws.IL.Holds names cell.2

/-- The cells the completion reads, beside its own: the clock, the handled Error, its own map at the names, and its
parent's chain at them. -/
def ScopeCells (scope : ScopeOccurrence) (names : NameSet) (c : Cell) : Prop :=
  c = .clock ∨ c = .handledError ∨ (∃ name, c = .binding scope.id name ∧ Laws.IL.Holds names name) ∨
    ∃ parent, scope.parent = some parent ∧ ReadsAt parent names c

theorem scopeOutputs_reads {ctx : Ctx} (declared : Declared ctx) {payload : ScopePayload} {scope : ScopeOccurrence}
    {s s' : State} (agree : ∀ c, ScopeCells scope (mappingReads payload.envelope.outputs) c → c.Agree s s') :
    scopeOutputs ctx payload scope s' = scopeOutputs ctx payload scope s := by
  have clock := agree _ (.inl rfl)
  simp only [Cell.Agree] at clock
  have own := ownVariables_sameAt (x := scope.id) fun name held => agree _ (.inr (.inr (.inl ⟨name, rfl, held⟩)))
  have outer : SameAt (mappingReads payload.envelope.outputs) ((scope.parent.map (s.visible ctx.program)).getD [])
      ((scope.parent.map (s'.visible ctx.program)).getD []) := by
    cases parent : scope.parent with
    | none => exact SameAt.refl _ _
    | some p => exact visible_sameAt fun c reads => agree c (.inr (.inr (.inr ⟨p, parent, reads⟩)))
  unfold scopeOutputs Ctx.requireMappingsWith
  rw [clock, evaluateMappingsWith_reads declared fun made => ?_]
  unfold Ctx.outputReads
  cases ctx.program.options.outputContext with
  | submission => exact ⟨rfl, sameAt_append (sameAt_append (SameAt.refl _ _) own) outer⟩
  | activityScope =>
    exact ⟨rfl, sameAt_append (sameAt_append (sameAt_append (sameAt_append (SameAt.refl _ _) own) (SameAt.refl _ _))
      (SameAt.refl _ _)) outer⟩

/-! ## The bound -/

/-- What an idle Scope's completion does, in the law's vocabulary: read the names its outputs name where they stand, at
its own scope occurrence and its parent's, and place its work there. -/
def scopeEndEffect (header : Header) (scope : ScopeOccurrence) (names : NameSet) : Effect where
  opens _ := False
  uses _ := False
  ends _ := False
  reads cell := ScopeReads scope names cell
  writes _ := False
  removes _ := False
  places place := place = ⟨scope.id, header.id⟩ ∨ ∃ parent, scope.parent = some parent ∧ place = ⟨parent, header.id⟩

theorem scopeEnded_agree (ctx : Ctx) (payload : ScopePayload) (owner : Occurrence) (s : State)
    (outputs : List (String × Value)) (c : Cell) (other : c ≠ .running) : c.Agree s (scopeEnded ctx payload owner s outputs) := by
  unfold scopeEnded
  split
  · exact (signal_agree c s _ other).trans (signal_agree c _ _ other)
  · exact signal_agree c s _ other

theorem scopeEnded_running {ctx : Ctx} {payload : ScopePayload} {owner : Occurrence} {s s' : State}
    {outputs : List (String × Value)} (run : Cell.running.Agree s s') (handled : Cell.handledError.Agree s s') :
    Cell.running.Agree (scopeEnded ctx payload owner s outputs) (scopeEnded ctx payload owner s' outputs) := by
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run handled ⊢
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  unfold scopeEnded
  split <;> simp [State.signal, r1, r2, r3, r4, r5, r6, r7, handled]

/-- An idle Scope's completion is bound at the Scope, from a state where its scope occurrence and its parent stand. -/
theorem scopeEnd_bound {Holds : Program → State → Prop} {bounded : State → Region → (Place → Prop) → Prop} {ctx : Ctx}
    (declared : Declared ctx) (header : Header) (payload : ScopePayload) (scope : ScopeOccurrence) (owner : Occurrence)
    {s : State} (stands : scope.id ∈ s.scopeMap) (parents : ∀ parent, scope.parent = some parent → parent ∈ s.scopeMap) :
    HookBound ctx.program (Holds ctx.program) bounded (Completes ctx.program (.scope header payload)) NoExtra
      (asStep (Feature.Scopes.completeScope ctx header payload scope owner)) s := by
  let names := mappingReads payload.envelope.outputs
  refine ⟨scopeEndEffect header scope names, ⟨fun c => Owns s.issuing c ∨ ScopeCells scope names c, Owns s.issuing⟩,
    ?_, ?_, ⟨fun c owned => .own owned, fun c read => ?_⟩, trivial, ?_, fun unit reaching => ⟨?_, ?_⟩⟩
  · intro s' _ agree t a ran
    have outputs := scopeOutputs_reads declared (s := s) (s' := s') fun c cells => agree c (.inr cells)
    have handled := agree _ (.inr (.inr (.inl rfl)))
    simp only [asStep, completeScope_eq] at ran ⊢
    rw [outputs]
    cases found : scopeOutputs ctx payload scope s with
    | error e => simp [found, Except.map] at ran
    | ok made =>
      simp only [found, Except.map, Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, -⟩ := ran
      cases a
      refine ⟨scopeEnded ctx payload owner s' made, rfl, fun c => ⟨fun owned _ => ?_, fun unowned => ?_⟩⟩
      · by_cases running : c = .running
        · subst running
          have keep : Cell.running.Agree (scopeEnded ctx payload owner s made) (scopeEnded ctx payload owner s' made) :=
            scopeEnded_running (agree _ (.inl .running)) handled
          exact keep
        · exact (scopeEnded_agree ctx payload owner s made c running).symm.trans
            ((agree c (.inl owned)).trans (scopeEnded_agree ctx payload owner s' made c running))
      · have other : c ≠ .running := fun same => unowned (same ▸ .running)
        exact ⟨scopeEnded_agree ctx payload owner s made c other, scopeEnded_agree ctx payload owner s' made c other⟩
  · intro s' _ agree e ran
    have outputs := scopeOutputs_reads declared (s := s) (s' := s') fun c cells => agree c (.inr cells)
    simp only [asStep, completeScope_eq] at ran ⊢
    rw [outputs]
    cases found : scopeOutputs ctx payload scope s with
    | error e' => exact ⟨e', by simp [Except.map]⟩
    | ok made => simp [found, Except.map] at ran
  · rcases read with owned | rfl | rfl | ⟨name, rfl, held⟩ | ⟨parent, link, reads⟩
    · exact .own owned
    · exact .clock
    · exact .handledError (place := ⟨scope.id, header.id⟩) (.inl rfl) stands
    · exact .binding stands (List.suffix_refl _) ⟨.inl rfl, held⟩
    · cases reads with
      | scope above => exact .placed (place := ⟨parent, header.id⟩) (.inr ⟨parent, link, rfl⟩) (parents parent link) (.scope above)
      | binding above held => exact .binding (parents parent link) above ⟨.inr ⟨parent, link, above⟩, held⟩
  · intro after a ran
    simp only [asStep, completeScope_eq] at ran
    cases found : scopeOutputs ctx payload scope s with
    | error e => simp [found, Except.map] at ran
    | ok made =>
      simp only [found, Except.map, Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, -⟩ := ran
      refine ⟨fun x idle busy => ?_, fun x member => .inl ⟨x, ?_, rfl, rfl⟩, fun key token queued => .inl ?_⟩
      · unfold scopeEnded at busy
        split at busy <;> simp [State.signal, State.idle] at idle busy <;> rw [idle] at busy <;> exact absurd busy (by decide)
      · unfold scopeEnded; split <;> simpa [State.signal] using member
      · unfold scopeEnded; split <;> simpa [State.signal] using queued
  · obtain ⟨tag, walked⟩ := reaching
    refine { reads := fun cell read => ⟨runFootprint ctx.program (.scope header payload),
              ⟨.completes _, tag, walked, .inl rfl⟩, ?_⟩,
             writes := fun _ written => written.elim, opens := fun _ opened => opened.elim,
             uses := fun _ used => used.elim, ends := fun _ ended => ended.elim, withdraws := fun _ removes => removes.elim }
    have held := read.2
    simp only [runFootprint, footprint, Laws.IL.envelope?_scope, Option.map_some, Option.getD_some]
    exact Laws.IL.NameSet.union_holds_iff.mpr (.inl (Laws.IL.NameSet.union_holds_iff.mpr (.inr (Laws.IL.holds_iff.mp held))))
  · obtain ⟨tag, walked⟩ := reaching
    intro place placed
    rcases placed with rfl | ⟨_, _, rfl⟩ <;> exact .inl (.inr (.inl ⟨_, tag, by rw [Laws.IL.header_scope], walked⟩))

/-- **The clause `HookSound.completeScope` of the registered hooks.** -/
theorem completeScope_bound {Holds : Program → State → Prop} {bounded : State → Region → (Place → Prop) → Prop} (ctx : Ctx)
    (header : Header) (payload : ScopePayload) (scope : ScopeOccurrence) (owner : Occurrence) (s : State)
    (declared : Declared ctx) (_ : Holds ctx.program s) (stands : scope.id ∈ s.scopeMap)
    (parents : ∀ parent, scope.parent = some parent → parent ∈ s.scopeMap) :
    HookBound ctx.program (Holds ctx.program) bounded (Completes ctx.program (.scope header payload)) NoExtra
      (asStep (Registry.hooks.completeScope ctx header payload scope owner)) s := by
  rw [Laws.Registry.hooks_completeScope]
  exact scopeEnd_bound declared header payload scope owner stands parents

end Kernel.Proofs.Concurrency.Equal
