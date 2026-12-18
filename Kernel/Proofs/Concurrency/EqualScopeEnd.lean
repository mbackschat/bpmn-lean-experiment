module

public import Kernel.Proofs.Concurrency.EqualSound
public import Kernel.Laws.Scopes

/-! # Spike: the heavy `HookSound` clause filled end to end, an idle Scope's completion

`Feature.Scopes.completeScope` reads the outputs of the Scope from its own variables and the chain of its parent, the
clock, and, when its end ends the instance, the Error the handler handled; it writes only the running micro-step's
batch (`Laws.Scopes.completeScope_eq`). What it reads of the variables is the names its outputs' sources name
(`Declared`), which is what the Scope's own footprint reads, so the effect lies within the account of every unit whose
walk completes the Scope. The fill reads the body through laws alone; the clause of the registered hooks is assembled in
`EqualRegistered`. Nothing executable imports this module. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Laws.Flow Kernel.Proofs.Concurrency.Bridge
open Kernel.Laws.IL (SameAt)
open Kernel.Laws.Hooks (Declared)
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
  unfold scopeOutputs
  rw [clock]
  exact Laws.Hooks.requireMappingsWith_outputReads declared own outer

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
  simp only [Cell.Agree] at handled
  unfold scopeEnded
  rw [handled]
  split
  · exact signal_running (signal_running run)
  · exact signal_running run

/-- The completion leaves what the idle gate's cascade reads (`Tells`). -/
theorem scopeEnded_kept (ctx : Ctx) (payload : ScopePayload) (owner : Occurrence) (s : State) (outputs : List (String × Value)) :
    (scopeEnded ctx payload owner s outputs).idle = s.idle ∧ (scopeEnded ctx payload owner s outputs).scopes = s.scopes ∧
      (scopeEnded ctx payload owner s outputs).queuedTokens = s.queuedTokens := by
  unfold scopeEnded
  split
  · obtain ⟨i1, s1, q1⟩ := signal_kept s (.complete owner.id .outgoing outputs .outward)
    obtain ⟨i2, s2, q2⟩ := signal_kept (s.signal (.complete owner.id .outgoing outputs .outward))
      (match s.handledError with
        | some failure => .endInstance .failed (some failure)
        | none => .endInstance .terminated none)
    exact ⟨i2.trans i1, s2.trans s1, q2.trans q1⟩
  · exact signal_kept s _

/-- An idle Scope's completion is bound at the Scope, from a state where its scope occurrence and its parent stand. -/
theorem scopeEnd_bound {Holds : Program → State → Prop} {bounded : State → Region → (Place → Prop) → Prop} {ctx : Ctx}
    (declared : Declared ctx) (header : Header) (payload : ScopePayload) (scope : ScopeOccurrence) (owner : Occurrence)
    {s : State} (stands : scope.id ∈ s.scopeMap) (parents : ∀ parent, scope.parent = some parent → parent ∈ s.scopeMap) :
    HookBound ctx.program (Holds ctx.program) bounded (Completes ctx.program (.scope header payload)) NoExtra
      (asStep (Feature.Scopes.completeScope ctx header payload scope owner)) s := by
  let names := mappingReads payload.envelope.outputs
  refine ⟨scopeEndEffect header scope names, ⟨fun c => Owns s.issuing c ∨ ScopeCells scope names c, Owns s.issuing⟩,
    { localAt := ?_, failsAt := ?_, told := ⟨fun c owned => .own owned, fun c read => ?_⟩, meets := trivial, tells := ?_,
      sound := fun unit reaching => ⟨?_, ?_⟩ }⟩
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
      obtain ⟨idle, scopes, tokens⟩ := scopeEnded_kept ctx payload owner s made
      refine ⟨fun x was busy => ?_, fun x member => .inl ⟨x, scopes ▸ member, rfl, rfl⟩, fun key token queued => .inl (tokens ▸ queued)⟩
      rw [idle, was] at busy
      cases busy
  · obtain ⟨tag, walked⟩ := reaching
    refine { reads := fun cell read => ⟨runFootprint ctx.program (.scope header payload),
              ⟨.completes _, tag, walked, .inl rfl⟩, ?_⟩,
             writes := fun _ written => written.elim, opens := fun _ opened => opened.elim,
             uses := fun _ used => used.elim, ends := fun _ ended => ended.elim, withdraws := fun _ removes => removes.elim }
    exact Laws.IL.holds_iff.mp (Laws.IL.footprint_outputs (Laws.IL.envelope?_scope header payload) read.2)
  · obtain ⟨tag, walked⟩ := reaching
    intro place placed
    rcases placed with rfl | ⟨_, _, rfl⟩ <;> exact .inl (.inr (.inl ⟨_, tag, by rw [Laws.IL.header_scope], walked⟩))

end Kernel.Proofs.Concurrency.Equal
