module

public import Kernel.Proofs.Concurrency.EqualUnits

/-! # Spike: two parallel Multi-Instance instances that each end at a Terminate End

The law holds two instances apart by their body alone (`Laws.Flow.Account.twin`), since both run the same elements. What
keeps one instance's removal off the other is where the two lie. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step

/-- **A removal that reaches no place of the other's work is apart from it, whatever either account exposes.** -/
theorem beyond_apart {program : Program} {bounded : Laws.Flow.Region → (Bridge.Place → Prop) → Prop} {own other : Laws.Flow.Account}
    {effect effect' : Bridge.Effect} (beyond : ∀ removed place, effect.removes removed → effect'.places place → ¬ removed place) :
    Bridge.ExposedApart program bounded own other effect effect' :=
  fun _ removed place _ removes _ places reached => absurd reached (beyond removed place removes places)

/-- `account` bounds every effect `whole` bounds, of those that name nothing another unit could take. -/
def Covers (program : Program) (whole account : Laws.Flow.Account) : Prop :=
  ∀ {bounded : Laws.Flow.Region → (Bridge.Place → Prop) → Prop} {effect : Bridge.Effect}, Bridge.Sound program bounded whole effect →
    (∀ used, ¬ effect.uses used) → Bridge.Sound program bounded account effect

/-- An instance a closure begins. -/
theorem instance_covers {program : Program} {account : Laws.Flow.Account} (body : Element) (loop : MultiInstance) (ends : Prop) :
    Covers program account (Laws.Flow.instances program body loop ends account) := fun sound useless =>
  { reads := sound.reads, writes := sound.writes, opens := sound.opens, ends := sound.ends
    uses := fun used held => absurd held (useless used)
    withdraws := fun removed removes =>
      let ⟨region, withdraws, within⟩ := sound.withdraws removed removes
      ⟨region, .inl withdraws, within⟩ }

/-- An instance a broadcast resumes. -/
theorem resumed_covers {program : Program} {account : Laws.Flow.Account} (taken : Laws.Flow.Thing → Prop) (body : Element) (loop : MultiInstance)
    (ends : Prop) : Covers program account (Laws.Flow.instances program body loop ends (account.startedBy taken)) := fun sound useless =>
  instance_covers body loop ends
    { reads := sound.reads, writes := sound.writes, opens := sound.opens, ends := sound.ends, withdraws := sound.withdraws
      uses := fun used held => absurd held (useless used) } useless

/-- **Two Terminate Ends of two instances of one parallel body commute, from the admission law**: the same element or two, in scope
occurrences neither of which lies within the other. -/
theorem terminate_instances_commute {ctx : Ctx} (law : Laws.Flow.Apart ctx.program) (unmarked : Unmarked ctx.program)
    (unconditional : ∀ id, Feature.Subscriptions.conditionOf? ctx id = none) {mechanism : QueuingMechanism}
    {unit unit' : Laws.Flow.WorkUnit} {left right : Laws.Flow.Account} (concurrent : Laws.Flow.Concurrent ctx.program mechanism left right)
    (covers : Covers ctx.program (unit.account ctx.program) left) (covers' : Covers ctx.program (unit'.account ctx.program) right)
    {f g : FlowId} {σ τ : ScopeOccurrenceId} {d e : ElementId} {header header' : Header} {payload payload' : EventPayload}
    (terminates : PlainTerminate ctx f σ d header payload) (terminates' : PlainTerminate ctx g τ e header' payload')
    {chain chain' : List ElementId} (walked : Laws.Flow.Walked ctx.program unit (.enters (.event header payload)) chain)
    (walked' : Laws.Flow.Walked ctx.program unit' (.enters (.event header' payload')) chain')
    {typeD typeE : String} (typedD : ctx.program.sourceType? d = some typeD) (typedE : ctx.program.sourceType? e = some typeE)
    {s t t' : State} (at_ : Settled ctx.program s) (called : CalledOnce s) {p q : UnitKey} {i j : Nat}
    (distinct : p.tokenUnit i ≠ q.tokenUnit j) (queued : s.queuedTokens[p.tokenUnit i]? = some (.flow f σ))
    (queued' : s.queuedTokens[q.tokenUnit j]? = some (.flow g τ)) {entry entry' : ScopeOccurrence} (found : s.scopeMap[σ]? = some entry)
    (found' : s.scopeMap[τ]? = some entry') (anchors : Removal.Anchors ctx.program (terminated header) entry)
    (anchors' : Removal.Anchors ctx.program (terminated header') entry') (beside : ¬ Laws.State.Within s σ τ) (beside' : ¬ Laws.State.Within s τ σ)
    (ran : tokenUnit Registry.hooks ctx (p.tokenUnit i) (.flow f σ) s = .ok t) (ran' : tokenUnit Registry.hooks ctx (q.tokenUnit j) (.flow g τ) s = .ok t') :
    (t.queuedTokens[q.tokenUnit j]? = some (.flow g τ) ∧ t'.queuedTokens[p.tokenUnit i]? = some (.flow f σ)) ∧
      ∃ x, tokenUnit Registry.hooks ctx (q.tokenUnit j) (.flow g τ) t = .ok x ∧ tokenUnit Registry.hooks ctx (p.tokenUnit i) (.flow f σ) t' = .ok x := by
  have unoffered := unoffered_of unconditional
  obtain ⟨fresh, unseeded⟩ := ran_fresh ran
  obtain ⟨fresh', unseeded'⟩ := ran_fresh ran'
  simp only [← unitRun_token] at ran ran' ⊢
  exact concurrent_commute (a := .token _ (.flow f σ)) (b := .token _ (.flow g τ)) law concurrent at_ distinct rfl rfl (shaped_token _ _ _) (shaped_token _ _ _) queued queued'
    (terminate_owed unmarked unoffered unseeded (absorbs_token ctx p i) terminates typedD at_ fresh found anchors queued)
    (terminate_owed unmarked unoffered unseeded' (absorbs_token ctx q j) terminates' typedE at_ fresh' found' anchors' queued')
    (fun _ => trivial) (fun _ => trivial) (fun _ _ => called)
    (covers (terminate_sound terminates.role walked at_.formed d found anchors) fun _ => id)
    (covers' (terminate_sound terminates'.role walked' at_.formed e found' anchors') fun _ => id)
    (beyond_apart fun _ _ removes places reached => by cases removes; cases places; exact beside' reached.1)
    (beyond_apart fun _ _ removes places reached => by cases removes; cases places; exact beside reached.1) ran ran'

end Kernel.Proofs.Concurrency.Equal
