module

public import Kernel.Proofs.Concurrency.EqualCatch
public import Kernel.Proofs.Concurrency.EqualThrow
public import Kernel.Proofs.Concurrency.EqualTerminate

/-! # Spike: two units of a concurrent pair, read off each unit's own facts -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

variable {source source' : Option FlowSource}

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step
open Kernel.Laws.Hooks (Declared)

/-- The registry runs a catch by the subscriptions feature. -/
theorem registered_binds : Binds Registry.hooks := ⟨Laws.Registry.hooks_openCatch, Laws.Registry.hooks_enterEvent, Laws.Registry.hooks_behaveCatch⟩

/-- **A Signal throw and a catch that begin concurrently commute on the registered hooks, from the admission law.** Of an
`Apart` program, two queued tokens whose units of work the law holds concurrent, the one running into a Signal throw and the other into a catch: each stays enabled after the other, and the two orders end in one
state. -/
theorem throw_catch_commute {ctx : Ctx} (declared : Declared ctx) (law : Laws.Flow.Apart ctx.program) (unmarked : Unmarked ctx.program)
    (unconditional : ∀ id, Feature.Subscriptions.conditionOf? ctx id = none) (silent : Unlistened ctx) {mechanism : QueuingMechanism}
    {unit unit' : Laws.Flow.WorkUnit} (concurrent : Laws.Flow.Concurrent ctx.program mechanism (unit.account ctx.program) (unit'.account ctx.program))
    {f g : FlowId} {d e : ElementId} {header header' : Header} {payload payload' : EventPayload} {record : SignalThrow} {out : FlowId}
    {subscription : Subscription} (throws : PlainThrow ctx f d header payload record out) (catches : PlainCatch ctx g e header' payload' subscription)
    {chain chain' : List ElementId} (walked : Laws.Flow.Walked ctx.program unit (.enters (.event header payload)) chain)
    (runs : ¬ Laws.Flow.Stops unit.walk (.event header payload)) (walked' : Laws.Flow.Walked ctx.program unit' (.enters (.event header' payload')) chain')
    {typeD typeE : String} (typedD : ctx.program.sourceType? d = some typeD) (typedE : ctx.program.sourceType? e = some typeE)
    {s t t' : State} (at_ : Settled ctx.program s) {p q : UnitKey} {i j : Nat}
    (distinct : p.tokenUnit i ≠ q.tokenUnit j) {σ τ : ScopeOccurrenceId} (queued : s.queuedTokens[p.tokenUnit i]? = some (.flow f σ source))
    (queued' : s.queuedTokens[q.tokenUnit j]? = some (.flow g τ source'))
    (ran : tokenUnit Registry.hooks ctx (p.tokenUnit i) (.flow f σ source) s = .ok t) (ran' : tokenUnit Registry.hooks ctx (q.tokenUnit j) (.flow g τ source') s = .ok t') :
    (t.queuedTokens[q.tokenUnit j]? = some (.flow g τ source') ∧ t'.queuedTokens[p.tokenUnit i]? = some (.flow f σ source)) ∧
      ∃ x, tokenUnit Registry.hooks ctx (q.tokenUnit j) (.flow g τ source') t = .ok x ∧ tokenUnit Registry.hooks ctx (p.tokenUnit i) (.flow f σ source) t' = .ok x := by
  have unoffered := unoffered_of unconditional
  obtain ⟨fresh, unseeded⟩ := ran_fresh ran
  obtain ⟨fresh', unseeded'⟩ := ran_fresh ran'
  have idle : ¬ ∃ base, Reaches ctx.program s (throwEffect ctx σ d (beginReads ctx.program (.event header payload)) record s) base := fun ⟨_, _, _, _, _, h, _⟩ => h
  have idle' : ¬ ∃ base, Reaches ctx.program s (catchEffect τ e (armingReads subscription.trigger)) base := fun ⟨_, _, _, _, _, h, _⟩ => h
  simp only [← unitRun_token] at ran ran' ⊢
  exact concurrent_commute (a := .token _ (.flow f σ source)) (b := .token _ (.flow g τ source')) law concurrent (bounded := fun _ _ => True) at_ distinct rfl rfl (shaped_token _ _ _) (shaped_token _ _ _) queued queued'
    (throw_owed declared unmarked unoffered unseeded (absorbs_token ctx p i) throws typedD at_ fresh (queued_stands at_.formed queued) silent)
    (catch_owed registered_binds tokenUnit_formed declared unmarked unoffered silent.silentAt unseeded' catches typedE at_ fresh' queued')
    idle' (fun h => (idle h).elim) (fun h => (idle h).elim)
    (throw_sound throws.role walked runs σ d s) (catch_sound catches.role walked' (Laws.IL.element?_header catches.found) τ)
    (fun _ _ _ _ removes => removes.elim) (fun _ _ _ _ removes => removes.elim) ran ran'

/-- **A Terminate End and a catch that begin concurrently commute on the registered hooks, from the admission law.** The law
keeps the catch's element out of the region the Terminate End removes, so its token lies outside the scope occurrence that is
cleared; neither order makes the other's unit stale, and the two end in one state. -/
theorem terminate_catch_commute {ctx : Ctx} (declared : Declared ctx) (law : Laws.Flow.Apart ctx.program) (unmarked : Unmarked ctx.program)
    (unconditional : ∀ id, Feature.Subscriptions.conditionOf? ctx id = none) (silent : Unlistened ctx) (il : Laws.IL.ILNested ctx.program) {mechanism : QueuingMechanism}
    {unit unit' : Laws.Flow.WorkUnit} (concurrent : Laws.Flow.Concurrent ctx.program mechanism (unit.account ctx.program) (unit'.account ctx.program))
    {f g : FlowId} {σ τ : ScopeOccurrenceId} {d e : ElementId} {header header' : Header} {payload payload' : EventPayload} {subscription : Subscription}
    (terminates : PlainTerminate ctx f σ d header payload) (catches : PlainCatch ctx g e header' payload' subscription)
    {chain : List ElementId} (walked : Laws.Flow.Walked ctx.program unit (.enters (.event header payload)) chain)
    (shared : Laws.Flow.Shared ctx.program unit' (.enters (.event header' payload')))
    {typeD typeE : String} (typedD : ctx.program.sourceType? d = some typeD) (typedE : ctx.program.sourceType? e = some typeE)
    {s t t' : State} (at_ : Settled ctx.program s) (nests : Nests ctx.program s) {p q : UnitKey} {i j : Nat}
    (distinct : p.tokenUnit i ≠ q.tokenUnit j) (queued : s.queuedTokens[p.tokenUnit i]? = some (.flow f σ source))
    (queued' : s.queuedTokens[q.tokenUnit j]? = some (.flow g τ source')) {entry : ScopeOccurrence} (found : s.scopeMap[σ]? = some entry)
    (anchors : Removal.Anchors ctx.program (terminated header) entry)
    (ran : tokenUnit Registry.hooks ctx (p.tokenUnit i) (.flow f σ source) s = .ok t) (ran' : tokenUnit Registry.hooks ctx (q.tokenUnit j) (.flow g τ source') s = .ok t') :
    (t.queuedTokens[q.tokenUnit j]? = some (.flow g τ source') ∧ t'.queuedTokens[p.tokenUnit i]? = some (.flow f σ source)) ∧
      ∃ x, tokenUnit Registry.hooks ctx (q.tokenUnit j) (.flow g τ source') t = .ok x ∧ tokenUnit Registry.hooks ctx (p.tokenUnit i) (.flow f σ source) t' = .ok x := by
  have unoffered := unoffered_of unconditional
  obtain ⟨fresh, unseeded⟩ := ran_fresh ran
  obtain ⟨fresh', unseeded'⟩ := ran_fresh ran'
  have idle : ¬ ∃ base, Reaches ctx.program s (catchEffect τ e (armingReads subscription.trigger)) base := fun ⟨_, _, _, _, _, h, _⟩ => h
  simp only [← unitRun_token] at ran ran' ⊢
  exact concurrent_commute (a := .token _ (.flow f σ source)) (b := .token _ (.flow g τ source')) law concurrent at_ distinct rfl rfl (shaped_token _ _ _) (shaped_token _ _ _) queued queued'
    (terminate_owed unmarked unoffered silent unseeded (absorbs_token ctx p i) terminates typedD at_ fresh found anchors queued)
    (catch_owed registered_binds tokenUnit_formed declared unmarked unoffered silent.silentAt unseeded' catches typedE at_ fresh' queued')
    (fun _ => trivial) (fun _ => trivial) (fun _ h => (idle h).elim)
    (terminate_sound terminates.role walked at_.formed d found anchors) (catch_sound catches.role shared (Laws.IL.element?_header catches.found) τ)
    (exposed_apart il nests.1 at_.formed (token_exposes catches.target catches.found shared at_.formed nests queued' fun _ h => h))
    (fun _ _ _ _ removes => removes.elim) ran ran'

/-- **Two Terminate Ends that run concurrently commute on the registered hooks, from the admission law.** The law keeps each
out of the region the other removes, so the two scope occurrences they clear lie apart, and every entry the two clear, the
compensation registry's included, lies within one of them alone. -/
theorem terminate_terminate_commute {ctx : Ctx} (law : Laws.Flow.Apart ctx.program) (unmarked : Unmarked ctx.program)
    (unconditional : ∀ id, Feature.Subscriptions.conditionOf? ctx id = none) (silent : Unlistened ctx) (il : Laws.IL.ILNested ctx.program) {mechanism : QueuingMechanism}
    {unit unit' : Laws.Flow.WorkUnit} (concurrent : Laws.Flow.Concurrent ctx.program mechanism (unit.account ctx.program) (unit'.account ctx.program))
    {f g : FlowId} {σ τ : ScopeOccurrenceId} {d e : ElementId} {header header' : Header} {payload payload' : EventPayload}
    (terminates : PlainTerminate ctx f σ d header payload) (terminates' : PlainTerminate ctx g τ e header' payload')
    {chain chain' : List ElementId} (walked : Laws.Flow.Walked ctx.program unit (.enters (.event header payload)) chain)
    (walked' : Laws.Flow.Walked ctx.program unit' (.enters (.event header' payload')) chain')
    (shared : Laws.Flow.Shared ctx.program unit (.enters (.event header payload))) (shared' : Laws.Flow.Shared ctx.program unit' (.enters (.event header' payload')))
    {typeD typeE : String} (typedD : ctx.program.sourceType? d = some typeD) (typedE : ctx.program.sourceType? e = some typeE)
    {s t t' : State} (at_ : Settled ctx.program s) (nests : Nests ctx.program s) (called : CalledOnce s) {p q : UnitKey} {i j : Nat}
    (distinct : p.tokenUnit i ≠ q.tokenUnit j) (queued : s.queuedTokens[p.tokenUnit i]? = some (.flow f σ source))
    (queued' : s.queuedTokens[q.tokenUnit j]? = some (.flow g τ source')) {entry entry' : ScopeOccurrence} (found : s.scopeMap[σ]? = some entry)
    (found' : s.scopeMap[τ]? = some entry') (anchors : Removal.Anchors ctx.program (terminated header) entry)
    (anchors' : Removal.Anchors ctx.program (terminated header') entry')
    (ran : tokenUnit Registry.hooks ctx (p.tokenUnit i) (.flow f σ source) s = .ok t) (ran' : tokenUnit Registry.hooks ctx (q.tokenUnit j) (.flow g τ source') s = .ok t') :
    (t.queuedTokens[q.tokenUnit j]? = some (.flow g τ source') ∧ t'.queuedTokens[p.tokenUnit i]? = some (.flow f σ source)) ∧
      ∃ x, tokenUnit Registry.hooks ctx (q.tokenUnit j) (.flow g τ source') t = .ok x ∧ tokenUnit Registry.hooks ctx (p.tokenUnit i) (.flow f σ source) t' = .ok x := by
  have unoffered := unoffered_of unconditional
  obtain ⟨fresh, unseeded⟩ := ran_fresh ran
  obtain ⟨fresh', unseeded'⟩ := ran_fresh ran'
  simp only [← unitRun_token] at ran ran' ⊢
  exact concurrent_commute (a := .token _ (.flow f σ source)) (b := .token _ (.flow g τ source')) law concurrent at_ distinct rfl rfl (shaped_token _ _ _) (shaped_token _ _ _) queued queued'
    (terminate_owed unmarked unoffered silent unseeded (absorbs_token ctx p i) terminates typedD at_ fresh found anchors queued)
    (terminate_owed unmarked unoffered silent unseeded' (absorbs_token ctx q j) terminates' typedE at_ fresh' found' anchors' queued')
    (fun _ => trivial) (fun _ => trivial) (fun _ _ => called)
    (terminate_sound terminates.role walked at_.formed d found anchors) (terminate_sound terminates'.role walked' at_.formed e found' anchors')
    (exposed_apart il nests.1 at_.formed (token_exposes terminates'.target terminates'.found shared' at_.formed nests queued' fun _ h => h))
    (exposed_apart il nests.1 at_.formed (token_exposes terminates.target terminates.found shared at_.formed nests queued fun _ h => h)) ran ran'

end Kernel.Proofs.Concurrency.Equal
