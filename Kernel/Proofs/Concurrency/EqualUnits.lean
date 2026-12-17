module

public import Kernel.Proofs.Concurrency.EqualCatch
public import Kernel.Proofs.Concurrency.EqualThrow
public import Kernel.Proofs.Concurrency.EqualTerminate

/-! # Spike: two units of a concurrent pair, read off each unit's own facts -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step
open Kernel.Laws.Hooks (Declared)

/-- **A Signal throw and a catch that begin concurrently commute on the registered hooks, from the admission law.** Of an
`Apart` program, two queued tokens whose units of work the law holds concurrent, the one running into a Signal throw no
open subscription hears and the other into a catch: each stays enabled after the other, and the two orders end in one
state. -/
theorem throw_catch_commute {ctx : Ctx} (declared : Declared ctx) (law : Laws.Flow.Apart ctx.program) (unmarked : Unmarked ctx.program)
    (unconditional : ∀ id, Feature.Subscriptions.conditionOf? ctx id = none) {mechanism : QueuingMechanism}
    {unit unit' : Laws.Flow.WorkUnit} (concurrent : Laws.Flow.Concurrent ctx.program mechanism (unit.account ctx.program) (unit'.account ctx.program))
    {f g : FlowId} {d e : ElementId} {header header' : Header} {payload payload' : EventPayload} {record : SignalThrow} {out : FlowId}
    {subscription : Subscription} (throws : PlainThrow ctx f d header payload record out) (catches : PlainCatch ctx g e header' payload' subscription)
    {chain chain' : List ElementId} (walked : Laws.Flow.Walked ctx.program unit (.enters (.event header payload)) chain)
    (runs : ¬ Laws.Flow.Stops unit.walk (.event header payload)) (walked' : Laws.Flow.Walked ctx.program unit' (.enters (.event header' payload')) chain')
    {typeD typeE : String} (typedD : ctx.program.sourceType? d = some typeD) (typedE : ctx.program.sourceType? e = some typeE)
    {s t t' : State} (at_ : Settled ctx.program s) (quiet : firstBreadth s.queuedSignals = none) {p q : UnitKey} {i j : Nat}
    (distinct : p.tokenUnit i ≠ q.tokenUnit j) {σ τ : ScopeOccurrenceId} (queued : s.queuedTokens[p.tokenUnit i]? = some (.flow f σ))
    (queued' : s.queuedTokens[q.tokenUnit j]? = some (.flow g τ))
    (ran : tokenUnit Registry.hooks ctx (p.tokenUnit i) (.flow f σ) s = .ok t) (ran' : tokenUnit Registry.hooks ctx (q.tokenUnit j) (.flow g τ) s = .ok t')
    (still : firstBreadth t.queuedSignals = none) :
    (t.queuedTokens[q.tokenUnit j]? = some (.flow g τ) ∧ t'.queuedTokens[p.tokenUnit i]? = some (.flow f σ)) ∧
      ∃ x, tokenUnit Registry.hooks ctx (q.tokenUnit j) (.flow g τ) t = .ok x ∧ tokenUnit Registry.hooks ctx (p.tokenUnit i) (.flow f σ) t' = .ok x := by
  have unoffered := unoffered_of unconditional
  obtain ⟨fresh, unseeded⟩ := ran_fresh ran
  obtain ⟨fresh', unseeded'⟩ := ran_fresh ran'
  have idle : ¬ ∃ base, Reaches ctx.program s (throwEffect ctx σ d (beginReads ctx.program (.event header payload)) record s) base := fun ⟨_, _, _, _, _, h, _⟩ => h
  have idle' : ¬ ∃ base, Reaches ctx.program s (catchEffect τ e (armingReads subscription.trigger)) base := fun ⟨_, _, _, _, _, h, _⟩ => h
  have turn : ∀ {unit : UnitKey} {token : Token} {s : State}, firstBreadth s.queuedSignals = none → Turn (.token unit token) s := fun quiet _ _ _ => quiet
  have armed := (catch_settled unmarked unoffered at_ quiet queued' catches typedE ran').2
  simp only [← unitRun_token] at ran ran' ⊢
  exact concurrent_commute (a := .token _ (.flow f σ)) (b := .token _ (.flow g τ)) law concurrent (bounded := fun _ _ => True) at_ distinct rfl rfl (shaped_token _ _ _) (shaped_token _ _ _) queued queued' (turn quiet)
    (turn quiet)
    (throw_owed declared unmarked unoffered unseeded (absorbs_token ctx p i) throws typedD at_ fresh (queued_stands at_.formed queued))
    (catch_owed declared unmarked unoffered unseeded' catches typedE at_ fresh' queued')
    idle' (fun h => (idle h).elim) (fun _ _ h _ => idle ⟨_, h⟩)
    (throw_sound throws.role walked runs σ d s) (catch_sound catches.role walked' (Laws.IL.element?_header catches.found) τ)
    (fun _ _ _ _ removes => removes.elim) (fun _ _ _ _ removes => removes.elim) ran ran' (turn still) (turn armed)

/-- **A Terminate End and a catch that begin concurrently commute on the registered hooks, from the admission law.** The law
keeps the catch's element out of the region the Terminate End removes, so its token lies outside the scope occurrence that is
cleared; neither order makes the other's unit stale, and the two end in one state. -/
theorem terminate_catch_commute {ctx : Ctx} (declared : Declared ctx) (law : Laws.Flow.Apart ctx.program) (unmarked : Unmarked ctx.program)
    (unconditional : ∀ id, Feature.Subscriptions.conditionOf? ctx id = none) (il : Laws.IL.ILNested ctx.program) {mechanism : QueuingMechanism}
    {unit unit' : Laws.Flow.WorkUnit} (concurrent : Laws.Flow.Concurrent ctx.program mechanism (unit.account ctx.program) (unit'.account ctx.program))
    {f g : FlowId} {d e : ElementId} {header header' : Header} {payload payload' : EventPayload} {subscription : Subscription}
    (terminates : PlainTerminate ctx f d header payload) (catches : PlainCatch ctx g e header' payload' subscription)
    {chain : List ElementId} (walked : Laws.Flow.Walked ctx.program unit (.enters (.event header payload)) chain)
    (shared : Laws.Flow.Shared ctx.program unit' (.enters (.event header' payload')))
    {typeD typeE : String} (typedD : ctx.program.sourceType? d = some typeD) (typedE : ctx.program.sourceType? e = some typeE)
    {s t t' : State} (at_ : Settled ctx.program s) (nests : Nests ctx.program s) (quiet : firstBreadth s.queuedSignals = none) {p q : UnitKey} {i j : Nat}
    (distinct : p.tokenUnit i ≠ q.tokenUnit j) {σ τ : ScopeOccurrenceId} (queued : s.queuedTokens[p.tokenUnit i]? = some (.flow f σ))
    (queued' : s.queuedTokens[q.tokenUnit j]? = some (.flow g τ)) {entry : ScopeOccurrence} (found : s.scopeMap[σ]? = some entry)
    (anchors : Removal.Anchors ctx.program (terminated header) entry)
    (ran : tokenUnit Registry.hooks ctx (p.tokenUnit i) (.flow f σ) s = .ok t) (ran' : tokenUnit Registry.hooks ctx (q.tokenUnit j) (.flow g τ) s = .ok t') :
    (t.queuedTokens[q.tokenUnit j]? = some (.flow g τ) ∧ t'.queuedTokens[p.tokenUnit i]? = some (.flow f σ)) ∧
      ∃ x, tokenUnit Registry.hooks ctx (q.tokenUnit j) (.flow g τ) t = .ok x ∧ tokenUnit Registry.hooks ctx (p.tokenUnit i) (.flow f σ) t' = .ok x := by
  have unoffered := unoffered_of unconditional
  obtain ⟨fresh, unseeded⟩ := ran_fresh ran
  obtain ⟨fresh', unseeded'⟩ := ran_fresh ran'
  have idle : ¬ ∃ base, Reaches ctx.program s (catchEffect τ e (armingReads subscription.trigger)) base := fun ⟨_, _, _, _, _, h, _⟩ => h
  have turn : ∀ {unit : UnitKey} {token : Token} {s : State}, firstBreadth s.queuedSignals = none → Turn (.token unit token) s := fun quiet _ _ _ => quiet
  have cleared := (terminate_settled unmarked unoffered at_ quiet (absorbs_token ctx p i) queued terminates typedD ran).2
  have armed := (catch_settled unmarked unoffered at_ quiet queued' catches typedE ran').2
  simp only [← unitRun_token] at ran ran' ⊢
  exact concurrent_commute (a := .token _ (.flow f σ)) (b := .token _ (.flow g τ)) law concurrent at_ distinct rfl rfl (shaped_token _ _ _) (shaped_token _ _ _) queued queued' (turn quiet) (turn quiet)
    (terminate_owed unmarked unoffered unseeded (absorbs_token ctx p i) terminates typedD at_ fresh found anchors)
    (catch_owed declared unmarked unoffered unseeded' catches typedE at_ fresh' queued')
    (fun h => (idle h).elim) (fun _ => trivial) (fun _ _ _ h => idle ⟨_, h⟩)
    (terminate_sound terminates.role walked at_.formed d found anchors) (catch_sound catches.role shared (Laws.IL.element?_header catches.found) τ)
    (exposed_apart il nests.1 at_.formed (catch_exposes catches.target catches.found shared at_.formed nests queued'))
    (fun _ _ _ _ removes => removes.elim) ran ran' (turn cleared) (turn armed)

end Kernel.Proofs.Concurrency.Equal
