module

public import Kernel.Proofs.Concurrency.EqualFire
import all Kernel.Step.Finish
import all Kernel.State

/-! # Spike: pairs whose units stand in the signal queue -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step
open Kernel.Laws.Hooks (Declared)

theorem fire_still {program : Program} {item : OpenItem} {occurrence : Occurrence} {s : State} :
    ¬ ∃ base, Reaches program s (fireEffect program item occurrence) base := fun ⟨_, _, _, _, _, h, _⟩ => h

/-- **Two firings that resume two waiting catches concurrently commute on the registered hooks, from the admission law**: each
ends an occurrence and closes an item that neither made, and the law has them take two subscriptions. -/
theorem fire_fire_commute {ctx : Ctx} (law : Laws.Flow.Apart ctx.program) (unmarked : Unmarked ctx.program)
    (silent : Unlistened ctx) (unconditional : ∀ id, Feature.Subscriptions.conditionOf? ctx id = none) {mechanism : QueuingMechanism}
    {unit unit' : Laws.Flow.WorkUnit} (concurrent : Laws.Flow.Concurrent ctx.program mechanism (unit.account ctx.program) (unit'.account ctx.program))
    {item item' : OpenItem} {occurrence occurrence' : Occurrence} {firing firing' : SignalFiring} {header header' : Header}
    {payload payload' : EventPayload} {subscription subscription' : Subscription} {out out' : FlowId}
    (fires : PlainFire ctx item occurrence firing header payload subscription out)
    (fires' : PlainFire ctx item' occurrence' firing' header' payload' subscription' out') {thrower thrower' : Element}
    (acts : Laws.Flow.Acts ctx.program unit thrower) (hears : Laws.Flow.SignalCaught ctx.program thrower (.completes (.event header payload)))
    (acts' : Laws.Flow.Acts ctx.program unit' thrower') (hears' : Laws.Flow.SignalCaught ctx.program thrower' (.completes (.event header' payload')))
    {type_ type' : String} (typed : ctx.program.sourceType? item.element = some type_) (typed' : ctx.program.sourceType? item'.element = some type')
    (addressed : Addressed ctx.program item) (addressed' : Addressed ctx.program item')
    {s t t' : State} (at_ : Settled ctx.program s) {p q batch batch' : UnitKey} {i j : Nat} (distinct : p.signalUnit i ≠ q.signalUnit j)
    (absorbs : Absorbs ctx (p.signalUnit i)) (absorbs' : Absorbs ctx (q.signalUnit j))
    (waiting : Waiting item occurrence s) (waiting' : Waiting item' occurrence' s)
    (queued : s.queuedSignals[p.signalUnit i]? = some (.fire item.id (.signal firing)))
    (queued' : s.queuedSignals[q.signalUnit j]? = some (.fire item'.id (.signal firing')))
    (ran : unitRun Registry.hooks ctx (.signal (p.signalUnit i) (.fire item.id (.signal firing)) batch) s = .ok t)
    (ran' : unitRun Registry.hooks ctx (.signal (q.signalUnit j) (.fire item'.id (.signal firing')) batch') s = .ok t') :
    ∃ x, unitRun Registry.hooks ctx (.signal (q.signalUnit j) (.fire item'.id (.signal firing')) batch') t = .ok x ∧
      unitRun Registry.hooks ctx (.signal (p.signalUnit i) (.fire item.id (.signal firing)) batch) t' = .ok x := by
  have unoffered := unoffered_of unconditional
  exact (concurrent_commute (a := .signal _ _ _) (b := .signal _ _ _) law concurrent (bounded := fun _ _ => True) at_ distinct rfl rfl (shaped_signal _ _ _ _) (shaped_signal _ _ _ _)
    queued queued'
    (fire_owed unmarked unoffered silent absorbs fires typed addressed at_ (signalRun_formed at_.formed at_.between queued ran).2 waiting queued)
    (fire_owed unmarked unoffered silent absorbs' fires' typed' addressed' at_ (signalRun_formed at_.formed at_.between queued' ran').2 waiting' queued')
    (fun h => (fire_still h).elim) (fun h => (fire_still h).elim) (fun h => (fire_still h).elim)
    (fire_sound acts hears fires.site (Laws.IL.element?_header fires.found)) (fire_sound acts' hears' fires'.site (Laws.IL.element?_header fires'.found))
    (fun _ _ _ _ removes => removes.elim) (fun _ _ _ _ removes => removes.elim) ran ran').2

/-- **A firing that resumes a waiting catch commutes with a Signal throw that begins concurrently**, though the throw reads
every open item and the firing closes one: the law has no throw reach a subscription a concurrent unit takes. -/
theorem fire_throw_commute {ctx : Ctx} (declared : Declared ctx) (law : Laws.Flow.Apart ctx.program) (unmarked : Unmarked ctx.program)
    (silent : Unlistened ctx) (unconditional : ∀ id, Feature.Subscriptions.conditionOf? ctx id = none) {mechanism : QueuingMechanism}
    {unit unit' : Laws.Flow.WorkUnit} (concurrent : Laws.Flow.Concurrent ctx.program mechanism (unit.account ctx.program) (unit'.account ctx.program))
    {item : OpenItem} {occurrence : Occurrence} {firing : SignalFiring} {header header' : Header} {payload payload' : EventPayload}
    {subscription : Subscription} {out out' : FlowId} (fires : PlainFire ctx item occurrence firing header payload subscription out)
    {f : FlowId} {d : ElementId} {record : SignalThrow} (throws : PlainThrow ctx f d header' payload' record out')
    {thrower : Element} (acts : Laws.Flow.Acts ctx.program unit thrower)
    (hears : Laws.Flow.SignalCaught ctx.program thrower (.completes (.event header payload)))
    {chain : List ElementId} (walked : Laws.Flow.Walked ctx.program unit' (.enters (.event header' payload')) chain)
    (runs : ¬ Laws.Flow.Stops unit'.walk (.event header' payload'))
    {type_ typeD : String} (typed : ctx.program.sourceType? item.element = some type_) (typedD : ctx.program.sourceType? d = some typeD)
    (addressed : Addressed ctx.program item) {s t t' : State} (at_ : Settled ctx.program s) {p q batch : UnitKey} {i j : Nat} {σ : ScopeOccurrenceId} {source : Option FlowSource}
    (absorbs : Absorbs ctx (p.signalUnit i)) (waiting : Waiting item occurrence s)
    (queued : s.queuedSignals[p.signalUnit i]? = some (.fire item.id (.signal firing)))
    (queued' : s.queuedTokens[q.tokenUnit j]? = some (.flow f σ source))
    (ran : unitRun Registry.hooks ctx (.signal (p.signalUnit i) (.fire item.id (.signal firing)) batch) s = .ok t)
    (ran' : unitRun Registry.hooks ctx (.token (q.tokenUnit j) (.flow f σ source)) s = .ok t') :
    ∃ x, unitRun Registry.hooks ctx (.token (q.tokenUnit j) (.flow f σ source)) t = .ok x ∧
      unitRun Registry.hooks ctx (.signal (p.signalUnit i) (.fire item.id (.signal firing)) batch) t' = .ok x := by
  have unoffered := unoffered_of unconditional
  obtain ⟨fresh', unseeded'⟩ := ran_fresh (unitRun_token ▸ ran')
  have idle : ¬ ∃ base, Reaches ctx.program s (throwEffect ctx σ d (beginReads ctx.program (.event header' payload')) record s) base := fun ⟨_, _, _, _, _, h, _⟩ => h
  exact (concurrent_commute (a := .signal _ _ _) (b := .token _ (.flow f σ source)) law concurrent (bounded := fun _ _ => True) at_
    (UnitKey.signalUnit_ne_tokenUnit _ _ _ _) rfl rfl (shaped_signal _ _ _ _) (shaped_token _ _ _) queued queued'
    (fire_owed unmarked unoffered silent absorbs fires typed addressed at_ (signalRun_formed at_.formed at_.between queued ran).2 waiting queued)
    (throw_owed declared unmarked unoffered unseeded' (absorbs_token ctx q j) throws typedD at_ fresh' (queued_stands at_.formed queued') silent)
    (fun h => (idle h).elim) (fun h => (fire_still h).elim) (fun h => (fire_still h).elim)
    (fire_sound acts hears fires.site (Laws.IL.element?_header fires.found)) (throw_sound throws.role walked runs σ d s)
    (fun _ _ _ _ removes => removes.elim) (fun _ _ _ _ removes => removes.elim) ran ran').2

end Kernel.Proofs.Concurrency.Equal
