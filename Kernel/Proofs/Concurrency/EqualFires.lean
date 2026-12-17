module

public import Kernel.Proofs.Concurrency.EqualFire
import all Kernel.Step.Finish
import all Kernel.State

/-! # Spike: pairs whose units stand in the signal queue -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step

theorem fire_still {program : Program} {item : OpenItem} {occurrence : Occurrence} {s : State} :
    ¬ ∃ base, Reaches program s (fireEffect program item occurrence) base := fun ⟨_, _, _, _, _, h, _⟩ => h

theorem turn_signal {w batch : UnitKey} {next : Signal} {s : State} : Turn (.signal w next batch) s := fun _ _ same => nomatch same

/-- **Two firings that resume two waiting catches concurrently commute on the registered hooks, from the admission law**: each
ends an occurrence and closes an item that neither made, and the law has them take two subscriptions. -/
theorem fire_fire_commute {ctx : Ctx} (law : Laws.Flow.Apart ctx.program) (unmarked : Unmarked ctx.program)
    (unconditional : ∀ id, Feature.Subscriptions.conditionOf? ctx id = none) {mechanism : QueuingMechanism}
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
    queued queued' turn_signal turn_signal
    (fire_owed unmarked unoffered absorbs fires typed addressed at_ (signalRun_formed at_.formed at_.between queued ran).2 waiting queued)
    (fire_owed unmarked unoffered absorbs' fires' typed' addressed' at_ (signalRun_formed at_.formed at_.between queued' ran').2 waiting' queued')
    (fun h => (fire_still h).elim) (fun h => (fire_still h).elim) (fun _ _ h _ => fire_still ⟨_, h⟩)
    (fire_sound acts hears fires.site (Laws.IL.element?_header fires.found)) (fire_sound acts' hears' fires'.site (Laws.IL.element?_header fires'.found))
    (fun _ _ _ _ removes => removes.elim) (fun _ _ _ _ removes => removes.elim) ran ran' turn_signal turn_signal).2

end Kernel.Proofs.Concurrency.Equal
