module

public import Signalled
public import Stays
import all Mixed
import all Lineage
import all Signalled
import all Breaks
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Removal
import all Kernel.State.Tree
import all Kernel.State.Wait
import all Kernel.Step
import all Kernel.Step.Stale
import all Kernel.Step.Finish
import all Kernel.Registry

/-! # Spike (K5b, repricing): an interrupting boundary's queued firing beside another batch's

The case expected to be hardest: a signal that withdraws a region while the other stretch has a signal pending. The firing's whole unit is
local (`fire_held`), and two such firings whose regions hold nothing of each other exchange at any state between the two stretches
(`fires_meet`): the pending one still finds its item, both orders succeed and end alike. -/

@[expose] public section

namespace K5bFired

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit K5bSignalled K5bWaking K5bWipes K5bBreaks K5bFires
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open K5bAccuracy (Wired)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey} {item other : OpenItem} {fired : Fired} {host : OccurrenceId} {owner : Element} {boundary : Boundary}

/-! ## A withdrawal batches nothing -/

/-- The micro-step's own parts and the loops stand as they were. -/
structure Quiet (t u : State) : Prop where
  signals : u.batchSignals = t.batchSignals
  tokens : u.batchTokens = t.batchTokens
  intents : u.batchIntents = t.batchIntents
  draft : u.draft = t.draft
  writes : u.writes = t.writes
  issuing : u.issuing = t.issuing
  loops : u.slots.multiInstanceMap = t.slots.multiInstanceMap
  registry : u.slots.compensation = t.slots.compensation
  queue : u.queuedTokens = t.queuedTokens

theorem Quiet.refl (t : State) : Quiet t t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Quiet.trans (one : Quiet s t) (two : Quiet t u) : Quiet s u :=
  ⟨two.signals.trans one.signals, two.tokens.trans one.tokens, two.intents.trans one.intents, two.draft.trans one.draft, two.writes.trans one.writes, two.issuing.trans one.issuing,
    two.loops.trans one.loops, two.registry.trans one.registry, two.queue.trans one.queue⟩

theorem quiet_fold {β : Type} {f : State → β → State} (each : ∀ t b, Quiet t (f t b)) : ∀ (l : List β) (t : State), Quiet t (l.foldl f t)
  | [], t => .refl t
  | b :: rest, t => (each t b).trans (quiet_fold each rest (f t b))

theorem interrupted_quiet (item : OpenItem) (host : OccurrenceId) (u : State) : Quiet u (interrupted item host u) := by
  unfold interrupted State.withdrawHeldOf State.withdrawOccurrence
  refine Quiet.trans (t := u.closeItem item.id) ?_ (.trans ?_ (quiet_fold (fun t _ => ?_) _ _))
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact Quiet.trans (t := ((u.closeItem item.id).closeOwnItems host).disarm host) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (quiet_fold (f := fun t (scope : ScopeOccurrence) => t.withdrawInside scope.id) (fun t _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) _ _)
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The whole unit -/

/-- The two signals such a firing queues: the host's removal and the boundary's own completion. -/
def after (item : OpenItem) (host : OccurrenceId) (boundary : Boundary) : List Signal :=
  [.cancel host, .complete item.id.occurrence (.flows boundary.outgoing) (.values []) .outward]

/-- The boundary's own occurrence is no loop's body, so its completion runs under the firing's key. -/
def Unlooped (item : OpenItem) (u : State) : Prop := u.slots.multiInstanceMap[item.id.occurrence]? = none

theorem after_ungrouped : Ungrouped ctx (Unlooped item) (after item host boundary) where
  keys t unlooped signal inside := by
    have none_ : finishOf? ctx t (signalWork Registry.hooks ctx signal) = none := by
      unfold finishOf?
      cases ctx.program.options.branchSchedule with
      | declarationDepthFirst => rfl
      | orderInvariant =>
        rcases List.mem_cons.mp inside with rfl | inside
        · rfl
        · obtain rfl := List.mem_singleton.mp inside
          simp only [signalWork]
          rw [unlooped]; rfl
    have ready : readyKey? t (signalWork Registry.hooks ctx signal) = .ok none := by
      rcases List.mem_cons.mp inside with rfl | inside
      · rfl
      · obtain rfl := List.mem_singleton.mp inside; rfl
    simp only [groupKey?, finishKey?, none_, ready, bind, Except.bind]
  ordered t := by simp [after, writeAheadOfEnd, signalWork]

/-- What the firing starts from. `s` is the state its cells are named at. -/
structure Start (ctx : Ctx) (v : UnitKey) (item : OpenItem) (fired : Fired) (host : OccurrenceId) (s u : State) : Prop where
  site : Site ctx v (.fire item.id fired) u
  stands : u.openItems[item.id]? = some item
  alike : Alike ctx (boundaryArea item host s) s u
  unlooped : Unlooped item u

/-- What its body runs in. -/
structure Body (ctx : Ctx) (v : UnitKey) (item : OpenItem) (host : OccurrenceId) (s u : State) : Prop where
  alike : Alike ctx (boundaryArea item host s) s u
  stands : u.openItems[item.id]? = some item
  issuing : u.issuing = v
  batches : Batched [] u
  unlooped : Unlooped item u

theorem Start.body (start : Start ctx v item fired host s u) : Body ctx v item host (taken v s) (taken v u) := by
  have run := start.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  exact ⟨⟨taken_formed start.site, start.alike.runless, start.alike.items, start.alike.held⟩, start.stands, rfl,
    ⟨run.2.2.2.1, run.2.2.1, run.2.2.2.2.1, by show u.draft.cancelled = []; rw [run.2.2.2.2.2.2], run.2.2.2.2.2.1⟩, start.unlooped⟩

/-- What a firing of an item that hangs on a host at a boundary dispatches to. -/
theorem dispatch_fire (stands : u.openItems[item.id]? = some item) (evented : ((ctx.program.element? item.element).bind (·.activity?)) = none) :
    ∃ h : Failure → Failure, dispatchSignal Registry.hooks ctx (.fire item.id fired) u = (Registry.hooks.trigger ctx item fired u).mapError h := by
  refine ⟨locate (some item.element), ?_⟩
  unfold dispatchSignal SignalWork.perform
  simp only [signalWork, stale, gone, List.any_nil, Bool.or_false, Bool.false_eq_true, ite_false, stands, Option.map_some]
  unfold fireItem
  simp only [evented, ite_self]

/-- What the firing's hook does, whatever its check answers. -/
theorem trigger_attached (wired : Wired ctx) (queued : Queued fired) (site : item.site = .boundary host) (found : ctx.program.boundary? item.element = some (owner, boundary)) :
    ∃ check : Except Failure Unit, ∀ u, Registry.hooks.trigger ctx item fired u = check.bind fun _ => attached boundary item host u := by
  rcases trigger_boundary wired queued site with ⟨e, fails⟩ | ⟨owner', boundary', found', check, same⟩
  · exact ⟨.error e, fails⟩
  · rw [found] at found'; cases found'; exact ⟨check, same⟩

/-- The state it leaves: the region withdrawn, and two signals behind it. -/
def left (item : OpenItem) (host : OccurrenceId) (boundary : Boundary) (u : State) : State :=
  ((interrupted item host u).signal (.cancel host)).signal (.complete item.id.occurrence (.flows boundary.outgoing) (.values []) .outward)

theorem fire_left (wired : Wired ctx) (queued : Queued fired) (site : item.site = .boundary host) (hangs : item.attachedTo = some host)
    (found : ctx.program.boundary? item.element = some (owner, boundary)) (interrupts : boundary.interrupting = true) (evented : ((ctx.program.element? item.element).bind (·.activity?)) = none)
    (held : Body ctx v item host s u) (ran : dispatchSignal Registry.hooks ctx (.fire item.id fired) u = .ok t) : t = left item host boundary u := by
  obtain ⟨check, same⟩ := trigger_attached wired queued site found
  obtain ⟨h, dispatched⟩ := dispatch_fire (ctx := ctx) (fired := fired) held.stands evented
  rw [dispatched, same] at ran
  cases check with
  | error => cases ran
  | ok =>
    unfold attached at ran
    rw [ite_eq_left interrupts, host_stands held.alike.formed held.stands hangs] at ran
    cases ran; rfl

theorem fire_works (wired : Wired ctx) (queued : Queued fired) (site : item.site = .boundary host) (hangs : item.attachedTo = some host)
    (found : ctx.program.boundary? item.element = some (owner, boundary)) (interrupts : boundary.interrupting = true) (evented : ((ctx.program.element? item.element).bind (·.activity?)) = none)
    (s : State) : Works ctx v (.fire item.id fired) (Body ctx v item host s) (Unlooped item) (after item host boundary) := by
  refine ⟨fun u t held ran => ?_, fun t left => ?_, fun _ _ _ _ _ held => held, after_ungrouped⟩
  · obtain rfl := fire_left wired queued site hangs found interrupts evented held ran
    have quiet := interrupted_quiet item host u
    simp only [left, signal_eq]
    refine ⟨⟨by simp [quiet.signals, held.batches.signals, after], quiet.tokens.trans held.batches.tokens, quiet.intents.trans held.batches.intents, ?_, quiet.writes.trans held.batches.unwritten⟩,
      quiet.issuing.trans held.issuing, ?_⟩
    · show (interrupted item host u).draft.cancelled = []
      rw [quiet.draft]; exact held.batches.cancelled
    · unfold Unlooped; dsimp only; rw [quiet.loops]; exact held.unlooped
  · unfold absorb; rw [left.signals]; rfl

/-- The cells the firing's unit touches. -/
def fireCells (v : UnitKey) (item : OpenItem) (host : OccurrenceId) (s : State) : Foot := around v (wipeCells (boundaryArea item host (taken v s)) (taken v s))

/-- **An interrupting boundary's queued firing, end to end.** -/
theorem fire_held (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) (queued : Queued fired) (site : item.site = .boundary host) (hangs : item.attachedTo = some host)
    (found : ctx.program.boundary? item.element = some (owner, boundary)) (interrupts : boundary.interrupting = true) (evented : ((ctx.program.element? item.element).bind (·.activity?)) = none)
    (start : Start ctx v item fired host s s) :
    Runs (Start ctx v item fired host s) (lift (act ctx v (.fire item.id fired))) (fireCells v item host s) s := by
  have at_ := start.body
  obtain ⟨check, same⟩ := trigger_attached wired queued site found
  refine signal_unit wired unseeded wipe_covers (fun u start => ⟨start.site, start.body⟩) start ?_ (fire_works wired queued site hangs found interrupts evented (taken v s))
  refine Runs.relabel ((runs_checked same (interrupted_runs boundary interrupts at_.alike at_.stands hangs)).on at_ (fun _ held => held.alike) fun _ _ => rfl) at_ fun u held => ?_
  obtain ⟨h, same⟩ := dispatch_fire (ctx := ctx) (fired := fired) held.stands evented
  refine ⟨h, ?_⟩
  unfold lift; rw [same]
  cases Registry.hooks.trigger ctx item fired u <;> rfl

end K5bFired
