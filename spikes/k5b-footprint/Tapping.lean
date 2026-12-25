module

public import Neighbours
public import Raised
public import Rising
import all Neighbours
import all Raised
import all Rising
import all Fired
import all Fires
import all Breaks
import all Crosses
import all Wipes
import all Disarms
import all Queues
import all Kinds
import all Taken
import all Kernel.Feature.Propagation
import all Blending
import all Hearing
import all Overheard
import all Crossing
import all Mixing
import all Waking
import all Offered
import all Offer
import all Bounded
import all Ends
import all Accuracy
import all AccuracyLaws
import all Stands
import all Kernel.Feature.Subscriptions.Conditions
import all Closers
import all Scribes
import all Exits
import all Batch
import all Survive
import all Bound
import all Needs
import all Tells
import all Stretch
import all EqualLeave
import all EqualBound
import all EqualIndex
import all Kernel.Proofs.Concurrency.Absence
import all Tallied
import all Writes
import all Strangers
import all Siblings
import all Passes
import all Counts
import all Settles
import all Removes
import all Works
import all Cancels
import all Signalled
import all Stages
import all Unit
import all Leaves
import all Mixed
import all Lineage
import all EqualWrite
import all EqualNames
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.State.Token
import all Kernel.State.Removal
import all Kernel.State.Busy
import all Kernel.State.Draft
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Stale
import all Kernel.Step.Outputs
import all Kernel.Step.Release
import all Kernel.Registry
import all Kernel.Feature.Flow
import all Kernel.Feature.Data
import all Kernel.Feature.Compensation
import all Kernel.Feature.Subscriptions
import all Kernel.Laws.Step
import all Kernel.Step.Finish
import all Kernel.State.Tree
import all Kernel.Feature.Scopes
import all Kernel.Laws.Hooks
import all Bared
import all Standing
import all Arrived
import all Hosts
import all Guarded
import all Pair
import all Batches
import all Grid
import all Begun
import all Stays
import all Exchange

/-! # Spike (K5b, sixth pilot): the firing that does not interrupt

A queued firing of a boundary that does not interrupt reads its item, leaves it open, and queues the boundary's occurrence. It changes nothing
else, so it is a `Neighbour` working at its host, as the interrupting firing does. -/

@[expose] public section

namespace K5bClosers

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bGeneral K5bOffered K5bExchange K5bUnit K5bPlain K5bWipes K5bQueues K5bSignalled K5bStages K5bBreaks K5bFires K5bInterrupts K5bFired
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open K5bWaking (conditionReads)
open K5bBegins (runs_answer)
open K5bAccuracy (Wired)

local instance waitsTapping : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey} {item : OpenItem} {fired : Fired} {host : OccurrenceId} {owner : Element} {boundary : Boundary}

/-- The one signal it queues. -/
def beside (item : OpenItem) (boundary : Boundary) : Signal := .occur boundary.id item.scope (.flows boundary.outgoing) [] .outward []

theorem beside_soft : ∀ signal ∈ [beside item boundary], Soft signal := fun signal inside => by cases List.mem_singleton.mp inside; exact .occur _ _ _

/-- What the firing is, whatever the state. -/
structure Tap (ctx : Ctx) (v : UnitKey) (item : OpenItem) (fired : Fired) (host : OccurrenceId) (owner : Element) (boundary : Boundary) : Prop where
  unseeded : v ≠ .ofRoot .seed
  queued : Queued fired
  site : item.site = .boundary host
  hangs : item.attachedTo = some host
  found : ctx.program.boundary? item.element = some (owner, boundary)
  stays : boundary.interrupting = false
  evented : ((ctx.program.element? item.element).bind (·.activity?)) = none

/-- The states it runs in. -/
structure Tapped (ctx : Ctx) (v : UnitKey) (item : OpenItem) (fired : Fired) (u : State) : Prop where
  site : Site ctx v (.fire item.id fired) u
  stands : u.openItems[item.id]? = some item

/-- What its body runs in. -/
structure Tappable (v : UnitKey) (item : OpenItem) (u : State) : Prop where
  stands : u.openItems[item.id]? = some item
  issuing : u.issuing = v
  batches : Batched [] u

theorem Tapped.body (at_ : Tapped ctx v item fired u) : Tappable v item (taken v u) := by
  have run := at_.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  exact ⟨at_.stands, rfl, ⟨run.2.2.2.1, run.2.2.1, run.2.2.2.2.1, run.2.2.2.2.2.1⟩⟩

theorem tap_left (wired : Wired ctx) (tap : Tap ctx v item fired host owner boundary) (at_ : Tappable v item u) (ran : dispatchSignal Registry.hooks ctx (.fire item.id fired) u = .ok t) : t = u.signal (beside item boundary) := by
  obtain ⟨check, same⟩ := trigger_attached wired tap.queued tap.site tap.found
  obtain ⟨h, dispatched⟩ := dispatch_fire (ctx := ctx) (fired := fired) at_.stands tap.evented
  rw [dispatched, same] at ran
  cases check with
  | error => cases ran
  | ok =>
    unfold attached at ran
    rw [ite_eq_right (by rw [tap.stays]; exact Bool.false_ne_true)] at ran
    cases ran; rfl

theorem tap_works (wired : Wired ctx) (tap : Tap ctx v item fired host owner boundary) : Works ctx v (.fire item.id fired) (Tappable v item) (fun _ => True) [beside item boundary] where
  leaves u t at_ ran := by
    obtain rfl := tap_left wired tap at_ ran
    exact ⟨⟨by simp [signal_eq, at_.batches.signals], at_.batches.tokens, at_.batches.intents, at_.batches.unwritten⟩, at_.issuing, trivial⟩
  lone := soft_lone beside_soft
  journals _ _ _ _ _ _ := trivial
  ungrouped := soft_ungrouped beside_soft

/-- What its body touches. -/
def tapBody (item : OpenItem) : Foot := ⟨fun c => c = .running ∨ c = .item item.id, fun c => c = .running⟩
def tapCells (v : UnitKey) (item : OpenItem) : Foot := around v (tapBody item)
/-- With what it asks of the state it starts from. -/
def tapWide (v : UnitKey) (item : OpenItem) : Foot := ⟨fun c => (tapCells v item).reads c ∨ c = .token v, (tapCells v item).writes⟩

/-- Queueing one signal touches the micro-step's own parts alone. -/
theorem tap_queues (signal : Signal) (s : State) {Holds : State → Prop} : Runs Holds (fun u => .ok (u.signal signal, ())) (tapBody item) s := by
  refine ⟨fun u _ agree t a ran => ?_, fun u _ _ e failed => by cases failed⟩
  cases ran
  have run := agree _ (.inl rfl)
  refine ⟨_, rfl, fun c => ⟨fun wrote _ => ?_, fun unwritten => ?_⟩⟩
  · cases wrote
    simp only [Cell.Agree, runningOf, signal_eq, Prod.mk.injEq] at run ⊢
    simp [run]
  · cases c with
    | running => exact absurd rfl unwritten
    | seat _ _ => simp only [signal_eq]; exact ⟨rfl, rfl⟩
    | _ => simp only [signal_eq, Cell.Agree, and_self]

/-- **Its whole unit runs in its cells.** -/
theorem tap_runs (wired : Wired ctx) (tap : Tap ctx v item fired host owner boundary) (at_ : Tapped ctx v item fired s) :
    Runs (Tapped ctx v item fired) (lift (act ctx v (.fire item.id fired))) (tapCells v item) s := by
  obtain ⟨check, same⟩ := trigger_attached wired tap.queued tap.site tap.found
  refine signal_unit wired tap.unseeded (fun c wrote _ => .inl wrote) (fun u start => ⟨start.site, start.body⟩) at_ ?_ (tap_works wired tap)
  have form : ∀ u, attached boundary item host u = .ok (u.signal (beside item boundary)) := fun u => by
    unfold attached; rw [ite_eq_right (by rw [tap.stays]; exact Bool.false_ne_true)]; rfl
  have queues : Runs (Tappable v item) (lift (attached boundary item host)) (tapBody item) (taken v s) := by
    rw [show lift (attached boundary item host) = fun u => .ok (u.signal (beside item boundary), ()) from funext fun u => by unfold lift; rw [form]; rfl]
    exact tap_queues _ _
  refine Runs.relabel (runs_checked same queues) at_.body fun u held => ?_
  obtain ⟨h, same⟩ := dispatch_fire (ctx := ctx) (fired := fired) held.stands tap.evented
  refine ⟨h, ?_⟩
  unfold lift; rw [same]
  cases Registry.hooks.trigger ctx item fired u <;> rfl

/-! ## As a neighbour -/

/-- What the exchange knows of such a firing while it waits. -/
structure Taps (ctx : Ctx) (v : UnitKey) (item : OpenItem) (fired : Fired) (host : OccurrenceId) (owner : Element) (boundary : Boundary) (s : State) : Prop where
  tap : Tap ctx v item fired host owner boundary
  tapped : Tapped ctx v item fired s
  untokened : s.queuedTokens[v]? = none
  seized : Seized ctx s host
  interior : ∀ y ∈ s.owners.getD host ∅, ∀ entry, s.scopeMap[y]? = some entry → Interior ctx.program entry

abbrev tapOwn (host : OccurrenceId) : Own := ⟨host.scope, some host, false⟩
abbrev tapEffect (ctx : Ctx) (item : OpenItem) (host : OccurrenceId) (s : State) : Effect := hostEffect ctx item.element host (fun _ => host.element) s

theorem tap_adds (wired : Wired ctx) (tap : Tap ctx v item fired host owner boundary) (at_ : Tapped ctx v item fired s) (ran : act ctx v (.fire item.id fired) s = .ok t) (p : Own) : Adds p s t := by
  obtain ⟨made, dispatched, -, rfl⟩ := act_ended wired tap.unseeded (tap_works wired tap) at_.site at_.body ran
  obtain rfl := tap_left wired tap at_.body dispatched
  have rest := at_.site.rest
  have small : Compact ((taken v s).signal (beside item boundary)) := by
    rw [signal_eq]; exact ⟨rest.compact.busyCount, rest.compact.calledIn, rest.compact.offerRounds, rest.compact.tokensIn, rest.compact.reachIn, rest.compact.registry⟩
  have same := ended_same (v := v) (next := .fire item.id fired) (s := (taken v s).signal (beside item boundary))
  have frame := (ended_frame (v := v) (next := .fire item.id fired) (s := (taken v s).signal (beside item boundary))).2
  have tokens := ended_tokens (v := v) (next := .fire item.id fired) (s := (taken v s).signal (beside item boundary)) (by rw [signal_eq]; exact at_.body.batches.tokens)
  have compact := ended_compact (v := v) (next := .fire item.id fired) small
  have quiet : (ended v (.fire item.id fired) ((taken v s).signal (beside item boundary))).reporting = [] := rfl
  have running := ended_running (v := v) (next := .fire item.id fired) (s := (taken v s).signal (beside item boundary))
  generalize ended v (.fire item.id fired) ((taken v s).signal (beside item boundary)) = r at *
  obtain ⟨scopes, _, _, items, records, slots, _⟩ := same
  rw [signal_eq] at scopes items records slots frame tokens
  replace scopes : r.scopeMap = s.scopeMap := scopes
  replace items : r.openItems = s.openItems := items
  replace records : r.occurrenceMap = s.occurrenceMap := records
  replace slots : r.slots = s.slots := slots
  replace frame : r.variables = s.variables := frame
  replace tokens : r.queuedTokens = s.queuedTokens := tokens
  exact {
    compact, quiet, running
    runless := fun none_ => by rw [slots]; exact none_
    bound := fun bound y stands => by rw [frame]; exact bound y (scopes ▸ stands)
    items := fun key item found => .inl ⟨item, items ▸ found, rfl⟩
    records := fun id o found => .inl ⟨o, records ▸ found⟩
    scopes := fun y entry found => .inl (scopes ▸ found)
    steady := fun y entry found => .inl (scopes ▸ found)
    held := fun id entry found => .inl ⟨entry, by rw [slots] at found; exact found⟩
    parked := fun id flow found => .inl ⟨flow, by rw [slots] at found; exact found⟩
    tokens := fun unit token found => .inl (tokens ▸ found)
    retained := fun issue record found => .inl ⟨record, by rw [slots] at found; exact found, rfl⟩
    bodies := fun id run found => .inl ⟨run, by rw [slots] at found; exact found, rfl⟩ }

theorem tap_whole (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (at_ : Tapped ctx v item fired s) (untokened : s.queuedTokens[v]? = none) (bound : VarsBound t)
    (ran : act ctx v (.fire item.id fired) s = .ok t) : Whole ctx t := by
  obtain ⟨raw, step, rfl⟩ := act_steps at_.site.queued ran
  exact ⟨K5bFired.Mixed.unreport wired (whole.mixed.step wired asked (fun _ _ _ _ found => by rw [untokened] at found; cases found) (.fired step)),
    K5bGeneral.unreported_calls (K5bGeneral.calls_mixed ⟨whole.mixed.placed.1, whole.calls⟩ whole.mixed.between (.fired step)), whole.references, whole.apart, bound⟩

theorem Taps.told (known : Taps ctx v item fired host owner boundary s) : Told (conditionReads ctx) ctx.program v s (tapEffect ctx item host s) (tapCells v item) := by
  have formed := taken_formed known.tapped.site
  have told := around_told (wipe_told formed rfl (boundary_wiping formed known.tapped.stands known.tap.hangs (seized_taken known.seized) known.interior fun _ => host.element))
  refine ⟨fun c wrote => .own (wrote.elim Rim.owns fun same => same ▸ .running), fun c read => ?_⟩
  rcases read with rim | rfl | rfl
  · exact .own rim.owns
  · exact .own .running
  · exact told.reads _ (.inr (.own (.item known.tapped.stands (.inl (.inl rfl))) fun no => no))

/-- **It tells its cells.** -/
theorem Taps.tells (known : Taps ctx v item fired host owner boundary s) : Tells (conditionReads ctx) ctx.program v (tapOwn host) (tapEffect ctx item host s) (tapWide v item) s where
  unseeded := known.tap.unseeded
  unrun := known.tapped.site.unrun
  seat _ found := by rw [known.untokened] at found; cases found
  unheld := nofun
  waits other stood same := (known.seized.waits other stood (Option.some.inj same).symm).2.2
  calm := Kind.host_calm known.tapped.site.rest.formed known.seized.stands known.interior
  writes c wrote := .inr (known.told.writes c wrote)
  reads c read := .inr (read.elim (known.told.reads c) fun same => same ▸ .own .taken)
  bindings y name _ read := by rcases read with (rim | no | no) | no <;> first | cases rim | cases no
  unscanned p read := by rcases read with (rim | no | no) | no <;> first | cases rim | cases no

/-- **A firing that does not interrupt is a unit that writes nothing.** -/
theorem Taps.neighbour (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (known : Taps ctx v item fired host owner boundary s) :
    Neighbour ctx v (tapOwn host) (tapEffect ctx item host s) (tapCells v item) (tapWide v item) (act ctx v (.fire item.id fired)) (Tapped ctx v item fired) s where
  tells := known.tells
  reads _ read := .inl read
  writes _ written := written
  runs := tap_runs wired known.tap known.tapped
  holds := known.tapped
  seat _ same := by cases same; rfl
  adds _ ran := tap_adds wired known.tap known.tapped ran _
  whole _ ran := tap_whole wired asked whole known.tapped known.untokened ((tap_adds wired known.tap known.tapped ran (tapOwn host)).bound whole.bound) ran
  lasts _ t _ _ adds whole' same := by
    have queued := same (.signal v) (.inl (.inl .taking)) nofun
    have ran := same (.transition v) (.inl (.inl .transition)) nofun
    have token := same (.token v) (.inr rfl) nofun
    have stands := same (.item item.id) (.inl (.inr (.inr rfl))) nofun
    simp only [Cell.Agree] at queued ran token stands
    have tapped : Tapped ctx v item fired t := ⟨⟨⟨whole'.mixed.placed.1, adds.compact, adds.quiet, adds.running⟩, queued.trans known.tapped.site.queued,
      (Std.ExtTreeMap.contains_eq_isSome_getElem?.trans (ran ▸ rfl)).trans (Std.ExtTreeMap.contains_eq_isSome_getElem?.symm.trans known.tapped.site.unrun)⟩, stands.trans known.tapped.stands⟩
    refine ⟨tapped, fun y ran => ?_⟩
    have more := tap_adds wired known.tap tapped ran (tapOwn host)
    exact ⟨(tap_whole wired asked whole' tapped (token.trans known.untokened) (more.bound whole'.bound) ran).mixed.placed.1, more.compact, more.quiet, more.running⟩

end K5bClosers

#print axioms K5bClosers.Taps.neighbour
