module

public import Leaving
public import Tapping
public import Queued
import all Accounts
import all Accuracy
import all AccuracyLaws
import all Acting
import all Allots
import all Alone
import all Always
import all Arrived
import all Arriving
import all Bared
import all Batch
import all Batches
import all Begun
import all Blending
import all Born
import all Bound
import all Bounded
import all Breaks
import all Broods
import all Cancels
import all Closers
import all Closes
import all Counts
import all Crosses
import all Crossing
import all Disarms
import all Due
import all Ends
import all EqualBound
import all EqualEffect
import all EqualIndex
import all EqualLeave
import all EqualNames
import all EqualWrite
import all Exchange
import all Exits
import all Family
import all Fired
import all Fires
import all Fork
import all Freely
import all Grid
import all Growing
import all Guarded
import all Hearing
import all Heirs
import all Homing
import all Hosts
import all Inner
import all Kernel.Feature.Compensation
import all Kernel.Feature.Data
import all Kernel.Feature.Flow
import all Kernel.Feature.Propagation
import all Kernel.Feature.Scopes
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.Laws.Hooks
import all Kernel.Laws.State
import all Kernel.Laws.Step
import all Kernel.Proofs.Concurrency.Absence
import all Kernel.Registry
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.Draft
import all Kernel.State.Items
import all Kernel.State.ParkedOrder
import all Kernel.State.Removal
import all Kernel.State.Token
import all Kernel.State.Tree
import all Kernel.State.Wait
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Finish
import all Kernel.Step.Offer
import all Kernel.Step.Order
import all Kernel.Step.Outputs
import all Kernel.Step.Release
import all Kernel.Step.Stale
import all Kinds
import all Lanes
import all Leaves
import all Leaving
import all Lineage
import all Lines
import all Meeting
import all Mingling
import all Mixed
import all Mixing
import all Moves
import all Needs
import all Neighbours
import all Offer
import all Offered
import all Overheard
import all Pair
import all Parking
import all Parks
import all Passages
import all Passers
import all Passes
import all Paths
import all Queued
import all Queues
import all Raised
import all Removes
import all Rising
import all Scribes
import all Settles
import all Shifting
import all Siblings
import all Signalled
import all Solo
import all Squares
import all Stages
import all Standing
import all Stands
import all Stays
import all Strands
import all Strangers
import all Stretch
import all Survive
import all Swaps
import all Taken
import all Tallied
import all Tapping
import all Tells
import all Tended
import all Throughs
import all Ties
import all Twins
import all Tying
import all Unit
import all Waking
import all Wipes
import all Works
import all Writes

/-! # Spike (K5b, seventeenth pilot): the firing of a catch Event that waits

A queued Signal that finds an intermediate catch Event closes the Event's item and queues one signal, the Event's completion. A micro-step runs the
sole completion it queues itself (`absorb`), so the Event is gone and its tokens are queued when the unit ends: this unit is a firing and a
completion in one, where a boundary's firing leaves the completion to a unit of its own. -/

@[expose] public section

namespace K5bCatching

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open K5bGeneral K5bExchange K5bUnit K5bWipes K5bBreaks
open K5bAccuracy (Wired)
open K5bThroughs (Through sole left Fresh)
open Kernel.Feature.Flow (queued leaveSource)
open K5bPasses (PassReads PassWrites passCells pass_covers)
open K5bAlways (Settled_ left_shape LeftTouches left_touched left_untouched)
open K5bFires (Waits Queued catchingEffect)
open K5bWaking (conditionReads)
open K5bOffered (Runs)
open K5bClosers (Neighbour)
open Kernel.Proofs.Concurrency.Equal (andThen)
open K5bCancels (Gone)
open K5bPlain (unentered)
open K5bSignalled (act Site taken taken_formed Batched Filled Brim settled brimming ended ended_same ended_compact ended_running)

local instance waitsCatching : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v : UnitKey} {item : OpenItem} {fired : Fired} {o : Occurrence} {type_ : String} {flows : List FlowId}

/-- What such a firing is, whatever the state. -/
structure Catch (ctx : Ctx) (v : UnitKey) (item : OpenItem) (fired : Fired) (o : Occurrence) (type_ : String) (flows : List FlowId) : Prop where
  unseeded : v ≠ .ofRoot .seed
  queued : Queued fired
  site : item.site = .wait
  free : item.attachedTo = none
  waits : item.id.occurrence = o.id
  evented : ((ctx.program.element? item.element).bind (·.activity?)) = none
  through : Through ctx o.element type_ .outgoing flows
  own : Settled_ o
  unoffered : ∀ s' : State, s'.issuing = v → offerFiring ctx s' = false
  addressed : Addressed UsedAt ctx.program item
  used : ∃ id, UsedAt ctx.program item id

/-- The states it runs in: nothing but its item is the Event's. -/
structure CatchAt (ctx : Ctx) (v : UnitKey) (item : OpenItem) (fired : Fired) (o : Occurrence) (s : State) : Prop where
  site : Site ctx v (.fire item.id fired) s
  stands : s.openItems[item.id]? = some item
  record : s.occurrenceMap[o.id]? = some o
  alone : ∀ (key : ItemKey) other, s.openItems[key]? = some other → key.occurrence = o.id ∨ other.attachedTo = some o.id → key = item.id
  unowning : s.owners.getD o.id ∅ = ∅
  unlooped : s.slots.multiInstanceMap[o.id]? = none
  untokened : s.queuedTokens[v]? = none

def Caught (ctx : Ctx) (v : UnitKey) (item : OpenItem) (fired : Fired) (o : Occurrence) (u : State) : Prop := ∃ s, CatchAt ctx v item fired o s ∧ u = taken v s

/-- What the unit leaves before it ends. -/
def gone_ (ctx : Ctx) (item : OpenItem) (o : Occurrence) (flows : List FlowId) (u : State) : State := left ctx o flows (u.closeItem item.id)

theorem Caught.waits (at_ : Caught ctx v item fired o u) : Waits ctx item u := by
  obtain ⟨s, at_, rfl⟩ := at_
  exact ⟨taken_formed at_.site, at_.stands⟩

/-- Once its item is closed, the Event is as one just begun. -/
theorem Caught.fresh (catch_ : Catch ctx v item fired o type_ flows) (at_ : Caught ctx v item fired o u) : Fresh ctx v o (u.closeItem item.id) := by
  have waits := at_.waits
  have formed := K5bFires.closeItem_formed waits
  obtain ⟨s, at_, rfl⟩ := at_
  have run := at_.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  refine ⟨by rw [closeItem_eq]; exact at_.record, catch_.own.1, catch_.own.2.1, catch_.own.2.2, ⟨_, formed, rfl, rfl, fun other inside => ?_⟩, by rw [closeItem_eq]; exact at_.unowning,
    by rw [closeItem_eq]; exact at_.unlooped, by rw [closeItem_eq]; exact run.2.2.2.1, by rw [closeItem_eq]; exact run.2.2.1, by rw [closeItem_eq]; rfl, catch_.unoffered⟩
  obtain ⟨key, found⟩ := mem_itemList.mp inside
  have named := formed.distinct.items _ _ found
  rw [closeItem_eq] at found
  simp only [Std.ExtTreeMap.getElem?_erase] at found
  split at found
  · cases found
  · rename_i other_
    have no : ¬ (key.occurrence = o.id ∨ other.attachedTo = some o.id) := fun on => other_ (by rw [at_.alone key other found on]; exact Std.ReflCmp.compare_self)
    exact ⟨fun same => no (.inl (named ▸ same)), fun same => no (.inr same)⟩

/-- **The unit's body in one piece**: one check that reads no state, and then the Event is gone and its tokens are queued. -/
theorem catch_settled (wired : Wired ctx) (catch_ : Catch ctx v item fired o type_ flows) :
    ∃ check : Except Failure Unit, ∀ u, Caught ctx v item fired o u → ∃ h : Failure → Failure, K5bSignalled.settled ctx (.fire item.id fired) u = (check.bind fun _ => .ok (gone_ ctx item o flows u)).mapError h := by
  obtain ⟨check, same⟩ := K5bFires.trigger_catch (ctx := ctx) wired catch_.queued (.inl catch_.site)
  have wait : K5bFires.gatewayOf item = none := by unfold K5bFires.gatewayOf; rw [catch_.site]
  let framed : Except Failure Unit := if (ctx.program.element? item.element).any ctx.program.framesElement then .error (.semanticFailure .invariant "own-frame-gone") else .ok ()
  refine ⟨check.bind fun _ => framed, fun u at_ => ?_⟩
  have fresh := at_.fresh catch_
  have waits := at_.waits
  obtain ⟨h, dispatched⟩ := K5bFired.dispatch_fire (ctx := ctx) (fired := fired) waits.stands catch_.evented
  have bare : (u.closeItem item.id).localScope? item.id.occurrence = none := by
    have unowned : (u.closeItem item.id).ownedBy o.id = [] := by simp only [State.ownedBy]; unfold ownedIn; simp [fresh.unowned]
    simp [State.localScope?, catch_.waits, unowned]
  have frame : ctx.requireFrame (u.closeItem item.id) item.element item.id.occurrence = framed := by
    unfold Ctx.requireFrame; rw [bare]; simp only [Option.isNone_none, Bool.and_true]; rfl
  refine ⟨h, ?_⟩
  unfold K5bSignalled.settled
  rw [dispatched, same]
  cases check with
  | error e => rfl
  | ok =>
    show ((K5bFires.caught ctx item (K5bFires.gatewayOf item) u).mapError h).bind _ = (framed.bind _).mapError h
    unfold K5bFires.caught
    rw [wait]
    simp only [frame]
    cases framed with
    | error e => rfl
    | ok =>
      have absorbed := catch_.through.absorbs wired rfl fresh
      rw [catch_.waits]
      exact absorbed

/-! ## Its cells -/

inductive CatchReads (v : UnitKey) (item : OpenItem) (o : Occurrence) (s : State) : Cell → Prop where
  | pass {c} : PassReads v o s c → CatchReads v item o s c
  | item : CatchReads v item o s (.item item.id)

inductive CatchWrites (v : UnitKey) (item : OpenItem) (o : Occurrence) (s : State) : Cell → Prop where
  | pass {c} : PassWrites v o s c → CatchWrites v item o s c
  | item : CatchWrites v item o s (.item item.id)
  | itemsWhere {p : OpenItem → Bool} : p item = true → CatchWrites v item o s (.itemsWhere p)

def catchCells (v : UnitKey) (item : OpenItem) (o : Occurrence) (s : State) : Foot := ⟨CatchReads v item o s, CatchWrites v item o s⟩

theorem catch_covers (c : Cell) (written : (catchCells v item o s).writes c) (keyed : ¬ c.Scan) : (catchCells v item o s).reads c := by
  cases written with
  | pass wrote => exact .pass (pass_covers c wrote keyed)
  | item => exact .item
  | itemsWhere => exact absurd trivial keyed

/-- What the completion needs of the state it runs in to be local. -/
def Named (o : Occurrence) (v : UnitKey) (u : State) : Prop := u.occurrenceMap[o.id]? = some o ∧ u.issuing = v

/-- `K5bAlways.left_local` for any state that holds the record. -/
theorem named_local (at_ : Named o v t) : K5bOffered.Runs (Named o v) (fun u => .ok (left ctx o flows u, ())) (passCells v o t) t := by
  refine K5bOffered.Runs.mk (LocalAt.step pass_covers fun t' at' agree => ⟨rfl, fun c => ?_⟩) fun _ _ _ e ran => by cases ran
  have named : key t' o = key t o := key_congr (instanceOf_seen (base := o.scope) (fun c chain => by cases chain with | scope above => exact agree _ (.placed (.scope above))) (agree _ (.placed .instanceId)))
  obtain ⟨_, _, _, shape⟩ := left_shape (ctx := ctx) (flows := flows) at_.1 at_.2
  obtain ⟨_, _, _, shape'⟩ := left_shape (ctx := ctx) (flows := flows) at'.1 at'.2
  rw [named] at shape'
  rw [shape, shape']
  by_cases touched : LeftTouches o (key t o) v c
  · refine .inl ⟨?_, fun _ => left_touched (ended := fun d => { d with ended := d.ended ++ [(key t o, .completed)] }) touched (agree _ (.own .running)) (agree _ (.own .idled))⟩
    cases touched with
    | running => exact .own .running
    | idled => exact .own .idled
    | record => exact .gone .record
    | itemOrdinal => exact .gone .itemOrdinal
    | endRaised => exact .gone .endRaised
    | ref => exact .gone .ref
  · exact .inr ⟨left_untouched (ended := fun d => { d with ended := d.ended ++ [(key t o, .completed)] }) touched, left_untouched (ended := fun d => { d with ended := d.ended ++ [(key t o, .completed)] }) touched⟩

theorem closed_reads {c : Cell} (read : PassReads v o (u.closeItem item.id) c) : PassReads v o u c := by
  cases read with
  | own owned => exact .own owned
  | gone gone =>
    cases gone with
    | record => exact .gone .record
    | itemOrdinal => exact .gone .itemOrdinal
    | endRaised => exact .gone .endRaised
    | ref => rw [show key (u.closeItem item.id) o = key u o from key_congr (instanceOf_congr (by rw [closeItem_eq]) (by rw [closeItem_eq]) _)]; exact .gone .ref
  | placed placed => exact .placed (K5bInstances.placed_same (by rw [closeItem_eq]) (by rw [closeItem_eq]) placed)

theorem closed_writes {c : Cell} (wrote : PassWrites v o (u.closeItem item.id) c) : PassWrites v o u c := by
  cases wrote with
  | own owned => exact .own owned
  | gone gone =>
    cases gone with
    | record => exact .gone .record
    | itemOrdinal => exact .gone .itemOrdinal
    | endRaised => exact .gone .endRaised
    | ref => rw [show key (u.closeItem item.id) o = key u o from key_congr (instanceOf_congr (by rw [closeItem_eq]) (by rw [closeItem_eq]) _)]; exact .gone .ref

/-- **Closing the item and leaving is local.** -/
theorem gone_local (catch_ : Catch ctx v item fired o type_ flows) (at_ : Caught ctx v item fired o u) : K5bOffered.Runs (Caught ctx v item fired o) (fun u => .ok (gone_ ctx item o flows u, ())) (catchCells v item o u) u := by
  have issuing : ∀ {u : State}, Caught ctx v item fired o u → u.issuing = v := fun at_ => by obtain ⟨_, _, rfl⟩ := at_; rfl
  have named : ∀ {u : State}, Caught ctx v item fired o u → Named o v (u.closeItem item.id) := fun at_ => ⟨(at_.fresh catch_).record, (at_.fresh catch_).issuing⟩
  have closes : K5bOffered.Runs (Caught ctx v item fired o) (fun u => .ok (u.closeItem item.id, ())) (catchCells v item o u) u := by
    refine (K5bFires.closeItem_runs catch_covers at_.waits (.pass (.own .running)) fun c wrote => ?_).on at_ (fun _ at_ => at_.waits) fun _ _ => rfl
    cases wrote with
    | item => exact .item
    | itemsWhere hit => exact .itemsWhere hit
    | attached hangs => rw [catch_.free] at hangs; cases hangs
    | idled => rw [issuing at_]; exact .pass (.own .idled)
  refine (K5bOffered.Runs.next (Then := Named o v) (g := fun _ u => .ok (left ctx o flows u, ())) catch_covers closes at_ (fun t _ ran => ?_) fun _ t _ held _ ran => ?_).map id fun u => rfl
  · cases ran
    exact (named_local (named at_)).widen (fun _ read => .pass (closed_reads read)) (fun _ wrote => .pass (closed_writes wrote)) catch_covers
  · cases ran; exact named held

theorem gone_shape (catch_ : Catch ctx v item fired o type_ flows) (at_ : Caught ctx v item fired o u) : ∃ attached elements busy reach reports idled, gone_ ctx item o flows u = { u with
    openItems := u.openItems.erase item.id, attached, elements
    occurrenceMap := u.occurrenceMap.erase o.id, itemOrdinals := u.itemOrdinals.erase o.id, endRaised := u.endRaised.erase o.id, refs := u.refs.erase (key u o)
    idled, batchTokens := u.batchTokens ++ (queued ctx false flows).map (Token.flow · o.scope (leaveSource o))
    draft := { u.draft with ended := u.draft.ended ++ [(key u o, .completed)] }
    busyCount := busy, reachIn := reach, reporting := reports } := by
  obtain ⟨_, _, _, shape⟩ := left_shape (ctx := ctx) (flows := flows) (at_.fresh catch_).record (at_.fresh catch_).issuing
  unfold gone_
  rw [shape, show key (u.closeItem item.id) o = key u o from key_congr (instanceOf_congr (by rw [closeItem_eq]) (by rw [closeItem_eq]) _), closeItem_eq]
  exact ⟨_, _, _, _, _, _, rfl⟩

theorem gone_rest (catch_ : Catch ctx v item fired o type_ flows) (at_ : Caught ctx v item fired o u) : (gone_ ctx item o flows u).scopeMap = u.scopeMap ∧ (gone_ ctx item o flows u).variables = u.variables ∧
    (gone_ ctx item o flows u).slots = u.slots ∧ (gone_ ctx item o flows u).openItems = u.openItems.erase item.id ∧ (gone_ ctx item o flows u).occurrenceMap = u.occurrenceMap.erase o.id ∧
    (gone_ ctx item o flows u).queuedTokens = u.queuedTokens ∧ (gone_ ctx item o flows u).batchTokens = u.batchTokens ++ (queued ctx false flows).map (Token.flow · o.scope (leaveSource o)) ∧
    (gone_ ctx item o flows u).queuedSignals = u.queuedSignals ∧ (gone_ ctx item o flows u).batchSignals = u.batchSignals := by
  obtain ⟨_, _, _, _, _, _, shape⟩ := gone_shape catch_ at_
  rw [shape]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ended_queues {next : Signal} {tokens : List Token} (batch : u.batchTokens = tokens) : (ended v next u).queuedTokens = K5bThroughs.queuing v tokens u.queuedTokens := by
  simp [K5bSignalled.ended, queueBatch_grouped_eq, journalDraft_eq, K5bThroughs.queuing, batch]

abbrev catchTokens (ctx : Ctx) (o : Occurrence) (flows : List FlowId) : List Token := (queued ctx false flows).map (Token.flow · o.scope (leaveSource o))

theorem catch_settles (wired : Wired ctx) (catch_ : Catch ctx v item fired o type_ flows) :
    K5bSignalled.Settles ctx v (.fire item.id fired) (Caught ctx v item fired o) (fun _ => True) [] (catchTokens ctx o flows) where
  leaves u t at_ ran := by
    obtain ⟨check, same⟩ := catch_settled wired catch_
    obtain ⟨h, same⟩ := same u at_
    rw [same] at ran
    cases check with
    | error => cases ran
    | ok =>
      cases ran
      obtain ⟨_, _, _, _, _, _, shape⟩ := gone_shape catch_ at_
      rw [shape]
      obtain ⟨s, at_, rfl⟩ := at_
      have run := at_.site.rest.running
      simp only [runningOf, Prod.mk.injEq] at run
      refine ⟨⟨run.2.2.2.1, ?_, run.2.2.2.2.1, run.2.2.2.2.2.1⟩, rfl, trivial⟩
      show s.batchTokens ++ _ = _
      rw [run.2.2.1]; rfl
  journals _ _ _ _ _ _ := trivial
  ungrouped := ⟨fun _ _ _ inside => (by cases inside), fun _ => rfl⟩

/-- Its own cells, its record's, its item's and the place it stands at. -/
def catchFoot (v : UnitKey) (item : OpenItem) (o : Occurrence) (s : State) : Foot := brimming v (catchCells v item o s)

theorem taken_reads {c : Cell} (read : CatchReads v item o (taken v s) c) : CatchReads v item o s c := by
  cases read with
  | item => exact .item
  | pass read =>
    cases read with
    | own owned => exact .pass (.own owned)
    | gone gone => exact .pass (.gone (Kind.gone_same gone))
    | placed placed => exact .pass (.placed (K5bInstances.placed_same (s := s) (t := taken v s) rfl rfl placed))

theorem taken_writes {c : Cell} (wrote : CatchWrites v item o (taken v s) c) : CatchWrites v item o s c := by
  cases wrote with
  | item => exact .item
  | itemsWhere hit => exact .itemsWhere hit
  | pass wrote =>
    cases wrote with
    | own owned => exact .pass (.own owned)
    | gone gone => exact .pass (.gone (Kind.gone_same gone))

/-- **The whole unit runs in its cells.** -/
theorem catch_runs (wired : Wired ctx) (catch_ : Catch ctx v item fired o type_ flows) (at_ : CatchAt ctx v item fired o s) :
    K5bOffered.Runs (CatchAt ctx v item fired o) (lift (act ctx v (.fire item.id fired))) (catchFoot v item o s) s := by
  obtain ⟨check, same⟩ := catch_settled wired catch_
  refine K5bSignalled.settled_unit wired catch_.unseeded catch_covers (fun u at_ => ⟨at_.site, u, at_, rfl⟩) at_ ?_ (catch_settles wired catch_)
  have body : K5bOffered.Runs (Caught ctx v item fired o) (fun u => .ok (gone_ ctx item o flows u, ())) (catchCells v item o s) (taken v s) :=
    (gone_local catch_ ⟨s, at_, rfl⟩).widen (fun _ => taken_reads) (fun _ => taken_writes) catch_covers
  have checked : K5bOffered.Runs (Caught ctx v item fired o) (lift fun u => check.bind fun _ => .ok (gone_ ctx item o flows u)) (catchCells v item o s) (taken v s) :=
    K5bFires.runs_checked (check := check) (f := fun u => check.bind fun _ => .ok (gone_ ctx item o flows u)) (g := fun u => .ok (gone_ ctx item o flows u)) (fun _ => rfl) (body.map id fun _ => rfl)
  refine checked.relabel ⟨s, at_, rfl⟩ fun u held => ?_
  obtain ⟨h, is_⟩ := same u held
  refine ⟨h, ?_⟩
  unfold lift; rw [is_]
  cases check <;> rfl

/-! ## As a neighbour -/

abbrev catchOwn (o : Occurrence) : Own := ⟨o.scope, some o.id, true⟩
/-- With what it asks of the state it starts from. -/
def catchWide (v : UnitKey) (item : OpenItem) (o : Occurrence) (s : State) : Foot := ⟨fun c => (catchFoot v item o s).reads c ∨ c = .token v, (catchFoot v item o s).writes⟩

/-- What the exchange knows of it while it waits. -/
structure Catches (ctx : Ctx) (v : UnitKey) (item : OpenItem) (fired : Fired) (o : Occurrence) (type_ : String) (flows : List FlowId) (s : State) : Prop where
  catch_ : Catch ctx v item fired o type_ flows
  at_ : CatchAt ctx v item fired o s
  stands : o.scope ∈ s.scopeMap
  unheld : s.slots.heldMap[o.id]? = none

theorem catch_seat (at_ : CatchAt ctx v item fired o s) : o.id.scope = o.scope := at_.site.rest.formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, at_.record⟩)

theorem unowned_ (at_ : CatchAt ctx v item fired o s) (x : ScopeOccurrenceId) (entry : ScopeOccurrence) (found : s.scopeMap[x]? = some entry) : entry.occurrence ≠ some o.id := fun owns => by
  have inside : x ∈ s.owners.getD o.id ∅ := (at_.site.rest.formed.owners.members _ _).mpr (by unfold ownerIn; rw [found]; exact owns)
  rw [at_.unowning] at inside; simp at inside

theorem Catches.takes (known : Catches ctx v item fired o type_ flows s) : Takes (conditionReads ctx) ctx.program s (catchingEffect (ctx := ctx) item s) item o := by
  obtain ⟨catch_, at_, _, _⟩ := known
  obtain ⟨id, used⟩ := catch_.used
  refine ⟨at_.stands, catch_.waits ▸ at_.record, catch_.addressed, .resumes used ⟨_, _, at_.stands, rfl, id, used, rfl⟩ rfl, fun key other found same => at_.alone key other found (.inl (same.trans catch_.waits)),
    fun x entry found => catch_.waits ▸ unowned_ at_ x entry found, ⟨_, rfl, rfl⟩, fun key other found hangs => ?_⟩
  have own := at_.alone key other found (.inr (hangs.trans (congrArg some catch_.waits)))
  subst own
  rw [at_.stands] at found; cases found
  rw [catch_.free] at hangs; cases hangs

/-- **It tells its cells.** -/
theorem Catches.tells (known : Catches ctx v item fired o type_ flows s) : Tells (conditionReads ctx) ctx.program v (catchOwn o) (catchingEffect (ctx := ctx) item s) (catchWide v item o s) s := by
  have takes := known.takes
  obtain ⟨catch_, at_, stands, unheld⟩ := known
  have formed := at_.site.rest.formed
  have untabled := untabled_of formed (Kind.idle_of at_.site.rest) at_.site.unrun catch_.unseeded
  have seat := catch_seat at_
  have acts : item.attachedTo.getD item.id.occurrence = o.id := by rw [catch_.free]; exact catch_.waits
  refine { unseeded := catch_.unseeded, unrun := at_.site.unrun, seat := fun _ found => (by rw [at_.untokened] at found; cases found), unheld := fun _ _ same => Option.some.inj same ▸ unheld
           waits := fun other stood same => ?_, calm := ?_, writes := fun c written => ?_, reads := fun c read => ?_, bindings := fun y name stood read => ?_, unscanned := fun p read => ?_ }
  · have own := at_.alone other.id other stood (.inl (Option.some.inj same).symm)
    rw [own, at_.stands] at stood; cases stood; exact catch_.free
  · exact { writes := fun _ no => no, uses := fun _ no => no, ends := fun _ no => no, sole := fun _ no => no, acts := fun _ same => congrArg some (acts.symm.trans (Eq.symm same)), homes := stands,
            homed := ⟨_, rfl, by show item.id.occurrence.scope = _; rw [catch_.waits]; exact seat⟩, places := fun place same => .inl (by rw [show place = _ from same]; show item.id.occurrence.scope = _; rw [catch_.waits]; exact seat)
            removes := fun _ no => no.elim, rooted := fun _ reaches => absurd reaches fun ⟨_, _, _, _, no, _⟩ => no }
  · rcases written with brim | written
    · exact .inr (.own brim.owns)
    · cases written with
      | item => exact .inr (.taken takes (fun h => h) .item)
      | itemsWhere hit => exact .inr (.closed takes.ended hit)
      | pass wrote =>
        cases wrote with
        | own owned => exact .inr (.own owned)
        | gone gone => exact .inl (.gone rfl rfl at_.record gone)
  · rcases read with (brim | read) | rfl
    · exact .inr (.own brim.owns)
    · cases read with
      | item => exact .inr (.held takes .item)
      | pass read =>
        cases read with
        | own owned => exact .inr (.own owned)
        | gone gone => exact .inl (.gone rfl rfl at_.record gone)
        | placed placed => exact .inr (.placed (place := ⟨item.id.occurrence.scope, item.element⟩) rfl (by show item.id.occurrence.scope ∈ _; rw [catch_.waits, seat]; exact stands) (by show Placed s item.id.occurrence.scope c; rw [catch_.waits, seat]; exact placed))
    · exact .inr (.own .taken)
  · rcases read with (brim | read) | no
    · cases brim with | rim rim => cases rim
    · cases read with
      | pass read =>
        cases read with
        | own owned => cases owned with | binding _ entered => exact absurd ⟨_, _, _, rfl, entered⟩ (unentered formed untabled stood)
        | gone gone => cases gone
        | placed placed => cases placed
    · cases no
  · rcases read with (brim | read) | no
    · cases brim with | rim rim => cases rim
    · cases read with
      | pass read =>
        cases read with
        | own owned => cases owned
        | gone gone => cases gone
        | placed placed => cases placed
    · cases no

/-- What it leaves: the item and the record gone, its tokens queued, all else as it was. -/
theorem catch_leaves (wired : Wired ctx) (catch_ : Catch ctx v item fired o type_ flows) (at_ : CatchAt ctx v item fired o s) (ran : act ctx v (.fire item.id fired) s = .ok t) :
    t.scopeMap = s.scopeMap ∧ t.variables = s.variables ∧ t.slots = s.slots ∧ t.openItems = s.openItems.erase item.id ∧ t.occurrenceMap = s.occurrenceMap.erase o.id ∧
      t.queuedTokens = K5bThroughs.queuing v (catchTokens ctx o flows) s.queuedTokens ∧ Compact t ∧ t.reporting = [] ∧ runningOf t = (.ofRoot .seed, 0, [], [], [], [], {}) ∧
      t.queuedSignals = s.queuedSignals.erase v := by
  have held : Caught ctx v item fired o (taken v s) := ⟨s, at_, rfl⟩
  obtain ⟨check, same⟩ := catch_settled wired catch_
  obtain ⟨h, same⟩ := same _ held
  obtain ⟨g, whole⟩ := K5bSignalled.settled_stages wired catch_.unseeded (catch_settles wired catch_) at_.site held
  rw [lift_ok (a := ()) |>.mpr ran] at whole
  have made : t = ended v (.fire item.id fired) (gone_ ctx item o flows (taken v s)) := by
    simp only [andThen, lift, same] at whole
    cases check with
    | error => simp [Except.map, Except.mapError, Except.bind] at whole
    | ok => simp only [Except.map, Except.mapError, Except.bind, Except.ok.injEq, Prod.mk.injEq] at whole; exact whole.1
  subst made
  have rest := at_.site.rest.compact
  have run := at_.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have before : Compact (taken v s) := ⟨rest.busyCount, rest.calledIn, rest.offerRounds, rest.tokensIn, rest.reachIn, rest.registry⟩
  have closed : Compact ((taken v s).closeItem item.id) := by unfold State.closeItem; compacts before
  have small : Compact (gone_ ctx item o flows (taken v s)) := recordEnd_compact (emit_compact (withoutRecord_compact closed o.id) (queued ctx false flows) o.scope (leaveSource o)) (key _ o) .completed
  obtain ⟨scopes', variables', slots', items', records', queue', batch', signals', none'⟩ := gone_rest catch_ held
  generalize gone_ ctx item o flows (taken v s) = r at *
  obtain ⟨scopes, _, _, items, records, slots, _⟩ := ended_same (v := v) (next := .fire item.id fired) (s := r)
  have none_ : (taken v s).batchTokens = [] := run.2.2.1
  rw [none_, List.nil_append] at batch'
  exact ⟨scopes.trans scopes', K5bGeneral.ended_frame.2.trans variables', slots.trans slots', items.trans items', records.trans records', (ended_queues batch').trans (by rw [queue']; rfl), ended_compact small, rfl, ended_running,
    (K5bTwins.ended_none (none'.trans run.2.2.2.1)).trans signals'⟩

theorem catch_adds (wired : Wired ctx) (catch_ : Catch ctx v item fired o type_ flows) (at_ : CatchAt ctx v item fired o s) (ran : act ctx v (.fire item.id fired) s = .ok t) : Adds (catchOwn o) s t := by
  obtain ⟨scopes, variables, slots, items, records, tokens, compact, quiet, running, _⟩ := catch_leaves wired catch_ at_ ran
  have kept : ∀ {κ α : Type} [Ord κ] [Std.TransOrd κ] {m : Std.ExtTreeMap κ α compare} {k k' : κ} {a : α}, (m.erase k)[k']? = some a → m[k']? = some a := fun {κ α _ _ m k k' a} found => by
    rw [Std.ExtTreeMap.getElem?_erase] at found; split at found
    · cases found
    · exact found
  exact { compact, quiet, running, runless := fun none_ => by rw [slots]; exact none_, bound := fun bound => bound.frame scopes variables, items := fun key other found => .inl ⟨other, kept (items ▸ found), rfl⟩
          records := fun id r found => .inl ⟨r, kept (records ▸ found)⟩
          scopes := fun y e found => .inl (scopes ▸ found), steady := fun y e found => .inl (scopes ▸ found), held := fun id e found => .inl ⟨e, slots ▸ found⟩, parked := fun id f found => .inl ⟨f, slots ▸ found⟩
          tokens := fun unit token found => by
            rw [tokens] at found
            rcases K5bSolo.inserted_tokens _ found with old | ⟨i, inside, _⟩
            · exact .inl old
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp inside))
              exact .inr (Lies.here _)
          retained := fun issue r found => .inl ⟨r, slots ▸ found, rfl⟩, bodies := fun id r found => .inl ⟨r, slots ▸ found, rfl⟩ }

/-- **The firing of a waiting catch is a unit any other may stand beside.** -/
theorem Catches.neighbour (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (known : Catches ctx v item fired o type_ flows s) :
    Neighbour ctx v (catchOwn o) (catchingEffect (ctx := ctx) item s) (catchFoot v item o s) (catchWide v item o s) (act ctx v (.fire item.id fired)) (CatchAt ctx v item fired o) s := by
  have tells := known.tells
  obtain ⟨catch_, start, stands, unheld⟩ := known
  have wholes := fun {u y : State} (whole : Whole ctx u) (at_ : CatchAt ctx v item fired o u) (ran : act ctx v (.fire item.id fired) u = .ok y) =>
    K5bAlways.signal_whole wired asked whole at_.site.queued at_.untokened ⟨(catch_leaves wired catch_ at_ ran).1, (catch_leaves wired catch_ at_ ran).2.1⟩ ran
  refine { tells, reads := fun _ => .inl, writes := fun _ own => own, runs := catch_runs wired catch_ start, holds := start, seat := fun id same => by cases same; exact catch_seat start
           adds := fun t ran => catch_adds wired catch_ start ran, whole := fun t ran => wholes whole start ran, lasts := fun p t sep waits adds whole' same => ?_ }
  have formed := start.site.rest.formed
  have rest' : Rested ctx.program t := ⟨whole'.mixed.placed.1, adds.compact, adds.quiet, adds.running⟩
  have idle : p.acts ≠ some o.id := fun one => sep.acts o.id one rfl
  have record : ∃ r, s.occurrenceMap[o.id]? = some r := ⟨o, start.record⟩
  have at_ : CatchAt ctx v item fired o t := by
    refine ⟨⟨rest', ?_, ?_⟩, ?_, ?_, fun key other found on => ?_, ?_, ?_, ?_⟩
    · have := same (.signal v) (.inl (.inl (.rim .taking))) nofun; simp only [Cell.Agree] at this; exact this.trans start.site.queued
    · have := same (.transition v) (.inl (.inl (.rim .transition))) nofun; simp only [Cell.Agree] at this
      exact (Std.ExtTreeMap.contains_eq_isSome_getElem?.trans (this ▸ rfl)).trans (Std.ExtTreeMap.contains_eq_isSome_getElem?.symm.trans start.site.unrun)
    · have := same (.item item.id) (.inl (.inr .item)) nofun; simp only [Cell.Agree] at this; exact this.trans start.stands
    · have := same (.record o.id) (.inl (.inr (.pass (.gone .record)))) nofun; simp only [Cell.Agree] at this; exact this.trans start.record
    · obtain ⟨before, there, hangs⟩ := adds.item_old record idle found on
      exact start.alone key before there (on.imp_right hangs.trans)
    · refine Std.ExtTreeMap.ext_getElem? fun y => ?_
      cases found : (t.owners.getD o.id ∅)[y]? with
      | none => simp
      | some a =>
        have := adds.region_old formed rest'.formed record idle (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl))
        rw [start.unowning] at this; simp at this
    · cases found : t.slots.multiInstanceMap[o.id]? with
      | none => rfl
      | some run =>
        rcases adds.bodies _ _ found with ⟨_, no, _⟩ | ⟨_, new⟩
        · rw [start.unlooped] at no; cases no
        · exact new.elim (fun no => by rw [start.record] at no; cases no) fun no => absurd no idle
    · have := same (.token v) (.inr rfl) nofun; simp only [Cell.Agree] at this; exact this.trans start.untokened
  refine ⟨at_, fun y ran => ?_⟩
  have more := catch_adds wired catch_ at_ ran
  exact ⟨(wholes whole' at_ ran).mixed.placed.1, more.compact, more.quiet, more.running⟩

/-- **It waits on beside any unit apart from it.** -/
theorem Catches.beside (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (known : Catches ctx v item fired o type_ flows s) {w : UnitKey} {p : Own} {e' : Effect} {F W : Foot} {run : State → Outcome} {Holds : State → Prop}
    (a : Neighbour ctx w p e' F W run Holds s) (sep : Sep s p (catchOwn o)) (unrelated : Unrelated w v) (rest : Rested ctx.program s) (ran : run s = .ok t) : Catches ctx v item fired o type_ flows t := by
  have near := known.neighbour wired asked whole
  have cells := (K5bGeneral.tells_apart rest.formed (Kind.idle_of rest) whole.called a.tells near.tells sep unrelated a.seat near.seat).1
  have same : ∀ c, (catchWide v item o s).reads c → c ≠ .running → c.Agree s t := fun c read own => a.still ran fun written => (cells c (a.writes c written) own).1 read
  have adds := a.adds t ran
  refine ⟨known.catch_, (near.lasts p t sep a.tells.waits adds (a.whole t ran) same).1, ?_, ?_⟩
  · have := same (.scope o.scope) (.inl (.inr (.pass (.placed (.scope (List.suffix_refl _)))))) nofun; simp only [Cell.Agree] at this
    exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (this ▸ Std.ExtTreeMap.mem_iff_isSome_getElem?.mp known.stands)
  · cases found : t.slots.heldMap[o.id]? with
    | none => rfl
    | some e =>
      rcases adds.held _ e found with ⟨_, no⟩ | ⟨_, new⟩
      · rw [known.unheld] at no; cases no
      · exact new.elim (fun no => by rw [known.at_.record] at no; cases no) fun no => absurd rfl (sep.acts o.id no)

end K5bCatching

#print axioms K5bCatching.Catches.neighbour
#print axioms K5bCatching.Catches.beside
