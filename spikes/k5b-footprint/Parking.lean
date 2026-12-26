module

public import Family
public import Parks
public import Swaps
public import Moves
public import Meeting
public import Closes
public import Paths
public import Mingling
public import Passers
public import Homing
import all Homing
import all Mingling
import all Passers
import all Neighbours
import all Mixing
import all EqualLeave
import all EqualEffect
import all Tended
import all Broods
import all Meeting
import all Paths
import all Closes
import all Queued
import all Lanes
import all Allots
import all Passages
import all Throughs
import all Crossing
import all Exits
import all Closers
import all Born
import all Lines
import all Kinds
import all Batch
import all Survive
import all Inner
import all Solo
import all Signalled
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
import all Crosses
import all Fired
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
import all Accounts
import all Fork
import all Alone
import all Twins
import all Ties
import all Exchange
import all Growing
import all Due
import all Heirs
import all Tells
import all Bared
import all Arrived
import all Begun
import all Strands
import all Kernel.State.ParkedOrder
import all Kernel.Laws.State
import all Kernel.Step.Order
import all Kernel.Step.Offer
import all Moves
import all Tying
import all Swaps
import all Always
import all Swaps
import all Homing
import all Arriving
import all Shifting
import all Queued
import all Mingling
import all Mixing
import all Exchange
import all Ties
import all Due
import all Paths
import all Closes
import all Squares
import all Acting
import all Freely
import all Family
import all Parks

/-!
# Spike (K5b, twelfth pilot): a join, first half: an arrival parks

The kind added after the others. A token whose Parallel Gateway several flows lead to begins the Gateway's occurrence and parks it: it queues nothing.
-/

@[expose] public section

namespace K5bAlways

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.Proofs.Concurrency.Metered Kernel.Proofs.Concurrency.Schedules
open Kernel.State (atOrBelow below)
open K5bGeneral K5bClosers K5bDue K5bTies K5bExchange K5bUnit K5bTwins
open K5bTallied (tally)
open K5bAccuracy (Wired)
open K5bTwins (Busies)
open K5bThroughs (Through Sends)
open K5bLanes (Halts Halted Nested idleUnit_other unlike tokenUnit_unoffered signalUnit_unoffered closer_quiet closer_halts token_run signal_run idle_run)
open Kernel.Feature.Flow (queued leaveSource)
open K5bArrived (ArriveStart Quiet quiet_ends quiet_concludes)
open K5bUnit (ended opened)
open K5bLanes (erased_back erased_other)
open K5bParks (Arriving park_runs)

local instance waitsParking : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey} {Loose : ElementId → Prop} {Cls : State → Thing → Prop} {flow : FlowId} {σ : ScopeOccurrenceId} {source : Option FlowSource} {e : ElementId} {o : Occurrence}

/-- A Parallel Gateway where several flows join. -/
structure Joins (ctx : Ctx) (e : ElementId) (header : Header) (payload : GatewayPayload) (type_ : String) : Prop where
  declared : ctx.program.element? e = some (.gateway header payload)
  kind : payload.kind = .parallel
  several : ¬ payload.incoming.length ≤ 1
  typed : ctx.program.sourceType? e = some type_
  unmarked : (ctx.program.element? e).any (·.jobBefore) = false
  quiet : ¬ K5bAccuracy.Terminates ctx e
  /-- Its flows are its own, each listed once. -/
  ends : ∀ flow ∈ payload.incoming, ctx.program.target? flow = some e
  once : payload.incoming.Nodup

variable {header : Header} {payload : GatewayPayload} {type_ : String}

theorem Joins.dispatches (wired : Wired ctx) (joins : Joins ctx e header payload type_) (target : ctx.program.target? flow = some e) (at_ : o.element = e) (came : o.incoming = some flow) (absent : u.slots.parkedMap[o.id]? = none) (same : o.id.element = e) :
    dispatch Registry.hooks ctx o {} [] u = .ok (u.park { occurrence := o.id, flow }) := by
  have unlistened := K5bSilent.silent wired.stage.admitted
  have runs : Registry.hooks.opensArms ctx header payload o = false := by
    show Feature.Flow.opensArms ctx header payload o = false
    unfold Feature.Flow.opensArms Feature.Flow.gatewayRun; simp [joins.kind]
  have parks : Feature.Flow.parksOnly ctx = true := by unfold Feature.Flow.parksOnly; rw [wired.stage.invariant]
  have does : Registry.hooks.arriveGateway ctx header payload o u = .ok (u.park { occurrence := o.id, flow }) := by
    show Feature.Flow.arriveGateway ctx header payload o u = _
    have fresh : u.slots.parkedMap.contains o.id = false := by rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, absent]; rfl
    unfold Feature.Flow.arriveGateway Feature.Flow.gatewayRun Feature.Flow.join
    simp only [joins.kind, came, joins.several, ite_false, fresh, target, same, parks, Bool.not_false, Bool.true_and, bne_self_eq_false, Bool.false_eq_true, Bool.true_or, ite_true, Option.getD_some]
  have enters : entryOf Registry.hooks ctx o {} [] u = .ok (u, some { behave := Registry.hooks.arriveGateway ctx header payload o }) := by
    unfold entryOf
    have unlooped : bodyLoop? (.gateway header payload) o = none := by simp [bodyLoop?, Element.envelope?]
    simp only [at_, joins.declared, unlooped, List.isEmpty_nil, ite_true]
    unfold gatewayEntry
    rw [runs]
  unfold dispatch runStages
  simp only [enters, bind, Except.bind]
  unfold afterEntry openStage
  simp only [Bool.not_false, Option.isNone_none, Bool.true_and, ite_true, unlistened.listen, bind, Except.bind, pure, Except.pure]
  rw [ite_eq_right (by decide +kernel), ite_eq_left (by decide +kernel), does]

/-- The state it parks in. -/
def parked (v : UnitKey) (flow : FlowId) (e : ElementId) (σ : ScopeOccurrenceId) (type_ : String) (s : State) : State :=
  (openedTask v flow e σ type_ s).1.park { occurrence := (begunTask v flow e σ).id, flow }

/-- No arrival stands parked under an occurrence that a unit not run yet will make. -/
theorem unparked_ (start : ArriveStart ctx v flow σ source s) (unseeded : v ≠ .ofRoot .seed) {index : Nat} : s.slots.parkedMap[(⟨σ, e, .fresh v index⟩ : OccurrenceId)]? = none := by
  cases found : s.slots.parkedMap[(⟨σ, e, .fresh v index⟩ : OccurrenceId)]? with
  | none => rfl
  | some flow =>
    have issued := (start.site.rest.formed.settled.parked ⟨_, flow⟩ (Laws.State.mem_parkedList.mpr found)).1
    exact (unissued (start.untabled unseeded) ⟨index, rfl⟩ issued).elim

theorem opened_arriving (unseeded : v ≠ .ofRoot .seed) (start : ArriveStart ctx v flow σ source s) : Arriving v (begunTask v flow e σ) (openedTask v flow e σ type_ s).1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, issuing, slots, _⟩ := openedTask_kept (u := v) (f := flow) (d := e) (σ := σ) (type_ := type_) s
  exact ⟨issuing, by rw [slots]; exact unparked_ start unseeded⟩

theorem parked_quiet (unseeded : v ≠ .ofRoot .seed) (start : ArriveStart ctx v flow σ source s) : Quiet v (parked v flow e σ type_ s) := by
  have run := start.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  obtain ⟨_, _, _, _, _, _, signals, intents, writes, cancelled, issuing, _, _⟩ := openedTask_kept (u := v) (f := flow) (d := e) (σ := σ) (type_ := type_) s
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
  all_goals unfold parked; simp only [Laws.State.park_eq]
  · exact issuing
  · exact signals.trans run.2.2.2.1
  · exact intents.trans run.2.2.2.2.1
  · exact cancelled.trans (by rw [run.2.2.2.2.2.2])
  · exact writes.trans run.2.2.2.2.2.1

/-- **The unit, in one piece.** -/
theorem token_parks (wired : Wired ctx) (joins : Joins ctx e header payload type_) (target : ctx.program.target? flow = some e) (unseeded : v ≠ .ofRoot .seed) (start : ArriveStart ctx v flow σ source s) :
    tokenUnit Registry.hooks ctx v (.flow flow σ source) s = .ok (ended ctx v flow σ e (parked v flow e σ type_ s)) := by
  have site := start.site
  have open_ := K5bUnit.opened_open unseeded site
  have standing : (opened v s).stands σ = true := by
    unfold State.stands State.scopeOf?
    obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp open_.stands)
    rw [found]
    simp [Option.filter, (K5bUnit.opened_formed unseeded site).distinct.scopesKeyed _ _ found]
  have unlistened := K5bSilent.silent wired.stage.admitted
  have role : roleOf ctx.program { element := e, scope := σ, incoming := some flow } = .element := by unfold roleOf; simp [joins.declared, Element.envelope?, Continuation.body?]
  have deferred_ := fun a b => Laws.Step.deferred_unmarked (K5bThrown.unmarked wired) a b
  have made_ : (opened v s).beginOccurrence { element := e, scope := σ, incoming := some flow } .element type_ = ((openedTask v flow e σ type_ s).1, begunTask v flow e σ) :=
    Prod.ext rfl (openedTask_eq v flow e σ type_ s)
  have body : arrive Registry.hooks ctx flow σ source (opened v s) = .ok (parked v flow e σ type_ s) := by
    unfold arrive takeFlow
    simp only [target, requireScope, standing, ite_true, unlistened.take, bind, Except.bind, pure, Except.pure, joins.unmarked]
    simp only [reduceCtorEq, beq_iff_eq, ite_false, Bool.not_true, Bool.false_eq_true, ite_true, show ((Heard.silent == Heard.raised) = false) from rfl, show ((Heard.silent == Heard.silent) = true) from rfl]
    show begin Registry.hooks ctx { element := e, scope := σ, incoming := some flow } (opened v s) = _
    unfold begin
    simp only [joins.typed, requireScope, standing, ite_true, role, made_, deferred_, bind, Except.bind]
    exact joins.dispatches wired target rfl rfl (opened_arriving (type_ := type_) unseeded start).unparked rfl
  have run := site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have unrun : (s.takeToken v).transitions.contains v = false := by simpa [takeToken_eq] using site.unrun
  have before : (s.takeToken v).batchSignals.length = 0 := by simp [takeToken_eq, run.2.2.2.1]
  have after := parked_quiet (e := e) (type_ := type_) unseeded start
  have absorbed : absorb Registry.hooks ctx 0 (parked v flow e σ type_ s) = .ok (parked v flow e σ type_ s) := by unfold absorb; simp [after.written.signals]
  unfold tokenUnit moveToken microStep
  simp only [target, unrun, beq_eq_false_iff_ne.mpr unseeded, Bool.or_false, Bool.false_eq_true, ite_false, deferred_, before]
  change Except.map _ (Except.mapError _ ((arrive Registry.hooks ctx flow σ source (opened v s)).bind _)) = _
  rw [body]
  simp only [Except.bind, bind, absorbed, quiet_concludes unlistened after]
  rfl

/-- **It runs in its own cells.** -/
theorem park_held (wired : Wired ctx) (joins : Joins ctx e header payload type_) (target : ctx.program.target? flow = some e) (unseeded : v ≠ .ofRoot .seed) (start : TokenAt ctx v flow σ source s) :
    K5bOffered.Runs (TokenAt ctx v flow σ source) (lift (tokenUnit Registry.hooks ctx v (.flow flow σ source))) (passFoot v σ s) s := by
  refine K5bOffered.Runs.relabel (g := andThen (fun s => .ok ((openedTask v flow e σ type_ s).1, ())) (fun _ => andThen (lift fun u => .ok (u.park { occurrence := (begunTask v flow e σ).id, flow })) fun _ t => .ok (ended ctx v flow σ e t, ()))) ?_ start
    fun s' start' => ⟨_root_.id, by simp [lift, andThen, token_parks wired joins target unseeded start'.1, Except.map, Except.mapError]; rfl⟩
  refine K5bOffered.Runs.next (Then := K5bArrived.Arrives ctx v flow σ source e type_) K5bInner.nest_covers
    (((K5bOffered.Runs.mk (openedTask_local (start.1.absent unseeded)) (fun _ _ _ e ran => by cases ran) : K5bOffered.Runs (TokenAt ctx v flow σ source) (fun s => .ok (openedTask v flow e σ type_ s)) _ s).map (fun _ => ()) fun _ => rfl)) start ?_
    fun u t _ held _ ran => by cases ran; exact ⟨u, held.1, rfl⟩
  intro t _ ran
  cases ran
  have arrives : K5bArrived.Arrives ctx v flow σ source e type_ (openedTask v flow e σ type_ s).1 := ⟨_, start.1, rfl⟩
  have arriving : ∀ u, K5bArrived.Arrives ctx v flow σ source e type_ u → Arriving v (begunTask v flow e σ) u := fun u ⟨_, at_, same⟩ => same ▸ opened_arriving unseeded at_
  refine K5bOffered.Runs.next (Then := Quiet v) K5bInner.nest_covers (((park_runs (occurrence := begunTask v flow e σ) flow (arriving _ arrives)).on arrives arriving fun _ _ => rfl).widen (fun c read => .own (K5bParks.ParkCells.owned ⟨0, rfl⟩ read)) (fun c written => K5bParks.ParkCells.owned ⟨0, rfl⟩ written) K5bInner.nest_covers) arrives ?_
    fun u t _ held _ ran => by obtain ⟨_, at_, rfl⟩ := held; cases ran; exact parked_quiet unseeded at_
  intro t _ ran
  cases ran
  exact (quiet_ends (parked_quiet unseeded start.1)).widen (fun _ => .own) (fun _ own => own) K5bInner.nest_covers

/-! ## What it leaves -/

/-- What an arrival's unit leaves: its occurrence begun and parked, its token gone, all else as it was. -/
structure Parks (v : UnitKey) (σ : ScopeOccurrenceId) (o : Occurrence) (flow : FlowId) (s t : State) : Prop where
  scopes : t.scopeMap = s.scopeMap
  records : t.occurrenceMap = s.occurrenceMap.insert o.id o
  items : t.openItems = s.openItems
  parkedMap : t.slots.parkedMap = s.slots.parkedMap.insert o.id flow
  heldMap : t.slots.heldMap = s.slots.heldMap
  bodies : t.slots.multiInstanceMap = s.slots.multiInstanceMap
  dormant : t.slots.compensation = s.slots.compensation
  marks : t.interrupted = s.interrupted
  variables : t.variables = s.variables
  tokens : t.queuedTokens = s.queuedTokens.erase v
  signals : t.queuedSignals = s.queuedSignals
  ran : ∀ w : UnitKey, w ≠ v → t.transitions[w]? = s.transitions[w]?
  compact : Compact t
  quiet : t.reporting = []
  running : runningOf t = (.ofRoot .seed, 0, [], [], [], [], {})
  status : t.status = s.status
  absent : s.occurrenceMap[o.id]? = none
  unparked : s.slots.parkedMap[o.id]? = none
  own : o.begun = true ∧ o.scope = σ ∧ o.role = .element ∧ o.continuation = .flow

/-- **How any unit ends that queues no token**: what it leaves beside its journal and its signals. -/
theorem closing_plain (cause : Cause) (element : Option ElementId) (owner : ScopeOccurrenceId) (tokens : u.batchTokens = []) (compact : Compact u) (intents : u.batchIntents = []) :
    let t := K5bTallied.closing v cause element owner u
    (t.scopeMap = u.scopeMap ∧ t.occurrenceMap = u.occurrenceMap ∧ t.openItems = u.openItems ∧ t.slots = u.slots ∧ t.interrupted = u.interrupted ∧ t.variables = u.variables ∧ t.queuedTokens = u.queuedTokens) ∧
      t.queuedSignals = u.batchSignals.zipIdx.foldl (fun signals (signal, index) => signals.insert (batchKey v (fun _ => none) index) signal) u.queuedSignals ∧
      (∀ w : UnitKey, w ≠ v → t.transitions[w]? = u.transitions[w]?) ∧ Compact t ∧ t.reporting = [] ∧ runningOf t = (.ofRoot .seed, 0, [], [], [], [], {}) ∧ t.status = u.status := by
  have ends := queueBatch_compact (journalDraft_compact compact v cause element owner) v fun _ => none
  have small : Compact (K5bTallied.closing v cause element owner u) := ⟨ends.busyCount, ends.calledIn, ends.offerRounds, ends.tokensIn, ends.reachIn, ends.registry⟩
  unfold K5bTallied.closing at small ⊢
  simp only [queueBatch_grouped_eq, Laws.Step.journalDraft_eq, tokens] at small ⊢
  exact ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, rfl⟩, trivial, fun w other => by rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right (fun same => other (Std.LawfulEqCmp.eq_of_compare same).symm)], small, trivial, by simp [runningOf, intents], trivial⟩

/-- **What parking an arrival changes**, whatever the state. -/
theorem park_shape {id : OccurrenceId} (absent : u.slots.parkedMap[id]? = none) (compact : Compact u) : Compact (u.park { occurrence := id, flow }) ∧ ∃ index by_ busy idled reach reporting, u.park { occurrence := id, flow } =
    { u with slots := { u.slots with parkedMap := u.slots.parkedMap.insert id flow, parkedIndex := index, parkedBy := by_ }, busyCount := busy, idled := idled, reachIn := reach, reporting := reporting } := by
  rw [Laws.State.park_eq]
  simp only [absent, Option.toList_none, List.map_nil, List.flatMap_nil]
  exact ⟨by compacts compact, _, _, _, _, _, _, rfl⟩

theorem token_parked (wired : Wired ctx) (joins : Joins ctx e header payload type_) (target : ctx.program.target? flow = some e) (unseeded : v ≠ .ofRoot .seed) (start : ArriveStart ctx v flow σ source s)
    (ran : tokenUnit Registry.hooks ctx v (.flow flow σ source) s = .ok t) : Parks v σ (begunTask v flow e σ) flow s t := by
  rw [token_parks wired joins target unseeded start] at ran
  cases ran
  have quiet := parked_quiet (e := e) (type_ := type_) unseeded start
  have shaped : ended ctx v flow σ e (parked v flow e σ type_ s) = K5bTallied.closing v (.arrive flow) (some e) σ (parked v flow e σ type_ s) := by
    have unlistened := K5bSilent.silent wired.stage.admitted
    have one := K5bTallied.closes (v := v) (cause := .arrive flow) (element := some e) (owner := σ) unlistened quiet.written.signals quiet.unwritten
    rw [quiet_concludes unlistened quiet] at one
    exact Except.ok.inj one
  rw [shaped]
  have run := start.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  obtain ⟨scopes, variables, _, _, items, _, _, intents, _, _, _, slots, _⟩ := openedTask_kept (u := v) (f := flow) (d := e) (σ := σ) (type_ := type_) s
  obtain ⟨records, tokens, batch, _⟩ := K5bArrived.opened_shape (flow := flow) (type_ := type_) (start.absent (task := e) unseeded)
  have kept : (openedTask v flow e σ type_ s).1.interrupted = s.interrupted ∧ (openedTask v flow e σ type_ s).1.queuedSignals = s.queuedSignals ∧ (openedTask v flow e σ type_ s).1.transitions = s.transitions ∧ (openedTask v flow e σ type_ s).1.status = s.status := by
    simp [openedTask, beginOccurrence_eq, takeToken_eq]
  obtain ⟨small, _, _, _, _, _, _, shape⟩ := park_shape (flow := flow) (opened_arriving (e := e) (type_ := type_) unseeded start).unparked (openedTask_compact start.site.rest.compact v flow e σ type_)
  change Compact (parked v flow e σ type_ s) at small
  change parked v flow e σ type_ s = _ at shape
  have intents' := quiet.written.intents
  have signals' := quiet.written.signals
  generalize parked v flow e σ type_ s = w at small shape intents' signals' ⊢
  generalize (openedTask v flow e σ type_ s).1 = z at *
  have tokens' : w.batchTokens = [] := by rw [shape]; exact batch.trans run.2.2.1
  obtain ⟨⟨p1, p2, p3, p4, p5, p6, p7⟩, q, r, k, l, m, n⟩ := closing_plain (v := v) (.arrive flow) (some e) σ tokens' small intents'
  exact ⟨p1.trans (by rw [shape]; exact scopes), p2.trans (by rw [shape]; exact records), p3.trans (by rw [shape]; exact items), by rw [p4, shape, ← slots], by rw [p4, shape, ← slots],
    by rw [p4, shape, ← slots], by rw [p4, shape, ← slots], p5.trans (by rw [shape]; exact kept.1), p6.trans (by rw [shape]; exact variables), p7.trans (by rw [shape]; exact tokens),
    q.trans (by rw [signals', shape]; exact kept.2.1), fun w other => (r w other).trans (by rw [shape]; exact congrArg (·[w]?) kept.2.2.1), k, l, m, n.trans (by rw [shape]; exact kept.2.2.2), start.absent unseeded, unparked_ start unseeded, rfl, rfl, rfl, rfl⟩

/-! ## The kind -/

theorem parks_adds (parks : Parks v σ o flow s t) (at_ : o.id.scope = σ) : Adds ⟨σ, none, false⟩ s t :=
  { compact := parks.compact, quiet := parks.quiet, running := parks.running, runless := fun none_ => by rw [parks.dormant]; exact none_, bound := fun bound => bound.frame parks.scopes parks.variables, items := fun key item found => .inl ⟨item, parks.items ▸ found, rfl⟩,
    records := fun id r found => by
      rw [parks.records, Std.ExtTreeMap.getElem?_insert] at found
      split at found
      · rename_i same; rw [← Std.LawfulEqCmp.eq_of_compare same, at_]; exact .inr (Lies.here _)
      · exact .inl ⟨r, found⟩
    scopes := fun y e found => .inl (parks.scopes ▸ found), steady := fun y e found => .inl (parks.scopes ▸ found), held := fun id e found => .inl ⟨e, parks.heldMap ▸ found⟩
    parked := fun id f found => by
      rw [parks.parkedMap, Std.ExtTreeMap.getElem?_insert] at found
      split at found
      · rename_i same; rw [← Std.LawfulEqCmp.eq_of_compare same, at_]; exact .inr (Lies.here _)
      · exact .inl ⟨f, found⟩
    tokens := fun unit token found => .inl (by rw [parks.tokens, Std.ExtTreeMap.getElem?_erase] at found; split at found; · cases found
                                               · exact found)
    retained := fun i r found => .inl ⟨r, parks.dormant ▸ found, rfl⟩, bodies := fun id r found => .inl ⟨r, parks.bodies ▸ found, rfl⟩ }

/-- **An arrival at a join** is a unit any other may stand beside. -/
theorem park_neighbour (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (joins : Joins ctx e header payload type_) (target : ctx.program.target? flow = some e) (unseeded : v ≠ .ofRoot .seed) (start : TokenAt ctx v flow σ source s) :
    Neighbour ctx v ⟨σ, none, false⟩ (K5bLeaves.choosingEffect ⟨σ, e⟩ {}) (passFoot v σ s) (passWide v σ s) (tokenUnit Registry.hooks ctx v (.flow flow σ source)) (TokenAt ctx v flow σ source) s := by
  have parks := fun {u y : State} (at_ : TokenAt ctx v flow σ source u) (ran : tokenUnit Registry.hooks ctx v (.flow flow σ source) u = .ok y) => token_parked wired joins target unseeded at_.1 ran
  have wholes := fun {u y : State} (whole : Whole ctx u) (at_ : TokenAt ctx v flow σ source u) (ran : tokenUnit Registry.hooks ctx v (.flow flow σ source) u = .ok y) =>
    K5bLanes.token_whole wired asked whole at_.1.site.queued target joins.quiet ⟨(parks at_ ran).scopes, (parks at_ ran).variables⟩ ran
  refine { tells := placed_tells start.1.site.rest unseeded start.1.site.unrun (queued_stands start.1.site.rest.formed start.1.site.queued) fun token found => by rw [start.1.site.queued] at found; cases found; rfl
           reads := fun _ => .inl, writes := fun _ own => own, runs := park_held wired joins target unseeded start, holds := start, seat := nofun, adds := fun t ran => parks_adds (parks start ran) rfl
           whole := fun t ran => wholes whole start ran, lasts := fun p t sep waits adds whole' same => ?_ }
  have rest' : Rested ctx.program t := ⟨whole'.mixed.placed.1, adds.compact, adds.quiet, adds.running⟩
  have at_ : TokenAt ctx v flow σ source t := by
    refine ⟨⟨⟨rest', ?_, ?_⟩, whole'.bound, adds.runless start.1.runless⟩, ?_⟩
    · have := same (.token v) (.inr (.inl rfl)) nofun; simp only [Cell.Agree] at this; exact this.trans start.1.site.queued
    · have := same (.transition v) (.inl (.own .transition)) nofun; simp only [Cell.Agree] at this
      exact (Std.ExtTreeMap.contains_eq_isSome_getElem?.trans (this ▸ rfl)).trans (Std.ExtTreeMap.contains_eq_isSome_getElem?.symm.trans start.1.site.unrun)
    · have := same (.signal v) (.inl (.own .taking)) nofun; simp only [Cell.Agree] at this; exact this.trans start.2
  exact ⟨at_, fun y ran => ⟨(wholes whole' at_ ran).mixed.placed.1, (parks at_ ran).compact, (parks at_ ran).quiet, (parks at_ ran).running⟩⟩

/-- **What it does to what waits.** -/
theorem parked_moved (always : Always ctx s) {token : Token} (waits : s.queuedTokens[v]? = some token) (at_ : token.busyScope = σ) (parks : Parks v σ o flow s t) (seat : o.id.scope = σ) (arrives : Cls t (.arrival o.id flow)) :
    Moved Loose Cls (· = .token v token) (fun _ => False) v σ s t := by
  have others := quiet_others (e := .token v token) (v := v) always waits rfl
  have unsignalled : ∀ {signal}, s.queuedSignals[v]? ≠ some signal := fun found => by obtain ⟨p, i, same⟩ := always.tokenKeys _ _ waits; exact (always.signalKeys _ _ found).1 p i same
  have old : ∀ {th : Thing}, There s th → ¬ KeyOf v th → There s th ∧ ¬ th = .token v token := fun there no => ⟨there, fun same => no (same ▸ rfl)⟩
  have record : ∀ {id : OccurrenceId} {r}, t.occurrenceMap[id]? = some r → s.occurrenceMap[id]? = some r ∨ r = o := fun {id r} found => by
    rw [parks.records, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · cases found; exact .inr rfl
    · exact .inl found
  have arrived : ∀ {id : OccurrenceId} {f}, t.slots.parkedMap[id]? = some f → s.slots.parkedMap[id]? = some f ∨ id = o.id ∧ f = flow := fun {id f} found => by
    rw [parks.parkedMap, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · rename_i same; cases found; exact .inr ⟨(Std.LawfulEqCmp.eq_of_compare same).symm, rfl⟩
    · exact .inl found
  have free := parks.unparked
  refine { ran := parks.ran, status := parks.status, keeps := fun th there other => ?_, back := fun th there => ?_, away := fun entry idle _ => idle.away always ⟨_, .token waits at_⟩, others := others, housed := fun _ y entry _ _ _ _ same => (nomatch same),
           tokens := fun k token found => .inl (erased_back (parks.tokens ▸ found)).2, signals := fun k signal found => .inl (parks.signals ▸ found), held := fun id r found _ => ?_, records := fun id r found => (record found).imp (fun h => h) fun same => .at (by rw [same]; exact parks.own.2.1),
           scopes := fun z r found => .inl (parks.scopes ▸ found), items := fun k one found => .inl (parks.items ▸ found), parked := fun id r found => (arrived found).imp (fun h => h) fun ⟨same, _⟩ => ⟨.at (same ▸ seat), .inr (same ▸ parks.absent)⟩,
           waiting := fun id r found => .inl (parks.heldMap ▸ found), bodies := fun id run found => .inl ⟨run, parks.bodies ▸ found⟩, marks := fun z => .inr ⟨by rw [parks.marks], fun entry same => nomatch same⟩,
           tidies := fun z tidy => .inl (tidy.fewer (fun id r found => (record found).imp (fun h => h) fun same => by rw [same]; exact parks.own.1) (fun k one found => .inl (parks.items ▸ found)) fun issue r found => parks.dormant ▸ found) }
  · have no := (others th there other).1
    cases th with
    | token k token => show t.queuedTokens[k]? = some token; rw [parks.tokens, erased_other no]; exact there
    | signal k signal => show t.queuedSignals[k]? = some signal; rw [parks.signals]; exact there
    | room y entry => exact ⟨parks.scopes ▸ there.1, there.2⟩
    | arrival id f =>
      show t.slots.parkedMap[id]? = some f
      rw [parks.parkedMap, Std.ExtTreeMap.getElem?_insert, ite_eq_right fun same => ?_]
      · exact there
      · have : s.slots.parkedMap[id]? = some f := there
        rw [← Std.LawfulEqCmp.eq_of_compare same, free] at this; cases this
  · cases th with
    | token k token => have := erased_back (m := s.queuedTokens) (parks.tokens ▸ (show t.queuedTokens[k]? = some token from there)); exact .inl (old (th := .token k token) this.2 this.1)
    | signal k signal => have was : s.queuedSignals[k]? = some signal := parks.signals ▸ there; exact .inl (old (th := .signal k signal) was fun same => unsignalled (same ▸ was))
    | room y entry => exact .inl ⟨⟨parks.scopes ▸ there.1, there.2⟩, fun same => nomatch same⟩
    | arrival id f => exact (arrived there).imp (fun was => ⟨was, fun same => nomatch same⟩) fun ⟨same, is_⟩ => by subst same; subst is_; exact arrives
  · rw [parks.records, Std.ExtTreeMap.getElem?_insert, ite_eq_right fun same => ?_]
    · exact found
    · have := parks.absent; rw [Std.LawfulEqCmp.eq_of_compare same, found] at this; cases this

end K5bAlways

#print axioms K5bAlways.token_parked
#print axioms K5bAlways.park_neighbour
#print axioms K5bAlways.parked_moved
