module

public import Leaving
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
import all Parking
import all Leaving

/-!
# Spike (K5b, twelfth pilot): a join fires

At a rest a ready join takes one arrival on each of its flows and queues their completions in one batch.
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
open K5bOffered (Runs)
open K5bPasses (PassStart passes passCells PassReads PassWrites pass_covers rest_told)
open K5bThroughs (sole left Fresh)
open K5bSignalled (act taken)
open K5bCancels (Gone)
open K5bPlain (unentered)
open Kernel.Feature.Flow (queued leaveSource)
open K5bLanes (erased_back erased_other)

local instance waitsJoining : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey} {Loose : ElementId → Prop} {Cls : State → Thing → Prop} {spent : Thing → Prop} {mine : OccurrenceId → Prop} {σ : ScopeOccurrenceId} {e : ElementId} {o : Occurrence}

/-! ## The end of a unit that queues completions -/

/-- The batch a join queues. -/
def batch (others : List OccurrenceId) (firing : OccurrenceId) (outgoing : List FlowId) : List Signal :=
  others.map (fun id => Signal.complete id (.flows []) (.values []) .outward) ++ [.complete firing (.flows outgoing) (.values []) .outward]

theorem batch_mem {others : List OccurrenceId} {firing : OccurrenceId} {outgoing : List FlowId} {signal : Signal} (inside : signal ∈ batch others firing outgoing) :
    ∃ id flows, signal = .complete id (.flows flows) (.values []) .outward ∧ (id ∈ others ∧ flows = [] ∨ id = firing ∧ flows = outgoing) := by
  rcases List.mem_append.mp inside with inside | inside
  · obtain ⟨id, among, rfl⟩ := List.mem_map.mp inside; exact ⟨id, [], rfl, .inl ⟨among, rfl⟩⟩
  · rw [List.mem_singleton.mp inside]; exact ⟨firing, outgoing, rfl, .inr ⟨rfl, rfl⟩⟩

theorem completion_ungrouped (wired : Wired ctx) {id : OccurrenceId} {flows : List FlowId} (none_ : t.slots.multiInstanceMap[id]? = none) : groupKey? ctx t (signalWork Registry.hooks ctx (.complete id (.flows flows) (.values []) .outward)) = .ok none := by
  unfold groupKey? finishKey? finishOf? readyKey?
  simp only [wired.stage.invariant, signalWork, none_, Option.map_none]
  rfl

/-- The end of a unit, each of its stages told. -/
theorem conclude_told {hooks : Hooks} {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId} {j : State} {shots : List Signal} {groups : List (Option UnitKey)}
    (silent : t.draft.cancelled.foldlM (fun state occurrence => hooks.cancelled ctx occurrence state) t = .ok u) (unframed : journalDraft v cause element owner u = j) (unwritten : u.writes = []) (ends : ∀ t, processEnd hooks ctx t = .ok t) (quiet : hooks.written ctx [] j = .ok j)
    (none_ : ∀ u, queueReleases ctx ([] : List WriteEvent) u = u) (queued : j.batchSignals = shots) (grouped : shots.mapM (fun signal => groupKey? ctx j (signalWork hooks ctx signal)) = .ok groups) (fresh : groupsFresh j groups = true)
    (ordered : writeAheadOfEnd j (shots.map (signalWork hooks ctx)) = false) (keyless : (fun index : Nat => (groups[index]?).join) = fun _ => none) :
    (conclude hooks ctx v cause element owner t).map (fun u => { u with reporting := [] }) = .ok { j.queueBatch v (fun _ => none) with issuing := .ofRoot .seed, issueNext := 0, reporting := [] } := by
  unfold conclude
  simp only [silent, unframed, pure, Except.pure, bind, Except.bind, ends, unwritten, List.drop_nil, quiet, none_, queued, grouped, fresh, ordered, Bool.not_true, Bool.false_eq_true, ite_false, keyless]
  rfl

theorem conclude_batch_ (wired : Wired ctx) {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId} {others : List OccurrenceId} {firing : OccurrenceId} {outgoing : List FlowId} (signals : t.batchSignals = batch others firing outgoing) (unwritten : t.writes = [])
    (unlooped : ∀ id, id ∈ others ∨ id = firing → t.slots.multiInstanceMap[id]? = none) :
    (conclude Registry.hooks ctx v cause element owner t).map (fun u => { u with reporting := [] }) = .ok (K5bTallied.closing v cause element owner t) := by
  have unlistened := K5bSilent.silent wired.stage.admitted
  have quiet : Registry.hooks.written ctx [] (journalDraft v cause element owner t) = .ok (journalDraft v cause element owner t) := by
    rw [Laws.Registry.hooks_written]
    unfold Feature.Subscriptions.offerWrites Feature.Subscriptions.offerBeside
    rfl
  have none_ : ∀ u, queueReleases ctx ([] : List WriteEvent) u = u := fun u => by simp [queueReleases, releases]
  have queued : (journalDraft v cause element owner t).batchSignals = batch others firing outgoing := by simp [Laws.Step.journalDraft_eq, signals]
  have still : ∀ id, id ∈ others ∨ id = firing → (journalDraft v cause element owner t).slots.multiInstanceMap[id]? = none := fun id which => by rw [Laws.Step.journalDraft_eq]; exact unlooped id which
  have ordered : ∀ u, writeAheadOfEnd u ((batch others firing outgoing).map (signalWork Registry.hooks ctx)) = false := fun u => by
    have all : ∀ signal ∈ batch others firing outgoing, (signalWork Registry.hooks ctx signal).changes = false := fun signal inside => by obtain ⟨_, _, rfl, _⟩ := batch_mem inside; rfl
    clear queued signals
    generalize batch others firing outgoing = shots at all ⊢
    induction shots with
    | nil => rfl
    | cons first rest ih => simp only [List.map_cons, writeAheadOfEnd, ih fun s inside => all s (.tail _ inside), all first (.head _), Bool.false_and, Bool.or_false]
  have grouped : (batch others firing outgoing).mapM (fun signal => groupKey? ctx (journalDraft v cause element owner t) (signalWork Registry.hooks ctx signal)) = .ok ((batch others firing outgoing).map fun _ => none) := by
    have keys : ∀ signal ∈ batch others firing outgoing, groupKey? ctx (journalDraft v cause element owner t) (signalWork Registry.hooks ctx signal) = .ok none := fun signal inside => by
      obtain ⟨id, flows, rfl, which⟩ := batch_mem inside; exact completion_ungrouped wired (still id (which.imp And.left And.left))
    clear quiet none_ queued signals ordered
    generalize batch others firing outgoing = shots at keys ⊢
    induction shots with
    | nil => rfl
    | cons first rest ih => simp only [List.mapM_cons, keys first (.head _), ih fun s inside => keys s (.tail _ inside), bind, Except.bind, pure, Except.pure, List.map_cons]
  have fresh : ∀ (u : State) (l : List Signal), groupsFresh u (l.map fun _ => none) = true := fun u l => by
    induction l with
    | nil => rfl
    | cons _ _ ih => exact ih
  have keyless : (fun index : Nat => (((batch others firing outgoing).map fun _ => (none : Option UnitKey))[index]?).join) = fun _ => none := by
    funext index; rw [List.getElem?_map]; cases (batch others firing outgoing)[index]? <;> rfl
  have silent : ∀ (gone : List Occurrence) (u : State), ∃ frames, gone.foldlM (fun state occurrence => Registry.hooks.cancelled ctx occurrence state) u = .ok { u with draft := { u.draft with frames } } := fun gone => by
    clear quiet none_ queued grouped fresh keyless signals unwritten ordered still
    induction gone with
    | nil => exact fun u => ⟨u.draft.frames, rfl⟩
    | cons o rest ih =>
      intro u
      obtain ⟨frames, one⟩ := unlistened.cancelled o u
      obtain ⟨frames', two⟩ := ih { u with draft := { u.draft with frames } }
      exact ⟨frames', by rw [List.foldlM_cons, one]; exact two⟩
  obtain ⟨u, silent, unframed, unwritten⟩ : ∃ u, t.draft.cancelled.foldlM (fun state occurrence => Registry.hooks.cancelled ctx occurrence state) t = .ok u ∧
      journalDraft v cause element owner u = journalDraft v cause element owner t ∧ u.writes = [] := by
    obtain ⟨frames, silent⟩ := silent t.draft.cancelled t
    exact ⟨_, silent, by simp only [Laws.Step.journalDraft_eq, Draft.transition, State.offerCounted], unwritten⟩
  exact conclude_told silent unframed unwritten unlistened.processEnd quiet none_ queued grouped (fresh _ _) (ordered _) keyless

/-! ## The join, in one piece -/

/-- The claim on an arrival: it stands at a join and no queued signal names it. -/
def Arrived_ (at_ : ElementId → Prop) (s : State) : Thing → Prop
  | .arrival id _ => ∃ o, id = o.id ∧ at_ o.element ∧ Lone o s ∧ ∀ (key : UnitKey) signal, s.queuedSignals[key]? = some signal → names signal ≠ some o.id
  | _ => False

theorem arrived_keeps {at_ : ElementId → Prop} : Keeps ctx Loose (Arrived_ at_) := fun {s t _ _ _ _ _ th} _ _ moved there other claim => by
  cases th with
  | arrival id flow =>
    obtain ⟨o, rfl, inside, lone, unnamed⟩ := claim
    have ends := (moved.others _ there other).2 o.id rfl
    refine ⟨o, rfl, inside, lone.moved moved.toMoved ends, fun key signal at_ same => ?_⟩
    rcases moved.signals key signal at_ with was | ⟨_, new, _⟩
    · exact unnamed key signal was same
    · exact (new _ same).elim ends fun gone => nomatch gone.symm.trans lone.record
  | _ => exact claim.elim

/-! ## What a firing takes -/

theorem least_some {le : Issue → Issue → Bool} : ∀ {entries : List Parked}, Parked.leastBy le entries = none → entries = [] := fun {entries} none_ => by
  rw [Laws.State.leastBy_def] at none_
  cases entries with
  | nil => rfl
  | cons first rest =>
    rw [List.foldl_cons] at none_
    refine absurd none_ ?_
    clear none_
    generalize first = best
    induction rest generalizing best with
    | nil => exact fun no => nomatch no
    | cons next rest ih =>
      rw [List.foldl_cons]
      by_cases before : le best.occurrence.ordinal next.occurrence.ordinal = true
      · simp only [before, ite_true]; exact ih best
      · simp only [before, Bool.false_eq_true, ite_false]; exact ih next

theorem continuing_among (invariant : ctx.program.options.branchSchedule = .orderInvariant) {id : OccurrenceId} {consumed : List Parked} (some_ : consumed ≠ []) : ∃ w ∈ consumed, Feature.Flow.continuing ctx id consumed = w.occurrence := by
  unfold Feature.Flow.continuing
  simp only [invariant]
  cases least : Parked.leastBy (fun a b => ctx.positionLe b a) consumed with
  | none => exact absurd (least_some least) some_
  | some w => exact ⟨w, Laws.State.leastBy_mem least, rfl⟩

theorem consumed_def (invariant : ctx.program.options.branchSchedule = .orderInvariant) {incoming : List FlowId} : Feature.Flow.consumed ctx s incoming σ = incoming.filterMap fun flow => (ctx.program.target? flow).bind fun element => s.leastParked σ element flow := by
  unfold Feature.Flow.consumed
  simp only [invariant]

theorem consumed_once (invariant : ctx.program.options.branchSchedule = .orderInvariant) {incoming : List FlowId} (once : incoming.Nodup) : ((Feature.Flow.consumed ctx s incoming σ).map (·.occurrence)).Nodup := by
  rw [consumed_def invariant]
  have flows : ∀ {flow : FlowId} {w : Parked}, ((ctx.program.target? flow).bind fun element => s.leastParked σ element flow) = some w → w.flow = flow ∧ s.slots.parkedMap[w.occurrence]? = some w.flow := fun {flow w} found => by
    obtain ⟨element, _, found⟩ := Option.bind_eq_some_iff.mp found
    exact ⟨Laws.Flow.leastParked_flow found, mem_parkedList.mp (Laws.State.leastParked_mem found).1⟩
  induction once with
  | nil => exact List.nodup_nil
  | @cons flow rest apart _ ih =>
    rw [List.filterMap_cons]
    split
    · exact ih
    · rename_i w found
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun inside => ?_, ih⟩
      obtain ⟨w', inside, same⟩ := List.mem_map.mp inside
      obtain ⟨flow', listed, found'⟩ := List.mem_filterMap.mp inside
      have one := flows found
      have two := flows found'
      rw [same] at two
      exact apart flow' listed (by rw [← one.1, ← two.1]; exact Option.some.inj (one.2.symm.trans two.2))

theorem consumed_some (invariant : ctx.program.options.branchSchedule = .orderInvariant) (formed : WellFormed ctx.program s) {incoming : List FlowId} (several : ¬ incoming.length ≤ 1) (ends : ∀ flow ∈ incoming, ctx.program.target? flow = some e)
    (ready : (Feature.Flow.filled s incoming σ).length = incoming.length) : Feature.Flow.consumed ctx s incoming σ ≠ [] := by
  cases incoming with
  | nil => simp at several
  | cons flow rest =>
    have all : Feature.Flow.filled s (flow :: rest) σ = flow :: rest := by unfold Feature.Flow.filled at ready ⊢; exact List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp ready)
    have here : flow ∈ Feature.Flow.filled s (flow :: rest) σ := by rw [all]; exact List.mem_cons_self ..
    obtain ⟨w, parked, same, at_⟩ := (Laws.State.parkedReach_iff formed.reach σ flow).mp (List.mem_filter.mp here).2
    have least := Laws.State.leastParked_eq (scope := σ) formed.parkedIndexed formed.parkedTargets (ends flow (List.mem_cons_self ..))
    cases found : s.leastParked σ e flow with
    | none =>
      have none_ := least_some (least.symm.trans found)
      have : w ∈ s.slots.parked.filter fun w => w.flow == flow && w.occurrence.scope == σ := List.mem_filter.mpr ⟨parked, by simp [same, at_]⟩
      rw [none_] at this; cases this
    | some w' =>
      intro none_
      have : w' ∈ Feature.Flow.consumed ctx s (flow :: rest) σ := by
        rw [consumed_def invariant]
        exact List.mem_filterMap.mpr ⟨flow, List.mem_cons_self .., by rw [ends flow (List.mem_cons_self ..)]; exact found⟩
      rw [none_] at this; cases this

/-! ## What a firing leaves -/

/-- What a firing leaves of the state: the arrivals it takes are gone and their completions wait. -/
structure Joined (unit : UnitKey) (consumed : List Parked) (shots : List Signal) (s t : State) : Prop where
  scopes : t.scopeMap = s.scopeMap
  records : t.occurrenceMap = s.occurrenceMap
  items : t.openItems = s.openItems
  parkedMap : t.slots.parkedMap = s.slots.parkedMap.filter fun occurrence flow => !consumed.contains { occurrence, flow }
  heldMap : t.slots.heldMap = s.slots.heldMap
  bodies : t.slots.multiInstanceMap = s.slots.multiInstanceMap
  dormant : t.slots.compensation = s.slots.compensation
  marks : t.interrupted = s.interrupted
  variables : t.variables = s.variables
  tokens : t.queuedTokens = s.queuedTokens
  signals : t.queuedSignals = shots.zipIdx.foldl (fun signals (signal, index) => signals.insert (batchKey unit (fun _ => none) index) signal) s.queuedSignals
  ran : ∀ w : UnitKey, w ≠ unit → t.transitions[w]? = s.transitions[w]?
  compact : Compact t
  quiet : t.reporting = []
  running : runningOf t = (.ofRoot .seed, 0, [], [], [], [], {})
  status : t.status = s.status

/-- What the hook makes of the state it runs in. -/
def shot (unit : UnitKey) (consumed : List Parked) (shots : List Signal) (s : State) : State :=
  let u := ({ s with issuing := unit, issueNext := 0 } : State).unpark consumed
  { u with batchSignals := u.batchSignals ++ shots }

theorem shot_shape (consumed : List Parked) (shots : List Signal) (compact : Compact s) : Compact (shot w consumed shots s) ∧ ∃ index by_ busy idled reach reporting, shot w consumed shots s =
    { s with issuing := w, issueNext := 0, slots := { s.slots with parkedMap := s.slots.parkedMap.filter fun occurrence flow => !consumed.contains { occurrence, flow }, parkedIndex := index, parkedBy := by_ }
             busyCount := busy, idled := idled, reachIn := reach, reporting := reporting, batchSignals := s.batchSignals ++ shots } := by
  unfold shot
  rw [Laws.State.unpark_eq]
  exact ⟨by compacts compact, _, _, _, _, _, _, rfl⟩

theorem shot_joined (rest : Rested ctx.program s) {consumed : List Parked} {shots : List Signal} {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId} : Joined w consumed shots s (K5bTallied.closing w cause element owner (shot w consumed shots s)) := by
  have run := rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  obtain ⟨compact, index, by_, busy, idled, reach, reporting, shape⟩ := shot_shape (w := w) consumed shots rest.compact
  rw [shape] at compact ⊢
  obtain ⟨⟨a, b, c, d, f, g, h⟩, i, j, k, l, m, n⟩ := closing_plain (v := w) cause element owner (u := _) (by exact run.2.2.1) compact (by exact run.2.2.2.2.1)
  exact ⟨a, b, c, by rw [d], by rw [d], by rw [d], by rw [d], f, g, h, by rw [i]; simp only [run.2.2.2.1, List.nil_append], j, k, l, m, n⟩

/-! ## The firing -/

/-- What the program says of every join an arrival waits at: its declaration, and that an occurrence of it leaves by its flows or by none. -/
def Meets (ctx : Ctx) (goes : ElementId → List FlowId → Prop) (e : ElementId) : Prop := ∃ header payload type_, Joins ctx e header payload type_ ∧ goes e [] ∧ goes e payload.outgoing

/-- What a firing did. -/
structure Fired (ctx : Ctx) (goes : ElementId → List FlowId → Prop) (e : ElementId) (σ : ScopeOccurrenceId) (outgoing : List FlowId) (consumed : List Parked) (others : List OccurrenceId) (firing : OccurrenceId) (unit : UnitKey) (s t : State) : Prop where
  joined : Joined unit consumed (batch others firing outgoing) s t
  unrun : s.transitions.contains unit = false
  unseeded : unit ≠ .ofRoot .seed
  offers : ∃ x round, UnitKey.offerUnit? x round = some unit
  some_ : consumed ≠ []
  once : (consumed.map (·.occurrence)).Nodup
  taken : ∀ w ∈ consumed, s.slots.parkedMap[w.occurrence]? = some w.flow ∧ w.occurrence.scope = σ ∧ w.occurrence.element = e
  others : others = (consumed.map (·.occurrence)).filter (· != firing)
  firing : ∃ w ∈ consumed, firing = w.occurrence
  ends : goes e []
  leaves : goes e outgoing

theorem join_shot (invariant : ctx.program.options.branchSchedule = .orderInvariant) {header : Header} {payload : GatewayPayload} (kind : payload.kind = .parallel) (several : ¬ payload.incoming.length ≤ 1) (quiet : s.batchSignals = []) (parked : s.slots.parkedMap.contains o.id = true)
    (ran : Registry.hooks.arriveGateway ctx header payload o { s with issuing := w, issueNext := 0 } = .ok t) (queued : t.batchSignals.isEmpty = false) :
    (Feature.Flow.filled s payload.incoming o.scope).length = payload.incoming.length ∧
      t = shot w (Feature.Flow.consumed ctx s payload.incoming o.scope) (batch (((Feature.Flow.consumed ctx s payload.incoming o.scope).map (·.occurrence)).filter (· != Feature.Flow.continuing ctx o.id (Feature.Flow.consumed ctx s payload.incoming o.scope)))
        (Feature.Flow.continuing ctx o.id (Feature.Flow.consumed ctx s payload.incoming o.scope)) payload.outgoing) s := by
  replace ran : Feature.Flow.arriveGateway ctx header payload o { s with issuing := w, issueNext := 0 } = .ok t := ran
  unfold Feature.Flow.arriveGateway Feature.Flow.gatewayRun at ran
  simp only [kind, Option.getD_some] at ran
  unfold Feature.Flow.join at ran
  split at ran
  rotate_left
  · cases ran
  simp only [several, ite_false, parked, Bool.not_true, Bool.false_and, Bool.false_eq_true, Bool.false_or, ite_true] at ran
  have same : Feature.Flow.consumed ctx { s with issuing := w, issueNext := 0 } payload.incoming o.scope = Feature.Flow.consumed ctx s payload.incoming o.scope := by
    rw [consumed_def invariant, consumed_def invariant]; rfl
  have full : Feature.Flow.filled { s with issuing := w, issueNext := 0 } payload.incoming o.scope = Feature.Flow.filled s payload.incoming o.scope := rfl
  rw [same, full] at ran
  split at ran
  · cases ran; simp [quiet] at queued
  · rename_i ready
    simp only [bind, Except.bind] at ran
    refine ⟨by simpa using ready, ?_⟩
    cases ran
    rw [Laws.Flow.completeAll_eq]
    simp only [Feature.Flow.signalComplete, Laws.State.signal_eq, shot, batch, List.append_assoc]

theorem offer_offers (invariant : ctx.program.options.branchSchedule = .orderInvariant) {x : OccurrenceId} {round : Nat} (keyed : UnitKey.offerUnit? x round = some w) (issuing : u.issuing = w) : offerFiring ctx u = true := by
  refine offerFiring_offer invariant ?_
  rw [issuing]
  rcases Laws.State.offerUnit_shape keyed with ⟨parent, index, rfl⟩ | ⟨name, rfl⟩
  · exact .inl ⟨parent, index, round, by simp⟩
  · exact .inr ⟨name, round, by simp, by simp⟩

theorem shot_ends (wired : Wired ctx) (rest : Rested ctx.program s) {x : OccurrenceId} {round : Nat} (keyed : UnitKey.offerUnit? x round = some w) {consumed : List Parked} {others : List OccurrenceId} {firing : OccurrenceId} {outgoing : List FlowId}
    (unlooped : ∀ id, id ∈ others ∨ id = firing → s.slots.multiInstanceMap[id]? = none) {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId}
    (stepped : microStep Registry.hooks ctx w cause element owner (fun _ => .ok (shot w consumed (batch others firing outgoing) s)) s = .ok t) : Joined w consumed (batch others firing outgoing) s { t with reporting := [] } := by
  have joined := shot_joined (w := w) rest (consumed := consumed) (shots := batch others firing outgoing) (cause := cause) (element := element) (owner := owner)
  have run := rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  obtain ⟨_, _, next, absorbed, does, absorbs, concludes⟩ := Laws.Step.microStep_ok stepped
  have made : next = shot w consumed (batch others firing outgoing) s := (Except.ok.inj does).symm
  obtain ⟨_, _, _, _, _, _, _, shape⟩ := shot_shape (w := w) consumed (batch others firing outgoing) rest.compact
  have issuing : next.issuing = w := by rw [made, shape]
  have signals : next.batchSignals = batch others firing outgoing := by rw [made, shape]; simp only [run.2.2.2.1, List.nil_append]
  have unwritten : next.writes = [] := by rw [made, shape]; exact run.2.2.2.2.2.1
  have bodies : next.slots.multiInstanceMap = s.slots.multiInstanceMap := by rw [made, shape]
  rw [← made] at joined
  clear made shape stepped does
  have offers := offer_offers wired.stage.invariant keyed issuing
  have still : absorbed = next := by
    unfold absorb at absorbs
    simp only [offers, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false] at absorbs
    split at absorbs <;> exact (Except.ok.inj absorbs).symm
  subst still
  have closes := conclude_batch_ (v := w) (cause := cause) (element := element) (owner := owner) wired signals unwritten fun id which => by rw [bodies]; exact unlooped id which
  rw [concludes] at closes
  have same : ({ t with reporting := [] } : State) = K5bTallied.closing w cause element owner absorbed := Except.ok.inj closes
  rw [same]
  exact joined

/-- **A join that fires, told in full**, from the claim on what waits at it. -/
theorem fire_told (wired : Wired ctx) (always : Always ctx s) {goes : ElementId → List FlowId → Prop} (arrivals : ∀ (id : OccurrenceId) flow, s.slots.parkedMap[id]? = some flow → Arrived_ (Meets ctx goes) s (.arrival id flow)) {slot : SlotKey} {p : UnitKey × State}
    (ran : fireJoin Registry.hooks ctx slot s = .ok p) : ∃ e σ outgoing consumed others firing, Fired ctx goes e σ outgoing consumed others firing p.1 s { p.2 with reporting := [] } := by
  have invariant := wired.stage.invariant
  have formed := always.rest.formed
  have run := always.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  obtain ⟨unit, after⟩ := p
  cases fireJoin_ok ran with
  | @intro gateway scope occurrence offered fires keyed stepped =>
    obtain ⟨waiting, parked, offers⟩ := offerSlot_offered fires
    obtain ⟨header, payload, o, unit', offer, rfl, queued⟩ := offerParked_ran offers
    obtain rfl : unit' = unit := Option.some.inj (offer.keyed.symm.trans keyed)
    have target := formed.parkedTargets waiting parked
    obtain ⟨o', named, ⟨header', payload', type_, joins, ends, leaves⟩, lone, _⟩ := arrivals _ _ (mem_parkedList.mp parked)
    obtain rfl : o' = o := by
      have found := offer.found
      rw [Laws.State.occurrence?_def, named, lone.record] at found; exact (by simpa using found : o' = o ∧ _).1
    have among : o' ∈ occurrenceList s.occurrenceMap := mem_occurrenceList.mpr ⟨_, lone.record⟩
    have element : waiting.occurrence.element = o'.element := by rw [named]; exact formed.owned.occurrenceElements o' among
    obtain ⟨rfl, rfl⟩ : header = header' ∧ payload = payload' := by
      obtain ⟨element', found, gateway⟩ := offer.gateway
      rw [target.target, Option.bind_some, element, joins.declared] at found
      cases found; cases gateway; exact ⟨rfl, rfl⟩
    have waits : s.slots.parkedMap[o'.id]? = some waiting.flow := named ▸ mem_parkedList.mp parked
    obtain ⟨full, rfl⟩ := join_shot invariant joins.kind joins.several run.2.2.2.1 (by rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, waits]; rfl) offer.ran queued
    have some_ := consumed_some invariant formed joins.several joins.ends full
    obtain ⟨w, inside, firing⟩ := continuing_among (id := o'.id) invariant some_
    generalize Feature.Flow.continuing ctx o'.id (Feature.Flow.consumed ctx s payload.incoming o'.scope) = last at firing stepped queued
    have taken : ∀ w ∈ Feature.Flow.consumed ctx s payload.incoming o'.scope, s.slots.parkedMap[w.occurrence]? = some w.flow ∧ w.occurrence.scope = o'.scope ∧ w.occurrence.element = o'.element := fun w inside => by
      have there := Laws.Flow.consumed_scope inside
      refine ⟨mem_parkedList.mp there.1, there.2, ?_⟩
      have := (formed.parkedTargets w there.1).target
      rw [joins.ends _ (Laws.Flow.consumed_incoming invariant inside).1] at this
      exact (Option.some.inj this).symm
    have fresh := Laws.Step.microStep_ok stepped
    refine ⟨o'.element, o'.scope, payload.outgoing, _, _, last, ?_, fresh.1, fresh.2.1, ⟨_, _, keyed⟩, some_, consumed_once invariant joins.once, taken, rfl, ⟨w, inside, firing⟩, ends, leaves⟩
    refine shot_ends wired always.rest keyed (fun id which => ?_) stepped
    have : ∃ w ∈ Feature.Flow.consumed ctx s payload.incoming o'.scope, w.occurrence = id := which.elim (fun inside => List.mem_map.mp (List.mem_filter.mp inside).1) fun same => ⟨w, inside, (same.trans firing).symm⟩
    obtain ⟨w, inside, rfl⟩ := this
    obtain ⟨o, named, _, lone, _⟩ := arrivals _ _ (taken w inside).1
    rw [named]; exact lone.unlooped

/-! ## What a firing does to what waits -/

theorem inserted_signals {key : UnitKey} {signal : Signal} : ∀ (l : List (Signal × Nat)) {m : TreeMap UnitKey Signal compare}, (l.foldl (fun signals (signal, index) => signals.insert (batchKey w (fun _ => none) index) signal) m)[key]? = some signal →
    m[key]? = some signal ∨ ∃ i, (signal, i) ∈ l ∧ key = batchKey w (fun _ => none) i
  | [], _, found => .inl found
  | (a, i) :: rest, m, found => by
    rcases inserted_signals rest found with old | ⟨index, inside, same⟩
    · rw [Std.ExtTreeMap.getElem?_insert] at old
      split at old
      · rename_i same; cases old; exact .inr ⟨i, .head _, (Std.LawfulEqCmp.eq_of_compare same).symm⟩
      · exact .inl old
    · exact .inr ⟨index, .tail _ inside, same⟩

theorem inserted_kept {key : UnitKey} {signal : Signal} (other : ∀ i, key ≠ batchKey w (fun _ => none) i) : ∀ (l : List (Signal × Nat)) {m : TreeMap UnitKey Signal compare}, m[key]? = some signal → (l.foldl (fun signals (signal, index) => signals.insert (batchKey w (fun _ => none) index) signal) m)[key]? = some signal
  | [], _, found => found
  | (a, i) :: rest, m, found => inserted_kept other rest (by rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right fun same => other i (Std.LawfulEqCmp.eq_of_compare same).symm]; exact found)

theorem batch_signal {i : Nat} : ∃ j, batchKey w (fun _ => none) i = w.signalUnit j := ⟨_, batchKey_none rfl⟩

theorem inserted_one {signal signal' : Signal} {i i' : Nat} {shots : List Signal} (one : (signal, i) ∈ shots.zipIdx) (two : (signal', i') ∈ shots.zipIdx) (names_ : ((shots.map names).Nodup)) (same : names signal = names signal') : i = i' := by
  have a := List.mem_zipIdx_iff_getElem?.mp one
  have b := List.mem_zipIdx_iff_getElem?.mp two
  have a' : (shots.map names)[i]? = some (names signal) := by rw [List.getElem?_map, a]; rfl
  have b' : (shots.map names)[i']? = some (names signal) := by rw [List.getElem?_map, b, same]; rfl
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp a'
  exact (List.getElem?_inj inside names_).mp (a'.trans b'.symm)

theorem batch_names {others : List OccurrenceId} {firing : OccurrenceId} {outgoing : List FlowId} : (batch others firing outgoing).map names = (others ++ [firing]).map some := by
  simp [batch, names, Function.comp_def]

variable {goes : ElementId → List FlowId → Prop} {outgoing : List FlowId} {consumed : List Parked} {others : List OccurrenceId} {firing : OccurrenceId}

theorem Fired.nodup (fired : Fired ctx goes e σ outgoing consumed others firing w s t) : ((batch others firing outgoing).map names).Nodup := by
  rw [batch_names, List.nodup_iff_pairwise_ne, List.pairwise_map]
  refine List.Pairwise.imp (R := (· ≠ ·)) (fun other same => other (Option.some.inj same)) ?_
  rw [← List.nodup_iff_pairwise_ne]
  rw [fired.others]
  refine List.nodup_append.mpr ⟨fired.once.filter _, by simp, fun a inside b last same => ?_⟩
  rw [List.mem_singleton.mp last] at same
  simpa [same] using (List.mem_filter.mp inside).2

/-- Each completion it queues names an arrival it took. -/
theorem Fired.names_ (fired : Fired ctx goes e σ outgoing consumed others firing w s t) {signal : Signal} (inside : signal ∈ batch others firing outgoing) :
    ∃ w ∈ consumed, ∃ flows, signal = .complete w.occurrence (.flows flows) (.values []) .outward ∧ goes e flows := by
  obtain ⟨id, flows, rfl, ⟨among, rfl⟩ | ⟨rfl, rfl⟩⟩ := batch_mem inside
  all_goals clear inside
  · rw [fired.others] at among
    obtain ⟨w, inside, rfl⟩ := List.mem_map.mp (List.mem_filter.mp among).1
    exact ⟨w, inside, _, rfl, fired.ends⟩
  · obtain ⟨w, inside, rfl⟩ := fired.firing
    exact ⟨w, inside, _, rfl, fired.leaves⟩

/-- An offer's unit is neither a token's, a signal's nor a scope occurrence's own. -/
theorem offer_other (invariant : ctx.program.options.branchSchedule = .orderInvariant) (s : State) {x : OccurrenceId} {round : Nat} (keyed : UnitKey.offerUnit? x round = some w) : (∀ (p : UnitKey) i, w ≠ p.tokenUnit i) ∧ ∀ y : ScopeOccurrenceId, UnitKey.idleUnit? y ≠ some w := by
  have offers := offer_offers (u := { s with issuing := w }) invariant keyed rfl
  refine ⟨fun p i same => ?_, fun y same => ?_⟩
  · rw [K5bLanes.tokenUnit_unoffered _ same] at offers; cases offers
  · rw [(idleUnit_other same).2.2.2 _ rfl] at offers; cases offers

theorem Lone.same (lone : Lone o s) (joined : Joined w consumed (batch others firing outgoing) s t) : Lone o t :=
  ⟨joined.records ▸ lone.record, lone.begun, lone.role, lone.continues, joined.items ▸ lone.unhosted, joined.heldMap ▸ lone.unheld, joined.bodies ▸ lone.unlooped, joined.scopes ▸ lone.unowned⟩

def Spent (consumed : List Parked) (th : Thing) : Prop := ∃ w ∈ consumed, th = .arrival w.occurrence w.flow
def Mine (consumed : List Parked) (id : OccurrenceId) : Prop := ∃ w ∈ consumed, id = w.occurrence

theorem Joined.parked_iff (joined : Joined w consumed (batch others firing outgoing) s t) {id : OccurrenceId} {flow : FlowId} : t.slots.parkedMap[id]? = some flow ↔ s.slots.parkedMap[id]? = some flow ∧ (⟨id, flow⟩ : Parked) ∉ consumed := by
  rw [joined.parkedMap, Std.ExtTreeMap.getElem?_filter', Option.filter_eq_some_iff]
  simp

theorem Fired.lone (always : Always ctx s) (fired : Fired ctx goes e σ outgoing consumed others firing w s t)
    (arrivals : ∀ (id : OccurrenceId) flow, s.slots.parkedMap[id]? = some flow → Arrived_ (Meets ctx goes) s (.arrival id flow)) {p : Parked} (inside : p ∈ consumed) : ∃ o, p.occurrence = o.id ∧ o.element = e ∧ Lone o s ∧ ∀ (key : UnitKey) signal, s.queuedSignals[key]? = some signal → names signal ≠ some o.id := by
  obtain ⟨there, _, element⟩ := fired.taken p inside
  obtain ⟨o, named, _, lone, unnamed⟩ := arrivals _ _ there
  exact ⟨o, named, by rw [← element, named]; exact (always.rest.formed.owned.occurrenceElements o (mem_occurrenceList.mpr ⟨_, lone.record⟩)).symm, lone, unnamed⟩

theorem Fired.signals (fired : Fired ctx goes e σ outgoing consumed others firing w s t) {key : UnitKey} {signal : Signal} (found : t.queuedSignals[key]? = some signal) :
    s.queuedSignals[key]? = some signal ∨ ∃ i, key = batchKey w (fun _ => none) i ∧ (signal, i) ∈ (batch others firing outgoing).zipIdx ∧ ∃ p ∈ consumed, ∃ flows, signal = .complete p.occurrence (.flows flows) (.values []) .outward ∧ goes e flows := by
  rw [fired.joined.signals] at found
  rcases inserted_signals _ found with was | ⟨i, inside, same⟩
  · exact .inl was
  · exact .inr ⟨i, same, inside, fired.names_ (signal := signal) (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp inside))⟩

theorem Fired.stays (always : Always ctx s) (fired : Fired ctx goes e σ outgoing consumed others firing w s t) {th : Thing} (there : There s th) (other : ¬ Spent consumed th) : There t th := by
  have joined := fired.joined
  cases th with
  | token k token => show t.queuedTokens[k]? = some token; rw [joined.tokens]; exact there
  | signal k signal =>
    show t.queuedSignals[k]? = some signal
    rw [joined.signals]
    refine inserted_kept (fun i same => ?_) _ there
    obtain ⟨j, is_⟩ := batch_signal (w := w) (i := i)
    have found : s.queuedSignals[k]? = some signal := there
    rw [same, is_, (always.childless fired.unrun fired.unseeded).2 j] at found
    cases found
  | room y entry => exact ⟨joined.scopes ▸ there.1, there.2⟩
  | arrival id flow => exact joined.parked_iff.mpr ⟨there, fun inside => other ⟨_, inside, rfl⟩⟩

/-- What it queues departs. -/
theorem Fired.departs (formed : WellFormed ctx.program t) (always : Always ctx s) (fired : Fired ctx goes e σ outgoing consumed others firing w s t)
    (arrivals : ∀ (id : OccurrenceId) flow, s.slots.parkedMap[id]? = some flow → Arrived_ (Meets ctx goes) s (.arrival id flow)) {i : Nat} {signal : Signal} (there : (signal, i) ∈ (batch others firing outgoing).zipIdx) {p : Parked} (among : p ∈ consumed) {flows : List FlowId}
    (made : signal = .complete p.occurrence (.flows flows) (.values []) .outward) (goes_ : goes e flows) : Departing ctx goes t (.signal (batchKey w (fun _ => none) i) signal) := by
  have joined := fired.joined
  obtain ⟨o, named, element, lone, unnamed⟩ := fired.lone always arrivals among
  have at_ := (fired.taken p among).1
  rw [named] at at_ made
  refine ⟨fun s' at_ => (by obtain ⟨j, is_⟩ := batch_signal (w := w) (i := i); exact signalUnit_unoffered s' (at_.trans is_)), o, flows, made, element ▸ goes_, formed.issued.occurrences o (mem_occurrenceList.mpr ⟨_, (lone.same joined).record⟩), lone.same joined, ?_, fun key' signal' there' same' => ?_⟩
  · cases found : t.slots.parkedMap[o.id]? with
    | none => rfl
    | some flow =>
      obtain ⟨was, out⟩ := joined.parked_iff.mp found
      cases was.symm.trans at_
      exact absurd (named ▸ among : (⟨o.id, p.flow⟩ : Parked) ∈ consumed) out
  · rcases fired.signals there' with was | ⟨i', is_, inside', _⟩
    · exact absurd same' (unnamed key' signal' was)
    · rw [is_, inserted_one inside' there fired.nodup (same'.trans (by rw [made]; rfl))]

theorem Fired.earlier (formed : WellFormed ctx.program t) (always : Always ctx s) (fired : Fired ctx goes e σ outgoing consumed others firing w s t)
    (arrivals : ∀ (id : OccurrenceId) flow, s.slots.parkedMap[id]? = some flow → Arrived_ (Meets ctx goes) s (.arrival id flow)) (births : ∀ key signal, Departing ctx goes t (.signal key signal) → Cls t (.signal key signal)) (th : Thing) (there : There t th) : There s th ∧ ¬ Spent consumed th ∨ Cls t th := by
  have joined := fired.joined
  cases th with
  | token k token =>
    have there : t.queuedTokens[k]? = some token := there
    rw [joined.tokens] at there
    exact .inl ⟨there, fun ⟨_, _, same⟩ => nomatch same⟩
  | signal k signal =>
    rcases fired.signals there with was | ⟨i, rfl, inside, p, among, flows, made, goes_⟩
    · exact .inl ⟨was, fun ⟨_, _, same⟩ => nomatch same⟩
    · exact .inr (births _ _ (fired.departs formed always arrivals inside among made goes_))
  | room y entry => exact .inl ⟨⟨joined.scopes ▸ there.1, there.2⟩, fun ⟨_, _, same⟩ => nomatch same⟩
  | arrival id flow =>
    obtain ⟨was, out⟩ := joined.parked_iff.mp there
    exact .inl ⟨was, fun ⟨p, inside, same⟩ => out (by cases same; exact inside)⟩

theorem Fired.others_ (invariant : ctx.program.options.branchSchedule = .orderInvariant) (always : Always ctx s) (fired : Fired ctx goes e σ outgoing consumed others firing w s t)
    (arrivals : ∀ (id : OccurrenceId) flow, s.slots.parkedMap[id]? = some flow → Arrived_ (Meets ctx goes) s (.arrival id flow)) (unoffered : ∀ (key : UnitKey) signal, s.queuedSignals[key]? = some signal → key ≠ w) (th : Thing) (there : There s th) (other : ¬ Spent consumed th) :
    ¬ KeyOf w th ∧ ∀ id, on s th = some id → ¬ Mine consumed id := by
  obtain ⟨x, round, keyed⟩ := fired.offers
  refine ⟨fun key => ?_, fun id rests ⟨p, inside, same⟩ => ?_⟩
  · cases th with
    | token k token => obtain ⟨q, i, is_⟩ := always.tokenKeys _ _ there; exact (offer_other invariant s keyed).1 q i ((show k = w from key).symm.trans is_)
    | signal k signal => exact unoffered k signal there key
    | room y entry => exact (offer_other invariant s keyed).2 y key
    | arrival id flow => exact key
  · obtain ⟨o, named, _, lone, unnamed⟩ := fired.lone always arrivals inside
    subst same
    cases th with
    | token => cases rests
    | signal k signal => exact unnamed k signal there (named ▸ rests)
    | room y entry => exact lone.unowned y entry there.1 (named ▸ rests)
    | arrival id flow =>
      obtain rfl : id = p.occurrence := Option.some.inj rests
      obtain rfl := Option.some.inj ((show s.slots.parkedMap[p.occurrence]? = some flow from there).symm.trans (fired.taken p inside).1)
      exact other ⟨p, inside, rfl⟩

/-- **What a firing does to what waits.** -/
theorem fired_moved (formed : WellFormed ctx.program t) (invariant : ctx.program.options.branchSchedule = .orderInvariant) (always : Always ctx s) (fired : Fired ctx goes e σ outgoing consumed others firing w s t)
    (arrivals : ∀ (id : OccurrenceId) flow, s.slots.parkedMap[id]? = some flow → Arrived_ (Meets ctx goes) s (.arrival id flow)) (unoffered : ∀ (key : UnitKey) signal, s.queuedSignals[key]? = some signal → key ≠ w)
    (births : ∀ key signal, Departing ctx goes t (.signal key signal) → Cls t (.signal key signal)) : Moved Loose Cls (Spent consumed) (Mine consumed) w σ s t := by
  have joined := fired.joined
  obtain ⟨one, first⟩ := List.exists_mem_of_ne_nil _ fired.some_
  refine { ran := joined.ran, status := joined.status, keeps := fun th there other => fired.stays always there other, back := fired.earlier formed always arrivals births, away := fun entry idle _ => idle.away always ⟨_, .parked (fired.taken one first).1 (fired.taken one first).2.1⟩
           others := fired.others_ invariant always arrivals unoffered, housed := fun _ y entry _ _ _ _ same => (by obtain ⟨_, _, same⟩ := same; cases same)
           tokens := fun k token found => .inl (joined.tokens ▸ found), signals := fun k signal found => (fired.signals found).imp (fun h => h) fun ⟨i, same, _, p, among, flows, made, _⟩ => ?_, held := fun id r found _ => joined.records ▸ found, records := fun id r found => .inl (joined.records ▸ found)
           scopes := fun z r found => .inl (joined.scopes ▸ found), items := fun k item found => .inl (joined.items ▸ found), parked := fun id r found => .inl (joined.parked_iff.mp found).1, waiting := fun id r found => .inl (joined.heldMap ▸ found)
           bodies := fun id run found => .inl ⟨run, joined.bodies ▸ found⟩, marks := fun z => .inr ⟨by rw [joined.marks], fun entry same => (by obtain ⟨_, _, same⟩ := same; cases same)⟩
           tidies := fun z tidy => .inl (tidy.fewer (fun id r found => .inl (joined.records ▸ found)) (fun k item found => .inl (joined.items ▸ found)) fun issue r found => joined.dormant ▸ found) }
  subst made
  exact ⟨(batch_signal (w := w) (i := i)).imp fun _ is_ => same.trans is_, fun id is_ => .inl ⟨p, among, (Option.some.inj is_).symm⟩, fun y is_ => .at ((Option.some.inj is_).symm.trans (fired.taken p among).2.1)⟩

theorem Fired.floor (fired : Fired ctx goes e σ outgoing consumed others firing w s t) (formed : WellFormed ctx.program s) : σ ∈ s.scopeMap :=
  have ⟨one, first⟩ := List.exists_mem_of_ne_nil _ fired.some_
  (fired.taken one first).2.1 ▸ scopeMap_of_ids formed.distinct (formed.owned.parkedScopes ⟨one.occurrence, one.flow⟩ (Laws.State.mem_parkedList.mpr (fired.taken one first).1))

/-- Where a firing is: at the arrivals it takes, and it takes no scope occurrence. -/
theorem Fired.stepped (fired : Fired ctx goes e σ outgoing consumed others firing w s t) (moved : Moved Loose Cls (Spent consumed) (Mine consumed) w σ s u) (items : u.openItems = s.openItems) (floor : σ ∈ s.scopeMap) : Stepped Loose Cls (Spent consumed) (Mine consumed) w σ s u where
  toMoved := moved
  seat := have ⟨one, first⟩ := List.exists_mem_of_ne_nil _ fired.some_; ⟨.arrival one.occurrence one.flow, (fired.taken one first).1, ⟨one, first, rfl⟩, .inl (congrArg some (fired.taken one first).2.1)⟩
  stands := floor
  wholly _ _ _ _ _ := fun ⟨_, _, same⟩ => nomatch same
  owed _ := fun ⟨p, among, same⟩ => .inl ⟨.arrival p.occurrence p.flow, (fired.taken p among).1, ⟨p, among, rfl⟩, .inl (.inl (congrArg some same.symm))⟩
  rooms _ _ := fun ⟨_, _, same⟩ => nomatch same
  outside _ _ _ _ _ _ _ _ := fun ⟨_, _, same⟩ => nomatch same
  kept _ _ found _ _ := items ▸ found

/-- **A round's join is a step the class keeps**: what a class needs to hold a join is this. -/
theorem fires_good (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (keeps : Keeps ctx Loose Cls) (good : Good ctx Cls s) (arrived : ∀ s id flow, Cls s (.arrival id flow) → Arrived_ (Meets ctx goes) s (.arrival id flow))
    (births : ∀ s key signal, Departing ctx goes s (.signal key signal) → Cls s (.signal key signal)) {slot : SlotKey} {p : UnitKey × State}
    (ran : fireJoin Registry.hooks ctx slot s = .ok p) : Good ctx Cls { p.2 with reporting := [] } := by
  have invariant := wired.stage.invariant
  have always := good.always
  have arrivals : ∀ (id : OccurrenceId) flow, s.slots.parkedMap[id]? = some flow → Arrived_ (Meets ctx goes) s (.arrival id flow) := fun id flow there => arrived _ _ _ (good.claims (.arrival id flow) there)
  obtain ⟨e, σ, outgoing, consumed, others, firing, fired⟩ := fire_told wired always arrivals ran
  obtain ⟨x, round, keyed⟩ := fired.offers
  have step : FireStep .free Registry.hooks ctx p.1 s p.2 := fireStep_join ran
  have whole : Whole ctx { p.2 with reporting := [] } := by
    refine ⟨K5bFired.Mixed.unreport wired (always.whole.mixed.step wired asked (fun _ _ _ _ found => ?_) (.fired step)),
      K5bGeneral.unreported_calls (K5bGeneral.calls_mixed ⟨always.whole.mixed.placed.1, always.whole.calls⟩ always.whole.mixed.between (.fired step)), always.whole.references, always.whole.apart, always.whole.bound.frame fired.joined.scopes fired.joined.variables⟩
    obtain ⟨q, i, same⟩ := always.tokenKeys _ _ found
    exact ((offer_other invariant s keyed).1 q i same).elim
  have moved := fired_moved (Loose := Loose) (Cls := Cls) whole.mixed.placed.1 invariant always fired arrivals (fun key signal there same => by
    have := always.unoffered _ _ there { s with issuing := key } rfl
    rw [offer_offers invariant keyed (show ({ s with issuing := key } : State).issuing = p.1 from same)] at this; cases this) (births _)
  exact good.moved keeps whole ⟨whole.mixed.placed.1, fired.joined.compact, fired.joined.quiet, fired.joined.running⟩ (fired.stepped moved fired.joined.items (fired.floor always.rest.formed))

/-! ## An arrival, as a unit of the class -/

variable {flow : FlowId} {source : Option FlowSource}

theorem parked_lone (always : Always ctx s) (unrun : s.transitions.contains v = false) (unseeded : v ≠ .ofRoot .seed) (parks : Parks v σ o flow s t) (own : Of v o.id.ordinal) (host : o.begun = true ∧ o.role = .element ∧ o.continuation = .flow) : Lone o t := by
  have formed := always.rest.formed
  have run := always.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have untabled : Untabled v s := untabled_of formed run.1 unrun unseeded
  have new := fun (old : OccurrenceIssued s o.id) => unissued untabled own old
  have hostless : ∀ {r : Occurrence}, r ∈ occurrenceList s.occurrenceMap → r.id ≠ o.id := fun {r} inside same => by
    obtain ⟨k, found⟩ := mem_occurrenceList.mp inside
    have := formed.distinct.occurrencesKeyed _ _ found
    rw [← this, same] at found
    exact nomatch parks.absent.symm.trans found
  refine ⟨by rw [parks.records]; simp, host.1, host.2.1, host.2.2, fun key item found => ?_, ?_, ?_, fun z r found owns => ?_⟩
  · rw [parks.items] at found
    have inside : item ∈ itemList s.openItems := mem_itemList.mpr ⟨_, found⟩
    refine ⟨fun same => ?_, fun hangs => ?_⟩
    · obtain ⟨one, among, is_, _⟩ := formed.owned.itemOccurrences item inside
      exact hostless among (is_.trans ((congrArg (·.occurrence) (formed.distinct.items _ _ found)).trans same))
    · obtain ⟨one, among, is_, _⟩ := formed.owned.attachments item inside _ hangs; exact hostless among is_
  · rw [parks.heldMap]
    cases found : s.slots.heldMap[o.id]? with
    | none => rfl
    | some r => exact (new (formed.covered.held _ _ found).2.2).elim
  · rw [parks.bodies]
    cases found : s.slots.multiInstanceMap[o.id]? with
    | none => rfl
    | some r => exact (new (formed.settled.bodies (r.asRun o.id) (by rw [Laws.State.multiInstances_eq, mem_multiInstanceList]; simpa using found)).1).elim
  · rw [parks.scopes] at found
    obtain ⟨one, among, is_, _⟩ := formed.owned.scopeOwners r (mem_scopeList.mpr ⟨_, found⟩) _ owns; exact hostless among is_

/-- **An arrival at a join** is a unit the class may hold. -/
theorem parks_acts (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (good : Good ctx Cls s) (named : Named ctx Cls) (waits : s.queuedTokens[v]? = some (.flow flow σ source)) (unrun : s.transitions.contains v = false) (unseeded : v ≠ .ofRoot .seed) {header : Header} {payload : GatewayPayload} {type_ : String}
    (target : ctx.program.target? flow = some e) (joins : Joins ctx e header payload type_) {at_ : ElementId → Prop} (inside : at_ e) (births : ∀ t id flow, Arrived_ at_ t (.arrival id flow) → Cls t (.arrival id flow)) : Acts ctx Loose Cls v (.token v (.flow flow σ source)) s := by
  have always := good.always
  have start := arrives always asked waits unrun
  refine .quiet (park_neighbour wired asked always.whole joins target unseeded ⟨start, unsignalled always waits⟩) (fun _ _ => token_run) rfl (token_stands always waits) plain_own (fun _ no => nomatch no) (fun _ _ => closer_quiet) fun t ran => ?_
  have parks := token_parked wired joins target unseeded start (token_run.mp ran)
  have untabled : Untabled v s := start.untabled unseeded
  have lone := parked_lone always unrun unseeded parks ⟨_, rfl⟩ ⟨rfl, rfl, rfl⟩
  refine moved_plain (parked_moved always waits rfl parks rfl (births t _ _ ⟨begunTask v flow e σ, rfl, inside, lone, fun key signal at_ same => ?_⟩))
  rw [parks.signals] at at_
  exact unissued (id := (begunTask v flow e σ).id) untabled ⟨_, rfl⟩ (named s always key signal (good.claims (.signal key signal) at_) _ same)

end K5bAlways

#print axioms K5bAlways.fire_told
#print axioms K5bAlways.fired_moved
#print axioms K5bAlways.fires_good
#print axioms K5bAlways.parks_acts
