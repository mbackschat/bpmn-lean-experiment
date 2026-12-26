module

public import Parking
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

/-!
# Spike (K5b, twelfth pilot): a join, second half: a begun occurrence that completes by itself

A join that fires queues one completion for each arrival it takes. Each names an occurrence that began earlier, that owns nothing and on which nothing hangs (`Lone`),
and no other queued signal names it.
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

local instance waitsLeaving : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey} {Loose : ElementId → Prop} {Cls : State → Thing → Prop} {spent : Thing → Prop} {mine : OccurrenceId → Prop} {σ : ScopeOccurrenceId} {e : ElementId} {o : Occurrence} {type_ : String} {flows : List FlowId}

/-! ## The claim -/

/-- An occurrence that began and waits for nothing but its completion. -/
structure Lone (o : Occurrence) (s : State) : Prop where
  record : s.occurrenceMap[o.id]? = some o
  begun : o.begun = true
  role : o.role = .element
  continues : o.continuation = .flow
  unhosted : ∀ (key : ItemKey) item, s.openItems[key]? = some item → key.occurrence ≠ o.id ∧ item.attachedTo ≠ some o.id
  unheld : s.slots.heldMap[o.id]? = none
  unlooped : s.slots.multiInstanceMap[o.id]? = none
  unowned : ∀ (z : ScopeOccurrenceId) r, s.scopeMap[z]? = some r → r.occurrence ≠ some o.id

/-- Every step but its own keeps it. -/
theorem Lone.moved (lone : Lone o s) (moved : Moved Loose Cls spent mine v σ s t) (ends : ¬ mine o.id) : Lone o t := by
  have stood : ∀ {id : OccurrenceId}, mine id ∨ s.occurrenceMap[id]? = none → id ≠ o.id := fun gone same => by
    subst same; exact gone.elim ends fun gone => nomatch gone.symm.trans lone.record
  refine ⟨moved.held _ _ lone.record ends, lone.begun, lone.role, lone.continues, fun key item at_ => ?_, ?_, ?_, fun z r at_ owns => ?_⟩
  · rcases moved.items key item at_ with there | ⟨new, _, hung⟩
    · exact lone.unhosted key item there
    · exact ⟨stood new, fun same => (hung _ same).elim (fun new => stood new rfl) fun ⟨_, was, onto⟩ => (lone.unhosted key _ was).2 onto⟩
  · cases at_ : t.slots.heldMap[o.id]? with
    | none => rfl
    | some r => exact (moved.waiting _ _ at_).elim (fun was => nomatch lone.unheld.symm.trans was) fun new => (stood new.2 rfl).elim
  · cases at_ : t.slots.multiInstanceMap[o.id]? with
    | none => rfl
    | some r => exact (moved.bodies _ _ at_).elim (fun ⟨_, was⟩ => nomatch lone.unlooped.symm.trans was) fun new => (stood new rfl).elim
  · rcases moved.scopes z r at_ with was | ⟨_, new⟩
    · exact lone.unowned z r was owns
    · exact stood (new _ owns) rfl

/-- **The claim on a queued completion** that a join leaves by `flows`. -/
def Departing (ctx : Ctx) (goes : ElementId → List FlowId → Prop) (s : State) : Thing → Prop
  | .signal key signal => (∀ s' : State, s'.issuing = key → offerFiring ctx s' = false) ∧ ∃ o flows, signal = passes o flows ∧ goes o.element flows ∧ OccurrenceIssued s o.id ∧ Lone o s ∧ s.slots.parkedMap[o.id]? = none ∧
      ∀ (key' : UnitKey) signal', s.queuedSignals[key']? = some signal' → names signal' = some o.id → key' = key
  | _ => False

theorem departing_keeps {goes : ElementId → List FlowId → Prop} : Keeps ctx Loose (Departing ctx goes) := fun {s t _ _ _ _ _ th} _ always' moved there other claim => by
  cases th with
  | signal key signal =>
    obtain ⟨unoffered, o, flows, rfl, inside, _, lone, unparked, alone⟩ := claim
    have ends := (moved.others _ there other).2 o.id rfl
    have stood : ∀ {id : OccurrenceId}, _ ∨ s.occurrenceMap[id]? = none → id ≠ o.id := fun gone same => by
      subst same; exact gone.elim ends fun gone => nomatch gone.symm.trans lone.record
    refine ⟨unoffered, o, flows, rfl, inside, always'.rest.formed.issued.occurrences o (mem_occurrenceList.mpr ⟨_, (lone.moved moved.toMoved ends).record⟩), lone.moved moved.toMoved ends, ?_, fun key' signal' at_ same => ?_⟩
    · cases at_ : t.slots.parkedMap[o.id]? with
      | none => rfl
      | some r => exact (moved.parked _ _ at_).elim (fun was => nomatch unparked.symm.trans was) fun new => (stood new.2 rfl).elim
    · rcases moved.signals key' signal' at_ with was | ⟨_, new, _⟩
      · exact alone key' signal' was same
      · exact (stood (new _ same) rfl).elim
  | _ => exact claim.elim

/-! ## The unit, in one piece -/

/-- What the program owes of the element: it goes on by `flows`. -/
abbrev Goes (ctx : Ctx) (o : Occurrence) (type_ : String) (flows : List FlowId) : Prop := K5bThroughs.Through ctx o.element type_ (.flows flows) flows

/-- What holds of the occurrence whatever the state. -/
abbrev Settled_ (o : Occurrence) : Prop := o.begun = true ∧ o.role = .element ∧ o.continuation = .flow

theorem left_fresh (own : Settled_ o) (start : PassStart ctx v o flows s) (unoffered : ∀ s' : State, s'.issuing = v → offerFiring ctx s' = false) : Fresh ctx v o (taken v s) := by
  have run := start.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  exact ⟨start.record, own.1, own.2.1, own.2.2, ⟨s, start.site.rest.formed, rfl, rfl, start.bare⟩, start.unowning, start.unlooped, run.2.2.2.1, run.2.2.1, rfl, unoffered⟩

theorem dispatch_leaves (wired : Wired ctx) (goes : Goes ctx o type_ flows) (fresh : Fresh ctx v o u) : dispatchSignal Registry.hooks ctx (passes o flows) u = .ok (left ctx o flows u) := by
  have absorbed := goes.absorbs wired rfl fresh
  have batch : (u.signal (sole o (.flows flows))).batchSignals.drop 0 = [sole o (.flows flows)] := by
    show (u.batchSignals ++ [sole o _]).drop 0 = _
    rw [fresh.signals]; rfl
  have back : { u.signal (sole o (.flows flows)) with batchSignals := (u.signal (sole o (.flows flows))).batchSignals.take 0 } = u := by
    have same : ∀ l, l = u.batchSignals → { u with batchSignals := l } = u := fun _ is_ => by subst is_; rfl
    exact same [] fresh.signals.symm
  have plain : (finishOf? ctx (u.signal (sole o (.flows flows))) (signalWork Registry.hooks ctx (sole o (.flows flows)))).isNone = true := by
    have none_ : (u.signal (sole o (.flows flows))).slots.multiInstanceMap[o.id]? = none := fresh.unlooped
    unfold finishOf?
    simp only [wired.stage.invariant]
    simp only [signalWork, sole, none_, Option.map_none, Option.isNone_none]
  unfold absorb at absorbed
  rw [batch] at absorbed
  simp only [back, plain, fresh.unoffered _ (show (u.signal (sole o (.flows flows))).issuing = v from fresh.issuing)] at absorbed
  exact absorbed

theorem act_leaves (wired : Wired ctx) (goes : Goes ctx o type_ flows) (unseeded : v ≠ .ofRoot .seed) (start : PassStart ctx v o flows s) (fresh : Fresh ctx v o (taken v s)) :
    act ctx v (passes o flows) s = .ok (K5bTallied.closing v (.signal (signalName (passes o flows))) none State.root (left ctx o flows (taken v s))) := by
  have run := start.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have unlistened := K5bSilent.silent wired.stage.admitted
  have deferred_ := fun a b => Laws.Step.deferred_unmarked (K5bThrown.unmarked wired) a b
  have empty := K5bThroughs.left_signals (ctx := ctx) (o := o) (flows := flows) fresh.signals
  have after := K5bClosers.closes_written (v := v) unlistened goes.deaf goes.unreleased (cause := .signal (signalName (passes o flows))) (element := none) (owner := State.root) empty
  have before : s.batchSignals.length = 0 := by rw [run.2.2.2.1]; rfl
  have absorbed : absorb Registry.hooks ctx 0 (left ctx o flows (taken v s)) = .ok (left ctx o flows (taken v s)) := by unfold absorb; simp [empty]
  unfold act runEnabled
  dsimp only
  unfold microStep
  dsimp only
  rw [ite_eq_right (by rw [start.site.unrun, beq_eq_false_iff_ne.mpr unseeded]; exact Bool.false_ne_true)]
  simp only [deferred_, before]
  change Except.map _ ((Except.mapError _ ((dispatchSignal Registry.hooks ctx (passes o flows) (taken v s)).bind _)).bind _) = _
  rw [dispatch_leaves wired goes fresh]
  simp only [Except.bind, bind, absorbed]
  cases concluded : conclude Registry.hooks ctx v (.signal (signalName (passes o flows))) none State.root (left ctx o flows (taken v s)) with
  | error _ => rw [concluded] at after; cases after
  | ok _ => rw [concluded] at after; exact after

/-- What it leaves: its record gone, its tokens queued, all else as it was. -/
structure Left (v : UnitKey) (o : Occurrence) (tokens : List Token) (s t : State) : Prop where
  scopes : t.scopeMap = s.scopeMap
  records : t.occurrenceMap = s.occurrenceMap.erase o.id
  items : t.openItems = s.openItems
  slots : t.slots = s.slots
  marks : t.interrupted = s.interrupted
  variables : t.variables = s.variables
  tokens : t.queuedTokens = K5bThroughs.queuing v tokens s.queuedTokens
  signals : t.queuedSignals = s.queuedSignals.erase v
  ran : ∀ w : UnitKey, w ≠ v → t.transitions[w]? = s.transitions[w]?
  compact : Compact t
  quiet : t.reporting = []
  running : runningOf t = (.ofRoot .seed, 0, [], [], [], [], {})
  status : t.status = s.status

theorem act_left (wired : Wired ctx) (goes : Goes ctx o type_ flows) (unseeded : v ≠ .ofRoot .seed) (start : PassStart ctx v o flows s) (fresh : Fresh ctx v o (taken v s)) (ran : act ctx v (passes o flows) s = .ok t) :
    Left v o ((queued ctx false flows).map (Token.flow · o.scope (leaveSource o))) s t := by
  rw [act_leaves wired goes unseeded start fresh] at ran
  cases ran
  have run := start.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have rest := start.site.rest.compact
  obtain ⟨a, b, c, d, f, g, h, i, r, j, k, l, n⟩ := K5bThroughs.closing_left (ctx := ctx) (v := v) (o := o) (flows := flows) (.signal (signalName (passes o flows))) none State.root fresh.signals fresh.tokens
    ⟨rest.busyCount, rest.calledIn, rest.offerRounds, rest.tokensIn, rest.reachIn, rest.registry⟩ run.2.2.2.2.1
  exact ⟨a, b, c, d, f, g, h, i, r, j, k, l, n.2⟩

/-! ## Its cells -/

theorem left_shape (record : u.occurrenceMap[o.id]? = some o) (issuing : u.issuing = v) : ∃ busy reach reports, left ctx o flows u = { u with
    occurrenceMap := u.occurrenceMap.erase o.id, itemOrdinals := u.itemOrdinals.erase o.id, endRaised := u.endRaised.erase o.id, refs := u.refs.erase (key u o)
    idled := idleReport u.idled v o.busy, batchTokens := u.batchTokens ++ (queued ctx false flows).map (Token.flow · o.scope (leaveSource o))
    draft := { u.draft with ended := u.draft.ended ++ [(key u o, .completed)] }
    busyCount := busy, reachIn := reach, reporting := reports } := by
  have erases : u.refsErase u.refs o.id = u.refs.erase (key u o) := by simp [State.refsErase, record, keyOf_eq]
  unfold K5bThroughs.left
  rw [recordEnd_eq, emit_eq, withoutRecord_eq]
  simp only [erases, issuing, record, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact ⟨_, _, _, rfl⟩

/-- What the unit starts from once its signal is taken. -/
def Goeson (ctx : Ctx) (v : UnitKey) (o : Occurrence) (flows : List FlowId) (t : State) : Prop := ∃ s, PassStart ctx v o flows s ∧ t = taken v s

/-- What the completion touches of the state: its record and what the running unit keeps. -/
inductive LeftTouches (o : Occurrence) (k : OccurrenceKey) (v : UnitKey) : Cell → Prop where
  | running : LeftTouches o k v .running
  | record : LeftTouches o k v (.record o.id)
  | itemOrdinal : LeftTouches o k v (.itemOrdinal o.id)
  | endRaised : LeftTouches o k v (.endRaised o.id)
  | ref : LeftTouches o k v (.ref k)
  | idled : LeftTouches o k v (.idled v)

theorem left_untouched {k : OccurrenceKey} {tokens : List Token} {ended : Draft → Draft} {gone : List ScopeOccurrenceId} {busy reach reports} {c : Cell} (untouched : ¬ LeftTouches o k v c) : c.Agree t { t with
      occurrenceMap := t.occurrenceMap.erase o.id, itemOrdinals := t.itemOrdinals.erase o.id, endRaised := t.endRaised.erase o.id, refs := t.refs.erase k
      idled := idleReport t.idled v gone, batchTokens := t.batchTokens ++ tokens, draft := ended t.draft, busyCount := busy, reachIn := reach, reporting := reports } := by
  cases c
  case record id =>
    have no : o.id ≠ id := fun same => untouched (same ▸ .record)
    simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, no]
  case itemOrdinal id =>
    have no : o.id ≠ id := fun same => untouched (same ▸ .itemOrdinal)
    simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, no]
  case endRaised id =>
    have no : o.id ≠ id := fun same => untouched (same ▸ .endRaised)
    simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, no]
  case ref ref =>
    have no : k ≠ ref := fun same => untouched (same ▸ .ref)
    simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, no]
  case idled unit => exact idleReport_other _ _ fun same => untouched (same ▸ .idled)
  case seat => rfl
  case holder => rfl
  case itemsWhere => rfl
  case heldWhere => rfl
  case running => exact (untouched .running).elim
  case scope => rfl
  case binding => rfl
  case parked => rfl
  case calls => rfl
  all_goals exact Eq.refl _

theorem left_touched {t' : State} {k : OccurrenceKey} {tokens : List Token} {ended : Draft → Draft} {gone : List ScopeOccurrenceId} {busy reach reports busy' reach' reports'} {c : Cell} (touched : LeftTouches o k v c) (run : Cell.running.Agree t t') (report : (Cell.idled v).Agree t t') :
    c.Agree { t with
      occurrenceMap := t.occurrenceMap.erase o.id, itemOrdinals := t.itemOrdinals.erase o.id, endRaised := t.endRaised.erase o.id, refs := t.refs.erase k
      idled := idleReport t.idled v gone, batchTokens := t.batchTokens ++ tokens, draft := ended t.draft, busyCount := busy, reachIn := reach, reporting := reports }
      { t' with
      occurrenceMap := t'.occurrenceMap.erase o.id, itemOrdinals := t'.itemOrdinals.erase o.id, endRaised := t'.endRaised.erase o.id, refs := t'.refs.erase k
      idled := idleReport t'.idled v gone, batchTokens := t'.batchTokens ++ tokens, draft := ended t'.draft, busyCount := busy', reachIn := reach', reporting := reports' } := by
  cases touched with
  | running =>
    simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run ⊢
    obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
    exact ⟨r1, r2, by rw [r3], r4, r5, r6, by rw [r7]⟩
  | idled => exact idleReport_congr _ report
  | _ => simp [Cell.Agree]

theorem left_local (at_ : Goeson ctx v o flows t) : Runs (Goeson ctx v o flows) (fun u => .ok (left ctx o flows u, ())) (passCells v o t) t := by
  refine Runs.mk (LocalAt.step pass_covers fun t' at' agree => ⟨rfl, fun c => ?_⟩) fun _ _ _ e ran => by cases ran
  have record : t.occurrenceMap[o.id]? = some o ∧ t.issuing = v := by obtain ⟨s, start, rfl⟩ := at_; exact ⟨start.record, rfl⟩
  have record' : t'.occurrenceMap[o.id]? = some o ∧ t'.issuing = v := by obtain ⟨s, start, rfl⟩ := at'; exact ⟨start.record, rfl⟩
  have named : key t' o = key t o := key_congr (instanceOf_seen (base := o.scope) (fun c chain => by cases chain with | scope above => exact agree _ (.placed (.scope above))) (agree _ (.placed .instanceId)))
  obtain ⟨_, _, _, shape⟩ := left_shape (ctx := ctx) (flows := flows) record.1 record.2
  obtain ⟨_, _, _, shape'⟩ := left_shape (ctx := ctx) (flows := flows) record'.1 record'.2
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

/-- The unit reads and writes a boundary's completion's cells. -/
theorem leave_settles (wired : Wired ctx) (goes : Goes ctx o type_ flows) (own : Settled_ o) (unoffered : ∀ s' : State, s'.issuing = v → offerFiring ctx s' = false) :
    K5bSignalled.Settles ctx v (passes o flows) (Goeson ctx v o flows) (fun _ => True) [] ((queued ctx false flows).map (Token.flow · o.scope (leaveSource o))) where
  leaves u t at_ ran := by
    obtain ⟨s, start, rfl⟩ := at_
    have fresh := left_fresh own start unoffered
    have made : t = left ctx o flows (taken v s) := by
      unfold K5bSignalled.settled at ran
      rw [dispatch_leaves wired goes fresh] at ran
      have empty := K5bThroughs.left_signals (ctx := ctx) (o := o) (flows := flows) fresh.signals
      have absorbed : absorb Registry.hooks ctx 0 (left ctx o flows (taken v s)) = .ok (left ctx o flows (taken v s)) := by unfold absorb; simp [empty]
      exact (Except.ok.inj (absorbed.symm.trans ran)).symm
    subst made
    obtain ⟨_, _, _, shape⟩ := left_shape (ctx := ctx) (flows := flows) (u := taken v s) start.record rfl
    have run := start.site.rest.running
    simp only [runningOf, Prod.mk.injEq] at run
    rw [shape]
    refine ⟨⟨run.2.2.2.1, ?_, run.2.2.2.2.1, run.2.2.2.2.2.1⟩, rfl, trivial⟩
    show s.batchTokens ++ _ = _
    rw [run.2.2.1]; rfl
  journals _ _ _ _ _ _ := trivial
  ungrouped := ⟨fun _ _ _ inside => (by cases inside), fun _ => rfl⟩

theorem leave_held (wired : Wired ctx) (goes : Goes ctx o type_ flows) (own : Settled_ o) (unoffered : ∀ s' : State, s'.issuing = v → offerFiring ctx s' = false) (unseeded : v ≠ .ofRoot .seed) (start : PassStart ctx v o flows s) :
    Runs (PassStart ctx v o flows) (lift (act ctx v (passes o flows))) (K5bPasses.passUnit v o s) s :=
  K5bSignalled.settled_unit wired unseeded pass_covers (fun u start => ⟨start.site, u, start, rfl⟩) start
    ((left_local ⟨s, start, rfl⟩).relabel ⟨s, start, rfl⟩ fun u at_ => ⟨_root_.id, by
      obtain ⟨z, start, rfl⟩ := at_
      have fresh := left_fresh own start unoffered
      have empty := K5bThroughs.left_signals (ctx := ctx) (o := o) (flows := flows) fresh.signals
      show (K5bSignalled.settled ctx (passes o flows) (taken v z)).map (·, ()) = _
      unfold K5bSignalled.settled
      rw [dispatch_leaves wired goes fresh]
      have absorbed : absorb Registry.hooks ctx 0 (left ctx o flows (taken v z)) = .ok (left ctx o flows (taken v z)) := by unfold absorb; simp [empty]
      show (absorb Registry.hooks ctx 0 (left ctx o flows (taken v z))).map (·, ()) = _
      rw [absorbed]; rfl⟩) (leave_settles wired goes own unoffered)

/-! ## The kind -/

abbrev leaveOwn (o : Occurrence) : K5bGeneral.Own := ⟨o.scope, some o.id, true⟩
abbrev leaveWide (v : UnitKey) (o : Occurrence) (s : State) : Foot := ⟨fun c => (K5bPasses.passUnit v o s).reads c ∨ c = .token v ∨ c = .scope o.scope, (K5bPasses.passUnit v o s).writes⟩

theorem leave_tells (unseeded : v ≠ .ofRoot .seed) (start : PassStart ctx v o flows s) (stands : o.scope ∈ s.scopeMap) (unheld : s.slots.heldMap[o.id]? = none) (untokened : s.queuedTokens[v]? = none) :
    Tells (K5bWaking.conditionReads ctx) ctx.program v (leaveOwn o) (K5bQueues.idlingEffect o.id o.element) (leaveWide v o s) s := by
  have rest := start.site.rest
  have formed := rest.formed
  have untabled := untabled_of formed (Kind.idle_of rest) start.site.unrun unseeded
  have told := rest_told start stands
  have seat := PassStart.seat start
  refine { unseeded, unrun := start.site.unrun, seat := fun _ found => (by rw [untokened] at found; cases found), unheld := fun _ _ same => Option.some.inj same ▸ unheld, waits := fun other stood same => ?_, calm := ?_,
           writes := fun c written => ?_, reads := fun c read => ?_, bindings := fun y name stood read => ?_, unscanned := fun p read => ?_ }
  · exact absurd (Option.some.inj same).symm (start.bare other (mem_itemList.mpr ⟨_, stood⟩)).1
  · exact { writes := fun _ no => no, uses := fun _ no => no, ends := fun _ no => no, sole := fun _ no => no, acts := fun _ same => congrArg some (Eq.symm same), homes := stands,
            homed := ⟨_, rfl, seat⟩, places := fun place same => .inl (by rw [show place = _ from same]; exact seat), removes := fun _ no => no.elim, rooted := fun _ reaches => absurd reaches K5bPasses.pass_reaches }
  · by_cases gone : Gone o.id o s c
    · exact .inl (.gone rfl rfl start.record gone)
    · exact .inr (told.writes c ⟨written, gone⟩)
  · have home : Read (K5bWaking.conditionReads ctx) ctx.program v s (K5bQueues.idlingEffect o.id o.element) (.scope o.scope) := .placed (place := ⟨o.id.scope, o.element⟩) rfl (seat ▸ stands) (.scope (by rw [seat]; exact List.suffix_refl _))
    rcases read with read | rfl | rfl
    · by_cases gone : Gone o.id o s c
      · exact .inl (.gone rfl rfl start.record gone)
      · exact .inr (told.reads c ⟨read, gone⟩)
    · exact .inr (.own .taken)
    · exact .inr home
  · rcases read with (brim | read) | no | no
    · cases brim with | rim rim => cases rim
    · cases read with
      | own owned => cases owned with | binding _ entered => exact absurd ⟨_, _, _, rfl, entered⟩ (unentered formed untabled stood)
      | gone gone => cases gone
      | placed placed => cases placed
    all_goals cases no
  · rcases read with (brim | read) | no | no
    · cases brim with | rim rim => cases rim
    · cases read with
      | own owned => cases owned
      | gone gone => cases gone
      | placed placed => cases placed
    all_goals cases no

theorem left_adds {tokens : List Token} (left_ : Left v o tokens s t) (there : ∀ token ∈ tokens, token.busyScope = o.scope) : Adds (leaveOwn o) s t := by
  obtain ⟨scopes, records, items, slots, _, variables, queue, _, _, compact, quiet, running, _⟩ := left_
  exact { compact, quiet, running, runless := fun none_ => by rw [slots]; exact none_, bound := fun bound => bound.frame scopes variables, items := fun key item found => .inl ⟨item, items ▸ found, rfl⟩
          records := fun id r found => .inl (by rw [records, Std.ExtTreeMap.getElem?_erase] at found; split at found; · cases found
                                                · exact ⟨r, found⟩)
          scopes := fun y e found => .inl (scopes ▸ found), steady := fun y e found => .inl (scopes ▸ found), held := fun id e found => .inl ⟨e, slots ▸ found⟩, parked := fun id f found => .inl ⟨f, slots ▸ found⟩
          tokens := fun unit token found => by
            rw [queue] at found
            rcases K5bSolo.inserted_tokens _ found with old | ⟨i, inside, _⟩
            · exact .inl old
            · exact .inr (there token (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp inside)) ▸ Lies.here _)
          retained := fun i r found => .inl ⟨r, slots ▸ found, rfl⟩, bodies := fun id r found => .inl ⟨r, slots ▸ found, rfl⟩ }

/-- A queued signal's unit that enters and leaves no scope occurrence keeps what holds of the whole state. -/
theorem signal_whole (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) {next : Signal} (queued : s.queuedSignals[v]? = some next) (untokened : s.queuedTokens[v]? = none) (same : t.scopeMap = s.scopeMap ∧ t.variables = s.variables)
    (ran : act ctx v next s = .ok t) : Whole ctx t := by
  obtain ⟨raw, step, rfl⟩ := K5bSignalled.act_steps queued ran
  exact ⟨K5bFired.Mixed.unreport wired (whole.mixed.step wired asked (fun _ _ _ _ found => by rw [untokened] at found; cases found) (.fired step)),
    K5bGeneral.unreported_calls (K5bGeneral.calls_mixed ⟨whole.mixed.placed.1, whole.calls⟩ whole.mixed.between (.fired step)), whole.references, whole.apart, whole.bound.frame same.1 same.2⟩

/-- What the unit starts from, and what it asks besides. -/
def LeaveAt (ctx : Ctx) (v : UnitKey) (o : Occurrence) (flows : List FlowId) (s : State) : Prop := PassStart ctx v o flows s ∧ s.queuedTokens[v]? = none

/-- **A begun occurrence's completion** is a unit any other may stand beside. -/
theorem leave_neighbour (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (goes : Goes ctx o type_ flows) (own : Settled_ o) (unoffered : ∀ s' : State, s'.issuing = v → offerFiring ctx s' = false) (unseeded : v ≠ .ofRoot .seed)
    (start : LeaveAt ctx v o flows s) (stands : o.scope ∈ s.scopeMap) (unheld : s.slots.heldMap[o.id]? = none) :
    Neighbour ctx v (leaveOwn o) (K5bQueues.idlingEffect o.id o.element) (K5bPasses.passUnit v o s) (leaveWide v o s) (act ctx v (passes o flows)) (LeaveAt ctx v o flows) s := by
  have lefts := fun {u y : State} (at_ : LeaveAt ctx v o flows u) (ran : act ctx v (passes o flows) u = .ok y) => act_left wired goes unseeded at_.1 (left_fresh own at_.1 unoffered) ran
  have wholes := fun {u y : State} (whole : Whole ctx u) (at_ : LeaveAt ctx v o flows u) (ran : act ctx v (passes o flows) u = .ok y) => signal_whole wired asked whole at_.1.site.queued at_.2 ⟨(lefts at_ ran).scopes, (lefts at_ ran).variables⟩ ran
  refine { tells := leave_tells unseeded start.1 stands unheld start.2, reads := fun _ => .inl, writes := fun _ own => own, runs := (leave_held wired goes own unoffered unseeded start.1).on start (fun _ at_ => at_.1) fun _ _ => rfl, holds := start
           seat := fun id same => by cases same; exact PassStart.seat start.1, adds := fun t ran => left_adds (lefts start ran) fun token inside => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp inside; rfl
           whole := fun t ran => wholes whole start ran, lasts := fun p t sep waits adds whole' same => ?_ }
  have formed := start.1.site.rest.formed
  have rest' : Rested ctx.program t := ⟨whole'.mixed.placed.1, adds.compact, adds.quiet, adds.running⟩
  have idle : p.acts ≠ some o.id := fun one => sep.acts o.id one rfl
  have record : ∃ r, s.occurrenceMap[o.id]? = some r := ⟨o, start.1.record⟩
  have at_ : LeaveAt ctx v o flows t := by
    refine ⟨⟨⟨rest', ?_, ?_⟩, ?_, fun other inside => ?_, ?_, ?_⟩, ?_⟩
    · have := same (.signal v) (.inl (.inl (.rim .taking))) nofun; simp only [Cell.Agree] at this; exact this.trans start.1.site.queued
    · have := same (.transition v) (.inl (.inl (.rim .transition))) nofun; simp only [Cell.Agree] at this
      exact (Std.ExtTreeMap.contains_eq_isSome_getElem?.trans (this ▸ rfl)).trans (Std.ExtTreeMap.contains_eq_isSome_getElem?.symm.trans start.1.site.unrun)
    · have := same (.record o.id) (.inl (.inr (.gone .record))) nofun; simp only [Cell.Agree] at this; exact this.trans start.1.record
    · obtain ⟨key, found⟩ := mem_itemList.mp inside
      have named := rest'.formed.distinct.items _ _ found
      have old : ∀ {on : key.occurrence = o.id ∨ other.attachedTo = some o.id}, False := fun {on} => by
        obtain ⟨before, there, hangs⟩ := adds.item_old record idle found on
        have named' := formed.distinct.items _ _ there
        obtain ⟨no, no'⟩ := start.1.bare before (mem_itemList.mpr ⟨_, there⟩)
        exact on.elim (fun same => no (by rw [named']; exact same)) fun same => no' (hangs.trans same)
      exact ⟨fun at_ => old (on := .inl (named ▸ at_)), fun at_ => old (on := .inr at_)⟩
    · refine Std.ExtTreeMap.ext_getElem? fun y => ?_
      cases found : (t.owners.getD o.id ∅)[y]? with
      | none => simp
      | some a =>
        have := adds.region_old formed rest'.formed record idle (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl))
        rw [start.1.unowning] at this; simp at this
    · cases found : t.slots.multiInstanceMap[o.id]? with
      | none => rfl
      | some run =>
        rcases adds.bodies _ _ found with ⟨_, no, _⟩ | ⟨_, new⟩
        · rw [start.1.unlooped] at no; cases no
        · exact new.elim (fun no => by rw [start.1.record] at no; cases no) fun no => absurd no idle
    · have := same (.token v) (.inr (.inl rfl)) nofun; simp only [Cell.Agree] at this; exact this.trans start.2
  exact ⟨at_, fun y ran => ⟨(wholes whole' at_ ran).mixed.placed.1, (lefts at_ ran).compact, (lefts at_ ran).quiet, (lefts at_ ran).running⟩⟩

theorem Left.back {flows : List FlowId} {source : Option FlowSource} (left_ : Left v o (flows.map (Token.flow · σ source)) s t) {key : UnitKey} {token : Token} (found : t.queuedTokens[key]? = some token) :
    s.queuedTokens[key]? = some token ∨ ∃ flow i, flows[i]? = some flow ∧ token = .flow flow σ source ∧ key = v.tokenUnit i := by
  rw [left_.tokens] at found
  rcases K5bSolo.inserted_tokens _ found with was | ⟨i, inside, same⟩
  · exact .inl was
  · obtain ⟨flow, inside, made⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ List.mem_zipIdx_iff_getElem?.mp inside); exact .inr ⟨flow, i, inside, made.symm, same⟩

theorem Left.kept {tokens : List Token} (left_ : Left v o tokens s t) {id : OccurrenceId} {r : Occurrence} (found : t.occurrenceMap[id]? = some r) : s.occurrenceMap[id]? = some r := by
  rw [left_.records, Std.ExtTreeMap.getElem?_erase] at found
  split at found
  · cases found
  · exact found

/-- Nothing else that waits rests on the occurrence. -/
theorem Lone.others (always : Always ctx s) {signal : Signal} (waits : s.queuedSignals[v]? = some signal) (lone : Lone o s) (unparked : s.slots.parkedMap[o.id]? = none)
    (alone : ∀ (key' : UnitKey) signal', s.queuedSignals[key']? = some signal' → names signal' = some o.id → key' = v) (th : Thing) (there : There s th) (other : ¬ th = .signal v signal) : ¬ KeyOf v th ∧ ∀ id, on s th = some id → ¬ id = o.id := by
  refine ⟨fun one => other (always.alone (b := .signal v signal) there waits one rfl), fun id rests is_ => ?_⟩
  subst is_
  cases th with
  | token => cases rests
  | signal k other_ => obtain rfl := alone k other_ there rests; cases (show s.queuedSignals[k]? = some other_ from there).symm.trans waits; exact other rfl
  | room z r => exact lone.unowned z r there.1 rests
  | arrival id flow => cases rests; cases (show s.slots.parkedMap[o.id]? = some flow from there).symm.trans unparked

theorem Left.stays {tokens : List Token} (left_ : Left v o tokens s t) (childless : ∀ i, s.queuedTokens[v.tokenUnit i]? = none) {th : Thing} (there : There s th) (no : ¬ KeyOf v th) : There t th := by
  cases th with
  | token k token =>
    show t.queuedTokens[k]? = some token
    rw [left_.tokens, K5bLanes.queuing_other fun i same => (by have := there; rw [same] at this; exact nomatch (childless i).symm.trans this)]; exact there
  | signal k one => show t.queuedSignals[k]? = some one; rw [left_.signals, erased_other no]; exact there
  | room y entry => exact ⟨left_.scopes ▸ there.1, there.2⟩
  | arrival id flow => show t.slots.parkedMap[id]? = some flow; rw [left_.slots]; exact there

theorem Left.earlier {flows : List FlowId} {source : Option FlowSource} (left_ : Left v o (flows.map (Token.flow · σ source)) s t) {signal : Signal} (onward : ∀ (i : Nat) flow, flows[i]? = some flow → Cls t (.token (v.tokenUnit i) (.flow flow σ source))) (th : Thing) (there : There t th) :
    There s th ∧ ¬ th = .signal v signal ∨ Cls t th := by
  cases th with
  | token k token =>
    rcases left_.back there with was | ⟨flow, i, inside, rfl, rfl⟩
    · exact .inl ⟨was, fun same => nomatch same⟩
    · exact .inr (onward i flow inside)
  | signal k one =>
    have there : t.queuedSignals[k]? = some one := there
    rw [left_.signals] at there
    have was := erased_back there
    exact .inl ⟨was.2, fun same => was.1 (Thing.signal.inj same).1⟩
  | room y entry => exact .inl ⟨⟨left_.scopes ▸ there.1, there.2⟩, fun same => nomatch same⟩
  | arrival id flow => exact .inl ⟨(show s.slots.parkedMap[id]? = some flow from left_.slots ▸ there), fun same => nomatch same⟩

/-- **What it does to what waits.** -/
theorem left_moved (always : Always ctx s) {signal : Signal} (waits : s.queuedSignals[v]? = some signal) (unrun : s.transitions.contains v = false) (unseeded : v ≠ .ofRoot .seed) (lone : Lone o s) (unparked : s.slots.parkedMap[o.id]? = none)
    (alone : ∀ (key' : UnitKey) signal', s.queuedSignals[key']? = some signal' → names signal' = some o.id → key' = v) {flows : List FlowId} {source : Option FlowSource} (left_ : Left v o (flows.map (Token.flow · o.scope source)) s t)
    (onward : ∀ (i : Nat) flow, flows[i]? = some flow → Cls t (.token (v.tokenUnit i) (.flow flow o.scope source))) : Moved Loose Cls (· = .signal v signal) (· = o.id) v o.scope s t := by
  have childless := always.childless unrun unseeded
  have others := lone.others always waits unparked alone
  refine { ran := left_.ran, status := left_.status, keeps := fun th there other => left_.stays childless.1 there (others th there other).1, back := left_.earlier onward, away := fun entry idle _ => idle.away always ⟨_, .record lone.record lone.begun rfl⟩, others := others, housed := fun _ y entry _ _ _ _ same => (nomatch same),
           tokens := fun k token found => (left_.back found).imp (fun h => h) fun ⟨_, i, _, same, there⟩ => ⟨.at (by rw [same]; rfl), i, there⟩, signals := fun k one found => .inl (erased_back (left_.signals ▸ found)).2,
           held := fun id r found other => ?_, records := fun id r found => .inl (left_.kept found), scopes := fun z r found => .inl (left_.scopes ▸ found), items := fun k item found => .inl (left_.items ▸ found), parked := fun id r found => .inl (left_.slots ▸ found),
           waiting := fun id r found => .inl (left_.slots ▸ found), bodies := fun id run found => .inl ⟨run, left_.slots ▸ found⟩, marks := fun z => .inr ⟨by rw [left_.marks], fun entry same => nomatch same⟩,
           tidies := fun z tidy => .inl (tidy.fewer (fun id r found => .inl (left_.kept found)) (fun k item found => .inl (left_.items ▸ found)) fun issue r found => left_.slots ▸ found) }
  rw [left_.records, Std.ExtTreeMap.getElem?_erase, ite_eq_right fun same => other (Std.LawfulEqCmp.eq_of_compare same).symm]; exact found

/-- What a completion that names one occurrence does at its place is nothing a Sub-Process's completion reads or writes. -/
theorem closer_idles {o' : Occurrence} {writes : List (String × Value)} {id : OccurrenceId} : Apart' (closerEffect o' writes) (K5bQueues.idlingEffect id e) :=
  ⟨fun cell => ⟨fun no => no.2.elim (fun no => no) fun no => no, fun no => no.1⟩, ⟨fun _ no => no.elim, fun _ no => no.elim⟩, fun removed place' => ⟨fun no => no.1.elim, fun no => no.1.elim⟩⟩

/-- **The kind**: where the claim holds, the signal's unit is one the class may hold. -/
theorem departs_acts (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (good : Good ctx Cls s) {signal : Signal} (waits : s.queuedSignals[v]? = some signal) (unrun : s.transitions.contains v = false) (unseeded : v ≠ .ofRoot .seed) {goes : ElementId → List FlowId → Prop}
    (program : ∀ e flows, goes e flows → (∃ type_, K5bThroughs.Through ctx e type_ (.flows flows) flows) ∧ Lands Cls v (queued ctx false flows)) (claim : Departing ctx goes s (.signal v signal)) : Acts ctx Loose Cls v (.signal v signal (batchOf v)) s := by
  have always := good.always
  have formed := always.rest.formed
  obtain ⟨unoffered, o, flows, rfl, inside, _, lone, unparked, alone⟩ := claim
  obtain ⟨⟨type_, through⟩, onward⟩ := program _ _ inside
  have untokened : s.queuedTokens[v]? = none := by
    cases found : s.queuedTokens[v]? with
    | none => rfl
    | some token => obtain ⟨p, i, same⟩ := always.tokenKeys _ _ found; exact ((always.signalKeys _ _ waits).1 p i same).elim
  have among : o ∈ occurrenceList s.occurrenceMap := mem_occurrenceList.mpr ⟨_, lone.record⟩
  have stands : o.scope ∈ scopeIds s := formed.owned.occurrenceScopes o among
  have unowning : s.owners.getD o.id ∅ = ∅ := K5bThroughs.set_empty _ fun x inside => by
    have owner := (formed.owners.members _ _).mp inside
    unfold ownerIn at owner
    obtain ⟨entry, found, named⟩ := Option.bind_eq_some_iff.mp owner
    exact lone.unowned x entry found named
  have start : LeaveAt ctx v o flows s := ⟨⟨⟨always.rest, waits, unrun⟩, lone.record, fun item there => by
    obtain ⟨key, found⟩ := mem_itemList.mp there
    have := lone.unhosted key item found
    rwa [← formed.distinct.items _ _ found] at this, unowning, lone.unlooped⟩, untokened⟩
  have own : Settled_ o := ⟨lone.begun, lone.role, lone.continues⟩
  refine .quiet (leave_neighbour wired asked always.whole through own unoffered unseeded start (scopeMap_of_ids formed.distinct stands) lone.unheld) (fun _ _ => K5bLanes.signal_run) (congrArg some (PassStart.seat start.1)) stands
    (fun x ⟨id, same, inside⟩ => by cases same; rw [unowning] at inside; exact Std.ExtTreeMap.not_mem_empty inside) (fun id same => by cases same; rfl) (fun _ _ => closer_idles) fun t ran => ?_
  have gone := act_left wired through unseeded start.1 (left_fresh own start.1 unoffered) (K5bLanes.signal_run.mp ran)
  have same : (fun id : OccurrenceId => (leaveOwn o).acts = some id) = (· = o.id) := by funext id; exact propext ⟨fun h => (Option.some.inj h).symm, fun h => congrArg some h.symm⟩
  rw [same]
  exact left_moved always waits unrun unseeded lone unparked alone gone fun i flow inside => onward _ _ _ i flow inside

end K5bAlways

#print axioms K5bAlways.departing_keeps
#print axioms K5bAlways.left_moved
#print axioms K5bAlways.departs_acts
