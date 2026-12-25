module

public import Neighbours
public import Raised
public import Rising
public import Tapping
public import Passes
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
import all Tapping

/-! # Spike (K5b, sixth pilot): the occurrence a boundary makes beside its host

What a firing that does not interrupt queues, and what a caught Escalation queues: a fresh occurrence of the boundary begins, completes and leaves its
flows' tokens. It is the interrupting boundary's completion (`Passes`) on an occurrence the unit itself reserves, so nothing it writes was there before. -/

@[expose] public section

namespace K5bClosers

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bGeneral K5bOffered K5bExchange K5bUnit K5bPlain K5bWipes K5bQueues K5bSignalled K5bStages K5bBreaks K5bFires K5bDisarms K5bInterrupts K5bFired K5bCarried K5bPasses
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open K5bWaking (conditionReads)
open K5bAccuracy (Wired)
open K5bBegun (made)
open Kernel.Feature.Flow (leavesByJobs leaveSource queued)

local instance waitsOccurring : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey} {o : Occurrence} {flows : List FlowId} {type_ : String} {b : ElementId} {scope : ScopeOccurrenceId}

/-! ## The completion of an occurrence nothing waits for -/

/-- A boundary's occurrence is of no element, so its completion leaves nothing behind. -/
theorem completed_nothing (passer : Passer ctx o type_) (r : State) : Registry.hooks.completed ctx (entered o) r = .ok r := by
  rw [Laws.Registry.hooks_completed, K5bCompleted.completed_eq]
  have : K5bCompleted.plan ctx (entered o) r = .nothing := by
    unfold K5bCompleted.plan Feature.Compensation.placement Feature.Compensation.ownedScope?
    simp only [passer.alien, Option.bind_none, Option.isSome_none, Bool.false_eq_true, ite_false, Bool.false_and]
    split
    · rfl
    · rename_i both handler target placed
      split at placed
      · cases placed
      · split at placed
        · cases placed
        · split at placed
          · cases placed
          · cases placed; simp only [Option.map_none, Option.getD_none, List.mergeSort_nil]; rfl
  rw [this]; rfl

/-- `K5bPasses.dispatch_pass` without its signal: what the completion does wherever the occurrence stands bare. -/
theorem complete_passes (wired : Wired ctx) (passer : Passer ctx o type_) {r₀ : State} (formed : WellFormed ctx.program s) (sameItems : r₀.openItems = s.openItems) (sameAttached : r₀.attached = s.attached) (record : r₀.occurrenceMap[o.id]? = some o)
    (bare : ∀ item ∈ itemList s.openItems, item.id.occurrence ≠ o.id ∧ item.attachedTo ≠ some o.id) (unowning : r₀.owners.getD o.id ∅ = ∅) :
    complete Registry.hooks ctx o.id (.flows flows) (.values []) .outward [] r₀ = .ok (passed ctx o flows type_ r₀) := by
  have found : r₀.occurrence? o.id = some o := by simp [State.occurrence?, record, Option.filter]
  have unlistened := K5bSilent.silent wired.stage.admitted
  have deferred_ := fun a b => Laws.Step.deferred_unmarked (K5bThrown.unmarked wired) a b
  have started : (r₀.startReserved o type_).2 = entered o := by simp [State.startReserved, passer.reserved]
  have startedItems : (r₀.startReserved o type_).1.openItems = s.openItems ∧ (r₀.startReserved o type_).1.attached = s.attached ∧ (r₀.startReserved o type_).1.owners = r₀.owners ∧
      (r₀.startReserved o type_).1.scopeMap = r₀.scopeMap ∧ (r₀.startReserved o type_).1.instanceId = r₀.instanceId := by
    simp [State.startReserved, passer.reserved, State.recordStart, sameItems, sameAttached]
  obtain ⟨items, attached, owners, scopes, instance_⟩ := startedItems
  obtain ⟨closes, disarms⟩ := bare_same bare formed items attached
  have unowned : (r₀.startReserved o type_).1.ownedBy o.id = [] := by simp only [State.ownedBy, owners]; unfold ownedIn; simp [unowning]
  unfold complete
  simp only [found, passer.typed, started, offerCaught, List.isEmpty_nil, ite_true, closes, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ite_false]
  rw [Laws.Registry.hooks_leave]
  unfold Feature.Subscriptions.leave
  simp only [disarms, K5bLeaves.select_idle wired, listenEnd, unlistened.listen, bind, Except.bind, pure, Except.pure]
  rw [ite_eq_right (by decide +kernel), ite_eq_left (by decide +kernel)]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, resolveOutputs, passer.flowing]
  generalize made : (r₀.startReserved o type_).1 = r at *
  have written : ∀ writer, Registry.hooks.writeOutputs ctx o.scope [] writer r = .ok r := fun writer => by rw [Laws.Registry.hooks_writeOutputs]; rfl
  have calm : r.interruptedIn o.id = false := by simp [State.interruptedIn, State.localScope?, unowned]
  have nothing := completed_nothing passer r
  have removed : r.removeOccurrence ctx.positionLe o.id = r.withoutRecord o.id := by
    unfold State.removeOccurrence
    have : (r.withoutRecord o.id).ownedBy o.id = r.ownedBy o.id := by simp only [State.ownedBy, withoutRecord_eq]
    simp only [this, unowned, List.mergeSort_nil]; rfl
  have keys : r.keyOf (entered o) = key r₀ o := by rw [keyOf_eq, key_in, key_in, scopes, instance_]; rfl
  simp only [written, nothing, calm, Bool.false_eq_true, ite_false, removed, deferred_, keys]
  unfold continueAfter
  simp only [passer.flowing, Bool.false_eq_true, ite_false]
  rw [Laws.Registry.hooks_outflow]
  unfold Feature.Flow.outflow Feature.Flow.leaveBy
  simp only [K5bLeaves.rerun_none wired, Bool.and_false, Bool.false_eq_true, ite_false, passer.declared, passer.jobless]
  unfold passed
  rw [made]
  rfl

/-! ## The unit -/

/-- What the firing queues. -/
abbrev occurs (b : ElementId) (scope : ScopeOccurrenceId) (flows : List FlowId) : Signal := .occur b scope (.flows flows) [] .outward []

/-- The occurrence it makes, reserved. -/
abbrev arisen (v : UnitKey) (b : ElementId) (scope : ScopeOccurrenceId) : Occurrence := { made v b scope with begun := false }

/-- The states it runs in. -/
structure Arises (ctx : Ctx) (v : UnitKey) (b : ElementId) (scope : ScopeOccurrenceId) (flows : List FlowId) (s : State) : Prop where
  site : Site ctx v (occurs b scope flows) s
  stands : scope ∈ s.scopeMap

def Arising (ctx : Ctx) (v : UnitKey) (b : ElementId) (scope : ScopeOccurrenceId) (flows : List FlowId) (t : State) : Prop := ∃ s, Arises ctx v b scope flows s ∧ t = taken v s

theorem Arising.absent (unseeded : v ≠ .ofRoot .seed) (at_ : Arising ctx v b scope flows t) : t.occurrenceMap[(arisen v b scope).id]? = none := by
  obtain ⟨s, start, rfl⟩ := at_
  show s.occurrenceMap[(arisen v b scope).id]? = none
  exact of_new start.site.rest.formed (untabled_of start.site.rest.formed (Kind.idle_of start.site.rest) start.site.unrun unseeded) ⟨0, rfl⟩

theorem reserve_shape (issuing : u.issuing = v) (next : u.issueNext = 0) (absent : u.occurrenceMap[(arisen v b scope).id]? = none) : ∃ reports, u.reserve b scope = ({ u with
    issued := (u.issued.insert (.fresh v 0) (.occurrence ⟨scope, b⟩)).insert (.fresh v 1) (.activation ⟨u.instanceOf scope, b, .element⟩)
    issueNext := 2, occurrenceMap := u.occurrenceMap.insertIfNew (arisen v b scope).id (arisen v b scope), reporting := reports
    refs := u.refs.insert ⟨u.instanceOf scope, b, .fresh v 1, .element⟩ (arisen v b scope).id }, arisen v b scope) := by
  have none_ : u.occurrenceMap.contains (⟨scope, b, .fresh v 0⟩ : OccurrenceId) = false := by rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, show u.occurrenceMap[(⟨scope, b, .fresh v 0⟩ : OccurrenceId)]? = none from absent]; rfl
  simp only [State.reserve, State.issueOccurrence, State.activate, State.issue, issuing, next, Nat.zero_add, none_, Bool.false_eq_true, ite_false, State.keyOf, Laws.State.instanceOf_in]
  exact ⟨_, rfl⟩

/-- What the unit does, in one piece. -/
def occurred (ctx : Ctx) (v : UnitKey) (b : ElementId) (scope : ScopeOccurrenceId) (flows : List FlowId) (type_ : String) (u : State) : State := passed ctx (arisen v b scope) flows type_ (u.reserve b scope).1

theorem Arising.reserved (unseeded : v ≠ .ofRoot .seed) (at_ : Arising ctx v b scope flows u) : (u.reserve b scope).2 = arisen v b scope ∧ (u.reserve b scope).1.occurrenceMap[(arisen v b scope).id]? = some (arisen v b scope) := by
  have issuing : u.issuing = v ∧ u.issueNext = 0 := by obtain ⟨s, _, rfl⟩ := at_; exact ⟨rfl, rfl⟩
  have absent := at_.absent unseeded
  obtain ⟨_, shape⟩ := reserve_shape issuing.1 issuing.2 absent
  rw [shape]
  refine ⟨rfl, ?_⟩
  dsimp only
  rw [Std.ExtTreeMap.getElem?_insertIfNew]
  have : (arisen v b scope).id ∉ u.occurrenceMap := fun inside => by rw [Std.ExtTreeMap.mem_iff_isSome_getElem?, absent] at inside; cases inside
  simp [this]

/-- Its reservation is none that a standing scope occurrence hangs on. -/
theorem Arising.parent (unseeded : v ≠ .ofRoot .seed) (at_ : Arising ctx v b scope flows u) : (u.reserve b scope).1.parentKey scope = u.parentKey scope := by
  have issuing : u.issuing = v ∧ u.issueNext = 0 := by obtain ⟨s, _, rfl⟩ := at_; exact ⟨rfl, rfl⟩
  have absent := at_.absent unseeded
  obtain ⟨_, shape⟩ := reserve_shape (b := b) (scope := scope) issuing.1 issuing.2 absent
  have formed : WellFormed ctx.program u := by obtain ⟨s, start, rfl⟩ := at_; exact taken_formed start.site
  rw [shape]
  refine parentKey_seen (s := u) fun c placed => ?_
  cases placed with
  | @owner _ entry other above found names =>
    have same : (arisen v b scope).id ≠ other := fun same => Kernel.Proofs.Concurrency.ownerless formed absent entry (mem_scopeList.mpr ⟨_, found⟩) (same ▸ names)
    simp only [Cell.Agree]
    rw [Std.ExtTreeMap.getElem?_insertIfNew, ite_eq_right fun both => same (Std.LawfulEqCmp.eq_of_compare both.1)]
  | _ => rfl

/-- The occurrence it reserved completes: nothing waits for it and it owns nothing. -/
theorem occur_completes (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) (passer : Passer ctx (arisen v b scope) type_) (start : Arises ctx v b scope flows s) :
    complete Registry.hooks ctx (arisen v b scope).id (.flows flows) (.values []) .outward [] ((taken v s).reserve b scope).1 = .ok (occurred ctx v b scope flows type_ (taken v s)) := by
  have at_ : Arising ctx v b scope flows (taken v s) := ⟨s, start, rfl⟩
  have record := (at_.reserved unseeded).2
  have absent := at_.absent unseeded
  obtain ⟨_, shape⟩ := reserve_shape (u := taken v s) (v := v) (b := b) (scope := scope) rfl rfl absent
  have formed := start.site.rest.formed
  have gone_ : s.occurrenceMap[(arisen v b scope).id]? = none := absent
  refine complete_passes wired passer formed (by rw [shape]; rfl) (by rw [shape]; rfl) record (fun item inside => ?_) ?_
  · have absurd_ : ∀ occurrence ∈ s.occurrences, occurrence.id ≠ (arisen v b scope).id := fun other held same => by
      obtain ⟨key, found⟩ := mem_occurrenceList.mp held
      rw [show key = (arisen v b scope).id from (formed.distinct.occurrencesKeyed _ _ found).symm.trans same, gone_] at found; cases found
    refine ⟨fun same => ?_, fun hangs => ?_⟩
    · obtain ⟨other, held, named, _⟩ := formed.owned.itemOccurrences item inside; exact absurd_ other held (named.trans same)
    · obtain ⟨other, held, named, _⟩ := formed.owned.attachments item inside _ hangs; exact absurd_ other held named
  · rw [shape]
    show s.owners.getD (arisen v b scope).id ∅ = ∅
    refine Std.ExtTreeMap.ext_getElem? fun x => ?_
    cases there : (s.owners.getD (arisen v b scope).id ∅)[x]? with
    | none => simp
    | some a =>
      have owner := (formed.owners.members _ _).mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [there]; rfl))
      unfold ownerIn at owner
      obtain ⟨entry, found, names⟩ := Option.bind_eq_some_iff.mp owner
      exact absurd names (Kernel.Proofs.Concurrency.ownerless formed gone_ entry (mem_scopeList.mpr ⟨_, found⟩))

theorem dispatch_occur (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) (passer : Passer ctx (arisen v b scope) type_) (at_ : Arising ctx v b scope flows u) :
    settled ctx (occurs b scope flows) u = .ok (occurred ctx v b scope flows type_ u) := by
  obtain ⟨named, record⟩ := at_.reserved unseeded
  have absent := at_.absent unseeded
  have issuing : u.issuing = v ∧ u.issueNext = 0 := by obtain ⟨s, _, rfl⟩ := at_; exact ⟨rfl, rfl⟩
  obtain ⟨_, shape⟩ := reserve_shape (b := b) (scope := scope) issuing.1 issuing.2 absent
  obtain ⟨s, start, rfl⟩ := at_
  have formed := start.site.rest.formed
  have run := start.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have standing : (taken v s).stands scope = true := by
    obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp start.stands)
    have : (taken v s).scopeOf? scope = some entry := by simp [State.scopeOf?, taken, found, Option.filter, formed.distinct.scopesKeyed _ _ found]
    unfold State.stands; rw [this]; rfl
  have completes := occur_completes wired unseeded passer start
  have unscoped : stale (taken v s) (signalWork Registry.hooks ctx (occurs b scope flows)) = false := by simp [stale, signalWork, SignalWork.occurrences, standing]
  have ungone : gone (taken v s) (signalWork Registry.hooks ctx (occurs b scope flows)) = none := by simp [gone, signalWork, standing]
  unfold K5bSignalled.settled dispatchSignal SignalWork.perform
  rw [unscoped, ungone]
  simp only [Bool.false_eq_true, ite_false]
  have ran : (signalWork Registry.hooks ctx (occurs b scope flows)).run (taken v s) = .ok (occurred ctx v b scope flows type_ (taken v s)) := by
    show (requireScope (taken v s) scope).bind (fun _ => complete Registry.hooks ctx ((taken v s).reserve b scope).2.id (.flows flows) (.values []) .outward [] ((taken v s).reserve b scope).1) = _
    unfold requireScope
    rw [standing, named]
    exact completes
  rw [ran]
  show absorb Registry.hooks ctx 0 (occurred ctx v b scope flows type_ (taken v s)) = _
  have none_ : (occurred ctx v b scope flows type_ (taken v s)).batchSignals = [] := by
    unfold occurred
    obtain ⟨_, _, _, same⟩ := passed_shape (ctx := ctx) (flows := flows) (type_ := type_) passer.reserved record
    rw [same, shape]; exact run.2.2.2.1
  unfold absorb
  rw [none_]
  rfl

/-- The state the unit leaves, its key's instance and its parent's key given. -/
def leftBy (ctx : Ctx) (v : UnitKey) (b : ElementId) (scope : ScopeOccurrenceId) (flows : List FlowId) (type_ : String) (i : InstanceName) (above : Option OccurrenceKey) (busy : TreeMap ScopeOccurrenceId Nat compare) (reach : ReachIndex) (reports : List ScopeOccurrenceId) (u : State) : State := { u with
  issued := (u.issued.insert (.fresh v 0) (.occurrence ⟨scope, b⟩)).insert (.fresh v 1) (.activation ⟨i, b, .element⟩), issueNext := 2
  occurrenceMap := ((u.occurrenceMap.insertIfNew (arisen v b scope).id (arisen v b scope)).insert (arisen v b scope).id (entered (arisen v b scope))).erase (arisen v b scope).id
  itemOrdinals := u.itemOrdinals.erase (arisen v b scope).id, endRaised := u.endRaised.erase (arisen v b scope).id
  refs := (u.refs.insert ⟨i, b, .fresh v 1, .element⟩ (arisen v b scope).id).erase ⟨i, b, .fresh v 1, .element⟩
  idled := idleReport (idleReport u.idled v (arisen v b scope).busy) v (entered (arisen v b scope)).busy, batchTokens := u.batchTokens ++ K5bPasses.leaving ctx (arisen v b scope) flows
  draft := { u.draft with started := u.draft.started ++ [{ occurrence := ⟨i, b, .fresh v 1, .element⟩, parent := above, sourceType := type_ }], ended := u.draft.ended ++ [(⟨i, b, .fresh v 1, .element⟩, .completed)] }
  busyCount := busy, reachIn := reach, reporting := reports }

/-- What the unit leaves. -/
theorem occurred_shape (unseeded : v ≠ .ofRoot .seed) (passer : Passer ctx (arisen v b scope) type_) (at_ : Arising ctx v b scope flows u) : ∃ busy reach reports, occurred ctx v b scope flows type_ u = leftBy ctx v b scope flows type_ (u.instanceOf scope) (u.parentKey scope) busy reach reports u := by
  obtain ⟨_, record⟩ := at_.reserved unseeded
  obtain ⟨rfl, next⟩ : u.issuing = v ∧ u.issueNext = 0 := by obtain ⟨s, _, rfl⟩ := at_; exact ⟨rfl, rfl⟩
  obtain ⟨_, _, _, passes⟩ := passed_shape (ctx := ctx) (flows := flows) (type_ := type_) passer.reserved record
  obtain ⟨_, shape⟩ := reserve_shape (b := b) (scope := scope) rfl next (at_.absent unseeded)
  have named : key (u.reserve b scope).1 (arisen u.issuing b scope) = ⟨u.instanceOf scope, b, .fresh u.issuing 1, .element⟩ := by rw [key_in, shape, instanceOf_in]; rfl
  have parent : (u.reserve b scope).1.parentKey scope = u.parentKey scope := at_.parent unseeded
  unfold occurred
  rw [passes, named, show (arisen u.issuing b scope).scope = scope from rfl, parent, shape]
  exact ⟨_, _, _, rfl⟩

/-- Its cells: what a unit owns, and what a placed one reads. -/
def occurBody (v : UnitKey) (scope : ScopeOccurrenceId) (s : State) : Foot := ⟨OpenReads v scope s, Owns v⟩

section
variable {i : InstanceName} {above : Option OccurrenceKey} {busy busy' : TreeMap ScopeOccurrenceId Nat compare} {reach reach' : ReachIndex} {reports reports' : List ScopeOccurrenceId} {t t' : State}

theorem left_record (id : OccurrenceId) : Owns v (.record id) ∧ (((Cell.record id).Scan → (Cell.record id).Agree t t') → (Cell.record id).Agree (leftBy ctx v b scope flows type_ i above busy reach reports t) (leftBy ctx v b scope flows type_ i above busy' reach' reports' t')) ∨
    (Cell.record id).Agree t (leftBy ctx v b scope flows type_ i above busy reach reports t) ∧ (Cell.record id).Agree t' (leftBy ctx v b scope flows type_ i above busy' reach' reports' t') := by
  unfold leftBy
  by_cases same : (⟨scope, b, .fresh v 0⟩ : OccurrenceId) = id
  · subst same; exact .inl ⟨.record ⟨0, rfl⟩, fun _ => by simp [Cell.Agree]⟩
  · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_insertIfNew, same]

theorem left_itemOrdinal (id : OccurrenceId) : Owns v (.itemOrdinal id) ∧ (((Cell.itemOrdinal id).Scan → (Cell.itemOrdinal id).Agree t t') → (Cell.itemOrdinal id).Agree (leftBy ctx v b scope flows type_ i above busy reach reports t) (leftBy ctx v b scope flows type_ i above busy' reach' reports' t')) ∨
    (Cell.itemOrdinal id).Agree t (leftBy ctx v b scope flows type_ i above busy reach reports t) ∧ (Cell.itemOrdinal id).Agree t' (leftBy ctx v b scope flows type_ i above busy' reach' reports' t') := by
  unfold leftBy
  by_cases same : (⟨scope, b, .fresh v 0⟩ : OccurrenceId) = id
  · subst same; exact .inl ⟨.itemOrdinal ⟨0, rfl⟩, fun _ => by simp [Cell.Agree]⟩
  · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]

theorem left_endRaised (id : OccurrenceId) : Owns v (.endRaised id) ∧ (((Cell.endRaised id).Scan → (Cell.endRaised id).Agree t t') → (Cell.endRaised id).Agree (leftBy ctx v b scope flows type_ i above busy reach reports t) (leftBy ctx v b scope flows type_ i above busy' reach' reports' t')) ∨
    (Cell.endRaised id).Agree t (leftBy ctx v b scope flows type_ i above busy reach reports t) ∧ (Cell.endRaised id).Agree t' (leftBy ctx v b scope flows type_ i above busy' reach' reports' t') := by
  unfold leftBy
  by_cases same : (⟨scope, b, .fresh v 0⟩ : OccurrenceId) = id
  · subst same; exact .inl ⟨.endRaised ⟨0, rfl⟩, fun _ => by simp [Cell.Agree]⟩
  · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]

theorem left_ref (key : OccurrenceKey) : Owns v (.ref key) ∧ (((Cell.ref key).Scan → (Cell.ref key).Agree t t') → (Cell.ref key).Agree (leftBy ctx v b scope flows type_ i above busy reach reports t) (leftBy ctx v b scope flows type_ i above busy' reach' reports' t')) ∨
    (Cell.ref key).Agree t (leftBy ctx v b scope flows type_ i above busy reach reports t) ∧ (Cell.ref key).Agree t' (leftBy ctx v b scope flows type_ i above busy' reach' reports' t') := by
  unfold leftBy
  by_cases same : (⟨i, b, .fresh v 1, .element⟩ : OccurrenceKey) = key
  · subst same; exact .inl ⟨.ref ⟨1, rfl⟩, fun _ => by simp [Cell.Agree]⟩
  · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert, same]

theorem left_issued (issue : Issue) : Owns v (.issued issue) ∧ (((Cell.issued issue).Scan → (Cell.issued issue).Agree t t') → (Cell.issued issue).Agree (leftBy ctx v b scope flows type_ i above busy reach reports t) (leftBy ctx v b scope flows type_ i above busy' reach' reports' t')) ∨
    (Cell.issued issue).Agree t (leftBy ctx v b scope flows type_ i above busy reach reports t) ∧ (Cell.issued issue).Agree t' (leftBy ctx v b scope flows type_ i above busy' reach' reports' t') := by
  unfold leftBy
  by_cases one : Issue.fresh v 1 = issue
  · subst one; exact .inl ⟨.issued ⟨1, rfl⟩, fun _ => by simp [Cell.Agree]⟩
  · by_cases two : Issue.fresh v 0 = issue
    · subst two; exact .inl ⟨.issued ⟨0, rfl⟩, fun _ => by simp only [Cell.Agree, Std.ExtTreeMap.getElem?_insert, Std.ReflCmp.compare_self, ite_true]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, one, two]

end

/-- Two states it leaves agree on its own cells where what it started from did, and it leaves every other. -/
theorem left_agree {i : InstanceName} {above : Option OccurrenceKey} {busy busy' : TreeMap ScopeOccurrenceId Nat compare} {reach reach' : ReachIndex} {reports reports' : List ScopeOccurrenceId} {t t' : State}
    (run : t'.issuing = t.issuing ∧ t'.issueNext = t.issueNext ∧ t'.batchTokens = t.batchTokens ∧ t'.batchSignals = t.batchSignals ∧ t'.batchIntents = t.batchIntents ∧ t'.writes = t.writes ∧ t'.draft = t.draft) (report : Cell.Agree (.idled v) t t') (c : Cell) :
    Owns v c ∧ ((c.Scan → c.Agree t t') → c.Agree (leftBy ctx v b scope flows type_ i above busy reach reports t) (leftBy ctx v b scope flows type_ i above busy' reach' reports' t')) ∨
      c.Agree t (leftBy ctx v b scope flows type_ i above busy reach reports t) ∧ c.Agree t' (leftBy ctx v b scope flows type_ i above busy' reach' reports' t') := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  cases c
  case running => exact .inl ⟨.running, fun _ => by unfold leftBy; simp [Cell.Agree, runningOf, r1, r3, r4, r5, r6, r7]⟩
  case record id => exact left_record id
  case itemOrdinal id => exact left_itemOrdinal id
  case endRaised id => exact left_endRaised id
  case ref key => exact left_ref key
  case issued issue => exact left_issued issue
  case idled key =>
    by_cases same : v = key
    · subst same; exact .inl ⟨.idled, fun _ => idleReport_congr _ (idleReport_congr _ report)⟩
    · exact .inr ⟨(idleReport_other _ _ same).trans (idleReport_other _ _ same), (idleReport_other _ _ same).trans (idleReport_other _ _ same)⟩
  all_goals exact .inr ⟨rfl, rfl⟩

/-- **It is local**: it writes only what its unit owns. -/
theorem occurred_local (unseeded : v ≠ .ofRoot .seed) (passer : Passer ctx (arisen v b scope) type_) (at_ : Arising ctx v b scope flows t) :
    Runs (Arising ctx v b scope flows) (fun u => .ok (occurred ctx v b scope flows type_ u, ())) (occurBody v scope t) t := by
  refine Runs.mk (LocalAt.step (fun _ owned _ => .own owned) fun t' at' agree => ⟨rfl, fun c => ?_⟩) fun _ _ _ e ran => by cases ran
  have absent := at_.absent unseeded
  have absent' := at'.absent unseeded
  have run := agree _ (.own .running)
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have issuing : t.issuing = v := by obtain ⟨s, _, rfl⟩ := at_; rfl
  have issuing' : t'.issuing = v := by obtain ⟨s, _, rfl⟩ := at'; rfl
  have report := agree _ (.own .idled)
  have place := instanceOf_seen (base := scope) (fun c seen => by cases seen with | scope above => exact agree _ (.placed (.scope above))) (agree _ (.placed .instanceId))
  have parent := parentKey_seen (base := scope) fun c placed => agree c (.placed placed)
  obtain ⟨_, _, _, shape⟩ := occurred_shape unseeded passer at_
  obtain ⟨_, _, _, shape'⟩ := occurred_shape unseeded passer at'
  rw [shape, shape', place, parent]
  exact left_agree ⟨r1, r2, r3, r4, r5, r6, r7⟩ report c

theorem occur_settles (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) (passer : Passer ctx (arisen v b scope) type_) :
    Settles ctx v (occurs b scope flows) (Arising ctx v b scope flows) (fun _ => True) [] (K5bPasses.leaving ctx (arisen v b scope) flows) where
  leaves u t at_ ran := by
    rw [dispatch_occur wired unseeded passer at_] at ran
    cases ran
    obtain ⟨_, _, _, shape⟩ := occurred_shape unseeded passer at_
    obtain ⟨s, start, rfl⟩ := at_
    have run := start.site.rest.running
    simp only [runningOf, Prod.mk.injEq] at run
    rw [shape]
    refine ⟨⟨run.2.2.2.1, ?_, run.2.2.2.2.1, run.2.2.2.2.2.1⟩, rfl, trivial⟩
    show s.batchTokens ++ _ = _
    rw [run.2.2.1]; rfl
  journals _ _ _ _ _ _ := trivial
  ungrouped := ⟨fun _ _ _ inside => (by cases inside), fun _ => rfl⟩

/-- The cells of its unit. -/
def occurCells (v : UnitKey) (scope : ScopeOccurrenceId) (s : State) : Foot := brimming v (occurBody v scope (taken v s))

/-- **Its whole unit runs in its cells.** -/
theorem occur_runs (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) (passer : Passer ctx (arisen v b scope) type_) (start : Arises ctx v b scope flows s) :
    Runs (Arises ctx v b scope flows) (lift (act ctx v (occurs b scope flows))) (occurCells v scope s) s :=
  settled_unit wired unseeded (fun _ owned _ => .own owned) (fun u start => ⟨start.site, u, start, rfl⟩) start
    ((occurred_local unseeded passer ⟨s, start, rfl⟩).relabel ⟨s, start, rfl⟩ fun u at_ => ⟨_root_.id, by
      show (K5bSignalled.settled ctx (occurs b scope flows) u).map (·, ()) = _
      rw [dispatch_occur wired unseeded passer at_]; rfl⟩) (occur_settles wired unseeded passer)

/-- What it leaves. -/
theorem occur_left (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) (passer : Passer ctx (arisen v b scope) type_) (start : Arises ctx v b scope flows s) (ran : act ctx v (occurs b scope flows) s = .ok t) :
    t = ended v (occurs b scope flows) (occurred ctx v b scope flows type_ (taken v s)) := by
  have at_ : Arising ctx v b scope flows (taken v s) := ⟨s, start, rfl⟩
  obtain ⟨h, same⟩ := settled_stages wired unseeded (occur_settles (v := v) (flows := flows) wired unseeded passer) start.site at_
  rw [lift_ok (a := ()) |>.mpr ran] at same
  simp only [andThen, lift, dispatch_occur wired unseeded passer at_, Except.map, Except.mapError, Except.ok.injEq, Prod.mk.injEq] at same
  exact same.1

theorem occurred_compact (unseeded : v ≠ .ofRoot .seed) (passer : Passer ctx (arisen v b scope) type_) (start : Arises ctx v b scope flows s) : Compact (occurred ctx v b scope flows type_ (taken v s)) := by
  have rest := start.site.rest.compact
  have before : Compact (taken v s) := ⟨rest.busyCount, rest.calledIn, rest.offerRounds, rest.tokensIn, rest.reachIn, rest.registry⟩
  have reserved : Compact ((taken v s).reserve b scope).1 := by
    obtain ⟨_, shape⟩ := reserve_shape (u := taken v s) (v := v) (b := b) (scope := scope) rfl rfl (Arising.absent (flows := flows) (ctx := ctx) unseeded ⟨s, start, rfl⟩)
    rw [shape]; exact ⟨before.busyCount, before.calledIn, before.offerRounds, before.tokensIn, before.reachIn, before.registry⟩
  have begins : Compact (((taken v s).reserve b scope).1.startReserved (arisen v b scope) type_).1 := by
    generalize ((taken v s).reserve b scope).1 = r at *
    simp only [State.startReserved, passer.reserved, Bool.false_eq_true, ite_false, State.recordStart, State.busyPut]
    compacts reserved
  exact recordEnd_compact (emit_compact (withoutRecord_compact begins _) _ _ _) _ _

/-! ## As a neighbour -/

/-- Its occurrence goes with it, and so its tokens are all it adds, where it stands. -/
theorem occur_adds (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) (passer : Passer ctx (arisen v b scope) type_) (start : Arises ctx v b scope flows s) (ran : act ctx v (occurs b scope flows) s = .ok t) : Adds ⟨scope, none, false⟩ s t := by
  obtain rfl := occur_left wired unseeded passer start ran
  have compact := ended_compact (v := v) (next := occurs b scope flows) (occurred_compact unseeded passer start)
  have running := ended_running (v := v) (next := occurs b scope flows) (s := occurred ctx v b scope flows type_ (taken v s))
  have quiet : (ended v (occurs b scope flows) (occurred ctx v b scope flows type_ (taken v s))).reporting = [] := rfl
  obtain ⟨scopes, _, _, items, records, slots, _⟩ := ended_same (v := v) (next := occurs b scope flows) (s := occurred ctx v b scope flows type_ (taken v s))
  have variables := (ended_frame (v := v) (next := occurs b scope flows) (s := occurred ctx v b scope flows type_ (taken v s))).2
  have tokens : ∀ (unit : UnitKey) token, (ended v (occurs b scope flows) (occurred ctx v b scope flows type_ (taken v s))).queuedTokens[unit]? = some token → s.queuedTokens[unit]? = some token ∨ Lies ⟨scope, none, false⟩ s token.busyScope := fun unit token found => by
    obtain ⟨_, _, _, shape⟩ := occurred_shape (flows := flows) unseeded passer ⟨s, start, rfl⟩
    rw [shape] at found
    simp only [K5bSignalled.ended, queueBatch_grouped_eq, Kernel.Laws.Step.journalDraft_eq, leftBy] at found
    rcases inserted_tokens _ found with old | ⟨index, inside⟩
    · exact .inl old
    · refine .inr ?_
      have listed := (List.mem_zipIdx inside).2.2
      have among : token ∈ (taken v s).batchTokens ++ K5bPasses.leaving ctx (arisen v b scope) flows := by rw [listed]; exact List.getElem_mem _
      have run := start.site.rest.running
      simp only [runningOf, Prod.mk.injEq] at run
      rcases List.mem_append.mp among with no | among
      · rw [show (taken v s).batchTokens = [] from run.2.2.1] at no; cases no
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp among; exact fun _ _ above => above
  generalize ended v (occurs b scope flows) (occurred ctx v b scope flows type_ (taken v s)) = r at *
  obtain ⟨_, _, _, shape⟩ := occurred_shape (flows := flows) unseeded passer ⟨s, start, rfl⟩
  rw [shape] at scopes items records slots variables
  replace scopes : r.scopeMap = s.scopeMap := scopes
  replace items : r.openItems = s.openItems := items
  replace slots : r.slots = s.slots := slots
  replace variables : r.variables = s.variables := variables
  exact {
    compact, quiet, running, tokens
    runless := fun none_ => by rw [slots]; exact none_
    bound := fun bound => bound.frame scopes variables
    items := fun key item found => .inl ⟨item, items ▸ found, rfl⟩
    records := fun id o' found => .inl (by
      rw [records] at found
      dsimp only [leftBy] at found
      rw [Std.ExtTreeMap.getElem?_erase] at found
      split at found
      · cases found
      · rename_i other
        rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right other, Std.ExtTreeMap.getElem?_insertIfNew, ite_eq_right fun both => other both.1] at found
        exact ⟨o', found⟩)
    scopes := fun y entry found => .inl (scopes ▸ found)
    steady := fun y entry found => .inl (scopes ▸ found)
    held := fun id entry found => .inl ⟨entry, slots ▸ found⟩
    parked := fun id flow found => .inl ⟨flow, slots ▸ found⟩
    retained := fun issue record found => .inl ⟨record, slots ▸ found, rfl⟩
    bodies := fun id run found => .inl ⟨run, slots ▸ found, rfl⟩ }

theorem occur_whole (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (start : Arises ctx v b scope flows s) (untokened : s.queuedTokens[v]? = none) (bound : VarsBound t)
    (ran : act ctx v (occurs b scope flows) s = .ok t) : Whole ctx t := by
  obtain ⟨raw, step, rfl⟩ := act_steps start.site.queued ran
  exact ⟨K5bFired.Mixed.unreport wired (whole.mixed.step wired asked (fun _ _ _ _ found => by rw [untokened] at found; cases found) (.fired step)),
    K5bGeneral.unreported_calls (K5bGeneral.calls_mixed ⟨whole.mixed.placed.1, whole.calls⟩ whole.mixed.between (.fired step)), whole.references, whole.apart, bound⟩

/-- What the exchange knows of such an occurrence while its signal waits. -/
structure Occurs (ctx : Ctx) (v : UnitKey) (b : ElementId) (scope : ScopeOccurrenceId) (flows : List FlowId) (type_ : String) (s : State) : Prop where
  unseeded : v ≠ .ofRoot .seed
  passer : Passer ctx (arisen v b scope) type_
  start : Arises ctx v b scope flows s
  untokened : s.queuedTokens[v]? = none

abbrev occurOwn (scope : ScopeOccurrenceId) : Own := ⟨scope, none, false⟩
abbrev occurEffect (b : ElementId) (scope : ScopeOccurrenceId) : Effect := K5bLeaves.choosingEffect ⟨scope, b⟩ {}

theorem occur_told (start : Arises ctx v b scope flows s) : Told (conditionReads ctx) ctx.program v s (occurEffect b scope) (occurCells v scope s) := by
  refine ⟨fun c wrote => .own (wrote.elim Brim.owns _root_.id), fun c read => ?_⟩
  rcases read with brim | read
  · exact .own brim.owns
  · cases read with
    | own owned => exact .own owned
    | placed placed => exact .placed (place := ⟨scope, b⟩) rfl start.stands (taken_placed placed)

/-- **It tells its cells.** -/
theorem Occurs.tells (known : Occurs ctx v b scope flows type_ s) : Tells (conditionReads ctx) ctx.program v (occurOwn scope) (occurEffect b scope) (occurCells v scope s) s := by
  have rest := known.start.site.rest
  have untabled := untabled_of rest.formed (Kind.idle_of rest) known.start.site.unrun known.unseeded
  have told := occur_told known.start
  refine { unseeded := known.unseeded, unrun := known.start.site.unrun, seat := fun _ found => (by rw [known.untokened] at found; cases found), unheld := nofun, waits := fun _ _ no => (nomatch no), calm := ?_,
           writes := fun c written => .inr (told.writes c written), reads := fun c read => .inr (told.reads c read), bindings := fun y name stood read => ?_, unscanned := fun p read => ?_ }
  · exact { writes := fun _ no => no, uses := fun _ no => no, ends := fun _ no => no, sole := fun _ no => no.elim, acts := fun _ no => no.elim, homes := known.start.stands,
            homed := ⟨_, rfl, rfl⟩, places := fun place same => .inl (by rw [show place = _ from same]), removes := fun _ no => no.elim, rooted := fun _ reaches => by obtain ⟨_, _, _, _, no, _⟩ := reaches; exact no.elim }
  · rcases read with brim | read
    · cases brim with | rim rim => cases rim
    · cases read with
      | own owned => cases owned with | binding _ entered => exact absurd ⟨_, _, _, rfl, entered⟩ (unentered rest.formed untabled stood)
      | placed placed => cases placed
  · rcases read with brim | read
    · cases brim with | rim rim => cases rim
    · cases read with
      | own owned => cases owned
      | placed placed => cases placed

/-- **An occurrence beside its host is a unit that writes nothing.** -/
theorem Occurs.neighbour (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (known : Occurs ctx v b scope flows type_ s) :
    Neighbour ctx v (occurOwn scope) (occurEffect b scope) (occurCells v scope s) (occurCells v scope s) (act ctx v (occurs b scope flows)) (Arises ctx v b scope flows) s where
  tells := known.tells
  reads _ read := read
  writes _ written := written
  runs := occur_runs wired known.unseeded known.passer known.start
  holds := known.start
  seat _ same := by cases same
  adds _ ran := occur_adds wired known.unseeded known.passer known.start ran
  whole _ ran := occur_whole wired asked whole known.start known.untokened ((occur_adds wired known.unseeded known.passer known.start ran).bound whole.bound) ran
  lasts _ t _ _ adds whole' same := by
    have queued := same (.signal v) (.inl (.rim .taking)) nofun
    have ran := same (.transition v) (.inl (.rim .transition)) nofun
    have token := same (.token v) (.inr (.own .taken)) nofun
    have stands := same (.scope scope) (.inr (.placed (.scope (List.suffix_refl _)))) nofun
    simp only [Cell.Agree] at queued ran token stands
    have start : Arises ctx v b scope flows t := ⟨⟨⟨whole'.mixed.placed.1, adds.compact, adds.quiet, adds.running⟩, queued.trans known.start.site.queued,
      (Std.ExtTreeMap.contains_eq_isSome_getElem?.trans (ran ▸ rfl)).trans (Std.ExtTreeMap.contains_eq_isSome_getElem?.symm.trans known.start.site.unrun)⟩,
      Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [stands]; exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mp known.start.stands)⟩
    refine ⟨start, fun y ran => ?_⟩
    have more := occur_adds wired known.unseeded known.passer start ran
    exact ⟨(occur_whole wired asked whole' start (token.trans known.untokened) (more.bound whole'.bound) ran).mixed.placed.1, more.compact, more.quiet, more.running⟩

end K5bClosers

#print axioms K5bClosers.Occurs.neighbour
