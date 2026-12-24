module

public import Begun
public import Settles
import all Settles
import all Removes
import all Works
import all Cancels
import all Crosses
import all Fired
import all Signalled
import all Stages
import all Unit
import all Leaves
import all Mixed
import all Lineage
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
import all Kernel.Registry
import all Kernel.Feature.Flow
import all Kernel.Feature.Compensation
import all Kernel.Feature.Subscriptions
import all Kernel.Laws.Step

/-! # Spike (K5b, repricing): the fired boundary's completion

The last signal an interrupting firing queues: the boundary's own occurrence completes and its flows' tokens are queued. The occurrence owns
nothing, nothing waits for it and nothing hangs on it. -/

@[expose] public section

namespace K5bPasses

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit K5bSignalled K5bStages K5bPlain K5bWaking K5bWipes K5bBreaks K5bFires K5bDisarms K5bInterrupts K5bFired K5bCarried
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open K5bAccuracy (Wired)
open K5bMixed (Mixed MixedStep)
open K5bCancels (Gone)
open Kernel.Feature.Flow (leavesByJobs leaveSource queued)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey} {o : Occurrence} {flows : List FlowId} {type_ : String} {item : OpenItem} {fired : Fired} {host : OccurrenceId}

/-- What the firing queues last. -/
abbrev passes (o : Occurrence) (flows : List FlowId) : Signal := .complete o.id (.flows flows) (.values []) .outward

/-- The occurrence as its completion begins it. -/
abbrev entered (o : Occurrence) : Occurrence := { o with begun := true }

/-- What the model says of a boundary's occurrence: it is of no element of the program, and leaves by tokens. -/
structure Passer (ctx : Ctx) (o : Occurrence) (type_ : String) : Prop where
  alien : ctx.program.element? o.element = none
  typed : ctx.program.sourceType? o.element = some type_
  jobless : leavesByJobs ctx (entered o) = false
  flowing : o.continuation = .flow
  reserved : o.begun = false
  declared : ∀ s id, ctx.takeOrder s id = .declared

/-- What the unit starts from. -/
structure PassStart (ctx : Ctx) (v : UnitKey) (o : Occurrence) (flows : List FlowId) (s : State) : Prop where
  site : Site ctx v (passes o flows) s
  record : s.occurrenceMap[o.id]? = some o
  bare : ∀ item ∈ itemList s.openItems, item.id.occurrence ≠ o.id ∧ item.attachedTo ≠ some o.id
  unowning : s.owners.getD o.id ∅ = ∅
  unlooped : s.slots.multiInstanceMap[o.id]? = none

def Passing (ctx : Ctx) (v : UnitKey) (o : Occurrence) (flows : List FlowId) (t : State) : Prop := ∃ s, PassStart ctx v o flows s ∧ t = taken v s

/-- The completion, in one piece. -/
def passed (ctx : Ctx) (o : Occurrence) (flows : List FlowId) (type_ : String) (u : State) : State :=
  ((((u.startReserved o type_).1.withoutRecord o.id).emit (queued ctx false flows) o.scope (leaveSource (entered o))).recordEnd (key u o) .completed)

theorem bare_same (bare : ∀ item ∈ itemList s.openItems, item.id.occurrence ≠ o.id ∧ item.attachedTo ≠ some o.id) (formed : WellFormed ctx.program s) {t : State} (items : t.openItems = s.openItems) (attached : t.attached = s.attached) :
    t.closeOwnItems o.id = t ∧ t.disarm o.id = t := by
  constructor
  · have none_ : (itemList t.openItems).filter (·.id.occurrence == o.id) = [] := List.filter_eq_nil_iff.mpr fun item inside => by simpa using (bare item (items ▸ inside)).1
    have keyed : KeyedBy t.openItems := items ▸ formed.distinct.items
    rw [closeOwnItems_eq _ _ keyed, none_]
    have whole : (t.openItems.filter fun _ item => item.id.occurrence != o.id) = t.openItems := Std.ExtTreeMap.ext_getElem? fun k => by
      rw [Std.ExtTreeMap.getElem?_filter]
      cases found : t.openItems[k]? with
      | none => rfl
      | some item =>
        have := (bare item (items ▸ mem_itemList.mpr ⟨k, found⟩)).1
        simp [Option.filter, this]
    simp [whole, reachReported_def]
  · have none_ : t.attachedItems o.id = [] := by
      have : t.attachedItems o.id = s.attachedItems o.id := by simp only [State.attachedItems, items, attached]
      rw [this, attachedItems_eq formed.attached]
      exact List.filter_eq_nil_iff.mpr fun item inside => by simpa using (bare item inside).2
    unfold State.disarm
    simp [none_, reachReported_def]

theorem dispatch_pass (wired : Wired ctx) (passer : Passer ctx o type_) (at_ : Passing ctx v o flows u) :
    settled ctx (passes o flows) u = .ok (passed ctx o flows type_ u) := by
  obtain ⟨s, start, rfl⟩ := at_
  obtain ⟨site, record, bare, unowning, unlooped⟩ := start
  have formed := site.rest.formed
  have run := site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have found : (taken v s).occurrence? o.id = some o := by simp [State.occurrence?, taken, record, Option.filter]
  have unlistened := K5bSilent.silent wired.stage.admitted
  have deferred_ := fun a b => Laws.Step.deferred_unmarked (K5bThrown.unmarked wired) a b
  have started : ((taken v s).startReserved o type_).2 = entered o := by simp [State.startReserved, passer.reserved]
  have startedItems : ((taken v s).startReserved o type_).1.openItems = s.openItems ∧ ((taken v s).startReserved o type_).1.attached = s.attached ∧ ((taken v s).startReserved o type_).1.owners = s.owners ∧
      ((taken v s).startReserved o type_).1.scopeMap = s.scopeMap ∧ ((taken v s).startReserved o type_).1.instanceId = s.instanceId ∧ ((taken v s).startReserved o type_).1.interrupted = s.interrupted ∧
      ((taken v s).startReserved o type_).1.batchSignals = [] := by
    simp [State.startReserved, passer.reserved, State.recordStart, taken, run.2.2.2.1]
  obtain ⟨items, attached, owners, scopes, instance_, _, signals⟩ := startedItems
  obtain ⟨closes, disarms⟩ := bare_same bare formed items attached
  have unowned : ((taken v s).startReserved o type_).1.ownedBy o.id = [] := by simp only [State.ownedBy, owners]; unfold ownedIn; simp [unowning]
  have unscoped : stale (taken v s) (signalWork Registry.hooks ctx (passes o flows)) = false := by simp [stale, signalWork, SignalWork.occurrences, found]
  have ungone : gone (taken v s) (signalWork Registry.hooks ctx (passes o flows)) = none := by simp [gone, signalWork, found]
  have run : complete Registry.hooks ctx o.id (.flows flows) (.values []) .outward [] (taken v s) = .ok (passed ctx o flows type_ (taken v s)) := by
    unfold complete
    simp only [found, passer.typed, started, offerCaught, List.isEmpty_nil, ite_true, closes, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ite_false]
    rw [Laws.Registry.hooks_leave]
    unfold Feature.Subscriptions.leave
    simp only [disarms, K5bLeaves.select_idle wired, listenEnd, unlistened.listen, bind, Except.bind, pure, Except.pure]
    rw [ite_eq_right (by decide +kernel), ite_eq_left (by decide +kernel)]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, resolveOutputs, passer.flowing]
    generalize made : ((taken v s).startReserved o type_).1 = r at *
    have written : ∀ writer, Registry.hooks.writeOutputs ctx o.scope [] writer r = .ok r := fun writer => by rw [Laws.Registry.hooks_writeOutputs]; rfl
    have calm : r.interruptedIn o.id = false := by simp [State.interruptedIn, State.localScope?, unowned]
    have nothing : Registry.hooks.completed ctx (entered o) r = .ok r := by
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
    have removed : r.removeOccurrence ctx.positionLe o.id = r.withoutRecord o.id := by
      unfold State.removeOccurrence
      have : (r.withoutRecord o.id).ownedBy o.id = r.ownedBy o.id := by simp only [State.ownedBy, withoutRecord_eq]
      simp only [this, unowned, List.mergeSort_nil]; rfl
    have keys : r.keyOf (entered o) = key (taken v s) o := by rw [keyOf_eq, key_in, key_in, scopes, instance_]; rfl
    simp only [written, nothing, calm, Bool.false_eq_true, ite_false, removed, deferred_, keys]
    unfold continueAfter
    simp only [passer.flowing, Bool.false_eq_true, ite_false]
    rw [Laws.Registry.hooks_outflow]
    unfold Feature.Flow.outflow Feature.Flow.leaveBy
    simp only [K5bLeaves.rerun_none wired, Bool.and_false, Bool.false_eq_true, ite_false, passer.declared, passer.jobless]
    unfold passed
    rw [made]
    rfl
  unfold K5bSignalled.settled dispatchSignal SignalWork.perform
  rw [unscoped, ungone]
  simp only [Bool.false_eq_true, ite_false]
  show ((complete Registry.hooks ctx o.id (.flows flows) (.values []) .outward [] (taken v s)).mapError _).bind _ = _
  rw [run]
  show absorb Registry.hooks ctx 0 (passed ctx o flows type_ (taken v s)) = _
  have none_ : (passed ctx o flows type_ (taken v s)).batchSignals = [] := by
    unfold passed; rw [recordEnd_eq, emit_eq, withoutRecord_eq]; exact signals
  unfold absorb
  rw [none_]
  rfl

/-! ## Its cells -/

inductive PassReads (v : UnitKey) (o : Occurrence) (s : State) : Cell → Prop where
  | own {c} : Owns v c → PassReads v o s c
  | gone {c} : Gone o.id o s c → PassReads v o s c
  | placed {c} : Placed s o.scope c → PassReads v o s c

inductive PassWrites (v : UnitKey) (o : Occurrence) (s : State) : Cell → Prop where
  | own {c} : Owns v c → PassWrites v o s c
  | gone {c} : Gone o.id o s c → PassWrites v o s c

def passCells (v : UnitKey) (o : Occurrence) (s : State) : Foot := ⟨PassReads v o s, PassWrites v o s⟩

theorem pass_covers (c : Cell) (written : (passCells v o s).writes c) (_ : ¬ c.Scan) : (passCells v o s).reads c := by
  cases written with
  | own owned => exact .own owned
  | gone gone => exact .gone gone

/-- The record is known in both states by one name, whose Occurrence it is by then. -/
theorem entered_key {t : State} (scopes : t.scopeMap = u.scopeMap) (instance_ : t.instanceId = u.instanceId) : key t (entered o) = key u o := by rw [key_in, key_in, scopes, instance_]; rfl

theorem passed_shape (reserved : o.begun = false) (record : u.occurrenceMap[o.id]? = some o) : ∃ busy reach reports, passed ctx o flows type_ u = { u with
    occurrenceMap := (u.occurrenceMap.insert o.id (entered o)).erase o.id, itemOrdinals := u.itemOrdinals.erase o.id, endRaised := u.endRaised.erase o.id, refs := u.refs.erase (key u o)
    idled := idleReport (idleReport u.idled u.issuing o.busy) u.issuing (entered o).busy, batchTokens := u.batchTokens ++ (queued ctx false flows).map (Token.flow · o.scope (leaveSource (entered o)))
    draft := { u.draft with started := u.draft.started ++ [{ occurrence := key u o, parent := u.parentKey o.scope, sourceType := type_ }], ended := u.draft.ended ++ [(key u o, .completed)] }
    busyCount := busy, reachIn := reach, reporting := reports } := by
  have start : (u.startReserved o type_).1 = { u with
      occurrenceMap := u.occurrenceMap.insert o.id (entered o), busyCount := u.busyPut (entered o), idled := idleReport u.idled u.issuing o.busy, reporting := u.reachReported [] [o.id]
      draft := { u.draft with started := u.draft.started ++ [{ occurrence := key u o, parent := u.parentKey o.scope, sourceType := type_ }] } } := by
    simp only [State.startReserved, reserved, Bool.false_eq_true, ite_false, State.recordStart, State.idlePut, record, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, keyOf_eq]
    rw [entered_key (u := u) (by rfl) (by rfl)]
  unfold passed
  rw [start, recordEnd_eq, emit_eq, withoutRecord_eq]
  simp only [State.refsErase, keyOf_eq, Std.ExtTreeMap.getElem?_insert_self, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [entered_key (u := u) (by rfl) (by rfl)]
  exact ⟨_, _, _, rfl⟩

/-- **The completion is local**: it touches its unit's own cells and its record, and reads where it stands. -/
theorem passed_local (reserved : o.begun = false) (at_ : Passing ctx v o flows t) :
    Runs (Passing ctx v o flows) (fun u => .ok (passed ctx o flows type_ u, ())) (passCells v o t) t := by
  refine Runs.mk (LocalAt.step pass_covers fun t' at' agree => ⟨rfl, fun c => ?_⟩) fun _ _ _ e ran => by cases ran
  have record : t.occurrenceMap[o.id]? = some o ∧ t.issuing = v := by obtain ⟨s, start, rfl⟩ := at_; exact ⟨start.record, rfl⟩
  have record' : t'.occurrenceMap[o.id]? = some o ∧ t'.issuing = v := by obtain ⟨s, start, rfl⟩ := at'; exact ⟨start.record, rfl⟩
  have run := agree _ (.own .running)
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have report := agree _ (.own .idled)
  have named : key t' o = key t o := key_congr (instanceOf_seen (base := o.scope) (fun c chain => by cases chain with | scope above => exact agree _ (.placed (.scope above))) (agree _ (.placed .instanceId)))
  have parent : t'.parentKey o.scope = t.parentKey o.scope := parentKey_seen fun c placed => agree c (.placed placed)
  obtain ⟨_, _, _, shape⟩ := passed_shape (ctx := ctx) (flows := flows) (type_ := type_) reserved record.1
  obtain ⟨_, _, _, shape'⟩ := passed_shape (ctx := ctx) (flows := flows) (type_ := type_) reserved record'.1
  rw [shape, shape']
  simp only [named, parent, record.2, record'.2]
  cases c
  case running => exact .inl ⟨.own .running, fun _ => by simp [Cell.Agree, runningOf, r3, r2, r4, r5, r6, r7]⟩
  case record id =>
    by_cases same : o.id = id
    · subst same; exact .inl ⟨.gone .record, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert, same]
  case itemOrdinal id =>
    by_cases same : o.id = id
    · subst same; exact .inl ⟨.gone .itemOrdinal, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case endRaised id =>
    by_cases same : o.id = id
    · subst same; exact .inl ⟨.gone .endRaised, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case ref ref =>
    by_cases same : key t o = ref
    · subst same; exact .inl ⟨.gone .ref, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case idled unit =>
    by_cases same : v = unit
    · subst same; exact .inl ⟨.own .idled, fun _ => idleReport_congr _ (idleReport_congr _ report)⟩
    · exact .inr ⟨(idleReport_other _ _ same).trans (idleReport_other _ _ same), (idleReport_other _ _ same).trans (idleReport_other _ _ same)⟩
  all_goals exact .inr ⟨rfl, rfl⟩

/-! ## The whole unit -/

/-- The tokens it queues. -/
def leaving (ctx : Ctx) (o : Occurrence) (flows : List FlowId) : List Token := (queued ctx false flows).map (Token.flow · o.scope (leaveSource (entered o)))

theorem pass_settles (wired : Wired ctx) (passer : Passer ctx o type_) : Settles ctx v (passes o flows) (Passing ctx v o flows) (fun _ => True) [] (leaving ctx o flows) where
  leaves u t at_ ran := by
    rw [dispatch_pass wired passer at_] at ran
    cases ran
    obtain ⟨s, start, rfl⟩ := at_
    obtain ⟨_, _, _, shape⟩ := passed_shape (ctx := ctx) (flows := flows) (type_ := type_) (u := taken v s) passer.reserved start.record
    have run := start.site.rest.running
    simp only [runningOf, Prod.mk.injEq] at run
    rw [shape]
    refine ⟨⟨run.2.2.2.1, ?_, run.2.2.2.2.1, run.2.2.2.2.2.1⟩, rfl, trivial⟩
    show s.batchTokens ++ _ = _
    rw [run.2.2.1]; rfl
  journals _ _ _ _ _ _ := trivial
  ungrouped := ⟨fun _ _ _ inside => (by cases inside), fun _ => rfl⟩

/-- The cells the completion's unit touches. -/
def passUnit (v : UnitKey) (o : Occurrence) (s : State) : Foot := brimming v (passCells v o (taken v s))

/-- **A fired boundary's completion, end to end.** -/
theorem pass_held (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) (passer : Passer ctx o type_) (start : PassStart ctx v o flows s) :
    Runs (PassStart ctx v o flows) (lift (act ctx v (passes o flows))) (passUnit v o s) s :=
  settled_unit wired unseeded pass_covers (fun u start => ⟨start.site, u, start, rfl⟩) start
    ((passed_local (type_ := type_) passer.reserved ⟨s, start, rfl⟩).relabel ⟨s, start, rfl⟩ fun u at_ => ⟨_root_.id, by
      show (K5bSignalled.settled ctx (passes o flows) u).map (·, ()) = _
      rw [dispatch_pass wired passer at_]; rfl⟩) (pass_settles wired passer)

#print axioms pass_held

end K5bPasses
