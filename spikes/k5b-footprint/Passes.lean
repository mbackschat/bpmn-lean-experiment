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

/-! ## Apart from the pending firing -/

/-- What each of the two is known by at the state both are offered at. -/
structure Beside (ctx : Ctx) (v : UnitKey) (o : Occurrence) (flows : List FlowId) (w : UnitKey) (item : OpenItem) (fired : Fired) (host : OccurrenceId) (s : State) : Prop where
  unseeded : v ≠ .ofRoot .seed
  start : PassStart ctx v o flows s
  stands : o.scope ∈ s.scopeMap
  untokened : s.queuedTokens[v]? = none
  firing : Firing ctx w item fired host
  ready : Ready ctx w item fired host s
  hosts : o.id ≠ host
  outside : ∀ y ∈ s.owners.getD host ∅, ¬ Above o.scope y
  unrelated : Unrelated v w

theorem PassStart.seat (start : PassStart ctx v o flows s) : o.id.scope = o.scope := start.site.rest.formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, start.record⟩)

/-- The unit's cells but its record's, which no kind of write names. -/
def rest (v : UnitKey) (o : Occurrence) (s : State) : Foot := ⟨fun c => (passUnit v o s).reads c ∧ ¬ Gone o.id o s c, fun c => (passUnit v o s).writes c ∧ ¬ Gone o.id o s c⟩

theorem gone_taken {c : Cell} (gone : Gone o.id o (taken v s) c) : Gone o.id o s c := by
  cases gone with
  | record => exact .record
  | itemOrdinal => exact .itemOrdinal
  | endRaised => exact .endRaised
  | ref => rw [taken_key]; exact .ref

theorem rest_told (start : PassStart ctx v o flows s) (stands : o.scope ∈ s.scopeMap) : Told (conditionReads ctx) ctx.program v s (K5bQueues.idlingEffect o.id o.element) (rest v o s) := by
  refine ⟨fun c written => ?_, fun c read => ?_⟩
  · obtain ⟨written, other⟩ := written
    rcases written with brim | written
    · exact .own brim.owns
    · cases written with
      | own owned => exact .own owned
      | gone gone => exact absurd (gone_taken gone) other
  · obtain ⟨read, other⟩ := read
    rcases read with brim | read
    · exact .own brim.owns
    · cases read with
      | own owned => exact .own owned
      | gone gone => exact absurd (gone_taken gone) other
      | placed placed => exact .placed (place := ⟨o.id.scope, o.element⟩) rfl (start.seat ▸ stands) (start.seat.symm ▸ taken_placed placed)

theorem pass_reaches {base : ScopeOccurrenceId} : ¬ Reaches ctx.program s (K5bQueues.idlingEffect o.id o.element) base := fun ⟨_, _, _, _, removes, _⟩ => removes

/-- **The completed record is none the other firing touches**: nothing waits for it. -/
theorem gone_untouched (start : PassStart ctx v o flows s) {c : Cell} (gone : Gone o.id o s c) : ¬ (fireCells w item host s).reads c ∧ ¬ (fireCells w item host s).writes c := by
  have formed := start.site.rest.formed
  have apart : ∀ other, Hung host (taken w s) other → other.id.occurrence ≠ o.id := fun other hung => (start.bare other (mem_itemList.mpr ⟨_, hung.1⟩)).1
  have keys : ∀ other occurrence, Hung host (taken w s) other → (taken w s).occurrenceMap[other.id.occurrence]? = some occurrence → key (taken w s) occurrence ≠ key s o := fun other occurrence hung at_ same => by
    rw [taken_key] at same
    have one := (formed.refs (key s o) o.id).mpr ⟨o, start.record, rfl⟩
    have two := (formed.refs (key s o) other.id.occurrence).mpr ⟨occurrence, at_, same⟩
    exact apart other hung (Option.some.inj (two.symm.trans one))
  have which : c = .record o.id ∨ c = .itemOrdinal o.id ∨ c = .ref (key s o) ∨ c = .endRaised o.id := by cases gone <;> simp
  have disarm : ¬ DisarmWrites host (taken w s) c := fun written => by
    cases written with
    | record hung => simp at which; exact apart _ hung which
    | itemOrdinal hung => simp at which; exact apart _ hung which
    | ref hung at_ => simp at which; exact keys _ _ hung at_ which
    | _ => simp at which
  have wiped : ¬ WipeWrites (boundaryArea item host (taken w s)) (taken w s) c := fun written => by
    cases written with
    | hosted at_ written => cases (show _ = host from at_); exact disarm written
    | held _ written => cases written <;> simp at which
    | _ => simp at which
  have rim : ¬ Rim w c := fun rim => by cases rim <;> simp at which
  refine ⟨fun read => ?_, fun written => written.elim rim wiped⟩
  rcases read with read | read
  · exact rim read
  · cases read with
    | own written _ => exact wiped written
    | hosted at_ read =>
      cases (show _ = host from at_)
      cases read with
      | own written _ => exact disarm written
      | _ => simp at which
    | asks at_ => cases (show c = .owners host from at_); simp at which

theorem Beside.cells (at_ : Beside ctx v o flows w item fired host s) :
    (∀ c, (passUnit v o s).writes c → c ≠ .running → ¬ (fireCells w item host s).reads c ∧ (¬ c.Scan → ¬ (fireCells w item host s).writes c)) ∧
      ∀ c, (fireCells w item host s).writes c → c ≠ .running → ¬ (passUnit v o s).reads c := by
  obtain ⟨unseeded, start, stands, untokened, firing, ready, hosts, outside, unrelated⟩ := at_
  have formed := start.site.rest.formed
  have run := start.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have seat := start.seat
  have unowned : ∀ id x, ¬ Vacates (conditionReads ctx) ctx.program v s (K5bQueues.idlingEffect o.id o.element) id x := fun id x vacates => by
    have ending := vacates.ending
    obtain rfl : id = o.id := ending.acts
    obtain ⟨entry, found, owns⟩ := ending.owned
    have : x ∈ s.owners.getD o.id ∅ := (formed.owners.members _ _).mpr (by unfold ownerIn; rw [found]; exact owns)
    rw [start.unowning] at this
    exact absurd this Std.ExtTreeMap.not_mem_empty
  let bears : ScopeOccurrenceId → ElementId := fun _ => host.element
  obtain ⟨one, two⟩ := told_apart formed run.1 unrelated ⟨start.site.unrun, unseeded⟩ ⟨ready.start.site.unrun, firing.unseeded⟩ (own := K5bQueues.idlingEffect o.id o.element) (other := hostEffect ctx item.element host bears s)
    ⟨fun _ => ⟨fun no => no.1, fun no => no.1⟩, ⟨fun _ no => no.elim, fun _ no => no.elim⟩, fun _ _ => ⟨fun no => no.1.elim, fun ⟨⟨y, inside, same⟩, places, removed⟩ => by
      subst same; rw [show _ = _ from places] at removed; exact outside y inside (seat ▸ removed.2.1)⟩⟩
    (rest_told start stands) (fire_told firing ready)
    (fun _ => {
      stands := fun place places => by rw [show place = _ from places]; exact seat ▸ stands
      seat := fun token found => by rw [untokened] at found; cases found
      named := fun x name stood reads => by
        rcases reads with ⟨brim | read, _⟩ | written
        · cases brim with | rim rim => cases rim
        · cases read with
          | own owned => cases owned with | binding _ entered => exact absurd ⟨_, _, _, rfl, entered⟩ (unentered formed (untabled_of formed run.1 start.site.unrun unseeded) stood)
          | gone gone => cases gone
          | placed placed => cases placed
        · exact written.elim
      seen := fun p key i reads => by
        rcases reads with ⟨brim | read, _⟩
        · cases brim with | rim rim => cases rim
        · cases read with
          | own owned => cases owned
          | gone gone => cases gone
          | placed placed => cases placed
      outside := fun place places x entry reaches above => by
        rw [show place = _ from places] at above
        obtain ⟨y, inside, within⟩ := reaches_region formed reaches
        exact absurd (List.IsSuffix.trans within above) (seat ▸ outside y inside)
      rooted := fun _ reaches => absurd reaches pass_reaches })
    (fun ⟨_, reaches⟩ => absurd reaches pass_reaches) (fun ⟨_, reaches⟩ => absurd reaches pass_reaches)
    ⟨fun _ no => no.elim, fun _ no => no.elim⟩ (fun _ both => hosts (both.1.symm.trans both.2)) (fun _ _ => ⟨fun no => no.elim, fun no => no.elim⟩)
    (fun id x vacates => absurd vacates (unowned id x)) (fun _ _ vacates place places => by rw [show place = _ from places]; exact seat ▸ outside _ (vacates_region formed vacates))
    (fun _ reaches => absurd reaches pass_reaches) (fire_rooted formed ready.interior)
  refine ⟨fun c written own => ?_, fun c written own read => ?_⟩
  · by_cases gone : Gone o.id o s c
    · exact ⟨(gone_untouched start gone).1, fun _ => (gone_untouched start gone).2⟩
    · exact one c ⟨written, gone⟩ own
  · by_cases gone : Gone o.id o s c
    · exact (gone_untouched start gone).2 written
    · exact two c written own ⟨read, gone⟩

/-! ## What each leaves for the other -/

theorem pass_leaves (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) (passer : Passer ctx o type_) (start : PassStart ctx v o flows s) (ran : act ctx v (passes o flows) s = .ok t) :
    t.openItems = s.openItems ∧ t.slots = s.slots ∧ t.scopeMap = s.scopeMap ∧ t.owners = s.owners ∧ Compact t ∧ t.reporting = [] ∧ runningOf t = (.ofRoot .seed, 0, [], [], [], [], {}) := by
  have at_ : Passing ctx v o flows (taken v s) := ⟨s, start, rfl⟩
  obtain ⟨h, same⟩ := settled_stages wired unseeded (pass_settles (v := v) (flows := flows) wired passer) start.site at_
  rw [lift_ok (a := ()) |>.mpr ran] at same
  simp only [andThen, lift, dispatch_pass wired passer at_, Except.map, Except.mapError, Except.ok.injEq, Prod.mk.injEq] at same
  obtain ⟨rfl, _⟩ := same
  obtain ⟨_, _, _, shape⟩ := passed_shape (ctx := ctx) (flows := flows) (type_ := type_) (u := taken v s) passer.reserved start.record
  obtain ⟨scopes, owners, _, items, _, slots, _⟩ := ended_same (v := v) (next := passes o flows) (s := passed ctx o flows type_ (taken v s))
  have rest := start.site.rest.compact
  have before : Compact (taken v s) := ⟨rest.busyCount, rest.calledIn, rest.offerRounds, rest.tokensIn, rest.reachIn, rest.registry⟩
  have begins : Compact ((taken v s).startReserved o type_).1 := by
    simp only [State.startReserved, passer.reserved, Bool.false_eq_true, ite_false, State.recordStart, State.busyPut]
    compacts before
  have compact : Compact (passed ctx o flows type_ (taken v s)) := recordEnd_compact (emit_compact (withoutRecord_compact begins _) _ _ _) _ _
  refine ⟨items.trans ?_, slots.trans ?_, scopes.trans ?_, owners.trans ?_, ended_compact compact, rfl, ended_running⟩ <;> rw [shape] <;> rfl

/-- **The pending firing survives the completion**, no token of its key among those queued. -/
theorem Beside.firing_survives (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (passer : Passer ctx o type_) (mixed : Mixed ctx s)
    (at_ : Beside ctx v o flows w item fired host s) (ran : act ctx v (passes o flows) s = .ok t) : Start ctx w item fired host s t ∧ t.queuedTokens[w]? = none := by
  have cells := at_.cells.1
  obtain ⟨items, slots, _, _, compact, quiet, running⟩ := pass_leaves wired at_.unseeded passer at_.start ran
  have kept := act_mixed wired asked mixed at_.untokened at_.start.site.queued ran
  obtain ⟨_, _, agree⟩ := (pass_held wired at_.unseeded passer at_.start).located s at_.start (fun c _ => .refl c s) t () (lift_ok.mpr ran)
  have same : ∀ c, (fireCells w item host s).reads c → c ≠ .running → c.Agree s t := fun c reads own => ((agree c).2 fun writes => (cells c writes own).1 reads).1
  have start := at_.ready.start
  refine ⟨⟨⟨⟨kept.placed.1, compact, quiet, running⟩, ?_, ?_⟩, by rw [items]; exact start.stands,
    ⟨kept.placed.1, by rw [slots]; exact start.alike.runless, fun key _ => by rw [items], fun _ _ _ _ => by rw [slots]⟩, by unfold Unlooped; rw [slots]; exact start.unlooped⟩, ?_⟩
  · have := same (.signal w) (.inl .taking) nofun
    simp only [Cell.Agree] at this; exact this.trans start.site.queued
  · have := same (.transition w) (.inl .transition) nofun
    simp only [Cell.Agree] at this
    exact (Std.ExtTreeMap.contains_eq_isSome_getElem?.trans (this ▸ rfl)).trans (Std.ExtTreeMap.contains_eq_isSome_getElem?.symm.trans start.site.unrun)
  · have := ((agree (.token w)).2 fun written => by
      rcases written with brim | written
      · cases brim with
        | rim rim => cases rim
        | token index => exact (at_.unrelated.2 index).2.2.1 rfl
      · cases written with
        | own owned => cases owned with
          | taken => exact at_.unrelated.1 rfl
          | token index => exact (at_.unrelated.2 index).2.2.1 rfl
        | gone gone => cases gone).1
    simp only [Cell.Agree] at this; exact this.trans at_.ready.untokened

/-- **The pending completion survives the firing.** -/
theorem Beside.pass_survives (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (mixed : Mixed ctx s)
    (at_ : Beside ctx v o flows w item fired host s) (ran : act ctx w (.fire item.id fired) s = .ok u) : PassStart ctx v o flows u := by
  have cells := at_.cells.2
  have start := at_.ready.start
  obtain ⟨fewer, ⟨compact, quiet, running⟩, _, bodies, _⟩ := fire_leaves wired at_.firing start ran
  have kept := act_mixed wired asked mixed at_.ready.untokened start.site.queued ran
  obtain ⟨owner, boundary, found, interrupts⟩ := at_.firing.found
  obtain ⟨_, _, agree⟩ := (fire_held wired at_.firing.unseeded at_.firing.queued at_.firing.site at_.firing.hangs found interrupts at_.firing.evented start).located s start (fun c _ => .refl c s) u () (lift_ok.mpr ran)
  have same : ∀ c, (passUnit v o s).reads c → c ≠ .running → c.Agree s u := fun c reads own => ((agree c).2 fun writes => cells c writes own reads).1
  refine ⟨⟨⟨kept.placed.1, compact, quiet, running⟩, ?_, ?_⟩, ?_, fun other inside => ?_, by rw [fewer.owners]; exact at_.start.unowning, by rw [bodies]; exact at_.start.unlooped⟩
  · have := same (.signal v) (.inl (.rim .taking)) nofun
    simp only [Cell.Agree] at this; exact this.trans at_.start.site.queued
  · have := same (.transition v) (.inl (.rim .transition)) nofun
    simp only [Cell.Agree] at this
    exact (Std.ExtTreeMap.contains_eq_isSome_getElem?.trans (this ▸ rfl)).trans (Std.ExtTreeMap.contains_eq_isSome_getElem?.symm.trans at_.start.site.unrun)
  · have := same (.record o.id) (.inr (.gone .record)) nofun
    simp only [Cell.Agree] at this; exact this.trans at_.start.record
  · obtain ⟨key, found⟩ := mem_itemList.mp inside
    exact at_.start.bare other (mem_itemList.mpr ⟨key, fewer.items key other found⟩)

/-! ## The exchange -/

/-- **A fired boundary's completion exchanges with the other stretch's pending firing**, whichever the reference ran first; every state on
either way keeps the invariant, accuracy included. -/
theorem pass_meets (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (passer : Passer ctx o type_) (mixed : Mixed ctx s) (at_ : Beside ctx v o flows w item fired host s) {y : State} :
    (∀ t, act ctx v (passes o flows) s = .ok t → act ctx w (.fire item.id fired) t = .ok y →
      ∃ u, act ctx w (.fire item.id fired) s = .ok u ∧ act ctx v (passes o flows) u = .ok y ∧ Mixed ctx t ∧ Mixed ctx u ∧ Mixed ctx y) ∧
    ∀ u, act ctx w (.fire item.id fired) s = .ok u → act ctx v (passes o flows) u = .ok y →
      ∃ t, act ctx v (passes o flows) s = .ok t ∧ act ctx w (.fire item.id fired) t = .ok y ∧ Mixed ctx t ∧ Mixed ctx u ∧ Mixed ctx y := by
  obtain ⟨owner, boundary, found, interrupts⟩ := at_.firing.found
  obtain ⟨cells, cells'⟩ := at_.cells
  have start := at_.ready.start
  have passes_ := pass_held wired at_.unseeded passer at_.start
  have fires := fire_held wired at_.firing.unseeded at_.firing.queued at_.firing.site at_.firing.hangs found interrupts at_.firing.evented start
  have atT : ∀ t b, lift (act ctx v (passes o flows)) s = .ok (t, b) → Start ctx w item fired host s t := fun _ _ made => (at_.firing_survives wired asked passer mixed (lift_ok.mp made)).1
  have atU : ∀ u b, lift (act ctx w (.fire item.id fired)) s = .ok (u, b) → PassStart ctx v o flows u := fun _ _ made => at_.pass_survives wired asked mixed (lift_ok.mp made)
  have keptT : ∀ t, act ctx v (passes o flows) s = .ok t → Mixed ctx t ∧ t.queuedTokens[w]? = none := fun t ran =>
    ⟨act_mixed wired asked mixed at_.untokened at_.start.site.queued ran, (at_.firing_survives wired asked passer mixed ran).2⟩
  have keptU : ∀ u, act ctx w (.fire item.id fired) s = .ok u → Mixed ctx u ∧ u.queuedTokens[v]? = none := fun u ran =>
    ⟨act_mixed wired asked mixed at_.ready.untokened start.site.queued ran, by rw [(fire_leaves wired at_.firing start ran).2.2.2.2]; exact at_.untokened⟩
  have endT : ∀ t b y b', lift (act ctx v (passes o flows)) s = .ok (t, b) → lift (act ctx w (.fire item.id fired)) t = .ok (y, b') → Rested ctx.program y ∧ Mixed ctx y := fun t b y b' made then_ => by
    obtain ⟨kept, untokened⟩ := keptT t (lift_ok.mp made)
    have there := (atT t b made).self
    obtain ⟨_, ⟨compact, quiet, running⟩, _⟩ := fire_leaves wired at_.firing there (lift_ok.mp then_)
    have ends := act_mixed wired asked kept untokened there.site.queued (lift_ok.mp then_)
    exact ⟨⟨ends.placed.1, compact, quiet, running⟩, ends⟩
  have endU : ∀ u b y b', lift (act ctx w (.fire item.id fired)) s = .ok (u, b) → lift (act ctx v (passes o flows)) u = .ok (y, b') → Rested ctx.program y ∧ Mixed ctx y := fun u b y b' made then_ => by
    obtain ⟨kept, untokened⟩ := keptU u (lift_ok.mp made)
    have there := atU u b made
    obtain ⟨_, _, _, _, compact, quiet, running⟩ := pass_leaves wired at_.unseeded passer there (lift_ok.mp then_)
    have ends := act_mixed wired asked kept untokened there.site.queued (lift_ok.mp then_)
    exact ⟨⟨ends.placed.1, compact, quiet, running⟩, ends⟩
  refine ⟨fun t ran ran' => ?_, fun u ran ran' => ?_⟩
  · have one := (lift_ok (a := ())).mpr ran
    obtain ⟨u, first, second⟩ := units_meet (a := ()) (b := ()) one (lift_ok.mpr ran') passes_ fires at_.start start (atT t () one) atU
      at_.start.site.rest (atT t () one).site.rest (fun u b made => (atU u b made).site.rest) (fun y b made => (endT t () y b one made).1) (fun u b y b' made then_ => (endU u b y b' made then_).1) cells cells'
    exact ⟨u, lift_ok.mp first, lift_ok.mp second, (keptT t ran).1, (keptU u ((lift_ok (a := ())).mp first)).1, (endT t () y () one (lift_ok.mpr ran')).2⟩
  · have one := (lift_ok (a := ())).mpr ran
    obtain ⟨t, first, second⟩ := units_meet (a := ()) (b := ()) one (lift_ok.mpr ran') fires passes_ start at_.start (atU u () one) atT
      at_.start.site.rest (atU u () one).site.rest (fun t b made => (atT t b made).site.rest) (fun y b made => (endU u () y b one made).1) (fun t b y b' made then_ => (endT t b y b' made then_).1)
      (fun c written own => ⟨cells' c written own, fun keyed both => (cells c both own).2 keyed written⟩) (fun c written own => (cells c written own).1)
    exact ⟨t, lift_ok.mp first, lift_ok.mp second, (keptT t ((lift_ok (a := ())).mp first)).1, (keptU u ran).1, (endU u () y () one (lift_ok.mpr ran')).2⟩

#print axioms pass_meets

end K5bPasses
