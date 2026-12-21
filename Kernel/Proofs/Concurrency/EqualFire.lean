module

public import Kernel.Proofs.Concurrency.EqualThrow
import all Kernel.IL.Types
import all Kernel.State.Wait
import all Kernel.Laws.IL.Reads
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.Items
import all Kernel.State.Removal
import all Kernel.Hooks
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Jobs
import all Kernel.Step.Finish
import all Kernel.Step.Stale
import all Kernel.Step.Outputs
import all Kernel.State.Values
import all Kernel.Feature.Propagation.Throws
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Delivery
import all Kernel.Feature.Flow
import all Kernel.Feature.Data
import all Kernel.Feature.Compensation

/-! # Spike: the unit of a queued firing that resumes a waiting catch

The first unit of a queued signal: it ends an item and an occurrence another unit made, so what it touches is none of its
own, and the law keeps another unit off it by what both use (`Takes`). -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step

/-- `occurrence` waits for `item` alone: no other item is keyed under it or hangs on it, and it runs nothing. -/
structure Waiting (item : OpenItem) (occurrence : Occurrence) (s : State) : Prop where
  stands : s.openItems[item.id]? = some item
  record : s.occurrenceMap[item.id.occurrence]? = some occurrence
  alone : ∀ (key : ItemKey) other, s.openItems[key]? = some other → key.occurrence = item.id.occurrence → key = item.id
  hostless : ∀ (key : ItemKey) other, s.openItems[key]? = some other → other.attachedTo ≠ some item.id.occurrence
  unowning : ∀ (x : ScopeOccurrenceId) (entry : ScopeOccurrence), s.scopeMap[x]? = some entry → entry.occurrence ≠ some item.id.occurrence
  unbodied : s.slots.multiInstanceMap[item.id.occurrence]? = none

/-- A firing of `address` resumes the intermediate catch `item.element`, which leaves on its one unconditional flow. -/
structure PlainFire (ctx : Ctx) (item : OpenItem) (occurrence : Occurrence) (firing : SignalFiring) (header : Header) (payload : EventPayload)
    (subscription : Subscription) (out : FlowId) : Prop where
  found : ctx.program.element? item.element = some (.event header payload)
  role : payload.role = .catch subscription
  after : (Element.event header payload).jobAfter = false
  /-- It keeps no frame, so its firing writes from none (`Ctx.requireFrame`). -/
  unframed : ctx.program.framesElement (.event header payload) = false
  outgoing : payload.outgoing = [out]
  flow : ∃ found, ctx.program.flow? out = some found ∧ found.condition = none
  schedule : ctx.program.options.branchSchedule = .orderInvariant
  order : ctx.program.options.conditionOrder = .afterOutputs
  site : item.site = .wait
  jobless : item.kind.view.job = none
  timerless : item.kind.view.timer = none
  heard : ∃ detail address, item.kind.view.signal = some detail ∧ Feature.Subscriptions.signalDelivered firing.trigger = some address ∧
    address.matches detail.address = true
  empty : firing.payload = none ∧ firing.variables = []
  /-- It is delivered at once, not through a delivery job (`Feature.Subscriptions.scheduledSignal`). -/
  immediate : Feature.Subscriptions.scheduledSignal (.signal firing) = false
  begun : occurrence.begun = true
  element : occurrence.element = item.element
  continues : occurrence.continuation = .flow

/-- The firing's body and the completion it absorbs. -/
def resumed (w : UnitKey) (item : OpenItem) (occurrence : Occurrence) (out : FlowId) (s : State) : State :=
  leftTask occurrence out (({ s with queuedSignals := s.queuedSignals.erase w, issuing := w, issueNext := 0 } : State).closeItem item.id)

/-- The unit. -/
def fireRun (w : UnitKey) (item : OpenItem) (occurrence : Occurrence) (out : FlowId) : State → Except Failure (State × Unit) :=
  andThen (fun s => .ok (resumed w item occurrence out s, ())) fun _ =>
  andThen (fun s => .ok (batchEnded w (.signal "fire") none State.root s, ())) fun _ =>
  fun s => .ok ({ s with reporting := [] }, ())

/-! ## Its completion -/

theorem closeOwnItems_idle {t : State} {id : OccurrenceId} (keyed : KeyedBy t.openItems)
    (none_ : ∀ item ∈ itemList t.openItems, item.id.occurrence ≠ id) : t.closeOwnItems id = t := by
  have own : (itemList t.openItems).filter (·.id.occurrence == id) = [] :=
    List.filter_eq_nil_iff.mpr fun item inside => by simpa using none_ item inside
  rw [closeOwnItems_eq _ _ keyed, own]
  have whole : (t.openItems.filter fun _ item => item.id.occurrence != id) = t.openItems :=
    Std.ExtTreeMap.ext_getElem? fun k => by
      rw [Std.ExtTreeMap.getElem?_filter]
      cases found : t.openItems[k]? with
      | none => rfl
      | some item => simp [Option.filter, none_ item (mem_itemList.mpr ⟨k, found⟩)]
  simp [whole, reachReported_def]

theorem disarm_idle {t : State} {id : OccurrenceId} (none_ : t.attachedItems id = []) : t.disarm id = t := by
  unfold State.disarm
  simp [none_, reachReported_def]

theorem complete_wait {ctx : Ctx} {a : State} (unmarked : Unmarked ctx.program) (silent : Unlistened ctx) {item : OpenItem} {occurrence : Occurrence} {firing : SignalFiring}
    {header : Header} {payload : EventPayload} {subscription : Subscription} {out : FlowId}
    (plain : PlainFire ctx item occurrence firing header payload subscription out) {type_ : String}
    (typed : ctx.program.sourceType? item.element = some type_) (named : occurrence.id = item.id.occurrence)
    (found : a.occurrenceMap[item.id.occurrence]? = some occurrence) (own : a.closeOwnItems item.id.occurrence = a)
    (unhosted : a.disarm item.id.occurrence = a) (owned : (a.withoutRecord item.id.occurrence).ownedBy item.id.occurrence = []) :
    complete Registry.hooks ctx item.id.occurrence .outgoing (.values []) .outward [] a = .ok (leftTask occurrence out a) := by
  have seen : a.occurrence? item.id.occurrence = some occurrence := by simp [State.occurrence?, found, named]
  obtain ⟨flow, flowFound, unconditioned⟩ := plain.flow
  have found' : ctx.program.element? occurrence.element = some (.event header payload) := by rw [plain.element]; exact plain.found
  have landed : ∀ writer, Registry.hooks.writeOutputs ctx occurrence.scope [] writer a = .ok a := fun _ => by
    rw [Laws.Registry.hooks_writeOutputs]; rfl
  have placed : Feature.Compensation.placement ctx occurrence a = none ∨ Feature.Compensation.placement ctx occurrence a = some (none, occurrence.scope) := by
    unfold Feature.Compensation.placement
    simp only [found', Option.bind_some, Laws.IL.envelope?_event, Laws.IL.scope?_event, Option.bind_none,
      Option.isSome_none, Bool.false_eq_true, ite_false, Bool.false_and]
    split
    · exact .inl rfl
    · split
      · exact .inl rfl
      · split
        · exact .inl rfl
        · exact .inr rfl
  have kept : Feature.Compensation.completed ctx occurrence a = .ok a := by
    unfold Feature.Compensation.completed
    rcases placed with none_ | some_
    · rw [none_]
    · rw [some_]
      simp [Feature.Compensation.ownedScope?, found', Laws.IL.scope?_event]
  have left : ∀ t : State, Feature.Flow.outflow ctx occurrence .outgoing t =
      .ok (t.emit [out] occurrence.scope (Feature.Flow.leaveSource occurrence)) := by
    intro t
    have outgoing : (Element.event header payload).outgoing = [out] := by rw [Laws.IL.outgoing_event]; exact plain.outgoing
    have chosen : Feature.Flow.ownFlows ctx (.event header payload) (t.evalContext ctx.program occurrence.scope) = .ok [out] := by
      simp [Feature.Flow.ownFlows, Feature.Flow.inclusiveChoice, Feature.Flow.holding, Feature.Flow.condition, outgoing,
        Laws.IL.envelope?_event, flowFound, unconditioned, bind, Except.bind, pure, Except.pure]
    have order : Feature.Flow.lastFirst (ctx.takeOrder t occurrence.id) 1 = .ok false ∨
        Feature.Flow.lastFirst (ctx.takeOrder t occurrence.id) 1 = .ok true := by
      cases ctx.takeOrder t occurrence.id <;> simp [Feature.Flow.lastFirst]
    unfold Feature.Flow.outflow
    simp only [found', outgoing, List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ite_false, chosen, bind, Except.bind]
    unfold Feature.Flow.leaveBy
    have jobs : Feature.Flow.leavesByJobs ctx occurrence = false := by
      simp [Feature.Flow.leavesByJobs, found', plain.after]
    rcases order with order | order <;>
      simp [order, jobs, Feature.Flow.queued, plain.schedule, bind, Except.bind]
  have removed : a.removeOccurrence ctx.positionLe item.id.occurrence = a.withoutRecord item.id.occurrence := by
    unfold State.removeOccurrence
    simp only [owned, List.mergeSort_nil, List.foldl_nil]
  have uninterrupted : a.interruptedIn item.id.occurrence = false := by
    have none_ : a.ownedBy item.id.occurrence = [] := by simpa [State.ownedBy, withoutRecord_eq] using owned
    simp [State.interruptedIn, State.localScope?, none_]
  have through : listenEnd Registry.hooks ctx occurrence .outgoing a = .ok (a, true) :=
    Laws.Step.listenEnd_through (.inl (silent.listen _ _ _ _))
  unfold complete
  simp only [seen, plain.element, typed, State.startReserved, plain.begun, ite_true, Laws.Step.offerCaught_nil, Laws.Registry.hooks_leave,
    Feature.Subscriptions.leave, own, named, unhosted, bind, Except.bind,
    Laws.Registry.hooks_select, Feature.Flow.select, plain.order, through, resolveOutputs, landed, uninterrupted,
    Laws.Registry.hooks_completed, kept, removed,
    continueAfter, plain.continues, Laws.Registry.hooks_outflow, left, deferred_unmarked unmarked, leftTask, Bool.false_eq_true, ite_false,
    Bool.not_true]

/-! ## The unit is its stages -/

theorem unitRun_fire {ctx : Ctx} {s : State} (at_ : Resting ctx.program s) (unmarked : Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx)
    (silent : Unlistened ctx) {w : UnitKey} (unseeded : w ≠ .ofRoot .seed) (fresh : s.transitions.contains w = false) (absorbs : Absorbs ctx w) {item : OpenItem}
    {occurrence : Occurrence} {firing : SignalFiring} {header : Header} {payload : EventPayload} {subscription : Subscription} {out : FlowId}
    (plain : PlainFire ctx item occurrence firing header payload subscription out) {type_ : String}
    (typed : ctx.program.sourceType? item.element = some type_) (waiting : Waiting item occurrence s) (batch : UnitKey) :
    lift (unitRun Registry.hooks ctx (.signal w (.fire item.id (.signal firing)) batch)) s =
      (fireRun w item occurrence out s).mapError (located none w s) := by
  have run := at_.running
  simp only [runningOf, Prod.mk.injEq] at run
  obtain ⟨_, _, _, signals, intents, unwritten, draft⟩ := run
  have formed := at_.formed
  have named : occurrence.id = item.id.occurrence := formed.distinct.occurrencesKeyed _ _ waiting.record
  obtain ⟨detail, address, waits, delivered, hears⟩ := plain.heard
  have hostless : item.attachedTo = none := by simp [OpenItem.attachedTo, plain.site, ItemSite.host?, ItemSite.siteView]
  generalize entered : ({ s with queuedSignals := s.queuedSignals.erase w, issuing := w, issueNext := 0 } : State) = e
  have parts : e.openItems = s.openItems ∧ e.occurrenceMap = s.occurrenceMap ∧ e.attached = s.attached ∧ e.owners = s.owners ∧ e.scopeMap = s.scopeMap ∧
      e.slots = s.slots ∧ e.batchSignals = [] ∧ e.issuing = w ∧ e.writes = [] ∧ e.draft = {} := by
    subst entered; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, signals, rfl, unwritten, draft⟩
  obtain ⟨items, records, attached, owners, scopes, slots, unbatched, issuing, writes, drafted⟩ := parts
  have closed : (e.closeItem item.id).openItems = s.openItems.erase item.id ∧ (e.closeItem item.id).occurrenceMap = s.occurrenceMap ∧
      (e.closeItem item.id).attached = s.attached ∧ (e.closeItem item.id).owners = s.owners ∧ (e.closeItem item.id).scopeMap = s.scopeMap ∧
      (e.closeItem item.id).slots = s.slots ∧ (e.closeItem item.id).batchSignals = [] ∧ (e.closeItem item.id).issuing = w ∧
      (e.closeItem item.id).writes = [] ∧ (e.closeItem item.id).draft = {} := by
    rw [closeItem_eq]
    simp [items, records, attached, owners, scopes, slots, unbatched, issuing, writes, drafted, waiting.stands, hostless, itemsDrop]
  generalize shut : e.closeItem item.id = a at closed
  obtain ⟨items', records', attached', owners', scopes', slots', unbatched', issuing', writes', drafted'⟩ := closed
  have keyed : KeyedBy a.openItems := fun k i found => by
    rw [items', Std.ExtTreeMap.getElem?_erase] at found
    split at found
    · cases found
    · exact formed.distinct.items _ _ found
  have own : a.closeOwnItems item.id.occurrence = a := closeOwnItems_idle keyed fun other inside same => by
    obtain ⟨k, found⟩ := mem_itemList.mp inside
    have key_ := keyed _ _ found
    rw [items', Std.ExtTreeMap.getElem?_erase] at found
    split at found
    · cases found
    · rename_i apart
      exact apart (by rw [waiting.alone _ _ found (by rw [← key_]; exact same)]; exact Std.ReflCmp.compare_self)
  have unhosted : a.disarm item.id.occurrence = a := disarm_idle (by
    have whole : s.attachedItems item.id.occurrence = [] := by
      rw [attachedItems_eq formed.attached]
      exact List.filter_eq_nil_iff.mpr fun other inside => by
        obtain ⟨k, found⟩ := mem_itemList.mp inside
        simpa using waiting.hostless _ _ found
    rw [attachedItems_def] at whole ⊢
    unfold itemsIn at whole ⊢
    rw [attached']
    refine List.eq_nil_iff_forall_not_mem.mpr fun other inside => ?_
    obtain ⟨k, member, hit⟩ := List.mem_filterMap.mp inside
    rw [items', Std.ExtTreeMap.getElem?_erase] at hit
    split at hit
    · cases hit
    · have listed : other ∈ (s.attached.getD item.id.occurrence ∅).keys.filterMap
          fun key => (s.openItems[key]?).filter (·.attachedTo == some item.id.occurrence) := List.mem_filterMap.mpr ⟨k, member, hit⟩
      rw [whole] at listed
      cases listed)
  have unowned : (a.withoutRecord item.id.occurrence).ownedBy item.id.occurrence = [] := by
    have whole : s.ownedBy item.id.occurrence = [] := by
      rw [ownedBy_eq formed.owners, List.filter_eq_nil_iff]
      intro entry member owned
      rw [scopes_eq] at member
      obtain ⟨k, found⟩ := mem_scopeList.mp member
      exact waiting.unowning _ _ found (by simpa using owned)
    rw [← whole, withoutRecord_eq]
    simp [State.ownedBy, owners', scopes']
  have body : dispatchSignal Registry.hooks ctx (.fire item.id (.signal firing)) e = .ok (a.signal (.complete item.id.occurrence .outgoing (.values []) .outward)) := by
    unfold dispatchSignal
    rw [Laws.Step.perform_run (by simp [stale, signalWork]) (by simp [gone, signalWork])]
    have held : e.openItems[item.id]? = some item := by rw [items]; exact waiting.stands
    have event : ((ctx.program.element? item.element).bind (·.activity?)) = none := by rw [plain.found]; simp [Laws.IL.activity?_event]
    have catches : ((ctx.program.element? item.element).bind (·.event?) |>.bind fun (_, event) => event.catch?) = some subscription := by
      simp [plain.found, Laws.IL.event?_event, EventPayload.catch?, plain.role]
    simp only [signalWork, held, fireItem, plain.jobless, event, Laws.Registry.hooks_trigger, Feature.Subscriptions.trigger,
      Feature.Subscriptions.retriesExhausted, plain.timerless, plain.site, catches, Option.isSome_none, Bool.false_eq_true, ite_false, Option.any_none, Bool.or_self]
    have admitted : Feature.Subscriptions.admitFiring Registry.subscriptionsHooks ctx subscription item (.signal firing) e = .ok (e, []) := by
      unfold Feature.Subscriptions.admitFiring Feature.Subscriptions.signalVariables
      simp only [waits, delivered, hears, plain.empty.1, plain.empty.2, Bool.not_true, Bool.false_eq_true, ite_false, Option.isSome_none]
      cases ctx.program.options.signalPayload <;> simp [admitValues, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    have targets : Feature.Subscriptions.catchTargets ctx none item (.signal firing) e = .ok e := by
      simp [Feature.Subscriptions.catchTargets, Feature.Subscriptions.firedTargets, Ctx.frameWrite]
    have framed : ∀ t : State, ctx.requireFrame t item.element item.id.occurrence = .ok () := fun t => by
      simp [Ctx.requireFrame, plain.found, plain.unframed]
    simp only [Feature.Subscriptions.fireCatch, plain.immediate, admitted, targets, framed, bind, Except.bind, shut, List.filter_nil,
      Bool.false_eq_true, ite_false, pure, Except.pure, Except.mapError]
  have absorbed : absorb Registry.hooks ctx 0 (a.signal (.complete item.id.occurrence .outgoing (.values []) .outward)) = .ok (leftTask occurrence out a) := by
    have back : ({ a.signal (.complete item.id.occurrence .outgoing (.values []) .outward) with batchSignals := [] } : State) = a := by rw [signal_eq, ← unbatched']
    have none_ : a.slots.multiInstanceMap[item.id.occurrence]? = none := by rw [slots']; exact waiting.unbodied
    have quiet : offerFiring ctx (a.signal (.complete item.id.occurrence .outgoing (.values []) .outward)) = false := absorbs _ (by rw [signal_eq]; exact issuing')
    have seen : a.occurrence? item.id.occurrence = some occurrence := by simp [State.occurrence?, records', waiting.record, named]
    unfold absorb
    rw [signal_eq] at back quiet ⊢
    simp only [unbatched', List.nil_append, List.drop_zero, signalWork, finishOf?, plain.schedule, none_, Option.map_none,
      Option.isNone_none, Bool.true_and, List.take_zero] at back quiet ⊢
    simp only [quiet, Bool.not_false, ite_true]
    rw [back, Laws.Step.perform_run (by simp [stale]) (by simp [gone, seen])]
    have done := complete_wait unmarked silent plain typed named (by rw [records']; exact waiting.record) own unhosted unowned
    dsimp only
    rw [done]
    rfl
  have seed : (w == UnitKey.ofRoot .seed) = false := by simpa using unseeded
  have empty : s.batchSignals.length = 0 := by simp [signals]
  unfold lift unitRun runEnabled microStep fireRun resumed
  simp only [fresh, seed, Bool.or_self, Bool.false_eq_true, ite_false, bind, Except.bind, pure, Except.pure, deferred_unmarked unmarked, empty, andThen,
    located]
  rw [entered, body]
  dsimp only
  rw [absorbed]
  dsimp only
  rw [conclude_batched unoffered silent (by simp [leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, writes'])
    (by simp [leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, drafted'])
    (by rw [show (leftTask occurrence out a).batchSignals = [] by simp [leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, unbatched']]; exact fun _ h => nomatch h)
    (by rw [show (leftTask occurrence out a).batchSignals = [] by simp [leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, unbatched']]; rfl), shut]
  rfl

/-! ## It is local -/

/-- What the unit reads: its own cells, what the waiting occurrence holds, and what names the place it waits at. -/
inductive FireReads (w : UnitKey) (item : OpenItem) (occurrence : Occurrence) (s : State) : Cell → Prop where
  | own {c} : Owns w c → FireReads w item occurrence s c
  | held {c} : Held s item occurrence c → FireReads w item occurrence s c
  | placed {c} : Placed s occurrence.scope c → FireReads w item occurrence s c

/-- What it writes: its own cells, what the waiting occurrence holds, and the scans its item leaves. -/
inductive FireWrites (w : UnitKey) (item : OpenItem) (occurrence : Occurrence) (s : State) : Cell → Prop where
  | own {c} : Owns w c → FireWrites w item occurrence s c
  | held {c} : Held s item occurrence c → ¬ c.Scan → FireWrites w item occurrence s c
  | closed {p} : p item = true → FireWrites w item occurrence s (.itemsWhere p)

theorem fire_covers {w : UnitKey} {item : OpenItem} {occurrence : Occurrence} {s : State} (c : Cell) (writes : FireWrites w item occurrence s c)
    (keyed : ¬ c.Scan) : FireReads w item occurrence s c := by
  cases writes with
  | own owned => exact .own owned
  | held held _ => exact .held held
  | closed => exact absurd trivial keyed

/-- An occurrence waits for an item in every state that holds the same of it. -/
theorem Waiting.kept {program : Program} {item : OpenItem} {occurrence : Occurrence} {s s' : State} (waiting : Waiting item occurrence s)
    (formed : WellFormed program s) (formed' : WellFormed program s') (agree : ∀ c, Held s item occurrence c → c.Agree s s') : Waiting item occurrence s' := by
  have items := agree _ .items
  have attached := agree _ .attached
  have owners := agree _ .owners
  simp only [Cell.Agree] at items attached owners
  refine ⟨Eq.trans (agree _ .item) waiting.stands, Eq.trans (agree _ .record) waiting.record, fun k other found same => ?_, fun k other found hosts => ?_,
    fun x entry found owned => ?_, Eq.trans (agree _ .body) waiting.unbodied⟩
  · have named := formed'.distinct.items _ _ found
    have inside : (s'.openItems.filter fun _ other => other.id.occurrence == item.id.occurrence)[k]? = some other := by
      rw [Std.ExtTreeMap.getElem?_filter, found]
      simp [Option.filter, named, same]
    rw [items, Std.ExtTreeMap.getElem?_filter] at inside
    cases held : s.openItems[k]? with
    | none => rw [held] at inside; cases inside
    | some one => exact waiting.alone k one held same
  · have member := (formed'.attached.members item.id.occurrence k).mpr (by simp [namedIn, found, hosts])
    rw [Std.ExtTreeMap.getD_eq_getD_getElem?, attached, ← Std.ExtTreeMap.getD_eq_getD_getElem?] at member
    have back := (formed.attached.members item.id.occurrence k).mp member
    unfold namedIn at back
    cases held : s.openItems[k]? with
    | none => rw [held] at back; cases back
    | some one => rw [held] at back; exact waiting.hostless k one held (by simpa using back)
  · have member := (formed'.owners.members item.id.occurrence x).mpr (by simp [ownerIn, found, owned])
    rw [Std.ExtTreeMap.getD_eq_getD_getElem?, owners, ← Std.ExtTreeMap.getD_eq_getD_getElem?] at member
    have back := (formed.owners.members item.id.occurrence x).mp member
    unfold ownerIn at back
    cases held : s.scopeMap[x]? with
    | none => rw [held] at back; cases back
    | some one => rw [held] at back; exact waiting.unowning x one held (by simpa using back)

theorem scan_erase {m m' : OpenItems} (k : ItemKey) (p : OpenItem → Bool) (same : (m'.filter fun _ i => p i) = m.filter fun _ i => p i) :
    ((m'.erase k).filter fun _ i => p i) = (m.erase k).filter fun _ i => p i := by
  refine Std.ExtTreeMap.ext_getElem? fun x => ?_
  have at_ : (m'.filter fun _ i => p i)[x]? = (m.filter fun _ i => p i)[x]? := by rw [same]
  simp only [Std.ExtTreeMap.getElem?_filter, Std.ExtTreeMap.getElem?_erase] at at_ ⊢
  by_cases hit : compare k x = .eq
  · simp [hit]
  · simpa [hit] using at_

theorem scan_unmet {m : OpenItems} {item : OpenItem} (stands : m[item.id]? = some item) (p : OpenItem → Bool) (no : p item = false) :
    ((m.erase item.id).filter fun _ i => p i) = m.filter fun _ i => p i := by
  refine Std.ExtTreeMap.ext_getElem? fun x => ?_
  simp only [Std.ExtTreeMap.getElem?_filter, Std.ExtTreeMap.getElem?_erase]
  by_cases hit : compare item.id x = .eq
  · have := Std.LawfulEqCmp.eq_of_compare hit
    subst this
    simp [stands, Option.filter, no]
  · simp [hit]

theorem resumed_shape {program : Program} {w : UnitKey} {item : OpenItem} {occurrence : Occurrence} {out : FlowId} {t : State}
    (formed : WellFormed program t) (waiting : Waiting item occurrence t) (site : item.site = .wait) : resumed w item occurrence out t = { t with
      queuedSignals := t.queuedSignals.erase w, issuing := w, issueNext := 0, openItems := t.openItems.erase item.id
      occurrenceMap := t.occurrenceMap.erase item.id.occurrence
      refs := t.refs.erase (key t occurrence)
      itemOrdinals := t.itemOrdinals.erase item.id.occurrence
      endRaised := t.endRaised.erase item.id.occurrence
      batchTokens := t.batchTokens ++ [.flow out occurrence.scope (Feature.Flow.leaveSource occurrence)]
      elements := (resumed w item occurrence out t).elements
      idled := idleReport (idleReport t.idled w item.busy) w occurrence.busy
      busyCount := (resumed w item occurrence out t).busyCount, reachIn := (resumed w item occurrence out t).reachIn
      reporting := (resumed w item occurrence out t).reporting
      draft := { t.draft with ended := t.draft.ended ++ [(key t occurrence, .completed)] } } := by
  have named : occurrence.id = item.id.occurrence := formed.distinct.occurrencesKeyed _ _ waiting.record
  have hostless : item.attachedTo = none := by simp [OpenItem.attachedTo, site, ItemSite.host?, ItemSite.siteView]
  have keys : key (({ t with queuedSignals := t.queuedSignals.erase w, issuing := w, issueNext := 0 } : State).closeItem item.id) occurrence = key t occurrence :=
    key_congr (by rw [closeItem_eq]; apply instanceOf_congr <;> rfl)
  simp only [resumed, leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, keyOf_eq, keys, named]
  simp only [closeItem_eq, State.refsErase, waiting.stands, waiting.record, hostless, itemsDrop, Option.bind_some, Option.toList_some, keyOf_eq,
    List.flatMap_singleton, List.map_cons, List.map_nil]
  congr 1
  exact congrArg (t.refs.erase ·) (key_congr (by apply instanceOf_congr <;> rfl))

theorem resumed_local {program : Program} {w : UnitKey} {item : OpenItem} {occurrence : Occurrence} {out : FlowId} {s : State}
    (at_ : Resting program s) (waiting : Waiting item occurrence s) (site : item.site = .wait) :
    LocalAt (Resting program) (fun s => .ok (resumed w item occurrence out s, ())) ⟨FireReads w item occurrence s, FireWrites w item occurrence s⟩ s := by
  refine LocalAt.step (w := fun s => (resumed w item occurrence out s, ())) fire_covers fun s' at' agree => ⟨rfl, fun c => ?_⟩
  have waiting' := waiting.kept at_.formed at'.formed fun c held => agree c (.held held)
  have run := agree _ (.own .running)
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have report := agree _ (.own .idled)
  simp only [Cell.Agree] at report
  have place := instanceOf_seen (base := occurrence.scope) (fun c seen => by cases seen with | scope at_ => exact agree _ (.placed (.scope at_)))
    (agree _ (.placed .instanceId))
  have keys : key s' occurrence = key s occurrence := by simp only [key, place]
  dsimp only
  rw [resumed_shape at_.formed waiting site, resumed_shape at'.formed waiting' site, keys]
  cases c
  case running => exact .inl ⟨.own .running, fun _ => by simp [Cell.Agree, runningOf, r3, r4, r5, r6, r7]⟩
  case record id =>
    by_cases same : item.id.occurrence = id
    · subst same; exact .inl ⟨.held .record (fun h => h), fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case endRaised id =>
    by_cases same : item.id.occurrence = id
    · subst same; exact .inl ⟨.held .endRaised (fun h => h), fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case itemOrdinal id =>
    by_cases same : item.id.occurrence = id
    · subst same; exact .inl ⟨.held .itemOrdinal (fun h => h), fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case ref ref =>
    by_cases same : key s occurrence = ref
    · subst same; exact .inl ⟨.held .ref (fun h => h), fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case item k =>
    by_cases same : item.id = k
    · subst same; exact .inl ⟨.held .item (fun h => h), fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case signal k =>
    by_cases same : w = k
    · subst same; exact .inl ⟨.own .taking, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case itemsWhere p =>
    cases hit : p item with
    | true => exact .inl ⟨.closed hit, fun same => scan_erase _ p (same trivial)⟩
    | false => exact .inr ⟨scan_unmet waiting.stands p hit, scan_unmet waiting'.stands p hit⟩
  case idled unit =>
    by_cases same : w = unit
    · subst same; exact .inl ⟨.own .idled, fun _ => idleReport_congr _ (idleReport_congr _ report)⟩
    · exact .inr ⟨(idleReport_other _ _ same).trans (idleReport_other _ _ same), (idleReport_other _ _ same).trans (idleReport_other _ _ same)⟩
  all_goals exact .inr ⟨by simp [Cell.Agree], by simp [Cell.Agree]⟩

theorem resumed_issuing {w : UnitKey} {item : OpenItem} {occurrence : Occurrence} {out : FlowId} (s : State) :
    (resumed w item occurrence out s).issuing = w := by
  simp [resumed, leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, closeItem_eq]

/-- **The unit of a firing that resumes a waiting catch is local**, at what it owns and what the waiting occurrence holds. -/
theorem fire_local {ctx : Ctx} (unmarked : Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx) {w : UnitKey}
    (unseeded : w ≠ .ofRoot .seed)
    (absorbs : Absorbs ctx w) {item : OpenItem} {occurrence : Occurrence} {firing : SignalFiring} {header : Header} {payload : EventPayload}
    {subscription : Subscription} {out : FlowId} (plain : PlainFire ctx item occurrence firing header payload subscription out) {type_ : String}
    (typed : ctx.program.sourceType? item.element = some type_) {s : State} (at_ : Resting ctx.program s) (fresh : s.transitions.contains w = false)
    (waiting : Waiting item occurrence s) (batch : UnitKey) :
    LocalAt (Resting ctx.program) (lift (unitRun Registry.hooks ctx (.signal w (.fire item.id (.signal firing)) batch)))
      ⟨FireReads w item occurrence s, FireWrites w item occurrence s⟩ s := by
  refine LocalAt.located (f := fireRun w item occurrence out) ?_ at_ fun s' at' agree => ?_
  · refine LocalAt.next (Then := fun s => s.issuing = w) fire_covers (resumed_local at_ waiting plain.site) at_ (fun t _ ran => ?_)
      fun s' t _ _ _ ran => ok_state ran ▸ resumed_issuing s'
    have entered : t.issuing = w := ok_state ran ▸ resumed_issuing s
    exact LocalAt.next (Then := fun _ => True) fire_covers
      ((batchEnded_at (Holds := fun s => s.issuing = w) entered entered).widen (fun c owned => .own owned) (fun c owned => .own owned)
        fun c written keyed => .inr (fire_covers c written keyed)) entered
      (fun _ _ _ => reported_local.widen (fun _ h => h.elim) (fun _ h => h.elim) fun c written keyed => .inr (fire_covers c written keyed))
      fun _ _ _ _ _ _ => trivial
  · have ran := agree _ (.own .transition)
    simp only [Cell.Agree] at ran
    exact ⟨_, unitRun_fire at' unmarked unoffered silent unseeded
      (by rw [← fresh, Std.ExtTreeMap.contains_eq_isSome_getElem?, Std.ExtTreeMap.contains_eq_isSome_getElem?, ran]) absorbs plain typed
      (waiting.kept at_.formed at'.formed fun c held => agree c (.held held)) batch⟩

/-! ## What its effect tells -/

/-- The unit takes the subscription it fires and works at the catch that waits. -/
def fireEffect (program : Program) (item : OpenItem) (occurrence : Occurrence) : Bridge.Effect where
  opens _ := False
  uses used := ∃ id, HangsOn program item id ∧ used = { thing := .subscriptions id, takes := true }
  ends _ := False
  reads _ := False
  writes _ := False
  removes _ := False
  places place := place = ⟨occurrence.scope, item.element⟩

theorem Waiting.lies {program : Program} {item : OpenItem} {occurrence : Occurrence} {s : State} (waiting : Waiting item occurrence s)
    (formed : WellFormed program s) : occurrence.scope = item.id.occurrence.scope ∧ occurrence.scope ∈ s.scopeMap := by
  have named : occurrence.id = item.id.occurrence := formed.distinct.occurrencesKeyed _ _ waiting.record
  have inside : occurrence ∈ s.occurrences := by rw [occurrences_eq]; exact mem_occurrenceList.mpr ⟨_, waiting.record⟩
  exact ⟨by rw [← named, formed.owned.occurrenceKeys _ inside], scopeMap_of_ids formed.distinct (formed.owned.occurrenceScopes _ inside)⟩

theorem fire_told {program : Program} {w : UnitKey} {item : OpenItem} {occurrence : Occurrence} {s : State} (formed : WellFormed program s)
    (waiting : Waiting item occurrence s) (addressed : Addressed program item) (site : item.site = .wait) :
    Told program w s (fireEffect program item occurrence) ⟨FireReads w item occurrence s, FireWrites w item occurrence s⟩ := by
  obtain ⟨lies, inside⟩ := waiting.lies formed
  have takes : Takes program s (fireEffect program item occurrence) item occurrence :=
    { stands := waiting.stands, record := waiting.record, addressed, hangs := ⟨_, .wait site, _, .wait site, rfl⟩, alone := waiting.alone,
      unowning := waiting.unowning, placed := ⟨_, rfl, lies⟩ }
  refine ⟨fun c writes => ?_, fun c reads => ?_⟩
  · cases writes with
    | own owned => exact .own owned
    | held held keyed => exact .taken takes keyed held
    | closed hit => exact .closed takes hit
  · cases reads with
    | own owned => exact .own owned
    | held held => exact .held takes held
    | placed placed => exact .placed (place := ⟨occurrence.scope, item.element⟩) rfl inside placed

/-- **The unit stays within the account of any unit of work that runs an element whose Signal the catch hears.** -/
theorem fire_sound {program : Program} {unit : Laws.Flow.WorkUnit} {thrower caught : Element} {item : OpenItem} {occurrence : Occurrence}
    (acts : Laws.Flow.Acts program unit thrower) (hears : Laws.Flow.SignalCaught program thrower (.completes caught)) (site : item.site = .wait)
    (named : caught.header.id = item.element) {bounded : Laws.Flow.Region → (Bridge.Place → Prop) → Prop} :
    Bridge.Sound program bounded (unit.account program) (fireEffect program item occurrence) where
  reads _ read := read.elim
  writes _ written := written.elim
  opens _ opened := opened.elim
  uses used uses := by
    obtain ⟨id, hangs, rfl⟩ := uses
    obtain rfl := hangs.unique (.wait site)
    exact ⟨_, .signals (takes := true) acts hears (.inl named.symm) (by simp [Laws.Flow.TakesSubscription]), rfl, rfl, fun h => h⟩
  ends _ ended := ended.elim
  withdraws _ removes := removes.elim

/-! ## What it leaves -/

theorem closeItem_compact {s : State} (at_ : Compact s) (id : ItemKey) : Compact (s.closeItem id) := by
  rw [closeItem_eq]; compacts at_

theorem fireRun_indexes {program : Program} {w : UnitKey} {item : OpenItem} {occurrence : Occurrence} {out : FlowId} {s t : State}
    (at_ : Resting program s) (ran : fireRun w item occurrence out s = .ok (t, ())) :
    Compact t ∧ VarsBound t ∧ runningOf t = (.ofRoot .seed, 0, [], [], [], [], {}) := by
  obtain ⟨a, _, leaves, ran⟩ := andThen_split ran
  obtain ⟨b, _, ended, last⟩ := andThen_split ran
  have leaves := ok_state leaves
  have ended := ok_state ended
  have last := ok_state last
  dsimp only at leaves ended last
  have compactA : Compact a := by
    subst leaves
    have entered : Compact ({ s with queuedSignals := s.queuedSignals.erase w, issuing := w, issueNext := 0 } : State) :=
      at_.compact.congr rfl rfl rfl rfl rfl
    exact recordEnd_compact (emit_compact (withoutRecord_compact (closeItem_compact entered _) _) _ _ _) _ _
  have boundA : VarsBound a := by
    subst leaves
    exact at_.bound.frame (by simp [resumed, leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, closeItem_eq])
      (by simp [resumed, leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, closeItem_eq])
  subst ended last
  exact ⟨((queueBatch_compact (journalDraft_compact compactA w (.signal "fire") none State.root) w fun _ => none).congr rfl rfl rfl rfl rfl :
      Compact (batchEnded w (.signal "fire") none State.root a)).congr rfl rfl rfl rfl rfl,
    (boundA.frame (by simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq]) (by simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq]) :
      VarsBound (batchEnded w (.signal "fire") none State.root a)).frame rfl rfl,
    by simp [runningOf, batchEnded, queueBatch_grouped_eq, journalDraft_eq]⟩

/-- The registered contracts: a queued signal's unit keeps the state's invariant. -/
theorem signalRun_formed {ctx : Ctx} {s t : State} (formed : WellFormed ctx.program s) (between : Between s) {unit : UnitKey} {next : Signal}
    {batch : UnitKey} (queued : s.queuedSignals[unit]? = some next) (ran : unitRun Registry.hooks ctx (.signal unit next batch) s = .ok t) :
    (WellFormed ctx.program t ∧ Between t ∧ t.reporting = []) ∧ s.transitions.contains unit = false ∧ unit ≠ .ofRoot .seed := by
  unfold unitRun runEnabled at ran
  dsimp only at ran
  cases moved : microStep Registry.hooks ctx unit (.signal (signalName next)) none State.root (dispatchSignal Registry.hooks ctx next)
      { s with queuedSignals := s.queuedSignals.erase unit } with
  | error e => rw [moved] at ran; cases ran
  | ok a =>
    rw [moved] at ran
    cases ran
    have contract := Proofs.Step.registered_contract Proofs.Step.registeredOps_wellFormed Proofs.State.stateFacts
    have step : FireStep .free Registry.hooks ctx unit s a := .signal queued moved
    obtain ⟨kept, beside⟩ := fireStep_carries contract Proofs.Step.phases.toClosurePhases Proofs.State.stateFacts
      (complete_keeps contract Proofs.Step.bodyPhases Proofs.Step.pipelinePhases Proofs.State.stateFacts) Proofs.Step.registered_framing
      (fun _ _ held => held) formed between step
    exact ⟨⟨Proofs.Step.phases.unreport _ _ kept, ⟨beside.untabled, beside.seed, beside.seeded⟩, rfl⟩, fireStep_fresh step⟩

/-- What the firing's unit owes. -/
theorem fire_owed {ctx : Ctx} (unmarked : Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx) {w batch : UnitKey} (absorbs : Absorbs ctx w)
    {item : OpenItem} {occurrence : Occurrence} {firing : SignalFiring} {header : Header} {payload : EventPayload} {subscription : Subscription}
    {out : FlowId} (plain : PlainFire ctx item occurrence firing header payload subscription out) {type_ : String}
    (typed : ctx.program.sourceType? item.element = some type_) (addressed : Addressed ctx.program item) {s : State} (at_ : Settled ctx.program s)
    (fresh : s.transitions.contains w = false ∧ w ≠ .ofRoot .seed) (waiting : Waiting item occurrence s)
    (queued : s.queuedSignals[w]? = some (.fire item.id (.signal firing))) :
    Owed Registry.hooks ctx (.signal w (.fire item.id (.signal firing)) batch) w s (fireEffect ctx.program item occurrence) False where
  told := ⟨_, (fire_local unmarked unoffered silent fresh.2 absorbs plain typed at_.toResting fresh.1 waiting batch).weaken fun _ keeping => keeping.1,
    fire_told at_.formed waiting addressed plain.site, .own .taking, False.elim, fun {s' t} at' stands agree ran => by
      obtain ⟨⟨formed, between, quiet⟩, fresh', _⟩ := signalRun_formed at'.formed at'.between stands ran
      have staged := unitRun_fire at'.toResting unmarked unoffered silent fresh.2 fresh' absorbs plain typed
        (waiting.kept at_.formed at'.formed fun c held => agree c (.held held)) batch
      obtain ⟨compact, bound, running⟩ := fireRun_indexes at'.toResting (mapError_ok' (staged ▸ lift_ok.mpr ran))
      exact { formed, compact, quiet, running, bound, between }⟩
  fresh ran := (signalRun_formed at_.formed at_.between queued ran).2
  confined := False.elim

end Kernel.Proofs.Concurrency.Equal
