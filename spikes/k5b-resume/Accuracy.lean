module

public import Kernel.Laws.Subscriptions
public import Kernel.Laws.Step.Order
public import Kernel.Laws.Step.Ran
public import Kernel.Laws.State.Chain
public import Kernel.Laws.State.Tree
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.Laws.Subscriptions
import all Kernel.State
import all Kernel.State.Wait
import all Kernel.State.Items
import all Kernel.State.Tree
import all Kernel.State.Removal
import all Kernel.Hooks

/-! Trial T2: an offer to accurate Conditional items changes nothing, so two units that both offer an item commute
whatever the other one's write does to it; and where a stale item can meet two enabled units at all. -/

@[expose] public section
namespace K5bAccuracy
open Kernel Kernel.Laws.State
open Kernel.Feature.Subscriptions
open Kernel.Step (enabledUnits Enabled batchOf)

variable {ctx : Ctx} {s t : State}

/-- `t` is `s` but for the join-reach index and its reports, which no evaluation reads. -/
def Same (s t : State) : Prop := ∃ reachIn reporting, t = { s with reachIn, reporting }

theorem Same.refl (s : State) : Same s s := ⟨_, _, rfl⟩
theorem Same.trans {u : State} (one : Same s t) (two : Same t u) : Same s u := by
  obtain ⟨_, _, rfl⟩ := one; obtain ⟨r, p, rfl⟩ := two; exact ⟨r, p, rfl⟩

/-- **Accurate**: the item records the value its predicate reads now. -/
def Accurate (ctx : Ctx) (s : State) (item : OpenItem) (trigger : ConditionTrigger) : Prop :=
  ∃ detail value, item.kind = .conditional detail ∧ detail.lastValue = some value ∧
    predicateHolds ctx s (homeScope s item) trigger.condition = .ok value

theorem Accurate.same {item : OpenItem} {trigger : ConditionTrigger} (accurate : Accurate ctx s item trigger)
    (same : Same s t) : Accurate ctx t item trigger := by
  obtain ⟨r, p, rfl⟩ := same
  obtain ⟨detail, value, kind, last, reads⟩ := accurate
  refine ⟨detail, value, kind, last, ?_⟩
  rw [← reads]
  unfold predicateHolds State.evalContext
  rw [show homeScope { s with reachIn := r, reporting := p } item = homeScope s item from rfl]
  rw [visible_congr (s := s) (t := { s with reachIn := r, reporting := p }) rfl rfl]

/-- Rekinding a stored item to the kind it has changes no item. -/
theorem rekind_same {item : OpenItem} (stored : s.openItems[item.id]? = some item) :
    Same s (s.rekindItem item.id item.kind) := by
  rw [rekindItem_eq]
  have items : (s.openItems.modify item.id fun old => { old with kind := item.kind }) = s.openItems := by
    refine Std.ExtTreeMap.ext_getElem? fun k => ?_
    rw [Std.ExtTreeMap.getElem?_modify]
    split
    · rename_i same
      obtain rfl := Std.LawfulEqCmp.eq_of_compare same
      rw [stored]; rfl
    · rfl
  rw [items]; exact ⟨_, _, rfl⟩

/-- **Evaluating an accurate item neither fires it nor changes the state.** -/
theorem evaluate_accurate (edge : ctx.program.options.conditionalRetrigger = .edge) {item : OpenItem}
    {trigger : ConditionTrigger} (stored : s.openItems[item.id]? = some item) (accurate : Accurate ctx s item trigger) :
    ∃ after, evaluateItem ctx item trigger s = .ok (after, false) ∧ Same s after := by
  obtain ⟨detail, value, kind, last, reads⟩ := accurate
  have same : (OpenKind.conditional { detail with lastValue := some value }) = item.kind := by
    rw [kind]; cases detail; cases last; rfl
  refine ⟨s.rekindItem item.id (.conditional { detail with lastValue := some value }), ?_, same ▸ rekind_same stored⟩
  unfold evaluateItem
  simp only [kind, OpenKind.view, reads, edge, bind, Except.bind, last]
  cases value <;> rfl

/-- Nothing fired, nothing earlier: no contest, no firing, no dropped fact. -/
theorem contests_none : resolveContests ctx s [] [] = .ok ([], []) := by
  unfold resolveContests; rfl

/-- Evaluating accurate stored items one after the other fires none and changes nothing. -/
theorem evaluate_all (edge : ctx.program.options.conditionalRetrigger = .edge) :
    ∀ (pairs : List (OpenItem × ConditionTrigger)) (cur : State), Same s cur →
      (∀ pair ∈ pairs, s.openItems[pair.1.id]? = some pair.1 ∧ Accurate ctx s pair.1 pair.2) →
      ∃ after, pairs.foldlM (fun (state, fired) (item, trigger) => do
        let (state, fires) ← evaluateItem ctx item trigger state
        pure (state, if fires then fired ++ [item] else fired)) (cur, ([] : List OpenItem)) =
          (.ok (after, []) : Except Failure (State × List OpenItem)) ∧ Same s after
  | [], cur, same, _ => ⟨cur, rfl, same⟩
  | (item, trigger) :: rest, cur, same, each => by
    obtain ⟨stored, accurate⟩ := each _ (List.mem_cons_self ..)
    have stored' : cur.openItems[item.id]? = some item := by obtain ⟨_, _, rfl⟩ := same; exact stored
    obtain ⟨after, ran, moved⟩ := evaluate_accurate edge stored' (accurate.same same)
    obtain ⟨last, rest_, kept⟩ := evaluate_all edge rest after (same.trans moved) fun pair inside =>
      each pair (List.mem_cons_of_mem _ inside)
    refine ⟨last, ?_, kept⟩
    rw [List.foldlM_cons]
    simp only [ran, bind, Except.bind, pure, Except.pure] at rest_ ⊢
    exact rest_

/-- Which items a write is offered to reads neither the reach index nor its reports. -/
theorem candidates_same (same : Same s t) (write : WriteEvent) : writeCandidates ctx t write = writeCandidates ctx s write := by
  obtain ⟨r, p, rfl⟩ := same
  have climbs : ∀ fuel owner scope, State.climbsTo { s with reachIn := r, reporting := p } owner fuel scope =
      s.climbsTo owner fuel scope := fun fuel owner => by
    induction fuel with
    | zero => intro scope; rfl
    | succ fuel ih => intro scope; simp only [State.climbsTo, ih]; rfl
  have offers : offer ctx { s with reachIn := r, reporting := p } write = offer ctx s write := by
    funext item
    unfold offer State.inSubtree
    simp only [climbs]
    rfl
  unfold writeCandidates
  rw [offers]
  rfl

/-- **An offer of writes to accurate items changes nothing**, at the kernel's own `offerBeside`. -/
theorem offer_accurate (edge : ctx.program.options.conditionalRetrigger = .edge) (skip : OpenItem → Bool)
    (writes : List WriteEvent)
    (accurate : ∀ write ∈ writes, ∀ pair ∈ writeCandidates ctx s write, skip pair.1 = false →
      s.openItems[pair.1.id]? = some pair.1 ∧ Accurate ctx s pair.1 pair.2) :
    ∃ after, offerBeside skip ctx writes s = .ok (after, []) ∧ Same s after := by
  have general : ∀ (cur : State), Same s cur → ∃ after, offerBeside skip ctx writes cur = .ok (after, []) ∧ Same s after := by
    unfold offerBeside
    induction writes with
    | nil => exact fun cur same => ⟨cur, rfl, same⟩
    | cons write rest next =>
    intro cur same
    have each := accurate
    replace next := next fun write inside => accurate write (List.mem_cons_of_mem _ inside)
    rw [List.foldlM_cons]
    dsimp only
    rw [candidates_same same]
    obtain ⟨after, ran, kept⟩ := evaluate_all edge (((writeCandidates ctx s write).filter
        fun offer => !skip offer.1).mergeSort fun (left, _) (right, _) =>
          depth cur left < depth cur right || (depth cur left == depth cur right && ctx.positionLe left.position right.position)) cur same
      fun pair inside => by
        have inside := List.mem_filter.mp (List.mem_mergeSort.mp inside)
        exact each write (List.mem_cons_self ..) pair inside.1 (by simpa using inside.2)
    have quiet : Same s (after.recordDropped []) := by
      rw [recordDropped_eq, List.append_nil]; exact kept
    obtain ⟨last, folded, done⟩ := next _ quiet
    refine ⟨last, ?_, done⟩
    simp only [bind, Except.bind, pure, Except.pure, fireAll] at ran folded ⊢
    simp only [ran, contests_none, List.foldl_nil, List.append_nil]
    exact folded
  exact general s (.refl s)

/-- **Two co-offerers of an item commute at it**: `b`'s offer changes nothing, before `a`'s offer and after it, though
`a`'s may change the item and fire it. The premises are accuracy at the two states `b` offers from. -/
theorem co_offer (edge : ctx.program.options.conditionalRetrigger = .edge) {skip : OpenItem → Bool} {b : List WriteEvent}
    (before : ∀ write ∈ b, ∀ pair ∈ writeCandidates ctx s write, skip pair.1 = false →
      s.openItems[pair.1.id]? = some pair.1 ∧ Accurate ctx s pair.1 pair.2)
    (after : ∀ write ∈ b, ∀ pair ∈ writeCandidates ctx t write, skip pair.1 = false →
      t.openItems[pair.1.id]? = some pair.1 ∧ Accurate ctx t pair.1 pair.2) :
    (∃ u, offerBeside skip ctx b s = .ok (u, []) ∧ Same s u) ∧ ∃ u, offerBeside skip ctx b t = .ok (u, []) ∧ Same t u :=
  ⟨offer_accurate edge skip b before, offer_accurate edge skip b after⟩

/-- **Control: a stale item fires for whoever offers first.** One that does not record `true` while its predicate holds
fires in the evaluation itself, so `co_offer`'s premise is not idle, and a rule that suppressed this firing would lose
it. -/
theorem stale_fires (edge : ctx.program.options.conditionalRetrigger = .edge) {item : OpenItem} {trigger : ConditionTrigger}
    {detail : ConditionalWaitDetail} (kind : item.kind = .conditional detail) (stale : detail.lastValue ≠ some true)
    (holds : predicateHolds ctx s (homeScope s item) trigger.condition = .ok true) :
    ∃ after, evaluateItem ctx item trigger s = .ok (after, true) := by
  refine ⟨s.rekindItem item.id (.conditional { detail with lastValue := some true }), ?_⟩
  unfold evaluateItem
  simp only [kind, OpenKind.view, holds, edge, bind, Except.bind]
  simp [stale]

/-! ## Where a stale item can meet two units -/

/-- A queued fire withdraws `item`; `removes` is the withdrawal's own reading. -/
def Doomed (s : State) (removes : ItemKey → OpenItem → Prop) (item : OpenItem) : Prop :=
  ∃ (key : UnitKey) (fired : ItemKey) (source : Fired), s.queuedSignals[key]? = some (.fire fired source) ∧ removes fired item

/-- **The invariant** (`Acc†`): every open Conditional item is accurate but those a queued fire withdraws. -/
def AccurateBut (ctx : Ctx) (s : State) (removes : ItemKey → OpenItem → Prop) : Prop :=
  ∀ item ∈ itemList s.openItems, ∀ trigger, itemCondition? ctx item = some trigger →
    Accurate ctx s item trigger ∨ Doomed s removes item

/-- `choose`: a unit that is no signal is enabled only once no signal is queued. -/
theorem chosen_unsignalled {draining : Option UnitKey} {idle : List ScopeOccurrence} {e : Enabled}
    (enabled : e ∈ enabledUnits s draining idle) (other : ∀ unit signal batch, e ≠ .signal unit signal batch) (key : UnitKey) :
    s.queuedSignals[key]? = none := by
  cases queued : s.queuedSignals[key]? with
  | none => rfl
  | some signal =>
    obtain ⟨p, -, same⟩ := (Laws.Step.enabled_heads (d := draining) (idle := idle) queued).1 e enabled
    exact absurd same (other _ _ _)

/-- The default policy: likewise, by its own order. -/
theorem picked_unsignalled {log : Kernel.Step.RunLog} {e : Enabled} (picked : Laws.Step.Picked ctx log s e)
    (other : ∀ unit signal batch, e ≠ .signal unit signal batch) (key : UnitKey) : s.queuedSignals[key]? = none := by
  have none_ : Kernel.Step.firstBreadth s.queuedSignals = none := by
    cases e with
    | signal unit signal batch => exact absurd rfl (other _ _ _)
    | token => exact picked.1
    | idle => exact picked.1
  rw [Std.ExtTreeMap.toList_eq_nil_iff.mp (Laws.Step.firstBreadth_eq_none.mp none_)]
  simp

/-- **Where a token or an idle check may run, no item is stale**, given the invariant. -/
theorem accurate_unsignalled {removes : ItemKey → OpenItem → Prop} (invariant : AccurateBut ctx s removes)
    (quiet : ∀ key : UnitKey, s.queuedSignals[key]? = none) :
    ∀ item ∈ itemList s.openItems, ∀ trigger, itemCondition? ctx item = some trigger → Accurate ctx s item trigger :=
  fun item inside trigger found => (invariant item inside trigger found).resolve_right
    fun ⟨key, _, _, queued, _⟩ => by rw [quiet key] at queued; cases queued

/-- **The case left**: while a signal is queued, every enabled unit is the head of a queued batch. -/
theorem heads_only {draining : Option UnitKey} {idle : List ScopeOccurrence} {e : Enabled}
    (enabled : e ∈ enabledUnits s draining idle) {key : UnitKey} {signal : Signal} (queued : s.queuedSignals[key]? = some signal) :
    ∃ p ∈ Laws.Step.headsOf s, e = .signal p.1 p.2 (batchOf p.1) :=
  (Laws.Step.enabled_heads queued).1 e enabled

/-- **The invariant, with where the stale items stand**: every open Conditional item is accurate, or a queued fire
withdraws it whose batch is being drained or is the only one queued. -/
def AccurateBeside (ctx : Ctx) (s : State) (draining : Option UnitKey) (removes : ItemKey → OpenItem → Prop) : Prop :=
  ∀ item ∈ itemList s.openItems, ∀ trigger, itemCondition? ctx item = some trigger → Accurate ctx s item trigger ∨
    ∃ (key : UnitKey) (fired : ItemKey) (source : Fired), s.queuedSignals[key]? = some (.fire fired source) ∧
      removes fired item ∧ (draining = some (batchOf key) ∨ ∀ other signal, s.queuedSignals[other]? = some signal → batchOf other = batchOf key)

/-- Two heads of one batch are one. -/
theorem heads_one {p q : UnitKey × Signal} (one : p ∈ Laws.Step.headsOf s) (two : q ∈ Laws.Step.headsOf s)
    (same : batchOf p.1 = batchOf q.1) : p = q := by
  have spec := Laws.Step.headsOf_spec s
  have pIn := spec.within _ one
  have qIn := spec.within _ two
  have keys : p.1 = q.1 := Classical.byContradiction fun apart => by
    rcases Laws.State.UnitKey.breadth_total apart with lt | lt
    · exact spec.least q two p pIn same lt
    · exact spec.least p one q qIn same.symm lt
  have p' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp pIn
  have q' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp qIn
  rw [keys, q'] at p'
  exact Prod.ext keys (Option.some.inj p').symm

/-- **Where two different units are enabled, no item is stale.** So no unit offered beside another meets one, and
`co_offer`'s premise needs no fact about which part of the state either touches. -/
theorem accurate_beside {draining : Option UnitKey} {idle : List ScopeOccurrence} {removes : ItemKey → OpenItem → Prop}
    (invariant : AccurateBeside ctx s draining removes) {a b : Enabled} (one : a ∈ enabledUnits s draining idle)
    (two : b ∈ enabledUnits s draining idle) (differ : a ≠ b) :
    ∀ item ∈ itemList s.openItems, ∀ trigger, itemCondition? ctx item = some trigger → Accurate ctx s item trigger := by
  intro item inside trigger found
  refine (invariant item inside trigger found).resolve_right fun ⟨key, fired, source, queued, _, where_⟩ => differ ?_
  obtain ⟨heads, -, drained⟩ := Laws.Step.enabled_heads (d := draining) (idle := idle) queued
  have batch : ∀ e ∈ enabledUnits s draining idle, ∃ p ∈ Laws.Step.headsOf s, e = .signal p.1 p.2 (batchOf p.1) ∧
      batchOf p.1 = batchOf key := by
    intro e member
    rcases where_ with drains | only
    · exact drained drains e member
    · obtain ⟨p, head, rfl⟩ := heads e member
      exact ⟨p, head, rfl, only _ _ (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp ((Laws.Step.headsOf_spec s).within _ head))⟩
  obtain ⟨p, pIn, rfl, pBatch⟩ := batch a one
  obtain ⟨q, qIn, rfl, qBatch⟩ := batch b two
  rw [heads_one pIn qIn (pBatch.trans qBatch.symm)]

/-! ## What restores accuracy -/

/-- **An evaluation leaves its item accurate**, whatever it recorded before: nothing it reads is written by recording. -/
theorem evaluate_records (edge : ctx.program.options.conditionalRetrigger = .edge) {item : OpenItem}
    {trigger : ConditionTrigger} {detail : ConditionalWaitDetail} {fires : Bool} (stored : s.openItems[item.id]? = some item)
    (kind : item.kind = .conditional detail) (ran : evaluateItem ctx item trigger s = .ok (t, fires)) :
    ∃ after, t.openItems[item.id]? = some after ∧ after.id = item.id ∧ Accurate ctx t after trigger := by
  unfold evaluateItem at ran
  simp only [kind, OpenKind.view, edge, bind, Except.bind] at ran
  cases reads : predicateHolds ctx s (homeScope s item) trigger.condition with
  | error e => rw [reads] at ran; cases ran
  | ok value =>
    rw [reads] at ran
    cases ran
    refine ⟨{ item with kind := .conditional { detail with lastValue := some value } }, ?_, rfl, _, value, rfl, rfl, ?_⟩
    · rw [rekindItem_eq]
      simp only [Std.ExtTreeMap.getElem?_modify_self, stored, Option.map_some]
    · rw [← reads]
      have home : homeScope (s.rekindItem item.id (.conditional { detail with lastValue := some value }))
          { item with kind := .conditional { detail with lastValue := some value } } = homeScope s item := by
        have owner : homeOwner { item with kind := .conditional { detail with lastValue := some value } } = homeOwner item := by
          unfold homeOwner OpenItem.attachedTo; rfl
        rw [rekindItem_eq]; unfold homeScope; rw [owner]; rfl
      have clock : (s.rekindItem item.id (.conditional { detail with lastValue := some value })).logicalTimeMs =
          s.logicalTimeMs := by rw [rekindItem_eq]
      rw [home]
      unfold predicateHolds State.evalContext
      rw [visible_congr (s := s) (t := s.rekindItem item.id (.conditional { detail with lastValue := some value }))
        (by rw [rekindItem_eq]) (by rw [rekindItem_eq]), clock]

/-! ## Mixed offers

An offer usually changes some items and only confirms others. The confirmations can be left out: what the offer fires,
drops and refuses is what it would without them. -/

/-- What a withdrawal removes reads neither the reach index nor its reports. -/
theorem withdrawInside_same (same : Same s t) (scope : ScopeOccurrenceId) : Same (s.withdrawInside scope) (t.withdrawInside scope) := by
  obtain ⟨_, _, rfl⟩ := same; exact ⟨_, _, rfl⟩

theorem disarm_same (same : Same s t) (host : OccurrenceId) : Same (s.disarm host) (t.disarm host) := by
  obtain ⟨r, p, rfl⟩ := same
  have refs : State.refsErase { s with reachIn := r, reporting := p } = State.refsErase s := by
    exact refsErase_congr rfl rfl rfl
  unfold State.disarm
  rw [refs]
  exact ⟨_, _, rfl⟩

theorem closeOwnItems_same (same : Same s t) (id : OccurrenceId) : Same (s.closeOwnItems id) (t.closeOwnItems id) := by
  obtain ⟨_, _, rfl⟩ := same; exact ⟨_, _, rfl⟩

theorem ownedBy_same (same : Same s t) (id : OccurrenceId) : t.ownedBy id = s.ownedBy id := by
  obtain ⟨_, _, rfl⟩ := same; rfl

theorem withdrawAll_same : ∀ (scopes : List ScopeOccurrence) {s t : State}, Same s t →
    Same (scopes.foldl (fun state scope => state.withdrawInside scope.id) s) (scopes.foldl (fun state scope => state.withdrawInside scope.id) t)
  | [], _, _, same => same
  | scope :: rest, _, _, same => withdrawAll_same rest (withdrawInside_same same scope.id)

theorem withdrawOccurrence_same (same : Same s t) (id : OccurrenceId) : Same (s.withdrawOccurrence id) (t.withdrawOccurrence id) := by
  unfold State.withdrawOccurrence
  have closed := disarm_same (closeOwnItems_same same id) id
  dsimp only
  rw [ownedBy_same closed]
  exact withdrawAll_same _ closed

theorem withdrawHost_same (same : Same s t) (scope : ScopeOccurrenceId) : Same (s.withdrawHost scope) (t.withdrawHost scope) := by
  have disarmed := disarm_same same
  obtain ⟨r, p, rfl⟩ := same
  unfold State.withdrawHost
  rw [show State.calledRoot { s with reachIn := r, reporting := p } scope = s.calledRoot scope from rfl,
    show State.scopeOf? { s with reachIn := r, reporting := p } scope = s.scopeOf? scope from rfl]
  split
  · exact ⟨r, p, rfl⟩
  · split
    · exact disarmed _
    · exact ⟨r, p, rfl⟩

theorem withdrawnBy_same (same : Same s t) (item : OpenItem) : withdrawnBy ctx t item = withdrawnBy ctx s item := by
  unfold withdrawnBy
  cases withdrawal ctx item with
  | none => rfl
  | some withdraw =>
    have kept : (withdraw.withdrawFrom t).openItems = (withdraw.withdrawFrom s).openItems := by
      obtain ⟨_, _, after⟩ : Same (withdraw.withdrawFrom s) (withdraw.withdrawFrom t) := by
        cases withdraw with
        | host id => exact withdrawOccurrence_same same id
        | arms id => exact disarm_same same id
        | inside scope => exact withdrawInside_same (withdrawHost_same same scope) scope
      rw [after]
    have items : t.openItems = s.openItems := by obtain ⟨_, _, rfl⟩ := same; rfl
    simp only [kept, items]

theorem region_same (same : Same s t) (withdraw : Withdrawal) : withdraw.region t = withdraw.region s := by
  obtain ⟨_, _, rfl⟩ := same; cases withdraw <;> rfl

theorem keyOf_same (same : Same s t) (occurrence : Occurrence) : t.keyOf occurrence = s.keyOf occurrence := by
  obtain ⟨r, p, rfl⟩ := same
  unfold State.keyOf
  rw [instanceOf_congr (s := s) (t := { s with reachIn := r, reporting := p }) rfl rfl]

/-- **What a contest resolves to reads neither.** -/
theorem contests_same (same : Same s t) (earlier fired : List OpenItem) :
    resolveContests ctx t earlier fired = resolveContests ctx s earlier fired := by
  have gone : withdrawnBy ctx t = withdrawnBy ctx s := funext (withdrawnBy_same same)
  have regions : ∀ withdraw : Withdrawal, withdraw.region t = withdraw.region s := region_same same
  have over : ∀ sequence, overtakes ctx t sequence = overtakes ctx s sequence := fun sequence => by
    unfold overtakes; simp only [regions]
  have around : interruptsAround ctx t = interruptsAround ctx s := by
    funext later item; unfold interruptsAround; simp only [regions]
  have looked : ∀ id, t.occurrence? id = s.occurrence? id := fun id => by obtain ⟨_, _, rfl⟩ := same; rfl
  have settled : settleOvertaken ctx t = settleOvertaken ctx s := by
    funext firings; unfold settleOvertaken; simp only [around, looked, keyOf_same same]
  unfold resolveContests
  simp only [gone, over, settled]

/-- Evaluating one item in two states that differ in neither what it reads nor the items gives the same firing. -/
theorem evaluate_same (same : Same s t) {item : OpenItem} {trigger : ConditionTrigger} {after : State} {fires : Bool}
    (ran : evaluateItem ctx item trigger s = .ok (after, fires)) :
    ∃ after', evaluateItem ctx item trigger t = .ok (after', fires) ∧ Same after after' := by
  have reads : predicateHolds ctx t (homeScope t item) trigger.condition = predicateHolds ctx s (homeScope s item) trigger.condition := by
    obtain ⟨r, p, rfl⟩ := same
    unfold predicateHolds State.evalContext
    rw [show homeScope { s with reachIn := r, reporting := p } item = homeScope s item from rfl,
      visible_congr (s := s) (t := { s with reachIn := r, reporting := p }) rfl rfl]
  have rekinds : ∀ id kind, Same (s.rekindItem id kind) (t.rekindItem id kind) := fun id kind => by
    obtain ⟨_, _, rfl⟩ := same
    rw [rekindItem_eq, rekindItem_eq]; exact ⟨_, _, rfl⟩
  unfold evaluateItem at ran ⊢
  rw [reads]
  cases seen : item.kind.view.conditional with
  | none => simp only [seen] at ran ⊢; cases ran; exact ⟨t, rfl, same⟩
  | some detail =>
    simp only [seen, bind, Except.bind] at ran ⊢
    cases value : predicateHolds ctx s (homeScope s item) trigger.condition with
    | error => simp only [value] at ran; cases ran
    | ok value' =>
      simp only [value] at ran ⊢
      cases mode : ctx.program.options.conditionalRetrigger with
      | eachWrite => simp only [mode] at ran ⊢; cases ran; exact ⟨t, rfl, same⟩
      | edge => simp only [mode] at ran ⊢; cases ran; exact ⟨_, rfl, rekinds _ _⟩

/-- Evaluating one item leaves every other item, and what any other's condition reads, as they were. -/
theorem evaluate_other {item : OpenItem} {trigger : ConditionTrigger} {after : State} {fires : Bool}
    (ran : evaluateItem ctx item trigger s = .ok (after, fires)) :
    (∀ id, id ≠ item.id → after.openItems[id]? = s.openItems[id]?) ∧
      ∀ other condition, Accurate ctx s other condition → Accurate ctx after other condition := by
  have rekinds : ∀ kind, (∀ id, id ≠ item.id → (s.rekindItem item.id kind).openItems[id]? = s.openItems[id]?) ∧
      ∀ other condition, Accurate ctx s other condition → Accurate ctx (s.rekindItem item.id kind) other condition := by
    intro kind
    refine ⟨fun id apart => ?_, fun other condition ⟨detail, value, has, last, reads⟩ => ⟨detail, value, has, last, ?_⟩⟩
    · rw [rekindItem_eq]
      dsimp only
      rw [Std.ExtTreeMap.getElem?_modify, ite_eq_right fun same => apart (Std.LawfulEqCmp.eq_of_compare same).symm]
    · rw [← reads]
      have home : homeScope (s.rekindItem item.id kind) other = homeScope s other := by rw [rekindItem_eq]; rfl
      have clock : (s.rekindItem item.id kind).logicalTimeMs = s.logicalTimeMs := by rw [rekindItem_eq]
      rw [home]
      unfold predicateHolds State.evalContext
      rw [visible_congr (s := s) (t := s.rekindItem item.id kind) (by rw [rekindItem_eq]) (by rw [rekindItem_eq]), clock]
  unfold evaluateItem at ran
  cases seen : item.kind.view.conditional with
  | none => simp only [seen] at ran; cases ran; exact ⟨fun _ _ => rfl, fun _ _ held => held⟩
  | some detail =>
    simp only [seen, bind, Except.bind] at ran
    cases value : predicateHolds ctx s (homeScope s item) trigger.condition with
    | error => simp only [value] at ran; cases ran
    | ok value' =>
      simp only [value] at ran
      cases mode : ctx.program.options.conditionalRetrigger with
      | eachWrite => simp only [mode] at ran; cases ran; exact ⟨fun _ _ => rfl, fun _ _ held => held⟩
      | edge => simp only [mode] at ran; cases ran; exact rekinds _

/-- The evaluations of one offered write, as `offerBeside` folds them. -/
def evaluations (ctx : Ctx) (pairs : List (OpenItem × ConditionTrigger)) (from_ : State × List OpenItem) :
    Except Failure (State × List OpenItem) :=
  pairs.foldlM (fun (state, fired) (item, trigger) => do
    let (state, fires) ← evaluateItem ctx item trigger state
    pure (state, if fires then fired ++ [item] else fired)) from_

/-- **Leaving out the evaluations of accurate items** changes neither what fires nor the state. -/
theorem evaluations_drop (edge : ctx.program.options.conditionalRetrigger = .edge) (quiet : ItemKey → Bool) :
    ∀ (pairs : List (OpenItem × ConditionTrigger)) (cur cur' : State) (acc : List OpenItem), Same cur cur' →
      (∀ pair ∈ pairs, quiet pair.1.id = true → cur.openItems[pair.1.id]? = some pair.1 ∧ Accurate ctx cur pair.1 pair.2) →
      ∀ {after fired}, evaluations ctx pairs (cur, acc) = .ok (after, fired) →
        ∃ after', evaluations ctx (pairs.filter fun pair => !quiet pair.1.id) (cur', acc) = .ok (after', fired) ∧ Same after after'
  | [], cur, cur', acc, same, _, after, fired, ran => by cases ran; exact ⟨cur', rfl, same⟩
  | (item, trigger) :: rest, cur, cur', acc, same, each, after, fired, ran => by
    unfold evaluations at ran
    rw [List.foldlM_cons] at ran
    simp only [bind, Except.bind] at ran
    cases step : evaluateItem ctx item trigger cur with
    | error => simp only [step] at ran; cases ran
    | ok made =>
      obtain ⟨next, fires⟩ := made
      simp only [step, pure, Except.pure] at ran
      cases calm : quiet item.id with
      | true =>
        obtain ⟨stored, accurate⟩ := each _ (List.mem_cons_self ..) calm
        obtain ⟨_, ran', moved⟩ := evaluate_accurate edge stored accurate
        rw [step] at ran'
        cases ran'
        have kept := evaluations_drop edge quiet rest next cur' acc (by
          obtain ⟨_, _, rfl⟩ := moved; obtain ⟨_, _, rfl⟩ := same; exact ⟨_, _, rfl⟩) (fun pair inside quiet_ => by
            obtain ⟨stored, accurate⟩ := each pair (List.mem_cons_of_mem _ inside) quiet_
            exact ⟨by obtain ⟨_, _, rfl⟩ := moved; exact stored, accurate.same moved⟩) ran
        simpa only [List.filter_cons, calm, Bool.not_true, Bool.false_eq_true, ite_false] using kept
      | false =>
        obtain ⟨next', step', moved⟩ := evaluate_same same step
        obtain ⟨items, reads⟩ := evaluate_other step
        obtain ⟨last, folded, done⟩ := evaluations_drop edge quiet rest next next' _ moved (fun pair inside quiet_ => by
            obtain ⟨stored, accurate⟩ := each pair (List.mem_cons_of_mem _ inside) quiet_
            exact ⟨(items _ fun same => by rw [same, calm] at quiet_; cases quiet_).trans stored, reads _ _ accurate⟩) ran
        refine ⟨last, ?_, done⟩
        rw [List.filter_cons_of_pos (by simp [calm])]
        unfold evaluations at folded ⊢
        rw [List.foldlM_cons]
        simp only [bind, Except.bind, step', pure, Except.pure] at folded ⊢
        exact folded

end K5bAccuracy

#print axioms K5bAccuracy.offer_accurate
#print axioms K5bAccuracy.co_offer
#print axioms K5bAccuracy.stale_fires
#print axioms K5bAccuracy.chosen_unsignalled
#print axioms K5bAccuracy.picked_unsignalled
#print axioms K5bAccuracy.accurate_unsignalled
#print axioms K5bAccuracy.accurate_beside
#print axioms K5bAccuracy.evaluate_records
