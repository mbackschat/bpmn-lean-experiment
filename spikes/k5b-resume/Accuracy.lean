module

public import EqualRead
public import Kernel.Laws.Subscriptions
public import Kernel.Laws.Flow
public import Kernel.Laws.Work
public import Kernel.Laws.Starts
public import Kernel.Laws.Scopes
public import Kernel.Laws.MultiInstance
public import Kernel.Laws.Propagation
import all Kernel.Feature.MultiInstance
public import Kernel.Feature.Scopes
import all Kernel.Feature.Scopes
public import Kernel.Feature.Data
public import Kernel.Feature.Flow
public import Kernel.Feature.Work
public import Kernel.Feature.Compensation
import all Kernel.Feature.Compensation
public import Kernel.Step
import all Kernel.Step
public import Kernel.Laws.Step.Commit
public import Kernel.Laws.Step.CompactedKeys
public import Kernel.Laws.Step.Covers
public import Kernel.Laws.Step.EndsFrames
public import Kernel.Laws.Step.Order
public import Kernel.Laws.Step.Ran
public import Kernel.Laws.State.Chain
public import Kernel.Laws.State.Tree
public import Kernel.Laws.Hooks.Refs
public import Kernel.Proofs.Step
public import Kernel.Proofs.Step.Subscriptions
public import Kernel.Laws.State.Writes
public import Kernel.Laws.State.RemovalKeeps
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.Laws.Subscriptions
import all Kernel.State
import all Kernel.State.Wait
import all Kernel.State.Summarized
import all Kernel.State.Items
import all Kernel.State.Tree
import all Kernel.State.Busy
import all Kernel.State.Variables
import all Kernel.State.Occurrence
import all Kernel.State.Removal
import all Kernel.Hooks
import all Kernel.Step.Begin
import all Kernel.IL.Types
import Kernel.Laws.Admission.Flow
import all Kernel.Laws.Data
import Kernel.Proofs.State
import Kernel.Proofs.Step.Contract
import all Kernel.Feature.Work
import all Kernel.Feature.Work.Call
import all Kernel.Feature.Propagation.Throws
import all Kernel.Feature.Propagation
import all Kernel.Feature.Propagation.Candidates
import Kernel.Proofs.MultiInstance.Hooks
import Kernel.Laws.Work
import Kernel.Laws.Step
import Kernel.Laws.State.RangeScopes
import Kernel.Laws.State.Begin
import Kernel.Proofs.Step.Scopes
import Kernel.Proofs.Step.Queue
import Kernel.Laws.Scopes
import all Kernel.Feature.Flow
import all Kernel.Step.Commit
public import Kernel.Proofs.Concurrency.Excluded
public import Kernel.Proofs.Concurrency.Sole
public import Kernel.Proofs.Concurrency.Unframed
public import Kernel.Proofs.Concurrency.Held
public import Kernel.Laws.AdmissionRegistry
public import Kernel.Laws.Admission.Subscriptions
public import Kernel.Laws.Admission.Profile
import Kernel.Laws.Admission.Scopes
import Kernel.Laws.Registry
import Kernel.Laws.Listeners
import Kernel.Laws.Step.Elements
import all Kernel.Registry
import all Kernel.Laws.Admission.Profile
public import Kernel.Step.Context
import all Kernel.Step.Context
import all Kernel.Feature.Listeners
import all Kernel.IL.Types.Work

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

/-- **Accurate**: the item records the value its predicate reads now. An item of another kind at a Conditional's element,
the job an `asyncBefore` stands there, records nothing and has nothing to go stale. -/
def Accurate (ctx : Ctx) (s : State) (item : OpenItem) (trigger : ConditionTrigger) : Prop :=
  item.kind.view.conditional = none ∨ ∃ detail value, item.kind = .conditional detail ∧ detail.lastValue = some value ∧
    predicateHolds ctx s (homeScope s item) trigger.condition = .ok value

theorem Accurate.same {item : OpenItem} {trigger : ConditionTrigger} (accurate : Accurate ctx s item trigger)
    (same : Same s t) : Accurate ctx t item trigger := by
  obtain ⟨r, p, rfl⟩ := same
  obtain other | ⟨detail, value, kind, last, reads⟩ := accurate
  · exact .inl other
  refine .inr ⟨detail, value, kind, last, ?_⟩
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
  obtain other | ⟨detail, value, kind, last, reads⟩ := accurate
  · exact ⟨s, by unfold evaluateItem; simp only [other], .refl s⟩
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
    refine ⟨{ item with kind := .conditional { detail with lastValue := some value } }, ?_, rfl, .inr ⟨_, value, rfl, rfl, ?_⟩⟩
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
    refine ⟨fun id apart => ?_, fun other condition held => held.imp id fun ⟨detail, value, has, last, reads⟩ => ⟨detail, value, has, last, ?_⟩⟩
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

/-- What a condition reads of the state: the scope occurrences with their owners, the variables and the time. -/
theorem Accurate.reads {item : OpenItem} {trigger : ConditionTrigger} (accurate : Accurate ctx s item trigger)
    (scopes : t.scopeMap = s.scopeMap) (variables : t.variables = s.variables) (owners : t.owners = s.owners)
    (clock : t.logicalTimeMs = s.logicalTimeMs) : Accurate ctx t item trigger := by
  obtain other | ⟨detail, value, kind, last, reads⟩ := accurate
  · exact .inl other
  refine .inr ⟨detail, value, kind, last, ?_⟩
  rw [← reads]
  have home : homeScope t item = homeScope s item := by
    unfold homeScope State.ownScope State.localScope? State.ownedBy; rw [scopes, owners]
  rw [home]
  unfold predicateHolds State.evalContext
  rw [visible_congr scopes variables, clock]

/-- The items `quiet` names are accurate, and every item sits under its own identifier. -/
def Quiet (ctx : Ctx) (quiet : ItemKey → Bool) (s : State) : Prop :=
  KeyedBy s.openItems ∧ ∀ id item trigger, quiet id = true → s.openItems[id]? = some item →
    itemCondition? ctx item = some trigger → Accurate ctx s item trigger

theorem Quiet.same {quiet : ItemKey → Bool} (held : Quiet ctx quiet s) (same : Same s t) : Quiet ctx quiet t :=
  ⟨by obtain ⟨_, _, rfl⟩ := same; exact held.1, fun id item trigger calm stored condition =>
    (held.2 id item trigger calm (by obtain ⟨_, _, rfl⟩ := same; exact stored) condition).same same⟩

theorem Quiet.fired {quiet : ItemKey → Bool} (held : Quiet ctx quiet s) (write : Option WriteEvent) (items : List OpenItem)
    (facts : List DroppedFact) : Quiet ctx quiet (fireAll write items (s.recordDropped facts)) := by
  have frame : ∀ (items : List OpenItem) (u : State), (fireAll write items u).scopeMap = u.scopeMap ∧
      (fireAll write items u).variables = u.variables ∧ (fireAll write items u).owners = u.owners ∧
      (fireAll write items u).logicalTimeMs = u.logicalTimeMs ∧ (fireAll write items u).openItems = u.openItems := by
    intro items
    unfold fireAll
    induction items with
    | nil => intro u; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | cons item rest next =>
      intro u
      have rest_ := next (u.signal (.fire item.id (.condition write)))
      simp only [signal_eq] at rest_ ⊢
      exact rest_
  obtain ⟨scopes, variables, owners, clock, items_⟩ := frame items (s.recordDropped facts)
  simp only [recordDropped_eq] at scopes variables owners clock items_ ⊢
  exact ⟨by rw [items_]; exact held.1, fun id item trigger calm stored condition =>
    (held.2 id item trigger calm (items_ ▸ stored) condition).reads scopes variables owners clock⟩

theorem fireAll_same (same : Same s t) (write : Option WriteEvent) (items : List OpenItem) (facts : List DroppedFact) :
    Same (fireAll write items (s.recordDropped facts)) (fireAll write items (t.recordDropped facts)) := by
  have start : Same (s.recordDropped facts) (t.recordDropped facts) := by
    obtain ⟨_, _, rfl⟩ := same; rw [recordDropped_eq, recordDropped_eq]; exact ⟨_, _, rfl⟩
  revert start
  generalize s.recordDropped facts = a
  generalize t.recordDropped facts = b
  unfold fireAll
  induction items generalizing a b with
  | nil => exact id
  | cons item rest next =>
    intro same
    refine next _ _ ?_
    obtain ⟨_, _, rfl⟩ := same; dsimp only; rw [signal_eq, signal_eq]; exact ⟨_, _, rfl⟩

theorem evaluate_keyed {item : OpenItem} {trigger : ConditionTrigger} {after : State} {fires : Bool}
    (ran : evaluateItem ctx item trigger s = .ok (after, fires)) (keyed : KeyedBy s.openItems) : KeyedBy after.openItems := by
  have rekinds : ∀ kind, KeyedBy (s.rekindItem item.id kind).openItems := fun kind id stored found => by
    rw [rekindItem_eq] at found
    dsimp only at found
    rw [Std.ExtTreeMap.getElem?_modify] at found
    split at found
    · rename_i same
      obtain rfl := Std.LawfulEqCmp.eq_of_compare same
      obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
      exact keyed _ old was
    · exact keyed _ _ found
  unfold evaluateItem at ran
  cases seen : item.kind.view.conditional with
  | none => simp only [seen] at ran; cases ran; exact keyed
  | some detail =>
    simp only [seen, bind, Except.bind] at ran
    cases value : predicateHolds ctx s (homeScope s item) trigger.condition with
    | error => simp only [value] at ran; cases ran
    | ok value' =>
      simp only [value] at ran
      cases mode : ctx.program.options.conditionalRetrigger with
      | eachWrite => simp only [mode] at ran; cases ran; exact keyed
      | edge => simp only [mode] at ran; cases ran; exact rekinds _

/-- An offered write's evaluations keep the quiet items quiet. -/
theorem evaluations_quiet (edge : ctx.program.options.conditionalRetrigger = .edge) {quiet : ItemKey → Bool} :
    ∀ (pairs : List (OpenItem × ConditionTrigger)) (cur : State) (acc : List OpenItem), Quiet ctx quiet cur →
      (∀ pair ∈ pairs, quiet pair.1.id = true → cur.openItems[pair.1.id]? = some pair.1 ∧ Accurate ctx cur pair.1 pair.2) →
      ∀ {after fired}, evaluations ctx pairs (cur, acc) = .ok (after, fired) → Quiet ctx quiet after
  | [], cur, acc, held, _, after, fired, ran => by cases ran; exact held
  | (item, trigger) :: rest, cur, acc, held, each, after, fired, ran => by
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
        exact evaluations_quiet edge rest next acc (held.same moved) (fun pair inside quiet_ => by
          obtain ⟨stored, accurate⟩ := each pair (List.mem_cons_of_mem _ inside) quiet_
          exact ⟨by obtain ⟨_, _, rfl⟩ := moved; exact stored, accurate.same moved⟩) ran
      | false =>
        obtain ⟨items, reads⟩ := evaluate_other step
        have apart : ∀ id, quiet id = true → id ≠ item.id := fun id quiet_ same => by rw [same, calm] at quiet_; cases quiet_
        exact evaluations_quiet edge rest next _ ⟨evaluate_keyed step held.1, fun id other condition quiet_ stored found =>
            reads _ _ (held.2 id other condition quiet_ ((items id (apart id quiet_)).symm.trans stored) found)⟩
          (fun pair inside quiet_ => by
            obtain ⟨stored, accurate⟩ := each pair (List.mem_cons_of_mem _ inside) quiet_
            exact ⟨(items _ (apart _ quiet_)).trans stored, reads _ _ accurate⟩) ran

/-- An offered item is stored, under its own identifier, with its element's condition. -/
theorem candidate_stored {write : WriteEvent} {pair : OpenItem × ConditionTrigger} (keyed : KeyedBy s.openItems)
    (offered : pair ∈ writeCandidates ctx s write) :
    s.openItems[pair.1.id]? = some pair.1 ∧ itemCondition? ctx pair.1 = some pair.2 := by
  unfold writeCandidates at offered
  obtain ⟨key, -, found⟩ := List.mem_filterMap.mp offered
  obtain ⟨item, stored, found⟩ := Option.bind_eq_some_iff.mp found
  unfold offer at found
  obtain ⟨trigger, condition, found⟩ := Option.bind_eq_some_iff.mp found
  split at found
  · cases found; exact ⟨keyed _ _ stored ▸ stored, condition⟩
  · cases found

/-- A write is offered to the items in the order of their identifiers. -/
theorem candidates_sorted {write : WriteEvent} (keyed : KeyedBy s.openItems) :
    (writeCandidates ctx s write).Pairwise fun a b => compare a.1.id b.1.id = .lt := by
  unfold writeCandidates
  refine List.Pairwise.filterMap _ (fun a a' lt b found b' found' => ?_) Std.ExtTreeMap.ordered_keys
  have own : ∀ {key : ItemKey} {pair : OpenItem × ConditionTrigger},
      (s.openItems[key]?).bind (offer ctx s write) = some pair → pair.1.id = key := by
    intro key pair found
    obtain ⟨item, stored, found⟩ := Option.bind_eq_some_iff.mp found
    unfold offer at found
    obtain ⟨trigger, -, found⟩ := Option.bind_eq_some_iff.mp found
    split at found
    · cases found; exact keyed _ _ stored
    · cases found
  rw [own found, own found']; exact lt

theorem depth_same (same : Same s t) (item : OpenItem) : depth t item = depth s item := by
  obtain ⟨r, p, rfl⟩ := same
  have go : ∀ fuel current levels, depth.go { s with reachIn := r, reporting := p } fuel current levels =
      depth.go s fuel current levels := by
    intro fuel
    induction fuel with
    | zero => intro current levels; unfold depth.go; rfl
    | succ fuel ih =>
      intro current levels
      unfold depth.go
      rw [show State.scopeOf? { s with reachIn := r, reporting := p } current = s.scopeOf? current from rfl]
      cases (s.scopeOf? current).bind (·.parent) with
      | none => rfl
      | some parent => exact ih parent _
  unfold depth
  exact go _ _ _

/-- The order an offer evaluates in: outermost first, then in opening order. -/
def before (ctx : Ctx) (s : State) (a b : OpenItem × ConditionTrigger) : Bool :=
  depth s a.1 < depth s b.1 || (depth s a.1 == depth s b.1 && ctx.positionLe a.1.position b.1.position)

theorem before_trans [Std.TransCmp ctx.issuerOrder] (a b c : OpenItem × ConditionTrigger) (ab : before ctx s a b = true)
    (bc : before ctx s b c = true) : before ctx s a c = true := by
  unfold before at *
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at *
  rcases ab with ab | ⟨ab, pab⟩ <;> rcases bc with bc | ⟨bc, pbc⟩
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inl (by omega)
  · refine .inr ⟨ab.trans bc, ?_⟩
    rw [Laws.Hooks.positionLe_eq] at pab pbc ⊢; exact notAfter_trans pab pbc

theorem before_total [Std.TransCmp ctx.issuerOrder] (a b : OpenItem × ConditionTrigger) :
    (before ctx s a b || before ctx s b a) = true := by
  unfold before
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  rcases Nat.lt_trichotomy (depth s a.1) (depth s b.1) with lt | eq | gt
  · exact .inl (.inl lt)
  · rcases notAfter_total (units := ctx.issuerOrder) a.1.position b.1.position with le | le
    · exact .inl (.inr ⟨eq, by rw [Laws.Hooks.positionLe_eq]; exact le⟩)
    · exact .inr (.inr ⟨eq.symm, by rw [Laws.Hooks.positionLe_eq]; exact le⟩)
  · exact .inr (.inl gt)

/-- One write of `offerBeside`. -/
def offerOne (skip : OpenItem → Bool) (ctx : Ctx) (write : WriteEvent) (from_ : State × List OpenItem) :
    Except Failure (State × List OpenItem) :=
  match evaluations ctx (((writeCandidates ctx from_.1 write).filter fun offer => !skip offer.1).mergeSort (before ctx from_.1))
      (from_.1, []) with
  | .error failure => .error failure
  | .ok (state, fired) =>
    match resolveContests ctx state from_.2 fired with
    | .error failure => .error failure
    | .ok (firings, dropped) => .ok (fireAll (some write) firings (state.recordDropped dropped), from_.2 ++ firings)

theorem offerBeside_ones (skip : OpenItem → Bool) (writes : List WriteEvent) :
    offerBeside skip ctx writes s = writes.foldlM (fun from_ write => offerOne skip ctx write from_) (s, []) := by
  unfold offerBeside
  congr 1
  funext ⟨state, earlier⟩ write
  unfold offerOne evaluations before
  simp only [bind, Except.bind, pure, Except.pure]
  split <;> rename_i found <;> simp only [found]
  split <;> rename_i found <;> simp only [found]

theorem offerOne_mixed (edge : ctx.program.options.conditionalRetrigger = .edge) [Std.TransCmp ctx.issuerOrder]
    (skip : OpenItem → Bool) (quiet : ItemKey → Bool) (write : WriteEvent) {cur cur' : State} (same : Same cur cur')
    (held : Quiet ctx quiet cur) {earlier fired : List OpenItem} {next : State}
    (ran : offerOne skip ctx write (cur, earlier) = .ok (next, fired)) :
    ∃ next', offerOne (fun item => skip item || quiet item.id) ctx write (cur', earlier) = .ok (next', fired) ∧
      Same next next' ∧ Quiet ctx quiet next := by
  have order : before ctx cur' = before ctx cur := by
    funext a b; unfold before; simp only [depth_same same]
  have sorted : ((writeCandidates ctx cur' write).filter fun offer => !(skip offer.1 || quiet offer.1.id)).mergeSort (before ctx cur') =
      (((writeCandidates ctx cur write).filter fun offer => !skip offer.1).mergeSort (before ctx cur)).filter
        fun offer => !quiet offer.1.id := by
    rw [order, candidates_same same, ← Laws.Hooks.mergeSort_filter (r := fun a b => compare a.1.id b.1.id = .lt)
      before_trans before_total (fun a => by simp [Std.ReflCmp.compare_self])
      (fun a b ab ba => by rw [Std.OrientedCmp.eq_swap (cmp := compare), ab] at ba; cases ba)
      ((candidates_sorted held.1).filter _), List.filter_filter]
    congr 2
    funext offer
    cases skip offer.1 <;> cases quiet offer.1.id <;> rfl
  have each : ∀ pair ∈ ((writeCandidates ctx cur write).filter fun offer => !skip offer.1).mergeSort (before ctx cur),
      quiet pair.1.id = true → cur.openItems[pair.1.id]? = some pair.1 ∧ Accurate ctx cur pair.1 pair.2 := fun pair inside calm => by
    obtain ⟨stored, condition⟩ := candidate_stored held.1 (List.mem_filter.mp (List.mem_mergeSort.mp inside)).1
    exact ⟨stored, held.2 _ _ _ calm stored condition⟩
  unfold offerOne at ran ⊢
  dsimp only at ran ⊢
  rw [sorted]
  cases folded : evaluations ctx (((writeCandidates ctx cur write).filter fun offer => !skip offer.1).mergeSort (before ctx cur)) (cur, []) with
  | error => simp only [folded] at ran; cases ran
  | ok made =>
    obtain ⟨after, fires⟩ := made
    simp only [folded] at ran
    obtain ⟨after', folded', moved⟩ := evaluations_drop edge quiet _ cur cur' [] same each folded
    simp only [folded', contests_same moved]
    cases resolved : resolveContests ctx after earlier fires with
    | error => simp only [resolved] at ran; cases ran
    | ok outcome =>
      obtain ⟨firings, dropped⟩ := outcome
      simp only [resolved] at ran ⊢
      cases ran
      exact ⟨_, rfl, fireAll_same moved _ _ _, (evaluations_quiet edge _ cur [] held each folded).fired _ _ _⟩

/-- **The mixed offer**: leaving the quiet items out of an offer changes neither what it fires nor the state it leaves,
at the kernel's own `offerBeside`, contests and refused firings included. -/
theorem offer_mixed (edge : ctx.program.options.conditionalRetrigger = .edge) [Std.TransCmp ctx.issuerOrder]
    (skip : OpenItem → Bool) (quiet : ItemKey → Bool) (writes : List WriteEvent) (held : Quiet ctx quiet s) {fired : List OpenItem}
    (ran : offerBeside skip ctx writes s = .ok (t, fired)) :
    ∃ after, offerBeside (fun item => skip item || quiet item.id) ctx writes s = .ok (after, fired) ∧ Same t after := by
  rw [offerBeside_ones] at ran ⊢
  have general : ∀ (writes : List WriteEvent) (cur cur' : State) (earlier : List OpenItem), Same cur cur' → Quiet ctx quiet cur →
      writes.foldlM (fun from_ write => offerOne skip ctx write from_) (cur, earlier) = .ok (t, fired) →
      ∃ after, writes.foldlM (fun from_ write => offerOne (fun item => skip item || quiet item.id) ctx write from_)
        (cur', earlier) = .ok (after, fired) ∧ Same t after := by
    intro writes
    induction writes with
    | nil => intro cur cur' earlier same _ ran; cases ran; exact ⟨cur', rfl, same⟩
    | cons write rest ih =>
      intro cur cur' earlier same held ran
      rw [List.foldlM_cons] at ran ⊢
      simp only [bind, Except.bind] at ran ⊢
      cases step : offerOne skip ctx write (cur, earlier) with
      | error => simp only [step] at ran; cases ran
      | ok made =>
        obtain ⟨next, firings⟩ := made
        simp only [step] at ran
        obtain ⟨next', step', moved, kept⟩ := offerOne_mixed edge skip quiet write same held step
        simp only [step']
        exact ih next next' firings moved kept ran
  exact general writes s s [] (.refl s) held ran

/-! ### An offer that ends in a refusal

The same holds where the offer fails, by an unevaluable condition or by an undecided contest: without the quiet items it
fails alike. -/

theorem evaluate_same_error (same : Same s t) {item : OpenItem} {trigger : ConditionTrigger} {failure : Failure}
    (ran : evaluateItem ctx item trigger s = .error failure) : evaluateItem ctx item trigger t = .error failure := by
  cases there : evaluateItem ctx item trigger t with
  | ok made =>
    have back : Same t s := by obtain ⟨_, _, rfl⟩ := same; exact ⟨_, _, rfl⟩
    obtain ⟨_, again, -⟩ := evaluate_same back (after := made.1) (fires := made.2) there
    rw [ran] at again; cases again
  | error other =>
    have reads : predicateHolds ctx t (homeScope t item) trigger.condition = predicateHolds ctx s (homeScope s item) trigger.condition := by
      obtain ⟨r, p, rfl⟩ := same
      unfold predicateHolds State.evalContext
      rw [show homeScope { s with reachIn := r, reporting := p } item = homeScope s item from rfl,
        visible_congr (s := s) (t := { s with reachIn := r, reporting := p }) rfl rfl]
    unfold evaluateItem at ran there
    rw [reads] at there
    cases seen : item.kind.view.conditional with
    | none => simp only [seen] at ran; cases ran
    | some detail =>
      simp only [seen, bind, Except.bind] at ran there
      cases value : predicateHolds ctx s (homeScope s item) trigger.condition with
      | error => simp only [value] at ran there; cases ran; cases there; rfl
      | ok value' =>
        simp only [value] at ran
        cases mode : ctx.program.options.conditionalRetrigger <;> simp only [mode] at ran <;> cases ran

theorem evaluations_drop_error (edge : ctx.program.options.conditionalRetrigger = .edge) (quiet : ItemKey → Bool) :
    ∀ (pairs : List (OpenItem × ConditionTrigger)) (cur cur' : State) (acc : List OpenItem), Same cur cur' →
      (∀ pair ∈ pairs, quiet pair.1.id = true → cur.openItems[pair.1.id]? = some pair.1 ∧ Accurate ctx cur pair.1 pair.2) →
      ∀ {failure}, evaluations ctx pairs (cur, acc) = .error failure →
        evaluations ctx (pairs.filter fun pair => !quiet pair.1.id) (cur', acc) = .error failure
  | [], cur, cur', acc, _, _, failure, ran => by cases ran
  | (item, trigger) :: rest, cur, cur', acc, same, each, failure, ran => by
    unfold evaluations at ran
    rw [List.foldlM_cons] at ran
    simp only [bind, Except.bind] at ran
    cases calm : quiet item.id with
    | true =>
      obtain ⟨stored, accurate⟩ := each _ (List.mem_cons_self ..) calm
      obtain ⟨next, step, moved⟩ := evaluate_accurate edge stored accurate
      simp only [step, pure, Except.pure] at ran
      have kept := evaluations_drop_error edge quiet rest next cur' acc (by
        obtain ⟨_, _, rfl⟩ := moved; obtain ⟨_, _, rfl⟩ := same; exact ⟨_, _, rfl⟩) (fun pair inside quiet_ => by
          obtain ⟨stored, accurate⟩ := each pair (List.mem_cons_of_mem _ inside) quiet_
          exact ⟨by obtain ⟨_, _, rfl⟩ := moved; exact stored, accurate.same moved⟩) ran
      simpa only [List.filter_cons, calm, Bool.not_true, Bool.false_eq_true, ite_false] using kept
    | false =>
      rw [List.filter_cons_of_pos (by simp [calm])]
      unfold evaluations
      rw [List.foldlM_cons]
      simp only [bind, Except.bind]
      cases step : evaluateItem ctx item trigger cur with
      | error => simp only [step] at ran; cases ran; simp only [evaluate_same_error same step]
      | ok made =>
        obtain ⟨next, fires⟩ := made
        simp only [step, pure, Except.pure] at ran
        obtain ⟨next', step', moved⟩ := evaluate_same same step
        obtain ⟨items, reads⟩ := evaluate_other step
        simp only [step', pure, Except.pure]
        exact evaluations_drop_error edge quiet rest next next' _ moved (fun pair inside quiet_ => by
          obtain ⟨stored, accurate⟩ := each pair (List.mem_cons_of_mem _ inside) quiet_
          exact ⟨(items _ fun same => by rw [same, calm] at quiet_; cases quiet_).trans stored, reads _ _ accurate⟩) ran

theorem offerOne_mixed_error (edge : ctx.program.options.conditionalRetrigger = .edge) [Std.TransCmp ctx.issuerOrder]
    (skip : OpenItem → Bool) (quiet : ItemKey → Bool) (write : WriteEvent) {cur cur' : State} (same : Same cur cur')
    (held : Quiet ctx quiet cur) {earlier : List OpenItem} {failure : Failure}
    (ran : offerOne skip ctx write (cur, earlier) = .error failure) :
    offerOne (fun item => skip item || quiet item.id) ctx write (cur', earlier) = .error failure := by
  have order : before ctx cur' = before ctx cur := by
    funext a b; unfold before; simp only [depth_same same]
  have sorted : ((writeCandidates ctx cur' write).filter fun offer => !(skip offer.1 || quiet offer.1.id)).mergeSort (before ctx cur') =
      (((writeCandidates ctx cur write).filter fun offer => !skip offer.1).mergeSort (before ctx cur)).filter
        fun offer => !quiet offer.1.id := by
    rw [order, candidates_same same, ← Laws.Hooks.mergeSort_filter (r := fun a b => compare a.1.id b.1.id = .lt)
      before_trans before_total (fun a => by simp [Std.ReflCmp.compare_self])
      (fun a b ab ba => by rw [Std.OrientedCmp.eq_swap (cmp := compare), ab] at ba; cases ba)
      ((candidates_sorted held.1).filter _), List.filter_filter]
    congr 2
    funext offer
    cases skip offer.1 <;> cases quiet offer.1.id <;> rfl
  have each : ∀ pair ∈ ((writeCandidates ctx cur write).filter fun offer => !skip offer.1).mergeSort (before ctx cur),
      quiet pair.1.id = true → cur.openItems[pair.1.id]? = some pair.1 ∧ Accurate ctx cur pair.1 pair.2 := fun pair inside calm => by
    obtain ⟨stored, condition⟩ := candidate_stored held.1 (List.mem_filter.mp (List.mem_mergeSort.mp inside)).1
    exact ⟨stored, held.2 _ _ _ calm stored condition⟩
  unfold offerOne at ran ⊢
  dsimp only at ran ⊢
  rw [sorted]
  cases folded : evaluations ctx (((writeCandidates ctx cur write).filter fun offer => !skip offer.1).mergeSort (before ctx cur)) (cur, []) with
  | error => simp only [folded] at ran; cases ran; simp only [evaluations_drop_error edge quiet _ cur cur' [] same each folded]
  | ok made =>
    obtain ⟨after, fires⟩ := made
    simp only [folded] at ran
    obtain ⟨after', folded', moved⟩ := evaluations_drop edge quiet _ cur cur' [] same each folded
    simp only [folded', contests_same moved]
    cases resolved : resolveContests ctx after earlier fires with
    | error => simp only [resolved] at ran ⊢; exact ran
    | ok outcome => simp only [resolved] at ran; cases ran

/-- **The mixed offer that fails**: leaving the quiet items out of an offer that fails leaves the same failure. -/
theorem offer_mixed_error (edge : ctx.program.options.conditionalRetrigger = .edge) [Std.TransCmp ctx.issuerOrder]
    (skip : OpenItem → Bool) (quiet : ItemKey → Bool) (writes : List WriteEvent) (held : Quiet ctx quiet s) {failure : Failure}
    (ran : offerBeside skip ctx writes s = .error failure) :
    offerBeside (fun item => skip item || quiet item.id) ctx writes s = .error failure := by
  rw [offerBeside_ones] at ran ⊢
  have general : ∀ (writes : List WriteEvent) (cur cur' : State) (earlier : List OpenItem), Same cur cur' → Quiet ctx quiet cur →
      writes.foldlM (fun from_ write => offerOne skip ctx write from_) (cur, earlier) = .error failure →
      writes.foldlM (fun from_ write => offerOne (fun item => skip item || quiet item.id) ctx write from_)
        (cur', earlier) = .error failure := by
    intro writes
    induction writes with
    | nil => intro cur cur' earlier _ _ ran; cases ran
    | cons write rest ih =>
      intro cur cur' earlier same held ran
      rw [List.foldlM_cons] at ran ⊢
      simp only [bind, Except.bind] at ran ⊢
      cases step : offerOne skip ctx write (cur, earlier) with
      | error => simp only [step] at ran; cases ran; simp only [offerOne_mixed_error edge skip quiet write same held step]
      | ok made =>
        obtain ⟨next, firings⟩ := made
        simp only [step] at ran
        obtain ⟨next', step', moved, kept⟩ := offerOne_mixed edge skip quiet write same held step
        simp only [step']
        exact ih next next' firings moved kept ran
  exact general writes s s [] (.refl s) held ran

/-- Two counts without zero entries that agree on every key are one. -/
theorem counted_ext {m n : Std.ExtTreeMap ReachKey Nat compare} (counts : ∀ key, m.getD key 0 = n.getD key 0)
    (one : ∀ key, key ∈ m → m.getD key 0 ≠ 0) (two : ∀ key, key ∈ n → n.getD key 0 ≠ 0) : m = n := by
  refine Std.ExtTreeMap.ext_getElem? fun key => ?_
  have count := counts key
  have first := one key
  have second := two key
  rw [Std.ExtTreeMap.mem_iff_isSome_getElem?] at first second
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?] at count first second
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?] at count
  cases a : m[key]? <;> cases b : n[key]? <;> simp_all

/-- **The reach index is not left open**: in two well-formed states that are `Same` every scope occurrence's entry is the
same, since the index counts what both hold (`WellFormed.reach`). Only the reports differ, which every step of `settle`
empties before its unit runs. -/
theorem reach_same (same : Same s t) (one : ReachCounted s) (two : ReachCounted t) (scope : ScopeOccurrenceId) :
    t.reachIn.getD scope ∅ = s.reachIn.getD scope ∅ := by
  have entries : t.reachEntries = s.reachEntries := by obtain ⟨_, _, rfl⟩ := same; rfl
  exact counted_ext (fun key => (two.count scope key).trans (entries ▸ (one.count scope key).symm)) (two.positive scope)
    (one.positive scope)

/-! ## A write out of reach is not seen, and one within reach is offered -/

variable {program : Program}

/-- The scope occurrences on the way up from one at depth `n`: `n + 1` distinct standing ones, none keyed longer. -/
theorem chain_of {scope : ScopeOccurrenceId} {n : Nat} (depth : Depth s scope n) (present : scope ∈ scopeIds s)
    (formed : WellFormed program s) :
    ∃ way : List ScopeOccurrenceId, way.length = n + 1 ∧ way.Nodup ∧ (∀ id ∈ way, id ∈ scopeIds s) ∧
      ∀ id ∈ way, id.segments.length ≤ n := by
  induction depth with
  | root => exact ⟨[State.root], rfl, by simp, by simpa using present, by simp [root_eq, ScopeOccurrenceId.ofSegments_segments]⟩
  | child entry parent n member link up ih =>
    obtain ⟨way, long, apart, stand, short⟩ := ih (Depth.present formed up)
    have own := (Depth.child entry parent n member link up).length
    refine ⟨entry.id :: way, by simp [long], List.nodup_cons.mpr ⟨fun inside => ?_, apart⟩, ?_, ?_⟩
    · have := short _ inside; omega
    · intro id inside
      rcases List.mem_cons.mp inside with rfl | inside
      · exact present
      · exact stand id inside
    · intro id inside
      rcases List.mem_cons.mp inside with rfl | inside
      · omega
      · have := short id inside; omega

/-- A standing scope occurrence's key is no longer than the scope occurrences are many. -/
theorem key_short (formed : WellFormed program s) {scope : ScopeOccurrenceId} (present : scope ∈ scopeIds s) :
    scope.segments.length < s.scopeMap.size := by
  obtain ⟨n, depth, -⟩ := depth_of formed present
  obtain ⟨way, long, apart, stand, -⟩ := chain_of depth present formed
  have := apart.length_le_of_subset stand
  have size : (scopeIds s).length = s.scopeMap.size := by
    rw [scopeIds, List.length_map, scopes_eq]
    unfold scopeList
    rw [List.length_map, Std.ExtTreeMap.length_toList]
  have := depth.length
  omega

/-- **A change of variables no walk up from `scope` reaches is not seen from `scope`.** The two walks take the same steps:
both stop at a called instance's root. -/
theorem visible_unwritten (formed : WellFormed program s) {owner scope : ScopeOccurrenceId} (present : scope ∈ scopeIds s)
    (scopes : t.scopeMap = s.scopeMap) (others : ∀ id, id ≠ owner → t.variables[id]? = s.variables[id]?)
    (outside : s.inSubtree owner scope = false) (reading : Program) :
    t.visible reading scope = s.visible reading scope := by
  have found : t.scopeOf? = s.scopeOf? := funext (scopeOf?_congr scopes)
  have shows : t.shows reading = s.shows reading := by funext id name; simp only [shows_eq, found]
  have called : t.calledRoot = s.calledRoot := by funext id; simp only [calledRoot_eq, found]
  obtain ⟨later, laterStart, laterZero, laterNone, laterStep⟩ := visible_go t reading
  obtain ⟨earlier, earlierStart, earlierZero, earlierNone, earlierStep⟩ := visible_go s reading
  have go : ∀ fuel bound current, fuel ≤ bound → s.climbsTo owner bound current = false →
      later fuel (some current) = earlier fuel (some current) := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _; rw [laterZero, earlierZero]
    | succ fuel ih =>
      intro bound current enough climbs
      obtain ⟨bound, rfl⟩ : ∃ b, bound = b + 1 := ⟨bound - 1, by omega⟩
      rw [climbsTo_succ] at climbs
      split at climbs
      · cases climbs
      · rename_i apart
        have own : t.variables[current]? = s.variables[current]? := others current fun same => apart (by simp [same])
        rw [laterStep, earlierStep]
        simp only [ownVariables_eq, Std.ExtTreeMap.getD_eq_getD_getElem?]
        rw [shows, called, found, own]
        congr 1
        split
        · rfl
        · rename_i open_
          rw [ite_eq_right open_] at climbs
          cases link : (s.scopeOf? current).bind (·.parent) with
          | none => cases fuel <;> simp [laterZero, earlierZero, laterNone, earlierNone]
          | some parent => rw [link] at climbs; exact ih bound parent (by omega) climbs
  rw [laterStart, earlierStart]
  have short := key_short formed present
  exact go _ (s.scopeMap.size + 1) scope (by omega) (by rw [← inSubtree_def]; exact outside)

/-! ## The write an item reads is offered to it -/


/-- An item's home scope occurrence stands. -/
theorem home_stands (formed : WellFormed program s) {item : OpenItem} (inside : item ∈ itemList s.openItems) :
    homeScope s item ∈ scopeIds s := by
  unfold homeScope State.ownScope
  cases found : s.localScope? (homeOwner item) with
  | none => exact formed.owned.itemScopes item inside
  | some scope =>
    obtain ⟨entry, member, named⟩ := localScope?_stands found
    exact List.mem_map.mpr ⟨entry, member, named⟩

/-- `t` is `s` but for the variables `owner` holds, the write log and the draft. -/
structure WroteAt (s t : State) (owner : ScopeOccurrenceId) : Prop where
  scopes : t.scopeMap = s.scopeMap
  owners : t.owners = s.owners
  items : t.openItems = s.openItems
  signals : t.queuedSignals = s.queuedSignals
  clock : t.logicalTimeMs = s.logicalTimeMs
  others : ∀ id, id ≠ owner → t.variables[id]? = s.variables[id]?

theorem WroteAt.home {owner : ScopeOccurrenceId} (wrote : WroteAt s t owner) (item : OpenItem) :
    homeScope t item = homeScope s item := by
  unfold homeScope State.ownScope State.localScope? State.ownedBy
  rw [wrote.owners, wrote.scopes]

theorem WroteAt.subtree {owner : ScopeOccurrenceId} (wrote : WroteAt s t owner) (over scope : ScopeOccurrenceId) :
    t.inSubtree over scope = s.inSubtree over scope := by
  have climbs : ∀ fuel scope, t.climbsTo over fuel scope = s.climbsTo over fuel scope := by
    intro fuel
    induction fuel with
    | zero => intro _; rw [climbsTo_zero, climbsTo_zero]
    | succ fuel ih =>
      intro scope
      rw [climbsTo_succ, climbsTo_succ]
      simp only [ih, calledRoot_eq, scopeOf?_congr wrote.scopes]
  rw [inSubtree_def, inSubtree_def, climbs, wrote.scopes]

theorem WroteAt.offers {ctx : Ctx} {owner : ScopeOccurrenceId} (wrote : WroteAt s t owner) (write : WriteEvent) (item : OpenItem) :
    offer ctx t write item = offer ctx s write item := by
  unfold offer
  simp only [wrote.home, wrote.subtree]

/-- The change is of the one variable `name` of `owner`. -/
def AloneAt (s t : State) (owner : ScopeOccurrenceId) (name : String) : Prop :=
  ∀ other, other ≠ name → (t.variables[owner]?).bind (·[other]?) = (s.variables[owner]?).bind (·[other]?)

/-- The condition reads the variable a write is of. -/
def Minds (trigger : ConditionTrigger) (write : WriteEvent) : Prop := Laws.IL.Holds (expressionReads trigger.condition) write.name

/-- **One write, one item.** A change of the variable `name` of `owner` leaves what an open Conditional item reads as it was,
or the item reads that name and every write of it to `owner` is offered the item: no filter stands, as admission refuses them
under `edge`, and an evaluation depends on no name its text does not declare. -/
theorem read_or_offered {ctx : Ctx} (declared : Laws.Hooks.Declared ctx) (formed : WellFormed program s) {item : OpenItem} (inside : item ∈ itemList s.openItems)
    {trigger : ConditionTrigger} (condition : itemCondition? ctx item = some trigger)
    (named : trigger.variableName = none) (events : trigger.variableEvents = []) {owner : ScopeOccurrenceId} {name : String}
    (wrote : WroteAt s t owner) (one : AloneAt s t owner name) :
    predicateHolds ctx t (homeScope t item) trigger.condition = predicateHolds ctx s (homeScope s item) trigger.condition ∨
      Laws.IL.Holds (expressionReads trigger.condition) name ∧ ∀ kind, offer ctx t { scope := owner, name, kind } item = some (item, trigger) := by
  cases reach : s.inSubtree owner (homeScope s item) with
  | true =>
    by_cases reads : Laws.IL.Holds (expressionReads trigger.condition) name
    · refine .inr ⟨reads, fun kind => ?_⟩
      rw [wrote.offers]
      unfold offer
      rw [condition]
      simp [passes, named, events, reach]
    refine .inl ?_
    have alike := Proofs.Concurrency.Equal.visible_sameAt (program := ctx.program) (base := homeScope s item) (names := expressionReads trigger.condition)
      (s := s) (s' := t) fun c seen => by
        cases seen with
        | scope _ => simp only [Proofs.Concurrency.Equal.Cell.Agree, wrote.scopes]
        | @binding at_ other _ held =>
          simp only [Proofs.Concurrency.Equal.Cell.Agree]
          by_cases same : at_ = owner
          · subst same; exact one other fun same => reads (same ▸ held)
          · rw [wrote.others at_ same]
    rw [wrote.home]
    have same : ctx.evaluate (t.evalContext ctx.program (homeScope s item)) trigger.condition =
        ctx.evaluate (s.evalContext ctx.program (homeScope s item)) trigger.condition := by
      have at_ := declared.expression (context := s.evalContext ctx.program (homeScope s item)) alike
      unfold State.evalContext at at_ ⊢
      rw [wrote.clock]
      exact at_
    unfold predicateHolds
    rw [same]
  | false =>
    refine .inl ?_
    rw [wrote.home]
    unfold predicateHolds State.evalContext
    rw [visible_unwritten formed (home_stands formed inside) wrote.scopes wrote.others reach, wrote.clock]

/-! ## The invariant inside a unit -/

/-- A write the unit logged and no stage offered yet, of a name the item's condition reads, is offered the item. -/
def Owed (ctx : Ctx) (s : State) (item : OpenItem) (trigger : ConditionTrigger) : Prop :=
  ∃ write ∈ s.writes.drop s.draft.offered, Minds trigger write ∧ offer ctx s write item = some (item, trigger)

/-- `child` is an Event Sub-Process whose start Event is `start`. -/
def StartOf (ctx : Ctx) (child : Element) (start : ElementId) : Prop :=
  ∃ header payload triggered, child.scope? = some (header, payload) ∧ ctx.eventStart payload = some triggered ∧
    startEvent? ctx header.id = some start

/-- `item` is `old`, perhaps under another kind: a job is one of the same phase, and a Conditional was one. -/
structure Alike (old item : OpenItem) : Prop where
  id : old.id = item.id
  site : old.site = item.site
  element : old.element = item.element
  scope : old.scope = item.scope
  job : ∀ detail, item.kind = .job detail → ∃ was, old.kind = .job was ∧ was.phase = detail.phase
  conditional : item.kind.view.conditional ≠ none → old.kind.view.conditional ≠ none

theorem Alike.refl (item : OpenItem) : Alike item item := ⟨rfl, rfl, rfl, rfl, fun detail kind => ⟨detail, kind, rfl⟩, fun met => met⟩

theorem Alike.trans {old item after : OpenItem} (one : Alike old item) (two : Alike item after) : Alike old after where
  id := one.id.trans two.id
  site := one.site.trans two.site
  element := one.element.trans two.element
  scope := one.scope.trans two.scope
  job detail kind := by
    obtain ⟨_, was, phase⟩ := two.job detail kind
    obtain ⟨before, is, phase'⟩ := one.job _ was
    exact ⟨before, is, phase'.trans phase⟩
  conditional := one.conditional ∘ two.conditional

/-- No boundary in `s` hangs on `id`. -/
def Unhung (s : State) (id : OccurrenceId) : Prop := ∀ item ∈ itemList s.openItems, item.site ≠ .boundary id

/-- `s` holds the occurrence `id` too, and `entry` keeps writes only where its entry there did. -/
def HeldIn (s : State) (id : OccurrenceId) (entry : HeldEntry) : Prop :=
  ∃ old, s.slots.heldMap[id]? = some old ∧ (old.writes = [] → entry.writes = [])

/-- What `t` holds `s` did, and no entry gained writes. -/
def HoldsOnly (s t : State) : Prop := ∀ (id : OccurrenceId) entry, t.slots.heldMap[id]? = some entry → HeldIn s id entry

theorem HoldsOnly.kept (same : t.slots.heldMap = s.slots.heldMap) : HoldsOnly s t := fun _ entry there => ⟨entry, same ▸ there, fun none_ => none_⟩

theorem HoldsOnly.of (same : t.slots = s.slots) : HoldsOnly s t := .kept (by rw [same])

theorem HoldsOnly.trans {u : State} (one : HoldsOnly s t) (two : HoldsOnly t u) : HoldsOnly s u := fun _ entry there =>
  have ⟨mid, between, second⟩ := two _ entry there
  have ⟨old, before, first⟩ := one _ mid between
  ⟨old, before, second ∘ first⟩

theorem HoldsOnly.absent (only : HoldsOnly s t) {id : OccurrenceId} (none_ : s.slots.heldMap[id]? = none) : t.slots.heldMap[id]? = none := by
  cases found : t.slots.heldMap[id]? with
  | none => rfl
  | some entry => obtain ⟨_, before, -⟩ := only id entry found; rw [none_] at before; cases before

/-- What `t` holds `s` did, or nothing of `t` hangs on it and it keeps no writes. -/
def Holds (s t : State) : Prop := ∀ (id : OccurrenceId) entry, t.slots.heldMap[id]? = some entry → HeldIn s id entry ∨ Unhung t id ∧ entry.writes = []

theorem HoldsOnly.holds (only : HoldsOnly s t) : Holds s t := fun id entry there => .inl (only id entry there)

/-- What `t` queues beyond `s` is firings of conditions; it tables every issue `s` does, and its items are `s`'s under other kinds. -/
structure Queues (s t : State) : Prop where
  signals : ∀ signal ∈ allSignals t, signal ∈ allSignals s ∨ ∃ key write, signal = .fire key (.condition write)
  tokens : ∀ token ∈ allQueuedTokens t, token ∈ allQueuedTokens s ∨ ∀ request, token ≠ .begin request
  tabled : ∀ issue : Issue, (s.issued[issue]?).isSome = true → (t.issued[issue]?).isSome = true
  items : ∀ item ∈ itemList t.openItems, ∃ old ∈ itemList s.openItems, Alike old item
  held : Holds s t
  /-- Nothing is held for the transaction alone. -/
  lasting : t.transients = s.transients

theorem Queues.same (signals : allSignals t = allSignals s) (tokens : allQueuedTokens t = allQueuedTokens s) (tabled : t.issued = s.issued)
    (items : t.openItems = s.openItems) (held : HoldsOnly s t := by exact .kept rfl)
    (lasting : t.transients = s.transients := by rfl) : Queues s t :=
  ⟨fun _ inside => .inl (signals ▸ inside), fun _ inside => .inl (tokens ▸ inside), fun _ found => tabled ▸ found,
    fun item inside => ⟨item, items ▸ inside, .refl item⟩, fun id entry there => .inl (held id entry there), lasting⟩

theorem tabled_insert (issued : Std.ExtTreeMap Issue ClaimSlot compare) (new : Issue) (slot : ClaimSlot) (issue : Issue)
    (found : (issued[issue]?).isSome = true) : ((issued.insert new slot)[issue]?).isSome = true := by
  rw [Std.ExtTreeMap.getElem?_insert]; split
  · rfl
  · exact found

/-- Issuing a key queues nothing. -/
theorem Queues.issues (signals : allSignals t = allSignals s) (tokens : allQueuedTokens t = allQueuedTokens s)
    (tabled : ∀ issue : Issue, (s.issued[issue]?).isSome = true → (t.issued[issue]?).isSome = true) (items : t.openItems = s.openItems)
    (held : HoldsOnly s t := by exact .kept rfl)
    (lasting : t.transients = s.transients := by rfl) : Queues s t :=
  ⟨fun _ inside => .inl (signals ▸ inside), fun _ inside => .inl (tokens ▸ inside), tabled,
    fun item inside => ⟨item, items ▸ inside, .refl item⟩, fun id entry there => .inl (held id entry there), lasting⟩

theorem Queues.trans {u : State} (one : Queues s t) (two : Queues t u) : Queues s u where
  signals signal inside := (two.signals signal inside).elim (one.signals signal) .inr
  tokens token inside := (two.tokens token inside).elim (one.tokens token) .inr
  tabled issue found := two.tabled issue (one.tabled issue found)
  items item inside := by
    obtain ⟨old, member, alike⟩ := two.items item inside
    obtain ⟨older, member, before⟩ := one.items old member
    exact ⟨older, member, before.trans alike⟩
  held id entry there := by
    rcases two.held id entry there with ⟨mid, between, second⟩ | free
    · rcases one.held id mid between with ⟨old, before, first⟩ | ⟨free, none_⟩
      · exact .inl ⟨old, before, second ∘ first⟩
      · refine .inr ⟨fun item inside at_ => ?_, second none_⟩
        obtain ⟨old, member, alike⟩ := two.items item inside
        exact free old member (alike.site.trans at_)
    · exact .inr free
  lasting := two.lasting.trans one.lasting

/-- Whether `element` is a Terminate End. -/
def Terminates (ctx : Ctx) (element : ElementId) : Prop :=
  ∃ header payload, (ctx.program.element? element).bind (·.event?) = some (header, payload) ∧ payload.role = .throw .terminate

/-- A phase whose job's run begins the element afresh (`Feature.Subscriptions.fireJob`). -/
def Reruns (phase : JobPhase) : Prop := (∃ flow, phase = .before flow) ∨ phase = .handler

/-- Whether an occurrence of `element` never waits held: its inputs are available in every context. -/
def Unheld (ctx : Ctx) (element : ElementId) : Prop := ∀ header payload, (ctx.program.element? element).bind (·.scope?) = some (header, payload) →
  ∀ context, ctx.evaluateMappings context payload.envelope.inputs ≠ .ok none

/-- **Which firings a stale condition may wait for, and which begins may be queued.** The walk holds for any choice. In stage
one a begin that carries writes is the only unit that leaves a stale condition, and only a Message start's does, whose input queues nothing
beside it; so an ordinary unit runs with no firing named and no begin carrying writes, which says that no condition is stale. -/
class Waits where
  /-- The items whose firing may withdraw a stale condition. -/
  may : ItemKey → Prop
  /-- Whether the running unit's own firings may withdraw one. -/
  carries : Prop
  /-- Where they may, they count. -/
  free : carries → ∀ key, may key
  /-- Whether a queued begin may carry writes. -/
  loads : Prop

/-- Every firing, and any begin. -/
@[reducible] def Waits.all : Waits := ⟨fun _ => True, True, fun _ _ => trivial, True⟩

/-- The firings of the items `may` names. -/
@[reducible] def Waits.only (may : ItemKey → Prop) (loads : Prop := False) : Waits := ⟨may, False, False.elim, loads⟩

section Moded
variable [Waits]

/-- What a queued signal says that no state is asked for (K, W and F in the README): a begin names no Terminate End, a write is one a stage
offers and the commit keeps, and a firing is a Conditional's or a broadcast Signal's; a delivery fires only as its input's first work. -/
structure Sorted (ctx : Ctx) (signal : Signal) : Prop where
  begins : ∀ request, signal = .begin request → ¬ Terminates ctx request.element ∧ (∀ id, request.reserved = some id → ¬ Terminates ctx id.element) ∧
    ∀ id, request.inner = some id → ¬ Terminates ctx id.element
  offered : ∀ scope writes writer, signal = .write scope writes writer → writer.offered = true ∧ writer.transients = []
  firing : ∀ key fired, signal = .fire key fired → (∃ write, fired = .condition write) ∨ ∃ firing, fired = .signal firing
  /-- A begin carries no offers, and writes only where its occurrence is never held. -/
  early : ∀ request, signal = .begin request → request.offers = [] ∧ (request.writes = [] ∨ Waits.loads ∧ Unheld ctx request.element ∧ request.reserved = none)
  /-- A raise carries no offers. -/
  bare : ∀ raised origin, signal = .raise raised origin → origin.offers = []

/-- The occurrence a queued completion or cancellation ends. -/
def Ends (signal : Signal) (id : OccurrenceId) : Prop := (∃ leave writes rule, signal = .complete id leave writes rule) ∨ signal = .cancel id

/-- A key whose issue, where this input made it, is tabled: so no later opening takes it. -/
def Tabled (s : State) (id : OccurrenceId) : Prop := ∀ unit index, id.ordinal = .fresh unit index → (s.issued[Issue.fresh unit index]?).isSome = true

/-- No open item of the occurrence `id` withdraws anything when it fires. -/
def Bare (ctx : Ctx) (s : State) (id : OccurrenceId) : Prop := ∀ item ∈ itemList s.openItems, item.id.occurrence = id → withdrawal ctx item = none

/-- What a queued completion or cancellation may name (C in the README). -/
def Endable (ctx : Ctx) (s : State) (id : OccurrenceId) : Prop := Tabled s id ∧ Bare ctx s id

/-- What a signal queued in `s` needs. -/
def Fits (ctx : Ctx) (s : State) (signal : Signal) : Prop := Sorted ctx signal ∧ ∀ id, Ends signal id → Endable ctx s id

/-- **What has begun, or is gone, may end**: an item that withdraws hangs on an unbegun reservation. -/
theorem endable_of (formed : WellFormed ctx.program s) {id : OccurrenceId} (issued : OccurrenceIssued s id)
    (begun : ∀ occurrence ∈ s.occurrences, occurrence.id = id → occurrence.begun = true) : Endable ctx s id := by
  refine ⟨fun unit index fresh => by rw [issued.2.2.2 unit index fresh]; rfl, fun item inside own => ?_⟩
  obtain ⟨occurrence, stands, named, -⟩ := formed.owned.itemOccurrences item inside
  have started := begun occurrence stands (named.trans own)
  have apart : Unbegun s item.id.occurrence → False := fun unbegun => by
    rw [unbegun occurrence stands named] at started; cases started
  cases none_ : withdrawal ctx item with
  | none => rfl
  | some withdraw =>
    exfalso
    unfold withdrawal at none_
    split at none_
    · exact apart (formed.attachedReserved item inside (by unfold OpenItem.attachedTo; simp [*]))
    · exact apart (formed.attachedReserved item inside (by unfold OpenItem.attachedTo; simp [*]))
    · cases isStart : (ctx.program.element? item.element).bind (·.start?) with
      | none => simp [isStart] at none_
      | some _ => exact apart (formed.typed item inside (by rw [isStart]; rfl)).1
    all_goals cases none_

theorem Endable.fewer {id : OccurrenceId} (endable : Endable ctx s id) (tabled : ∀ issue : Issue, (s.issued[issue]?).isSome = true → (t.issued[issue]?).isSome = true)
    (items : ∀ item ∈ itemList t.openItems, item ∈ itemList s.openItems ∨ withdrawal ctx item = none ∨ ¬ Tabled s item.id.occurrence) : Endable ctx t id :=
  ⟨fun unit index fresh => tabled _ (endable.1 unit index fresh), fun item inside own => (items item inside).elim (endable.2 item · own) fun other =>
    other.resolve_right fun new => new (own ▸ endable.1)⟩

theorem Endable.signal {id : OccurrenceId} (may : Endable ctx s id) (signal : Signal) : Endable ctx (s.signal signal) id := by
  rw [signal_eq]; exact ⟨may.1, may.2⟩

/-- **Once a fired item closes, its reservation may end**: an item that withdraws holds its reservation alone. -/
theorem endable_fired {g : OpenItem} (formed : WellFormed ctx.program s) (openG : g ∈ itemList s.openItems) : Endable ctx (s.closeItem g.id) g.id.occurrence := by
  obtain ⟨occurrence, stands, named, -⟩ := formed.owned.itemOccurrences g openG
  have issued : OccurrenceIssued s g.id.occurrence := named ▸ formed.issued.occurrences occurrence stands
  rw [closeItem_eq]
  refine ⟨fun unit index fresh => by dsimp only; rw [issued.2.2.2 unit index fresh]; rfl, fun item inside own => ?_⟩
  obtain ⟨key, at_⟩ := mem_itemList.mp inside
  dsimp only at at_
  rw [Std.ExtTreeMap.getElem?_erase] at at_
  split at at_
  · cases at_
  rename_i other
  have old : item ∈ itemList s.openItems := mem_itemList.mpr ⟨key, at_⟩
  have key_ := formed.distinct.items _ _ at_
  have alone : (∀ other ∈ itemList s.openItems, other.id.occurrence = item.id.occurrence → other = item) → False := fun alone => by
    have same := alone g openG own.symm
    exact other (by rw [same, key_]; exact Std.ReflCmp.compare_self)
  have attached : item.attachedTo.isSome = true → False := fun hangs => by
    obtain ⟨held, there, is, -⟩ := formed.owned.itemOccurrences item old
    exact alone (formed.claimed.attached item old hangs ⟨held, there, is, formed.attachedReserved item old hangs held there is⟩)
  cases none_ : withdrawal ctx item with
  | none => rfl
  | some withdraw =>
    exfalso
    unfold withdrawal at none_
    split at none_
    · exact attached (by unfold OpenItem.attachedTo; simp [*])
    · exact attached (by unfold OpenItem.attachedTo; simp [*])
    · cases isStart : (ctx.program.element? item.element).bind (·.start?) with
      | none => simp [isStart] at none_
      | some _ => exact alone (formed.typed item old (by rw [isStart]; rfl)).2.1
    all_goals cases none_

/-- Where a subscription may open: on a start, one an Event Sub-Process has, and beside another item there only where no Conditional is of the two;
on a boundary, one whose host is not held. -/
structure Room (ctx : Ctx) (s : State) (kind : OpenKind) (element : ElementId) (scope : ScopeOccurrenceId) (site : ItemSite) : Prop where
  starts : site = .start → ∃ child ∈ ctx.program.elements, StartOf ctx child element
  alone : site = .start → ∀ old ∈ itemList s.openItems, old.site = .start → old.scope = scope → old.element = element →
    kind.view.conditional = none ∧ old.kind.view.conditional = none
  unhung : ∀ host, site = .boundary host → s.slots.heldMap[host]? = none

/-- Elsewhere there is room for anything. -/
theorem Room.other {kind : OpenKind} {element : ElementId} {scope : ScopeOccurrenceId} {site : ItemSite}
    (apart : match site with | .start | .boundary _ => False | _ => True) : Room ctx s kind element scope site :=
  ⟨fun is => by subst is; exact apart.elim, fun is => by subst is; exact apart.elim, fun _ is => by subst is; exact apart.elim⟩

/-- What an item opened in `s` needs: none that withdraws takes a key a queued signal may name, and no job whose run begins its element stands at a Terminate End. -/
structure Opens (ctx : Ctx) (s : State) (item : OpenItem) : Prop where
  own : withdrawal ctx item = none ∨ ¬ Tabled s item.id.occurrence
  calm : ∀ detail, item.kind = .job detail → Reruns detail.phase → ¬ Terminates ctx item.element
  room : Room ctx s item.kind item.element item.scope item.site

theorem passive_start {item : OpenItem} : item.passive = true ↔ item.site = .start := by
  unfold OpenItem.passive ItemSite.passive ItemSite.siteView
  cases item.site <;> simp

/-- **What the closure's queues and open items hold** (C, F, G, J, K, S and W in the README). -/
structure Sorts (ctx : Ctx) (s : State) : Prop where
  signals : ∀ signal ∈ allSignals s, Fits ctx s signal
  stood : ∀ item ∈ itemList s.openItems, ∀ detail, item.kind = .job detail → Reruns detail.phase → ¬ Terminates ctx item.element
  undeferred : ∀ token ∈ allQueuedTokens s, ∀ request, token ≠ .begin request
  /-- An item on a start is on an Event Sub-Process's. -/
  starts : ∀ item ∈ itemList s.openItems, item.site = .start → ∃ child ∈ ctx.program.elements, StartOf ctx child item.element
  /-- A Conditional start stands alone. A Timer's need not: the next cycle's item is open beside the failed run's. -/
  single : ∀ item ∈ itemList s.openItems, ∀ other ∈ itemList s.openItems, item.site = .start → other.site = .start → other.scope = item.scope →
    other.element = item.element → item.kind.view.conditional ≠ none → other.id = item.id
  /-- No boundary hangs on a held occurrence. -/
  unhung : ∀ item ∈ itemList s.openItems, ∀ host, item.site = .boundary host → s.slots.heldMap[host]? = none
  /-- No variable is held for the transaction alone, so the commit drops none: every queued write's writer marks none (`Sorted.offered`). -/
  lasting : s.transients = []
  /-- A held entry keeps no writes: admission refuses start values where a start may hold (`Laws.AdmissionRegistry.heldSilent_of_admit`). -/
  silent : ∀ (id : OccurrenceId) entry, s.slots.heldMap[id]? = some entry → entry.writes = []

/-- Whether an item withdraws anything is read off its site and element. -/
theorem withdrawal_alike {a b : OpenItem} (site : a.site = b.site) (element : a.element = b.element) (none_ : withdrawal ctx a = none) :
    withdrawal ctx b = none := by
  unfold withdrawal at none_ ⊢
  rw [← site, ← element]
  split at none_ <;> simp_all

/-- `new`: the key of the one item opened, if any. -/
theorem Sorts.moves (sorts : Sorts ctx s) (new : Option ItemKey) (signals : ∀ signal ∈ allSignals t, signal ∈ allSignals s ∨ Fits ctx t signal)
    (tokens : ∀ token ∈ allQueuedTokens t, token ∈ allQueuedTokens s ∨ ∀ request, token ≠ .begin request)
    (tabled : ∀ issue : Issue, (s.issued[issue]?).isSome = true → (t.issued[issue]?).isSome = true) (held : Holds s t)
    (items : ∀ item ∈ itemList t.openItems, (∃ old ∈ itemList s.openItems, Alike old item) ∨ new = some item.id ∧ Opens ctx s item)
    (lasting : t.transients = s.transients := by rfl) : Sorts ctx t where
  signals signal inside := (signals signal inside).elim (fun old => by
    obtain ⟨sorted, ends⟩ := sorts.signals signal old
    refine ⟨sorted, fun id named => ⟨fun unit index fresh => tabled _ ((ends id named).1 unit index fresh), fun item open_ own => ?_⟩⟩
    rcases items item open_ with ⟨was, stood, alike⟩ | ⟨-, opens⟩
    · exact withdrawal_alike alike.site alike.element ((ends id named).2 was stood (by rw [alike.id]; exact own))
    · exact opens.own.resolve_right fun new => new (own ▸ (ends id named).1)) id
  stood item open_ detail kind phase := by
    rcases items item open_ with ⟨was, stood, alike⟩ | ⟨-, opens⟩
    · obtain ⟨before, kindW, phaseW⟩ := alike.job detail kind
      exact alike.element ▸ sorts.stood was stood before kindW (phaseW ▸ phase)
    · exact opens.calm detail kind phase
  undeferred token inside := (tokens token inside).elim (sorts.undeferred token) id
  starts item open_ at_ := by
    rcases items item open_ with ⟨was, stood, alike⟩ | ⟨-, opens⟩
    · exact alike.element ▸ sorts.starts was stood (alike.site.trans at_)
    · exact opens.room.starts at_
  single a insideA b insideB atA atB scope element met := by
    rcases items a insideA with ⟨was, stood, alike⟩ | ⟨newA, opens⟩ <;> rcases items b insideB with ⟨was', stood', alike'⟩ | ⟨newB, opens'⟩
    · exact alike'.id.symm.trans ((sorts.single was stood was' stood' (alike.site.trans atA) (alike'.site.trans atB)
        (alike'.scope.trans (scope.trans alike.scope.symm)) (alike'.element.trans (element.trans alike.element.symm)) (alike.conditional met)).trans alike.id)
    · exact absurd (opens'.room.alone atB was stood (alike.site.trans atA) (alike.scope.trans scope.symm) (alike.element.trans element.symm)).2 (alike.conditional met)
    · exact absurd (opens.room.alone atA was' stood' (alike'.site.trans atB) (alike'.scope.trans scope) (alike'.element.trans element)).1 met
    · exact Option.some.inj (newB.symm.trans newA)
  unhung item open_ host at_ := by
    cases found : t.slots.heldMap[host]? with
    | none => rfl
    | some entry =>
      rcases held host entry found with ⟨old, before, -⟩ | ⟨free, -⟩
      · rcases items item open_ with ⟨was, stood, alike⟩ | ⟨-, opens⟩
        · rw [sorts.unhung was stood host (alike.site.trans at_)] at before; cases before
        · rw [opens.room.unhung host at_] at before; cases before
      · exact absurd at_ (free item open_)
  lasting := lasting.trans sorts.lasting
  silent id entry found := by
    rcases held id entry found with ⟨old, before, keeps⟩ | ⟨-, none_⟩
    · exact keeps (sorts.silent id old before)
    · exact none_

/-- A condition's firing fits every state: it begins, writes and ends nothing. -/
theorem fire_fits (key : ItemKey) (write : Option WriteEvent) : Fits ctx s (.fire key (.condition write)) :=
  ⟨⟨fun _ same => (nomatch same), fun _ _ _ same => (nomatch same), fun _ _ same => by
      injection same with _ fired; exact .inl ⟨write, fired.symm⟩, fun _ same => (nomatch same), fun _ _ same => (nomatch same)⟩, fun _ named => named.elim (fun ⟨_, _, _, same⟩ => (nomatch same)) fun same => (nomatch same)⟩

/-- What queues nothing but conditions' firings and opens nothing keeps what the queues and the open items hold. -/
theorem Sorts.queues (sorts : Sorts ctx s) (queues : Queues s t) : Sorts ctx t :=
  sorts.moves none (fun signal inside => (queues.signals signal inside).imp_right fun ⟨_, _, is⟩ => is ▸ fire_fits _ _) queues.tokens queues.tabled queues.held
    (fun item inside => .inl (queues.items item inside)) queues.lasting

theorem Fits.write {scope : ScopeOccurrenceId} {writes : List (String × Value)} {writer : Writer} (offered : writer.offered = true ∧ writer.transients = []) : Fits ctx s (.write scope writes writer) :=
  ⟨⟨fun _ same => (nomatch same), fun _ _ _ same => by injection same with _ _ same; exact same ▸ offered, fun _ _ same => (nomatch same), fun _ same => (nomatch same), fun _ _ same => (nomatch same)⟩,
    fun _ named => named.elim (fun ⟨_, _, _, same⟩ => (nomatch same)) fun same => (nomatch same)⟩

theorem Fits.cancel {id : OccurrenceId} (endable : Endable ctx s id) : Fits ctx s (.cancel id) :=
  ⟨⟨fun _ same => (nomatch same), fun _ _ _ same => (nomatch same), fun _ _ same => (nomatch same), fun _ same => (nomatch same), fun _ _ same => (nomatch same)⟩,
    fun _ named => named.elim (fun ⟨_, _, _, same⟩ => (nomatch same)) fun same => by injection same with same; exact same ▸ endable⟩

theorem Fits.complete {id : OccurrenceId} {leave : Leave} {writes : _} {rule : _} (endable : Endable ctx s id) : Fits ctx s (.complete id leave writes rule) :=
  ⟨⟨fun _ same => (nomatch same), fun _ _ _ same => (nomatch same), fun _ _ same => (nomatch same), fun _ same => (nomatch same), fun _ _ same => (nomatch same)⟩,
    fun _ named => named.elim (fun ⟨_, _, _, same⟩ => by injection same with same; exact same ▸ endable) fun same => (nomatch same)⟩

theorem Fits.begins {request : BeginRequest} (element : ¬ Terminates ctx request.element) (reserved : ∀ id, request.reserved = some id → ¬ Terminates ctx id.element)
    (inner : ∀ id, request.inner = some id → ¬ Terminates ctx id.element := by nofun)
    (early : request.offers = [] ∧ (request.writes = [] ∨ Waits.loads ∧ Unheld ctx request.element ∧ request.reserved = none) := by exact ⟨rfl, .inl rfl⟩) : Fits ctx s (.begin request) :=
  ⟨⟨fun _ same => by injection same with same; exact same ▸ ⟨element, reserved, inner⟩, fun _ _ _ same => (nomatch same), fun _ _ same => (nomatch same),
      fun _ same => by injection same with same; exact same ▸ early, fun _ _ same => (nomatch same)⟩,
    fun _ named => named.elim (fun ⟨_, _, _, same⟩ => (nomatch same)) fun same => (nomatch same)⟩

/-- A signal that begins, writes, fires and ends nothing. -/
def Plain : Signal → Prop
  | .begin _ | .complete _ _ _ _ | .write _ _ _ | .cancel _ | .fire _ _ | .raise _ _ => False
  | .remove _ _ _ | .occur _ _ _ _ _ _ | .endInstance _ _ | .compensate _ _ _ _ _ | .compensationReady _ _ _ | .release _ => True

theorem Fits.plain {signal : Signal} (plain : Plain signal) : Fits ctx s signal := by
  refine ⟨⟨fun _ same => ?_, fun _ _ _ same => ?_, fun _ _ same => ?_, fun _ same => ?_, fun _ _ same => ?_⟩, fun _ named => ?_⟩
  all_goals first
    | (subst same; exact plain.elim)
    | (rcases named with ⟨_, _, _, rfl⟩ | rfl <;> exact plain.elim)

theorem Fits.raises {raised : Raised} {origin : Origin} (bare : origin.offers = [] := by rfl) : Fits ctx s (.raise raised origin) :=
  ⟨⟨fun _ same => (nomatch same), fun _ _ _ same => (nomatch same), fun _ _ same => (nomatch same), fun _ same => (nomatch same),
      fun _ _ same => by injection same with _ same; exact same ▸ bare⟩,
    fun _ named => named.elim (fun ⟨_, _, _, same⟩ => (nomatch same)) fun same => (nomatch same)⟩

/-- What fits one mode fits any that lets a begin carry writes where it does. -/
theorem Sorted.mode {one two : Waits} (loads : one.loads → two.loads) {signal : Signal} (sorted : @Sorted one ctx signal) : @Sorted two ctx signal :=
  @Sorted.mk two _ _ (@Sorted.begins one _ _ sorted) (@Sorted.offered one _ _ sorted) (@Sorted.firing one _ _ sorted)
    (fun request same => ⟨(@Sorted.early one _ _ sorted request same).1, (@Sorted.early one _ _ sorted request same).2.imp_right fun both => ⟨loads both.1, both.2⟩⟩)
    (@Sorted.bare one _ _ sorted)

/-- What a mode asks of a queued signal, apart from the state. -/
theorem Fits.mode {one two : Waits} (loads : one.loads → two.loads) {signal : Signal} (fits : @Fits one ctx s signal) : @Fits two ctx s signal :=
  ⟨Sorted.mode loads fits.1, fits.2⟩

theorem Fits.fires {key : ItemKey} {firing : _} : Fits ctx s (.fire key (.signal firing)) :=
  ⟨⟨fun _ same => (nomatch same), fun _ _ _ same => (nomatch same), fun _ _ same => by injection same with _ fired; exact .inr ⟨firing, fired.symm⟩, fun _ same => (nomatch same), fun _ _ same => (nomatch same)⟩,
    fun _ named => named.elim (fun ⟨_, _, _, same⟩ => (nomatch same)) fun same => (nomatch same)⟩

/-- Only an Event is a Terminate End. -/
theorem unterminated_of {element : ElementId} (other : (ctx.program.element? element).bind (·.event?) = none) : ¬ Terminates ctx element :=
  fun ⟨_, _, found, _⟩ => by rw [other] at found; cases found

theorem unterminated_scope {element : ElementId} (scope : ((ctx.program.element? element).bind (·.scope?)).isSome = true) : ¬ Terminates ctx element := by
  refine unterminated_of ?_
  cases found : ctx.program.element? element with
  | none => rfl
  | some is => rw [found] at scope; cases is <;> simp_all [Element.scope?, Element.event?]

theorem unterminated_start {element : ElementId} (start : ((ctx.program.element? element).bind (·.start?)).isSome = true) : ¬ Terminates ctx element := by
  refine unterminated_of ?_
  cases found : ctx.program.element? element with
  | none => rfl
  | some is => rw [found] at start; cases is <;> simp_all [Element.start?, Element.event?]

theorem unterminated_staged {element : ElementId} (staged : ctx.program.stagesInstances element = true) : ¬ Terminates ctx element := by
  refine unterminated_of ?_
  unfold Program.stagesInstances at staged
  cases found : ctx.program.element? element with
  | none => rfl
  | some is => rw [found] at staged; cases is <;> simp_all [Element.envelope?, Element.event?]

theorem unterminated_boundary (apart : ∀ id, (ctx.program.element? id).isSome = true → ctx.program.boundary? id = none) {id : ElementId} {found : Element × Boundary}
    (is : ctx.program.boundary? id = some found) : ¬ Terminates ctx found.2.id := by
  refine unterminated_of ?_
  rw [(Laws.IL.boundary?_boundaryOf is).2]
  cases there : ctx.program.element? id with
  | none => rfl
  | some _ => rw [apart id (by rw [there]; rfl)] at is; cases is

/-- Where nothing is queued and the one new item is one that may open. -/
theorem Sorts.adds (sorts : Sorts ctx s) (new : ItemKey) (signals : allSignals t = allSignals s) (tokens : allQueuedTokens t = allQueuedTokens s)
    (tabled : ∀ issue : Issue, (s.issued[issue]?).isSome = true → (t.issued[issue]?).isSome = true) (held : t.slots.heldMap = s.slots.heldMap)
    (items : ∀ item ∈ itemList t.openItems, item ∈ itemList s.openItems ∨ item.id = new ∧ Opens ctx s item)
    (lasting : t.transients = s.transients := by rfl) : Sorts ctx t :=
  sorts.moves (some new) (fun _ inside => .inl (signals ▸ inside)) (fun _ inside => .inl (tokens ▸ inside)) tabled (fun _ entry there => .inl ⟨entry, held ▸ there, id⟩) (fun item inside =>
    (items item inside).imp (fun old => ⟨item, old, .refl item⟩) fun ⟨is, opens⟩ => ⟨is ▸ rfl, opens⟩) lasting

/-- **A signal that fits, queued.** -/
theorem Sorts.signal (sorts : Sorts ctx s) {signal : Signal} (fits : Fits ctx s signal) : Sorts ctx (s.signal signal) := by
  rw [signal_eq]
  exact sorts.moves none (fun _ inside => (List.mem_append.mp (allSignals_append s _ ▸ inside)).imp_right fun new => by
      obtain rfl := List.mem_singleton.mp new; exact fits)
    (fun _ => .inl) (fun _ found => found) (fun _ entry there => .inl ⟨entry, there, id⟩) fun item inside => .inl ⟨item, inside, .refl item⟩

/-- What only takes from the queues and the open items. -/
theorem Queues.fewer (signals : ∀ signal ∈ allSignals t, signal ∈ allSignals s) (tokens : ∀ token ∈ allQueuedTokens t, token ∈ allQueuedTokens s)
    (tabled : t.issued = s.issued) (items : ∀ item ∈ itemList t.openItems, item ∈ itemList s.openItems)
    (held : HoldsOnly s t)
    (lasting : t.transients = s.transients := by rfl) : Queues s t :=
  ⟨fun _ inside => .inl (signals _ inside), fun _ inside => .inl (tokens _ inside), fun _ found => tabled ▸ found,
    fun item inside => ⟨item, items item inside, .refl item⟩, fun id entry there => .inl (held id entry there), lasting⟩

theorem Sorts.taken (sorts : Sorts ctx s) (signals : ∀ signal ∈ allSignals t, signal ∈ allSignals s) (tokens : ∀ token ∈ allQueuedTokens t, token ∈ allQueuedTokens s)
    (tabled : t.issued = s.issued) (items : ∀ item ∈ itemList t.openItems, item ∈ itemList s.openItems)
    (held : HoldsOnly s t := by exact .kept rfl)
    (lasting : t.transients = s.transients := by rfl) : Sorts ctx t :=
  sorts.queues (.fewer signals tokens tabled items held lasting)

/-- `t` only takes from what `s` has queued and open. -/
structure Shrinks (s t : State) : Prop where
  signals : ∀ signal ∈ allSignals t, signal ∈ allSignals s
  tokens : ∀ token ∈ allQueuedTokens t, token ∈ allQueuedTokens s
  issued : t.issued = s.issued
  items : ∀ item ∈ itemList t.openItems, item ∈ itemList s.openItems
  held : HoldsOnly s t
  lasting : t.transients = s.transients

theorem Shrinks.refl (s : State) : Shrinks s s := ⟨fun _ => id, fun _ => id, rfl, fun _ => id, .of rfl, rfl⟩

theorem Shrinks.trans {u : State} (one : Shrinks s t) (two : Shrinks t u) : Shrinks s u :=
  ⟨fun _ inside => one.signals _ (two.signals _ inside), fun _ inside => one.tokens _ (two.tokens _ inside), two.issued.trans one.issued,
    fun _ inside => one.items _ (two.items _ inside), one.held.trans two.held, two.lasting.trans one.lasting⟩

theorem Shrinks.sorts (less : Shrinks s t) (sorts : Sorts ctx s) : Sorts ctx t := sorts.taken less.signals less.tokens less.issued less.items less.held less.lasting

/-- What the queue facts read of a state. -/
theorem Sorts.same (sorts : Sorts ctx s) (signals : allSignals t = allSignals s) (tokens : allQueuedTokens t = allQueuedTokens s) (issued : t.issued = s.issued)
    (items : t.openItems = s.openItems) (held : HoldsOnly s t := by exact .kept rfl)
    (lasting : t.transients = s.transients := by rfl) : Sorts ctx t :=
  Shrinks.sorts ⟨fun _ inside => signals ▸ inside, fun _ inside => tokens ▸ inside, issued, fun _ inside => items ▸ inside, held, lasting⟩ sorts

theorem Endable.same {id : OccurrenceId} (may : Endable ctx s id) (issued : t.issued = s.issued) (items : t.openItems = s.openItems) : Endable ctx t id :=
  ⟨fun unit index fresh => issued ▸ may.1 unit index fresh, fun item inside => may.2 item (items ▸ inside)⟩

theorem Shrinks.ends (less : Shrinks s t) {id : OccurrenceId} (endable : Endable ctx s id) : Endable ctx t id :=
  endable.fewer (fun _ found => less.issued ▸ found) fun _ inside => .inl (less.items _ inside)

theorem held_within (within : SlotsWithin s t) : HoldsOnly s t := fun _ entry found => ⟨entry, within.held _ entry found, id⟩

/-- Neither removal touches what the transaction alone holds. -/
theorem clearInside_transients {le : Issue → Issue → Bool} (s : State) (scope : ScopeOccurrenceId) (keep : List OccurrenceId := []) :
    (s.clearInside le scope keep).transients = s.transients := by
  unfold State.clearInside; rfl

theorem leaveScope_transients {le : Issue → Issue → Bool} (s : State) (scope : ScopeOccurrenceId) :
    (s.leaveScope le scope).transients = s.transients := by
  unfold State.leaveScope State.clearInside; rfl

/-- What a clearing keeps was there. -/
theorem clear_shrinks {program : Program} {le : Issue → Issue → Bool} (formed : WellFormed program s) {scope : ScopeOccurrenceId} (present : scope ∈ scopeIds s)
    (keep : List OccurrenceId) : Shrinks s (s.clearInside le scope keep) :=
  have cleared := clearInside_cleared (le := le) formed present keep
  ⟨fun _ inside => by rw [allSignals_clearInside] at inside; exact inside, fun _ inside => ((cleared.tokens _).mp inside).1, clearInside_issued s scope keep,
    fun _ inside => ((cleared.items _).mp inside).1, held_within cleared.slots, clearInside_transients s scope keep⟩

theorem leave_shrinks {program : Program} {le : Issue → Issue → Bool} (formed : WellFormed program s) {scope : ScopeOccurrenceId} (present : scope ∈ scopeIds s) :
    Shrinks s (s.leaveScope le scope) :=
  have left := leaveScope_left (le := le) formed present
  ⟨fun _ inside => by
      have same : allSignals (s.leaveScope le scope) = allSignals (s.clearInside le scope) := by unfold State.leaveScope; rfl
      rw [same, allSignals_clearInside] at inside; exact inside,
    fun _ inside => ((left.tokens _).mp inside).1, leaveScope_issued s scope, fun _ inside => ((left.items _).mp inside).1,
    held_within left.slots, leaveScope_transients s scope⟩

/-- Nothing is tabled under the key a reservation takes. -/
theorem untabled_reserve (issuer : Laws.State.IssuerFresh s) (element : ElementId) (scope : ScopeOccurrenceId) (role : ActivationRole) (continuation : Continuation)
    (released : Option FlowSource) : ¬ Tabled s (s.reserve element scope role continuation released).2.id := fun tabled => by
  obtain ⟨slot, at_⟩ := Option.isSome_iff_exists.mp (tabled s.issuing s.issueNext rfl)
  exact absurd (issuer.below _ _ at_) (Nat.lt_irrefl _)

/-- A job created under a suspended definition keeps its phase, and nothing becomes a job by being created. -/
theorem created_job {suspended : JobDefinitionRef → Bool} {element : ElementId} {kind : OpenKind} {detail : JobDetail}
    (is : kind.created suspended element = .job detail) : ∃ was, kind = .job was ∧ was.phase = detail.phase := by
  cases kind with
  | job was =>
    obtain ⟨made, same, phase⟩ := created_job_kind suspended element was
    rw [same] at is; cases is
    exact ⟨was, rfl, phase.symm⟩
  | timer armed =>
    have none_ : (OpenKind.timer armed).view.job = none := by cases open_ : armed.incidentOpen <;> simp [OpenKind.view, open_]
    rw [OpenKind.created, none_, timer_view] at is
    dsimp only at is
    unfold OpenKind.createdTimer at is
    repeat' split at is
    all_goals cases is
  | _ => cases is

/-- An item that waits for a variable waits for nothing else. -/
theorem conditional_alone (kind : OpenKind) : kind.view.conditional = none ∨
    kind.view.timer = none ∧ kind.view.effect = none ∧ kind.view.incident = none ∧ kind.view.userTask = none := by
  cases kind with
  | conditional detail => exact .inr ⟨rfl, rfl, rfl, rfl⟩
  | timer detail => left; unfold OpenKind.view; dsimp only; split <;> rfl
  | job detail => left; unfold OpenKind.view; dsimp only; split <;> rfl
  | _ => exact .inl rfl

theorem timed_plain {kind : OpenKind} (timed : kind.view.timer.isSome = true) : kind.view.conditional = none :=
  (conditional_alone kind).resolve_right fun none_ => by rw [none_.1] at timed; cases timed

/-- What an opener makes of a kind that waits for no variable waits for none. -/
theorem created_plain {kind : OpenKind} (plain : kind.view.conditional = none) (suspended : JobDefinitionRef → Bool) (element : ElementId) :
    (kind.created suspended element).view.conditional = none := by
  unfold OpenKind.created OpenKind.createdJob OpenKind.createdTimer
  repeat' split
  all_goals first
    | exact plain
    | (rename_i detail _ _ _ _; cases detail with | mk => unfold OpenKind.view; split <;> rfl)
    | (unfold OpenKind.view; dsimp only; split <;> rfl)

/-- **An item put up for a reservation just made**: its key is new, so no queued signal names it. -/
theorem Sorts.puts (sorts : Sorts ctx s) (issuer : Laws.State.IssuerFresh s) (element : ElementId) (scope : ScopeOccurrenceId) (role : ActivationRole)
    (continuation : Continuation) (released : Option FlowSource) {item : OpenItem} {held : Occurrence} {next : Nat} {table : _}
    (own : item.id.occurrence = (s.reserve element scope role continuation released).2.id)
    (room : Room ctx s item.kind item.element item.scope item.site)
    (before : ∀ detail, item.kind = .job detail → Reruns detail.phase → ¬ Terminates ctx item.element)
    (grow : ∀ issue : Issue, ((s.reserve element scope role continuation released).1.issued[issue]?).isSome = true → (table[issue]?).isSome = true) :
    Sorts ctx (State.putItem { (s.reserve element scope role continuation released).1 with issueNext := next, issued := table } item held) := by
  have reserves := reserve_reserves s element scope role continuation released
  rw [putItem_eq]
  refine sorts.moves (some item.id) (fun _ inside => .inl (reserves.signals ▸ inside)) (fun _ inside => .inl (reserves.tokens ▸ inside))
    (fun issue found => grow issue (tabled_insert _ _ _ _ (tabled_insert _ _ _ _ found))) (HoldsOnly.holds (.kept rfl)) fun x inside => ?_
  obtain ⟨key, at_⟩ := mem_itemList.mp inside
  dsimp only at at_
  rw [Std.ExtTreeMap.getElem?_insert] at at_
  split at at_
  · cases at_
    exact .inr ⟨rfl, .inr (own ▸ untabled_reserve issuer element scope role continuation released), before, room⟩
  · rw [reserves.itemMap.1] at at_
    exact .inl ⟨x, mem_itemList.mpr ⟨key, at_⟩, .refl x⟩

/-- **A subscription opened.** -/
theorem Sorts.opened (sorts : Sorts ctx s) (issuer : Laws.State.IssuerFresh s) {kind : OpenKind} (element : ElementId) (scope : ScopeOccurrenceId) (site : ItemSite)
    (released : Option FlowSource) (room : Room ctx s kind element scope site) (idle : ∀ detail, kind = .job detail → Reruns detail.phase → ¬ Terminates ctx element) :
    Sorts ctx (s.openSubscription kind element scope site released).1 := by
  rw [openSubscription_eq s kind element scope site released]
  refine sorts.puts issuer element scope site.role .flow released rfl
    ⟨room.starts, fun at_ old inside is lies on => (room.alone at_ old inside is lies on).imp_left (created_plain · _ _), room.unhung⟩ (fun detail is phase => ?_) fun _ found => tabled_insert _ _ _ _ (tabled_insert _ _ _ _ found)
  obtain ⟨was, kindW, same⟩ := created_job is
  exact idle was kindW (same ▸ phase)

/-- What may end may end behind an opening: the item opened takes a key of its own. -/
theorem opened_ends (issuer : Laws.State.IssuerFresh s) {kind : OpenKind} (element : ElementId) (scope : ScopeOccurrenceId) (site : ItemSite)
    (released : Option FlowSource) {id : OccurrenceId} (may : Endable ctx s id) : Endable ctx (s.openSubscription kind element scope site released).1 id := by
  rw [openSubscription_eq s kind element scope site released]
  have reserves := reserve_reserves s element scope site.role .flow released
  rw [putItem_eq]
  refine may.fewer (fun issue found => tabled_insert _ _ _ _ (tabled_insert _ _ _ _ (tabled_insert _ _ _ _ (tabled_insert _ _ _ _ found)))) fun x inside => ?_
  obtain ⟨key, at_⟩ := mem_itemList.mp inside
  dsimp only at at_
  rw [Std.ExtTreeMap.getElem?_insert] at at_
  split at at_
  · cases at_
    exact .inr (.inr (untabled_reserve issuer element scope site.role .flow released))
  · rw [reserves.itemMap.1] at at_
    exact .inl (mem_itemList.mpr ⟨key, at_⟩)

/-- An offer's mark is nothing the queue facts read. -/
theorem Sorts.marked (sorts : Sorts ctx s) (offered : Nat) : Sorts ctx { s with draft := { s.draft with offered } } :=
  sorts.same rfl rfl rfl rfl

/-- **What a unit keeps of every open Conditional item**: it is accurate, owed a write, awaiting the running begin's own
evaluation (`awaits`: `opensItem`, the items a begin's offer skips and its first evaluation reads), or withdrawn by a fire (`doomed`, which reads the open items, the scope occurrences and the queue). -/
structure Upkept (ctx : Ctx) (awaits : OpenItem → Prop) (doomed : State → OpenItem → Prop) (s : State) : Prop where
  bound : s.draft.offered ≤ s.writes.length
  each : ∀ item ∈ itemList s.openItems, ∀ trigger, itemCondition? ctx item = some trigger →
    Accurate ctx s item trigger ∨ Owed ctx s item trigger ∨ awaits item ∨ doomed s item
  sorts : Sorts ctx s

/-- **What wakes a condition is a write of a name it reads**: no condition the program declares filters its writes
(`Admission.Subscriptions` refuses a filter under `edge`), and no evaluation reads a name its text does not declare. -/
structure NamesDecide (ctx : Ctx) : Prop where
  unfiltered : ∀ element trigger, conditionOf? ctx element = some trigger → trigger.variableName = none ∧ trigger.variableEvents = []
  declared : Laws.Hooks.Declared ctx

/-- **A logged change of one scope occurrence's variables keeps the invariant**: an item that reads it is owed it. -/
theorem Upkept.wrote {ctx : Ctx} {awaits : OpenItem → Prop} {doomed : State → OpenItem → Prop} (kept : Upkept ctx awaits doomed s)
    (formed : WellFormed program s) (plain : NamesDecide ctx) {owner : ScopeOccurrenceId} {name : String} {kind : VariableEvent}
    (wrote : WroteAt s t owner) (one : AloneAt s t owner name) (logged : t.writes = s.writes ++ [{ scope := owner, name, kind }])
    (drafted : t.draft.offered = s.draft.offered) (still : ∀ item, doomed s item → doomed t item) (queues : Queues s t) :
    Upkept ctx awaits doomed t := by
  obtain ⟨bound, each, sorts⟩ := kept
  refine ⟨by rw [logged, drafted, List.length_append]; omega, fun item inside trigger condition => ?_, sorts.queues queues⟩
  rw [wrote.items] at inside
  have pending : t.writes.drop t.draft.offered = s.writes.drop s.draft.offered ++ [{ scope := owner, name, kind }] := by
    rw [logged, drafted, List.drop_append_of_le_length bound]
  obtain ⟨named, events⟩ := plain.unfiltered _ _ condition
  rcases read_or_offered plain.declared formed inside condition named events wrote one with same | ⟨minds, offered⟩
  · rcases each item inside trigger condition with (other | ⟨detail, value, has, last, reads⟩) | ⟨write, waits, to⟩ | awaited | doom
    · exact .inl (.inl other)
    · exact .inl (.inr ⟨detail, value, has, last, same.trans reads⟩)
    · exact .inr (.inl ⟨write, by rw [pending]; exact List.mem_append_left _ waits, by rw [wrote.offers]; exact to⟩)
    · exact .inr (.inr (.inl awaited))
    · exact .inr (.inr (.inr (still item doom)))
  · exact .inr (.inl ⟨{ scope := owner, name, kind }, by rw [pending]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl), minds, offered kind⟩)

theorem setVariable_wrote (s : State) (owner : ScopeOccurrenceId) (name : String) (value : Value) :
    WroteAt s (s.setVariable owner name value) owner := by
  rw [setVariable_eq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun id apart => ?_⟩
  dsimp only
  rw [Std.ExtTreeMap.getElem?_insert]
  exact ite_eq_right fun same => apart (Std.LawfulEqCmp.eq_of_compare same).symm

theorem removeVariable_wrote (s : State) (owner : ScopeOccurrenceId) (name : String) :
    WroteAt s (s.removeVariable owner name) owner := by
  unfold State.removeVariable
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun id apart => ?_⟩
  dsimp only
  rw [Std.ExtTreeMap.getElem?_modify]
  exact ite_eq_right fun same => apart (Std.LawfulEqCmp.eq_of_compare same).symm

theorem setVariable_alone (s : State) (owner : ScopeOccurrenceId) (name : String) (value : Value) :
    AloneAt s (s.setVariable owner name value) owner name := by
  intro other differ
  rw [setVariable_eq]
  dsimp only
  rw [Std.ExtTreeMap.getElem?_insert_self, Option.bind_some, Std.ExtTreeMap.getElem?_insert,
    ite_eq_right fun same => differ (Std.LawfulEqCmp.eq_of_compare same).symm, Std.ExtTreeMap.getD_eq_getD_getElem?]
  cases s.variables[owner]? <;> simp

theorem removeVariable_alone (s : State) (owner : ScopeOccurrenceId) (name : String) :
    AloneAt s (s.removeVariable owner name) owner name := by
  intro other differ
  unfold State.removeVariable
  dsimp only
  rw [Std.ExtTreeMap.getElem?_modify, ite_eq_left (Std.ReflCmp.compare_self)]
  cases s.variables[owner]? with
  | none => rfl
  | some held =>
    simp only [Option.map_some, Option.bind_some]
    rw [Std.ExtTreeMap.getElem?_erase, ite_eq_right fun same => differ (Std.LawfulEqCmp.eq_of_compare same).symm]

/-- **Control: a write no stage will offer breaks the invariant.** Where an item reads the change and the log is as before,
only the other arms are left, so `logged` is no idle premise (`State.setUnoffered`). -/
theorem unlogged_owes_nothing {ctx : Ctx} {item : OpenItem} {trigger : ConditionTrigger}
    (all : s.draft.offered = s.writes.length) : ¬ Owed ctx s item trigger := by
  rintro ⟨write, waits, -⟩
  rw [all, List.drop_length] at waits
  cases waits

/-! ## An offer pays what the unit owes -/

/-- `t` is `s` with items of other kinds under the same identifiers, and other queues, journals and reach reports: what an
offer leaves of what conditions and offers read. -/
structure Requeues (s t : State) : Prop where
  scopes : t.scopeMap = s.scopeMap
  owners : t.owners = s.owners
  variables : t.variables = s.variables
  clock : t.logicalTimeMs = s.logicalTimeMs
  writes : t.writes = s.writes
  offered : t.draft.offered = s.draft.offered
  queued : ∀ signal ∈ allSignals s, signal ∈ allSignals t
  items : ∀ id : ItemKey, ∃ kind : OpenItem → OpenKind,
    t.openItems[id]? = (s.openItems[id]?).map fun (item : OpenItem) => { item with kind := kind item }

/-- `Requeues` that queues no signal but a condition's firing: an offer's. -/
structure Rekinds (s t : State) : Prop extends Requeues s t where
  queues : Queues s t

theorem Sorts.rekinds (sorts : Sorts ctx s) (same : Rekinds s t) : Sorts ctx t := sorts.queues same.queues

instance : Coe (Rekinds s t) (Requeues s t) := ⟨Rekinds.toRequeues⟩

theorem Rekinds.refl (s : State) : Rekinds s s :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, fun id => ⟨(·.kind), by cases s.openItems[id]? <;> rfl⟩⟩, .same rfl rfl rfl rfl⟩

theorem Rekinds.trans {u : State} (one : Rekinds s t) (two : Rekinds t u) : Rekinds s u where
  scopes := two.scopes.trans one.scopes
  owners := two.owners.trans one.owners
  variables := two.variables.trans one.variables
  clock := two.clock.trans one.clock
  writes := two.writes.trans one.writes
  offered := two.offered.trans one.offered
  queued := fun signal inside => two.queued signal (one.queued signal inside)
  items := fun id => by
    obtain ⟨first, a⟩ := one.items id
    obtain ⟨second, b⟩ := two.items id
    refine ⟨fun item => second { item with kind := first item }, ?_⟩
    rw [b, a]; cases s.openItems[id]? <;> rfl
  queues := one.queues.trans two.queues

theorem rekind_requeues (s : State) (id : ItemKey) (kind : OpenKind) : Requeues s (s.rekindItem id kind) := by
  rw [rekindItem_eq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, fun k => ⟨fun item => if compare id k = .eq then kind else item.kind, ?_⟩⟩
  dsimp only
  rw [Std.ExtTreeMap.getElem?_modify]
  split
  · rename_i same
    rw [Std.LawfulEqCmp.eq_of_compare same]
  · cases s.openItems[k]? <;> rfl

/-- An item rekinded to no job's kind, and to a Conditional's only from one. -/
theorem rekind_rekinds (s : State) (id : ItemKey) (kind : OpenKind) (apart : ∀ detail, kind ≠ .job detail)
    (was : ∀ old, s.openItems[id]? = some old → kind.view.conditional ≠ none → old.kind.view.conditional ≠ none) : Rekinds s (s.rekindItem id kind) := by
  refine ⟨rekind_requeues s id kind, ?_⟩
  rw [rekindItem_eq]
  refine ⟨fun _ => .inl, fun _ => .inl, fun _ found => found, fun item inside => ?_, HoldsOnly.holds (.kept rfl), rfl⟩
  obtain ⟨key, at_⟩ := mem_itemList.mp inside
  dsimp only at at_
  rw [Std.ExtTreeMap.getElem?_modify] at at_
  split at at_
  · rename_i same
    obtain rfl := Std.LawfulEqCmp.eq_of_compare same
    obtain ⟨old, stored, rfl⟩ := Option.map_eq_some_iff.mp at_
    exact ⟨old, mem_itemList.mpr ⟨_, stored⟩, rfl, rfl, rfl, rfl, fun detail job => absurd job (apart detail), was old stored⟩
  · exact ⟨item, mem_itemList.mpr ⟨key, at_⟩, .refl item⟩

theorem signal_requeues (u : State) (signal : Signal) : Requeues u (u.signal signal) := by
  rw [signal_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => (allSignals_append u _).symm ▸ List.mem_append_left _ inside,
    fun id => ⟨(·.kind), by cases u.openItems[id]? <;> rfl⟩⟩

theorem fire_rekinds (u : State) (key : ItemKey) (write : Option WriteEvent) : Rekinds u (u.signal (.fire key (.condition write))) :=
  ⟨signal_requeues u _, by
    rw [signal_eq]
    exact ⟨fun _ inside => (List.mem_append.mp (allSignals_append u _ ▸ inside)).imp_right fun new => ⟨key, write, List.mem_singleton.mp new⟩,
      fun _ => .inl, fun _ found => found, fun item inside => ⟨item, inside, .refl item⟩, HoldsOnly.holds (.kept rfl), rfl⟩⟩

theorem evaluate_rekinds {item : OpenItem} {trigger : ConditionTrigger} {fires : Bool}
    (was : ∀ old, s.openItems[item.id]? = some old → item.kind.view.conditional ≠ none → old.kind.view.conditional ≠ none)
    (ran : evaluateItem ctx item trigger s = .ok (t, fires)) : Rekinds s t := by
  unfold evaluateItem at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals cases ran
  all_goals first | exact .refl s | exact rekind_rekinds s _ _ nofun fun old stored _ => was old stored (by simp [*])

/-- An evaluation leaves every Conditional one. -/
theorem evaluate_conditional {item : OpenItem} {trigger : ConditionTrigger} {fires : Bool} (ran : evaluateItem ctx item trigger s = .ok (t, fires))
    {id : ItemKey} {after : OpenItem} (at_ : t.openItems[id]? = some after)
    (was : ∀ old, s.openItems[id]? = some old → old.kind.view.conditional ≠ none) : after.kind.view.conditional ≠ none := by
  unfold evaluateItem at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals cases ran
  all_goals first
    | exact was after at_
    | (rw [rekindItem_eq] at at_; dsimp only at at_
       rw [Std.ExtTreeMap.getElem?_modify] at at_
       split at at_
       · obtain ⟨old, -, rfl⟩ := Option.map_eq_some_iff.mp at_; exact nofun
       · exact was after at_)

/-- `was`: the items evaluated are the state's own, in what a Conditional is. -/
theorem evaluations_rekinds : ∀ (pairs : List (OpenItem × ConditionTrigger)) (cur : State) (acc : List OpenItem) {after fired},
    (∀ pair ∈ pairs, ∀ old, cur.openItems[pair.1.id]? = some old → pair.1.kind.view.conditional ≠ none → old.kind.view.conditional ≠ none) →
    evaluations ctx pairs (cur, acc) = .ok (after, fired) → Rekinds cur after
  | [], cur, _, _, _, _, ran => by cases ran; exact .refl cur
  | (item, trigger) :: rest, cur, acc, after, fired, was, ran => by
    unfold evaluations at ran
    rw [List.foldlM_cons] at ran
    simp only [bind, Except.bind] at ran
    cases step : evaluateItem ctx item trigger cur with
    | error => simp only [step] at ran; cases ran
    | ok made =>
      simp only [step, pure, Except.pure] at ran
      refine (evaluate_rekinds (was _ (List.mem_cons_self ..)) step).trans (evaluations_rekinds rest _ _ (fun pair inside old at_ met => ?_) ran)
      exact evaluate_conditional step at_ fun before stored => was pair (List.mem_cons_of_mem _ inside) before stored met

theorem fired_rekinds (s : State) (write : Option WriteEvent) (facts : List DroppedFact) (items : List OpenItem) :
    Rekinds s (fireAll write items (s.recordDropped facts)) := by
  have start : Rekinds s (s.recordDropped facts) := by
    rw [recordDropped_eq]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, fun id => ⟨(·.kind), by cases s.openItems[id]? <;> rfl⟩⟩, .same rfl rfl rfl rfl⟩
  unfold fireAll
  generalize s.recordDropped facts = u at start
  induction items generalizing u with
  | nil => exact start
  | cons item rest next =>
    refine next _ (start.trans ?_)
    exact fire_rekinds u _ _

/-- Which writes an item is offered is read off the scope occurrences and their owners. -/
theorem offer_congr (scopes : t.scopeMap = s.scopeMap) (owners : t.owners = s.owners) (write : WriteEvent) (item : OpenItem) :
    offer ctx t write item = offer ctx s write item := by
  have climbs : ∀ over fuel scope, t.climbsTo over fuel scope = s.climbsTo over fuel scope := by
    intro over fuel
    induction fuel with
    | zero => intro _; rw [climbsTo_zero, climbsTo_zero]
    | succ fuel ih =>
      intro scope
      rw [climbsTo_succ, climbsTo_succ]
      simp only [ih, calledRoot_eq, scopeOf?_congr scopes]
  have subtree : ∀ over scope, t.inSubtree over scope = s.inSubtree over scope := fun over scope => by
    rw [inSubtree_def, inSubtree_def, climbs, scopes]
  have home : homeScope t item = homeScope s item := by
    unfold homeScope State.ownScope State.localScope? State.ownedBy
    rw [scopes, owners]
  unfold offer
  simp only [home, subtree]

/-- Which writes an item is offered reads no item's kind. -/
theorem Requeues.offers (same : Requeues s t) (write : WriteEvent) {item : OpenItem} {trigger : ConditionTrigger} (kind : OpenKind)
    (offered : offer ctx s write item = some (item, trigger)) :
    offer ctx t write { item with kind } = some ({ item with kind }, trigger) := by
  have wrote : WroteAt s { t with openItems := s.openItems, queuedSignals := s.queuedSignals } write.scope :=
    ⟨same.scopes, same.owners, rfl, rfl, same.clock, fun _ _ => by rw [show State.variables _ = t.variables from rfl, same.variables]⟩
  have subtree : ∀ over scope, t.inSubtree over scope = s.inSubtree over scope := fun over scope => by
    rw [← wrote.subtree over scope, inSubtree_def, inSubtree_def]
    generalize t.scopeMap.size + 1 = fuel
    induction fuel generalizing scope with
    | zero => rw [climbsTo_zero, climbsTo_zero]
    | succ fuel ih => rw [climbsTo_succ, climbsTo_succ]; simp only [ih]; rfl
  have home : homeScope t { item with kind } = homeScope s item := by
    unfold homeScope State.ownScope State.localScope? State.ownedBy
    rw [same.scopes, same.owners]; rfl
  unfold offer at offered ⊢
  obtain ⟨_, condition, offered⟩ := Option.bind_eq_some_iff.mp offered
  split at offered
  · rename_i passed
    cases offered
    rw [show itemCondition? ctx { item with kind } = some trigger from condition]
    simp only [Option.bind_some, home, subtree, passed, ite_true]
  · cases offered

/-- **An offered write's evaluations leave each item they evaluate accurate**: each is evaluated once. -/
theorem evaluations_record (edge : ctx.program.options.conditionalRetrigger = .edge) :
    ∀ (pairs : List (OpenItem × ConditionTrigger)) (cur : State) (acc : List OpenItem), KeyedBy cur.openItems →
      pairs.Pairwise (fun a b => a.1.id ≠ b.1.id) →
      (∀ pair ∈ pairs, cur.openItems[pair.1.id]? = some pair.1 ∧ itemCondition? ctx pair.1 = some pair.2) →
      ∀ {after fired}, evaluations ctx pairs (cur, acc) = .ok (after, fired) →
        ∀ pair ∈ pairs, Quiet ctx (fun id => decide (id = pair.1.id)) after
  | [], _, _, _, _, _, _, _, _ => fun _ inside => by cases inside
  | (item, trigger) :: rest, cur, acc, keyed, apart, each, after, fired, ran => by
    unfold evaluations at ran
    rw [List.foldlM_cons] at ran
    simp only [bind, Except.bind] at ran
    obtain ⟨first, apart⟩ := List.pairwise_cons.mp apart
    obtain ⟨stored, condition⟩ := each _ (List.mem_cons_self ..)
    cases step : evaluateItem ctx item trigger cur with
    | error => simp only [step] at ran; cases ran
    | ok made =>
      obtain ⟨next, fires⟩ := made
      simp only [step, pure, Except.pure] at ran
      have keyed' := evaluate_keyed step keyed
      have others := (evaluate_other step).1
      intro pair inside
      rcases List.mem_cons.mp inside with rfl | inside
      · have own : Quiet ctx (fun id => decide (id = item.id)) next := by
          refine ⟨keyed', fun id found condition' calm at_ met => ?_⟩
          obtain rfl := of_decide_eq_true calm
          obtain ⟨kind, moved⟩ := (evaluate_rekinds (fun old at_ met => by rw [stored] at at_; cases at_; exact met) step).items item.id
          rw [at_, stored] at moved
          cases moved
          rw [show itemCondition? ctx { item with kind := kind item } = some trigger from condition] at met
          cases met
          cases seen : item.kind.view.conditional with
          | none =>
            unfold evaluateItem at step
            simp only [seen] at step
            cases step
            rw [stored] at at_
            exact .inl (by rw [← Option.some.inj at_]; exact seen)
          | some detail =>
            have has : item.kind = .conditional detail := by
              cases kind_ : item.kind <;> rw [kind_] at seen <;> unfold OpenKind.view at seen <;> first
                | exact congrArg OpenKind.conditional (Option.some.inj seen)
                | (dsimp only at seen; split at seen <;> cases seen)
                | cases seen
            obtain ⟨left, at', -, accurate⟩ := evaluate_records edge stored has step
            rw [at_] at at'
            cases at'
            exact accurate
        exact evaluations_quiet edge rest next _ own (fun other member calm =>
          absurd (of_decide_eq_true calm).symm (first other member)) ran
      · exact evaluations_record edge rest next _ keyed' apart (fun other member =>
          ⟨(others _ (first other member).symm).trans (each other (List.mem_cons_of_mem _ member)).1,
            (each other (List.mem_cons_of_mem _ member)).2⟩) ran pair inside

/-- Evaluations of stored items keep a state well-formed and fire stored Conditional items. -/
theorem evaluations_formed : ∀ (pairs : List (OpenItem × ConditionTrigger)) (cur : State) (acc : List OpenItem),
    WellFormed ctx.program cur → (∀ pair ∈ pairs, Laws.Subscriptions.Stored cur pair.1) →
    (∀ item ∈ acc, item.kind.view.conditional.isSome = true ∧ Laws.Subscriptions.Stored cur item) →
    ∀ {after fired}, evaluations ctx pairs (cur, acc) = .ok (after, fired) → WellFormed ctx.program after ∧
      ∀ item ∈ fired, item.kind.view.conditional.isSome = true ∧ Laws.Subscriptions.Stored after item
  | [], _, _, formed, _, found, _, _, ran => by cases ran; exact ⟨formed, found⟩
  | (item, trigger) :: rest, cur, acc, formed, stored, found, after, fired, ran => by
    unfold evaluations at ran
    rw [List.foldlM_cons] at ran
    simp only [bind, Except.bind] at ran
    cases step : evaluateItem ctx item trigger cur with
    | error => simp only [step] at ran; cases ran
    | ok made =>
      obtain ⟨next, fires⟩ := made
      simp only [step, pure, Except.pure] at ran
      have own := stored _ (List.mem_cons_self ..)
      refine evaluations_formed rest next _ (Laws.Subscriptions.evaluateItem_keeps Proofs.Step.subscriptionsOps formed own step)
        (fun pair inside => Laws.Subscriptions.evaluateItem_stored step (stored pair (List.mem_cons_of_mem _ inside)))
        (fun other member => ?_) ran
      split at member
      · rcases List.mem_append.mp member with old | new
        · exact ⟨(found other old).1, Laws.Subscriptions.evaluateItem_stored step (found other old).2⟩
        · rw [List.mem_singleton.mp new]
          exact ⟨Laws.Subscriptions.evaluateItem_fires (‹fires = true› ▸ step), Laws.Subscriptions.evaluateItem_stored step own⟩
      · exact ⟨(found other member).1, Laws.Subscriptions.evaluateItem_stored step (found other member).2⟩

/-- **One write's turn**, from a well-formed state: the state stays well-formed, items change their kind alone, what was
accurate stays so, and each item the write is offered, unless skipped, is accurate after it. -/
theorem offerOne_settles (edge : ctx.program.options.conditionalRetrigger = .edge) {skip : OpenItem → Bool} {write : WriteEvent}
    {cur next : State} {earlier later : List OpenItem} (formed : WellFormed ctx.program cur)
    (ran : offerOne skip ctx write (cur, earlier) = .ok (next, later)) :
    WellFormed ctx.program next ∧ Rekinds cur next ∧ ∀ item trigger, cur.openItems[item.id]? = some item →
      itemCondition? ctx item = some trigger →
      Accurate ctx cur item trigger ∨ (skip item = false ∧ offer ctx cur write item = some (item, trigger)) →
      Quiet ctx (fun id => decide (id = item.id)) next := by
  have keyed : KeyedBy cur.openItems := formed.distinct.items
  unfold offerOne at ran
  dsimp only at ran
  generalize pairs_ : ((writeCandidates ctx cur write).filter fun offer => !skip offer.1).mergeSort (before ctx cur) = pairs at ran
  have within : ∀ pair ∈ pairs, pair ∈ writeCandidates ctx cur write := fun pair inside => by
    rw [← pairs_] at inside; exact (List.mem_filter.mp (List.mem_mergeSort.mp inside)).1
  have each : ∀ pair ∈ pairs, cur.openItems[pair.1.id]? = some pair.1 ∧ itemCondition? ctx pair.1 = some pair.2 :=
    fun pair inside => candidate_stored keyed (within pair inside)
  have apart : pairs.Pairwise fun a b => a.1.id ≠ b.1.id := by
    rw [← pairs_]
    refine ((List.mergeSort_perm _ _).pairwise_iff fun differ same => differ same.symm).mpr ?_
    refine (List.Pairwise.imp (fun {a b} lt same => ?_) (candidates_sorted keyed)).filter _
    rw [same, Std.ReflCmp.compare_self (cmp := compare)] at lt; cases lt
  cases evaluated_ : evaluations ctx pairs (cur, []) with
  | error => simp only [evaluated_] at ran; cases ran
  | ok made =>
    obtain ⟨evaluated, fired⟩ := made
    simp only [evaluated_] at ran
    cases resolved : resolveContests ctx evaluated earlier fired with
    | error => simp only [resolved] at ran; cases ran
    | ok contests =>
      obtain ⟨firings, dropped⟩ := contests
      simp only [resolved] at ran
      cases ran
      refine ⟨?_, (evaluations_rekinds _ _ _ (fun pair inside old at_ met => by rw [(each pair inside).1] at at_; cases at_; exact met) evaluated_).trans (fired_rekinds ..), fun item trigger stored condition settled => ?_⟩
      · have kept := evaluations_formed pairs cur [] formed (fun pair inside =>
          .of_mem (mem_itemList.mpr ⟨_, (each pair inside).1⟩)) (fun _ inside => by cases inside) evaluated_
        refine Laws.Subscriptions.fireAll_keeps Proofs.Step.subscriptionsOps _ _ _
          (Proofs.Step.subscriptionsOps.recordDropped _ dropped kept.1) fun item inside => ?_
        obtain ⟨source, member, same⟩ := Laws.Subscriptions.resolveContests_keys resolved item inside
        exact ((kept.2 source member).2.recordDropped dropped).fireable (kept.2 source member).1 same
      · refine Quiet.fired ?_ _ _ _
        rcases settled with accurate | ⟨unskipped, offered⟩
        · have own : ∀ other condition', cur.openItems[item.id]? = some other → itemCondition? ctx other = some condition' →
              Accurate ctx cur other condition' := fun other condition' at_ met => by
            rw [stored] at at_; cases at_; rw [condition] at met; cases met; exact accurate
          refine evaluations_quiet edge pairs cur [] ⟨keyed, fun id other condition' calm at_ met => ?_⟩
            (fun pair inside calm => ⟨(each pair inside).1, ?_⟩) evaluated_
          · obtain rfl := of_decide_eq_true calm
            exact own _ _ at_ met
          · exact own _ _ (of_decide_eq_true calm ▸ (each pair inside).1) (each pair inside).2
        · refine evaluations_record edge pairs cur [] keyed apart each evaluated_ (item, trigger) ?_
          rw [← pairs_, List.mem_mergeSort, List.mem_filter, Laws.Subscriptions.offered_eq ctx formed]
          exact ⟨List.mem_filterMap.mpr ⟨item, mem_itemList.mpr ⟨_, stored⟩, offered⟩, by simp [unskipped]⟩

/-- **An offer pays what is owed.** After `offerBeside` of `writes`, each item that was accurate or is offered one of them and
not skipped is accurate. -/
theorem offerBeside_settles (edge : ctx.program.options.conditionalRetrigger = .edge) {skip : OpenItem → Bool}
    (blind : ∀ item kind, skip { item with kind } = skip item) (writes : List WriteEvent) (formed : WellFormed ctx.program s)
    {fired : List OpenItem} (ran : offerBeside skip ctx writes s = .ok (t, fired)) :
    WellFormed ctx.program t ∧ Rekinds s t ∧ ∀ item trigger, s.openItems[item.id]? = some item →
      itemCondition? ctx item = some trigger →
      Accurate ctx s item trigger ∨ (skip item = false ∧ ∃ write ∈ writes, offer ctx s write item = some (item, trigger)) →
      Quiet ctx (fun id => decide (id = item.id)) t := by
  rw [offerBeside_ones] at ran
  revert ran
  generalize ([] : List OpenItem) = earlier
  intro ran
  induction writes generalizing s earlier with
  | nil =>
    cases ran
    refine ⟨formed, .refl _, fun item trigger stored condition settled => ⟨formed.distinct.items, fun id other found calm at_ met => ?_⟩⟩
    obtain rfl := of_decide_eq_true calm
    rw [stored] at at_; cases at_; rw [condition] at met; cases met
    exact settled.resolve_right fun ⟨_, _, inside, _⟩ => by cases inside
  | cons write rest next =>
    rw [List.foldlM_cons] at ran
    obtain ⟨⟨mid, later⟩, turn, ran⟩ := Laws.ok_bind ran
    obtain ⟨kept, moved, settles⟩ := offerOne_settles edge formed turn
    obtain ⟨final, onward, rest_⟩ := next kept later ran
    refine ⟨final, moved.trans onward, fun item trigger stored condition settled => ?_⟩
    obtain ⟨kind, at_⟩ := moved.items item.id
    rw [stored, Option.map_some] at at_
    refine rest_ { item with kind := kind item } trigger at_ condition ?_
    have now (settled : Accurate ctx s item trigger ∨ (skip item = false ∧ offer ctx s write item = some (item, trigger))) :
        Accurate ctx mid { item with kind := kind item } trigger :=
      (settles item trigger stored condition settled).2 item.id _ trigger (by simp) at_ condition
    rcases settled with accurate | ⟨unskipped, one, inside, offered⟩
    · exact .inl (now (.inl accurate))
    · rcases List.mem_cons.mp inside with rfl | inside
      · exact .inl (now (.inr ⟨unskipped, offered⟩))
      · exact .inr ⟨(blind item _).trans unskipped, one, inside, moved.offers one _ offered⟩

/-- **A stage's offer in the lane**, whatever it offers (a caught raise's begin and completion offer what the raise carried too): but for
the items the begin evaluates itself and the withdrawn ones, an item is accurate or still owed a write not among those offered. -/
theorem Upkept.offersAny (edge : ctx.program.options.conditionalRetrigger = .edge) {skip : OpenItem → Bool}
    {doomed : State → OpenItem → Prop} (blind : ∀ item kind, skip { item with kind } = skip item)
    (kept : Upkept ctx (skip · = true) doomed s) (formed : WellFormed ctx.program s) {fired : List OpenItem}
    {writes : List WriteEvent} (ran : offerBeside skip ctx writes s = .ok (t, fired))
    (still : ∀ item kind, doomed s item → doomed t { item with kind }) :
    ∀ item ∈ itemList t.openItems, ∀ trigger, itemCondition? ctx item = some trigger →
      Accurate ctx t item trigger ∨ (∃ write ∈ s.writes.drop s.draft.offered, write ∉ writes ∧ Minds trigger write ∧ offer ctx t write item = some (item, trigger)) ∨
        skip item = true ∨ doomed t item := by
  obtain ⟨formed', moved, settles⟩ := offerBeside_settles edge blind _ formed ran
  intro after inside trigger condition
  obtain ⟨id, at_⟩ := mem_itemList.mp inside
  obtain ⟨kind, same⟩ := moved.items id
  rw [at_] at same
  obtain ⟨item, stored, named⟩ := Option.map_eq_some_iff.mp same.symm
  subst named
  obtain rfl := formed.distinct.items _ _ stored
  have settled := fun how => (settles item trigger stored condition how).2 item.id _ trigger (by simp) at_ condition
  cases skipped : skip item with
  | true => exact .inr (.inr (.inl ((blind item _).trans skipped)))
  | false =>
    rcases kept.2 item (mem_itemList.mpr ⟨_, stored⟩) trigger condition with accurate | ⟨write, waits, to⟩ | awaited | doom
    · exact .inl (settled (.inl accurate))
    · by_cases among : write ∈ writes
      · exact .inl (settled (.inr ⟨skipped, write, among, to.2⟩))
      · exact .inr (.inl ⟨write, waits, among, to.1, moved.offers write _ to.2⟩)
    · rw [skipped] at awaited; cases awaited
    · exact .inr (.inr (.inr (still item _ doom)))

/-- Where the offer covers every write not yet offered, none is left owed. -/
theorem Upkept.offers (edge : ctx.program.options.conditionalRetrigger = .edge) {skip : OpenItem → Bool}
    {doomed : State → OpenItem → Prop} (blind : ∀ item kind, skip { item with kind } = skip item)
    (kept : Upkept ctx (skip · = true) doomed s) (formed : WellFormed ctx.program s) {fired : List OpenItem}
    {writes : List WriteEvent} (covers : ∀ write ∈ s.writes.drop s.draft.offered, write ∈ writes)
    (ran : offerBeside skip ctx writes s = .ok (t, fired))
    (still : ∀ item kind, doomed s item → doomed t { item with kind }) :
    ∀ item ∈ itemList t.openItems, ∀ trigger, itemCondition? ctx item = some trigger →
      Accurate ctx t item trigger ∨ skip item = true ∨ doomed t item := fun item inside trigger condition =>
  (kept.offersAny edge blind formed ran still item inside trigger condition).imp_right fun rest => rest.resolve_left
    fun ⟨write, waits, apart, _⟩ => apart (covers write waits)

/-- What a begin's offer skips reads no item's kind. -/
theorem opensItem_blind (host : Occurrence) (opened : Option ScopeOccurrenceId) (item : OpenItem) (kind : OpenKind) :
    opensItem host opened { item with kind } = opensItem host opened item := by
  unfold opensItem OpenItem.attachedTo; rfl

/-! ## Entering, leaving and opening: what stands above an item's home is what it reads -/

/-- `t` holds every scope occurrence on the way up from `scope` as `s` does, its variables included. -/
def Above (s t : State) (scope : ScopeOccurrenceId) : Prop :=
  ∀ over, Within s scope over → t.scopeOf? over = s.scopeOf? over ∧ t.variables[over]? = s.variables[over]?

/-- The walk up needs no more steps than the key is long. -/
theorem climbs_enough (s : State) (owner : ScopeOccurrenceId) : ∀ (n m : Nat) (scope : ScopeOccurrenceId),
    scope.segments.length < n → scope.segments.length < m → s.climbsTo owner n scope = s.climbsTo owner m scope
  | 0, _, _, short, _ => absurd short (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, short => absurd short (Nat.not_lt_zero _)
  | n + 1, m + 1, scope, one, two => by
    rw [climbsTo_succ, climbsTo_succ]
    split
    · rfl
    · split
      · rfl
      · split
        · rename_i parent link
          obtain ⟨entry, found, up⟩ := Option.bind_eq_some_iff.mp link
          have named := (scopeOf?_some found).2
          obtain ⟨_, same⟩ := ScopeOccurrenceId.parent?_eq_some.mp (by simpa only [ScopeOccurrence.parent] using up)
          have long : scope.segments.length = parent.segments.length + 1 := by rw [← named, same]; simp
          exact climbs_enough s owner n m parent (by omega) (by omega)
        · rfl

theorem Above.subtree {scope : ScopeOccurrenceId} (above : Above s t scope) (formedS : WellFormed program s)
    (formedT : WellFormed program t) (inS : scope ∈ scopeIds s) (inT : scope ∈ scopeIds t) (owner : ScopeOccurrenceId) :
    t.inSubtree owner scope = s.inSubtree owner scope := by
  have go : ∀ fuel current, Within s scope current → t.climbsTo owner fuel current = s.climbsTo owner fuel current := by
    intro fuel
    induction fuel with
    | zero => intro _ _; rw [climbsTo_zero, climbsTo_zero]
    | succ fuel ih =>
      intro current within
      have same := (above current within).1
      rw [climbsTo_succ, climbsTo_succ, calledRoot_eq, calledRoot_eq, same]
      cases link : (s.scopeOf? current).bind (·.parent) with
      | none => rfl
      | some parent => dsimp only; rw [ih parent (within.trans (within_parent link))]
  have shortS := key_short formedS inS
  have shortT := key_short formedT inT
  rw [inSubtree_def, inSubtree_def, go _ _ (.refl _)]
  exact climbs_enough s owner _ _ scope (by omega) (by omega)

theorem Above.visible {scope : ScopeOccurrenceId} (above : Above s t scope) (reading : Program) :
    t.visible reading scope = s.visible reading scope := by
  obtain ⟨later, laterStart, laterZero, laterNone, laterStep⟩ := visible_go t reading
  obtain ⟨earlier, earlierStart, earlierZero, earlierNone, earlierStep⟩ := visible_go s reading
  have go : ∀ fuel current, Within s scope current → later fuel (some current) = earlier fuel (some current) := by
    intro fuel
    induction fuel with
    | zero => intro _ _; rw [laterZero, earlierZero]
    | succ fuel ih =>
      intro current within
      obtain ⟨same, own⟩ := above current within
      have shows : t.shows reading current = s.shows reading current := by funext name; simp only [shows_eq, same]
      rw [laterStep, earlierStep]
      simp only [ownVariables_eq, Std.ExtTreeMap.getD_eq_getD_getElem?, calledRoot_eq]
      rw [shows, own, same]
      cases link : (s.scopeOf? current).bind (·.parent) with
      | none => cases fuel <;> simp [laterZero, earlierZero, laterNone, earlierNone]
      | some parent => rw [ih parent (within.trans (within_parent link))]
  rw [laterStart, earlierStart]
  exact go _ _ (.refl _)

/-- What lies above a standing scope occurrence stands. -/
theorem over_stands {inner outer : ScopeOccurrenceId} (within : Within s inner outer) (formed : WellFormed program s)
    (present : inner ∈ scopeIds s) : outer ∈ scopeIds s := by
  obtain ⟨n, depth, -⟩ := depth_of formed present
  obtain ⟨m, up⟩ := Within.depthUp formed within depth
  exact Depth.present formed up

/-- **Entering, leaving and opening in the lane.** A change that logs no write keeps the invariant where each open item either
stood before with the same home, under the same scope occurrences, or awaits the running begin's evaluation. -/
theorem Upkept.moved {ctx : Ctx} {awaits : OpenItem → Prop} {doomed : State → OpenItem → Prop} (kept : Upkept ctx awaits doomed s)
    (formedS : WellFormed ctx.program s) (formedT : WellFormed ctx.program t) (writes : t.writes = s.writes)
    (drafted : t.draft.offered = s.draft.offered) (clock : t.logicalTimeMs = s.logicalTimeMs)
    (still : ∀ item ∈ itemList t.openItems, item.kind.view.conditional ≠ none →
      (itemCondition? ctx item).isSome = true → doomed s item → doomed t item)
    (items : ∀ item ∈ itemList t.openItems, awaits item ∨
      item ∈ itemList s.openItems ∧ homeScope t item = homeScope s item ∧ Above s t (homeScope s item)) (sorts : Sorts ctx s → Sorts ctx t) :
    Upkept ctx awaits doomed t := by
  obtain ⟨bound, each, sorted⟩ := kept
  refine ⟨by rw [writes, drafted]; exact bound, fun item inside trigger condition => ?_, sorts sorted⟩
  rcases items item inside with awaited | ⟨old, home, above⟩
  · exact .inr (.inr (.inl awaited))
  by_cases plain : item.kind.view.conditional = none
  · exact .inl (.inl plain)
  have inT : homeScope s item ∈ scopeIds t := home ▸ home_stands formedT inside
  rcases each item old trigger condition with (other | ⟨detail, value, has, last, reads⟩) | ⟨write, waits, to⟩ | awaited | doom
  · exact .inl (.inl other)
  · refine .inl (.inr ⟨detail, value, has, last, ?_⟩)
    rw [← reads, home]
    unfold predicateHolds State.evalContext
    rw [above.visible, clock]
  · refine .inr (.inl ⟨write, by rw [writes, drafted]; exact waits, ?_⟩)
    unfold offer at to ⊢
    rw [home, above.subtree formedS formedT (home_stands formedS old) inT]
    exact to
  · exact .inr (.inr (.inl awaited))
  · exact .inr (.inr (.inr (still item inside plain (by rw [condition]; rfl) doom)))

/-- Another occurrence owns after an entry what it owned before. -/
theorem enterScope_owned {frame : Bool} (formed : WellFormed program s) (element : ElementId) (parent : ScopeOccurrenceId)
    (locals : List (String × Value)) {owner : Option OccurrenceId} {other : OccurrenceId} (apart : owner ≠ some other) :
    (s.enterScope element parent locals owner frame).1.ownedBy other = s.ownedBy other := by
  have absent : s.scopeMap[parent.child element (.fresh s.issuing s.issueNext)]? = none := by
    cases found : s.scopeMap[parent.child element (.fresh s.issuing s.issueNext)]? with
    | none => rfl
    | some entry =>
      have key := formed.distinct.scopesKeyed _ _ found
      have member : entry ∈ s.scopes := by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩
      exact absurd (key ▸ formed.issued.scopes entry member) (entered_unissued parent element formed.issuer.next)
  rw [ownedBy_def, ownedBy_def, enterScope_eq]
  dsimp only
  have none_ : ownerIn s.scopeMap (parent.child element (.fresh s.issuing s.issueNext)) = none := by
    unfold ownerIn; rw [absent]; rfl
  rw [none_, ownersDrop_none]
  have index : (ownersPut s.owners (parent.child element (.fresh s.issuing s.issueNext)) owner).getD other ∅ = s.owners.getD other ∅ := by
    cases owner with
    | none => rw [ownersPut_none]
    | some id =>
      rw [ownersPut_some]
      rw [Std.ExtTreeMap.getD_insert]
      exact ite_eq_right fun same => apart (congrArg some (Std.LawfulEqCmp.eq_of_compare same))
  unfold ownedIn
  rw [index]
  congr 1
  funext key
  rw [Std.ExtTreeMap.getElem?_insert]
  split
  · rename_i same
    rw [← Std.LawfulEqCmp.eq_of_compare same, absent]
    simp [Option.filter, apart]
  · rfl

/-- **Entering a scope occurrence in the lane**: the items whose home the entry changes hang on its owner, or are its own, and
those the begin that enters it evaluates itself. -/
theorem Upkept.entered {ctx : Ctx} {awaits : OpenItem → Prop} {doomed : State → OpenItem → Prop} {frame : Bool}
    (kept : Upkept ctx awaits doomed s) (formed : WellFormed ctx.program s) (element : ElementId) {parent : ScopeOccurrenceId}
    (locals : List (String × Value)) {owner : Option OccurrenceId}
    (formedT : WellFormed ctx.program (s.enterScope element parent locals owner frame).1)
    (own : ∀ item ∈ itemList s.openItems, owner = some (homeOwner item) → awaits item)
    (still : ∀ item, doomed s item → doomed (s.enterScope element parent locals owner frame).1 item) :
    Upkept ctx awaits doomed (s.enterScope element parent locals owner frame).1 := by
  refine kept.moved formed formedT (by rw [enterScope_eq]) (by rw [enterScope_eq]) (by rw [enterScope_eq]) (fun item _ _ _ => still item) (fun item inside => ?_)
    fun sorts => sorts.queues (by rw [enterScope_eq]; exact .issues rfl rfl (fun _ found => tabled_insert _ _ _ _ (tabled_insert _ _ _ _ found)) rfl)
  have old : item ∈ itemList s.openItems := by rw [enterScope_eq] at inside; exact inside
  by_cases owns : owner = some (homeOwner item)
  · exact .inl (own item old owns)
  refine .inr ⟨old, ?_, fun over within => ?_⟩
  · unfold homeScope State.ownScope State.localScope?
    rw [enterScope_owned formed element parent locals owns]
  · have overIn : over ∈ scopeIds s := over_stands within formed (home_stands formed old)
    have apart : parent.child element (.fresh s.issuing s.issueNext) ≠ over := fun same => by
      obtain ⟨entry, member, named⟩ := List.mem_map.mp overIn
      exact entered_unissued parent element formed.issuer.next (same ▸ named ▸ formed.issued.scopes entry member)
    rw [enterScope_eq]
    constructor
    · rw [scopeOf?_def, scopeOf?_def]
      dsimp only
      rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right fun same => apart (Std.LawfulEqCmp.eq_of_compare same)]
    · dsimp only
      rw [Std.ExtTreeMap.getElem?_insert]
      exact ite_eq_right fun same => apart (Std.LawfulEqCmp.eq_of_compare same)

theorem find_sublist {α : Type} {p : α → Bool} {a : α} : ∀ {less all : List α}, less.Sublist all → all.Nodup →
    all.find? p = some a → a ∈ less → less.find? p = some a
  | _, _, .slnil, _, found, _ => by cases found
  | _, _, .cons b sub, apart, found, inside => by
    obtain ⟨fresh, apart⟩ := List.nodup_cons.mp apart
    rw [List.find?_cons] at found
    split at found
    · cases found; exact absurd (sub.subset inside) fresh
    · exact find_sublist sub apart found inside
  | _, _, .cons_cons b sub, apart, found, inside => by
    obtain ⟨_, apart⟩ := List.nodup_cons.mp apart
    rw [List.find?_cons] at found ⊢
    split at found
    · exact found
    · rename_i miss
      refine find_sublist sub apart found ((List.mem_cons.mp inside).resolve_left fun same => ?_)
      have := List.find?_some found
      rw [same, miss] at this; cases this

/-- **Leaving a scope occurrence in the lane**: every item that stays keeps its home, which lies outside what is left. The host
that owns what is left holds no item by then: its removal requires it (`removeOccurrence_wellFormed`'s `free`). -/
theorem Upkept.leaves {ctx : Ctx} {awaits : OpenItem → Prop} {doomed : State → OpenItem → Prop} {scope : ScopeOccurrenceId}
    (kept : Upkept ctx awaits doomed s) (formed : WellFormed ctx.program s) (formedT : WellFormed ctx.program t)
    (left : Left s t scope) (fewer : t.scopes.Sublist s.scopes) (writes : t.writes = s.writes) (drafted : t.draft.offered = s.draft.offered)
    (clock : t.logicalTimeMs = s.logicalTimeMs) (still : ∀ item ∈ itemList t.openItems, item.kind.view.conditional ≠ none →
      (itemCondition? ctx item).isSome = true → doomed s item → doomed t item)
    (clear : ∀ item ∈ itemList s.openItems, ¬ Within s item.scope scope → ¬ Within s (homeScope s item) scope) (sorts : Sorts ctx s → Sorts ctx t) :
    Upkept ctx awaits doomed t := by
  refine kept.moved formed formedT writes drafted clock still (fun item inside => .inr ?_) sorts
  obtain ⟨old, outside⟩ := (left.items item).mp inside
  have away := clear item old outside
  refine ⟨old, ?_, fun over within => ?_⟩
  · unfold homeScope State.ownScope
    congr 1
    have ownsS := ownedBy_eq formed.owners (homeOwner item)
    have ownsT := ownedBy_eq formedT.owners (homeOwner item)
    unfold State.localScope?
    have less : (t.ownedBy (homeOwner item)).Sublist (s.ownedBy (homeOwner item)) := by
      rw [ownsS, ownsT]; exact fewer.filter _
    cases found : (s.ownedBy (homeOwner item)).find? (·.calledInstance.isNone) with
    | none =>
      have none_ : (t.ownedBy (homeOwner item)).find? (·.calledInstance.isNone) = none :=
        List.find?_eq_none.mpr fun entry member => List.find?_eq_none.mp found entry (less.subset member)
      rw [none_]
    | some entry =>
      have home : homeScope s item = entry.id := by
        unfold homeScope State.ownScope State.localScope?; rw [found]; rfl
      obtain ⟨member, owner⟩ := mem_ownedBy (List.mem_of_find?_eq_some found)
      have stays : entry ∈ t.ownedBy (homeOwner item) := by
        rw [ownsT, List.mem_filter]
        exact ⟨(left.scopes entry).mpr ⟨member, home ▸ away⟩, by simp [owner]⟩
      have apart : (s.ownedBy (homeOwner item)).Nodup := by
        rw [ownsS]; exact ((List.pairwise_map.mp formed.distinct.scopes).imp fun differ same => differ (congrArg _ same)).filter _
      rw [find_sublist less apart found stays]
  · have outer : ¬ Within s over scope := fun below => away (within.trans below)
    have overIn := over_stands within formed (home_stands formed old)
    obtain ⟨entry, member, rfl⟩ := List.mem_map.mp overIn
    refine ⟨?_, Option.ext fun entries => ?_⟩
    · rw [find?_record formed.distinct.scopesKeyed member,
        find?_record formedT.distinct.scopesKeyed ((left.scopes entry).mpr ⟨member, outer⟩)]
    · rw [left.variables]; exact ⟨And.left, fun held => ⟨held, outer⟩⟩

/-! ## Where a firing comes from, and that it stands queued -/

/-- What a contest's walk fires is one of its members or a firing an earlier write queued. -/
theorem walk_from {withdraws : OpenItem → OpenItem → Bool} {pending contest firings : List OpenItem}
    (ran : walk ctx withdraws pending contest = .ok firings) : ∀ x ∈ firings, x ∈ contest ∨ x ∈ pending := by
  let P : List OpenItem × List OpenItem → Prop := fun progress =>
    (∀ a ∈ progress.1, a ∈ contest) ∧ ∀ x ∈ progress.2, x ∈ contest ∨ x ∈ pending
  have fire : ∀ (progress : List OpenItem × List OpenItem) (member : OpenItem), P progress → (member ∈ contest ∨ member ∈ pending) →
      P (progress.1.filter fun other => other.id != member.id && !withdraws member other, progress.2 ++ [member]) :=
    fun progress member held from_ => ⟨fun a inside => held.1 a (List.mem_filter.mp inside).1, fun x inside => by
      rcases List.mem_append.mp inside with old | new
      · exact held.2 x old
      · rw [List.mem_singleton.mp new]; exact from_⟩
  unfold walk at ran
  simp only [bind, Except.bind] at ran
  split at ran
  · cases ran
  · rename_i result folded
    obtain ⟨live, fired⟩ := result
    have first : P (pending.foldl (fun progress member =>
        if progress.1.any (·.id == member.id) then
          (progress.1.filter fun other => other.id != member.id && !withdraws member other, progress.2 ++ [member])
        else progress) (contest, [])) := by
      refine Laws.Subscriptions.foldl_inv _ (fun progress member inside held => ?_) _ ⟨fun _ inside => inside, by simp⟩
      split
      · exact fire progress member held (.inr inside)
      · exact held
    have after := Laws.foldlM_holds (holds := P) _ (fun progress choice next _ held stepped => by
        split at stepped
        · cases stepped
        · cases stepped
          exact Laws.Subscriptions.foldl_inv _ (fun current member inside now => fire current member now
            (.inl (held.1 member (List.mem_filter.mp inside).1))) _ held) _ _ first folded
    split at ran
    · cases ran
      exact after.2
    · cases ran

/-- What an evaluation's contests resolve to fires items it found true, or ones an earlier write fired. -/
theorem contests_from {earlier fired firings : List OpenItem} {dropped : List DroppedFact}
    (ran : resolveContests ctx s earlier fired = .ok (firings, dropped)) : ∀ x ∈ firings, x ∈ fired ∨ x ∈ earlier := by
  unfold resolveContests at ran
  dsimp only at ran
  obtain ⟨⟨found, handled⟩, folded, ran⟩ := Laws.ok_bind ran
  have kept : ∀ x ∈ found, x ∈ fired ∨ x ∈ earlier := by
    refine (Laws.foldlM_holds (holds := fun pair : List OpenItem × List ItemKey => ∀ x ∈ pair.1, x ∈ fired ∨ x ∈ earlier) _
      (fun pair item next inside held stepped => ?_) _ _ (by simp) folded)
    obtain ⟨firings', handled'⟩ := pair
    dsimp only at stepped
    split at stepped
    · cases stepped
      exact held
    · split at stepped
      · rename_i only contested
        cases stepped
        intro x member
        rcases List.mem_append.mp member with old | new
        · exact held x old
        · rw [List.mem_singleton.mp new]
          have := Laws.Subscriptions.contestOf_sub _ [item] (fun m same => by rw [List.mem_singleton.mp same]; exact inside) only
            (by rw [contested]; exact List.mem_singleton_self _)
          exact .inl (List.mem_filter.mp this).1
      · obtain ⟨walked, walking, stepped⟩ := Laws.ok_bind stepped
        cases stepped
        intro x member
        rcases List.mem_append.mp member with old | new
        · exact held x old
        · rcases walk_from walking x new with contestant | pending
          · have := Laws.Subscriptions.contestOf_sub _ [item] (fun m same => by rw [List.mem_singleton.mp same]; exact inside) x contestant
            exact .inl (List.mem_filter.mp this).1
          · exact .inr (List.mem_filter.mp pending).1
  split at ran
  · cases ran
    exact kept
  · split at ran
    · cases ran
    · cases ran
      exact fun x inside => kept x ((Laws.Subscriptions.settleOvertaken_settles ctx s found).1 x inside)

/-- Every item an evaluation finds true was among those it read. -/
theorem evaluations_fired : ∀ (pairs : List (OpenItem × ConditionTrigger)) (cur : State) (acc : List OpenItem) {after fired},
    evaluations ctx pairs (cur, acc) = .ok (after, fired) → ∀ x ∈ fired, x ∈ acc ∨ ∃ trigger, (x, trigger) ∈ pairs
  | [], _, _, _, _, ran, x, inside => by cases ran; exact .inl inside
  | (item, trigger) :: rest, cur, acc, after, fired, ran, x, inside => by
    unfold evaluations at ran
    rw [List.foldlM_cons] at ran
    simp only [bind, Except.bind] at ran
    cases step : evaluateItem ctx item trigger cur with
    | error => simp only [step] at ran; cases ran
    | ok made =>
      simp only [step, pure, Except.pure] at ran
      rcases evaluations_fired rest _ _ ran x inside with held | ⟨other, below⟩
      · split at held
        · rcases List.mem_append.mp held with old | new
          · exact .inl old
          · exact .inr ⟨trigger, by rw [List.mem_singleton.mp new]; exact List.mem_cons_self⟩
        · exact .inl held
      · exact .inr ⟨other, List.mem_cons_of_mem _ below⟩

theorem fireAll_rekinds (write : Option WriteEvent) (items : List OpenItem) (u : State) : Rekinds u (fireAll write items u) := by
  unfold fireAll
  induction items generalizing u with
  | nil => exact .refl u
  | cons item rest next => exact (fire_rekinds u _ _).trans (next _)

/-- Firing a list queues each of its items' firings. -/
theorem fireAll_queued (write : Option WriteEvent) (items : List OpenItem) (u : State) (f : OpenItem) (inside : f ∈ items) :
    Signal.fire f.id (.condition write) ∈ allSignals (fireAll write items u) := by
  induction items generalizing u with
  | nil => cases inside
  | cons item rest next =>
    have step : fireAll write (item :: rest) u = fireAll write rest (u.signal (.fire item.id (.condition write))) := rfl
    rw [step]
    rcases List.mem_cons.mp inside with rfl | below
    · refine (fireAll_rekinds write rest _).queued _ ?_
      rw [signal_eq]
      exact (allSignals_append u _).symm ▸ List.mem_append_right _ List.mem_cons_self
    · exact next _ below

/-- A condition's firing. -/
def Shot (signal : Signal) : Prop := ∃ key write, signal = .fire key (.condition write)

/-- A firing of the running unit: it is queued, its item stands, up to its kind, and was not skipped. -/
structure Launched (skip : OpenItem → Bool) (s : State) (f : OpenItem) : Prop where
  queued : ∃ write, Signal.fire f.id (.condition write) ∈ allSignals s
  stands : ∃ kind, s.openItems[f.id]? = some { f with kind }
  unskipped : skip f = false

theorem Launched.moved {skip : OpenItem → Bool} {f : OpenItem} (launched : Launched skip s f) (same : Rekinds s t) : Launched skip t f := by
  obtain ⟨⟨fired, queued⟩, ⟨kind, stands⟩, unskipped⟩ := launched
  obtain ⟨moved, at_⟩ := same.items f.id
  rw [stands, Option.map_some] at at_
  exact ⟨⟨fired, same.queued _ queued⟩, ⟨_, at_⟩, unskipped⟩

/-- **What an offer answers as fired is launched**: queued, standing, and none it was told to skip. -/
theorem offerBeside_launched {skip : OpenItem → Bool} (blind : ∀ item kind, skip { item with kind } = skip item) (writes : List WriteEvent)
    (keyed : KeyedBy s.openItems) {fired : List OpenItem} (ran : offerBeside skip ctx writes s = .ok (t, fired)) :
    ∀ f ∈ fired, Launched skip t f := by
  rw [offerBeside_ones] at ran
  have start : ∀ f ∈ ([] : List OpenItem), Launched skip s f := fun _ inside => by cases inside
  revert ran start
  generalize ([] : List OpenItem) = earlier
  intro ran start
  induction writes generalizing s earlier with
  | nil => cases ran; exact start
  | cons write rest next =>
    rw [List.foldlM_cons] at ran
    obtain ⟨⟨mid, later⟩, turn, ran⟩ := Laws.ok_bind ran
    unfold offerOne at turn
    dsimp only at turn
    split at turn
    · cases turn
    rename_i evaluated found evaluated_
    split at turn
    · cases turn
    rename_i firings dropped resolved
    cases turn
    have moved := (evaluations_rekinds _ _ _ (fun pair inside old at_ met => by
      rw [(candidate_stored keyed (List.mem_filter.mp (List.mem_mergeSort.mp inside)).1).1] at at_; cases at_; exact met) evaluated_).trans
      (fired_rekinds evaluated (some write) dropped firings)
    have keyedM : KeyedBy (fireAll (some write) firings (evaluated.recordDropped dropped)).openItems := by
      intro id item at_
      obtain ⟨kind, back⟩ := moved.items id
      rw [at_] at back
      obtain ⟨old, stored, rfl⟩ := Option.map_eq_some_iff.mp back.symm
      exact keyed _ old stored
    refine next keyedM _ ran fun f inside => ?_
    rcases List.mem_append.mp inside with old | new
    · exact (start f old).moved moved
    · rcases contests_from resolved f new with now | before_
      · rcases evaluations_fired _ _ _ evaluated_ f now with none_ | ⟨trigger, read⟩
        · cases none_
        · obtain ⟨candidate, unskipped⟩ := List.mem_filter.mp (List.mem_mergeSort.mp read)
          obtain ⟨kind, at_⟩ := moved.items f.id
          rw [(candidate_stored keyed candidate).1, Option.map_some] at at_
          exact ⟨⟨_, fireAll_queued _ _ _ f new⟩, ⟨_, at_⟩, by simpa using unskipped⟩
      · exact (start f before_).moved moved

/-- What a firing interrupts is read off its item's place and the scope occurrences. -/
theorem interrupts_moved {host : Occurrence} {opened : Option ScopeOccurrenceId} (same : Rekinds s t) (f : OpenItem) (kind : OpenKind) :
    interrupts ctx t host opened { f with kind } = interrupts ctx s host opened f := by
  have owned : ∀ host, t.ownedBy host = s.ownedBy host := fun host => by unfold State.ownedBy; rw [same.owners, same.scopes]
  have region : ∀ withdraw : Withdrawal, withdraw.region t = withdraw.region s := fun withdraw => by
    cases withdraw <;> simp only [Withdrawal.region, owned, inside_congr same.scopes]
  unfold interrupts
  simp only [region]
  rfl

/-! ## The first evaluation: what a begin, a catch and an instance's start evaluate themselves -/

/-- The state stores `item` under its identifier with some kind, Conditional exactly where `item`'s is: what stands of an
item read before other evaluations rekinded it. -/
def Shaped (s : State) (item : OpenItem) : Prop :=
  ∃ kind : OpenKind, s.openItems[item.id]? = some { item with kind } ∧
    (kind.view.conditional = none ↔ item.kind.view.conditional = none)

theorem Shaped.of_stored {item : OpenItem} (stored : s.openItems[item.id]? = some item) : Shaped s item :=
  ⟨item.kind, stored, Iff.rfl⟩

/-- What a condition reads is the same after a rekinding, for the item under any kind. -/
theorem rekind_reads (s : State) (id : ItemKey) (kind now : OpenKind) (item : OpenItem) (condition : Expression) :
    predicateHolds ctx (s.rekindItem id kind) (homeScope (s.rekindItem id kind) { item with kind := now }) condition =
      predicateHolds ctx s (homeScope s item) condition := by
  have home : homeScope (s.rekindItem id kind) { item with kind := now } = homeScope s item := by
    have owner : homeOwner { item with kind := now } = homeOwner item := by unfold homeOwner OpenItem.attachedTo; rfl
    rw [rekindItem_eq]; unfold homeScope; rw [owner]; rfl
  rw [home]
  unfold predicateHolds State.evalContext
  rw [visible_congr (s := s) (t := s.rekindItem id kind) (by rw [rekindItem_eq]) (by rw [rekindItem_eq]),
    show (s.rekindItem id kind).logicalTimeMs = s.logicalTimeMs by rw [rekindItem_eq]]

/-- **An evaluation leaves its item accurate and in shape**, whatever kind the state holds of it by now. -/
theorem evaluate_leaves (edge : ctx.program.options.conditionalRetrigger = .edge) {item : OpenItem}
    {trigger : ConditionTrigger} {fires : Bool} (keyed : KeyedBy s.openItems) (shaped : Shaped s item)
    (condition : itemCondition? ctx item = some trigger) (ran : evaluateItem ctx item trigger s = .ok (t, fires)) :
    Quiet ctx (fun id => decide (id = item.id)) t ∧ Shaped t item := by
  have keyed' := evaluate_keyed ran keyed
  obtain ⟨kind, stored, alike⟩ := shaped
  have own : ∀ {after : OpenKind}, t.openItems[item.id]? = some { item with kind := after } →
      Accurate ctx t { item with kind := after } trigger → Quiet ctx (fun id => decide (id = item.id)) t := fun at_ accurate =>
    ⟨keyed', fun id other condition' calm at' met => by
      obtain rfl := of_decide_eq_true calm
      rw [at_] at at'; cases at'
      cases condition.symm.trans (show itemCondition? ctx item = some condition' from met)
      exact accurate⟩
  unfold evaluateItem at ran
  cases seen : item.kind.view.conditional with
  | none =>
    simp only [seen] at ran
    cases ran
    exact ⟨own stored (.inl (alike.mpr seen)), kind, stored, alike⟩
  | some detail =>
    simp only [seen, edge, bind, Except.bind] at ran
    cases reads : predicateHolds ctx s (homeScope s item) trigger.condition with
    | error => rw [reads] at ran; cases ran
    | ok value =>
      rw [reads] at ran
      cases ran
      have at_ : (s.rekindItem item.id (.conditional { detail with lastValue := some value })).openItems[item.id]? =
          some { item with kind := .conditional { detail with lastValue := some value } } := by
        rw [rekindItem_eq]
        simp only [Std.ExtTreeMap.getElem?_modify_self, stored, Option.map_some]
      refine ⟨own at_ (.inr ⟨_, value, rfl, rfl, (rekind_reads ..).trans reads⟩), _, at_, ?_⟩
      rw [seen]
      exact ⟨fun empty => (by cases empty), fun empty => (by cases empty)⟩

/-- An evaluation keeps the shape of every item read beside it. -/
theorem Shaped.evaluated (edge : ctx.program.options.conditionalRetrigger = .edge) {item other : OpenItem}
    {trigger : ConditionTrigger} {fires : Bool} (keyed : KeyedBy s.openItems) (shaped : Shaped s item) (beside : Shaped s other)
    (condition : itemCondition? ctx item = some trigger) (ran : evaluateItem ctx item trigger s = .ok (t, fires)) :
    Shaped t other := by
  by_cases same : other.id = item.id
  · obtain ⟨one, atOne, likeOne⟩ := shaped
    obtain ⟨two, atTwo, likeTwo⟩ := beside
    obtain ⟨-, after, at_, like⟩ := evaluate_leaves edge keyed ⟨one, atOne, likeOne⟩ condition ran
    have look : s.openItems[other.id]? = s.openItems[item.id]? := by rw [same]
    have equal := Option.some.inj (atOne.symm.trans (look.symm.trans atTwo))
    refine ⟨after, ?_, ?_⟩
    · rw [show t.openItems[other.id]? = t.openItems[item.id]? by rw [same], at_]
      exact congrArg (fun found : OpenItem => some { found with kind := after }) equal
    · have kinds : one = two := congrArg OpenItem.kind equal
      exact like.trans (likeOne.symm.trans (kinds ▸ likeTwo))
  · obtain ⟨kind, stored, alike⟩ := beside
    exact ⟨kind, ((evaluate_other ran).1 _ same).trans stored, alike⟩

/-- **A run of evaluations leaves accurate what it evaluates and what was accurate**, repeated items included. -/
theorem evaluations_settle (edge : ctx.program.options.conditionalRetrigger = .edge) :
    ∀ (pairs : List (OpenItem × ConditionTrigger)) (cur : State) (acc : List OpenItem), KeyedBy cur.openItems →
      (∀ pair ∈ pairs, Shaped cur pair.1 ∧ itemCondition? ctx pair.1 = some pair.2) →
      ∀ {after fired}, evaluations ctx pairs (cur, acc) = .ok (after, fired) → KeyedBy after.openItems ∧
        ∀ id : ItemKey, Quiet ctx (fun key => decide (key = id)) cur ∨ (∃ pair ∈ pairs, pair.1.id = id) →
          Quiet ctx (fun key => decide (key = id)) after
  | [], cur, _, keyed, _, _, _, ran => by
    cases ran
    exact ⟨keyed, fun _ settled => settled.resolve_right fun ⟨_, inside, _⟩ => by cases inside⟩
  | (item, trigger) :: rest, cur, acc, keyed, each, after, fired, ran => by
    unfold evaluations at ran
    rw [List.foldlM_cons] at ran
    simp only [bind, Except.bind] at ran
    obtain ⟨shaped, condition⟩ := each _ (List.mem_cons_self ..)
    cases step : evaluateItem ctx item trigger cur with
    | error => simp only [step] at ran; cases ran
    | ok made =>
      obtain ⟨next, fires⟩ := made
      simp only [step, pure, Except.pure] at ran
      obtain ⟨own, -⟩ := evaluate_leaves edge keyed shaped condition step
      obtain ⟨others, reads⟩ := evaluate_other step
      obtain ⟨final, onward⟩ := evaluations_settle edge rest next _ own.1 (fun pair inside =>
        ⟨shaped.evaluated edge keyed (each pair (List.mem_cons_of_mem _ inside)).1 condition step,
          (each pair (List.mem_cons_of_mem _ inside)).2⟩) ran
      refine ⟨final, fun id settled => onward id ?_⟩
      by_cases same : id = item.id
      · exact .inl (same ▸ own)
      · refine settled.imp (fun held => ⟨own.1, fun key other condition' calm at_ met => ?_⟩) fun ⟨pair, inside, named⟩ => ?_
        · obtain rfl := of_decide_eq_true calm
          exact reads _ _ (held.2 key other condition' calm ((others key same).symm.trans at_) met)
        · rcases List.mem_cons.mp inside with rfl | inside
          · exact absurd named.symm same
          · exact ⟨pair, inside, named⟩

/-- `evaluateItems` is the run of evaluations of its Conditional items. -/
theorem evaluateItems_evaluations (items : List OpenItem) (s : State) :
    evaluateItems ctx items s = evaluations ctx (items.filterMap fun item => (itemCondition? ctx item).map (item, ·)) (s, []) := by
  have folds : ∀ (items : List OpenItem) (from_ : State × List OpenItem), items.foldlM (fun (state, fired) item =>
      match itemCondition? ctx item with
      | none => pure (state, fired)
      | some trigger => do
        let (state, fires) ← evaluateItem ctx item trigger state
        pure (state, if fires then fired ++ [item] else fired)) from_ =
      evaluations ctx (items.filterMap fun item => (itemCondition? ctx item).map (item, ·)) from_ := by
    intro items
    induction items with
    | nil => intro _; rfl
    | cons item rest next =>
      intro from_
      rw [List.foldlM_cons, List.filterMap_cons]
      cases found : itemCondition? ctx item with
      | none => exact next _
      | some trigger =>
        rw [Option.map_some]
        unfold evaluations
        rw [List.foldlM_cons]
        dsimp only
        cases evaluateItem ctx item trigger from_.1 with
        | error => rfl
        | ok made => exact next _
  exact folds items (s, [])

/-- **The first evaluation of stored items**: each is accurate after it, and so is what was accurate before; items change
their kind alone. -/
theorem evaluateItems_settle (edge : ctx.program.options.conditionalRetrigger = .edge) {items fired : List OpenItem}
    (keyed : KeyedBy s.openItems) (stored : ∀ item ∈ items, s.openItems[item.id]? = some item)
    (ran : evaluateItems ctx items s = .ok (t, fired)) : KeyedBy t.openItems ∧ Rekinds s t ∧
      ∀ item trigger, s.openItems[item.id]? = some item → itemCondition? ctx item = some trigger →
        Accurate ctx s item trigger ∨ item ∈ items → Quiet ctx (fun id => decide (id = item.id)) t := by
  rw [evaluateItems_evaluations] at ran
  obtain ⟨final, settles⟩ := evaluations_settle edge _ s [] keyed (fun pair inside => by
    obtain ⟨item, member, made⟩ := List.mem_filterMap.mp inside
    obtain ⟨trigger, condition, rfl⟩ := Option.map_eq_some_iff.mp made
    exact ⟨.of_stored (stored item member), condition⟩) ran
  refine ⟨final, evaluations_rekinds _ _ _ (fun pair inside old at_ met => by
    obtain ⟨item, member, made⟩ := List.mem_filterMap.mp inside
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp made
    rw [stored item member] at at_; cases at_; exact met) ran, fun item trigger at_ condition settled => settles item.id ?_⟩
  refine settled.imp (fun accurate => ⟨keyed, fun id other condition' calm at' met => ?_⟩) fun member =>
    ⟨(item, trigger), List.mem_filterMap.mpr ⟨item, member, by rw [condition]; rfl⟩, rfl⟩
  obtain rfl := of_decide_eq_true calm
  rw [at_] at at'; cases at'
  rw [condition] at met; cases met
  exact accurate

/-- **Every condition in `scope` stands on an Event Sub-Process start of it, alone**: what `standingStarts` finds. -/
def Listed (ctx : Ctx) (s : State) (scope : ScopeOccurrenceId) : Prop :=
  ∀ item ∈ itemList s.openItems, item.scope = scope → (itemCondition? ctx item).isSome = true → item.passive = true ∧
    (∃ child ∈ s.childrenOf ctx.program scope, StartOf ctx child item.element) ∧
    ∀ other ∈ itemList s.openItems, other.element = item.element → other.scope = scope → other.passive = true → other.id = item.id

/-- An item a `Rekinds` state holds is one the earlier state held, but for its kind. -/
theorem Rekinds.back (same : Rekinds s t) (keyed : KeyedBy s.openItems) {after : OpenItem} (inside : after ∈ itemList t.openItems) :
    ∃ (item : OpenItem) (kind : OpenKind), s.openItems[item.id]? = some item ∧ after = { item with kind } := by
  obtain ⟨id, at_⟩ := mem_itemList.mp inside
  obtain ⟨kind, moved⟩ := same.items id
  rw [at_] at moved
  obtain ⟨item, stored, named⟩ := Option.map_eq_some_iff.mp moved.symm
  obtain rfl := keyed _ _ stored
  exact ⟨item, kind item, stored, named.symm⟩

/-- An item that is a condition's by kind in the later state was one before. -/
theorem Rekinds.met (same : Rekinds s t) (keyed : KeyedBy s.openItems) {item : OpenItem} {kind : OpenKind} (stored : s.openItems[item.id]? = some item)
    (inside : { item with kind } ∈ itemList t.openItems) (met : kind.view.conditional ≠ none) : item.kind.view.conditional ≠ none := by
  obtain ⟨old, stood, alike⟩ := same.queues.items _ inside
  obtain ⟨_, at_⟩ := mem_itemList.mp stood
  obtain rfl := keyed _ _ at_
  rw [alike.id, stored] at at_; cases at_
  exact alike.conditional met

theorem Listed.rekinds {scope : ScopeOccurrenceId} (listed : Listed ctx s scope) (same : Rekinds s t) (keyed : KeyedBy s.openItems)
    (children : t.childrenOf ctx.program scope = s.childrenOf ctx.program scope) : Listed ctx t scope := by
  intro after inside lies condition
  obtain ⟨item, kind, stored, rfl⟩ := same.back keyed inside
  obtain ⟨passive, child, alone⟩ := listed item (mem_itemList.mpr ⟨_, stored⟩) lies condition
  refine ⟨passive, children ▸ child, fun other inside' element lies' passive' => ?_⟩
  obtain ⟨old, kind', stored', rfl⟩ := same.back keyed inside'
  exact alone old (mem_itemList.mpr ⟨_, stored'⟩) element lies' passive'

/-- **Every condition on a start of `scope` is on an Event Sub-Process's of it, alone.** -/
def Findable (ctx : Ctx) (s : State) (scope : ScopeOccurrenceId) : Prop :=
  ∀ item ∈ itemList s.openItems, item.site = .start → item.scope = scope → (itemCondition? ctx item).isSome = true → item.kind.view.conditional ≠ none →
    (∃ child ∈ s.childrenOf ctx.program scope, StartOf ctx child item.element) ∧
    ∀ other ∈ itemList s.openItems, other.element = item.element → other.scope = scope → other.passive = true → other.id = item.id

theorem Listed.findable {scope : ScopeOccurrenceId} (listed : Listed ctx s scope) : Findable ctx s scope :=
  fun item inside _ lies condition _ => (listed item inside lies condition).2

/-- What stands alone on a start of `scope`, `standingStarts` finds. -/
theorem Findable.found {scope : ScopeOccurrenceId} (findable : Findable ctx s scope) (formed : WellFormed program s) {item : OpenItem}
    (inside : item ∈ itemList s.openItems) (at_ : item.site = .start) (lies : item.scope = scope) (condition : (itemCondition? ctx item).isSome = true)
    (met : item.kind.view.conditional ≠ none) :
    item ∈ standingStarts ctx s scope := by
  have passive := passive_start.mpr at_
  obtain ⟨⟨child, member, header, payload, triggered, isScope, starts, named⟩, alone⟩ := findable item inside at_ lies condition met
  unfold standingStarts
  refine List.mem_filterMap.mpr ⟨child, member, ?_⟩
  simp only [isScope, starts, named, bind, Option.bind_some]
  rw [itemsIn_eq formed.elements]
  have fits : item ∈ (itemList s.openItems).filter (fun other => other.byElement == some item.element.value) :=
    List.mem_filter.mpr ⟨inside, by rw [byElement_def]; exact beq_self_eq_true _⟩
  cases look : ((itemList s.openItems).filter (fun other => other.byElement == some item.element.value)).find?
      (fun item => item.scope == scope && item.passive) with
  | none =>
    have never := List.find?_eq_none.mp look item fits
    simp [lies, passive] at never
  | some other =>
    have picked := List.find?_some look
    obtain ⟨inside', element⟩ := List.mem_filter.mp (List.mem_of_find?_eq_some look)
    simp only [Bool.and_eq_true, beq_iff_eq] at picked
    rw [byElement_def, beq_iff_eq] at element
    have same := alone other inside' (congrArg ElementId.mk (Option.some.inj element)) picked.1 picked.2
    obtain ⟨_, atOther⟩ := mem_itemList.mp inside'
    obtain ⟨_, atItem⟩ := mem_itemList.mp inside
    obtain rfl := formed.distinct.items _ _ atOther
    obtain rfl := formed.distinct.items _ _ atItem
    rw [same, atItem] at atOther
    rw [Option.some.inj atOther]

/-- **`Hooks.evaluateBegun` in the lane.** Where the items the begin opens are its boundaries' and arms' (`attached`) and
what stands on the starts of the scope occurrence it entered (`starts`), every condition is accurate after it or withdrawn,
but what the begin opened where a firing from outside interrupts it, and the begun occurrence's own, which its behaviour
evaluates (`behaveCatch`) unless a firing of what the begin opened interrupts it. -/
theorem begun_settles (edge : ctx.program.options.conditionalRetrigger = .edge) {host : Occurrence} {boundaries interrupted : Bool}
    {opened : Option ScopeOccurrenceId} {doomed : State → OpenItem → Prop}
    (kept : Upkept ctx (opensItem host opened · = true) doomed s) (formed : WellFormed ctx.program s)
    (attached : ∀ item ∈ itemList s.openItems, (itemCondition? ctx item).isSome = true → item.kind.view.conditional ≠ none → item.attachedTo = some host.id → boundaries = true)
    (starts : ∀ scope, opened = some scope → Listed ctx s scope)
    {writes : List WriteEvent} (covers : ∀ write ∈ s.writes.drop s.draft.offered, write ∈ writes)
    (ran : evaluateBegun ctx host boundaries opened writes s = .ok (t, interrupted))
    (still : ∀ item kind, doomed s item → doomed t { item with kind }) :
    Rekinds s t ∧ ∀ item ∈ itemList t.openItems, ∀ trigger, itemCondition? ctx item = some trigger →
      Accurate ctx t item trigger ∨ doomed t item ∨
        (opensItem host opened item = true ∧ (((∃ f, Launched (opensItem host opened) t f ∧ interrupts ctx t host opened f = true) ∧
            interrupted = true ∧ writes ≠ []) ∨
          (item.id.occurrence = host.id ∧ (interrupted = true → (∃ f, Launched (!opensItem host opened ·) t f ∧
            interrupts ctx t host opened f = true) ∧ (boundaries = true ∨ opened ≠ none))))) := by
  unfold evaluateBegun at ran
  obtain ⟨⟨mid, wrote⟩, offered, ran⟩ := Laws.ok_bind ran
  obtain ⟨formedM, moved, settles⟩ := offerBeside_settles edge (opensItem_blind host opened) _ formed offered
  have frame := Laws.Subscriptions.offerBeside_armFrame offered
  have launched := offerBeside_launched (opensItem_blind host opened) _ formed.distinct.items offered
  dsimp only at ran
  split at ran
  · rename_i struck
    cases ran
    obtain ⟨f, inWrote, interrupts_⟩ := List.any_eq_true.mp struck
    refine ⟨moved, fun item inside trigger condition => ?_⟩
    rcases kept.offers edge (opensItem_blind host opened) formed covers offered still item inside trigger condition with fine | skipped | doom
    · exact .inl fine
    · refine .inr (.inr ⟨skipped, .inl ⟨⟨f, launched f inWrote, interrupts_⟩, rfl, fun none_ => ?_⟩⟩)
      subst none_
      cases offered; cases inWrote
    · exact .inr (.inl doom)
  rename_i unstruck
  obtain ⟨⟨evaluated, fired⟩, evaluation, ran⟩ := Laws.ok_bind ran
  obtain ⟨⟨firings, dropped⟩, resolved, ran⟩ := Laws.ok_bind ran
  cases ran
  have children : ∀ scope, mid.childrenOf ctx.program scope = s.childrenOf ctx.program scope := fun scope => by
    unfold State.childrenOf State.scopeOf?; rw [frame.scopeMap, frame.slots]
  have inList : ∀ item ∈ itemList mid.openItems, (itemCondition? ctx item).isSome = true → item.kind.view.conditional ≠ none → opensItem host opened item = true →
      item.id.occurrence = host.id ∨ item ∈ (if boundaries then inOpenOrder ctx.positionLe (mid.attachedItems host.id) else []) ++
        (opened.map (standingStarts ctx mid)).getD [] := by
    intro item inside condition met opens
    unfold opensItem at opens
    simp only [Bool.or_eq_true, beq_iff_eq] at opens
    rcases opens with (own | hangs) | lies
    · exact .inl own
    · refine .inr (List.mem_append_left _ ?_)
      obtain ⟨old, kind, stored, rfl⟩ := moved.back formed.distinct.items inside
      rw [attached old (mem_itemList.mpr ⟨_, stored⟩) condition (moved.met formed.distinct.items stored inside met) hangs, ite_eq_left rfl, mem_inOpenOrder,
        attachedItems_eq formedM.attached]
      exact List.mem_filter.mpr ⟨inside, beq_iff_eq.mpr hangs⟩
    · refine .inr (List.mem_append_right _ ?_)
      cases opened with
      | none => cases lies
      | some scope =>
      have same : (item.scope == scope) = true := lies
      have listed := (starts scope rfl).rekinds moved formed.distinct.items (children scope)
      exact listed.findable.found formedM inside (passive_start.mp (listed item inside (beq_iff_eq.mp same) condition).1) (beq_iff_eq.mp same) condition met
  have storedAll : ∀ item ∈ (if boundaries then inOpenOrder ctx.positionLe (mid.attachedItems host.id) else []) ++
      (opened.map (standingStarts ctx mid)).getD [], mid.openItems[item.id]? = some item := by
    intro item inside
    have of_mem : ∀ {item : OpenItem}, item ∈ itemList mid.openItems → mid.openItems[item.id]? = some item := fun inside => by
      obtain ⟨_, at_⟩ := mem_itemList.mp inside
      obtain rfl := formedM.distinct.items _ _ at_
      exact at_
    refine of_mem ?_
    rcases List.mem_append.mp inside with hung | standing
    · split at hung
      · rw [mem_inOpenOrder, attachedItems_eq formedM.attached] at hung
        exact (List.mem_filter.mp hung).1
      · cases hung
    · cases opened with
      | none => cases standing
      | some scope =>
        obtain ⟨child, -, standing⟩ := List.mem_filterMap.mp standing
        obtain ⟨_, _, standing⟩ := Option.bind_eq_some_iff.mp standing
        obtain ⟨_, _, standing⟩ := Option.bind_eq_some_iff.mp standing
        obtain ⟨_, _, standing⟩ := Option.bind_eq_some_iff.mp standing
        rw [itemsIn_eq formedM.elements] at standing
        exact (List.mem_filter.mp (List.mem_of_find?_eq_some standing)).1
  have opensAll : ∀ item ∈ (if boundaries then inOpenOrder ctx.positionLe (mid.attachedItems host.id) else []) ++
      (opened.map (standingStarts ctx mid)).getD [], opensItem host opened item = true := by
    intro item inside
    unfold opensItem
    rcases List.mem_append.mp inside with hung | standing
    · split at hung
      · rw [mem_inOpenOrder, attachedItems_eq formedM.attached] at hung
        have hangs := (List.mem_filter.mp hung).2
        simp only [hangs, Bool.or_true, Bool.true_or]
      · cases hung
    · cases opened with
      | none => cases standing
      | some scope =>
        obtain ⟨child, -, standing⟩ := List.mem_filterMap.mp standing
        obtain ⟨_, _, standing⟩ := Option.bind_eq_some_iff.mp standing
        obtain ⟨_, _, standing⟩ := Option.bind_eq_some_iff.mp standing
        obtain ⟨_, _, standing⟩ := Option.bind_eq_some_iff.mp standing
        have lies := List.find?_some standing
        simp only [Bool.and_eq_true] at lies
        rw [Bool.or_eq_true]
        exact .inr lies.1
  obtain ⟨keyedE, onward, evaluates⟩ := evaluateItems_settle edge formedM.distinct.items storedAll evaluation
  have sameItems : (fireAll none firings (evaluated.recordDropped dropped)).openItems = evaluated.openItems := by
    rw [Laws.Subscriptions.fireAll_openItems, recordDropped_eq]
  have later := onward.trans (fired_rekinds evaluated none dropped firings)
  have whole := moved.trans later
  have own_ : (wrote ++ firings).any (interrupts ctx (fireAll none firings (evaluated.recordDropped dropped)) host opened) = true →
      (∃ f, Launched (!opensItem host opened ·) (fireAll none firings (evaluated.recordDropped dropped)) f ∧
        interrupts ctx (fireAll none firings (evaluated.recordDropped dropped)) host opened f = true) ∧ (boundaries = true ∨ opened ≠ none) := fun any_ => by
    obtain ⟨f, inside, interrupts_⟩ := List.any_eq_true.mp any_
    rcases List.mem_append.mp inside with old | new
    · refine absurd (List.any_eq_true.mpr ⟨f, old, ?_⟩) unstruck
      exact (interrupts_moved later f f.kind).symm.trans interrupts_
    · refine ⟨⟨f, ⟨⟨_, fireAll_queued _ _ _ f new⟩, ?_, ?_⟩, interrupts_⟩, ?_⟩
      all_goals
        have read := (contests_from resolved f new).resolve_right (by simp)
        rw [evaluateItems_evaluations] at evaluation
        obtain ⟨trigger, pair⟩ := (evaluations_fired _ _ _ evaluation f read).resolve_left (by simp)
        obtain ⟨g, listed, made⟩ := List.mem_filterMap.mp pair
        obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp made
        obtain rfl : g = f := congrArg Prod.fst same
      · obtain ⟨kind, at_⟩ := later.items g.id
        rw [storedAll g listed, Option.map_some] at at_
        exact ⟨_, at_⟩
      · rw [Bool.not_eq_eq_eq_not, Bool.not_false]
        exact opensAll g listed
      · cases asks : boundaries with
        | true => exact .inl rfl
        | false =>
          refine .inr fun none_ => ?_
          subst none_
          rw [asks] at listed; cases listed
  refine ⟨whole, fun after inside trigger condition => ?_⟩
  obtain ⟨item, kind, stored, rfl⟩ := whole.back formed.distinct.items inside
  have base : itemCondition? ctx item = some trigger := condition
  obtain ⟨_, at_⟩ := mem_itemList.mp inside
  dsimp only at at_
  obtain rfl := keyedE _ _ ((congrArg (·[_]?) sameItems).symm.trans at_)
  have finally_ : ∀ {read : OpenItem}, mid.openItems[read.id]? = some read → read.id = item.id → itemCondition? ctx read = some trigger →
      Accurate ctx mid read trigger ∨ read ∈ _ → Accurate ctx _ { item with kind } trigger := fun look same condition' how =>
    ((evaluates _ trigger look condition' how).fired none firings dropped).2 item.id _ trigger (by rw [same]; exact decide_eq_true rfl) at_ condition
  obtain ⟨middle, atMid⟩ := moved.items item.id
  rw [stored, Option.map_some] at atMid
  have insideMid : { item with kind := middle item } ∈ itemList mid.openItems := mem_itemList.mpr ⟨_, atMid⟩
  have settled : Accurate ctx s item trigger ∨ (opensItem host opened item = false ∧
      ∃ write ∈ writes, offer ctx s write item = some (item, trigger)) → Accurate ctx _ { item with kind } trigger :=
    fun how => finally_ (read := { item with kind := middle item }) atMid rfl condition
      (.inl ((settles item trigger stored condition how).2 item.id _ trigger (decide_eq_true rfl) atMid condition))
  cases skipped : opensItem host opened item with
  | true =>
    by_cases calm : kind.view.conditional = none
    · exact .inl (.inl calm)
    rcases inList _ insideMid (show (itemCondition? ctx item).isSome = true by rw [base]; rfl)
      (later.met (item := { item with kind := middle item }) formedM.distinct.items atMid inside calm)
      ((opensItem_blind host opened item _).trans skipped) with own | listed
    · exact .inr (.inr ⟨(opensItem_blind host opened item _).trans skipped, .inr ⟨own, own_⟩⟩)
    · exact .inl (finally_ (read := { item with kind := middle item }) atMid rfl condition (.inr listed))
  | false =>
    rcases kept.2 item (mem_itemList.mpr ⟨_, stored⟩) trigger condition with accurate | owed | awaited | doom
    · exact .inl (settled (.inl accurate))
    · obtain ⟨write, waits, to⟩ := owed
      exact .inl (settled (.inr ⟨skipped, write, covers write waits, to.2⟩))
    · rw [skipped] at awaited; cases awaited
    · exact .inr (.inl (still item _ doom))

/-- **What a first evaluation leaves**: where it reads every item that awaits one, each condition is accurate or still doomed. -/
theorem evaluated_free (edge : ctx.program.options.conditionalRetrigger = .edge) {awaits : OpenItem → Prop}
    {doomed : State → OpenItem → Prop} {items fired : List OpenItem} {mid : State}
    (settled : ∀ item ∈ itemList s.openItems, ∀ trigger, itemCondition? ctx item = some trigger → Accurate ctx s item trigger ∨ awaits item ∨ doomed s item)
    (keyed : KeyedBy s.openItems) (stored : ∀ item ∈ items, s.openItems[item.id]? = some item)
    (reads : ∀ item ∈ itemList s.openItems, (itemCondition? ctx item).isSome = true → item.kind.view.conditional ≠ none → awaits item → item ∈ items)
    (ran : evaluateItems ctx items s = .ok (mid, fired)) (write : Option WriteEvent) (firings : List OpenItem) (dropped : List DroppedFact)
    (still : Rekinds s (fireAll write firings (mid.recordDropped dropped)) →
      ∀ item kind, doomed s item → doomed (fireAll write firings (mid.recordDropped dropped)) { item with kind }) :
    Rekinds s (fireAll write firings (mid.recordDropped dropped)) ∧
      ∀ item ∈ itemList (fireAll write firings (mid.recordDropped dropped)).openItems, ∀ trigger, itemCondition? ctx item = some trigger →
        Accurate ctx (fireAll write firings (mid.recordDropped dropped)) item trigger ∨ doomed (fireAll write firings (mid.recordDropped dropped)) item := by
  obtain ⟨keyedM, onward, evaluates⟩ := evaluateItems_settle edge keyed stored ran
  have whole := onward.trans (fired_rekinds mid write dropped firings)
  refine ⟨whole, fun after inside trigger condition => ?_⟩
  obtain ⟨item, kind, at_, rfl⟩ := whole.back keyed inside
  have base : itemCondition? ctx item = some trigger := condition
  have member := mem_itemList.mpr ⟨_, at_⟩
  by_cases calm : kind.view.conditional = none
  · exact .inl (.inl calm)
  have met := whole.met keyed at_ inside calm
  obtain ⟨_, atT⟩ := mem_itemList.mp inside
  have sameItems : (fireAll write firings (mid.recordDropped dropped)).openItems = mid.openItems := by
    rw [Laws.Subscriptions.fireAll_openItems, recordDropped_eq]
  obtain rfl := keyedM _ _ ((congrArg (·[_]?) sameItems).symm.trans atT)
  have fine := fun how => ((evaluates item trigger at_ base how).fired write firings dropped).2 item.id _ trigger
    (decide_eq_true rfl) atT condition
  rcases settled item member trigger base with accurate | awaited | doom
  · exact .inl (fine (.inl accurate))
  · exact .inl (fine (.inr (reads item member (by rw [base]; rfl) met awaited)))
  · exact .inr (still whole item kind doom)

/-- **A first evaluation in the lane**: where it reads every item that awaits one, none is left waiting. -/
theorem Upkept.evaluated (edge : ctx.program.options.conditionalRetrigger = .edge) {awaits : OpenItem → Prop}
    {doomed : State → OpenItem → Prop} {items fired : List OpenItem} {mid : State} (kept : Upkept ctx awaits doomed s)
    (keyed : KeyedBy s.openItems) (stored : ∀ item ∈ items, s.openItems[item.id]? = some item)
    (reads : ∀ item ∈ itemList s.openItems, (itemCondition? ctx item).isSome = true → item.kind.view.conditional ≠ none → awaits item → item ∈ items)
    (ran : evaluateItems ctx items s = .ok (mid, fired)) (write : Option WriteEvent) (firings : List OpenItem) (dropped : List DroppedFact)
    (still : ∀ item kind, doomed s item → doomed (fireAll write firings (mid.recordDropped dropped)) { item with kind }) :
    Upkept ctx (fun _ => False) doomed (fireAll write firings (mid.recordDropped dropped)) := by
  obtain ⟨whole, settled⟩ := evaluated_free edge (awaits := awaits)
    (doomed := fun u item => (∃ trigger, itemCondition? ctx item = some trigger ∧ Owed ctx u item trigger) ∨ doomed u item)
    (fun item inside trigger condition => (kept.2 item inside trigger condition).imp_right fun rest =>
      rest.elim (fun owed => .inr (.inl ⟨trigger, condition, owed⟩)) (·.imp_right .inr)) keyed stored reads ran write firings dropped
    fun whole item kind => Or.imp (fun ⟨trigger, condition, one, waits, to⟩ =>
      ⟨trigger, condition, one, by rw [whole.writes, whole.offered]; exact waits, to.1, whole.offers one kind to.2⟩) (still item kind)
  refine ⟨by rw [whole.offered, whole.writes]; exact kept.1, fun item inside trigger condition => (settled item inside trigger condition).imp_right ?_, kept.sorts.rekinds whole⟩
  rintro (⟨other, same, owed⟩ | doom)
  · cases same.symm.trans condition; exact .inl owed
  · exact .inr (.inr doom)

/-- What an index of the state lists, the state stores. -/
theorem standing_stored (formed : WellFormed program s) (scope : ScopeOccurrenceId) :
    ∀ item ∈ standingStarts ctx s scope, s.openItems[item.id]? = some item := by
  intro item standing
  obtain ⟨child, -, standing⟩ := List.mem_filterMap.mp standing
  obtain ⟨_, _, standing⟩ := Option.bind_eq_some_iff.mp standing
  obtain ⟨_, _, standing⟩ := Option.bind_eq_some_iff.mp standing
  obtain ⟨_, _, standing⟩ := Option.bind_eq_some_iff.mp standing
  rw [itemsIn_eq formed.elements] at standing
  obtain ⟨_, at_⟩ := mem_itemList.mp (List.mem_filter.mp (List.mem_of_find?_eq_some standing)).1
  obtain rfl := formed.distinct.items _ _ at_
  exact at_

/-- **`Hooks.evaluateRoot` in the lane**: an instance's start evaluates what stood unevaluated on its root's starts. -/
theorem root_settles (edge : ctx.program.options.conditionalRetrigger = .edge) {root : ScopeOccurrenceId} {interrupted : Bool}
    {doomed : State → OpenItem → Prop} (kept : Upkept ctx (fun item => item.site = .start ∧ item.scope = root) doomed s) (formed : WellFormed ctx.program s)
    (starts : Findable ctx s root) (ran : evaluateRoot ctx root s = .ok (t, interrupted))
    (still : ∀ item kind, doomed s item → doomed t { item with kind }) : Upkept ctx (fun _ => False) doomed t := by
  unfold evaluateRoot at ran
  obtain ⟨⟨mid, fired⟩, evaluation, ran⟩ := Laws.ok_bind ran
  obtain ⟨⟨firings, dropped⟩, -, ran⟩ := Laws.ok_bind ran
  obtain ⟨_, -, ran⟩ := Laws.ok_bind ran
  cases ran
  exact kept.evaluated edge formed.distinct.items (standing_stored formed root)
    (fun item inside condition met lies => starts.found formed inside lies.1 lies.2 condition met) evaluation none firings dropped still

/-- **`Hooks.behaveCatch` in the lane**: a catch's behaviour evaluates its own item. -/
theorem catch_settles (edge : ctx.program.options.conditionalRetrigger = .edge) {occurrence : Occurrence}
    {doomed : State → OpenItem → Prop} (kept : Upkept ctx (·.id.occurrence = occurrence.id) doomed s) (formed : WellFormed ctx.program s)
    (ran : behaveCatch ctx occurrence s = .ok t) (still : ∀ item kind, doomed s item → doomed t { item with kind }) :
    Upkept ctx (fun _ => False) doomed t := by
  unfold behaveCatch at ran
  obtain ⟨⟨mid, fired⟩, evaluation, ran⟩ := Laws.ok_bind ran
  cases ran
  have quiet : mid.recordDropped [] = mid := by rw [recordDropped_eq]; simp
  have own := Laws.Hooks.ownItems_eq_filter formed.distinct.items occurrence.id
  have settled := kept.evaluated edge formed.distinct.items (items := s.ownItems occurrence.id) (fun item inside => by
      rw [own] at inside
      obtain ⟨_, at_⟩ := mem_itemList.mp (List.mem_filter.mp inside).1
      obtain rfl := formed.distinct.items _ _ at_
      exact at_)
    (fun item inside _ _ same => by rw [own]; exact List.mem_filter.mpr ⟨inside, beq_iff_eq.mpr same⟩) evaluation none fired []
    (by rw [quiet]; exact still)
  rw [quiet] at settled
  exact settled

/-! ## What an interrupted begin opened is withdrawn -/

open Laws.State (RangeKeyed AttachedIndexed)

theorem ranged_withdrawInside (ready : RangeKeyed s) (scope : ScopeOccurrenceId) : RangeKeyed (s.withdrawInside scope) := by
  rw [withdrawInside_eq_of ready]
  exact ⟨ready.scopes, ready.occurrences, ready.occurrenceScopes, keyedBy_filter ready.items _,
    fun item inside => ready.itemScopes item ((mem_itemList_filter ready.items).mp inside).1, ready.held⟩

theorem ranged_disarm (ready : RangeKeyed s) (indexed : AttachedIndexed s) (host : OccurrenceId) : RangeKeyed (s.disarm host) := by
  have fewer : ∀ occurrence ∈ (s.disarm host).occurrences, occurrence ∈ s.occurrences := fun occurrence inside => by
    rw [disarm_eq ready indexed] at inside
    exact (occurrenceList_filter_sublist _ _).subset inside
  refine ⟨?_, ?_, fun occurrence inside => ready.occurrenceScopes occurrence (fewer occurrence inside), ?_, ?_, ?_⟩
  all_goals rw [disarm_eq ready indexed]
  · exact ready.scopes
  · exact occurrencesKeyed_filter ready.occurrences _
  · exact keyedBy_filter ready.items _
  · exact fun item inside => ready.itemScopes item ((mem_itemList_filter ready.items).mp inside).1
  · exact ready.held

/-- What a list of withdrawals inside scope occurrences leaves of one key. -/
theorem withdrawAll_none {key : ItemKey} : ∀ (scopes : List ScopeOccurrence) (t : State), t.openItems[key]? = none →
    (scopes.foldl (fun t entry => t.withdrawInside entry.id) t).openItems[key]? = none
  | [], _, gone => gone
  | entry :: rest, t, gone => withdrawAll_none rest _ (by
      dsimp only; rw [withdrawInside_eq]; simp only [Std.ExtTreeMap.getElem?_filter', gone, Option.filter_none])

/-- **An item inside a withdrawn scope occurrence is gone.** -/
theorem withdrawInside_gone (ready : RangeKeyed s) {item : OpenItem} (stored : s.openItems[item.id]? = some item)
    {scope : ScopeOccurrenceId} (lies : item.scope ∈ s.inside scope) : (s.withdrawInside scope).openItems[item.id]? = none := by
  rw [withdrawInside_eq_of ready]
  simp only [Std.ExtTreeMap.getElem?_filter', stored]
  exact Option.filter_eq_none_iff.mpr fun other same => by cases same; simpa using lies

/-- The same for a list of them. -/
theorem withdrawAll_gone {item : OpenItem} : ∀ (scopes : List ScopeOccurrence) (t : State), RangeKeyed t →
    (t.openItems[item.id]? = some item ∨ t.openItems[item.id]? = none) → (∃ entry ∈ scopes, item.scope ∈ t.inside entry.id) →
    (scopes.foldl (fun t entry => t.withdrawInside entry.id) t).openItems[item.id]? = none
  | [], _, _, _, ⟨_, inside, _⟩ => by cases inside
  | entry :: rest, t, ready, found, ⟨other, inside, lies⟩ => by
    rcases found with stored | gone
    · rcases List.mem_cons.mp inside with rfl | inside
      · exact withdrawAll_none rest _ (withdrawInside_gone ready stored lies)
      · refine withdrawAll_gone rest _ (ranged_withdrawInside ready _) ?_
          ⟨other, inside, by rw [inside_congr (s := t) (by dsimp only; rw [withdrawInside_eq])]; exact lies⟩
        dsimp only
        rw [withdrawInside_eq]
        simp only [Std.ExtTreeMap.getElem?_filter', stored]
        cases kept : Option.filter _ (some item) with
        | none => exact .inr rfl
        | some left => exact .inl (congrArg some (Option.some.inj (Option.filter_eq_some_iff.mp kept).1).symm)
    · exact withdrawAll_none _ _ gone

/-- Firing `f` withdraws `item` at once (`Withdrawal.withdrawFrom`). -/
def Struck (ctx : Ctx) (s : State) (f item : OpenItem) : Prop :=
  ∃ withdraw, withdrawal ctx f = some withdraw ∧ (withdraw.withdrawFrom s).openItems[item.id]? = none

/-- Where the scope occurrence `opened` was entered for `host`: right below the host's own, and owned by it. -/
structure EnteredFor (s : State) (host : Occurrence) (opened : ScopeOccurrenceId) : Prop where
  owner : ∀ entry ∈ s.scopes, entry.id = opened → entry.occurrence = some host.id
  parent : ∃ segment, opened.segments = segment :: host.scope.segments

/-- **What an interrupted begin opened is withdrawn by the firing that interrupts it**, where that firing's item is none the
begin opened: it removes a region around the host. -/
theorem interrupted_struck {host : Occurrence} {opened : Option ScopeOccurrenceId} {f item : OpenItem} (formed : WellFormed program s)
    (stands : host ∈ s.occurrences) (entered : ∀ scope, opened = some scope → EnteredFor s host scope)
    (outside : opensItem host opened f = false) (interrupts_ : interrupts ctx s host opened f = true)
    (stored : s.openItems[item.id]? = some item) (opens : opensItem host opened item = true) : Struck ctx s f item := by
  have inside := mem_itemList.mpr ⟨_, stored⟩
  have standing : item.scope ∈ scopeIds s := formed.owned.itemScopes item inside
  have lies : item.scope = host.scope ∨ opened = some item.scope := by
    unfold opensItem at opens
    simp only [Bool.or_eq_true, beq_iff_eq] at opens
    rcases opens with (own | hangs) | in_
    · obtain ⟨occurrence, member, same, -, scope⟩ := formed.owned.itemOccurrences item inside
      exact .inl (by rw [← scope, ← formed.owned.occurrenceKeys _ member, same, own, formed.owned.occurrenceKeys _ stands])
    · obtain ⟨occurrence, member, same, -, scope⟩ := formed.owned.attachments item inside _ hangs
      exact .inl (by rw [← scope, ← formed.owned.occurrenceKeys _ member, same, formed.owned.occurrenceKeys _ stands])
    · cases opened with
      | none => cases in_
      | some scope => exact .inr (congrArg some (beq_iff_eq.mp (show (item.scope == scope) = true from in_)).symm)
  have within : ∀ {x : ScopeOccurrenceId}, host.scope ∈ s.inside x → item.scope ∈ s.inside x := by
    intro x around
    rcases lies with same | is
    · exact same ▸ around
    · obtain ⟨segment, parent⟩ := (entered _ is).parent
      refine (mem_inside ..).mpr (.inr ((mem_nestedKeys_scopes formed.distinct.scopesKeyed _ _).mpr ?_))
      obtain ⟨entry, member, named⟩ := List.mem_map.mp standing
      refine ⟨entry, member, named, ?_⟩
      rw [parent, below_cons, Bool.or_eq_true, beq_iff_eq]
      rcases (mem_inside ..).mp around with rfl | nested
      · exact .inl rfl
      · exact .inr ((mem_nestedKeys_scopes formed.distinct.scopesKeyed _ _).mp nested).choose_spec.2.2
  -- An opened scope occurrence in a region that is not its own top lies there with the host's.
  have upward : ∀ {x scope : ScopeOccurrenceId}, opened = some scope → scope ∈ s.inside x → scope ≠ x → host.scope ∈ s.inside x := by
    intro x scope is around apart
    obtain ⟨segment, parent⟩ := (entered _ is).parent
    have nested := ((mem_inside ..).mp around).resolve_left apart
    obtain ⟨-, -, -, below⟩ := (mem_nestedKeys_scopes formed.distinct.scopesKeyed _ _).mp nested
    rw [parent, below_cons, Bool.or_eq_true, beq_iff_eq] at below
    rcases below with same | below
    · exact (mem_inside ..).mpr (.inl (ScopeOccurrenceId.ext same))
    · have there := formed.owned.occurrenceScopes _ stands
      obtain ⟨entry, member, named⟩ := List.mem_map.mp there
      exact (mem_inside ..).mpr (.inr ((mem_nestedKeys_scopes formed.distinct.scopesKeyed _ _).mpr ⟨entry, member, named, below⟩))
  have unhung : f.attachedTo ≠ some host.id ∧ ∀ scope, opened = some scope → f.scope ≠ scope := by
    unfold opensItem at outside
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at outside
    refine ⟨outside.1.2, fun scope is => ?_⟩
    subst is
    exact beq_eq_false_iff_ne.mp outside.2
  unfold interrupts at interrupts_
  cases kind : withdrawal ctx f with
  | none => rw [kind] at interrupts_; cases interrupts_
  | some withdraw =>
    rw [kind] at interrupts_
    simp only [Option.any_some, Bool.or_eq_true, List.contains_iff_mem] at interrupts_
    refine ⟨withdraw, kind, ?_⟩
    cases withdraw with
    | arms gateway =>
      rcases interrupts_ with (removes | around) | around
      · cases removes
      · cases around
      · cases opened with
        | none => cases around
        | some scope => simp [Withdrawal.region] at around
    | host owner =>
      have hangs : f.attachedTo = some owner := by
        unfold withdrawal at kind
        split at kind
        · rename_i site
          split at kind
          · split at kind
            · cases kind; unfold OpenItem.attachedTo; rw [site]; rfl
            · cases kind
          · cases kind
        · cases kind
        · dsimp only at kind; split at kind <;> cases kind
        all_goals cases kind
      have around : ∃ entry ∈ s.ownedBy owner, host.scope ∈ s.inside entry.id := by
        rcases interrupts_ with (removes | around) | around
        · exact absurd (hangs.trans (congrArg some (beq_iff_eq.mp removes))) unhung.1
        · exact List.mem_flatMap.mp around
        · cases opened with
          | none => cases around
          | some scope =>
            obtain ⟨entry, owned, around⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp (show _ = true from around))
            refine ⟨entry, owned, upward rfl around fun same => unhung.1 (hangs.trans ?_)⟩
            rw [ownedBy_eq formed.owners] at owned
            obtain ⟨member, owns⟩ := List.mem_filter.mp owned
            exact (beq_iff_eq.mp owns).symm.trans ((entered _ rfl).owner entry member same.symm)
      obtain ⟨entry, owned, around⟩ := around
      show (s.withdrawOccurrence owner).openItems[item.id]? = none
      rw [withdrawOccurrence_def]
      have closed := Laws.Subscriptions.rangeKeyed_closeOwnItems formed.rangeKeyed owner
      have indexed := closeOwnItems_attached formed.distinct.items formed.attached owner
      have scopes : ((s.closeOwnItems owner).disarm owner).scopeMap = s.scopeMap := by
        rw [disarm_eq closed indexed, closeOwnItems_eq _ _ formed.distinct.items]
      refine withdrawAll_gone _ _ ?_ ?_ ⟨entry, owned, by rw [inside_congr scopes]; exact within around⟩
      · exact ranged_disarm closed indexed owner
      · rw [disarm_eq closed indexed, closeOwnItems_eq _ _ formed.distinct.items]
        simp only [Std.ExtTreeMap.getElem?_filter', stored]
        cases kept : Option.filter _ (Option.filter _ (some item)) with
        | none => exact .inr rfl
        | some left =>
          have one := (Option.filter_eq_some_iff.mp kept).1
          exact .inl (congrArg some (Option.some.inj (Option.filter_eq_some_iff.mp one).1).symm)
    | inside scope =>
      have at_ : f.scope = scope := by
        unfold withdrawal at kind
        split at kind
        · split at kind
          · split at kind <;> cases kind
          · cases kind
        · cases kind
        · dsimp only at kind
          split at kind
          · cases kind; rfl
          · cases kind
        all_goals cases kind
      have around : host.scope ∈ s.inside scope := by
        rcases interrupts_ with (removes | around) | around
        · cases removes
        · exact around
        · cases opened with
          | none => cases around
          | some within_ => exact upward rfl (List.contains_iff_mem.mp (show _ = true from around)) fun same => unhung.2 _ rfl (at_.trans same.symm)
      show ((s.withdrawHost scope).withdrawInside scope).openItems[item.id]? = none
      rcases withdrawHost_cases s scope with same | ⟨owner, same⟩ <;> rw [same]
      · exact withdrawInside_gone formed.rangeKeyed stored (within around)
      · have scopes : (s.disarm owner).scopeMap = s.scopeMap := by rw [disarm_eq formed.rangeKeyed formed.attached]
        have ready := formed.rangeKeyed
        have left : (s.disarm owner).openItems[item.id]? = some item ∨ (s.disarm owner).openItems[item.id]? = none := by
          rw [disarm_eq ready formed.attached]
          simp only [Std.ExtTreeMap.getElem?_filter', stored]
          cases kept : Option.filter _ (some item) with
          | none => exact .inr rfl
          | some left => exact .inl (congrArg some (Option.some.inj (Option.filter_eq_some_iff.mp kept).1).symm)
        rcases left with stays | gone
        · exact withdrawInside_gone (ranged_disarm ready formed.attached owner) stays (by rw [inside_congr scopes]; exact within around)
        · rw [withdrawInside_eq]; simp only [Std.ExtTreeMap.getElem?_filter', gone, Option.filter_none]

/-! ## The unit's conclusion -/

/-- **`Hooks.written` in the lane**: a unit's conclusion empties the log and offers what no stage offered yet, after which
every condition is accurate or withdrawn: the invariant between units. `journalled` is what `Step.journalDraft` leaves. -/
theorem written_settles (edge : ctx.program.options.conditionalRetrigger = .edge) {doomed : State → OpenItem → Prop} {journalled : State}
    (kept : Upkept ctx (fun _ => False) doomed s) (same : WroteAt s journalled State.root) (variables : journalled.variables = s.variables)
    (formed : WellFormed ctx.program journalled) (ran : offerWrites ctx (s.writes.drop s.draft.offered) journalled = .ok t)
    (still : ∀ item kind, doomed s item → doomed t { item with kind }) :
    Rekinds journalled t ∧ ∀ item ∈ itemList t.openItems, ∀ trigger, itemCondition? ctx item = some trigger →
      Accurate ctx t item trigger ∨ doomed t item := by
  unfold offerWrites at ran
  obtain ⟨⟨after, fired⟩, offered, ran⟩ := Laws.ok_bind ran
  cases ran
  obtain ⟨-, moved, settles⟩ := offerBeside_settles edge (skip := fun _ => false) (fun _ _ => rfl) _ formed offered
  refine ⟨moved, fun later inside trigger condition => ?_⟩
  obtain ⟨item, kind, stored, rfl⟩ := moved.back formed.distinct.items inside
  have base : itemCondition? ctx item = some trigger := condition
  obtain ⟨key, at_⟩ := mem_itemList.mp inside
  obtain ⟨after_, found⟩ := moved.items item.id
  rw [stored, Option.map_some] at found
  have settled := fun how => settles item trigger stored base how
  have fine := fun how => show Accurate ctx t { item with kind } trigger by
    have quiet := settled how
    obtain rfl := quiet.1 _ _ at_
    exact quiet.2 item.id _ trigger (decide_eq_true rfl) at_ condition
  rcases kept.2 item (mem_itemList.mpr ⟨_, same.items ▸ stored⟩) trigger base with accurate | ⟨write, waits, to⟩ | awaited | doom
  · exact .inl (fine (.inl (accurate.reads same.scopes variables same.owners same.clock)))
  · exact .inl (fine (.inr ⟨rfl, write, waits, by rw [same.offers]; exact to.2⟩))
  · cases awaited
  · exact .inr (still item kind doom)

/-- What `Step.journalDraft` changes, no condition reads. -/
theorem journalled_reads (unit : UnitKey) (cause : Cause) (element : Option ElementId) (owner : ScopeOccurrenceId) (s : State) :
    WroteAt s (Kernel.Step.journalDraft unit cause element owner s) State.root ∧
      (Kernel.Step.journalDraft unit cause element owner s).variables = s.variables := by
  unfold Kernel.Step.journalDraft
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, rfl⟩

/-! ## What a begin opens on the starts of the scope occurrence it entered -/

/-- What an opened subscription adds to the open items: one, at its site, on its element and in its scope occurrence. -/
theorem openSubscription_items (keyed : KeyedBy s.openItems) (kind : OpenKind) (element : ElementId) (scope : ScopeOccurrenceId)
    (site : ItemSite) : KeyedBy (s.openSubscription kind element scope site).1.openItems ∧
      ∃ new : OpenItem, new.element = element ∧ new.scope = scope ∧ new.site = site ∧
        ∀ item ∈ itemList (s.openSubscription kind element scope site).1.openItems, item = new ∨ item ∈ itemList s.openItems := by
  have reserves := reserve_reserves s element scope site.role
  have same := reserves.itemMap.1
  rw [openSubscription_eq, putItem_eq]
  dsimp only
  rw [same]
  refine ⟨keyedBy_insert keyed { id := ⟨_, _, _⟩, position := _, kind := _, element, scope, site }, ?_⟩
  refine ⟨{ id := ⟨_, _, _⟩, position := _, kind := _, element, scope, site }, ?_, ?_, ?_, fun item inside => ((mem_itemList_insert keyed).mp inside).imp id (·.1)⟩ <;> rfl

/-- The items of `scope` stand on the starts of `opened`, one per start, all passive. -/
structure OnStarts (ctx : Ctx) (scope : ScopeOccurrenceId) (opened : List Element) (s : State) : Prop where
  keyed : KeyedBy s.openItems
  stands : ∀ item ∈ itemList s.openItems, item.scope = scope → item.passive = true ∧ ∃ child ∈ opened, StartOf ctx child item.element
  alone : ∀ item ∈ itemList s.openItems, ∀ other ∈ itemList s.openItems, item.scope = scope → other.scope = scope →
    other.element = item.element → other = item

/-- **`openStarts` opens what `Listed` says**, in a scope occurrence without an open item whose Event Sub-Processes share no
start Event. -/
theorem openStarts_listed {scope : ScopeOccurrenceId} (keyed : KeyedBy s.openItems)
    (empty : ∀ item ∈ itemList s.openItems, item.scope ≠ scope)
    (apart : (s.childrenOf ctx.program scope).Pairwise fun first second => ∀ start, StartOf ctx first start → ¬ StartOf ctx second start)
    (ran : openStarts ctx scope s = .ok t) : OnStarts ctx scope (s.childrenOf ctx.program scope) t := by
  unfold openStarts at ran
  suffices walk : ∀ (rest done : List Element) (mid : State), OnStarts ctx scope done mid →
      (done ++ rest).Pairwise (fun first second => ∀ start, StartOf ctx first start → ¬ StartOf ctx second start) →
      ∀ final, List.foldlM (fun state child =>
        match child.scope?.bind fun (header, payload) => (ctx.eventStart payload).map (header.id, ·) with
        | none => .ok state
        | some (eventSubProcess, subscription, interrupting) =>
          openStart ctx scope state (startEvent? ctx eventSubProcess) subscription interrupting) mid rest = (.ok final : Outcome) →
      OnStarts ctx scope (done ++ rest) final by
    simpa only [List.nil_append] using walk _ [] s ⟨keyed, fun item inside lies => absurd lies (empty item inside),
      fun item inside _ _ lies => absurd lies (empty item inside)⟩ (by simpa only [List.nil_append] using apart) t ran
  intro rest
  induction rest with
  | nil => intro done mid kept _ final ran; cases ran; simpa only [List.append_nil] using kept
  | cons child rest ih =>
    intro done mid kept apart final ran
    rw [List.foldlM_cons] at ran
    obtain ⟨next, first, ran⟩ := Laws.ok_bind ran
    have grown : ∀ {after}, OnStarts ctx scope done after → OnStarts ctx scope (done ++ [child]) after := fun kept =>
      ⟨kept.keyed, fun item inside lies =>
        have ⟨passive, old, member, starts⟩ := kept.stands item inside lies
        ⟨passive, old, List.mem_append_left _ member, starts⟩, kept.alone⟩
    rw [List.append_cons] at apart ⊢
    refine ih (done ++ [child]) next ?_ apart final ran
    dsimp only at first
    split at first
    · cases first; exact grown kept
    rename_i eventSubProcess subscription interrupting typed
    obtain ⟨⟨header, payload⟩, isScope, started⟩ := Option.bind_eq_some_iff.mp typed
    obtain ⟨triggered, starts, same⟩ := Option.map_eq_some_iff.mp started
    cases same
    unfold openStart at first
    obtain ⟨waits, _, first⟩ := Laws.ok_bind first
    split at first
    · rename_i start found _
      unfold subscribe at first
      obtain ⟨_, _, first⟩ := Laws.ok_bind first
      split at first
      · cases first; exact grown kept
      · rename_i kind _
        cases first
        have here : StartOf ctx child start := ⟨header, payload, _, isScope, starts, found⟩
        obtain ⟨keyed', new, element, _, site, back⟩ := openSubscription_items kept.keyed kind start scope .start
        have free : ∀ item ∈ itemList mid.openItems, item.scope = scope → item.element ≠ start := fun item inside lies on => by
          obtain ⟨_, old, member, starts⟩ := kept.stands item inside lies
          rw [List.pairwise_append] at apart
          have split := (List.pairwise_append.mp apart.1).2.2 old member child List.mem_cons_self
          exact split start (on ▸ starts) here
        refine ⟨keyed', fun item inside lies => ?_, fun item inside other inside' lies lies' on => ?_⟩
        · rcases back item inside with rfl | old
          · exact ⟨by rw [OpenItem.passive, site]; simp, child, List.mem_append_right _ List.mem_cons_self, element ▸ here⟩
          · exact (grown kept).stands item old lies
        · rcases back item inside with rfl | old <;> rcases back other inside' with rfl | old'
          · rfl
          · exact absurd (on.trans element) (free other old' lies')
          · exact absurd (on.symm.trans element) (free item old lies)
          · exact kept.alone item old other old' lies lies' on
    · cases first; exact grown kept
    · cases first

/-- What stands on the starts of `scope` as `openStarts` left it is `Listed`. -/
theorem OnStarts.listed {scope : ScopeOccurrenceId} (on : OnStarts ctx scope (s.childrenOf ctx.program scope) s) : Listed ctx s scope :=
  fun item inside lies _ =>
    have ⟨passive, child⟩ := on.stands item inside lies
    ⟨passive, child, fun other inside' element lies' _ => by rw [on.alone item inside other inside' lies lies' element]⟩

/-- **The Event Sub-Processes of a scope occurrence share no start Event**, on a program whose element identifiers are unique
(`Laws.Admission.Flow.ids_of_references`) and whose called processes list no child twice
(`Laws.Admission.Scopes.membership_nodup`). -/
theorem starts_apart (ids : (ctx.program.elements.map (·.header.id)).Nodup)
    (listed : ∀ process ∈ ctx.program.processes, process.children.Nodup) (scope : ScopeOccurrenceId) :
    (s.childrenOf ctx.program scope).Pairwise fun first second => ∀ start, StartOf ctx first start → ¬ StartOf ctx second start := by
  have distinct : ((s.childrenOf ctx.program scope).map (·.header.id)).Nodup := by
    rw [childrenOf_eq]
    split
    · rename_i _ definition _ _
      cases found : ctx.program.processes.find? (·.definition == definition) with
      | none => simp only [Option.map_none, Option.getD_none, List.map_nil, List.nodup_nil]
      | some process =>
        simp only [Option.map_some, Option.getD_some]
        unfold Program.processChildren
        have sub : ∀ list : List ElementId, ((list.filterMap ctx.program.element?).map (·.header.id)).Sublist list := by
          intro list
          induction list with
          | nil => exact .slnil
          | cons id rest ih =>
            cases look : ctx.program.element? id with
            | none => rw [List.filterMap_cons_none look]; exact ih.cons _
            | some element =>
              rw [List.filterMap_cons_some look, List.map_cons, Laws.IL.element?_header look]
              exact ih.cons_cons _
        exact (sub _).nodup (listed process (List.mem_of_find?_eq_some found))
    · unfold Program.children
      exact (List.filter_sublist.map _).nodup ids
  refine (List.pairwise_map.mp distinct).imp fun {first second} differ start => ?_
  rintro ⟨header, payload, _, isScope, _, found⟩ ⟨header', payload', _, isScope', _, found'⟩
  obtain ⟨event, inside, named, under⟩ := Laws.Subscriptions.startEvent_under found
  obtain ⟨event', inside', named', under'⟩ := Laws.Subscriptions.startEvent_under found'
  obtain rfl := Laws.Admission.Flow.unique_of_nodup_map ids event inside event' inside' (named.trans named'.symm)
  rw [under] at under'
  exact differ (by rw [Laws.Step.scope?_header isScope, Laws.Step.scope?_header isScope']; exact Option.some.inj under')

/-- What a Scope's entry answers (`Laws.Step.ScopeEntered`) is what `interrupted_struck` reads of the scope occurrence. -/
theorem EnteredFor.of_entered {program : Program} {host : Occurrence} {opened : ScopeOccurrenceId} (formed : WellFormed program s)
    (entered : Laws.Step.ScopeEntered s host opened) : EnteredFor s host opened := by
  obtain ⟨entry, inside, named, owned, -, parent, -⟩ := entered
  refine ⟨fun other inside' named' => ?_, ?_⟩
  · obtain ⟨_, at_⟩ := mem_scopeList.mp inside
    obtain ⟨_, at'⟩ := mem_scopeList.mp inside'
    obtain rfl := formed.distinct.scopesKeyed _ _ at_
    obtain rfl := formed.distinct.scopesKeyed _ _ at'
    rw [named', ← named, at_] at at'
    cases at'
    exact owned
  · obtain ⟨segment, up⟩ := Laws.State.ScopeOccurrenceId.parent?_eq_some.mp (by simpa only [ScopeOccurrence.parent, named] using parent)
    exact ⟨segment, up⟩

/-! ## What a firing withdraws, read off the scope occurrences and the item's place alone -/

/-- The items a withdrawal removes: the declarative reading of `Withdrawal.withdrawFrom`, which no evaluation changes. -/
def Taken (s : State) (item : OpenItem) : Withdrawal → Prop
  | .host id => item.id.occurrence = id ∨ item.attachedTo = some id ∨ ∃ entry ∈ s.ownedBy id, item.scope ∈ s.inside entry.id
  | .arms gateway => item.attachedTo = some gateway
  | .inside scope => item.scope ∈ s.inside scope ∨
      (s.calledRoot scope = false ∧ ∃ host, (s.scopeOf? scope).bind (·.occurrence) = some host ∧ item.attachedTo = some host)

theorem filter_none {item : OpenItem} {p : OpenItem → Bool} : (some item).filter p = none ↔ p item = false := by
  cases value : p item <;> simp [Option.filter, value]

/-- A list of withdrawals removes exactly the items inside one of its scope occurrences. -/
theorem withdrawAll_iff {item : OpenItem} {scopes : List ScopeOccurrence} {t : State} (ready : RangeKeyed t)
    (stored : t.openItems[item.id]? = some item) :
    (scopes.foldl (fun t entry => t.withdrawInside entry.id) t).openItems[item.id]? = none ↔ ∃ entry ∈ scopes, item.scope ∈ t.inside entry.id := by
  refine ⟨fun gone => ?_, fun some_ => withdrawAll_gone scopes t ready (.inl stored) some_⟩
  induction scopes generalizing t with
  | nil => rw [List.foldl_nil, stored] at gone; cases gone
  | cons entry rest ih =>
    by_cases lies : item.scope ∈ t.inside entry.id
    · exact ⟨entry, List.mem_cons_self, lies⟩
    · obtain ⟨other, inside, there⟩ := ih (ranged_withdrawInside ready entry.id) (by
        rw [withdrawInside_eq_of ready]
        simp only [Std.ExtTreeMap.getElem?_filter', stored]
        exact Option.filter_eq_some_iff.mpr ⟨rfl, by simpa using lies⟩) gone
      exact ⟨other, List.mem_cons_of_mem _ inside, by rwa [inside_congr (s := t) (by rw [withdrawInside_eq])] at there⟩

/-- **A withdrawal removes exactly the items `Taken` names.** -/
theorem taken_iff (formed : WellFormed program s) {item : OpenItem} (stored : s.openItems[item.id]? = some item) (withdraw : Withdrawal) :
    (withdraw.withdrawFrom s).openItems[item.id]? = none ↔ Taken s item withdraw := by
  cases withdraw with
  | arms gateway =>
    show (s.disarm gateway).openItems[item.id]? = none ↔ _
    rw [disarm_eq formed.rangeKeyed formed.attached]
    simp only [Std.ExtTreeMap.getElem?_filter', stored]
    rw [filter_none]
    simp [Taken]
  | host id =>
    show (s.withdrawOccurrence id).openItems[item.id]? = none ↔ _
    rw [withdrawOccurrence_def]
    have closed := Laws.Subscriptions.rangeKeyed_closeOwnItems formed.rangeKeyed id
    have indexed := closeOwnItems_attached formed.distinct.items formed.attached id
    have scopes : ((s.closeOwnItems id).disarm id).scopeMap = s.scopeMap := by
      rw [disarm_eq closed indexed, closeOwnItems_eq _ _ formed.distinct.items]
    have look : ((s.closeOwnItems id).disarm id).openItems[item.id]? =
        ((some item).filter (fun item => item.id.occurrence != id)).filter (fun item => item.attachedTo != some id) := by
      rw [disarm_eq closed indexed, closeOwnItems_eq _ _ formed.distinct.items]
      simp only [Std.ExtTreeMap.getElem?_filter', stored]
    by_cases own : item.id.occurrence = id
    · refine ⟨fun _ => .inl own, fun _ => withdrawAll_none _ _ ?_⟩
      rw [look, filter_none.mpr (by simpa using own), Option.filter_none]
    by_cases hangs : item.attachedTo = some id
    · refine ⟨fun _ => .inr (.inl hangs), fun _ => withdrawAll_none _ _ ?_⟩
      rw [look, Option.filter_eq_some_iff.mpr ⟨rfl, by simpa using own⟩, filter_none.mpr (by simpa using hangs)]
    have kept : ((s.closeOwnItems id).disarm id).openItems[item.id]? = some item := by
      rw [look, Option.filter_eq_some_iff.mpr ⟨rfl, by simpa using own⟩, Option.filter_eq_some_iff.mpr ⟨rfl, by simpa using hangs⟩]
    rw [withdrawAll_iff (ranged_disarm closed indexed id) kept]
    simp only [Taken, own, hangs, false_or, inside_congr scopes]
  | inside scope =>
    show ((s.withdrawHost scope).withdrawInside scope).openItems[item.id]? = none ↔ _
    have here : ∀ {t : State}, RangeKeyed t → t.openItems[item.id]? = some item → t.scopeMap = s.scopeMap →
        ((t.withdrawInside scope).openItems[item.id]? = none ↔ item.scope ∈ s.inside scope) := fun {t} ready at_ scopes => by
      rw [withdrawInside_eq_of ready]
      simp only [Std.ExtTreeMap.getElem?_filter', at_, inside_congr scopes]
      rw [filter_none]
      simp
    unfold State.withdrawHost
    cases called : s.calledRoot scope with
    | true => simp only [ite_true, Taken, called, Bool.true_eq_false, false_and, or_false]; exact here formed.rangeKeyed stored rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false, Taken, called, true_and]
      cases owner : (s.scopeOf? scope).bind (·.occurrence) with
      | none => simp only [reduceCtorEq, false_and, exists_false, or_false]; exact here formed.rangeKeyed stored rfl
      | some host =>
        simp only [Option.some.injEq, exists_eq_left']
        by_cases hangs : item.attachedTo = some host
        · refine ⟨fun _ => .inr hangs, fun _ => ?_⟩
          rw [withdrawInside_eq]
          simp only [Std.ExtTreeMap.getElem?_filter']
          rw [disarm_eq formed.rangeKeyed formed.attached]
          simp only [Std.ExtTreeMap.getElem?_filter', stored]
          rw [filter_none.mpr (by simpa using hangs), Option.filter_none]
        · simp only [hangs, or_false]
          refine here (ranged_disarm formed.rangeKeyed formed.attached host) ?_ (by rw [disarm_eq formed.rangeKeyed formed.attached])
          rw [disarm_eq formed.rangeKeyed formed.attached]
          simp only [Std.ExtTreeMap.getElem?_filter', stored]
          exact Option.filter_eq_some_iff.mpr ⟨rfl, by simpa using hangs⟩

/-- Firing the item under `key` withdraws `item`: the reading `Doomed` takes between units. -/
def Removes (ctx : Ctx) (s : State) (key : ItemKey) (item : OpenItem) : Prop :=
  ∃ f withdraw, s.openItems[key]? = some f ∧ withdrawal ctx f = some withdraw ∧ Taken s item withdraw

/-- `Doomed` inside a unit: the firing may stand in the running batch. It is a Condition's: a Signal thrown with
`camunda:async` fires without withdrawing (`Feature.Subscriptions.scheduleDelivery`), and only a Condition's firing takes an item out of a
contest (`Feature.Subscriptions.resolveContests`). -/
def DoomedHere (ctx : Ctx) (s : State) (item : OpenItem) : Prop :=
  ∃ key write, Waits.may key ∧ Signal.fire key (.condition write) ∈ allSignals s ∧ Removes ctx s key item

/-- Between units, whose batch is empty, it is `Doomed`. -/
theorem DoomedHere.between {item : OpenItem} (quiet : s.batchSignals = []) (doom : DoomedHere ctx s item) :
    ∃ (unit : UnitKey) (key : ItemKey) (write : Option WriteEvent), s.queuedSignals[unit]? = some (.fire key (.condition write)) ∧
      Removes ctx s key item := by
  obtain ⟨key, write, -, queued, removes⟩ := doom
  rw [allSignals, quiet, List.append_nil] at queued
  obtain ⟨unit, found⟩ := mem_values.mp queued
  exact ⟨unit, key, write, found, removes⟩

/-- A withdrawal's region is read off the scope occurrences, their owners and the item's place. -/
theorem Taken.congr {item after : OpenItem} (scopes : t.scopeMap = s.scopeMap) (owners : t.owners = s.owners)
    (id : after.id = item.id) (scope : after.scope = item.scope) (hangs : after.attachedTo = item.attachedTo) {withdraw : Withdrawal}
    (taken : Taken s item withdraw) : Taken t after withdraw := by
  have owned : ∀ host, t.ownedBy host = s.ownedBy host := fun host => by unfold State.ownedBy; rw [owners, scopes]
  have found : ∀ x, t.scopeOf? x = s.scopeOf? x := fun x => by unfold State.scopeOf?; rw [scopes]
  cases withdraw with
  | host host => simpa only [Taken, id, scope, hangs, owned, inside_congr scopes] using taken
  | arms gateway => simpa only [Taken, hangs] using taken
  | inside region => simpa only [Taken, scope, hangs, found, calledRoot_eq, inside_congr scopes] using taken

/-- **An evaluation leaves a doomed item doomed**: the premise `still` of the stages. -/
theorem DoomedHere.moved (same : Requeues s t) {item : OpenItem} (doom : DoomedHere ctx s item) (kind : OpenKind) :
    DoomedHere ctx t { item with kind } := by
  obtain ⟨key, fired, may, queued, f, withdraw, stored, withdraws, taken⟩ := doom
  obtain ⟨moved, at_⟩ := same.items key
  rw [stored, Option.map_some] at at_
  exact ⟨key, fired, may, same.queued _ queued, { f with kind := moved f }, withdraw, at_, withdraws, taken.congr same.scopes same.owners rfl rfl rfl⟩

/-- The item stands on a start of a called process whose own start Event is queued to begin: a Call opens the called process's Event
Sub-Process starts (`Feature.Work.Call.invoke`), and the called start's begin evaluates them first (`Step.openInstance`), a unit later. The
begin is named, so no other unevaluated item passes for one. -/
def Unstarted (ctx : Ctx) (s : State) (item : OpenItem) : Prop :=
  item.site = .start ∧ (s.calledRoot item.scope = true ∧ item.scope ≠ State.root) ∧ ∃ request, Signal.begin request ∈ allSignals s ∧ request.scope = item.scope ∧
    ((ctx.program.element? request.element).bind (·.start?)).isSome = true ∧ request.reserved = none

/-- What a condition may be instead of accurate: doomed, or not started. -/
def Excused (ctx : Ctx) (s : State) (item : OpenItem) : Prop := DoomedHere ctx s item ∨ Unstarted ctx s item

theorem Unstarted.congr {item after : OpenItem} (waits : Unstarted ctx s item) (site : after.site = item.site) (scope : after.scope = item.scope)
    (called : s.calledRoot item.scope = true → t.calledRoot item.scope = true)
    (queued : ∀ request, Signal.begin request ∈ allSignals s → Signal.begin request ∈ allSignals t) : Unstarted ctx t after :=
  have ⟨start, root, request, inside, at_, begins⟩ := waits
  ⟨site.trans start, by rw [scope]; exact ⟨called root.1, root.2⟩, request, queued _ inside, at_.trans scope.symm, begins⟩

theorem calledRoot_same (scopes : t.scopeMap = s.scopeMap) (scope : ScopeOccurrenceId) : t.calledRoot scope = s.calledRoot scope := by
  rw [calledRoot_eq, calledRoot_eq, scopeOf?_congr scopes]

/-- Every condition is accurate, doomed or not started: the invariant between units. -/
def Settled (ctx : Ctx) (s : State) : Prop :=
  ∀ item ∈ itemList s.openItems, ∀ trigger, itemCondition? ctx item = some trigger → Accurate ctx s item trigger ∨ Excused ctx s item

/-- **An evaluation leaves an excused item excused.** -/
theorem Excused.moved (same : Requeues s t) {item : OpenItem} (excused : Excused ctx s item) (kind : OpenKind) :
    Excused ctx t { item with kind } :=
  excused.imp (·.moved same kind) fun waits =>
    waits.congr rfl rfl (fun root => by rw [calledRoot_same same.scopes]; exact root) fun _ => same.queued _

/-- Where nothing is queued, nothing is excused. -/
theorem Excused.quiet {item : OpenItem} (quiet : allSignals s = []) : ¬ Excused ctx s item := by
  rintro (⟨_, _, _, queued, _⟩ | ⟨_, _, _, queued, _⟩) <;> · rw [quiet] at queued; cases queued

/-- **What an interrupted begin opened is doomed**, where the firing that interrupts it is queued. -/
theorem DoomedHere.of_interrupted {host : Occurrence} {opened : Option ScopeOccurrenceId} {f item : OpenItem} {fired : Option WriteEvent}
    (formed : WellFormed program s) (stands : host ∈ s.occurrences) (entered : ∀ scope, opened = some scope → EnteredFor s host scope)
    (queued : Signal.fire f.id (.condition fired) ∈ allSignals s) (standing : s.openItems[f.id]? = some f)
    (outside : opensItem host opened f = false) (interrupts_ : interrupts ctx s host opened f = true) (may : Waits.may f.id)
    (stored : s.openItems[item.id]? = some item) (opens : opensItem host opened item = true) : DoomedHere ctx s item := by
  obtain ⟨withdraw, withdraws, gone⟩ := interrupted_struck formed stands entered outside interrupts_ stored opens
  exact ⟨f.id, fired, may, queued, f, withdraw, standing, withdraws, (taken_iff formed stored withdraw).mp gone⟩

/-- A firing that interrupts an occurrence entering no scope occurrence withdraws that occurrence's own item. -/
theorem own_taken {host : Occurrence} {f item : OpenItem} (formed : WellFormed program s) (stands : host ∈ s.occurrences)
    (inside : item ∈ itemList s.openItems) (own : item.id.occurrence = host.id) (interrupts_ : interrupts ctx s host none f = true) :
    ∃ withdraw, withdrawal ctx f = some withdraw ∧ Taken s item withdraw := by
  have lies : item.scope = host.scope := by
    obtain ⟨occurrence, member, same, -, scope⟩ := formed.owned.itemOccurrences item inside
    rw [← scope, ← formed.owned.occurrenceKeys _ member, same, own, formed.owned.occurrenceKeys _ stands]
  unfold interrupts at interrupts_
  cases kind : withdrawal ctx f with
  | none => rw [kind] at interrupts_; cases interrupts_
  | some withdraw =>
    rw [kind] at interrupts_
    simp only [Option.any_some, Option.any_none, Bool.or_false, Bool.or_eq_true, List.contains_iff_mem] at interrupts_
    refine ⟨withdraw, rfl, ?_⟩
    cases withdraw with
    | host owner =>
      rcases interrupts_ with removes | around
      · exact .inl (own.trans (beq_iff_eq.mp removes).symm)
      · obtain ⟨entry, owned, around⟩ := List.mem_flatMap.mp around
        exact .inr (.inr ⟨entry, owned, lies ▸ around⟩)
    | arms gateway =>
      rcases interrupts_ with removes | around
      · cases removes
      · cases around
    | inside scope =>
      rcases interrupts_ with removes | around
      · cases removes
      · exact .inl (lies ▸ around)

/-- **`Hooks.evaluateBegun` keeps the lane's invariant.** After it every condition is accurate, doomed by a queued firing, or
the begun occurrence's own where nothing interrupted the begin, which its behaviour evaluates next. A catch, the one
occurrence with an item of its own, enters no scope occurrence (`caught`). -/
theorem begun_upkept (edge : ctx.program.options.conditionalRetrigger = .edge) {host : Occurrence} {boundaries interrupted : Bool}
    {opened : Option ScopeOccurrenceId} (kept : Upkept ctx (opensItem host opened · = true) (Excused ctx) s)
    (formed : WellFormed ctx.program s) (formed' : WellFormed ctx.program t)
    (stands : host ∈ s.occurrences) (stands' : host ∈ t.occurrences) (entered : ∀ scope, opened = some scope → EnteredFor s host scope)
    (attached : ∀ item ∈ itemList s.openItems, (itemCondition? ctx item).isSome = true → item.kind.view.conditional ≠ none → item.attachedTo = some host.id → boundaries = true)
    (starts : ∀ scope, opened = some scope → Listed ctx s scope)
    (caught : ∀ item ∈ itemList s.openItems, item.id.occurrence = host.id → opened = none)
    (single : ∀ item ∈ itemList s.openItems, (itemCondition? ctx item).isSome = true → item.id.occurrence = host.id → boundaries = false)
    {writes : List WriteEvent} (covers : ∀ write ∈ s.writes.drop s.draft.offered, write ∈ writes)
    (cut : writes = [] ∨ (∀ item ∈ itemList s.openItems, opensItem host opened item = false) ∨
      (interrupted = true → (∀ signal ∈ allSignals t, signal ∈ allSignals s ∨ Shot signal) → Waits.carries))
    (ran : evaluateBegun ctx host boundaries opened writes s = .ok (t, interrupted)) :
    Rekinds s t ∧ ∀ item ∈ itemList t.openItems, ∀ trigger, itemCondition? ctx item = some trigger →
      Accurate ctx t item trigger ∨ Excused ctx t item ∨ (item.id.occurrence = host.id ∧ interrupted = false) := by
  have same : Rekinds s t := (begun_settles edge (covers := covers) (doomed := fun _ _ => True)
    ⟨kept.1, fun item inside trigger condition => (kept.2 item inside trigger condition).imp_right fun h => h.imp_right fun h => h.imp_right fun _ => trivial, kept.sorts⟩
    formed attached starts (ran := ran) fun _ _ _ => trivial).1
  refine ⟨same, fun item inside trigger condition => ?_⟩
  have stored : t.openItems[item.id]? = some item := by
    obtain ⟨_, at_⟩ := mem_itemList.mp inside
    obtain rfl := formed'.distinct.items _ _ at_
    exact at_
  rcases (begun_settles edge kept formed attached starts covers ran fun _ kind doom => doom.moved same kind).2 item inside trigger condition with
    fine | doom | ⟨opens, ⟨⟨f, launched, interrupts_⟩, early, wrote⟩ | ⟨own, struck⟩⟩
  · exact .inl fine
  · exact .inr (.inl doom)
  · have carries : Waits.carries := by
      rcases cut with none_ | none_ | carries
      · exact absurd none_ wrote
      · obtain ⟨old, kind, member, back⟩ := same.back formed.distinct.items inside
        subst back
        have := none_ old (mem_itemList.mpr ⟨_, member⟩)
        rw [show opensItem host opened old = true from opens] at this; cases this
      · exact carries early same.queues.signals
    obtain ⟨⟨fired, queued⟩, ⟨kind, standing⟩, outside⟩ := launched
    have entered' : ∀ scope, opened = some scope → EnteredFor t host scope := fun scope is =>
      have entry := entered scope is
      ⟨fun other member named => entry.owner other (by rw [scopes_eq, same.scopes, ← scopes_eq] at member; exact member) named, entry.parent⟩
    exact .inr (.inl (.inl (.of_interrupted (f := { f with kind }) formed' stands' entered' queued standing outside interrupts_ (Waits.free carries _) stored opens)))
  · cases interrupted with
    | false => exact .inr (.inr ⟨own, rfl⟩)
    | true =>
      obtain ⟨⟨f, ⟨⟨fired, queued⟩, ⟨kind, standing⟩, -⟩, interrupts_⟩, asked⟩ := struck rfl
      obtain ⟨old, _, member, back⟩ := same.back formed.distinct.items inside
      have ownOld : old.id.occurrence = host.id := by rw [back] at own; exact own
      have none_ := caught old (mem_itemList.mpr ⟨_, member⟩) ownOld
      have unasked := single old (mem_itemList.mpr ⟨_, member⟩) (by rw [back] at condition; rw [show itemCondition? ctx old = _ from condition]; rfl) ownOld
      rcases asked with asked | asked
      · rw [unasked] at asked; cases asked
      · exact absurd none_ asked

/-! ## The firing: what it withdraws covers what the firings it withdraws would have -/

theorem inside_trans (keyed : ScopesKeyed s.scopeMap) {a b x : ScopeOccurrenceId} (outer : b ∈ s.inside a) (inner : x ∈ s.inside b) :
    x ∈ s.inside a := by
  rcases (mem_inside ..).mp inner with rfl | inner
  · exact outer
  rcases (mem_inside ..).mp outer with rfl | outer
  · exact (mem_inside ..).mpr (.inr inner)
  obtain ⟨entry, member, named, below⟩ := (mem_nestedKeys_scopes keyed _ _).mp inner
  obtain ⟨-, -, -, above⟩ := (mem_nestedKeys_scopes keyed _ _).mp outer
  refine (mem_inside ..).mpr (.inr ((mem_nestedKeys_scopes keyed _ _).mpr ⟨entry, member, named, ?_⟩))
  rw [Laws.State.RangeScopes.below_iff] at below above ⊢
  exact ⟨above.1.trans below.1, Nat.lt_trans above.2 below.2⟩

/-- A scope occurrence in a region is its top or lies there with its parent. -/
theorem inside_up (keyed : ScopesKeyed s.scopeMap) {a x parent : ScopeOccurrenceId} (stands : parent ∈ scopeIds s)
    (up : x.parent? = some parent) (inside : x ∈ s.inside a) : x = a ∨ parent ∈ s.inside a := by
  refine ((mem_inside ..).mp inside).imp_right fun nested => ?_
  obtain ⟨segment, segments⟩ := Laws.State.ScopeOccurrenceId.parent?_eq_some.mp up
  obtain ⟨-, -, -, below⟩ := (mem_nestedKeys_scopes keyed _ _).mp nested
  rw [segments, below_cons, Bool.or_eq_true, beq_iff_eq] at below
  rcases below with same | below
  · exact (mem_inside ..).mpr (.inl (ScopeOccurrenceId.ext same))
  · obtain ⟨entry, member, named⟩ := List.mem_map.mp stands
    exact (mem_inside ..).mpr (.inr ((mem_nestedKeys_scopes keyed _ _).mpr ⟨entry, member, named, below⟩))

/-- Where a withdrawal's subject stands: a boundary's host and an arm's gateway are what the item is attached to, a start's
region is its own scope occurrence. -/
theorem withdrawal_of {f : OpenItem} {withdraw : Withdrawal} (kind : withdrawal ctx f = some withdraw) :
    (∃ o, withdraw = .host o ∧ f.attachedTo = some o) ∨ (∃ o, withdraw = .arms o ∧ f.attachedTo = some o) ∨
      (withdraw = .inside f.scope ∧ f.attachedTo = none ∧ ((ctx.program.element? f.element).bind (·.start?)).isSome = true) := by
  unfold withdrawal at kind
  split at kind
  · rename_i host site
    split at kind
    · split at kind
      · cases kind; exact .inl ⟨host, rfl, by unfold OpenItem.attachedTo; rw [site]; rfl⟩
      · cases kind
    · cases kind
  · rename_i gateway site
    cases kind; exact .inr (.inl ⟨gateway, rfl, by unfold OpenItem.attachedTo; rw [site]; rfl⟩)
  · rename_i site
    dsimp only at kind
    split at kind
    · rename_i interrupting
      cases kind
      refine .inr (.inr ⟨rfl, by unfold OpenItem.attachedTo; rw [site]; rfl, ?_⟩)
      cases found : (ctx.program.element? f.element).bind (·.start?) with
      | some _ => rfl
      | none => rw [found] at interrupting; simp at interrupting
    · cases kind
  all_goals cases kind

/-- **A firing covers the firings it withdraws**: where `g` withdraws `f`, it withdraws whatever `f` would have. So no item is
left doomed by a firing whose item is gone. The premises are facts of the program: an occurrence that carries boundaries or
arms has no item `x` of its own (`bare`), none carries both (`unmixed`), and the owner of a scope occurrence an Event
Sub-Process start stands in, a Sub-Process, owns no other (`sole`): a Call may own two, its frame and its called root. -/
theorem Taken.covers {f x : OpenItem} {vf vg : Withdrawal} (formed : WellFormed ctx.program s)
    (openF : f ∈ itemList s.openItems) (openX : x ∈ itemList s.openItems) (kindF : withdrawal ctx f = some vf)
    (kindG : (∃ o, vg = .host o ∧ ∃ g ∈ itemList s.openItems, g.attachedTo = some o) ∨ (∃ o, vg = .arms o) ∨ ∃ a, vg = .inside a)
    (bare : ∀ o, vf = .host o → x.id.occurrence ≠ o) (unmixed : ∀ o, vg = .arms o → vf ≠ .host o)
    (sole : ∀ scope, vg = .inside scope → s.calledRoot scope = false → ∀ o, (s.scopeOf? scope).bind (·.occurrence) = some o →
      ∀ entry ∈ s.ownedBy o, entry.id = scope)
    (struck : Taken s f vg) (taken : Taken s x vf) : Taken s x vg := by
  have keyed := formed.distinct.scopesKeyed
  have hung : ∀ {item : OpenItem} {o}, item ∈ itemList s.openItems → item.attachedTo = some o →
      ∃ occurrence ∈ s.occurrences, occurrence.id = o ∧ occurrence.begun = true ∧ occurrence.scope = item.scope :=
    fun inside hangs => formed.owned.attachments _ inside _ hangs
  have placed : ∀ {o entry item}, entry ∈ s.ownedBy o → item ∈ itemList s.openItems → item.attachedTo = some o →
      entry.id.parent? = some item.scope := fun {o entry item} owned inside hangs => by
    rw [ownedBy_eq formed.owners] at owned
    obtain ⟨member, owns⟩ := List.mem_filter.mp owned
    obtain ⟨occurrence, stands, rfl, -, scope⟩ := hung inside hangs
    exact scope ▸ formed.ownedBelow entry member occurrence stands (beq_iff_eq.mp owns)
  have beneath : ∀ {o entry item}, entry ∈ s.ownedBy o → item ∈ itemList s.openItems → item.attachedTo = some o →
      entry.id ∈ s.inside item.scope := fun {o entry item} owned inside hangs => by
    obtain ⟨segment, segments⟩ := Laws.State.ScopeOccurrenceId.parent?_eq_some.mp (placed owned inside hangs)
    rw [ownedBy_eq formed.owners] at owned
    refine (mem_inside ..).mpr (.inr ((mem_nestedKeys_scopes keyed _ _).mpr ⟨entry, (List.mem_filter.mp owned).1, rfl, ?_⟩))
    rw [segments, below_cons]; simp
  have together : ∀ {a b : OpenItem} {o}, a ∈ itemList s.openItems → b ∈ itemList s.openItems → a.attachedTo = some o →
      b.attachedTo = some o → a.scope = b.scope := fun inA inB onA onB => by
    obtain ⟨p, inP, sameP, -, scopeP⟩ := hung inA onA
    obtain ⟨q, inQ, sameQ, -, scopeQ⟩ := hung inB onB
    rw [← scopeP, ← scopeQ, ← formed.owned.occurrenceKeys p inP, ← formed.owned.occurrenceKeys q inQ, sameP, sameQ]
  -- What `f` withdraws lies in its scope occurrence, but the boundaries around the one its start would clear.
  have region : x.scope ∈ s.inside f.scope ∨ (vf = .inside f.scope ∧ s.calledRoot f.scope = false ∧
      ∃ h, (s.scopeOf? f.scope).bind (·.occurrence) = some h ∧ x.attachedTo = some h) := by
    rcases withdrawal_of kindF with ⟨o, rfl, onF⟩ | ⟨o, rfl, onF⟩ | ⟨rfl, -, -⟩
    · rcases taken with own | hangs | ⟨entry, owned, below⟩
      · exact absurd own (bare o rfl)
      · exact .inl ((mem_inside ..).mpr (.inl (together openX openF hangs onF)))
      · exact .inl (inside_trans keyed (beneath owned openF onF) below)
    · exact .inl ((mem_inside ..).mpr (.inl (together openX openF taken onF)))
    · exact taken.imp_right fun around => ⟨rfl, around⟩
  have owner : ∀ {y h}, (s.scopeOf? y).bind (·.occurrence) = some h → ∃ entry ∈ s.ownedBy h, entry.id = y := fun {y h} found => by
    obtain ⟨entry, at_, owns⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨member, named⟩ := scopeOf?_some at_
    exact ⟨entry, by rw [ownedBy_eq formed.owners]; exact List.mem_filter.mpr ⟨member, by simpa using owns⟩, named⟩
  -- Hence a region that holds `f`'s scope occurrence holds `x`, but where that is its own top and `x` hangs outside.
  have onward : ∀ {a}, f.scope ∈ s.inside a → x.scope ∈ s.inside a ∨ (f.scope = a ∧ s.calledRoot f.scope = false ∧
      ∃ h, (s.scopeOf? f.scope).bind (·.occurrence) = some h ∧ x.attachedTo = some h) := fun {a} around => by
    rcases region with below | ⟨-, uncalled, h, owns, hangs⟩
    · exact .inl (inside_trans keyed around below)
    · obtain ⟨entry, owned, named⟩ := owner owns
      rcases inside_up keyed (formed.owned.itemScopes x openX) (named ▸ placed owned openX hangs) around with same | up
      · exact .inr ⟨same, uncalled, h, owns, hangs⟩
      · exact .inl up
  rcases kindG with ⟨o, rfl, g, openG, onG⟩ | ⟨o, rfl⟩ | ⟨a, rfl⟩
  · rcases struck with own | hangs | ⟨entry, owned, around⟩
    · obtain ⟨host, stands, same, begun, -⟩ := hung openG onG
      have waits : Unbegun s f.id.occurrence := by
        rcases withdrawal_of kindF with ⟨_, -, onF⟩ | ⟨_, -, onF⟩ | ⟨-, -, start⟩
        · exact formed.attachedReserved f openF (by rw [onF]; rfl)
        · exact formed.attachedReserved f openF (by rw [onF]; rfl)
        · exact (formed.typed f openF start).1
      exact absurd (waits host stands (same.trans own.symm)) (by rw [begun]; simp)
    · rcases withdrawal_of kindF with ⟨p, rfl, onF⟩ | ⟨p, rfl, onF⟩ | ⟨-, onF, -⟩
      · obtain rfl := Option.some.inj (onF.symm.trans hangs); exact taken
      · obtain rfl := Option.some.inj (onF.symm.trans hangs); exact .inr (.inl taken)
      · rw [onF] at hangs; cases hangs
    · rcases onward around with below | ⟨top, -, h, owns, hangs⟩
      · exact .inr (.inr ⟨entry, owned, below⟩)
      · obtain ⟨other, ownedH, named⟩ := owner owns
        rw [ownedBy_eq formed.owners] at owned ownedH
        obtain ⟨inEntry, ownsEntry⟩ := List.mem_filter.mp owned
        obtain ⟨inOther, ownsOther⟩ := List.mem_filter.mp ownedH
        obtain ⟨_, atEntry⟩ := mem_scopeList.mp inEntry
        obtain ⟨_, atOther⟩ := mem_scopeList.mp inOther
        obtain rfl := keyed _ _ atEntry
        obtain rfl := keyed _ _ atOther
        rw [named, top, atEntry] at atOther
        obtain rfl := Option.some.inj atOther
        exact .inr (.inl (hangs.trans ((beq_iff_eq.mp ownsOther).symm.trans (beq_iff_eq.mp ownsEntry))))
  · rcases withdrawal_of kindF with ⟨p, rfl, onF⟩ | ⟨p, rfl, onF⟩ | ⟨-, onF, -⟩
    · obtain rfl := Option.some.inj (onF.symm.trans struck); exact absurd rfl (unmixed _ rfl)
    · obtain rfl := Option.some.inj (onF.symm.trans struck); exact taken
    · rw [show f.attachedTo = some o from struck] at onF; cases onF
  · rcases struck with around | ⟨uncalled, h, owns, hangs⟩
    · rcases onward around with below | ⟨top, uncalled, h, owns, hangs⟩
      · exact .inl below
      · exact .inr ⟨top ▸ uncalled, h, top ▸ owns, hangs⟩
    · rcases withdrawal_of kindF with ⟨p, rfl, onF⟩ | ⟨p, rfl, onF⟩ | ⟨-, onF, -⟩
      · obtain rfl := Option.some.inj (onF.symm.trans hangs)
        rcases taken with own | onX | ⟨entry, owned, below⟩
        · exact absurd own (bare _ rfl)
        · exact .inr ⟨uncalled, _, owns, onX⟩
        · exact .inl (sole _ rfl uncalled _ owns entry owned ▸ below)
      · obtain rfl := Option.some.inj (onF.symm.trans hangs)
        exact .inr ⟨uncalled, _, owns, taken⟩
      · rw [onF] at hangs; cases hangs

/-- What the placement of items gives the covering, at every state the lane reaches. -/
structure Hosts (ctx : Ctx) (s : State) : Prop where
  /-- An occurrence that carries a boundary holds no Conditional item of its own: a catch carries none. -/
  bare : ∀ f ∈ itemList s.openItems, ∀ x ∈ itemList s.openItems, (itemCondition? ctx x).isSome = true → ∀ o, withdrawal ctx f = some (.host o) →
    x.id.occurrence ≠ o
  /-- No occurrence carries both: an Activity carries boundaries, an Event-Based Gateway arms. -/
  unmixed : ∀ f ∈ itemList s.openItems, ∀ g ∈ itemList s.openItems, ∀ o, withdrawal ctx f = some (.host o) → withdrawal ctx g ≠ some (.arms o)
  /-- The owner of a scope occurrence an interrupting Event Sub-Process start stands in owns no other: it is a Sub-Process's
  occurrence. A Call may own two, its frame under `LocalValues.activityLocals` and its called root. -/
  sole : ∀ g ∈ itemList s.openItems, ∀ scope, withdrawal ctx g = some (.inside scope) → s.calledRoot scope = false →
    ∀ o, (s.scopeOf? scope).bind (·.occurrence) = some o → ∀ entry ∈ s.ownedBy o, entry.id = scope

/-- What the firing about to run withdraws. -/
def Falls (ctx : Ctx) (s : State) (g : OpenItem) (fired : Fired) (item : OpenItem) : Prop :=
  (∃ write, fired = .condition write) ∧ Removes ctx s g.id item

/-- `Settled` but for what the firing of `g` withdraws: where it is popped, its own mark no longer counts. -/
def SettledBut (ctx : Ctx) (s : State) (g : OpenItem) (fired : Fired) : Prop :=
  ∀ item ∈ itemList s.openItems, ∀ trigger, itemCondition? ctx item = some trigger →
    Accurate ctx s item trigger ∨ Excused ctx s item ∨ Falls ctx s g fired item

theorem Settled.but (settled : Settled ctx s) (g : OpenItem) (fired : Fired) : SettledBut ctx s g fired := fun item inside trigger condition =>
  (settled item inside trigger condition).imp_right .inl

/-- **What a firing leaves.** Between two units every condition is accurate or doomed. The firing of `g`, popped, removes what
it withdraws at once (`gone`) and no other item but its own (`stays`); then every condition left is accurate or doomed by a
firing still queued. -/
theorem fired_leaves {g : OpenItem} {fired : Fired} (formed : WellFormed ctx.program s) (hosts : Hosts ctx s)
    (held : SettledBut ctx s g fired)
    (openG : g ∈ itemList s.openItems) (popped : ∀ signal ∈ allSignals s, signal = .fire g.id fired ∨ signal ∈ allSignals t)
    (scopes : t.scopeMap = s.scopeMap) (owners : t.owners = s.owners) (variables : t.variables = s.variables)
    (clock : t.logicalTimeMs = s.logicalTimeMs)
    (gone : ∀ item ∈ itemList t.openItems, item ∈ itemList s.openItems ∧ ∀ withdraw, withdrawal ctx g = some withdraw → ¬ Taken s item withdraw)
    (stays : ∀ item ∈ itemList s.openItems, item.id ≠ g.id → (∀ withdraw, withdrawal ctx g = some withdraw → ¬ Taken s item withdraw) →
      t.openItems[item.id]? = some item) :
    Settled ctx t := by
  intro item inside trigger condition
  obtain ⟨old, spared⟩ := gone item inside
  refine (held item old trigger condition).imp (fun accurate => accurate.reads scopes variables owners clock) fun excused => ?_
  rcases excused with excused | ⟨-, f, withdraw, stored, withdraws, taken⟩
  case inr =>
    obtain ⟨_, atG⟩ := mem_itemList.mp openG
    obtain rfl := formed.distinct.items _ _ atG
    rw [atG] at stored
    obtain rfl := Option.some.inj stored
    exact absurd taken (spared _ withdraws)
  rcases excused with ⟨key, source, may, queued, f, withdraw, stored, withdraws, taken⟩ | waits
  case inr =>
    exact .inr (waits.congr rfl rfl (fun root => by rw [calledRoot_same scopes]; exact root) fun _ queued => (popped _ queued).resolve_left nofun)
  refine .inl ?_
  have named := formed.distinct.items _ _ stored
  have openF : f ∈ itemList s.openItems := mem_itemList.mpr ⟨_, stored⟩
  by_cases self : f.id = g.id
  · obtain ⟨_, atG⟩ := mem_itemList.mp openG
    obtain rfl := formed.distinct.items _ _ atG
    rw [← named, self, atG] at stored
    obtain rfl := Option.some.inj stored
    exact absurd taken (spared _ withdraws)
  have kept : ∀ vg, withdrawal ctx g = some vg → ¬ Taken s f vg := fun vg kindG struck =>
    spared vg kindG (struck.covers formed openF old withdraws
      ((withdrawal_of kindG).imp (fun ⟨o, is, on⟩ => ⟨o, is, g, openG, on⟩) (.imp (fun ⟨o, is, _⟩ => ⟨o, is⟩) fun ⟨is, _⟩ => ⟨_, is⟩))
      (fun o is => hosts.bare f openF item old (by rw [condition]; rfl) o (is ▸ withdraws))
      (fun o is isF => hosts.unmixed f openF g openG o (isF ▸ withdraws) (is ▸ kindG))
      (fun scope is => hosts.sole g openG scope (is ▸ kindG)) taken)
  refine ⟨f.id, source, named ▸ may, (popped _ (named ▸ queued)).resolve_left fun same => self ?_, f, withdraw, stays f openF self kept, withdraws,
    taken.congr scopes owners rfl rfl rfl⟩
  exact (Signal.fire.inj same).1

/-- **`Hooks.evaluateTaken` keeps the lane's invariant**: a take's offer skips no item, so every condition is accurate or
doomed after it. -/
theorem taken_upkept (edge : ctx.program.options.conditionalRetrigger = .edge) {scope : ScopeOccurrenceId} {interrupted : Bool}
    (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (formed : WellFormed ctx.program s)
    {writes : List WriteEvent} (covers : ∀ write ∈ s.writes.drop s.draft.offered, write ∈ writes)
    (ran : evaluateTaken ctx scope writes s = .ok (t, interrupted)) :
    Rekinds s t ∧ ∀ item ∈ itemList t.openItems, ∀ trigger, itemCondition? ctx item = some trigger →
      Accurate ctx t item trigger ∨ Excused ctx t item := by
  unfold evaluateTaken at ran
  obtain ⟨⟨after, wrote⟩, offered, ran⟩ := Laws.ok_bind ran
  cases ran
  have moved := (offerBeside_settles edge (skip := fun _ => false) (fun _ _ => rfl) _ formed offered).2.1
  refine ⟨moved, fun item inside trigger condition => ?_⟩
  have bare : Upkept ctx (fun item => (fun _ : OpenItem => false) item = true) (Excused ctx) s :=
    ⟨kept.1, fun item inside trigger condition => (kept.2 item inside trigger condition).imp_right fun h => h.imp_right fun h => h.imp_left False.elim, kept.sorts⟩
  exact (bare.offers edge (fun _ _ => rfl) formed covers offered (fun _ kind doom => doom.moved moved kind) item inside trigger condition).imp_right
    fun h => h.resolve_left (by simp)

/-- **The instance's own start opens what `Listed` says**: a new instance has no open item, and what its trigger carried is
written before its starts open (`Step.openRootStart`), which opens none. -/
theorem openRoot_listed {mid : State} {scope : ScopeOccurrenceId} {writes : List (String × Value)} {writer : Writer}
    (fresh : s.openItems = ∅) (wrote : Feature.Data.writeOutputs ctx scope writes writer s = .ok mid)
    (apart : (mid.childrenOf ctx.program State.root).Pairwise fun first second => ∀ start, StartOf ctx first start → ¬ StartOf ctx second start)
    (ran : openRoot ctx mid = .ok t) : OnStarts ctx State.root (mid.childrenOf ctx.program State.root) t := by
  have none_ : mid.openItems = ∅ := (Laws.Data.writeOutputs_inPlace wrote).2.2.2.2.2.trans fresh
  refine openStarts_listed ?_ ?_ apart ran
  · intro id item at_; rw [none_] at at_; simp at at_
  · intro item inside
    obtain ⟨_, at_⟩ := mem_itemList.mp inside
    rw [none_] at at_; simp at at_

/-- A new instance has no open item. -/
theorem initial_empty (instance_ : String) (variables : List (String × Value)) (businessKey : Option String) :
    (State.initial instance_ variables businessKey).openItems = ∅ := by
  unfold State.initial; rfl

/-- Where a withdrawing item hangs: a boundary on an occurrence of an element that carries boundaries, an arm on one of an
Event-Based Gateway. -/
def HungOn (ctx : Ctx) (s : State) : Prop := ∀ f ∈ itemList s.openItems,
  (∀ o, withdrawal ctx f = some (.host o) → ∃ occurrence ∈ s.occurrences, occurrence.id = o ∧
    ((ctx.program.element? occurrence.element).bind (·.envelope?)).isSome = true) ∧
  ∀ o, withdrawal ctx f = some (.arms o) → ∃ occurrence ∈ s.occurrences, occurrence.id = o ∧
    ((ctx.program.element? occurrence.element).bind (·.gateway?)).isSome = true

/-- An element that carries boundaries is no Event, no start and no Gateway. -/
theorem enveloped_alone {element : Element} (enveloped : element.envelope?.isSome = true) :
    element.event? = none ∧ element.start? = none ∧ element.gateway? = none := by
  cases element <;> simp_all [Element.envelope?, Element.event?, Element.start?, Element.gateway?]

/-- **Every well-formed state hangs its items so**: `Laws.State.SiteFits` says of a boundary's and an arm's host what its
element declares (`Laws.State.HangsOn`), and an occurrence is keyed under its element. -/
theorem hungOn (formed : WellFormed ctx.program s) : HungOn ctx s := by
  intro f openF
  have fits := (formed.sited f openF).2.2.2
  have host : ∀ o, f.site.host? = some o → ∃ occurrence ∈ s.occurrences, occurrence.id = o ∧ o.element = occurrence.element := fun o hangs => by
    obtain ⟨occurrence, stands, rfl, -⟩ := formed.owned.attachments f openF o (by unfold OpenItem.attachedTo; exact hangs)
    exact ⟨occurrence, stands, rfl, formed.owned.occurrenceElements occurrence stands⟩
  constructor
  · intro o kind
    unfold withdrawal at kind
    cases site : f.site with
    | boundary h =>
      rw [site] at fits
      simp only [site] at kind
      split at kind
      · split at kind
        · cases kind
          obtain ⟨occurrence, stands, named, element⟩ := host o (by rw [site]; rfl)
          obtain ⟨-, -, envelope, found, -⟩ := fits
          exact ⟨occurrence, stands, named, by rw [← element, found]; rfl⟩
        · cases kind
      · cases kind
    | start => simp only [site] at kind; split at kind <;> cases kind
    | arm _ | wait | job | staged | timeout _ _ | delivery _ => simp only [site] at kind; cases kind
  · intro o kind
    unfold withdrawal at kind
    cases site : f.site with
    | arm h =>
      rw [site] at fits
      simp only [site] at kind
      cases kind
      obtain ⟨occurrence, stands, named, element⟩ := host o (by rw [site]; rfl)
      exact ⟨occurrence, stands, named, element ▸ fits.2.2⟩
    | boundary _ =>
      simp only [site] at kind
      split at kind
      · split at kind <;> cases kind
      · cases kind
    | start => simp only [site] at kind; split at kind <;> cases kind
    | wait | job | staged | timeout _ _ | delivery _ => simp only [site] at kind; cases kind

theorem occurrence_unique {program : Program} (formed : WellFormed program s) {a b : Occurrence} (inA : a ∈ s.occurrences)
    (inB : b ∈ s.occurrences) (same : a.id = b.id) : a = b := by
  obtain ⟨_, atA⟩ := mem_occurrenceList.mp inA
  obtain ⟨_, atB⟩ := mem_occurrenceList.mp inB
  obtain rfl := formed.distinct.occurrencesKeyed _ _ atA
  obtain rfl := formed.distinct.occurrencesKeyed _ _ atB
  rw [same, atB] at atA
  exact (Option.some.inj atA).symm

/-- **The first two facts of `Hosts` follow from where items hang**, where no boundary shares an element's identifier
(`Laws.Admission.Flow.ids_of_references`). -/
theorem HungOn.bare (hung : HungOn ctx s) (formed : WellFormed ctx.program s)
    (apart : ∀ id, (ctx.program.element? id).isSome = true → ctx.program.boundary? id = none) {f x : OpenItem} {o : OccurrenceId}
    (openF : f ∈ itemList s.openItems) (openX : x ∈ itemList s.openItems) (condition : (itemCondition? ctx x).isSome = true)
    (kind : withdrawal ctx f = some (.host o)) : x.id.occurrence ≠ o := by
  intro own
  obtain ⟨host, stands, named, enveloped⟩ := (hung f openF).1 o kind
  obtain ⟨occurrence, inside, same, element, -⟩ := formed.owned.itemOccurrences x openX
  obtain rfl := occurrence_unique formed inside stands (same.trans (own.trans named.symm))
  rw [element] at enveloped
  cases found : ctx.program.element? x.element with
  | none => rw [found] at enveloped; cases enveloped
  | some declared =>
    rw [found, Option.bind_some] at enveloped
    obtain ⟨noEvent, noStart, -⟩ := enveloped_alone enveloped
    have none_ : subscription? ctx x.element = none := by
      unfold subscription?
      rw [apart x.element (by rw [found]; rfl)]
      simp only [found, Option.bind_some, noEvent, noStart, Option.bind_none]
      rfl
    unfold itemCondition? conditionOf? at condition
    simp [none_] at condition

theorem HungOn.unmixed (hung : HungOn ctx s) (formed : WellFormed ctx.program s) {f g : OpenItem} {o : OccurrenceId}
    (openF : f ∈ itemList s.openItems) (openG : g ∈ itemList s.openItems) (kindF : withdrawal ctx f = some (.host o)) :
    withdrawal ctx g ≠ some (.arms o) := by
  intro kindG
  obtain ⟨host, stands, named, enveloped⟩ := (hung f openF).1 o kindF
  obtain ⟨gateway, stands', named', gated⟩ := (hung g openG).2 o kindG
  obtain rfl := occurrence_unique formed stands stands' (named.trans named'.symm)
  cases found : ctx.program.element? host.element with
  | none => rw [found] at enveloped; cases enveloped
  | some declared =>
    rw [found, Option.bind_some] at enveloped gated
    rw [(enveloped_alone enveloped).2.2] at gated; cases gated

/-- An occurrence that has not begun owns no scope occurrence: the seed of `Hosts.sole`. -/
theorem unbegun_owns_nothing {program : Program} (formed : WellFormed program s) {id : OccurrenceId} (waits : Unbegun s id) :
    ∀ entry ∈ s.scopes, entry.occurrence ≠ some id := by
  intro entry inside owned
  obtain ⟨occurrence, stands, named, begun⟩ := formed.owned.scopeOwners entry inside id owned
  rw [waits occurrence stands named] at begun; cases begun

/-- What `Kernel.Proofs.Concurrency.Sole.owner_sole` proves of every reached state of an admitted program: the owner of a scope occurrence
an Event Sub-Process start stands in, no called root, owns no other. -/
def SoleOwners (s : State) : Prop := ∀ item ∈ itemList s.openItems, item.site = .start → ∀ entry ∈ s.scopes, entry.id = item.scope →
  entry.calledInstance = none → ∀ o, entry.occurrence = some o → ∀ other ∈ s.scopes, other.occurrence = some o → other.id = item.scope

/-- **`Hosts` holds of every well-formed state whose owners enter once**, where no boundary shares an element's identifier. -/
theorem hosts_of (formed : WellFormed ctx.program s) (owners : SoleOwners s)
    (apart : ∀ id, (ctx.program.element? id).isSome = true → ctx.program.boundary? id = none) : Hosts ctx s where
  bare f openF x openX condition _ kind := (hungOn formed).bare formed apart openF openX condition kind
  unmixed f openF g openG _ kind := (hungOn formed).unmixed formed openF openG kind
  sole g openG scope kind uncalled o owns other owned := by
    have start : g.site = .start ∧ scope = g.scope := by
      unfold withdrawal at kind
      cases site : g.site with
      | start => simp only [site] at kind; split at kind <;> cases kind; exact ⟨rfl, rfl⟩
      | boundary _ =>
        simp only [site] at kind
        split at kind
        · split at kind <;> cases kind
        · cases kind
      | arm _ | wait | job | staged | timeout _ _ | delivery _ => simp only [site] at kind; cases kind
    obtain ⟨site, rfl⟩ := start
    obtain ⟨entry, at_, ownsEntry⟩ := Option.bind_eq_some_iff.mp owns
    obtain ⟨member, named⟩ := scopeOf?_some at_
    rw [ownedBy_eq formed.owners] at owned
    obtain ⟨inOther, ownsOther⟩ := List.mem_filter.mp owned
    refine owners g openG site entry member named ?_ o ownsEntry other inOther (beq_iff_eq.mp ownsOther)
    unfold State.calledRoot at uncalled
    rw [at_] at uncalled
    simpa using uncalled

/-! ## A firing, read off its function

A firing withdraws at once, then only does what touches no condition: it closes its own item, drops held entries, queues
signals, opens a job or the next Timer. -/

/-- Neither the write log nor what is offered of it changed. -/
def Logged (s t : State) : Prop := t.writes = s.writes ∧ t.draft.offered = s.draft.offered

theorem Logged.trans {u : State} (one : Logged s t) (two : Logged t u) : Logged s u := ⟨two.1.trans one.1, two.2.trans one.2⟩

/-- A state cut from `s`: fewer open items, and nothing else an accuracy or a withdrawal reads. -/
structure Cut (s t : State) : Prop where
  scopes : t.scopeMap = s.scopeMap
  owners : t.owners = s.owners
  variables : t.variables = s.variables
  clock : t.logicalTimeMs = s.logicalTimeMs
  log : Logged s t
  queues : t.queuedSignals = s.queuedSignals ∧ t.batchSignals = s.batchSignals
  items : ∀ key : ItemKey, t.openItems[key]? = none ∨ t.openItems[key]? = s.openItems[key]?
  tokens : allQueuedTokens t = allQueuedTokens s
  issued : t.issued = s.issued
  held : t.slots.heldMap = s.slots.heldMap
  lasting : t.transients = s.transients

theorem Cut.queued (cut : Cut s t) : allSignals t = allSignals s := by simp only [allSignals, cut.queues.1, cut.queues.2]

/-- What stays open was. -/
theorem Cut.old (cut : Cut s t) : ∀ item ∈ itemList t.openItems, item ∈ itemList s.openItems := fun item inside => by
  obtain ⟨key, at_⟩ := mem_itemList.mp inside
  exact mem_itemList.mpr ⟨key, (cut.items key).elim (fun gone => by rw [gone] at at_; cases at_) fun same => same ▸ at_⟩

theorem Cut.sorts (cut : Cut s t) (sorts : Sorts ctx s) : Sorts ctx t :=
  sorts.taken (fun _ inside => cut.queued ▸ inside) (fun _ inside => cut.tokens ▸ inside) cut.issued cut.old (fun _ entry there => ⟨entry, cut.held ▸ there, id⟩) cut.lasting

theorem Cut.refl (s : State) : Cut s s := ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun _ => .inr rfl, rfl, rfl, rfl, rfl⟩

theorem Cut.trans {u : State} (one : Cut s t) (two : Cut t u) : Cut s u :=
  ⟨two.scopes.trans one.scopes, two.owners.trans one.owners, two.variables.trans one.variables, two.clock.trans one.clock,
    one.log.trans two.log, ⟨two.queues.1.trans one.queues.1, two.queues.2.trans one.queues.2⟩, fun key => (two.items key).elim .inl fun same => (one.items key).imp same.trans same.trans,
    two.tokens.trans one.tokens, two.issued.trans one.issued, two.held.trans one.held, two.lasting.trans one.lasting⟩

theorem filter_cut {m : TreeMap ItemKey OpenItem compare} (p : ItemKey → OpenItem → Bool) (key : ItemKey) :
    (m.filter p)[key]? = none ∨ (m.filter p)[key]? = m[key]? := by
  simp only [Std.ExtTreeMap.getElem?_filter']
  cases m[key]? with
  | none => exact .inl rfl
  | some item => cases kept : p key item <;> simp [Option.filter, kept]

theorem Cut.close (s : State) (key : ItemKey) : Cut s (s.closeItem key) := by
  rw [closeItem_eq]
  refine ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun other => ?_, rfl, rfl, rfl, rfl⟩
  simp only [Std.ExtTreeMap.getElem?_erase]
  split
  · exact .inl rfl
  · exact .inr rfl

theorem Cut.disarm (ready : RangeKeyed s) (indexed : AttachedIndexed s) (host : OccurrenceId) : Cut s (s.disarm host) := by
  rw [disarm_eq ready indexed]
  exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, filter_cut _, rfl, rfl, rfl, rfl⟩

theorem Cut.inside (s : State) (scope : ScopeOccurrenceId) : Cut s (s.withdrawInside scope) := by
  rw [withdrawInside_eq]
  exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, filter_cut _, rfl, rfl, rfl, rfl⟩

theorem Cut.all : ∀ (scopes : List ScopeOccurrence) (s : State), Cut s (scopes.foldl (fun t entry => t.withdrawInside entry.id) s)
  | [], s => .refl s
  | entry :: rest, s => (Cut.inside s entry.id).trans (Cut.all rest _)

/-- A withdrawal cuts. -/
theorem Cut.withdraw (formed : WellFormed program s) (withdraw : Withdrawal) : Cut s (withdraw.withdrawFrom s) := by
  cases withdraw with
  | arms gateway => exact .disarm formed.rangeKeyed formed.attached gateway
  | host id =>
    show Cut s (s.withdrawOccurrence id)
    rw [withdrawOccurrence_def]
    have own : Cut s (s.closeOwnItems id) := by
      rw [closeOwnItems_eq _ _ formed.distinct.items]
      exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, filter_cut _, rfl, rfl, rfl, rfl⟩
    exact (own.trans (.disarm (Laws.Subscriptions.rangeKeyed_closeOwnItems formed.rangeKeyed id)
      (closeOwnItems_attached formed.distinct.items formed.attached id) id)).trans (.all _ _)
  | inside scope =>
    show Cut s ((s.withdrawHost scope).withdrawInside scope)
    refine Cut.trans ?_ (.inside _ scope)
    rcases withdrawHost_cases s scope with same | ⟨host, same⟩ <;> rw [same]
    · exact .refl s
    · exact .disarm formed.rangeKeyed formed.attached host

/-- What a firing does behind its withdrawal (`u`) with nothing left to say about a condition: every reading a condition or
a withdrawal makes of `u` holds in `t`, every firing stays queued, every item but the fired one `g` stays open, and an item
added is no Conditional's. -/
structure Inert (ctx : Ctx) (g : ItemKey) (u t : State) : Prop where
  log : Logged u t
  reads : ∀ x ∈ itemList t.openItems, ∀ trigger, x ∈ itemList u.openItems → Accurate ctx u x trigger → Accurate ctx t x trigger
  region : ∀ f ∈ itemList u.openItems, f.id ≠ g → ∀ withdraw, withdrawal ctx f = some withdraw → ∀ x ∈ itemList t.openItems,
    x ∈ itemList u.openItems → x.kind.view.conditional ≠ none → Taken u x withdraw → Taken t x withdraw
  queued : ∀ signal ∈ allSignals u, signal ∈ allSignals t
  called : ∀ x ∈ itemList t.openItems, x ∈ itemList u.openItems → x.kind.view.conditional ≠ none → u.calledRoot x.scope = true → t.calledRoot x.scope = true
  keeps : ∀ item ∈ itemList u.openItems, item.id ≠ g → t.openItems[item.id]? = some item
  adds : ∀ item ∈ itemList t.openItems, item ∈ itemList u.openItems ∨ item.kind.view.conditional = none

theorem Inert.of_same {g : ItemKey} {u t : State} (scopes : t.scopeMap = u.scopeMap) (owners : t.owners = u.owners)
    (variables : t.variables = u.variables) (clock : t.logicalTimeMs = u.logicalTimeMs) (log : Logged u t)
    (queued : ∀ signal ∈ allSignals u, signal ∈ allSignals t)
    (keeps : ∀ item ∈ itemList u.openItems, item.id ≠ g → t.openItems[item.id]? = some item)
    (adds : ∀ item ∈ itemList t.openItems, item ∈ itemList u.openItems ∨ item.kind.view.conditional = none) : Inert ctx g u t :=
  ⟨log, fun _ _ _ _ accurate => accurate.reads scopes variables owners clock,
    fun _ _ _ _ _ _ _ _ _ taken => taken.congr scopes owners rfl rfl rfl, queued, fun _ _ _ _ root => by rw [calledRoot_same scopes]; exact root, keeps, adds⟩

theorem Inert.refl (keyed : KeyedBy s.openItems) (g : ItemKey) : Inert ctx g s s :=
  .of_same rfl rfl rfl rfl ⟨rfl, rfl⟩ (fun _ inside => inside) (fun item inside _ => by
    obtain ⟨_, at_⟩ := mem_itemList.mp inside
    obtain rfl := keyed _ _ at_
    exact at_) fun _ inside => .inl inside

theorem Inert.trans {g : ItemKey} {u v : State} (one : Inert ctx g s u) (two : Inert ctx g u v) : Inert ctx g s v where
  log := one.log.trans two.log
  reads x inside trigger inS accurate := by
    rcases two.adds x inside with inU | other
    · exact two.reads x inside trigger inU (one.reads x inU trigger inS accurate)
    · exact .inl other
  region f inF other withdraw kind x inside inS conditional taken := by
    rcases two.adds x inside with inU | plain
    · exact two.region f (mem_itemList.mpr ⟨_, one.keeps f inF other⟩) other withdraw kind x inside inU conditional
        (one.region f inF other withdraw kind x inU inS conditional taken)
    · exact absurd plain conditional
  queued signal inside := two.queued signal (one.queued signal inside)
  called x inside inS conditional root := by
    rcases two.adds x inside with inU | plain
    · exact two.called x inside inU conditional (one.called x inU inS conditional root)
    · exact absurd plain conditional
  keeps item inside other := two.keeps item (mem_itemList.mpr ⟨_, one.keeps item inside other⟩) other
  adds item inside := (two.adds item inside).elim (one.adds item) .inr

theorem Inert.signal (keyed : KeyedBy s.openItems) (g : ItemKey) (signal : Signal) : Inert ctx g s (s.signal signal) := by
  rw [signal_eq]
  have base := Inert.refl (ctx := ctx) keyed g
  exact .of_same rfl rfl rfl rfl ⟨rfl, rfl⟩ (fun queued inside => by rw [allSignals_append]; exact List.mem_append_left _ inside) base.keeps base.adds

theorem Inert.held (keyed : KeyedBy s.openItems) (g : ItemKey) (scope : ScopeOccurrenceId) : Inert ctx g s (s.withdrawHeld scope) := by
  have quiet := withdrawHeld_allSignals s scope
  rw [withdrawHeld_eq] at quiet ⊢
  have base := Inert.refl (ctx := ctx) keyed g
  exact .of_same rfl rfl rfl rfl ⟨rfl, rfl⟩ (fun signal inside => by rw [quiet]; exact inside) base.keeps base.adds

theorem Inert.heldOf (keyed : KeyedBy s.openItems) (g : ItemKey) (id : OccurrenceId) : Inert ctx g s (s.withdrawHeldOf id) :=
  (withdrawHeldOf_induction (fun t => KeyedBy t.openItems ∧ Inert ctx g s t) (fun t scope ⟨keyed, inert⟩ =>
    ⟨by rw [withdrawHeld_eq]; exact keyed, inert.trans (.held keyed g scope)⟩) s id ⟨keyed, .refl keyed g⟩).2

theorem Inert.close (keyed : KeyedBy s.openItems) (g : ItemKey) : Inert ctx g s (s.closeItem g) := by
  rw [closeItem_eq]
  refine .of_same rfl rfl rfl rfl ⟨rfl, rfl⟩ (fun _ inside => inside) (fun item inside other => ?_) fun item inside => .inl ?_
  · simp only [Std.ExtTreeMap.getElem?_erase]
    rw [ite_eq_right (by simpa using fun same => other same.symm)]
    exact (Inert.refl (ctx := ctx) keyed g).keeps item inside other
  · obtain ⟨key, at_⟩ := mem_itemList.mp inside
    simp only [Std.ExtTreeMap.getElem?_erase] at at_
    split at at_
    · cases at_
    · exact mem_itemList.mpr ⟨key, at_⟩

/-- What an opening needs of the state it opens in: a fresh issuer, and every open item's key issued. -/
structure Ready (s : State) : Prop where
  issuer : IssuerFresh s
  keyed : KeyedBy s.openItems
  issued : ∀ item ∈ itemList s.openItems, OccurrenceIssued s item.id.occurrence
  scopes : ∀ scope ∈ scopeIds s, ScopeIssued s scope

/-- An update of nothing an opening reads keeps it. -/
theorem Ready.same (ready : Ready s) (items : t.openItems = s.openItems) (keys : scopeIds t = scopeIds s) (table : t.issued = s.issued)
    (issuing : t.issuing = s.issuing) (issueNext : t.issueNext = s.issueNext) (transitions : t.transitions = s.transitions)
    (grows : OccurrenceGrows s t) (above : ScopeGrows s t) : Ready t :=
  ⟨ready.issuer.same table issuing issueNext transitions, items ▸ ready.keyed, fun item inside => grows _ (ready.issued item (items ▸ inside)),
    fun scope stands => above.issued (ready.scopes scope (keys ▸ stands))⟩

theorem Ready.of_formed (formed : WellFormed program s) : Ready s := by
  refine ⟨formed.issuer, formed.distinct.items, fun item inside => ?_, fun scope stands => ?_⟩
  · obtain ⟨occurrence, stands, named, -⟩ := formed.owned.itemOccurrences item inside
    exact named ▸ formed.issued.occurrences occurrence stands
  · obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp stands
    exact formed.issued.scopes entry inside

theorem Ready.signal (ready : Ready s) (signal : Signal) : Ready (s.signal signal) := by
  rw [signal_eq]
  exact ready.same rfl rfl rfl rfl rfl rfl (.of_same rfl rfl rfl (.of_eq rfl)) (.of_same rfl rfl (.of_eq rfl))

theorem Ready.heldOf (ready : Ready s) (id : OccurrenceId) : Ready (s.withdrawHeldOf id) :=
  withdrawHeldOf_induction Ready (fun t scope ready => by
    rw [withdrawHeld_eq]
    exact ready.same rfl rfl rfl rfl rfl rfl (.of_same rfl rfl rfl (.of_eq rfl)) (.of_same rfl rfl (.of_eq rfl))) s id ready

/-- An opening leaves the next one ready. -/
theorem Ready.opens (ready : Ready s) (kind : OpenKind) (element : ElementId) {scope : ScopeOccurrenceId} (stands : scope ∈ scopeIds s)
    (site : ItemSite) (released : Option FlowSource := none) :
    Ready (s.openSubscription kind element scope site released).1 ∧ scopeIds (s.openSubscription kind element scope site released).1 = scopeIds s := by
  rw [openSubscription_eq s kind element scope site released]
  have reserves := reserve_reserves s element scope site.role .flow released
  generalize s.reserve element scope site.role .flow released = pair at reserves
  obtain ⟨t, reservation⟩ := pair
  dsimp only at reserves ⊢
  rw [putItem_eq]
  have issuerT := reserves.issuer ready.issuer
  have keys : scopeIds t = scopeIds s := congrArg (List.map ScopeOccurrence.id) reserves.scopes
  have keyed : KeyedBy t.openItems := reserves.itemMap.1 ▸ ready.keyed
  let issued := (t.issued.insert (.fresh t.issuing t.issueNext) .position).insert (.fresh t.issuing (t.issueNext + 1)) (.item reservation.id)
  have table : TableGrows t { t with issueNext := t.issueNext + 2, issued } := TableGrows.insert_insert issuerT rfl
  have grows : OccurrenceGrows t { t with issueNext := t.issueNext + 2, issued } := .of_same rfl rfl rfl table
  have above : ScopeGrows t { t with issueNext := t.issueNext + 2, issued } := .of_same rfl rfl table
  have placed : reservation.scope = scope := reserves.placed
  refine ⟨⟨issuerT.issue_issue rfl rfl rfl rfl, ?_, fun item inside => ?_, fun x inside => ?_⟩, keys⟩
  · intro key item at_
    simp only [Std.ExtTreeMap.getElem?_insert] at at_
    split at at_
    · rename_i same
      obtain rfl := Option.some.inj at_
      exact Std.LawfulEqOrd.eq_of_compare same
    · exact keyed _ _ at_
  · rcases (mem_itemList_insert keyed).mp inside with rfl | ⟨old, -⟩
    · exact grows _ (reserves.issued ready.issuer (placed ▸ ready.scopes scope stands))
    · exact grows _ (reserves.occurrenceGrows ready.issuer _ (ready.issued item (reserves.itemMap.1 ▸ old)))
  · exact above.issued ((ScopeGrows.of_same keys reserves.scopeOrdinals (reserves.table ready.issuer)).issued (ready.scopes x (keys ▸ inside)))

/-- An item opened for a kind that is no Conditional touches no condition. -/
theorem Inert.opens (ready : Ready s) (g : ItemKey) {kind : OpenKind} (plain : kind.view.conditional = none) (element : ElementId)
    {scope : ScopeOccurrenceId} (stands : scope ∈ scopeIds s) (site : ItemSite) (released : Option FlowSource := none) :
    Inert ctx g s (s.openSubscription kind element scope site released).1 := by
  have still := created_plain plain (s.definitionSuspended scope) element
  rw [openSubscription_eq s kind element scope site released]
  have reserves := reserve_reserves s element scope site.role .flow released
  have kept : (s.reserve element scope site.role .flow released).1.owners = s.owners ∧
      (s.reserve element scope site.role .flow released).1.logicalTimeMs = s.logicalTimeMs ∧
        Logged s (s.reserve element scope site.role .flow released).1 := by
    exact ⟨rfl, rfl, rfl, rfl⟩
  generalize s.reserve element scope site.role .flow released = pair at reserves kept
  obtain ⟨t, reservation⟩ := pair
  dsimp only at reserves kept ⊢
  have fresh : ¬ OccurrenceIssued s reservation.id := reserves.fresh ready.issuer (reserves.placed ▸ stands)
  rw [putItem_eq]
  have keyed : KeyedBy t.openItems := reserves.itemMap.1 ▸ ready.keyed
  refine .of_same reserves.scopeMap kept.1 reserves.variables kept.2.1 kept.2.2 (fun signal inside => ?_) (fun item inside _ => ?_)
    fun item inside => ?_
  · have same : allSignals t = allSignals s := reserves.signals
    exact same ▸ inside
  · obtain ⟨_, at_⟩ := mem_itemList.mp inside
    obtain rfl := ready.keyed _ _ at_
    simp only [Std.ExtTreeMap.getElem?_insert]
    rw [ite_eq_right, reserves.itemMap.1]
    · exact at_
    · intro same
      have reserved : item.id.occurrence = reservation.id := (congrArg ItemKey.occurrence (Std.LawfulEqOrd.eq_of_compare same)).symm
      exact fresh (reserved ▸ ready.issued item inside)
  · rcases (mem_itemList_insert keyed).mp inside with rfl | ⟨old, -⟩
    · exact .inr still
    · exact .inl (reserves.itemMap.1 ▸ old)

/-- **A firing settles**: from a state between units, whose every condition is accurate or doomed, the popped firing of `g`
leaves every condition accurate or doomed by a firing still queued. `w` is the popped state, `g` closed or not; `u` cuts
what `g` withdraws; `t` is inert behind it. -/
theorem fired_settles {g : OpenItem} {fired : Fired} {p w u : State} (formed : WellFormed ctx.program s) (hosts : Hosts ctx s)
    (held : SettledBut ctx s g fired)
    (openG : g ∈ itemList s.openItems) (whole : p.openItems = s.openItems)
    (scopesP : p.scopeMap = s.scopeMap) (ownersP : p.owners = s.owners) (variablesP : p.variables = s.variables) (clockP : p.logicalTimeMs = s.logicalTimeMs)
    (taken : ∀ signal ∈ allSignals s, signal = .fire g.id fired ∨ signal ∈ allSignals p)
    (formedP : WellFormed ctx.program p) (closed : w = p ∨ w = p.closeItem g.id)
    (withdrew : u = match withdrawal ctx g with | some withdraw => withdraw.withdrawFrom w | none => w) (inert : Inert ctx g.id u t) :
    Settled ctx t := by
  have openP : g ∈ itemList p.openItems := whole ▸ openG
  have formedW : WellFormed ctx.program w := by
    rcases closed with rfl | rfl
    · exact formedP
    · exact (closeItem_fired formedP openP).1
  have cutW : Cut p w := by
    rcases closed with rfl | rfl
    · exact .refl _
    · exact .close _ _
  have cutU : Cut w u := by
    rw [withdrew]
    split
    · exact .withdraw formedW _
    · exact .refl _
  have cut := cutW.trans cutU
  have scopes : u.scopeMap = s.scopeMap := cut.scopes.trans scopesP
  have owners : u.owners = s.owners := cut.owners.trans ownersP
  have within : ∀ x ∈ itemList u.openItems, x ∈ itemList w.openItems := fun x inside => by
    obtain ⟨key, at_⟩ := mem_itemList.mp inside
    rcases cutU.items key with none_ | same
    · rw [none_] at at_; cases at_
    · exact mem_itemList.mpr ⟨key, same ▸ at_⟩
  have back : ∀ x ∈ itemList u.openItems, x ∈ itemList s.openItems := fun x inside => by
    obtain ⟨key, at_⟩ := mem_itemList.mp inside
    rcases cut.items key with none_ | same
    · rw [none_] at at_; cases at_
    · exact mem_itemList.mpr ⟨key, whole ▸ same ▸ at_⟩
  have reading : ∀ {x : OpenItem} {withdraw}, Taken w x withdraw ↔ Taken s x withdraw := fun {x withdraw} =>
    ⟨fun held => held.congr (cutW.scopes.trans scopesP).symm (cutW.owners.trans ownersP).symm rfl rfl rfl,
      fun held => held.congr (cutW.scopes.trans scopesP) (cutW.owners.trans ownersP) rfl rfl rfl⟩
  have gone : ∀ item ∈ itemList u.openItems, item ∈ itemList s.openItems ∧ ∀ withdraw, withdrawal ctx g = some withdraw → ¬ Taken s item withdraw :=
    fun item inside => ⟨back item inside, fun withdraw kind struck => by
      have inW := within item inside
      obtain ⟨_, atW⟩ := mem_itemList.mp inW
      obtain rfl := formedW.distinct.items _ _ atW
      have none_ := (taken_iff formedW atW withdraw).mpr (reading.mpr struck)
      rw [kind] at withdrew
      dsimp only at withdrew
      rw [← withdrew] at none_
      obtain ⟨key, at_⟩ := mem_itemList.mp inside
      have named : item.id = key := by
        rcases cutU.items key with gone_ | same
        · rw [gone_] at at_; cases at_
        · exact formedW.distinct.items _ _ (same ▸ at_)
      rw [named, at_] at none_; cases none_⟩
  have stays : ∀ item ∈ itemList s.openItems, item.id ≠ g.id → (∀ withdraw, withdrawal ctx g = some withdraw → ¬ Taken s item withdraw) →
      u.openItems[item.id]? = some item := fun item inside other spared => by
    have atP : p.openItems[item.id]? = some item := by
      obtain ⟨_, at_⟩ := mem_itemList.mp inside
      obtain rfl := formed.distinct.items _ _ at_
      rw [whole]; exact at_
    have atW : w.openItems[item.id]? = some item := by
      rcases closed with rfl | rfl
      · exact atP
      · exact (Inert.close (ctx := ctx) formedP.distinct.items g.id).keeps item (mem_itemList.mpr ⟨_, atP⟩) other
    cases kind : withdrawal ctx g with
    | none => rw [kind] at withdrew; rw [withdrew]; exact atW
    | some withdraw =>
      rw [kind] at withdrew
      rcases cutU.items item.id with none_ | same
      · rw [withdrew] at none_
        exact absurd (reading.mp ((taken_iff formedW atW withdraw).mp none_)) (spared withdraw kind)
      · rw [same]; exact atW
  have settled := fired_leaves formed hosts held openG (fired := fired) (t := u)
    (fun signal inside => (taken signal inside).imp_right fun other => cut.queued ▸ other)
    scopes owners (cut.variables.trans variablesP) (cut.clock.trans clockP) gone stays
  intro item inside trigger condition
  rcases inert.adds item inside with inU | plain
  · rcases settled item inU trigger condition with accurate | doom
    · exact .inl (inert.reads item inside trigger inU accurate)
    · by_cases conditional : item.kind.view.conditional = none
      · exact .inl (.inl conditional)
      rcases doom with ⟨key, source, may, queued, f, withdraw, stored, withdraws, struck⟩ | waits
      case inr => exact .inr (.inr (waits.congr rfl rfl (inert.called item inside inU conditional) fun _ => inert.queued _))
      have openF : f ∈ itemList u.openItems := mem_itemList.mpr ⟨_, stored⟩
      have named : f.id = key := by
        rcases cut.items key with none_ | same
        · rw [none_] at stored; cases stored
        · exact formedP.distinct.items _ _ (same ▸ stored)
      have struckS : Taken s item withdraw := struck.congr scopes.symm owners.symm rfl rfl rfl
      have other : f.id ≠ g.id := fun same => by
        obtain ⟨_, atG⟩ := mem_itemList.mp openG
        obtain ⟨_, atF⟩ := mem_itemList.mp (back f openF)
        obtain rfl := formed.distinct.items _ _ atG
        obtain rfl := formed.distinct.items _ _ atF
        rw [same, atG] at atF
        obtain rfl := Option.some.inj atF
        exact (gone item inU).2 withdraw withdraws struckS
      exact .inr (.inl ⟨key, source, may, inert.queued _ queued, f, withdraw, named ▸ inert.keeps f openF other, withdraws,
        inert.region f openF other withdraw withdraws item inside inU conditional struck⟩)
  · exact .inl (.inl plain)

theorem withdrawInside_wellFormed {program : Program} (formed : WellFormed program s) (scope : ScopeOccurrenceId) :
    WellFormed program (s.withdrawInside scope) :=
  (withdrawAll [({ id := scope, element := none, position := .committed 0 } : ScopeOccurrence)] s formed).1

theorem withdraw_wellFormed {program : Program} (formed : WellFormed program s) (withdraw : Withdrawal) :
    WellFormed program (withdraw.withdrawFrom s) := by
  cases withdraw with
  | arms gateway => exact disarm_wellFormed formed gateway
  | host id =>
    show WellFormed program (s.withdrawOccurrence id)
    rw [withdrawOccurrence_eq formed.owners]
    exact (withdrawAll _ _ (disarm_wellFormed (closeOwnItems_wellFormed formed id) id)).1
  | inside scope =>
    show WellFormed program ((s.withdrawHost scope).withdrawInside scope)
    refine withdrawInside_wellFormed ?_ scope
    rcases withdrawHost_cases s scope with same | ⟨host, same⟩ <;> rw [same]
    · exact formed
    · exact disarm_wellFormed formed host

/-- `t` is what the firing of `g` leaves of `q`: `g` closed or not, what it withdraws cut, and nothing else a condition
reads. -/
def Behind (ctx : Ctx) (g : OpenItem) (q t : State) : Prop := ∃ w u, (w = q ∨ w = q.closeItem g.id) ∧
  (u = match withdrawal ctx g with | some withdraw => withdraw.withdrawFrom w | none => w) ∧ Inert ctx g.id u t

theorem Behind.next {g : OpenItem} {q v : State} (behind : Behind ctx g q t) (inert : Inert ctx g.id t v) : Behind ctx g q v :=
  let ⟨w, u, closed, withdrew, first⟩ := behind; ⟨w, u, closed, withdrew, first.trans inert⟩

/-- Every occurrence of `t` stood in `s` under the same role and continuation, or continues into no body. -/
def Roled (s t : State) : Prop := ∀ o ∈ t.occurrences,
  (∃ old ∈ s.occurrences, old.id = o.id ∧ old.role = o.role ∧ old.continuation = o.continuation) ∨ ∀ body, o.continuation ≠ .multiInstance body

theorem Roled.fewer (within : ∀ o ∈ t.occurrences, o ∈ s.occurrences) : Roled s t := fun o inside => .inl ⟨o, within o inside, rfl, rfl, rfl⟩

theorem Roled.same (map : t.occurrenceMap = s.occurrenceMap) : Roled s t := .fewer fun _ inside => occurrences_congr map ▸ inside

theorem Roled.trans {u : State} (one : Roled s t) (two : Roled t u) : Roled s u := fun o inside => by
  rcases two o inside with ⟨mid, stood, id, role, continued⟩ | flows
  · rcases one mid stood with ⟨old, was, id', role', continued'⟩ | flows
    · exact .inl ⟨old, was, id'.trans id, role'.trans role, continued'.trans continued⟩
    · exact .inr (continued ▸ flows)
  · exact .inr flows

theorem Roled.filter {p : OccurrenceId → Occurrence → Bool} (map : t.occurrenceMap = s.occurrenceMap.filter p) : Roled s t :=
  .fewer fun _ inside => by rw [occurrences_eq, map] at inside; exact (occurrenceList_filter_sublist _ _).subset inside

theorem disarm_roled (s : State) (host : OccurrenceId) : Roled s (s.disarm host) := .fewer fun _ inside => (disarm_occurrences s host).subset inside

theorem withdrawHost_roled (s : State) (scope : ScopeOccurrenceId) : Roled s (s.withdrawHost scope) := by
  rcases withdrawHost_cases s scope with same | ⟨host, same⟩ <;> rw [same]
  · exact .same rfl
  · exact disarm_roled s host

theorem withdrawInside_roled (s : State) (scope : ScopeOccurrenceId) : Roled s (s.withdrawInside scope) := by
  rw [withdrawInside_eq]; exact .same rfl

theorem withdraw_roled (withdraw : Withdrawal) (s : State) : Roled s (withdraw.withdrawFrom s) := by
  have all : ∀ (scopes : List ScopeOccurrence) (s : State), Roled s (scopes.foldl (fun t entry => t.withdrawInside entry.id) s) := fun scopes => by
    induction scopes with
    | nil => exact fun s => .same rfl
    | cons entry rest next => exact fun s => (withdrawInside_roled s entry.id).trans (next _)
  cases withdraw with
  | arms gateway => exact disarm_roled s gateway
  | host id =>
    show Roled s (s.withdrawOccurrence id)
    rw [withdrawOccurrence_def]
    have own : Roled s (s.closeOwnItems id) := by rw [closeOwnItems_def]; exact .same rfl
    exact (own.trans (disarm_roled _ id)).trans (all _ _)
  | inside scope => exact (withdrawHost_roled s scope).trans (withdrawInside_roled _ scope)

/-- What a step adds to the queues: signals behind its running batch, of each of which `P` holds. It takes nothing off, and an occurrence that
continues into a body stood before it. -/
structure Adds (P : Signal → Prop) (s t : State) : Prop where
  keyed : t.queuedSignals = s.queuedSignals
  roled : Roled s t
  batch : ∃ more, t.batchSignals = s.batchSignals ++ more ∧ ∀ signal ∈ more, P signal

section Adds
variable {P Q : Signal → Prop}

theorem Adds.none (keyed : t.queuedSignals = s.queuedSignals) (batch : t.batchSignals = s.batchSignals)
    (roled : Roled s t := by exact .same rfl) : Adds P s t :=
  ⟨keyed, roled, [], by rw [List.append_nil]; exact batch, fun _ inside => absurd inside List.not_mem_nil⟩

theorem Adds.trans {u : State} (one : Adds P s t) (two : Adds P t u) : Adds P s u := by
  obtain ⟨first, made, holds⟩ := one.batch
  obtain ⟨second, more, holds'⟩ := two.batch
  exact ⟨two.keyed.trans one.keyed, one.roled.trans two.roled, first ++ second, by rw [more, made, List.append_assoc], fun signal inside =>
    (List.mem_append.mp inside).elim (holds signal) (holds' signal)⟩

theorem Adds.imp (adds : Adds P s t) (implies : ∀ signal, P signal → Q signal) : Adds Q s t :=
  let ⟨more, made, holds⟩ := adds.batch
  ⟨adds.keyed, adds.roled, more, made, fun signal inside => implies signal (holds signal inside)⟩

theorem Adds.signal (s : State) {signal : Signal} (holds : P signal) : Adds P s (s.signal signal) := by
  rw [signal_eq]
  exact ⟨rfl, .same rfl, [signal], rfl, fun _ inside => List.mem_singleton.mp inside ▸ holds⟩

theorem Cut.adds (cut : Cut s t) (roled : Roled s t) : Adds P s t := .none cut.queues.1 cut.queues.2 roled

theorem held_adds (s : State) (scope : ScopeOccurrenceId) : Adds P s (s.withdrawHeld scope) := by
  rw [withdrawHeld_eq]; exact .none rfl rfl

theorem heldOf_adds (s : State) (id : OccurrenceId) : Adds P s (s.withdrawHeldOf id) :=
  withdrawHeldOf_induction (Adds P s) (fun t scope kept => kept.trans (held_adds t scope)) s id (.none rfl rfl)

theorem opens_adds (s : State) (kind : OpenKind) (element : ElementId) (scope : ScopeOccurrenceId) (site : ItemSite) (released : Option FlowSource) :
    Adds P s (s.openSubscription kind element scope site released).1 := by
  have reserves := Laws.State.reserve_reserves s element scope site.role .flow released
  rw [openSubscription_eq s kind element scope site released, putItem_eq]
  exact .none rfl rfl fun o inside => (reserves.mem_occurrences inside).elim (fun old => .inl ⟨o, old, rfl, rfl, rfl⟩) fun new =>
    .inr fun body => by rw [new, reserves.continued]; exact Laws.Step.flow_ne_multiInstance body

end Adds

/-- What the firing of `g` queues beside its writes and cancellations: it completes the fired item's own occurrence or the gateway it is an arm
of, and tells no compensation run that it is ready. -/
def Tame (g : OpenItem) (signal : Signal) : Prop :=
  (∀ id leave writes rule, signal = .complete id leave writes rule → id = g.id.occurrence ∨ g.site = .arm id) ∧
    ∀ scope trigger ordinal, signal ≠ .compensationReady scope trigger ordinal

/-- A state a firing left, with what a later opening needs of it. -/
structure Fires (ctx : Ctx) (g : OpenItem) (q t : State) : Prop where
  behind : Behind ctx g q t
  ready : Ready t
  stands : g.scope ∈ scopeIds t
  sorts : Sorts ctx q → Sorts ctx t
  /-- What may end once the fired item closed may end behind the firing. -/
  ends : ∀ id, Endable ctx (q.closeItem g.id) id → Endable ctx t id
  holds : HoldsOnly q t
  adds : Adds (Tame g) q t

theorem Fires.signal {g : OpenItem} {q : State} (fires : Fires ctx g q t) (signal : Signal) (fits : Sorts ctx q → Fits ctx t signal)
    (tame : Tame g signal := by exact ⟨nofun, nofun⟩) : Fires ctx g q (t.signal signal) :=
  ⟨fires.behind.next (.signal fires.ready.keyed _ signal), fires.ready.signal signal, by rw [signal_eq]; exact fires.stands,
    fun sorts => (fires.sorts sorts).signal (fits sorts), fun id may => by rw [signal_eq]; exact fires.ends id may, by rw [signal_eq]; exact fires.holds,
    fires.adds.trans (.signal t tame)⟩

theorem Fires.writes {g : OpenItem} {q : State} (fires : Fires ctx g q t) {scope : ScopeOccurrenceId} {writes : List (String × Value)} {writer : Writer}
    (offered : writer.offered = true ∧ writer.transients = [] := by exact ⟨rfl, rfl⟩) : Fires ctx g q (t.signal (.write scope writes writer)) :=
  fires.signal _ fun _ => .write offered

theorem Fires.cancels {g : OpenItem} {q : State} (fires : Fires ctx g q t) {id : OccurrenceId} (may : Endable ctx (q.closeItem g.id) id) :
    Fires ctx g q (t.signal (.cancel id)) := fires.signal _ fun _ => .cancel (fires.ends id may)

theorem Fires.completes {g : OpenItem} {q : State} (fires : Fires ctx g q t) {id : OccurrenceId} {leave : Leave} {writes : _} {rule : _}
    (may : Endable ctx (q.closeItem g.id) id) (own : id = g.id.occurrence ∨ g.site = .arm id := by exact .inl rfl) :
    Fires ctx g q (t.signal (.complete id leave writes rule)) :=
  fires.signal _ (fun _ => .complete (fires.ends id may)) ⟨fun _ _ _ _ same => (Signal.complete.inj same).1 ▸ own, nofun⟩

/-- What an item hangs on has begun, so it may end. -/
theorem endable_host {g : OpenItem} (formed : WellFormed ctx.program s) (openG : g ∈ itemList s.openItems) {host : OccurrenceId} (hangs : g.attachedTo = some host) :
    Endable ctx (s.closeItem g.id) host := by
  obtain ⟨occurrence, stands, rfl, begun, -⟩ := formed.owned.attachments g openG host hangs
  exact (endable_of formed (formed.issued.occurrences occurrence stands) fun other there same => by
    rw [Laws.Admission.Flow.unique_of_nodup_map formed.distinct.occurrences _ there _ stands same]; exact begun).fewer (fun _ found => (Cut.close s g.id).issued ▸ found)
      fun item inside => .inl ((Cut.close s g.id).old item inside)

theorem held_quiet (s : State) (scope : ScopeOccurrenceId) : Shrinks s (s.withdrawHeld scope) := by
  rw [withdrawHeld_eq]
  refine ⟨fun _ => id, fun _ => id, rfl, fun _ => id, fun _ entry there => ⟨entry, ?_, id⟩, rfl⟩
  dsimp only at there
  rw [Std.ExtTreeMap.getElem?_filter'] at there
  exact (Option.filter_eq_some_iff.mp there).1

theorem heldOf_quiet (s : State) (id : OccurrenceId) : Shrinks s (s.withdrawHeldOf id) :=
  withdrawHeldOf_induction (Shrinks s) (fun t scope quiet => quiet.trans (held_quiet t scope)) s id (.refl s)

theorem Fires.heldOf {g : OpenItem} {q : State} (fires : Fires ctx g q t) (id : OccurrenceId) : Fires ctx g q (t.withdrawHeldOf id) :=
  ⟨fires.behind.next (.heldOf fires.ready.keyed _ id), fires.ready.heldOf id,
    by rw [scopeIds, (withdrawHeldOf_steady t id).scopes]; exact fires.stands,
    fun sorts => (heldOf_quiet t id).sorts (fires.sorts sorts), fun other may => (heldOf_quiet t id).ends (fires.ends other may),
    fires.holds.trans (heldOf_quiet t id).held, fires.adds.trans (heldOf_adds t id)⟩

theorem Fires.opens {g : OpenItem} {q : State} (fires : Fires ctx g q t) {kind : OpenKind} (plain : kind.view.conditional = none)
    (element : ElementId) (site : ItemSite) (room : Sorts ctx q → Room ctx t kind element g.scope site) (released : Option FlowSource := none)
    (idle : ∀ detail, kind = .job detail → Reruns detail.phase → ¬ Terminates ctx element) :
    Fires ctx g q (t.openSubscription kind element g.scope site released).1 :=
  have opened := fires.ready.opens kind element fires.stands site released
  ⟨fires.behind.next (.opens fires.ready _ plain element fires.stands site released), opened.1, opened.2 ▸ fires.stands,
    fun sorts => (fires.sorts sorts).opened fires.ready.issuer element g.scope site released (room sorts) idle, fun id may => opened_ends fires.ready.issuer element g.scope site released (fires.ends id may), fun id entry there => fires.holds id entry (by rw [openSubscription_eq t kind element g.scope site released] at there; exact there),
    fires.adds.trans (opens_adds ..)⟩

theorem cut_scopes (cut : Cut s t) : scopeIds t = scopeIds s := congrArg (List.map ScopeOccurrence.id) (scopes_congr cut.scopes)

/-- Closing one item leaves every other open. -/
theorem still_open {program : Program} {g item : OpenItem} (formed : WellFormed program s) (openG : g ∈ itemList s.openItems) (open_ : item ∈ itemList s.openItems)
    (other : item ≠ g) : item ∈ itemList (s.closeItem g.id).openItems := by
  obtain ⟨key, at_⟩ := mem_itemList.mp open_
  rw [closeItem_eq]
  refine mem_itemList.mpr ⟨key, ?_⟩
  dsimp only
  rw [Std.ExtTreeMap.getElem?_erase]
  refine (ite_eq_right fun is => other ?_).trans at_
  obtain ⟨_, atG⟩ := mem_itemList.mp openG
  obtain rfl := formed.distinct.items _ _ atG
  rw [Std.LawfulEqCmp.eq_of_compare is, at_] at atG
  exact Option.some.inj atG

/-- What may end once an item that withdraws nothing closed may end while it stands. -/
theorem Endable.reopened {g : OpenItem} (formed : WellFormed program s) (openG : g ∈ itemList s.openItems) (idle : withdrawal ctx g = none) {id : OccurrenceId}
    (may : Endable ctx (s.closeItem g.id) id) : Endable ctx s id := by
  refine ⟨fun unit index fresh => (Cut.close s g.id).issued ▸ may.1 unit index fresh, fun item inside own => ?_⟩
  by_cases same : item = g
  · exact same ▸ idle
  · exact may.2 item (still_open formed openG inside same) own

/-- A firing that withdraws nothing, its item open or closed. -/
theorem Fires.idle {g : OpenItem} {q w : State} (formed : WellFormed ctx.program q) (openG : g ∈ itemList q.openItems)
    (idle : withdrawal ctx g = none) (closed : w = q ∨ w = q.closeItem g.id) : Fires ctx g q w := by
  have both : WellFormed ctx.program w ∧ Cut q w := by
    rcases closed with rfl | rfl
    · exact ⟨formed, .refl _⟩
    · exact ⟨(closeItem_fired formed openG).1, .close _ _⟩
  refine ⟨⟨w, w, closed, by rw [idle], .refl both.1.distinct.items _⟩, .of_formed both.1, cut_scopes both.2 ▸ formed.owned.itemScopes g openG, both.2.sorts, fun id may => ?_, fun _ entry there => ⟨entry, both.2.held ▸ there, id⟩, both.2.adds ?_⟩
  rotate_left
  · rcases closed with rfl | rfl
    · exact .same rfl
    · rw [closeItem_eq]; exact .same rfl
  rcases closed with rfl | rfl
  · exact may.reopened formed openG idle
  · exact may

/-- What a firing withdraws holds the item it fires. -/
theorem taken_own {g : OpenItem} {withdraw : Withdrawal} (kind : withdrawal ctx g = some withdraw) : Taken s g withdraw := by
  have hung : ∀ host, g.site = .boundary host ∨ g.site = .arm host → g.attachedTo = some host := fun host site => by
    unfold OpenItem.attachedTo; rcases site with site | site <;> rw [site] <;> rfl
  unfold withdrawal at kind
  split at kind
  · repeat' split at kind
    all_goals first
      | (cases kind; done)
      | (cases kind; unfold Taken; exact .inr (.inl (hung _ (.inl (by assumption)))))
  · cases kind; unfold Taken; exact hung _ (.inr (by assumption))
  · dsimp only at kind
    split at kind
    · cases kind; unfold Taken; exact .inl ((mem_inside ..).mpr (.inl rfl))
    · cases kind
  all_goals cases kind

/-- A firing that withdraws, its item closed first or not. -/
theorem Fires.withdraws {g : OpenItem} {q w : State} {withdraw : Withdrawal} (formed : WellFormed ctx.program q)
    (openG : g ∈ itemList q.openItems) (kind : withdrawal ctx g = some withdraw) (closed : w = q ∨ w = q.closeItem g.id) :
    Fires ctx g q (withdraw.withdrawFrom w) := by
  have both : WellFormed ctx.program w ∧ Cut q w := by
    rcases closed with rfl | rfl
    · exact ⟨formed, .refl _⟩
    · exact ⟨(closeItem_fired formed openG).1, .close _ _⟩
  have after := withdraw_wellFormed both.1 withdraw
  have cut := both.2.trans (.withdraw both.1 withdraw)
  refine ⟨⟨w, _, closed, by rw [kind], .refl after.distinct.items _⟩, .of_formed after, cut_scopes cut ▸ formed.owned.itemScopes g openG, cut.sorts, fun id may => ?_, fun _ entry there => ⟨entry, cut.held ▸ there, id⟩, cut.adds (Roled.trans ?_ (withdraw_roled withdraw w))⟩
  rotate_left
  · rcases closed with rfl | rfl
    · exact .same rfl
    · rw [closeItem_eq]; exact .same rfl
  refine may.fewer (fun _ found => by rw [cut.issued]; exact (Cut.close q g.id).issued ▸ found) fun item inside => .inl ?_
  have old := cut.old item inside
  refine still_open formed openG old fun same => ?_
  subst same
  obtain ⟨_, atG⟩ := mem_itemList.mp openG
  obtain rfl := formed.distinct.items _ _ atG
  obtain ⟨other, stored⟩ := mem_itemList.mp inside
  obtain rfl := after.distinct.items _ _ stored
  rcases closed with rfl | rfl
  · rw [(taken_iff formed atG withdraw).mpr (taken_own kind)] at stored; cases stored
  · rcases (Cut.withdraw both.1 withdraw).items item.id with gone | still
    · rw [gone] at stored; cases stored
    · rw [still, closeItem_eq] at stored; dsimp only at stored
      rw [Std.ExtTreeMap.getElem?_erase_self] at stored; cases stored

/-- What the firing of `g` leaves open was, but for items no Conditional is among. -/
theorem Fires.old {g : OpenItem} {q : State} (fires : Fires ctx g q t) (formed : WellFormed ctx.program q) (openG : g ∈ itemList q.openItems) :
    ∀ item ∈ itemList t.openItems, item ∈ itemList q.openItems ∨ item.kind.view.conditional = none := fun item inside => by
  obtain ⟨w, u, closed, withdrew, inert⟩ := fires.behind
  refine (inert.adds item inside).imp_left fun inU => ?_
  have both : WellFormed ctx.program w ∧ Cut q w := by
    rcases closed with rfl | rfl
    · exact ⟨formed, .refl _⟩
    · exact ⟨(closeItem_fired formed openG).1, .close _ _⟩
  refine both.2.old item ?_
  subst withdrew
  split at inU
  · exact (Cut.withdraw both.1 _).old item inU
  · exact inU

/-- **Where an item stands there is room for the next of its kind**, no Conditional's: a cycle's Timer, before the open one closes or after. -/
theorem Sorts.room {g : OpenItem} (sorts : Sorts ctx s) (keyed : KeyedBy s.openItems) (openG : g ∈ itemList s.openItems) (plainG : g.kind.view.conditional = none)
    {kind : OpenKind} (plain : kind.view.conditional = none) : Room ctx s kind g.element g.scope g.site where
  starts := sorts.starts g openG
  alone at_ old inside atOld lies on := ⟨plain, Classical.byContradiction fun met => by
    obtain rfl := keyed.eq_of_id openG inside (sorts.single old inside g openG atOld at_ lies.symm on.symm met)
    exact met plainG⟩
  unhung := sorts.unhung g openG

theorem Fires.room {g : OpenItem} {q : State} (fires : Fires ctx g q t) (formed : WellFormed ctx.program q) (openG : g ∈ itemList q.openItems)
    (plainG : g.kind.view.conditional = none) {kind : OpenKind} (plain : kind.view.conditional = none) (sorts : Sorts ctx q) :
    Room ctx t kind g.element g.scope g.site :=
  have room := sorts.room formed.distinct.items openG plainG plain
  ⟨room.starts, fun at_ old inside atOld lies on => ⟨plain, (fires.old formed openG old inside).elim (fun was => (room.alone at_ old was atOld lies on).2) id⟩,
    fun host at_ => fires.holds.absent (room.unhung host at_)⟩

/-- What a firing that withdraws nothing leaves of its subscription (`afterFiring`): it stays, closes, or its cycle reopens. -/
theorem after_fires {g : OpenItem} {q : State} (formed : WellFormed ctx.program q) (openG : g ∈ itemList q.openItems)
    (idle : withdrawal ctx g = none) : Fires ctx g q (afterFiring q g).1 := by
  rcases Laws.Subscriptions.afterFiring_cases q g with same | same | ⟨detail, timed, same⟩ <;> rw [same]
  · exact .idle formed openG idle (.inl rfl)
  · exact .idle formed openG idle (.inr rfl)
  · have closed : Fires ctx g q (q.closeItem g.id) := .idle formed openG idle (.inr rfl)
    have plain : (OpenKind.timer detail).view.conditional = none := by unfold OpenKind.view; dsimp only; split <;> rfl
    exact closed.opens plain _ _ (closed.room formed openG (timed_plain timed) plain) _ nofun

/-- The reservation a firing that withdraws nothing leaves is its item's. -/
theorem after_reserved {g : OpenItem} {q w : State} {reserved : OccurrenceId} (same : afterFiring q g = (w, some reserved)) : reserved = g.id.occurrence := by
  rcases Laws.Subscriptions.afterFiring_cases q g with is | is | ⟨_, -, is⟩ <;> rw [is] at same <;> cases same <;> rfl

/-! ### The firing that clears

An interrupting Event Sub-Process that stands its `asyncBefore` clears the scope occurrence it fires in at its firing
(`Ctx.interruptInside`), so what stays is read through a smaller scope tree. -/

section Clears
variable {le : Issue → Issue → Bool} {scope : ScopeOccurrenceId}

/-- A sublist that misses nothing of a list without repetition is that list. -/
theorem sublist_whole {α : Type} : ∀ {less all : List α}, less.Sublist all → all.Nodup → (∀ a ∈ all, a ∈ less) → less = all
  | _, _, .slnil, _, _ => rfl
  | _, _, .cons b sub, apart, every =>
    absurd (sub.subset (every b (List.mem_cons_self ..))) (List.nodup_cons.mp apart).1
  | _, _, .cons_cons b sub, apart, every => by
    obtain ⟨fresh, apart⟩ := List.nodup_cons.mp apart
    rw [sublist_whole sub apart fun a inside => (List.mem_cons.mp (every a (List.mem_cons_of_mem _ inside))).resolve_left fun same => fresh (same ▸ inside)]

/-- An occurrence an item outside `scope` hangs on, or waits for, owns nothing a clearing of `scope` removes: what it owns lies
right below the item's scope occurrence. -/
theorem owned_outside {program : Program} (formed : WellFormed program s) (present : scope ∈ scopeIds s) {item : OpenItem} (openI : item ∈ itemList s.openItems)
    (outside : item.scope ∉ s.inside scope) {entry : ScopeOccurrence} (stands : entry ∈ s.scopes) {o : OccurrenceId}
    (owns : entry.occurrence = some o) (holds : item.id.occurrence = o ∨ item.attachedTo = some o) :
    ¬ StrictlyWithin s entry.id scope := by
  intro ⟨within, differs⟩
  have placed : entry.id.parent? = some item.scope := by
    rcases holds with own | hangs
    · obtain ⟨occurrence, member, named, -, lies⟩ := formed.owned.itemOccurrences item openI
      rw [← lies]; exact formed.ownedBelow entry stands occurrence member (by rw [owns, named, own])
    · obtain ⟨occurrence, member, named, -, lies⟩ := formed.owned.attachments item openI o hangs
      rw [← lies]; exact formed.ownedBelow entry stands occurrence member (by rw [owns, named])
  rcases inside_up formed.distinct.scopesKeyed (formed.owned.itemScopes item openI) placed
    ((inside_iff formed present _).mpr within) with same | up
  · exact differs same
  · exact outside up

/-- A clearing journals what it cancels and logs no write. -/
theorem clears_log (s : State) (scope : ScopeOccurrenceId) : Logged (s.withdrawInside scope) (s.clearInside le scope) := by
  rw [withdrawInside_eq]
  unfold State.clearInside State.recordCancelled
  exact ⟨rfl, rfl⟩

/-- What stands outside a cleared scope occurrence keeps its home and everything above it. -/
theorem clears_home {keep : List OccurrenceId} (formed : WellFormed ctx.program s) (formedC : WellFormed ctx.program (s.clearInside le scope keep)) (present : scope ∈ scopeIds s)
    {x : OpenItem} (old : x ∈ itemList s.openItems) (away : x.scope ∉ s.inside scope) :
    homeScope (s.clearInside le scope keep) x = homeScope s x ∧ Above s (s.clearInside le scope keep) (homeScope s x) := by
  have cleared := clearInside_cleared (le := le) formed present keep
  have keyed := formed.distinct.scopesKeyed
  have fewer := (clearInside_shrinks (le := le) s scope keep).1
  have stands : ∀ {entry}, entry ∈ s.scopes → ¬ StrictlyWithin s entry.id scope → entry ∈ (s.clearInside le scope keep).scopes :=
    fun member away => (cleared.scopes _).mpr ⟨member, away⟩
  have ownsS := ownedBy_eq formed.owners (homeOwner x)
  have ownsC := ownedBy_eq formedC.owners (homeOwner x)
  have holder : ∀ {entry : ScopeOccurrence}, entry.occurrence = some (homeOwner x) → entry ∈ s.scopes → ¬ StrictlyWithin s entry.id scope :=
    fun owns member => owned_outside formed present old away member owns (by
      unfold homeOwner; cases hangs : x.attachedTo <;> simp)
  have same : (s.clearInside le scope keep).ownedBy (homeOwner x) = s.ownedBy (homeOwner x) := by
    have less : ((s.clearInside le scope keep).ownedBy (homeOwner x)).Sublist (s.ownedBy (homeOwner x)) := by
      rw [ownsS, ownsC]; exact fewer.filter _
    have apart : (s.ownedBy (homeOwner x)).Nodup := by
      rw [ownsS]; exact ((List.pairwise_map.mp formed.distinct.scopes).imp fun differ same => differ (congrArg _ same)).filter _
    refine sublist_whole less apart fun entry member => ?_
    rw [ownsS] at member
    obtain ⟨member, owns⟩ := List.mem_filter.mp member
    rw [ownsC]
    exact List.mem_filter.mpr ⟨stands member (holder (beq_iff_eq.mp owns) member), owns⟩
  have home : homeScope (s.clearInside le scope keep) x = homeScope s x := by
    unfold homeScope State.ownScope State.localScope?; rw [same]
  have homeAway : ¬ StrictlyWithin s (homeScope s x) scope := by
    cases found : (s.ownedBy (homeOwner x)).find? (·.calledInstance.isNone) with
    | none =>
      have here : homeScope s x = x.scope := by unfold homeScope State.ownScope State.localScope?; rw [found]; rfl
      rw [here]; exact fun strictly => away ((inside_iff formed present _).mpr strictly.1)
    | some entry =>
      have here : homeScope s x = entry.id := by unfold homeScope State.ownScope State.localScope?; rw [found]; rfl
      obtain ⟨member, owner⟩ := mem_ownedBy (List.mem_of_find?_eq_some found)
      rw [here]; exact holder owner member
  have above : Above s (s.clearInside le scope keep) (homeScope s x) := fun over within => by
    have overIn := over_stands within formed (home_stands formed old)
    obtain ⟨entry, member, rfl⟩ := List.mem_map.mp overIn
    have outer : ¬ StrictlyWithin s entry.id scope := fun strictly => homeAway ⟨within.trans strictly.1, fun equal => by
      have back : Within s scope entry.id := equal ▸ within
      exact strictly.2 (Within.antisymm formed overIn strictly.1 back)⟩
    refine ⟨?_, Option.ext fun entries => ?_⟩
    · rw [find?_record keyed member, find?_record formedC.distinct.scopesKeyed (stands member outer)]
    · rw [cleared.variables]; exact ⟨And.left, fun held => ⟨held, outer⟩⟩
  exact ⟨home, above⟩

/-- **Clearing a scope occurrence whose items are withdrawn is inert.** -/
theorem Inert.clears (formed : WellFormed ctx.program s) (present : scope ∈ scopeIds s) (g : ItemKey) :
    Inert ctx g (s.withdrawInside scope) (s.clearInside le scope) := by
  have cleared := clearInside_cleared (le := le) formed present []
  have formedC : WellFormed ctx.program (s.clearInside le scope) := clearInside_wellFormed formed present (fun _ _ none_ => by simp at none_)
    fun item openI outer host hangs occurrence member named => by
      obtain ⟨other, inOther, sameOther, -, lies⟩ := formed.owned.attachments item openI host hangs
      obtain rfl := occurrence_unique formed member inOther (named.trans sameOther.symm)
      exact .inl (lies ▸ outer.resolve_right (by simp))
  have keyed := formed.distinct.scopesKeyed
  have fewer := (clearInside_shrinks (le := le) s scope []).1
  have cut := Cut.inside s scope
  have outside : ∀ {x}, x ∈ itemList (s.clearInside le scope).openItems → x ∈ itemList s.openItems ∧ x.scope ∉ s.inside scope := fun {x} inside =>
    have ⟨old, away⟩ := (cleared.items x).mp inside
    ⟨old, fun within => away.resolve_right (by simp) ((inside_iff formed present _).mp within)⟩
  have left : ∀ {x}, x ∈ itemList (s.withdrawInside scope).openItems ↔ x ∈ itemList s.openItems ∧ x.scope ∉ s.inside scope := fun {x} => by
    rw [withdrawInside_eq_of formed.rangeKeyed]
    dsimp only
    constructor
    · intro inside
      obtain ⟨key, at_⟩ := mem_itemList.mp inside
      simp only [Std.ExtTreeMap.getElem?_filter'] at at_
      obtain ⟨old, kept⟩ := Option.filter_eq_some_iff.mp at_
      exact ⟨mem_itemList.mpr ⟨key, old⟩, by simpa using kept⟩
    · rintro ⟨inside, kept⟩
      obtain ⟨key, at_⟩ := mem_itemList.mp inside
      refine mem_itemList.mpr ⟨key, ?_⟩
      simp only [Std.ExtTreeMap.getElem?_filter']
      exact Option.filter_eq_some_iff.mpr ⟨at_, by simpa using kept⟩
  have stands : ∀ {entry}, entry ∈ s.scopes → ¬ StrictlyWithin s entry.id scope → entry ∈ (s.clearInside le scope).scopes :=
    fun member away => (cleared.scopes _).mpr ⟨member, away⟩
  have onto : ∀ {x r : ScopeOccurrenceId}, x ∈ scopeIds (s.clearInside le scope) → x ∈ s.inside r → x ∈ (s.clearInside le scope).inside r :=
    fun {x r} there within => by
      rcases (mem_inside ..).mp within with same | below
      · exact (mem_inside ..).mpr (.inl same)
      · obtain ⟨entry, -, named, under⟩ := (mem_nestedKeys_scopes keyed _ _).mp below
        obtain ⟨entry', member', named'⟩ := List.mem_map.mp there
        exact (mem_inside ..).mpr (.inr ((mem_nestedKeys_scopes formedC.distinct.scopesKeyed _ _).mpr ⟨entry', member', named', under⟩))
  refine ⟨clears_log s scope, fun x inside trigger _ accurate => ?_, fun f _ _ withdraw _ x inside _ _ taken => ?_, fun signal inside => ?_, fun x inside _ _ root => ?_, fun item inside _ => ?_,
    fun item inside => .inl (left.mpr (outside inside))⟩
  · obtain ⟨old, away⟩ := outside inside
    replace accurate := accurate.reads (t := s) cut.scopes.symm cut.variables.symm cut.owners.symm cut.clock.symm
    rcases accurate with other | ⟨detail, value, has, last, reads⟩
    · exact .inl other
    obtain ⟨home, above⟩ := clears_home (le := le) formed formedC present old away
    refine .inr ⟨detail, value, has, last, ?_⟩
    rw [← reads, home]
    unfold predicateHolds State.evalContext
    rw [above.visible, show (s.clearInside le scope).logicalTimeMs = s.logicalTimeMs by obtain ⟨_, made⟩ := clearInside_eq (le := le) s scope []; rw [made]]
  · obtain ⟨old, away⟩ := outside inside
    have there := formedC.owned.itemScopes x inside
    replace taken : Taken s x withdraw := taken.congr cut.scopes.symm cut.owners.symm rfl rfl rfl
    cases withdraw with
    | arms gateway => exact taken
    | host o =>
      rcases taken with own | hangs | ⟨entry, owned, within⟩
      · exact .inl own
      · exact .inr (.inl hangs)
      · rw [ownedBy_eq formed.owners] at owned
        obtain ⟨member, owns⟩ := List.mem_filter.mp owned
        refine .inr (.inr ⟨entry, ?_, onto there within⟩)
        rw [ownedBy_eq formedC.owners]
        exact List.mem_filter.mpr ⟨stands member fun strictly => away (inside_trans keyed ((inside_iff formed present _).mpr strictly.1) within), owns⟩
    | inside region =>
      rcases taken with within | ⟨uncalled, host, owns, hangs⟩
      · exact .inl (onto there within)
      · obtain ⟨entry, at_, ownsEntry⟩ := Option.bind_eq_some_iff.mp owns
        obtain ⟨member, rfl⟩ := scopeOf?_some at_
        have still := stands member (owned_outside formed present old away member ownsEntry (.inr hangs))
        have same : (s.clearInside le scope).scopeOf? entry.id = s.scopeOf? entry.id := by
          rw [find?_record keyed member, find?_record formedC.distinct.scopesKeyed still]
        exact .inr ⟨by unfold State.calledRoot at uncalled ⊢; rw [same]; exact uncalled, host, by rw [same]; exact owns, hangs⟩
  · rw [allSignals_clearInside, ← cut.queued]; exact inside
  · obtain ⟨old, away⟩ := outside inside
    rw [calledRoot_same cut.scopes] at root
    obtain ⟨entry, member, here⟩ := List.mem_map.mp (formed.owned.itemScopes x old)
    have still := stands member fun strictly => away (here ▸ (inside_iff formed present _).mpr strictly.1)
    rw [calledRoot_eq, ← here, find?_record keyed member] at root
    rw [calledRoot_eq, ← here, find?_record formedC.distinct.scopesKeyed still]
    exact root
  · obtain ⟨old, away⟩ := left.mp inside
    obtain ⟨key, at_⟩ := mem_itemList.mp ((cleared.items item).mpr ⟨old, .inl fun within => away ((inside_iff formed present _).mpr within)⟩)
    obtain rfl := formedC.distinct.items _ _ at_
    exact at_

end Clears

/-! ### The firing functions -/

theorem Fires.held {g : OpenItem} {q : State} (fires : Fires ctx g q t) (scope : ScopeOccurrenceId) : Fires ctx g q (t.withdrawHeld scope) := by
  have quiet := held_quiet t scope
  refine ⟨fires.behind.next (.held fires.ready.keyed _ scope), ?_, ?_, fun sorts => quiet.sorts (fires.sorts sorts), fun id may => quiet.ends (fires.ends id may),
    fires.holds.trans quiet.held, fires.adds.trans (held_adds t scope)⟩ <;> rw [withdrawHeld_eq]
  · exact fires.ready.same rfl rfl rfl rfl rfl rfl (.of_same rfl rfl rfl (.of_eq rfl)) (.of_same rfl rfl (.of_eq rfl))
  · exact fires.stands

/-- What a firing leaves, whose delivery first queued what it writes on its receiver (`Feature.Subscriptions.firedTargets`). -/
def FiresFrom (ctx : Ctx) (g : OpenItem) (p t : State) : Prop :=
  ∃ q, (q = p ∨ ∃ scope writes writer, (writer.offered = true ∧ writer.transients = []) ∧ q = p.signal (.write scope writes writer)) ∧ Fires ctx g q t

/-- What the hook that stands a job does (`Feature.Flow.standBefore`): it opens one. -/
def Stands (hooks : SubscriptionsHooks) (ctx : Ctx) : Prop := ∀ element scope a b, hooks.standBefore ctx element none scope a = .ok b →
  ∃ detail released, b = (a.openSubscription (.job detail) element scope .job released).1

theorem job_plain (detail : JobDetail) : (OpenKind.job detail).view.conditional = none := by
  unfold OpenKind.view; dsimp only; split <;> rfl

theorem Fires.stood {hooks : SubscriptionsHooks} (stand : Stands hooks ctx) {g : OpenItem} {q v : State} (fires : Fires ctx g q t)
    {element : ElementId} (calm : ¬ Terminates ctx element) (ran : hooks.standBefore ctx element none g.scope t = .ok v) : Fires ctx g q v := by
  obtain ⟨detail, released, rfl⟩ := stand _ _ _ _ ran
  exact fires.opens (job_plain detail) element .job (fun _ => .other trivial) released fun _ _ _ => calm

/-- What a boundary's firing withdraws, off its site. -/
theorem withdrawal_boundary {g : OpenItem} {host : OccurrenceId} {element : Element} {boundary : Boundary} (site : g.site = .boundary host)
    (found : ctx.program.boundary? g.element = some (element, boundary)) :
    withdrawal ctx g = if boundary.interrupting then some (.host host) else none := by
  unfold withdrawal; simp only [site, found]

theorem standBoundary_fires {hooks : SubscriptionsHooks} (stand : Stands hooks ctx) (apart : ∀ id, (ctx.program.element? id).isSome = true → ctx.program.boundary? id = none) {g : OpenItem} {host : OccurrenceId} {element : Element}
    {boundary : Boundary} {values : List (String × Value)} {q : State} (formed : WellFormed ctx.program q) (openG : g ∈ itemList q.openItems)
    (site : g.site = .boundary host) (found : ctx.program.boundary? g.element = some (element, boundary))
    (ran : standBoundary hooks ctx boundary host g values q = .ok t) : Fires ctx g q t := by
  have kind := withdrawal_boundary site found
  have stood : ∀ {fired v : State}, Fires ctx g q fired → (if (fired.signal (.write g.scope values
      { rule := .outward, source := fired.scopeSource g.scope })).stands g.scope then hooks.standBefore ctx boundary.id none g.scope
        (fired.signal (.write g.scope values { rule := .outward, source := fired.scopeSource g.scope }))
      else .error (.semanticFailure .invariant "boundary-scope-gone")) = .ok v → Fires ctx g q v := fun fires ran => by
    split at ran
    · exact fires.writes.stood stand (unterminated_boundary apart found) ran
    · cases ran
  unfold standBoundary at ran
  dsimp only at ran
  cases interrupting : boundary.interrupting with
  | true =>
    rw [interrupting] at ran kind
    simp only [ite_true] at ran kind
    split at ran
    · cases ran
    · exact stood (((Fires.withdraws formed openG kind (.inl rfl)).heldOf host).cancels (endable_host formed openG (by unfold OpenItem.attachedTo; rw [site]; rfl))) ran
  | false =>
    rw [interrupting] at ran kind
    simp only [Bool.false_eq_true, ite_false] at ran kind
    have after := after_fires formed openG kind
    split at ran
    · rename_i same; rw [same] at after; exact stood after ran
    · rename_i same; rw [same] at after; exact stood (after.cancels (after_reserved same ▸ endable_fired formed openG)) ran

/-- A delivery's targets only queue a write. -/
theorem targets_queue {owner : OccurrenceId} {values : List (String × Value)} {p q : State} (ran : ctx.frameWrite owner values p = .ok q) :
    q = p ∨ ∃ scope writes writer, (writer.offered = true ∧ writer.transients = []) ∧ q = p.signal (.write scope writes writer) := by
  unfold Ctx.frameWrite at ran
  split at ran
  · cases ran; exact .inl rfl
  · obtain ⟨_, _, ran⟩ := Laws.ok_bind ran
    cases ran; exact .inr ⟨_, _, _, ⟨rfl, rfl⟩, rfl⟩

theorem fireBoundary_fires {hooks : SubscriptionsHooks} (stand : Stands hooks ctx) (apart : ∀ id, (ctx.program.element? id).isSome = true → ctx.program.boundary? id = none) {g : OpenItem} {host : OccurrenceId} {element : Element}
    {boundary : Boundary} {fired : Fired} {p : State} (formed : WellFormed ctx.program p)
    (writes : ∀ scope values writer, WellFormed ctx.program (p.signal (.write scope values writer))) (openG : g ∈ itemList p.openItems)
    (site : g.site = .boundary host) (found : ctx.program.boundary? g.element = some (element, boundary))
    (ran : fireBoundary hooks ctx boundary host g fired p = .ok t) : FiresFrom ctx g p t := by
  unfold fireBoundary at ran
  obtain ⟨⟨state, values⟩, admitted, rest⟩ := Laws.ok_bind ran
  clear ran
  have ran := rest
  clear rest
  obtain rfl := Laws.Subscriptions.admitFiring_state admitted
  dsimp only at ran
  obtain ⟨_, _, ran⟩ := Laws.ok_bind ran
  obtain ⟨q, targets, ran⟩ := Laws.ok_bind ran
  have queued : q = state ∨ ∃ scope writes writer, (writer.offered = true ∧ writer.transients = []) ∧ q = state.signal (.write scope writes writer) := by
    unfold boundaryTargets at targets
    dsimp only at targets
    split at targets
    · split at targets
      · cases targets; exact .inl rfl
      · exact targets_queue targets
    · split at targets
      · cases targets; exact .inr ⟨_, _, _, ⟨rfl, rfl⟩, rfl⟩
      · cases targets
  have formedQ : WellFormed ctx.program q := by
    rcases queued with rfl | ⟨_, _, _, _, rfl⟩
    · exact formed
    · exact writes _ _ _
  have openQ : g ∈ itemList q.openItems := by
    rcases queued with rfl | ⟨_, _, _, _, rfl⟩
    · exact openG
    · rw [signal_eq]; exact openG
  refine ⟨q, queued, ?_⟩
  have kind := withdrawal_boundary site found
  split at ran
  · exact standBoundary_fires stand apart formedQ openQ site found ran
  · split at ran
    · rename_i interrupting
      rw [interrupting, ite_eq_left rfl] at kind
      split at ran
      · cases ran
      · cases ran
        unfold Boundary.fire
        rw [interrupting]
        exact (((Fires.withdraws formedQ openQ kind (.inr rfl)).heldOf host).cancels (endable_host formedQ openQ (by unfold OpenItem.attachedTo; rw [site]; rfl))).completes
          (endable_fired formedQ openQ)
    · rename_i interrupting
      rw [ite_eq_right interrupting] at kind
      cases ran
      unfold Boundary.fire
      have none_ : boundary.interrupting = false := by simpa using interrupting
      rw [none_]
      have after := after_fires formedQ openQ kind
      cases reserved : (afterFiring q g).2 with
      | none => exact after.signal _ fun _ => .plain trivial
      | some id => exact after.completes (after_reserved (Prod.ext rfl reserved) ▸ endable_fired formedQ openQ) (.inl (after_reserved (Prod.ext rfl reserved)))

/-- Only an arm's firing withdraws its gateway's arms. -/
theorem withdrawal_arms {g : OpenItem} {gateway : OccurrenceId} (kind : withdrawal ctx g = some (.arms gateway)) : g.site = .arm gateway := by
  unfold withdrawal at kind
  split at kind
  · repeat' split at kind
    all_goals cases kind
  · cases kind; assumption
  · dsimp only at kind
    split at kind <;> cases kind
  all_goals cases kind

theorem fireCatch_fires {hooks : SubscriptionsHooks} {subscription : Subscription} {g : OpenItem} {gateway : Option OccurrenceId}
    {fired : Fired} {p : State} (formed : WellFormed ctx.program p)
    (writes : ∀ scope values writer, WellFormed ctx.program (p.signal (.write scope values writer))) (openG : g ∈ itemList p.openItems)
    (kind : withdrawal ctx g = gateway.map .arms)
    (ran : fireCatch hooks ctx subscription gateway g fired p = .ok t) : FiresFrom ctx g p t := by
  unfold fireCatch at ran
  obtain ⟨⟨state, values⟩, admitted, rest⟩ := Laws.ok_bind ran
  clear ran
  have ran := rest
  clear rest
  obtain rfl := Laws.Subscriptions.admitFiring_state admitted
  dsimp only at ran
  obtain ⟨q, targets, ran⟩ := Laws.ok_bind ran
  have queued : q = state ∨ ∃ scope writes writer, (writer.offered = true ∧ writer.transients = []) ∧ q = state.signal (.write scope writes writer) := by
    unfold catchTargets at targets
    dsimp only at targets
    split at targets
    · split at targets
      · cases targets; exact .inl rfl
      · cases targets
    · exact targets_queue targets
  have formedQ : WellFormed ctx.program q := by
    rcases queued with rfl | ⟨_, _, _, _, rfl⟩
    · exact formed
    · exact writes _ _ _
  have openQ : g ∈ itemList q.openItems := by
    rcases queued with rfl | ⟨_, _, _, _, rfl⟩
    · exact openG
    · rw [signal_eq]; exact openG
  refine ⟨q, queued, ?_⟩
  obtain ⟨_, _, ran⟩ := Laws.ok_bind ran
  cases ran
  cases gateway with
  | none => exact (Fires.idle formedQ openQ kind (.inr rfl)).completes (endable_fired formedQ openQ)
  | some gateway => exact ((Fires.withdraws formedQ openQ kind (.inr rfl)).completes (endable_host formedQ openQ (taken_own (s := q) kind)) (.inr (withdrawal_arms kind))).completes (endable_fired formedQ openQ)

/-- What an Event Sub-Process start's firing withdraws, off its site. -/
theorem withdrawal_start {g : OpenItem} {eventSubProcess : ElementId} {subscription : Subscription} {interrupting : Bool} (site : g.site = .start)
    (parent : ((ctx.program.element? g.element).bind (·.start?)).bind (fun (header, _) => header.parent) = some eventSubProcess)
    (start : ((ctx.program.element? eventSubProcess).bind (·.scope?)).bind (fun (_, payload) => ctx.eventStart payload) = some (subscription, interrupting)) :
    withdrawal ctx g = if interrupting then some (.inside g.scope) else none := by
  obtain ⟨owner, isScope, starts⟩ := Option.bind_eq_some_iff.mp start
  unfold withdrawal
  simp only [site]
  rw [show ((ctx.program.element? g.element).bind (·.start?)).bind (·.1.parent) = some eventSubProcess from parent, Option.bind_some, isScope, Option.bind_some,
    show ctx.eventStart owner.2 = some (subscription, interrupting) from starts]
  cases interrupting <;> rfl

theorem withdrawHost_cut {program : Program} (formed : WellFormed program s) (scope : ScopeOccurrenceId) : Cut s (s.withdrawHost scope) ∧ WellFormed program (s.withdrawHost scope) := by
  rcases withdrawHost_cases s scope with same | ⟨host, same⟩ <;> rw [same]
  · exact ⟨.refl s, formed⟩
  · exact ⟨.disarm formed.rangeKeyed formed.attached host, disarm_wellFormed formed host⟩

theorem Cut.shrinks (cut : Cut s t) : Shrinks s t := ⟨fun _ inside => cut.queued ▸ inside, fun _ inside => cut.tokens ▸ inside, cut.issued, cut.old, fun _ entry there => ⟨entry, cut.held ▸ there, id⟩, cut.lasting⟩

/-- What an interruption leaves was there, and lies outside what it clears or is kept. -/
theorem interruptInside_shrinks (formed : WellFormed ctx.program s) {scope : ScopeOccurrenceId} (present : scope ∈ scopeIds s) (keep : List OccurrenceId)
    (handled : Option InstanceFailure) : Shrinks s (ctx.interruptInside scope keep handled s) ∧
      ∀ item ∈ itemList (ctx.interruptInside scope keep handled s).openItems, item.scope ≠ scope ∨ item.id.occurrence ∈ keep := by
  obtain ⟨cut, formedH⟩ := withdrawHost_cut formed scope
  have presentH : scope ∈ scopeIds (s.withdrawHost scope) := cut_scopes cut ▸ present
  have less := cut.shrinks.trans (clear_shrinks (le := ctx.positionLe) formedH presentH keep)
  have away : ∀ item ∈ itemList ((s.withdrawHost scope).clearInside ctx.positionLe scope keep).openItems, item.scope ≠ scope ∨ item.id.occurrence ∈ keep :=
    fun item inside => (((clearInside_cleared formedH presentH keep).items item).mp inside).2.imp_left fun outside same =>
      outside ((inside_iff formedH presentH _).mp ((mem_inside ..).mpr (.inl same)))
  rw [Laws.Hooks.interruptInside_eq]
  dsimp only
  split <;> split <;> (try rw [handling_eq]) <;> (try rw [interrupt_eq]) <;> exact ⟨⟨less.signals, less.tokens, less.issued, less.items, less.held, less.lasting⟩, away⟩

/-- The firing that clears (`Ctx.interruptInside`). -/
theorem interruptInside_fires {g : OpenItem} {q : State} {handled : Option InstanceFailure} (formed : WellFormed ctx.program q) (openG : g ∈ itemList q.openItems)
    (kind : withdrawal ctx g = some (.inside g.scope)) (cleared : WellFormed ctx.program (ctx.interruptInside g.scope [] handled q))
    (stands : g.scope ∈ scopeIds (ctx.interruptInside g.scope [] handled q)) :
    Fires ctx g q (ctx.interruptInside g.scope [] handled q) := by
  obtain ⟨less, away⟩ := interruptInside_shrinks (ctx := ctx) formed (formed.owned.itemScopes g openG) [] handled
  refine ⟨⟨q, _, .inl rfl, by rw [kind], ?_⟩, .of_formed cleared, stands, less.sorts, fun id may => ?_, less.held, ?_⟩
  rotate_left
  · refine may.fewer (fun _ found => by rw [less.issued]; exact (Cut.close q g.id).issued ▸ found) fun item inside => .inl ?_
    exact still_open formed openG (less.items _ inside) fun same => (away item inside).elim (fun other => other (same ▸ rfl)) (by simp)
  · refine ((withdrawHost_cut formed g.scope).1.adds (withdrawHost_roled q g.scope)).trans ?_
    obtain ⟨_, made⟩ := clearInside_eq (le := ctx.positionLe) (q.withdrawHost g.scope) g.scope []
    rw [Laws.Hooks.interruptInside_eq]
    dsimp only
    split <;> split <;> (try rw [handling_eq]) <;> (try rw [interrupt_eq]) <;> rw [made] <;> exact .none rfl rfl (.filter rfl)
  have formedH : WellFormed ctx.program (q.withdrawHost g.scope) := by
    rcases withdrawHost_cases q g.scope with same | ⟨host, same⟩ <;> rw [same]
    · exact formed
    · exact disarm_wellFormed formed host
  have presentH : g.scope ∈ scopeIds (q.withdrawHost g.scope) := by
    have cut : Cut q (q.withdrawHost g.scope) := by
      rcases withdrawHost_cases q g.scope with same | ⟨host, same⟩ <;> rw [same]
      · exact .refl q
      · exact .disarm formed.rangeKeyed formed.attached host
    exact cut_scopes cut ▸ formed.owned.itemScopes g openG
  have clears := Inert.clears (ctx := ctx) (le := ctx.positionLe) formedH presentH g.id
  rw [Laws.Hooks.interruptInside_eq] at cleared ⊢
  dsimp only at cleared ⊢
  show Inert ctx g.id ((q.withdrawHost g.scope).withdrawInside g.scope) _
  have still : ∀ {a b : State}, Inert ctx g.id ((q.withdrawHost g.scope).withdrawInside g.scope) a → b.openItems = a.openItems →
      b.scopeMap = a.scopeMap → b.owners = a.owners → b.variables = a.variables → b.logicalTimeMs = a.logicalTimeMs →
      allSignals b = allSignals a → Logged a b → KeyedBy a.openItems → Inert ctx g.id ((q.withdrawHost g.scope).withdrawInside g.scope) b :=
    fun {a b} inert items scopes owners variables clock queued log keyed =>
      have base := Inert.refl (ctx := ctx) keyed g.id
      inert.trans (.of_same scopes owners variables clock log (fun _ inside => queued ▸ inside) (fun item inside other => items ▸ base.keeps item inside other)
        fun item inside => .inl (items ▸ inside))
  have keyed : KeyedBy ((q.withdrawHost g.scope).clearInside ctx.positionLe g.scope []).openItems :=
    (clearInside_rangeKeyed formedH.rangeKeyed g.scope []).items
  split <;> split
  · rw [handling_eq, interrupt_eq]; exact still clears rfl rfl rfl rfl rfl rfl ⟨rfl, rfl⟩ keyed
  · rw [handling_eq]; exact still clears rfl rfl rfl rfl rfl rfl ⟨rfl, rfl⟩ keyed
  · rw [interrupt_eq]; exact still clears rfl rfl rfl rfl rfl rfl ⟨rfl, rfl⟩ keyed
  · exact clears

/-- What a firing of `g` on an Event Sub-Process's start hands its begin, where the Event Sub-Process waits as no job: nothing, or writes of one that is
never held. -/
def Valued (hooks : SubscriptionsHooks) (ctx : Ctx) (g : OpenItem) (fired : Fired) (p : State) : Prop :=
  ∀ eventSubProcess, ((ctx.program.element? g.element).bind (·.start?)).bind (fun (header, _) => header.parent) = some eventSubProcess →
    ∀ subscription interrupting state values, ((ctx.program.element? eventSubProcess).bind (·.scope?) |>.bind fun (_, payload) => ctx.eventStart payload) = some (subscription, interrupting) →
      admitFiring hooks ctx subscription g fired p = .ok (state, values) → ctx.program.standsParent eventSubProcess = false →
        values = [] ∨ Waits.loads ∧ Unheld ctx eventSubProcess

theorem fireEventStart_fires {hooks : SubscriptionsHooks} (stand : Stands hooks ctx) {g : OpenItem} {eventSubProcess : ElementId}
    {fired : Fired} {p : State} (formed : WellFormed ctx.program p)
    (writes : ∀ scope values writer, WellFormed ctx.program (p.signal (.write scope values writer))) (openG : g ∈ itemList p.openItems)
    (site : g.site = .start)
    (parent : ((ctx.program.element? g.element).bind (·.start?)).bind (fun (header, _) => header.parent) = some eventSubProcess)
    (clears : ∀ q, WellFormed ctx.program q → g ∈ itemList q.openItems → WellFormed ctx.program (ctx.interruptInside g.scope [] none q) ∧
      g.scope ∈ scopeIds (ctx.interruptInside g.scope [] none q))
    (valued : Valued hooks ctx g fired p)
    (ran : fireEventStart hooks ctx eventSubProcess g fired p = .ok t) : FiresFrom ctx g p t := by
  unfold fireEventStart at ran
  dsimp only at ran
  split at ran
  · cases ran
  rename_i subscription interrupting start
  have kind := withdrawal_start site parent start
  have calm : ¬ Terminates ctx eventSubProcess := unterminated_scope (by obtain ⟨_, is, -⟩ := Option.bind_eq_some_iff.mp start; rw [is]; rfl)
  obtain ⟨⟨state, values⟩, admitted, rest⟩ := Laws.ok_bind ran
  clear ran
  have ran := rest
  clear rest
  have loaded := valued _ parent _ _ _ _ start admitted
  obtain rfl := Laws.Subscriptions.admitFiring_state admitted
  dsimp only at ran
  obtain ⟨q, targets, ran⟩ := Laws.ok_bind ran
  have queued : q = state ∨ ∃ scope writes writer, (writer.offered = true ∧ writer.transients = []) ∧ q = state.signal (.write scope writes writer) := by
    unfold eventStartTargets at targets
    dsimp only at targets
    split at targets
    · cases targets
    · split at targets
      · cases targets
      · split at targets
        · cases targets; exact .inl rfl
        · cases targets; exact .inr ⟨_, _, _, ⟨rfl, rfl⟩, rfl⟩
  have formedQ : WellFormed ctx.program q := by
    rcases queued with rfl | ⟨_, _, _, _, rfl⟩
    · exact formed
    · exact writes _ _ _
  have openQ : g ∈ itemList q.openItems := by
    rcases queued with rfl | ⟨_, _, _, _, rfl⟩
    · exact openG
    · rw [signal_eq]; exact openG
  refine ⟨q, queued, ?_⟩
  have own : ¬ Terminates ctx g.id.occurrence.element := by
    obtain ⟨occurrence, stands, named, element, -⟩ := formed.owned.itemOccurrences g openG
    rw [← named, formed.owned.occurrenceElements occurrence stands, element]
    obtain ⟨_, is, -⟩ := Option.bind_eq_some_iff.mp parent
    exact unterminated_start (by rw [is]; rfl)
  split at ran
  · unfold standFired at ran
    dsimp only at ran
    split at ran
    · cases ran
    split at ran
    · rename_i interrupts
      rw [ite_eq_left interrupts] at kind
      exact ((interruptInside_fires formedQ openQ kind (clears q formedQ openQ).1 (clears q formedQ openQ).2).writes).stood stand calm ran
    · rename_i interrupts
      rw [ite_eq_right interrupts] at kind
      have after := after_fires formedQ openQ kind
      split at ran
      · rename_i same; rw [same] at after; exact after.writes.stood stand calm ran
      · rename_i same; rw [same] at after; exact (after.cancels (after_reserved same ▸ endable_fired formedQ openQ)).writes.stood stand calm ran
  · rename_i unstood
    replace loaded := loaded (eq_false_of_ne_true unstood)
    split at ran
    · rename_i interrupts
      rw [ite_eq_left interrupts] at kind
      cases ran
      exact ((Fires.withdraws formedQ openQ kind (.inr rfl)).held g.scope).signal _ fun _ => .begins calm nofun (fun id is => by split at is <;> cases is; exact own) ⟨rfl, loaded.imp_right fun both => ⟨both.1, both.2, rfl⟩⟩
    · rename_i interrupts
      rw [ite_eq_right interrupts] at kind
      have after := after_fires formedQ openQ kind
      split at ran
      · cases ran
        cases reserved : (afterFiring q g).2 with
        | none => exact after.signal _ fun _ => .begins calm nofun nofun ⟨rfl, loaded.imp_right fun both => ⟨both.1, both.2, rfl⟩⟩
        | some id => exact (after.cancels (after_reserved (Prod.ext rfl reserved) ▸ endable_fired formedQ openQ)).signal _ fun _ => .begins calm nofun nofun ⟨rfl, loaded.imp_right fun both => ⟨both.1, both.2, rfl⟩⟩
      · cases ran; exact after.signal _ fun _ => .begins calm nofun (fun id is => by rw [after_reserved (Prod.ext rfl is)]; exact own) ⟨rfl, loaded.imp_right fun both => ⟨both.1, both.2, rfl⟩⟩

/-! ### The dispatch -/

theorem Fires.whole {g : OpenItem} {p : State} (fires : Fires ctx g p t) : FiresFrom ctx g p t := ⟨p, .inl rfl, fires⟩

/-- A job's site, a wait's and a timeout's withdraw nothing. -/
def Calm : ItemSite → Prop
  | .wait | .job | .staged | .timeout _ _ | .delivery _ => True
  | .boundary _ | .arm _ | .start => False

theorem withdrawal_calm {g : OpenItem} (calm : Calm g.site) : withdrawal ctx g = none := by
  unfold withdrawal
  split <;> simp_all [Calm]

theorem fireJob_fires {g : OpenItem} {job : JobDetail} {p : State} (formed : WellFormed ctx.program p) (openG : g ∈ itemList p.openItems)
    (kind : withdrawal ctx g = none) (is : g.kind = .job job) (ran : fireJob ctx g job p = .ok t) : Fires ctx g p t := by
  have closed : Fires ctx g p (p.closeItem g.id) := .idle formed openG kind (.inr rfl)
  unfold fireJob at ran
  dsimp only at ran
  have done : Endable ctx (p.closeItem g.id) g.id.occurrence := endable_fired formed openG
  have ended := closed.completes (leave := .flows []) (writes := .values []) (rule := .outward) done
  cases phase : job.phase with
  | after flow =>
    rw [phase] at ran; dsimp only at ran
    split at ran <;> cases ran
    exact closed.completes done
  | before incoming =>
    rw [phase] at ran; dsimp only at ran
    split at ran
    · split at ran <;> cases ran
      · exact ended.signal _ fun _ => .plain trivial
      · exact ended.signal _ fun sorts => .begins (sorts.stood g openG job is (.inl ⟨_, phase⟩)) nofun
    · cases ran
  | finish =>
    rw [phase] at ran; dsimp only at ran
    split at ran <;> cases ran
    exact ended
  | counted => rw [phase] at ran; cases ran; exact ended
  | staged => rw [phase] at ran; cases ran
  | delivery => rw [phase] at ran; cases ran
  | handler =>
    rw [phase] at ran; dsimp only at ran
    split at ran
    · split at ran <;> cases ran
      exact ended.signal _ fun sorts => .begins (sorts.stood g openG job is (.inr phase)) nofun
    · cases ran

theorem fireInstance_fires {g : OpenItem} {p : State} (formed : WellFormed ctx.program p) (openG : g ∈ itemList p.openItems)
    (kind : withdrawal ctx g = none) (calm : ¬ Terminates ctx g.element) (ran : fireInstance g p = .ok t) : Fires ctx g p t := by
  unfold fireInstance at ran
  split at ran <;> cases ran
  rename_i held found
  refine (Fires.idle formed openG kind (.inr rfl)).signal _ fun _ => .begins calm fun id same => ?_
  cases same
  obtain ⟨occurrence, stands, named, element, -⟩ := formed.owned.itemOccurrences g openG
  have key := formed.owned.occurrenceElements occurrence stands
  have same : g.id.occurrence = held.id := (formed.distinct.occurrencesKeyed _ _ (Option.filter_eq_some_iff.mp (by unfold State.occurrence? at found; exact found)).1).symm
  rw [← same, ← named, key, element]; exact calm

theorem fireDelivery_fires {g : OpenItem} {host : OccurrenceId} {p : State} (formed : WellFormed ctx.program p) (openG : g ∈ itemList p.openItems)
    (kind : withdrawal ctx g = none) (ran : fireDelivery g host p = .ok t) : Fires ctx g p t := by
  have closed : Fires ctx g p (p.closeItem g.id) := .idle formed openG kind (.inr rfl)
  unfold fireDelivery at ran
  dsimp only at ran
  split at ran <;> cases ran
  · exact (closed.completes (endable_fired formed openG)).signal _ fun _ => .fires
  · exact closed.completes (endable_fired formed openG)

/-- A scheduled Signal's firing withdraws nothing, though its item's own would: it opens the delivery job alone. -/
theorem scheduleDelivery_inert (key : ItemKey) {g : OpenItem} {host : OccurrenceId} {p : State} (formed : WellFormed ctx.program p) (openG : g ∈ itemList p.openItems)
    (ran : scheduleDelivery g host p = .ok t) : Inert ctx key p t := by
  unfold scheduleDelivery at ran
  repeat' split at ran
  all_goals cases ran
  exact .opens (.of_formed formed) _ (job_plain _) _ (formed.owned.itemScopes g openG) _

theorem scheduleDelivery_sorts {g : OpenItem} {host : OccurrenceId} {p : State} (formed : WellFormed ctx.program p)
    (ran : scheduleDelivery g host p = .ok t) (sorts : Sorts ctx p) : Sorts ctx t := by
  unfold scheduleDelivery at ran
  repeat' split at ran
  all_goals cases ran
  exact sorts.opened formed.issuer _ _ _ _ (.other trivial) fun _ same phase => by cases same; rcases phase with ⟨_, is⟩ | is <;> cases is

/-- What a firing leaves: what `FiresFrom` says, or, for a Signal thrown to be delivered by a job, an inert step. -/
def LeftBy (ctx : Ctx) (g : OpenItem) (fired : Fired) (p t : State) : Prop :=
  FiresFrom ctx g p t ∨ scheduledSignal fired = true ∧ (∀ key, Inert ctx key p t) ∧ (Sorts ctx p → Sorts ctx t)

theorem job_kind {kind : OpenKind} {job : JobDetail} (is : kind.view.job = some job) : kind = .job job := by
  cases kind with
  | job was => rw [job_view] at is; cases is; rfl
  | timer armed => cases open_ : armed.incidentOpen <;> simp [OpenKind.view, open_] at is
  | _ => cases is

/-- A staged instance's element is a loop's. -/
theorem staged_calm {g : OpenItem} {p : State} (formed : WellFormed ctx.program p) (openG : g ∈ itemList p.openItems) (site : g.site = .staged) :
    ¬ Terminates ctx g.element := by
  have fits := (formed.sited g openG).2.2.2
  rw [site] at fits
  obtain ⟨job, kind, phase⟩ := fits
  obtain ⟨_, stands⟩ := Laws.State.job_stands formed openG (job := job) (by rw [kind, job_view])
  rw [phase] at stands
  exact unterminated_staged (Laws.State.stands_staged.mp stands).2.2.1

theorem trigger_left {hooks : SubscriptionsHooks} (stand : Stands hooks ctx) (apart : ∀ id, (ctx.program.element? id).isSome = true → ctx.program.boundary? id = none) {g : OpenItem} {fired : Fired} {p : State}
    (formed : WellFormed ctx.program p) (openG : g ∈ itemList p.openItems)
    (valued : Valued hooks ctx g fired p) (ran : trigger hooks ctx g fired p = .ok t) : LeftBy ctx g fired p t := by
  have writes : ∀ scope values writer, WellFormed ctx.program (p.signal (.write scope values writer)) := fun scope values writer =>
    Proofs.Step.queueWrite_wellFormed formed scope values writer
  unfold trigger at ran
  split at ran
  · cases ran
  dsimp only at ran
  split at ran
  · rename_i site
    repeat' split at ran
    all_goals first | cases ran; done | skip
    exact .inl (fireJob_fires formed openG (withdrawal_calm (by rw [site]; trivial)) (job_kind (by assumption)) ran).whole
  · rename_i site
    repeat' split at ran
    all_goals first | cases ran; done | skip
    exact .inl (fireInstance_fires formed openG (withdrawal_calm (by rw [site]; trivial)) (staged_calm formed openG site) ran).whole
  · rename_i host site
    split at ran
    · rename_i found
      exact .inl (fireBoundary_fires stand apart formed writes openG site found ran)
    · cases ran
  · rename_i gateway site
    split at ran
    · split at ran
      · exact .inr ⟨‹_›, fun key => scheduleDelivery_inert key formed openG ran, scheduleDelivery_sorts formed ran⟩
      · exact .inl (fireCatch_fires formed writes openG (by unfold withdrawal; simp only [site]; rfl) ran)
    · cases ran
  · rename_i site
    split at ran
    · split at ran
      · exact .inr ⟨‹_›, fun key => scheduleDelivery_inert key formed openG ran, scheduleDelivery_sorts formed ran⟩
      · exact .inl (fireCatch_fires formed writes openG (withdrawal_calm (by rw [site]; trivial)) ran)
    · cases ran
  · rename_i site
    split at ran
    · rename_i found
      exact .inl (fireEventStart_fires stand formed writes openG site found
        (fun q formedQ openQ => (Laws.Scopes.interruptInside_keeps Proofs.Step.scopesOps formedQ (formedQ.owned.itemScopes g openQ))) valued ran)
    · cases ran
  · cases ran
  · rename_i site
    repeat' split at ran
    all_goals first | cases ran; done | skip
    exact .inl (fireDelivery_fires formed openG (withdrawal_calm (by rw [site]; trivial)) ran).whole

/-- **A firing of `Hooks.trigger` settles.** From a state whose every condition is accurate or doomed, the firing of `g`, popped or
an input's own, leaves every condition accurate or doomed by a firing still queued. -/
theorem trigger_settles {hooks : SubscriptionsHooks} (stand : Stands hooks ctx) (apart : ∀ id, (ctx.program.element? id).isSome = true → ctx.program.boundary? id = none) {g : OpenItem} {fired : Fired} {p : State}
    (formed : WellFormed ctx.program s) (hosts : Hosts ctx s)
    (held : SettledBut ctx s g fired)
    (openG : g ∈ itemList s.openItems) (whole : p.openItems = s.openItems)
    (scopes : p.scopeMap = s.scopeMap) (owners : p.owners = s.owners) (variables : p.variables = s.variables)
    (clock : p.logicalTimeMs = s.logicalTimeMs) (popped : ∀ signal ∈ allSignals s, signal = .fire g.id fired ∨ signal ∈ allSignals p)
    (formedP : WellFormed ctx.program p) (valued : Valued hooks ctx g fired p) (ran : trigger hooks ctx g fired p = .ok t) :
    Settled ctx t := by
  have openP : g ∈ itemList p.openItems := whole ▸ openG
  rcases trigger_left stand apart formedP openP valued ran with ⟨q, queued, ⟨w, u, closed, withdrew, inert⟩, -⟩ | ⟨scheduled, inertAt, -⟩
  · rcases queued with rfl | ⟨scope, writes, writer, -, rfl⟩
    · exact fired_settles formed hosts held openG whole scopes owners variables clock popped formedP closed withdrew inert
    · refine fired_settles formed hosts held openG (p := p.signal (.write scope writes writer)) (by rw [signal_eq]; exact whole)
        (by rw [signal_eq]; exact scopes) (by rw [signal_eq]; exact owners) (by rw [signal_eq]; exact variables) (by rw [signal_eq]; exact clock)
        (fun signal inside => (popped signal inside).imp_right fun other => by rw [signal_eq, allSignals_append]; exact List.mem_append_left _ other)
        (Proofs.Step.queueWrite_wellFormed formedP scope writes writer) closed withdrew inert
  · intro item inside trigger condition
    rcases (inertAt g.id).adds item inside with inP | plain
    · rcases held item (whole ▸ inP) trigger condition with accurate | (⟨key, write, may, queued, f, withdraw, stored, withdraws, struck⟩ | waits) | ⟨⟨_, rfl⟩, -⟩
      · exact .inl ((inertAt g.id).reads item inside trigger inP (accurate.reads scopes variables owners clock))
      · by_cases conditional : item.kind.view.conditional = none
        · exact .inl (.inl conditional)
        have openF : f ∈ itemList p.openItems := whole ▸ mem_itemList.mpr ⟨_, stored⟩
        have named := formed.distinct.items _ _ stored
        let away : ItemKey := { f.id with role := if f.id.role = .subscription then .wait else .subscription }
        have other : f.id ≠ away := fun same => by
          have := congrArg ItemKey.role same
          dsimp only [away] at this
          split at this <;> simp_all
        have still : Signal.fire key (.condition write) ∈ allSignals p := (popped _ queued).resolve_left fun same => by
          cases (Signal.fire.inj same).2; cases scheduled
        exact .inr (.inl ⟨key, write, may, (inertAt away).queued _ still, f, withdraw, named ▸ (inertAt away).keeps f openF other, withdraws,
          (inertAt away).region f openF other withdraw withdraws item inside inP conditional (struck.congr scopes owners rfl rfl rfl)⟩)
      · by_cases conditional : item.kind.view.conditional = none
        · exact .inl (.inl conditional)
        exact .inr (.inr (waits.congr rfl rfl (fun root => (inertAt g.id).called item inside inP conditional (by rw [calledRoot_same scopes]; exact root))
          fun _ queued => (inertAt g.id).queued _ ((popped _ queued).resolve_left nofun)))
      · cases scheduled
    · exact .inl (.inl plain)

/-- The registered hook that stands a job opens one, and nothing else (`Feature.Flow.standBefore`). -/
theorem stands_flow {hooks : SubscriptionsHooks} (flow : hooks.standBefore = Feature.Flow.standBefore) : Stands hooks ctx := by
  intro element scope a b ran
  rw [flow] at ran
  unfold Feature.Flow.standBefore Feature.Flow.openJob at ran
  split at ran
  · obtain ⟨_, _, ran⟩ := Laws.ok_bind ran
    first
      | (split at ran
         · cases ran
         · obtain ⟨_, _, ran⟩ := Laws.ok_bind ran
           cases ran
           exact ⟨_, _, rfl⟩)
      | (cases ran; exact ⟨_, _, rfl⟩)
  · cases ran

/-! ### The whole unit: `Step.fireItem` -/

theorem Settled.upkept {awaits : OpenItem → Prop} (settled : Settled ctx s) (bound : s.draft.offered ≤ s.writes.length) (sorts : Sorts ctx s) :
    Upkept ctx awaits (Excused ctx) s :=
  ⟨bound, fun item inside trigger condition => (settled item inside trigger condition).imp_right fun doom => .inr (.inr doom), sorts⟩

/-- A change of nothing a condition, an offer or a firing reads keeps the lane's invariant. -/
theorem Upkept.same {awaits : OpenItem → Prop} (kept : Upkept ctx awaits (Excused ctx) s) (same : Rekinds s t)
    (items : t.openItems = s.openItems) : Upkept ctx awaits (Excused ctx) t := by
  refine ⟨by rw [same.writes, same.offered]; exact kept.1, fun item inside trigger condition => ?_, kept.sorts.queues same.queues⟩
  rcases kept.2 item (items ▸ inside) trigger condition with accurate | ⟨write, waits, to⟩ | awaited | doom
  · exact .inl (accurate.reads same.scopes same.variables same.owners same.clock)
  · exact .inr (.inl ⟨write, by rw [same.writes, same.offered]; exact waits, to.1, same.offers write item.kind to.2⟩)
  · exact .inr (.inr (.inl awaited))
  · exact .inr (.inr (.inr (doom.moved same item.kind)))

theorem Upkept.requeued {awaits : OpenItem → Prop} (kept : Upkept ctx awaits (Excused ctx) s) (same : Requeues s t)
    (items : t.openItems = s.openItems) (sorts : Sorts ctx s → Sorts ctx t) : Upkept ctx awaits (Excused ctx) t := by
  refine ⟨by rw [same.writes, same.offered]; exact kept.1, fun item inside trigger condition => ?_, sorts kept.sorts⟩
  rcases kept.2 item (items ▸ inside) trigger condition with accurate | ⟨write, waits, to⟩ | awaited | doom
  · exact .inl (accurate.reads same.scopes same.variables same.owners same.clock)
  · exact .inr (.inl ⟨write, by rw [same.writes, same.offered]; exact waits, to.1, same.offers write item.kind to.2⟩)
  · exact .inr (.inr (.inl awaited))
  · exact .inr (.inr (.inr (doom.moved same item.kind)))

theorem Upkept.signal {awaits : OpenItem → Prop} (kept : Upkept ctx awaits (Excused ctx) s) {signal : Signal} (fits : Fits ctx s signal) :
    Upkept ctx awaits (Excused ctx) (s.signal signal) :=
  kept.requeued (signal_requeues s signal) (by rw [signal_eq]) (·.signal fits)

/-- A write whose writer marks nothing transient journals its fact, then sets its variable. -/
theorem write_records {writer : Writer} {scope : ScopeOccurrenceId} {binding : String × Value}
    (wrote : Feature.Data.write ctx writer scope s binding = .ok t) (none_ : writer.transients = []) :
    ∃ target noted, (∃ facts, noted = s.recordWrites facts) ∧ t = noted.setVariableAs writer.offered target binding.1 binding.2 := by
  obtain ⟨target, -, same⟩ := Laws.Data.write_ok wrote
  rw [none_] at same
  exact ⟨target, s.recordWrite target binding.1 (some binding.2) writer.source, ⟨_, rfl⟩, same⟩

/-- **`Hooks.writeOutputs` of Data in the lane**: whatever it writes and offers, it owes every condition that reads it. -/
theorem writeOutputs_upkept (plain : NamesDecide ctx) {awaits : OpenItem → Prop} {scope : ScopeOccurrenceId} {writes : List (String × Value)}
    {writer : Writer} (offered : writer.offered = true ∧ writer.transients = []) (stands : writer.rule = .own → ∃ entry ∈ s.scopes, entry.id = scope)
    (formed : WellFormed ctx.program s) (kept : Upkept ctx awaits (Excused ctx) s)
    (ran : Feature.Data.writeOutputs ctx scope writes writer s = .ok t) : Upkept ctx awaits (Excused ctx) t := by
  have ops := Proofs.Step.dataOps Proofs.State.operations Proofs.State.stateFacts ctx.program
  induction writes generalizing s with
  | nil => unfold Feature.Data.writeOutputs at ran; cases ran; exact kept
  | cons binding rest next =>
    unfold Feature.Data.writeOutputs at ran
    rw [List.foldlM_cons] at ran
    obtain ⟨mid, wrote, ran⟩ := Laws.ok_bind ran
    have single : Feature.Data.writeOutputs ctx scope [binding] writer s = .ok mid := by
      unfold Feature.Data.writeOutputs
      rw [List.foldlM_cons, wrote]; rfl
    obtain ⟨formedM, scopes, -, -⟩ := Laws.Data.writeOutputs_keeps ops formed stands single
    refine next (fun own => scopes ▸ stands own) formedM ?_ ran
    obtain ⟨target, noted, note, rfl⟩ := write_records wrote offered.2
    have first : WellFormed ctx.program noted ∧ Upkept ctx awaits (Excused ctx) noted := by
      obtain ⟨facts, rfl⟩ := note
      refine ⟨recordWrites_wellFormed formed facts, kept.same ?_ (by rw [recordWrites_eq])⟩
      rw [recordWrites_eq]
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl s).items⟩, .same rfl rfl rfl rfl⟩
    rw [offered.1, show noted.setVariableAs true target binding.1 binding.2 = noted.setVariable target binding.1 binding.2 from rfl]
    refine first.2.wrote first.1 plain (setVariable_wrote noted target binding.1 binding.2) (setVariable_alone noted target binding.1 binding.2) (by rw [setVariable_eq]) (by rw [setVariable_eq])
      (fun item doom => ?_) (by rw [setVariable_eq]; exact .same rfl rfl rfl rfl)
    rw [setVariable_eq]
    rcases doom with ⟨key, write, may, queued, f, withdraw, stored, withdraws, taken⟩ | waits
    · exact .inl ⟨key, write, may, queued, f, withdraw, stored, withdraws, taken.congr rfl rfl rfl rfl rfl⟩
    · exact .inr (waits.congr rfl rfl (fun root => by rw [calledRoot_same rfl]; exact root) fun _ => id)

/-- An Activity's own item withdraws nothing when it fires: it stands at no boundary, arm or start. -/
theorem withdrawal_activity {g : OpenItem} (formed : WellFormed ctx.program s) (openG : g ∈ itemList s.openItems)
    (apart : ∀ id, (ctx.program.element? id).isSome = true → ctx.program.boundary? id = none) {found : Header × ActivityPayload}
    (activity : (ctx.program.element? g.element).bind (·.activity?) = some found) : withdrawal ctx g = none := by
  obtain ⟨element, is, payload⟩ := Option.bind_eq_some_iff.mp activity
  have fits := (formed.sited g openG).2.2.2
  cases site : g.site with
  | boundary host => unfold withdrawal; simp only [site, apart g.element (by rw [is]; rfl)]
  | arm gateway =>
    rw [site] at fits
    obtain ⟨-, declares, -⟩ := fits
    unfold Declares at declares
    dsimp only at declares
    rw [is, Option.bind_some] at declares
    cases element <;> simp [Element.activity?, Element.event?] at payload declares
  | start =>
    unfold withdrawal
    simp only [site, is, Option.bind_some]
    cases element <;> simp [Element.activity?, Element.start?] at payload ⊢
  | wait | job | staged | timeout _ _ | delivery _ => exact withdrawal_calm (by rw [site]; trivial)

theorem fireTimeout_fires {g : OpenItem} {timer : TimerDetail} {at_ : Nat} {p : State} (formed : WellFormed ctx.program p)
    (openG : g ∈ itemList p.openItems) (kind : withdrawal ctx g = none) (timed : g.kind.view.timer.isSome = true) (ran : Feature.Work.fireTimeout g timer at_ p = .ok t) :
    Fires ctx g p t := by
  have closed : Fires ctx g p (p.closeItem g.id) := .idle formed openG kind (.inr rfl)
  unfold Feature.Work.fireTimeout at ran
  dsimp only at ran
  repeat' split at ran
  all_goals cases ran
  · exact closed.completes (endable_fired formed openG)
  · have plain : ∀ next : TimerDetail, (OpenKind.timer next).view.conditional = none := fun next => by unfold OpenKind.view; dsimp only; split <;> rfl
    exact (closed.opens (plain _) _ _ (closed.room formed openG (timed_plain timed) (plain _)) _ fun _ same => by cases same).completes (endable_fired formed openG)

/-- Output writes take nothing off a queue and open nothing. -/
theorem writeOutputs_shrinks {scope : ScopeOccurrenceId} {writes : List (String × Value)} {writer : Writer}
    (ran : Feature.Data.writeOutputs ctx scope writes writer s = .ok t) (none_ : writer.transients = [] := by rfl) : Shrinks s t := by
  revert ran
  unfold Feature.Data.writeOutputs
  induction writes generalizing s with
  | nil => intro ran; cases ran; exact .refl _
  | cons binding rest next =>
    intro ran
    rw [List.foldlM_cons] at ran
    obtain ⟨mid, wrote, ran⟩ := Laws.ok_bind ran
    refine Shrinks.trans ?_ (next ran)
    obtain ⟨target, _, ⟨facts, rfl⟩, rfl⟩ := write_records wrote none_
    rw [recordWrites_eq]
    rcases Laws.State.setVariableAs_cases { s with draft := { s.draft with writes := s.draft.writes ++ facts } } writer.offered target binding.1 binding.2 with set | set <;> rw [set]
    · rw [setVariable_eq]; exact ⟨fun _ => id, fun _ => id, rfl, fun _ => id, .of rfl, rfl⟩
    · rw [Laws.State.setUnoffered_eq]; exact ⟨fun _ => id, fun _ => id, rfl, fun _ => id, .of rfl, rfl⟩

/-- **An Activity's own firing in the lane** (`Hooks.triggerActivity`): a timeout's leaves every condition as `Fires` says, a
Message's queues its receiver's local values or, for a loop's instance, writes and owes them. -/
theorem triggerActivity_upkept (plain : NamesDecide ctx) {hooks : Feature.Work.WorkHooks} {header : Header} {payload : ActivityPayload}
    {g : OpenItem} {fired : Fired} (formed : WellFormed ctx.program s) (hosts : Hosts ctx s) (settled : Settled ctx s) (sorts : Sorts ctx s)
    (bound : s.draft.offered ≤ s.writes.length) (openG : g ∈ itemList s.openItems) (kind : withdrawal ctx g = none)
    (ran : Feature.Work.triggerActivity hooks Feature.Data.writeOutputs ctx header payload g fired s = .ok t) :
    Upkept ctx (fun _ => False) (Excused ctx) t := by
  unfold Feature.Work.triggerActivity at ran
  split at ran
  · split at ran
    · obtain ⟨⟨w, u, closed, withdrew, inert⟩, -, -, sorted, -⟩ := fireTimeout_fires formed openG kind (by simp [*]) ran
      refine Settled.upkept (fired_settles (fired := .condition none) formed hosts (settled.but _ _) openG rfl rfl rfl rfl rfl (fun _ inside => .inr inside) formed closed withdrew inert) ?_ (sorted sorts)
      have log : Logged s u := by
        rw [kind] at withdrew
        rw [withdrew]
        rcases closed with rfl | rfl
        · exact ⟨rfl, rfl⟩
        · exact (Cut.close s g.id).log
      rw [(log.trans inert.log).1, (log.trans inert.log).2]; exact bound
    · cases ran
  · cases ran
  · cases ran
  have kept : Upkept ctx (fun _ => False) (Excused ctx) s := settled.upkept bound sorts
  have may : Endable ctx s g.id.occurrence := (endable_fired formed openG).reopened formed openG kind
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals cases ran
  all_goals
    have locals := ‹Feature.Work.deliveryLocals _ _ _ _ _ = .ok _›
    unfold Feature.Work.deliveryLocals at locals
    split at locals
    · rcases targets_queue locals with rfl | ⟨_, _, _, offered, rfl⟩
      · exact kept.signal (.complete may)
      · exact (kept.signal (.write offered)).signal (.complete (by rw [signal_eq]; exact may))
    · obtain ⟨frame, found, locals⟩ := Laws.ok_bind locals
      exact (writeOutputs_upkept plain ⟨rfl, rfl⟩ (fun _ => Laws.Hooks.deliveryFrame_stands found) formed kept locals).signal
        (.complete ((writeOutputs_shrinks locals).ends may))

/-- No firing logs a write: what it writes, it queues. -/
theorem LeftBy.log {g : OpenItem} {fired : Fired} {p : State} (formed : WellFormed ctx.program p) (openG : g ∈ itemList p.openItems)
    (left : LeftBy ctx g fired p t) : Logged p t := by
  rcases left with ⟨q, queued, ⟨w, u, closed, withdrew, inert⟩, -⟩ | ⟨-, inert, -⟩
  · have first : Logged p q ∧ WellFormed ctx.program q ∧ g ∈ itemList q.openItems := by
      rcases queued with rfl | ⟨scope, writes, writer, -, rfl⟩
      · exact ⟨⟨rfl, rfl⟩, formed, openG⟩
      · exact ⟨by rw [signal_eq]; exact ⟨rfl, rfl⟩, Proofs.Step.queueWrite_wellFormed formed scope writes writer, by rw [signal_eq]; exact openG⟩
    obtain ⟨logs, formedQ, openQ⟩ := first
    have both : WellFormed ctx.program w ∧ Logged q w := by
      rcases closed with rfl | rfl
      · exact ⟨formedQ, rfl, rfl⟩
      · exact ⟨(closeItem_fired formedQ openQ).1, (Cut.close q g.id).log⟩
    have cut : Logged w u := by
      rw [withdrew]
      split
      · exact (Cut.withdraw both.1 _).log
      · exact ⟨rfl, rfl⟩
    exact ((logs.trans both.2).trans cut).trans inert.log
  · exact (inert g.id).log

theorem LeftBy.sorts {g : OpenItem} {fired : Fired} {p : State} (left : LeftBy ctx g fired p t) (sorts : Sorts ctx p) : Sorts ctx t := by
  rcases left with ⟨q, queued, fires⟩ | ⟨-, -, sorted⟩
  · refine fires.sorts ?_
    rcases queued with rfl | ⟨scope, writes, writer, offered, rfl⟩
    · exact sorts
    · exact sorts.signal (.write offered)
  · exact sorted sorts

/-- **A firing unit keeps the lane's invariant**, whichever hook `Step.fireItem` hands it to: from a state whose every condition is
accurate or doomed, popped of the firing of `g` or an input's own, every condition is accurate, owed a write this unit logged, or
doomed by a firing still queued. -/
theorem fireItem_upkept (plain : NamesDecide ctx) {hooks : Hooks} {subscriptions : SubscriptionsHooks} {work : Feature.Work.WorkHooks}
    (triggers : hooks.trigger = trigger subscriptions) (flow : subscriptions.standBefore = Feature.Flow.standBefore)
    (activities : hooks.triggerActivity = Feature.Work.triggerActivity work Feature.Data.writeOutputs)
    (apart : ∀ id, (ctx.program.element? id).isSome = true → ctx.program.boundary? id = none) {g : OpenItem} {fired : Fired} {p : State}
    (formed : WellFormed ctx.program s) (hosts : Hosts ctx s) (settled : SettledBut ctx s g fired) (bound : s.draft.offered ≤ s.writes.length)
    (openG : g ∈ itemList s.openItems) (sorts : Sorts ctx p)
    (popped : p = s ∨ (∃ write, fired = .condition write ∨ ∃ firing, fired = .signal firing) ∧ Requeues p s ∧ p.openItems = s.openItems ∧
      WellFormed ctx.program p ∧ ∀ signal ∈ allSignals s, signal = .fire g.id fired ∨ signal ∈ allSignals p)
    (valued : Valued subscriptions ctx g fired p) (ran : Step.fireItem hooks ctx g fired p = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  have reading : Logged s p ∧ p.openItems = s.openItems ∧ p.scopeMap = s.scopeMap ∧ p.owners = s.owners ∧ p.variables = s.variables ∧
      p.logicalTimeMs = s.logicalTimeMs ∧ WellFormed ctx.program p ∧ ∀ signal ∈ allSignals s, signal = .fire g.id fired ∨ signal ∈ allSignals p := by
    rcases popped with rfl | ⟨-, same, items, formedP, queued⟩
    · exact ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, formed, fun _ inside => .inr inside⟩
    · exact ⟨⟨same.writes.symm, same.offered.symm⟩, items, same.scopes.symm, same.owners.symm, same.variables.symm, same.clock.symm, formedP, queued⟩
  obtain ⟨log, items, scopes, owners, variables, clock, formedP, queued⟩ := reading
  rcases Laws.Step.fireItem_ok ran with ⟨header, payload, activity, ran⟩ | ran
  · rw [activities] at ran
    rcases popped with rfl | ⟨⟨write, given⟩, -⟩
    · refine triggerActivity_upkept plain formed hosts (fun item inside trigger condition => (settled item inside trigger condition).imp_right fun excused =>
        excused.resolve_right fun ⟨⟨write, same⟩, _⟩ => ?_) sorts bound openG (withdrawal_activity formed openG apart activity) ran
      subst same; unfold Feature.Work.triggerActivity at ran; cases ran
    · rcases given with rfl | ⟨firing, rfl⟩ <;> · unfold Feature.Work.triggerActivity at ran; cases ran
  · rw [triggers] at ran
    have openP : g ∈ itemList p.openItems := items ▸ openG
    refine Settled.upkept (trigger_settles (stands_flow flow) apart formed hosts settled openG items scopes owners variables clock queued formedP valued ran) ?_
      ((trigger_left (stands_flow flow) apart formedP openP valued ran).sorts sorts)
    have whole := log.trans ((trigger_left (stands_flow flow) apart formedP openP valued ran).log formedP openP)
    rw [whole.1, whole.2]; exact bound

/-! ## The commit: a renaming moves what a condition reads and changes none of it -/

/-- `t` is `s` with its scope occurrences under the keys `f` gives them and its occurrences under those `h` gives them. -/
structure Moves (f : ScopeOccurrenceId → ScopeOccurrenceId) (h : OccurrenceId → OccurrenceId) (s t : State) : Prop where
  onto : ∀ old ∈ s.scopes, ∃ new ∈ t.scopes, new.id = f old.id ∧ new.element = old.element ∧ new.occurrence = old.occurrence.map h ∧
    new.calledInstance.isSome = old.calledInstance.isSome
  from_ : ∀ new ∈ t.scopes, ∃ old ∈ s.scopes, new.id = f old.id ∧ new.element = old.element ∧ new.occurrence = old.occurrence.map h ∧
    new.calledInstance.isSome = old.calledInstance.isSome
  length : ∀ x ∈ scopeIds s, (f x).segments.length = x.segments.length
  parent : ∀ x ∈ scopeIds s, (f x).parent? = x.parent?.map f
  up : ∀ x ∈ scopeIds s, ∀ parent, x.parent? = some parent → parent ∈ scopeIds s
  variables : ∀ x ∈ scopeIds s, t.variables[f x]? = s.variables[x]?
  clock : t.logicalTimeMs = s.logicalTimeMs

variable {f : ScopeOccurrenceId → ScopeOccurrenceId} {h : OccurrenceId → OccurrenceId}

/-- **What a scope occurrence shows, it shows under its new key.** -/
theorem Moves.visible (moves : Moves f h s t) (keyedS : ScopesKeyed s.scopeMap) (keyedT : ScopesKeyed t.scopeMap) (reading : Program)
    {scope : ScopeOccurrenceId} (stands : scope ∈ scopeIds s) : t.visible reading (f scope) = s.visible reading scope := by
  obtain ⟨later, laterStart, laterZero, laterNone, laterStep⟩ := visible_go t reading
  obtain ⟨earlier, earlierStart, earlierZero, earlierNone, earlierStep⟩ := visible_go s reading
  have go : ∀ fuel current, current ∈ scopeIds s → later fuel (some (f current)) = earlier fuel (some current) := by
    intro fuel
    induction fuel with
    | zero => intro _ _; rw [laterZero, earlierZero]
    | succ fuel ih =>
      intro current stands
      obtain ⟨old, member, rfl⟩ := List.mem_map.mp stands
      obtain ⟨new, inside, id, element, -, called⟩ := moves.onto old member
      have atS : s.scopeOf? old.id = some old := find?_record keyedS member
      have atT : t.scopeOf? (f old.id) = some new := id ▸ find?_record keyedT inside
      have shows : t.shows reading (f old.id) = s.shows reading old.id := by
        funext name; simp only [shows_eq, atS, atT, Option.bind_some, element]
      rw [laterStep, earlierStep]
      simp only [ownVariables_eq, Std.ExtTreeMap.getD_eq_getD_getElem?, calledRoot_eq, shows, moves.variables _ stands, atS, atT, Option.bind_some, called,
        ScopeOccurrence.parent_eq, id, moves.parent _ stands]
      cases link : old.id.parent? with
      | none => cases fuel <;> simp [laterZero, earlierZero, laterNone, earlierNone]
      | some parent => rw [Option.map_some, ih parent (moves.up _ stands parent link)]
  rw [laterStart, earlierStart, moves.length _ stands]
  exact go _ _ stands

/-- **An item's home moves with it**, where its occurrence owns one scope occurrence at most besides a called root. -/
theorem Moves.home (moves : Moves f h s t) (ownersS : OwnersIndexedBy s.owners s.scopeMap) (ownersT : OwnersIndexedBy t.owners t.scopeMap)
    {item after : OpenItem} (owner : homeOwner after = h (homeOwner item)) (scope : after.scope = f item.scope)
    (apart : ∀ entry ∈ s.scopes, ∀ o, entry.occurrence = some o → h o = h (homeOwner item) → o = homeOwner item)
    (once : ∀ a ∈ s.scopes, ∀ b ∈ s.scopes, a.occurrence = some (homeOwner item) → b.occurrence = some (homeOwner item) →
      a.calledInstance = none → b.calledInstance = none → a.id = b.id) : homeScope t after = f (homeScope s item) := by
  unfold homeScope State.ownScope State.localScope?
  rw [owner, scope, ownedBy_eq ownersT, ownedBy_eq ownersS]
  have back : ∀ new ∈ t.scopes, new.occurrence = some (h (homeOwner item)) → new.calledInstance.isNone = true →
      ∃ old ∈ s.scopes, new.id = f old.id ∧ old.occurrence = some (homeOwner item) ∧ old.calledInstance = none := fun new inside owns free => by
    obtain ⟨old, member, id, -, occurrence, called⟩ := moves.from_ new inside
    rw [occurrence] at owns
    obtain ⟨o, is, same⟩ := Option.map_eq_some_iff.mp owns
    refine ⟨old, member, id, by rw [is, apart old member o is same], ?_⟩
    cases plain : old.calledInstance with
    | none => rfl
    | some _ => rw [plain] at called; cases found : new.calledInstance <;> simp [found] at called free
  cases found : (s.scopes.filter (·.occurrence == some (homeOwner item))).find? (·.calledInstance.isNone) with
  | none =>
    have none_ : (t.scopes.filter (·.occurrence == some (h (homeOwner item)))).find? (·.calledInstance.isNone) = none :=
      List.find?_eq_none.mpr fun new inside free => by
        obtain ⟨inside, owns⟩ := List.mem_filter.mp inside
        obtain ⟨old, member, -, owned, plain⟩ := back new inside (beq_iff_eq.mp owns) free
        exact List.find?_eq_none.mp found old (List.mem_filter.mpr ⟨member, beq_iff_eq.mpr owned⟩) (by rw [plain]; rfl)
    rw [none_]; rfl
  | some old =>
    obtain ⟨member, owns⟩ := List.mem_filter.mp (List.mem_of_find?_eq_some found)
    have plain : old.calledInstance = none := by
      have := List.find?_some found
      simpa using this
    obtain ⟨new, inside, -, -, occurrence, called⟩ := moves.onto old member
    cases found' : (t.scopes.filter (·.occurrence == some (h (homeOwner item)))).find? (·.calledInstance.isNone) with
    | none =>
      refine absurd ?_ (List.find?_eq_none.mp found' new (List.mem_filter.mpr ⟨inside, beq_iff_eq.mpr (by rw [occurrence, beq_iff_eq.mp owns]; rfl)⟩))
      rw [plain] at called
      cases free : new.calledInstance <;> simp [free] at called ⊢
    | some other =>
      obtain ⟨inside', owns'⟩ := List.mem_filter.mp (List.mem_of_find?_eq_some found')
      obtain ⟨old', member', id, owned, plain'⟩ := back other inside' (beq_iff_eq.mp owns') (by have := List.find?_some found'; simpa using this)
      show other.id = f old.id
      rw [id, once old' member' old member owned (beq_iff_eq.mp owns) plain' plain]

/-- Folding insertions under renamed keys keeps every key it met. -/
theorem insertAll_mem {β : Type} (f : ScopeOccurrenceId → ScopeOccurrenceId) {y : ScopeOccurrenceId} :
    ∀ (entries : List (ScopeOccurrenceId × β)) (acc : TreeMap ScopeOccurrenceId β compare), y ∈ acc ∨ (∃ entry ∈ entries, f entry.1 = y) →
      y ∈ entries.foldl (fun renamed entry => renamed.insert (f entry.1) entry.2) acc
  | [], _, .inl here => here
  | [], _, .inr ⟨_, none_, _⟩ => by cases none_
  | entry :: entries, acc, start => by
    refine insertAll_mem f entries _ ?_
    rcases start with here | ⟨other, member, same⟩
    · exact .inl (Std.ExtTreeMap.mem_insert.mpr (.inr here))
    · rcases List.mem_cons.mp member with rfl | later
      · exact .inl (Std.ExtTreeMap.mem_insert.mpr (.inl (Std.LawfulEqCmp.compare_eq_iff_eq.mpr same)))
      · exact .inr ⟨other, later, same⟩

section Commits
open Kernel.Laws.Step Kernel.Step
variable {schedule : BranchSchedule} {start : State} {log : RunLog}

/-- Every variable set stands after a commit under its key renamed. -/
theorem compact_variables_at (ran : compactSpec schedule start log s = .ok t) (housed : ∀ x ∈ s.variables, x ∈ scopeIds s)
    (apart : ∀ x ∈ scopeIds s, ∀ y ∈ scopeIds s, renameScope (commitRenaming schedule start log s) x =
      renameScope (commitRenaming schedule start log s) y → x = y) {x : ScopeOccurrenceId} (stands : x ∈ scopeIds s) :
    t.variables[renameScope (commitRenaming schedule start log s) x]? = s.variables[x]? := by
  have back : ∀ {entries}, t.variables[renameScope (commitRenaming schedule start log s) x]? = some entries → s.variables[x]? = some entries :=
    fun {entries} found => by
      obtain ⟨other, same, was⟩ := compact_variables ran found
      rw [← apart _ (housed other (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by simp [was]))) _ stands same]; exact was
  cases found : t.variables[renameScope (commitRenaming schedule start log s) x]? with
  | some entries => exact (back found).symm
  | none =>
    cases was : s.variables[x]? with
    | none => rfl
    | some entries =>
      exfalso
      rcases compact_cases ran with ⟨empty, rfl⟩ | ⟨_, rfl⟩
      · rw [renameScope_id (commitRenaming_empty (schedule := schedule) (start := start) (log := log) empty), was] at found; cases found
      have frame := advance_frame (commitRenaming schedule start log s) (assign schedule start log s).2
        (renameState (commitRenaming schedule start log s) (commitPositioning schedule start log s) (commitRekey schedule start log s) s)
      unfold compacted at found
      rw [frame] at found
      dsimp only at found
      rw [renameState_variables, Std.ExtTreeMap.foldl_eq_foldl_toList] at found
      have there := insertAll_mem (renameScope (commitRenaming schedule start log s)) s.variables.toList ∅
        (.inr ⟨(x, entries), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr was, rfl⟩)
      rw [Std.ExtTreeMap.mem_iff_isSome_getElem?, found] at there
      cases there

theorem compact_clock (ran : compactSpec schedule start log s = .ok t) : t.logicalTimeMs = s.logicalTimeMs := by
  rcases compact_cases ran with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · rfl
  have frame := advance_frame (commitRenaming schedule start log s) (assign schedule start log s).2
    (renameState (commitRenaming schedule start log s) (commitPositioning schedule start log s) (commitRekey schedule start log s) s)
  unfold compacted
  rw [frame, renameState_eq]

/-- **A commit moves the tree of scope occurrences.** -/
theorem compact_moves (ran : compactSpec schedule start log s = .ok t) (counted : CountersFrom start s) (issued : IssuedBelow s)
    (owned : Owned s) (rooted : Rooted s) (distinct : (scopeIds s).Nodup) :
    Moves (renameScope (commitRenaming schedule start log s)) (renameId (commitRenaming schedule start log s)) s t := by
  have fixes : Fixes (commitRenaming schedule start log s) := fun n => commitRenaming_committed start log s n
  have apart := standing_apart (schedule := schedule) (log := log) counted rooted issued
  have layered : ∀ x ∈ scopeIds s, Layered x.segments := fun x stands => by
    obtain ⟨entry, member, rfl⟩ := List.mem_map.mp stands
    exact Laws.Step.ScopeIssued.layered (issued.scopes entry member)
  refine ⟨fun old member => ⟨_, compact_scopeRecord_mem ran distinct apart member, rfl, rfl, rfl, Option.isSome_map⟩, fun new member => ?_,
    fun x stands => ?_, fun x stands => renamed_parent fixes (layered x stands), fun x stands parent link => ?_,
    fun x stands => compact_variables_at ran owned.variableScopes apart stands, compact_clock ran⟩
  · obtain ⟨old, inside, same⟩ := compact_scope_of ran member
    exact ⟨old, inside, same.id, same.element, same.occurrence, by rw [same.calledInstance]; exact Option.isSome_map⟩
  · rw [renameScope_eq fixes (layered x stands), ScopeOccurrenceId.ofSegments_segments, List.length_map]
  · obtain ⟨entry, member, rfl⟩ := List.mem_map.mp stands
    exact parent_standing rooted member (by rw [ScopeOccurrence.parent_eq]; exact link)

/-- A closure that has settled queues nothing, so what a commit finds is accurate. -/
theorem Settled.quiet (settled : Settled ctx s) (quiet : allSignals s = []) :
    ∀ item ∈ itemList s.openItems, ∀ trigger, itemCondition? ctx item = some trigger → Accurate ctx s item trigger :=
  fun item inside trigger condition => (settled item inside trigger condition).resolve_right (Excused.quiet quiet)

/-- **A commit keeps every condition accurate.** `once` is what `EntersOnce` says of every reached state; no variable is transient,
which admission refuses, so the commit drops none. -/
theorem commit_accurate {after : State} (formed : WellFormed ctx.program s) (counted : CountersFrom start s)
    (batches : s.batchSignals = [] ∧ s.batchTokens = [] ∧ s.batchIntents = []) (durable : s.transients = [])
    (once : ∀ a ∈ s.scopes, ∀ b ∈ s.scopes, ∀ o, a.occurrence = some o → b.occurrence = some o → a.calledInstance = none →
      b.calledInstance = none → a.id = b.id)
    (accurate : ∀ item ∈ itemList s.openItems, ∀ trigger, itemCondition? ctx item = some trigger → Accurate ctx s item trigger)
    (made : orderJournal schedule start (.ok (s, log)) = .ok after) :
    ∀ item ∈ itemList after.openItems, ∀ trigger, itemCondition? ctx item = some trigger → Accurate ctx after item trigger := by
  have ran := orderJournal_spec formed counted batches made
  have facts := ordered_facts log formed counted batches
  have formedT := orderJournal_wellFormed formed counted batches formed.owned.occurrenceKeys made
  have moves := compact_moves ran facts.counted facts.issued facts.owned facts.rooted formed.distinct.scopes
  have variables : (ordered log s).variables = s.variables := by
    show State.durableVariables s.variables s.transients = s.variables
    rw [durable]; rfl
  intro item inside trigger condition
  obtain ⟨old, member, rfl⟩ := compact_item ran inside
  rcases accurate old member trigger condition with other | ⟨detail, value, has, last, reads⟩
  · exact .inl other
  refine .inr ⟨detail, value, has, last, ?_⟩
  have stands : ∃ occurrence ∈ s.occurrences, occurrence.id = homeOwner old := by
    unfold homeOwner
    cases hangs : old.attachedTo with
    | none => obtain ⟨occurrence, there, same, -⟩ := formed.owned.itemOccurrences old member; exact ⟨occurrence, there, same⟩
    | some host => obtain ⟨occurrence, there, same, -⟩ := formed.owned.attachments old member host hangs; exact ⟨occurrence, there, same⟩
  obtain ⟨holder, there, named⟩ := stands
  have home := moves.home formed.owners formedT.owners (item := old) (after := renamedItem (commitRenaming schedule start log (ordered log s)) old)
    (by unfold homeOwner OpenItem.attachedTo
        rw [mapHost_host?, renamedItem_occurrence]; cases old.site.host? <;> rfl) rfl
    (fun entry owns o is same => by
      obtain ⟨owner, standing, rfl, -⟩ := formed.owned.scopeOwners entry owns o is
      rw [← named] at same ⊢
      exact renamed_apart facts.counted facts.issued facts.owned facts.rooted formed.owned.occurrenceKeys (facts.issued.occurrences owner standing) there same)
    (fun a inA b inB ownsA ownsB => once a inA b inB _ ownsA ownsB)
  rw [← reads, home]
  unfold predicateHolds State.evalContext
  have same : (ordered log s).visible ctx.program (homeScope (ordered log s) old) = s.visible ctx.program (homeScope s old) :=
    visible_congr (s := s) (t := ordered log s) rfl variables ctx.program (homeScope s old)
  rw [moves.visible (scope := homeScope (ordered log s) old) formed.distinct.scopesKeyed formedT.distinct.scopesKeyed ctx.program (home_stands formed member),
    moves.clock, same]

/-- **A commit keeps what the open items hold**, and what the queues hold trivially: it leaves nothing queued, and its renaming sends no two standing
keys to one. -/
theorem commit_sorts {after : State} (formed : WellFormed ctx.program s) (counted : CountersFrom start s)
    (batches : s.batchSignals = [] ∧ s.batchTokens = [] ∧ s.batchIntents = []) (sorts : Sorts ctx s)
    (made : orderJournal schedule start (.ok (s, log)) = .ok after) : Sorts ctx after := by
  have ran := orderJournal_spec formed counted batches made
  have facts := ordered_facts log formed counted batches
  have queues := compact_queues ran
  have apart := standing_apart (schedule := schedule) (log := log) facts.counted facts.rooted facts.issued
  refine ⟨fun signal inside => ?_, fun item inside detail kind phase => ?_, fun token inside => ?_, fun item inside at_ => ?_,
    fun a insideA b insideB atA atB scope element met => ?_, fun item inside host at_ => ?_, ?_, fun id entry found => ?_⟩
  rotate_right
  · rw [Laws.Step.compact_heldMap ran] at found
    obtain ⟨was, old, there, -, rfl⟩ := Laws.State.Keyed.rekey_getElem? found
    exact sorts.silent was old there
  rotate_right
  · rcases compact_cases ran with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rfl
    · simp only [advanceCounters_transients, Laws.State.renameState_transients]
  · rw [queues.1, facts.quietSignals] at inside; cases inside
  · obtain ⟨old, member, rfl⟩ := compact_item ran inside
    exact sorts.stood old member detail kind phase
  · rw [queues.2, facts.quietTokens] at inside; cases inside
  · obtain ⟨old, member, rfl⟩ := compact_item ran inside
    refine sorts.starts old member ?_
    dsimp only at at_; cases site : old.site <;> rw [site] at at_ <;> first | rfl | cases at_
  · obtain ⟨old, member, rfl⟩ := compact_item ran insideA
    obtain ⟨old', member', rfl⟩ := compact_item ran insideB
    have start_ : ∀ {site : ItemSite} {r}, site.mapHost r = .start → site = .start := fun {site _} is => by cases site <;> first | rfl | cases is
    have same := sorts.single old member old' member' (start_ atA) (start_ atB)
      (apart _ (formed.owned.itemScopes old' member') _ (formed.owned.itemScopes old member) scope) element met
    show renameItemKey _ old'.id = renameItemKey _ old.id
    rw [same]
  · obtain ⟨old, member, rfl⟩ := compact_item ran inside
    dsimp only at at_
    cases site : old.site with
    | boundary was =>
      rw [site] at at_; cases at_
      obtain ⟨occurrence, present, named, -⟩ := formed.owned.attachments old member was (by unfold OpenItem.attachedTo; rw [site]; rfl)
      cases found : after.slots.heldMap[renameId (commitRenaming schedule start log (ordered log s)) was]? with
      | none => rfl
      | some entry =>
        have listed : (⟨renameId (commitRenaming schedule start log (ordered log s)) was, entry.scope⟩ : Held) ∈ after.slots.held := by
          rw [held_eq]; exact mem_heldList.mpr (by rw [found]; rfl)
        rw [compact_slots ran] at listed
        obtain ⟨before, there, same⟩ := renameSlots_held_of listed
        obtain ⟨value, stored, -⟩ := heldEntry_of (by rw [held_eq] at there; exact there)
        have issued := (formed.covered.held _ _ stored).2.2
        have is := renamed_apart facts.counted facts.issued facts.owned facts.rooted formed.owned.occurrenceKeys issued present
          (by rw [named]; exact (congrArg Held.occurrence same).symm)
        have none_ := sorts.unhung old member was site
        rw [← named, ← is] at none_
        exact absurd (none_.symm.trans stored) nofun
    | arm _ | start | wait | job | staged | timeout _ _ | delivery _ => rw [site] at at_; cases at_

end Commits

/-! ## A called process's conditions, from the Call to the called start -/

/-- `t` is `s` with items opened, each in `scope` at `site`, and nothing else a condition, an offer or a firing reads. -/
structure Added (ctx : Ctx) (scope : ScopeOccurrenceId) (site : ItemSite) (s t : State) : Prop where
  scopes : t.scopeMap = s.scopeMap
  owners : t.owners = s.owners
  variables : t.variables = s.variables
  clock : t.logicalTimeMs = s.logicalTimeMs
  log : Logged s t
  queued : allSignals t = allSignals s
  keeps : ∀ item ∈ itemList s.openItems, t.openItems[item.id]? = some item
  adds : ∀ item ∈ itemList t.openItems, item ∈ itemList s.openItems ∨ item.scope = scope ∧ item.site = site
  slots : t.slots = s.slots
  sorts : Sorts ctx s → Sorts ctx t

theorem Added.refl {scope : ScopeOccurrenceId} {site : ItemSite} (keyed : KeyedBy s.openItems) : Added ctx scope site s s :=
  ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, fun item inside => by
    obtain ⟨_, at_⟩ := mem_itemList.mp inside
    obtain rfl := keyed _ _ at_
    exact at_, fun _ => .inl, rfl, id⟩

theorem Added.trans {scope : ScopeOccurrenceId} {site : ItemSite} {u : State} (one : Added ctx scope site s t) (two : Added ctx scope site t u) :
    Added ctx scope site s u :=
  ⟨two.scopes.trans one.scopes, two.owners.trans one.owners, two.variables.trans one.variables, two.clock.trans one.clock,
    one.log.trans two.log, two.queued.trans one.queued, fun item inside => two.keeps item (mem_itemList.mpr ⟨_, one.keeps item inside⟩),
    fun item inside => (two.adds item inside).elim (one.adds item) .inr, two.slots.trans one.slots, two.sorts ∘ one.sorts⟩

theorem Added.opens (ready : Ready s) (kind : OpenKind) (element : ElementId) {scope : ScopeOccurrenceId} (stands : scope ∈ scopeIds s)
    (idle : ∀ detail, kind = .job detail → Reruns detail.phase → ¬ Terminates ctx element) (site : ItemSite) (room : Sorts ctx s → Room ctx s kind element scope site) (released : Option FlowSource := none) :
    Added ctx scope site s (s.openSubscription kind element scope site released).1 := by
  have sorted : Sorts ctx s → Sorts ctx (s.openSubscription kind element scope site released).1 := fun sorts =>
    sorts.opened ready.issuer element scope site released (room sorts) idle
  rw [openSubscription_eq s kind element scope site released] at sorted ⊢
  have reserves := reserve_reserves s element scope site.role .flow released
  have kept : (s.reserve element scope site.role .flow released).1.owners = s.owners ∧
      (s.reserve element scope site.role .flow released).1.logicalTimeMs = s.logicalTimeMs ∧
        Logged s (s.reserve element scope site.role .flow released).1 ∧ (s.reserve element scope site.role .flow released).1.slots = s.slots := by
    exact ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩
  generalize s.reserve element scope site.role .flow released = pair at reserves kept sorted
  obtain ⟨t, reservation⟩ := pair
  dsimp only at reserves kept sorted ⊢
  have fresh : ¬ OccurrenceIssued s reservation.id := reserves.fresh ready.issuer (reserves.placed ▸ stands)
  rw [putItem_eq] at sorted ⊢
  have keyed : KeyedBy t.openItems := reserves.itemMap.1 ▸ ready.keyed
  refine ⟨reserves.scopeMap, kept.1, reserves.variables, kept.2.1, kept.2.2.1, reserves.signals, fun item inside => ?_, fun item inside => ?_, kept.2.2.2, sorted⟩
  · obtain ⟨_, at_⟩ := mem_itemList.mp inside
    obtain rfl := ready.keyed _ _ at_
    simp only [Std.ExtTreeMap.getElem?_insert]
    rw [ite_eq_right, reserves.itemMap.1]
    · exact at_
    · intro same
      have reserved : item.id.occurrence = reservation.id := (congrArg ItemKey.occurrence (Std.LawfulEqOrd.eq_of_compare same)).symm
      exact fresh (reserved ▸ ready.issued item inside)
  · rcases (mem_itemList_insert keyed).mp inside with rfl | ⟨old, -⟩
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl (reserves.itemMap.1 ▸ old)

/-- A subscription waits for no job. -/
theorem waitKind_plain {arming : Arming} {subscription : Subscription} {kind : OpenKind} (ran : waitKind ctx arming subscription = .ok (some kind)) :
    ∀ detail, kind ≠ .job detail := by
  intro detail same
  subst same
  unfold waitKind at ran
  cases trigger : subscription.trigger <;> rw [trigger] at ran <;> dsimp only at ran
  case timer => cases made : timerDetail ctx arming _ <;> rw [made] at ran <;> cases ran
  case message =>
    obtain ⟨_, _, ran⟩ := Laws.ok_bind ran
    split at ran
    · cases ran
    · cases ran
  case signal => obtain ⟨_, _, ran⟩ := Laws.ok_bind ran; cases ran
  all_goals cases ran

/-- What a scope occurrence declares is the program's. -/
theorem children_declared {scope : ScopeOccurrenceId} {child : Element} (member : child ∈ s.childrenOf ctx.program scope) : child ∈ ctx.program.elements := by
  rcases Laws.State.childrenOf_mem member with ⟨process, -, inside⟩ | ⟨_, inside⟩
  · obtain ⟨_, -, found⟩ := List.mem_filterMap.mp inside
    exact Laws.IL.element?_mem found
  · exact Laws.IL.mem_children inside

theorem openStart_added {scope : ScopeOccurrenceId} {start : Option ElementId} {subscription : Subscription} {interrupting : Bool}
    (ready : Ready s) (stands : scope ∈ scopeIds s) (room : ∀ kind element, start = some element → Room ctx s kind element scope .start)
    (ran : openStart ctx scope s start subscription interrupting = .ok t) :
    Added ctx scope .start s t ∧ Ready t ∧ scope ∈ scopeIds t ∧ ∀ item ∈ itemList t.openItems, item ∈ itemList s.openItems ∨ start = some item.element := by
  unfold openStart at ran
  obtain ⟨kind, -, ran⟩ := Laws.ok_bind ran
  cases start with
  | none => cases kind <;> cases ran; exact ⟨.refl ready.keyed, ready, stands, fun _ => .inl⟩
  | some start =>
    dsimp only at ran
    unfold subscribe at ran
    obtain ⟨kind, waited, ran⟩ := Laws.ok_bind ran
    cases kind with
    | none => cases ran; exact ⟨.refl ready.keyed, ready, stands, fun _ => .inl⟩
    | some kind =>
      cases ran
      have opened := ready.opens kind start stands .start
      obtain ⟨-, new, element, -, -, back⟩ := openSubscription_items ready.keyed kind start scope .start
      exact ⟨.opens ready kind start stands (fun detail is => absurd is (waitKind_plain waited detail)) .start fun _ => room kind start rfl, opened.1, opened.2 ▸ stands,
        fun item inside => (back item inside).symm.imp_right fun is => by rw [is, element]⟩

/-- **`openStarts` adds items on starts of its scope occurrence, and nothing else**, one per start where it holds no item before and its Event
Sub-Processes share no start Event (`starts_apart`). -/
theorem openStarts_added {scope : ScopeOccurrenceId} (ready : Ready s) (stands : scope ∈ scopeIds s)
    (apart : (s.childrenOf ctx.program scope).Pairwise fun first second => ∀ start, StartOf ctx first start → ¬ StartOf ctx second start)
    (vacant : ∀ item ∈ itemList s.openItems, item.scope ≠ scope) (ran : openStarts ctx scope s = .ok t) : Added ctx scope .start s t := by
  unfold openStarts at ran
  have walk : ∀ (rest done : List Element) {s : State}, Ready s → scope ∈ scopeIds s →
      (∀ item ∈ itemList s.openItems, item.scope = scope → ∃ child ∈ done, StartOf ctx child item.element) → (∀ child ∈ rest, child ∈ ctx.program.elements) →
      (done ++ rest).Pairwise (fun first second => ∀ start, StartOf ctx first start → ¬ StartOf ctx second start) →
      ∀ {t}, List.foldlM (fun state child =>
        match child.scope?.bind fun (header, payload) => (ctx.eventStart payload).map (header.id, ·) with
        | none => .ok state
        | some (eventSubProcess, subscription, interrupting) =>
          openStart ctx scope state (startEvent? ctx eventSubProcess) subscription interrupting) s rest = (.ok t : Outcome) →
      Added ctx scope .start s t := by
    intro rest
    induction rest with
    | nil => intro _ _ ready _ _ _ _ _ ran; cases ran; exact .refl ready.keyed
    | cons child rest next =>
      intro done s ready stands known declared apart t ran
      rw [List.foldlM_cons] at ran
      obtain ⟨mid, first, ran⟩ := Laws.ok_bind ran
      have here := (List.pairwise_append.mp apart).2.2
      have one : Added ctx scope .start s mid ∧ Ready mid ∧ scope ∈ scopeIds mid ∧
          ∀ item ∈ itemList mid.openItems, item.scope = scope → ∃ old ∈ done ++ [child], StartOf ctx old item.element := by
        have before : ∀ item ∈ itemList s.openItems, item.scope = scope → ∃ old ∈ done ++ [child], StartOf ctx old item.element := fun item inside lies =>
          have ⟨old, member, starts⟩ := known item inside lies
          ⟨old, List.mem_append_left _ member, starts⟩
        split at first
        · cases first; exact ⟨.refl ready.keyed, ready, stands, before⟩
        · rename_i eventSubProcess subscription interrupting typed
          obtain ⟨⟨header, payload⟩, isScope, started⟩ := Option.bind_eq_some_iff.mp typed
          obtain ⟨triggered, starts, same⟩ := Option.map_eq_some_iff.mp started
          cases same
          have startOf : ∀ {start}, startEvent? ctx header.id = some start → StartOf ctx child start := fun found => ⟨header, payload, _, isScope, starts, found⟩
          have ⟨added, ready', stands', back⟩ := openStart_added ready stands (fun kind start found => ⟨fun _ => ⟨child, declared child (List.mem_cons_self ..), startOf found⟩,
            fun _ old inside _ lies on => by
              obtain ⟨other, member, starts⟩ := known old inside lies
              exact absurd (startOf found) (here other member child (List.mem_cons_self ..) start (on ▸ starts)), nofun⟩) first
          exact ⟨added, ready', stands', fun item inside lies => (back item inside).elim (before item · lies) fun found =>
            ⟨child, List.mem_append_right _ (List.mem_singleton.mpr rfl), startOf found⟩⟩
      exact one.1.trans (next (done ++ [child]) one.2.1 one.2.2.1 one.2.2.2 (fun child inside => declared child (List.mem_cons_of_mem _ inside)) (by rw [List.append_assoc]; exact apart) ran)
  exact walk _ [] ready stands (fun item inside lies => absurd lies (vacant item inside)) (fun _ => children_declared) apart ran

/-- **Opening in the lane**: what opens is awaited. -/
theorem Upkept.added {awaits : OpenItem → Prop} {scope : ScopeOccurrenceId} {site : ItemSite} (kept : Upkept ctx awaits (Excused ctx) s)
(keyed : KeyedBy s.openItems) (added : Added ctx scope site s t)
    (await : ∀ item ∈ itemList t.openItems, item.scope = scope → item.site = site → item ∈ itemList s.openItems ∨ awaits item ∨ item.kind.view.conditional = none) :
    Upkept ctx awaits (Excused ctx) t := by
  refine ⟨by rw [added.log.1, added.log.2]; exact kept.1, fun item inside trigger condition => ?_, added.sorts kept.sorts⟩
  have fresh := (added.adds item inside).elim .inl fun ⟨lies, at_⟩ => await item inside lies at_
  rcases fresh with old | awaited | plain
  case inr.inl => exact .inr (.inr (.inl awaited))
  case inr.inr => exact .inl (.inl plain)
  rcases kept.2 item old trigger condition with accurate | ⟨write, waits, to⟩ | awaited | excused
  · exact .inl (accurate.reads added.scopes added.variables added.owners added.clock)
  · exact .inr (.inl ⟨write, by rw [added.log.1, added.log.2]; exact waits, to.1, (offer_congr added.scopes added.owners write item).trans to.2⟩)
  · exact .inr (.inr (.inl awaited))
  · refine .inr (.inr (.inr ?_))
    rcases excused with ⟨key, write, may, queued, f, withdraw, stored, withdraws, struck⟩ | waits
    · obtain rfl : f.id = key := keyed _ _ stored
      exact .inl ⟨f.id, write, may, added.queued ▸ queued, f, withdraw, added.keeps f (mem_itemList.mpr ⟨_, stored⟩), withdraws,
        struck.congr added.scopes added.owners rfl rfl rfl⟩
    · exact .inr (waits.congr rfl rfl (fun root => by rw [calledRoot_same added.scopes]; exact root) fun _ => (added.queued ▸ ·))

/-- **A Call leaves the conditions of the process it calls not started**: it opens them in the root it entered and queues the called
start's begin there (`Feature.Work.Call.invoke`). -/
theorem Upkept.called {root : ScopeOccurrenceId} {start : ElementId} {opened : State} (kept : Upkept ctx (fun _ => False) (Excused ctx) s)
    (formed : WellFormed ctx.program s) (stands : root ∈ scopeIds s) (called : s.calledRoot root = true) (inner : root ≠ State.root)
    (apart : (s.childrenOf ctx.program root).Pairwise fun first second => ∀ start, StartOf ctx first start → ¬ StartOf ctx second start)
    (vacant : ∀ item ∈ itemList s.openItems, item.scope ≠ root) (typed : ((ctx.program.element? start).bind (·.start?)).isSome = true) (ran : openStarts ctx root s = .ok opened) :
    Upkept ctx (fun _ => False) (Excused ctx) (opened.signal (.begin { element := start, scope := root })) := by
  have added := openStarts_added (.of_formed formed) stands apart vacant ran
  have awaited : Upkept ctx (fun item => item.scope = root ∧ item.site = .start) (Excused ctx) opened :=
    Upkept.added ⟨kept.1, fun item inside trigger condition => (kept.2 item inside trigger condition).imp_right fun h => h.imp_right fun h => h.imp_left False.elim, kept.sorts⟩
      formed.distinct.items added fun _ _ lies at_ => .inr (.inl ⟨lies, at_⟩)
  have queued := awaited.signal (signal := .begin { element := start, scope := root }) (.begins (unterminated_start typed) nofun)
  refine ⟨queued.1, fun item inside trigger condition => (queued.2 item inside trigger condition).imp_right fun h => h.imp_right fun h => ?_, queued.sorts⟩
  rcases h with ⟨lies, at_⟩ | excused
  · refine .inr (.inr ⟨at_, ?_, { element := start, scope := root }, ?_, lies.symm, typed, rfl⟩)
    · rw [lies, calledRoot_same (s := s) (by rw [signal_eq]; exact added.scopes)]; exact ⟨called, inner⟩
    · rw [signal_eq, allSignals_append]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  · exact .inr excused

/-- The invariant where a begin starts: nothing is owed a write, and `awaits` names what the begin evaluates first. -/
def Waiting (ctx : Ctx) (awaits : OpenItem → Prop) (s : State) : Prop :=
  s.draft.offered ≤ s.writes.length ∧ (∀ item ∈ itemList s.openItems, ∀ trigger, itemCondition? ctx item = some trigger →
    Accurate ctx s item trigger ∨ awaits item ∨ Excused ctx s item) ∧ Sorts ctx s

theorem Waiting.upkept {awaits later : OpenItem → Prop} (waiting : Waiting ctx awaits s) (none_ : ∀ item, awaits item → later item) :
    Upkept ctx later (Excused ctx) s :=
  ⟨waiting.1, fun item inside trigger condition => (waiting.2.1 item inside trigger condition).imp_right fun h => .inr (h.imp_left (none_ item)), waiting.2.2⟩

/-- **The called start's begin takes them over**: popped of a begin, a state holds every condition accurate or excused but those in
the begin's own scope occurrence, which an instance's start evaluates next (`root_settles`). -/
theorem Settled.begins (settled : Settled ctx s) (bound : s.draft.offered ≤ s.writes.length) (sorts : Sorts ctx t) {request : BeginRequest} (log : Logged s t)
    (items : t.openItems = s.openItems) (scopes : t.scopeMap = s.scopeMap) (owners : t.owners = s.owners) (variables : t.variables = s.variables)
    (clock : t.logicalTimeMs = s.logicalTimeMs) (popped : ∀ signal ∈ allSignals s, signal = .begin request ∨ signal ∈ allSignals t) :
    Waiting ctx (fun item => item.site = .start ∧ item.scope = request.scope ∧ (t.calledRoot request.scope = true ∧ request.scope ≠ State.root) ∧
      ((ctx.program.element? request.element).bind (·.start?)).isSome = true ∧ request.reserved = none) t := by
  refine ⟨by rw [log.1, log.2]; exact bound, fun item inside trigger condition => ?_, sorts⟩
  rcases settled item (items ▸ inside) trigger condition with accurate | ⟨key, write, may, queued, f, withdraw, stored, withdraws, struck⟩ | ⟨at_, root, other, queued, lies, typed⟩
  · exact .inl (accurate.reads scopes variables owners clock)
  · exact .inr (.inr (.inl ⟨key, write, may, (popped _ queued).resolve_left nofun, f, withdraw, items ▸ stored, withdraws,
      struck.congr scopes owners rfl rfl rfl⟩))
  · rcases popped _ queued with same | still
    · exact .inr (.inl (by cases same; exact ⟨at_, lies.symm, by rw [calledRoot_same scopes, lies]; exact root, typed⟩))
    · exact .inr (.inr (.inr ⟨at_, by rw [calledRoot_same scopes]; exact root, other, still, lies, typed⟩))

/-! ## An instance that is its own frame binds nothing -/

/-- What is visible is read off each scope occurrence's variables, an absent set as an empty one. -/
theorem visible_getD (scopes : t.scopeMap = s.scopeMap) (variables : ∀ x, t.variables.getD x ∅ = s.variables.getD x ∅) (reading : Program)
    (scope : ScopeOccurrenceId) : t.visible reading scope = s.visible reading scope := by
  obtain ⟨later, laterStart, laterZero, laterNone, laterStep⟩ := visible_go t reading
  obtain ⟨earlier, earlierStart, earlierZero, earlierNone, earlierStep⟩ := visible_go s reading
  have found := scopeOf?_congr scopes
  have shows : ∀ id, t.shows reading id = s.shows reading id := fun id => by funext name; simp only [shows_eq, found]
  have go : ∀ fuel current, later fuel current = earlier fuel current := by
    intro fuel
    induction fuel with
    | zero => intro _; rw [laterZero, earlierZero]
    | succ fuel ih =>
      intro current
      cases current with
      | none => rw [laterNone, earlierNone]
      | some id => rw [laterStep, earlierStep]; simp only [ownVariables_eq, variables, calledRoot_eq, found, shows, ih]
  rw [laterStart, earlierStart, go]

/-- **An instance's entry keeps the lane's invariant where it binds nothing** (`Feature.Work.enterLocal`): the one place that sets a
standing scope occurrence's variables without logging a write. `Laws.AdmissionRegistry.loopInputs_of_admit` proves that an admitted
looping Activity has no input under `orderInvariant`, so nothing is asked of where conditions stand. -/
theorem Upkept.bindsNothing {awaits : OpenItem → Prop} (kept : Upkept ctx awaits (Excused ctx) s) (scope : ScopeOccurrenceId) (facts : List WriteFact) :
    Upkept ctx awaits (Excused ctx) ((s.recordWrites facts).bindLocals scope []) := by
  have variables : ∀ x, ((s.recordWrites facts).bindLocals scope []).variables.getD x ∅ = s.variables.getD x ∅ := fun x => by
    unfold State.bindLocals
    rw [recordWrites_eq]
    simp only [List.foldl_nil, Std.ExtTreeMap.getD_insert]
    split
    · rename_i same; rw [Std.LawfulEqCmp.eq_of_compare same]
    · rfl
  have shape : ((s.recordWrites facts).bindLocals scope []).scopeMap = s.scopeMap ∧ ((s.recordWrites facts).bindLocals scope []).owners = s.owners ∧
      ((s.recordWrites facts).bindLocals scope []).openItems = s.openItems ∧ allSignals ((s.recordWrites facts).bindLocals scope []) = allSignals s ∧
      ((s.recordWrites facts).bindLocals scope []).logicalTimeMs = s.logicalTimeMs ∧ Logged s ((s.recordWrites facts).bindLocals scope []) := by
    unfold State.bindLocals; rw [recordWrites_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have less : Shrinks s ((s.recordWrites facts).bindLocals scope []) := by
    unfold State.bindLocals; rw [recordWrites_eq]; exact ⟨fun _ => id, fun _ => id, rfl, fun _ => id, .of rfl, rfl⟩
  generalize (s.recordWrites facts).bindLocals scope [] = t at variables shape less
  obtain ⟨scopes, owners, items, queued, clock, log⟩ := shape
  refine ⟨by rw [log.1, log.2]; exact kept.1, fun item inside trigger condition => ?_, less.sorts kept.sorts⟩
  have home : homeScope t item = homeScope s item := by unfold homeScope State.ownScope State.localScope? State.ownedBy; rw [scopes, owners]
  rcases kept.2 item (items ▸ inside) trigger condition with (other | ⟨detail, value, has, last, reads⟩) | ⟨write, waits, to⟩ | awaited | excused
  · exact .inl (.inl other)
  · refine .inl (.inr ⟨detail, value, has, last, ?_⟩)
    rw [← reads, home]
    unfold predicateHolds State.evalContext
    rw [visible_getD scopes variables, clock]
  · exact .inr (.inl ⟨write, by rw [log.1, log.2]; exact waits, to.1, (offer_congr scopes owners write item).trans to.2⟩)
  · exact .inr (.inr (.inl awaited))
  · refine .inr (.inr (.inr ?_))
    rcases excused with ⟨key, write, may, signal, f, withdraw, stored, withdraws, struck⟩ | waits
    · exact .inl ⟨key, write, may, queued ▸ signal, f, withdraw, items ▸ stored, withdraws, struck.congr scopes owners rfl rfl rfl⟩
    · exact .inr (waits.congr rfl rfl (fun root => by rw [calledRoot_same scopes]; exact root) fun _ => (queued ▸ ·))

/-! ## A price sample for the wiring: Flow's record -/

/-- What the lane carries beside `WellFormed` inside a unit: every condition accurate, owed a write, excused or awaited (`awaits`: nothing, but
between an opening and its evaluation, or a removal and the clearing behind it). -/
def Carried (awaits : OpenItem → Prop) (ctx : Ctx) (s : State) : Prop :=
  WellFormed ctx.program s ∧ Upkept ctx awaits (Excused ctx) s

variable {awaits : OpenItem → Prop}

theorem Carried.signal (carried : Carried awaits ctx s) {signal : Signal} (fits : Fits ctx s signal) (formed : WellFormed ctx.program (s.signal signal)) : Carried awaits ctx (s.signal signal) :=
  ⟨formed, carried.2.signal fits⟩

/-- What has begun may end. -/
theorem endable_begun (formed : WellFormed ctx.program s) {occurrence : Occurrence} (member : occurrence ∈ s.occurrences) (begun : occurrence.begun = true) :
    Endable ctx s occurrence.id :=
  endable_of formed (formed.issued.occurrences occurrence member) fun other there same => by
    rw [Laws.Admission.Flow.unique_of_nodup_map formed.distinct.occurrences _ there _ member same]; exact begun

/-- What owns a scope occurrence has begun, so it may end. -/
theorem endable_owner (formed : WellFormed ctx.program s) {entry : ScopeOccurrence} (inside : entry ∈ s.scopes) {id : OccurrenceId} (owns : entry.occurrence = some id) :
    Endable ctx s id := by
  obtain ⟨occurrence, stands, named, begun⟩ := formed.owned.scopeOwners entry inside id owns
  exact named ▸ endable_begun formed stands begun

/-- What works has begun, so it may end. -/
theorem endable_worked (formed : WellFormed ctx.program s) {item : OpenItem} (inside : item ∈ itemList s.openItems) (waits : Laws.State.WaitsBegun item) :
    Endable ctx s item.id.occurrence := by
  obtain ⟨occurrence, stands, named, -⟩ := formed.owned.itemOccurrences item inside
  exact endable_of formed (named ▸ formed.issued.occurrences occurrence stands) (formed.worked item inside waits)

/-- A job opened touches no condition. -/
theorem Carried.job (carried : Carried awaits ctx s) (detail : JobDetail) (element : ElementId) {scope : ScopeOccurrenceId}
    (stands : ∃ entry ∈ s.scopes, entry.id = scope) (released : Option FlowSource)
    (idle : Reruns detail.phase → ¬ Terminates ctx element)
    (formed : WellFormed ctx.program (s.openSubscription (.job detail) element scope .job released).1) :
    Carried awaits ctx (s.openSubscription (.job detail) element scope .job released).1 := by
  obtain ⟨entry, member, rfl⟩ := stands
  have stands : entry.id ∈ scopeIds s := List.mem_map_of_mem member
  have ready := Ready.of_formed carried.1
  exact ⟨formed, carried.2.added carried.1.distinct.items (.opens ready _ element stands (fun _ is phase => by cases is; exact idle phase) .job (fun _ => .other trivial) released) fun item inside _ _ =>
    ((Inert.opens (ctx := ctx) ready item.id (job_plain detail) element stands .job released).adds item inside).imp_right .inr⟩

/-- An item opened that waits for no variable touches no condition. -/
theorem Carried.opens (carried : Carried awaits ctx s) (kind : OpenKind) (plain : kind.view.conditional = none) (unjobbed : ∀ detail, kind ≠ .job detail) (element : ElementId) {scope : ScopeOccurrenceId}
    (stands : scope ∈ scopeIds s) (site : ItemSite) (room : Room ctx s kind element scope site) (released : Option FlowSource)
    (formed : WellFormed ctx.program (s.openSubscription kind element scope site released).1) :
    Carried awaits ctx (s.openSubscription kind element scope site released).1 :=
  have ready := Ready.of_formed carried.1
  have idle : ∀ detail : JobDetail, kind = .job detail → Reruns detail.phase → ¬ Terminates ctx element := fun detail is => absurd is (unjobbed detail)
  ⟨formed, carried.2.added carried.1.distinct.items (.opens ready kind element stands idle site (fun _ => room) released) fun item inside _ _ =>
    ((Inert.opens (ctx := ctx) ready item.id plain element stands site released).adds item inside).imp_right .inr⟩

/-- Emitting flow tokens queues no begin. -/
theorem emit_rekinds (s : State) (flows : List FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) : Rekinds s (s.emit flows scope source) := by
  have tokens : ∀ token ∈ allQueuedTokens (s.emit flows scope source), token ∈ allQueuedTokens s ∨ ∀ request, token ≠ .begin request := fun token inside => by
    rw [emit_eq] at inside
    simp only [allQueuedTokens, List.mem_append, List.mem_map] at inside ⊢
    rcases inside with old | old | ⟨_, _, rfl⟩
    · exact .inl (.inl old)
    · exact .inl (.inr old)
    · exact .inr fun _ same => (nomatch same)
  have rest : (s.emit flows scope source).issued = s.issued ∧ (s.emit flows scope source).openItems = s.openItems := by rw [emit_eq]; exact ⟨rfl, rfl⟩
  have signals : allSignals (s.emit flows scope source) = allSignals s := by rw [emit_eq]; rfl
  refine ⟨by rw [emit_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl s).items⟩,
    ⟨fun _ inside => .inl (signals ▸ inside), tokens, fun _ found => rest.1 ▸ found, fun item inside => ⟨item, rest.2 ▸ inside, .refl item⟩,
      by rw [emit_eq]; exact HoldsOnly.holds (.kept rfl), by rw [emit_eq]⟩⟩

/-- **Flow's record holds with the lane's invariant.** -/
theorem flow_carried (formed : Laws.Flow.FlowOps ctx.program (WellFormed ctx.program)) : Laws.Flow.OutflowOps ctx.program (Carried awaits ctx) (WellFormed ctx.program) where
  emit s occurrence flows source carried stands continues leaves :=
    ⟨formed.emit s occurrence flows source carried.1 stands continues leaves, carried.2.same (emit_rekinds s flows occurrence.scope source) (by rw [emit_eq])⟩
  complete s occurrence leave writes rule carried member begun leaves := carried.signal (.complete (endable_begun carried.1 member begun)) (by
    exact formed.complete s occurrence leave writes rule carried.1 member begun (leaves.mono fun _ held => held.1))
  openAfter s element scope flow source dueMs priority carried stands declared tabled :=
    carried.job _ element stands source (fun phase => by rcases phase with ⟨_, is⟩ | is <;> cases is) (formed.openAfter s element scope flow source dueMs priority carried.1 stands declared tabled)
  openFinish s element scope dueMs priority carried stands declared ends :=
    carried.job _ element stands none (fun phase => by rcases phase with ⟨_, is⟩ | is <;> cases is) (formed.openFinish s element scope dueMs priority carried.1 stands declared ends)

/-! ## Work's record, and the fields too wide for the lane -/

/-- What an operation leaves that touches no condition: the open items but `g`'s stay, `g`'s waits for no variable before and after, and an
item it adds is no Conditional's. -/
theorem Carried.apart (carried : Carried awaits ctx s) (formed : WellFormed ctx.program t) (g : ItemKey) (scopes : t.scopeMap = s.scopeMap)
    (owners : t.owners = s.owners) (variables : t.variables = s.variables) (clock : t.logicalTimeMs = s.logicalTimeMs) (log : Logged s t)
    (queued : ∀ signal ∈ allSignals s, signal ∈ allSignals t) (plain : ∀ item ∈ itemList s.openItems, item.id = g → item.kind.view.conditional = none)
    (keeps : ∀ item ∈ itemList s.openItems, item.id ≠ g → t.openItems[item.id]? = some item)
    (adds : ∀ item ∈ itemList t.openItems, item ∈ itemList s.openItems ∨ item.kind.view.conditional = none)
    (sorts : Sorts ctx s → Sorts ctx t) : Carried awaits ctx t := by
  refine ⟨formed, by rw [log.1, log.2]; exact carried.2.1, fun item inside trigger condition => ?_, sorts carried.2.sorts⟩
  rcases adds item inside with old | other
  case inr => exact .inl (.inl other)
  rcases carried.2.2 item old trigger condition with accurate | ⟨write, waits, to⟩ | awaited | ⟨key, write, may, signal, f, withdraw, stored, withdraws, struck⟩ | waits
  · exact .inl (accurate.reads scopes variables owners clock)
  · exact .inr (.inl ⟨write, by rw [log.1, log.2]; exact waits, to.1, (offer_congr scopes owners write item).trans to.2⟩)
  · exact .inr (.inr (.inl awaited))
  · have listed : f ∈ itemList s.openItems := mem_itemList.mpr ⟨_, stored⟩
    obtain rfl : f.id = key := carried.1.distinct.items _ _ stored
    have fits := ((carried.1.queue.fires _ _ signal).1.2 f listed rfl : FiredFits (.condition write) f.kind)
    have other : f.id ≠ g := fun same => by have none_ := plain f listed same; simp [FiredFits, none_] at fits
    exact .inr (.inr (.inr (.inl ⟨f.id, write, may, queued _ signal, f, withdraw, keeps f listed other, withdraws, struck.congr scopes owners rfl rfl rfl⟩)))
  · exact .inr (.inr (.inr (.inr (waits.congr rfl rfl (fun root => by rw [calledRoot_same scopes]; exact root) fun _ => queued _))))

/-- An item that waits for no variable rekinded to another that waits for none. -/
theorem Carried.rekind (carried : Carried awaits ctx s) (id : ItemKey) {kind : OpenKind} (plain : kind.view.conditional = none)
    (only : ∀ item ∈ itemList s.openItems, item.id = id → item.kind.view.conditional = none)
    (jobs : ∀ detail, kind = .job detail → ∀ item, s.openItems[id]? = some item → ∃ was, item.kind = .job was ∧ was.phase = detail.phase)
    (formed : WellFormed ctx.program (s.rekindItem id kind)) : Carried awaits ctx (s.rekindItem id kind) := by
  have keyed := carried.1.distinct.items
  refine carried.apart formed id (by rw [rekindItem_eq]) (by rw [rekindItem_eq]) (by rw [rekindItem_eq]) (by rw [rekindItem_eq])
    (by rw [rekindItem_eq]; exact ⟨rfl, rfl⟩) (fun _ inside => by rw [rekindItem_eq]; exact inside) only (fun item inside other => ?_) (fun item inside => ?_) fun sorts => ?_
  · obtain ⟨_, at_⟩ := mem_itemList.mp inside
    obtain rfl := keyed _ _ at_
    rw [rekindItem_eq]; dsimp only
    rw [Std.ExtTreeMap.getElem?_modify, ite_eq_right fun same => other (Std.LawfulEqCmp.eq_of_compare same).symm]; exact at_
  · obtain ⟨key, at_⟩ := mem_itemList.mp inside
    rw [rekindItem_eq] at at_; dsimp only at at_
    rw [Std.ExtTreeMap.getElem?_modify] at at_
    split at at_
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp at_; exact .inr plain
    · exact .inl (mem_itemList.mpr ⟨_, at_⟩)
  · rw [rekindItem_eq]
    refine sorts.moves none (fun _ => .inl) (fun _ => .inl) (fun _ found => found) (HoldsOnly.holds (.kept rfl)) fun item inside => .inl ?_
    obtain ⟨key, at_⟩ := mem_itemList.mp inside
    dsimp only at at_
    rw [Std.ExtTreeMap.getElem?_modify] at at_
    split at at_
    · rename_i same
      obtain ⟨old, stored, rfl⟩ := Option.map_eq_some_iff.mp at_
      obtain rfl := Std.LawfulEqCmp.eq_of_compare same
      exact ⟨old, mem_itemList.mpr ⟨_, stored⟩, rfl, rfl, rfl, rfl, fun detail is => jobs detail is old stored, fun met => absurd plain met⟩
    · exact ⟨item, mem_itemList.mpr ⟨_, at_⟩, .refl item⟩

/-- An occurrence's own item opened: it withdraws nothing and is no job. -/
theorem Sorts.waits {program : Program} (sorts : Sorts ctx s) (keyed : KeyedBy s.openItems) {kind : OpenKind} (occurrence : Occurrence)
    (formed : WellFormed program (s.openItem kind occurrence)) : Sorts ctx (s.openItem kind occurrence) := by
  have sited := formed.sited
  rw [openItem_eq, putItem_eq] at sited ⊢
  refine sorts.adds ⟨occurrence.id, .wait, .fresh s.issuing (s.issueNext + 1)⟩ rfl rfl (fun _ found => tabled_insert _ _ _ _ (tabled_insert _ _ _ _ found)) rfl fun item inside => ?_
  rcases (mem_itemList_insert keyed).mp inside with rfl | ⟨old, -⟩
  · refine .inr ⟨rfl, .inl (withdrawal_calm trivial), fun detail is => ?_, .other trivial⟩
    have fits := (sited _ inside).2.2.2.1
    rw [show _ = OpenKind.job detail from is, job_view] at fits; cases fits
  · exact .inl old

/-- An Activity's own item opened, of a kind that waits for no variable. -/
theorem Carried.waits (carried : Carried awaits ctx s) {kind : OpenKind} (occurrence : Occurrence)
    (plain : (kind.created (s.definitionSuspended occurrence.scope) occurrence.element).view.conditional = none)
    (formed : WellFormed ctx.program (s.openItem kind occurrence)) : Carried awaits ctx (s.openItem kind occurrence) := by
  have keyed := carried.1.distinct.items
  have fresh : ∀ item ∈ itemList s.openItems, item.id ≠ ⟨occurrence.id, .wait, .fresh s.issuing (s.issueNext + 1)⟩ := fun item inside same => by
    have issued := (carried.1.issued.items item inside).2.2 s.issuing (s.issueNext + 1) (by rw [same])
    exact absurd (carried.1.issuer.below _ _ issued) (by omega)
  refine carried.apart formed ⟨occurrence.id, .wait, .fresh s.issuing (s.issueNext + 1)⟩ (by rw [openItem_eq, putItem_eq]) (by rw [openItem_eq, putItem_eq])
    (by rw [openItem_eq, putItem_eq]) (by rw [openItem_eq, putItem_eq]) (by rw [openItem_eq, putItem_eq]; exact ⟨rfl, rfl⟩)
    (fun _ inside => by rw [openItem_eq, putItem_eq]; exact inside) (fun item inside same => absurd same (fresh item inside)) (fun item inside other => ?_) (fun item inside => ?_) fun sorts => ?_
  · obtain ⟨_, at_⟩ := mem_itemList.mp inside
    obtain rfl := keyed _ _ at_
    rw [openItem_eq, putItem_eq]; dsimp only
    rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right fun same => other (Std.LawfulEqCmp.eq_of_compare same).symm]; exact at_
  · rw [openItem_eq, putItem_eq] at inside
    rcases (mem_itemList_insert keyed).mp inside with rfl | ⟨old, -⟩
    · exact .inr plain
    · exact .inl old
  · exact sorts.waits keyed occurrence formed

/-- An item that waits for no variable closed. -/
theorem Carried.closes (carried : Carried awaits ctx s) (id : ItemKey) (only : ∀ item ∈ itemList s.openItems, item.id = id → item.kind.view.conditional = none)
    (formed : WellFormed ctx.program (s.closeItem id)) : Carried awaits ctx (s.closeItem id) := by
  have inert := Inert.close (ctx := ctx) carried.1.distinct.items id
  exact carried.apart formed id (Cut.close s id).scopes (Cut.close s id).owners (Cut.close s id).variables (Cut.close s id).clock (Cut.close s id).log
    inert.queued only inert.keeps inert.adds (Cut.close s id).sorts

/-- A change of the journal alone. -/
theorem Carried.journal (carried : Carried awaits ctx s) (formed : WellFormed ctx.program t) (same : Rekinds s t) (items : t.openItems = s.openItems) : Carried awaits ctx t :=
  ⟨formed, carried.2.same same items⟩

/-- What a condition is excused by stays where scope occurrences are only added. -/
theorem Excused.grows (formedS : WellFormed ctx.program s) (formedT : WellFormed ctx.program t) (grow : ∀ entry ∈ s.scopes, entry ∈ t.scopes)
    (items : t.openItems = s.openItems) (queued : allSignals t = allSignals s) {item : OpenItem} (excused : Excused ctx s item) : Excused ctx t item := by
  have found : ∀ entry ∈ s.scopes, t.scopeOf? entry.id = s.scopeOf? entry.id := fun entry member => by
    rw [scopeOf?_of_mem formedS.distinct.scopesKeyed member, scopeOf?_of_mem formedT.distinct.scopesKeyed (grow entry member)]
  have inside : ∀ entry ∈ s.scopes, ∀ x, x ∈ s.inside entry.id → x ∈ t.inside entry.id := fun entry member x lies =>
    (inside_iff formedT (List.mem_map_of_mem (grow entry member)) x).mpr
      (((inside_iff formedS (List.mem_map_of_mem member) x).mp lies).grow grow)
  rcases excused with ⟨key, write, may, signal, f, withdraw, stored, withdraws, taken⟩ | ⟨at_, root, request, signal, lies, typed⟩
  · refine .inl ⟨key, write, may, queued ▸ signal, f, withdraw, items ▸ stored, withdraws, ?_⟩
    have open_ : f ∈ itemList s.openItems := mem_itemList.mpr ⟨_, stored⟩
    cases withdraw with
    | host id =>
      refine taken.imp_right fun h => h.imp_right fun ⟨entry, owned, lies⟩ => ⟨entry, ?_, inside entry (mem_ownedBy owned).1 _ lies⟩
      have own := mem_ownedBy owned
      rw [ownedBy_eq formedT.owners]
      exact List.mem_filter.mpr ⟨grow entry own.1, by simp [own.2]⟩
    | arms gateway => exact taken
    | inside region =>
      have same : region = f.scope := by rcases withdrawal_of withdraws with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ <;> cases h; rfl
      subst same
      obtain ⟨entry, member, named⟩ := List.mem_map.mp (formedS.owned.itemScopes f open_)
      rw [← named] at taken ⊢
      exact taken.imp (inside entry member _) fun ⟨called, rest⟩ => ⟨by rw [calledRoot_eq, found entry member, ← calledRoot_eq]; exact called, by rw [found entry member]; exact rest⟩
  · refine .inr ⟨at_, ⟨?_, root.2⟩, request, queued ▸ signal, lies, typed⟩
    replace root := root.1
    rw [calledRoot_eq] at root ⊢
    cases known : s.scopeOf? item.scope with
    | none => rw [known] at root; cases root
    | some entry =>
      obtain ⟨member, named⟩ := scopeOf?_some known
      rw [← named, found entry member, named]; exact root

/-- **Entering a called process's root keeps the invariant**: the root is never the Call's own scope occurrence (`State.localScope?`), so no
condition's home changes. -/
theorem Carried.enterCalled (carried : Carried awaits ctx s) (call : Occurrence) (values : List (String × Value)) (definition : DefinitionRef)
    (businessKey : Option String) (formed : WellFormed ctx.program (s.enterCalled ctx.program call values definition businessKey).1) :
    Carried awaits ctx (s.enterCalled ctx.program call values definition businessKey).1 := by
  have scopes : ∃ root : ScopeOccurrence, root.id = call.scope.child call.element (.fresh s.issuing s.issueNext) ∧ root.calledInstance.isSome = true ∧
      (s.enterCalled ctx.program call values definition businessKey).1.scopeMap = s.scopeMap.insert (call.scope.child call.element (.fresh s.issuing s.issueNext)) root := by
    rw [enterCalled_eq]; exact ⟨_, rfl, rfl, rfl⟩
  have variables : ∀ over, over ≠ call.scope.child call.element (.fresh s.issuing s.issueNext) →
      (s.enterCalled ctx.program call values definition businessKey).1.variables[over]? = s.variables[over]? := fun over apart => by
    rw [enterCalled_eq]; dsimp only
    rw [Std.ExtTreeMap.getElem?_insert]; exact ite_eq_right fun same => apart (Std.LawfulEqCmp.eq_of_compare same).symm
  have rest : (s.enterCalled ctx.program call values definition businessKey).1.openItems = s.openItems ∧
      allSignals (s.enterCalled ctx.program call values definition businessKey).1 = allSignals s ∧
      (s.enterCalled ctx.program call values definition businessKey).1.writes = s.writes ∧
      (s.enterCalled ctx.program call values definition businessKey).1.draft.offered = s.draft.offered ∧
      (s.enterCalled ctx.program call values definition businessKey).1.logicalTimeMs = s.logicalTimeMs := by rw [enterCalled_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have queues : Queues s (s.enterCalled ctx.program call values definition businessKey).1 := by
    rw [enterCalled_eq]; exact .issues rfl rfl (fun _ found => tabled_insert _ _ _ _ (tabled_insert _ _ _ _ found)) rfl
  generalize (s.enterCalled ctx.program call values definition businessKey).1 = t at formed scopes variables rest queues
  obtain ⟨root, named, called, scopes⟩ := scopes
  obtain ⟨items, queued, writes, offered, clock⟩ := rest
  have fresh := scopes_fresh carried.1 (parent := call.scope) (element := call.element)
  have absent : s.scopeMap[call.scope.child call.element (.fresh s.issuing s.issueNext)]? = none := by
    cases found : s.scopeMap[call.scope.child call.element (.fresh s.issuing s.issueNext)]? with
    | none => rfl
    | some entry => exact absurd (carried.1.distinct.scopesKeyed _ _ found) (fresh entry (by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩))
  have grow : ∀ entry ∈ s.scopes, entry ∈ t.scopes := fun entry member => by
    rw [scopes_eq, scopes]; exact (mem_scopeList_insert_at carried.1.distinct.scopesKeyed named).mpr (.inr ⟨by rw [← scopes_eq]; exact member, fresh entry member⟩)
  have own : ∀ host, t.localScope? host = s.localScope? host := fun host => by
    have filtered : t.scopes.filter (fun entry => entry.occurrence == some host && entry.calledInstance.isNone) =
        s.scopes.filter (fun entry => entry.occurrence == some host && entry.calledInstance.isNone) := by
      rw [scopes_eq, scopes_eq, ← scopeList_filter_val, ← scopeList_filter_val, scopes]
      congr 1
      apply Std.ExtTreeMap.ext_getElem?
      intro key
      simp only [Std.ExtTreeMap.getElem?_filter', Std.ExtTreeMap.getElem?_insert]
      split
      · rename_i same
        rw [← Std.LawfulEqCmp.eq_of_compare same, absent]
        have none_ : root.calledInstance.isNone = false := by cases h : root.calledInstance <;> simp_all
        simp [Option.filter, none_]
      · rfl
    have read : ∀ u : State, OwnersIndexedBy u.owners u.scopeMap → u.localScope? host =
        ((u.scopes.filter (fun entry => entry.occurrence == some host && entry.calledInstance.isNone)).head?).map (·.id) := fun u indexed => by
      simp only [State.localScope?]
      rw [ownedBy_eq indexed, ← List.head?_filter, List.filter_filter]
      simp only [Bool.and_comm]
    rw [read t formed.owners, read s carried.1.owners, filtered]
  refine ⟨formed, carried.2.moved carried.1 formed writes offered clock (fun _ _ _ _ excused => excused.grows carried.1 formed grow items queued) (fun item inside => ?_) (·.queues queues)⟩
  have old : item ∈ itemList s.openItems := items ▸ inside
  refine .inr ⟨old, by unfold homeScope State.ownScope; rw [own], fun over within => ?_⟩
  obtain ⟨entry, member, same⟩ := List.mem_map.mp (over_stands within carried.1 (home_stands carried.1 old))
  refine ⟨?_, variables over (same ▸ fresh entry member)⟩
  rw [← same, scopeOf?_of_mem carried.1.distinct.scopesKeyed member, scopeOf?_of_mem formed.distinct.scopesKeyed (grow entry member)]

theorem other_key (key : ItemKey) : ∃ g : ItemKey, key ≠ g := by
  cases found : key.ordinal with
  | committed n => exact ⟨{ key with ordinal := .committed (n + 1) }, fun same => by rw [same] at found; simp at found⟩
  | fresh unit index => exact ⟨{ key with ordinal := .committed 0 }, fun same => by rw [same] at found; cases found⟩

/-- **An interruption keeps the invariant**: withdrawing the host's boundaries and clearing inside go together (`Ctx.interruptInside`). A
firing that dooms what is left is left itself, since the interruption covers whatever a firing it takes would withdraw (`Taken.covers`). -/
theorem Upkept.interrupts {awaits : OpenItem → Prop} {le : Issue → Issue → Bool} {scope : ScopeOccurrenceId} {keep : List OccurrenceId}
    (kept : Upkept ctx awaits (Excused ctx) s) (formed : WellFormed ctx.program s) (present : scope ∈ scopeIds s)
    (bare : ∀ f ∈ itemList s.openItems, ∀ x ∈ itemList s.openItems, (itemCondition? ctx x).isSome = true → ∀ o, withdrawal ctx f = some (.host o) → x.id.occurrence ≠ o)
    (sole : s.calledRoot scope = false → ∀ o, (s.scopeOf? scope).bind (·.occurrence) = some o → ∀ entry ∈ s.ownedBy o, entry.id = scope)
    (empty : ∀ item ∈ itemList s.openItems, item.id.occurrence ∉ keep)
    (formedC : WellFormed ctx.program ((s.withdrawHost scope).clearInside le scope keep)) :
    Upkept ctx awaits (Excused ctx) ((s.withdrawHost scope).clearInside le scope keep) := by
  have cutU : Cut s (s.withdrawHost scope) := by
    rcases withdrawHost_cases s scope with same | ⟨host, same⟩ <;> rw [same]
    · exact .refl _
    · exact .disarm formed.rangeKeyed formed.attached host
  have formedU : WellFormed ctx.program (s.withdrawHost scope) := by
    rcases withdrawHost_cases s scope with same | ⟨host, same⟩ <;> rw [same]
    · exact formed
    · exact disarm_wellFormed formed host
  have cutW : Cut s ((Withdrawal.inside scope).withdrawFrom s) := .withdraw formed _
  have presentU : scope ∈ scopeIds (s.withdrawHost scope) := cut_scopes cutU ▸ present
  change WellFormed ctx.program ((s.withdrawHost scope).clearInside le scope keep) at formedC
  have cleared := clearInside_cleared (le := le) formedU presentU keep
  have log : Logged (s.withdrawHost scope) ((s.withdrawHost scope).clearInside le scope keep) ∧
      ((s.withdrawHost scope).clearInside le scope keep).logicalTimeMs = (s.withdrawHost scope).logicalTimeMs := by
    unfold State.clearInside State.recordCancelled; exact ⟨⟨rfl, rfl⟩, rfl⟩
  have alike : ((s.withdrawHost scope).clearInside le scope).scopeMap = ((s.withdrawHost scope).clearInside le scope keep).scopeMap ∧
      ((s.withdrawHost scope).clearInside le scope).owners = ((s.withdrawHost scope).clearInside le scope keep).owners := by
    unfold State.clearInside State.recordCancelled; exact ⟨rfl, rfl⟩
  have inert := fun g => Inert.clears (ctx := ctx) (le := le) formedU presentU g
  have left : ∀ {x}, x ∈ itemList ((Withdrawal.inside scope).withdrawFrom s).openItems ↔
      x ∈ itemList (s.withdrawHost scope).openItems ∧ x.scope ∉ (s.withdrawHost scope).inside scope := fun {x} => by
    show x ∈ itemList ((s.withdrawHost scope).withdrawInside scope).openItems ↔ _
    rw [withdrawInside_eq_of formedU.rangeKeyed]
    dsimp only
    constructor
    · intro inside
      obtain ⟨key, at_⟩ := mem_itemList.mp inside
      simp only [Std.ExtTreeMap.getElem?_filter'] at at_
      obtain ⟨old, stays⟩ := Option.filter_eq_some_iff.mp at_
      exact ⟨mem_itemList.mpr ⟨key, old⟩, by simpa using stays⟩
    · rintro ⟨inside, stays⟩
      obtain ⟨key, at_⟩ := mem_itemList.mp inside
      refine mem_itemList.mpr ⟨key, ?_⟩
      simp only [Std.ExtTreeMap.getElem?_filter']
      exact Option.filter_eq_some_iff.mpr ⟨at_, by simpa using stays⟩
  have back : ∀ {cut : State}, Cut s cut → ∀ x ∈ itemList cut.openItems, s.openItems[x.id]? = some x := fun {cut} cuts x inside => by
    obtain ⟨key, at_⟩ := mem_itemList.mp inside
    rcases cuts.items key with none_ | same
    · rw [none_] at at_; cases at_
    · have atS := same ▸ at_
      obtain rfl := formed.distinct.items _ _ atS
      exact atS
  have outer : ∀ x ∈ itemList ((s.withdrawHost scope).clearInside le scope keep).openItems,
      x ∈ itemList (s.withdrawHost scope).openItems ∧ x.scope ∉ (s.withdrawHost scope).inside scope := fun x inside =>
    have ⟨old, away⟩ := (cleared.items x).mp inside
    ⟨old, fun within => away.elim (fun out => out ((inside_iff formedU presentU _).mp within)) (empty x (mem_itemList.mpr ⟨_, back cutU x old⟩))⟩
  have spared : ∀ x ∈ itemList ((s.withdrawHost scope).clearInside le scope keep).openItems, x ∈ itemList s.openItems ∧ ¬ Taken s x (.inside scope) := fun x inside => by
    have there := left.mpr (outer x inside)
    have atS := back cutW x there
    refine ⟨mem_itemList.mpr ⟨_, atS⟩, fun struck => ?_⟩
    have none_ := (taken_iff formed atS (.inside scope)).mpr struck
    obtain ⟨key, at_⟩ := mem_itemList.mp there
    have named : x.id = key := by
      rcases cutW.items key with gone | same
      · rw [gone] at at_; cases at_
      · exact formed.distinct.items _ _ (same ▸ at_)
    rw [named, at_] at none_; cases none_
  have stays : ∀ f ∈ itemList s.openItems, ¬ Taken s f (.inside scope) → f ∈ itemList ((Withdrawal.inside scope).withdrawFrom s).openItems := fun f inside free => by
    obtain ⟨_, at_⟩ := mem_itemList.mp inside
    obtain rfl := formed.distinct.items _ _ at_
    rcases cutW.items f.id with none_ | same
    · exact absurd ((taken_iff formed at_ (.inside scope)).mp none_) free
    · exact mem_itemList.mpr ⟨_, same.trans at_⟩
  have upward : ∀ {a b : ScopeOccurrenceId}, Within s a b → Within (s.withdrawHost scope) a b := fun within =>
    within.grow fun entry member => by rw [scopes_congr cutU.scopes]; exact member
  refine kept.moved formed formedC (log.1.1.trans cutU.log.1) (log.1.2.trans cutU.log.2) (log.2.trans cutU.clock) (fun x inside conditional condition excused => ?_) (fun x inside => .inr ?_) (cutU.shrinks.trans (clear_shrinks formedU presentU keep)).sorts
  · obtain ⟨old, free⟩ := spared x inside
    have inW := left.mpr (outer x inside)
    have here : x ∈ itemList ((s.withdrawHost scope).clearInside le scope).openItems := by
      refine (((clearInside_cleared (le := le) formedU presentU []).items x).mpr ⟨(outer x inside).1, .inl fun within => (outer x inside).2 ((inside_iff formedU presentU _).mpr within)⟩)
    rcases excused with ⟨key, write, may, queued, f, withdraw, stored, withdraws, struck⟩ | waits
    · have openF : f ∈ itemList s.openItems := mem_itemList.mpr ⟨_, stored⟩
      obtain rfl : f.id = key := formed.distinct.items _ _ stored
      have freeF : ¬ Taken s f (.inside scope) := fun taken => free (taken.covers formed openF old withdraws (.inr (.inr ⟨scope, rfl⟩))
        (fun o is => bare f openF x old condition o (is ▸ withdraws)) (fun o is => nomatch is) (fun a is => by cases is; exact sole) struck)
      have inWF := stays f openF freeF
      obtain ⟨g, other⟩ := other_key f.id
      have keptF := (inert g).keeps f inWF other
      have openC : f ∈ itemList ((s.withdrawHost scope).clearInside le scope keep).openItems :=
        (cleared.items f).mpr ⟨(left.mp inWF).1, .inl fun within => (left.mp inWF).2 ((inside_iff formedU presentU _).mpr within)⟩
      have atC : ((s.withdrawHost scope).clearInside le scope keep).openItems[f.id]? = some f := by
        obtain ⟨_, at_⟩ := mem_itemList.mp openC
        obtain rfl := formedC.distinct.items _ _ at_; exact at_
      refine .inl ⟨f.id, write, may, ?_, f, withdraw, atC, withdraws, ?_⟩
      · rw [cleared.signals, cutU.queued]; exact queued
      · exact ((inert g).region f inWF other withdraw withdraws x here inW conditional (struck.congr cutW.scopes cutW.owners rfl rfl rfl)).congr
          alike.1.symm alike.2.symm rfl rfl rfl
    · refine .inr (waits.congr rfl rfl (fun root => ?_) fun request queued => by rw [cleared.signals, cutU.queued]; exact queued)
      rw [calledRoot_same alike.1.symm]
      exact (inert x.id).called x here inW conditional (by
        show ((Withdrawal.inside scope).withdrawFrom s).calledRoot x.scope = true
        rw [calledRoot_same cutW.scopes]; exact root)
  · obtain ⟨old, away⟩ := outer x inside
    obtain ⟨home, above⟩ := clears_home (le := le) formedU formedC presentU old away
    have homeU : homeScope (s.withdrawHost scope) x = homeScope s x := by
      unfold homeScope State.ownScope State.localScope? State.ownedBy; rw [cutU.scopes, cutU.owners]
    refine ⟨(spared x inside).1, home.trans homeU, fun over within => ?_⟩
    obtain ⟨found, values⟩ := above over (homeU ▸ upward within)
    exact ⟨found.trans (scopeOf?_congr cutU.scopes over), values.trans (by rw [cutU.variables])⟩

/-- What still stands lies below what it lay below. -/
theorem inside_onto (keyed : ScopesKeyed s.scopeMap) (keyedT : ScopesKeyed t.scopeMap) {x r : ScopeOccurrenceId} (there : x ∈ scopeIds t) (within : x ∈ s.inside r) :
    x ∈ t.inside r := by
  rcases (mem_inside ..).mp within with same | below
  · exact (mem_inside ..).mpr (.inl same)
  · obtain ⟨entry, -, named, under⟩ := (mem_nestedKeys_scopes keyed _ _).mp below
    obtain ⟨entry', member', named'⟩ := List.mem_map.mp there
    exact (mem_inside ..).mpr (.inr ((mem_nestedKeys_scopes keyedT _ _).mpr ⟨entry', member', named', under⟩))

/-- **Leaving a scope occurrence nothing owns keeps the invariant**, a loop's instance: whatever a firing in it would have withdrawn lies in
it too, since no host outside owns it. -/
theorem Carried.leaves {le : Issue → Issue → Bool} {scope : ScopeOccurrenceId} (carried : Carried awaits ctx s) (present : scope ∈ scopeIds s)
    (unowned : (s.scopeOf? scope).bind (·.occurrence) = none)
    (apart : ∀ id, (ctx.program.element? id).isSome = true → ctx.program.boundary? id = none)
    (formedT : WellFormed ctx.program (s.leaveScope le scope)) : Carried awaits ctx (s.leaveScope le scope) := by
  have formed := carried.1
  have keyed := formed.distinct.scopesKeyed
  have keyedT := formedT.distinct.scopesKeyed
  have left := leaveScope_left (le := le) formed present
  have fewer := (leaveScope_scopes_sublist (le := le) s scope).trans (clearInside_shrinks (le := le) s scope []).1
  have log : (s.leaveScope le scope).writes = s.writes ∧ (s.leaveScope le scope).draft.offered = s.draft.offered ∧
      (s.leaveScope le scope).logicalTimeMs = s.logicalTimeMs := by
    unfold State.leaveScope State.clearInside State.recordCancelled; exact ⟨rfl, rfl, rfl⟩
  have outer : ∀ x ∈ itemList (s.leaveScope le scope).openItems, x ∈ itemList s.openItems ∧ x.scope ∉ s.inside scope := fun x inside =>
    have ⟨old, away⟩ := (left.items x).mp inside
    ⟨old, fun within => away ((inside_iff formed present _).mp within)⟩
  have hostless : ∀ {entry : ScopeOccurrence} {o}, entry ∈ s.scopes → entry.occurrence = some o → entry.id ≠ scope := fun {entry o} member owns same => by
    rw [← same, scopeOf?_of_mem keyed member, Option.bind_some, owns] at unowned; cases unowned
  refine ⟨formedT, carried.2.leaves formed formedT left fewer log.1 log.2.1 log.2.2 (fun x inside conditional condition excused => ?_) (fun x open_ away within => ?_) (leave_shrinks formed present).sorts⟩
  · obtain ⟨old, away⟩ := outer x inside
    have thereX := formedT.owned.itemScopes x inside
    have stands : ∀ {entry}, entry ∈ s.scopes → entry.id ∉ s.inside scope → entry ∈ (s.leaveScope le scope).scopes := fun member outside =>
      (left.scopes _).mpr ⟨member, fun within => outside ((inside_iff formed present _).mpr within)⟩
    have found : ∀ {entry}, entry ∈ (s.leaveScope le scope).scopes → (s.leaveScope le scope).scopeOf? entry.id = s.scopeOf? entry.id := fun {entry} member => by
      rw [scopeOf?_of_mem keyedT member, scopeOf?_of_mem keyed ((left.scopes _).mp member).1]
    rcases excused with ⟨key, write, may, queued, f, withdraw, stored, withdraws, struck⟩ | waits
    · have openF : f ∈ itemList s.openItems := mem_itemList.mpr ⟨_, stored⟩
      obtain rfl : f.id = key := formed.distinct.items _ _ stored
      have awayF : f.scope ∉ s.inside scope := fun within => by
        have gone : Taken s f (.inside scope) := Or.inl within
        rcases gone.covers formed openF old withdraws (.inr (.inr ⟨scope, rfl⟩))
          (fun o is => (hungOn formed).bare formed apart openF old condition (is ▸ withdraws)) (fun o is => nomatch is)
          (fun a is _ o owns => by cases is; rw [unowned] at owns; cases owns) struck with lies | ⟨-, o, owns, -⟩
        · exact away lies
        · rw [unowned] at owns; cases owns
      have openT : f ∈ itemList (s.leaveScope le scope).openItems := (left.items f).mpr ⟨openF, fun within => awayF ((inside_iff formed present _).mpr within)⟩
      have atT : (s.leaveScope le scope).openItems[f.id]? = some f := by
        obtain ⟨_, at_⟩ := mem_itemList.mp openT
        obtain rfl := formedT.distinct.items _ _ at_; exact at_
      refine .inl ⟨f.id, write, may, by rw [left.signals]; exact queued, f, withdraw, atT, withdraws, ?_⟩
      cases withdraw with
      | arms gateway => exact struck
      | host o =>
        refine struck.imp_right fun h => h.imp_right fun ⟨entry, owned, lies⟩ => ⟨entry, ?_, inside_onto keyed keyedT thereX lies⟩
        have own := mem_ownedBy owned
        rw [ownedBy_eq formedT.owners]
        exact List.mem_filter.mpr ⟨stands own.1 fun within => away (inside_trans keyed within lies), by simp [own.2]⟩
      | inside region =>
        have same : region = f.scope := by rcases withdrawal_of withdraws with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ <;> cases h; rfl
        subst same
        obtain ⟨entry, member, named⟩ := List.mem_map.mp (formedT.owned.itemScopes f openT)
        rw [← named] at struck ⊢
        exact struck.imp (inside_onto keyed keyedT thereX) fun ⟨called, rest⟩ =>
          ⟨by rw [calledRoot_eq, found member, ← calledRoot_eq]; exact called, by rw [found member]; exact rest⟩
    · refine .inr (waits.congr rfl rfl (fun root => ?_) fun request queued => by rw [left.signals]; exact queued)
      obtain ⟨entry, member, named⟩ := List.mem_map.mp thereX
      rw [calledRoot_eq] at root ⊢
      rw [← named, found member, named]; exact root
  · have awayS : x.scope ∉ s.inside scope := fun lies => away ((inside_iff formed present _).mp lies)
    have lies := (inside_iff formed present _).mpr within
    cases home : s.localScope? (homeOwner x) with
    | none =>
      have here : homeScope s x = x.scope := by unfold homeScope State.ownScope; rw [home]; rfl
      exact awayS (here ▸ lies)
    | some id =>
      have here : homeScope s x = id := by unfold homeScope State.ownScope; rw [home]; rfl
      obtain ⟨entry, ⟨member, owns, -⟩, rfl⟩ := localScope?_owned home
      refine owned_outside formed present open_ awayS member owns (by unfold homeOwner; cases hangs : x.attachedTo <;> simp) ⟨here ▸ within, hostless member owns⟩

theorem innerStart_calm (names : ∀ element ∈ ctx.program.elements, ctx.program.element? element.header.id = some element) {scope start : ElementId} {payload : ScopePayload}
    (chosen : Feature.Scopes.innerStart? ctx scope payload = some start) : ¬ Terminates ctx start := by
  unfold Feature.Scopes.innerStart? at chosen
  obtain ⟨⟨header, typed⟩, found, rfl⟩ := Option.map_eq_some_iff.mp chosen
  have member : (header, typed) ∈ (ctx.program.children (some scope)).filterMap Element.start? := by
    split at found <;> exact List.mem_of_find?_eq_some found
  obtain ⟨child, inside, started⟩ := List.mem_filterMap.mp member
  refine unterminated_start ?_
  rw [show header.id = child.header.id from (congrArg Header.id (Laws.Step.start?_header started)).symm, names child (List.mem_filter.mp inside).1, Option.bind_some, started]; rfl

/-- The start a Scope stands its job for is a start Event. -/
theorem standingScopeStart_calm (names : ∀ element ∈ ctx.program.elements, ctx.program.element? element.header.id = some element) {scope start : ElementId}
    (stands : ctx.program.standingScopeStart? scope = some start) : ¬ Terminates ctx start := by
  unfold Program.standingScopeStart? at stands
  obtain ⟨child, inside, made⟩ := List.exists_of_findSome?_eq_some stands
  obtain ⟨⟨header, payload⟩, started, made⟩ := Option.bind_eq_some_iff.mp made
  dsimp only at made
  split at made <;> cases made
  refine unterminated_start ?_
  rw [show header.id = child.header.id from (congrArg Header.id (Laws.Step.start?_header started)).symm, names child (List.mem_filter.mp inside).1, Option.bind_some, started]; rfl

theorem implicitStart_calm (names : ∀ element ∈ ctx.program.elements, ctx.program.element? element.header.id = some element) {scope : ElementId} {begun : List ElementId}
    (ran : Feature.Scopes.implicitStart ctx scope = .ok begun) : ∀ element ∈ begun, ¬ Terminates ctx element := by
  unfold Feature.Scopes.implicitStart at ran
  suffices walk : ∀ (children : List Element) (_ : ∀ child ∈ children, child ∈ ctx.program.elements) (one two : List ElementId), (∀ element ∈ one, ¬ Terminates ctx element) →
      children.foldlM (fun begun child => if !child.beginsImplicitly then .ok begun
        else if child.activity?.isSome || child.scope?.isSome then .ok (begun ++ [child.header.id])
        else .error (.unsupported "scope-implicit-start")) one = (.ok two : Except Failure _) → ∀ element ∈ two, ¬ Terminates ctx element from
    walk _ (fun child inside => (List.mem_filter.mp inside).1) [] begun nofun ran
  intro children
  induction children with
  | nil => intro _ one two calm ran; cases ran; exact calm
  | cons child rest next =>
    intro inside one two calm ran
    rw [List.foldlM_cons] at ran
    obtain ⟨mid, first, ran⟩ := Laws.ok_bind ran
    refine next (fun other there => inside other (.tail _ there)) mid two ?_ ran
    split at first
    · cases first; exact calm
    · split at first <;> cases first
      rename_i typed
      intro element among
      rcases List.mem_append.mp among with old | new
      · exact calm element old
      · obtain rfl := List.mem_singleton.mp new
        refine unterminated_of ?_
        rw [names child (inside child (.head _))]
        cases child <;> simp_all [Element.activity?, Element.scope?, Element.event?]

/-- **The job of an element that is no Terminate End, stood in the lane.** -/
theorem standBefore_carried (flow : Laws.Flow.FlowOps ctx.program (WellFormed ctx.program)) {element : ElementId} {incoming : Option FlowId} {scope : ScopeOccurrenceId}
    (carried : Carried awaits ctx s) (stands : ∃ entry ∈ s.scopes, entry.id = scope) (ends : ∀ to, incoming = some to → ctx.program.target? to = some element)
    (calm : ¬ Terminates ctx element) (ran : Feature.Flow.standBefore ctx element incoming scope s = .ok t) : Carried awaits ctx t :=
  Laws.Flow.standBefore_opens (inv := Carried awaits ctx) (fun u dueMs priority held standing declared =>
    held.job _ element standing none (fun _ => calm) (flow.openBefore u element scope incoming dueMs priority held.1 standing declared ends)) carried stands ran

/-- **A Scope's behaviour only queues begins** (`Feature.Scopes.behaveSubProcess`). -/
theorem behaveSubProcess_carried {header : Header} {payload : ScopePayload} {entry : ScopeEntry} {scope : ScopeOccurrenceId}
    (names : ∀ element ∈ ctx.program.elements, ctx.program.element? element.header.id = some element) (inner : ∀ id, entry.inner = some id → ¬ Terminates ctx id.element) (carried : Carried awaits ctx s) (formed : WellFormed ctx.program t) (ran : Feature.Scopes.behaveSubProcess ctx header payload entry scope s = .ok t) :
    Carried awaits ctx t := by
  refine ⟨formed, ?_⟩
  have folded : ∀ (begun : List ElementId) (_ : ∀ element ∈ begun, ¬ Terminates ctx element) (u : State), Upkept ctx awaits (Excused ctx) u →
      Upkept ctx awaits (Excused ctx)
        (begun.foldl (fun state element => state.signal (.begin { element, scope })) u) := by
    intro begun
    induction begun with
    | nil => exact fun _ _ kept => kept
    | cons first rest ih => exact fun calm u kept => ih (fun element inside => calm element (.tail _ inside)) _ (kept.signal (.begins (calm first (.head _)) nofun))
  unfold Feature.Scopes.behaveSubProcess at ran
  split at ran
  · rename_i start chosen
    cases ran
    exact carried.2.signal (.begins (innerStart_calm names chosen) inner)
  · simp only [bind, Except.bind] at ran
    split at ran
    · cases ran
    · split at ran
      · cases ran
      · cases ran; rename_i begun; exact folded _ (implicitStart_calm names (by assumption)) _ carried.2

/-- `Upkept.entered` where the entered occurrence's items are awaited. -/
theorem Upkept.entersHost {awaits : OpenItem → Prop} {frame : Bool} (kept : Upkept ctx awaits (Excused ctx) s) (formed : WellFormed ctx.program s)
    (element : ElementId) {parent : ScopeOccurrenceId} (locals : List (String × Value)) {owner : OccurrenceId}
    (hangs : ∀ item ∈ itemList s.openItems, homeOwner item = owner → awaits item)
    (formedT : WellFormed ctx.program (s.enterScope element parent locals (some owner) frame).1) :
    Upkept ctx awaits (Excused ctx) (s.enterScope element parent locals (some owner) frame).1 := by
  have grow : ∀ entry ∈ s.scopes, entry ∈ (s.enterScope element parent locals (some owner) frame).1.scopes := fun entry member => by
    rw [enterScope_eq]; dsimp only
    rw [scopes_eq]; dsimp only
    refine (mem_scopeList_insert_at formed.distinct.scopesKeyed (k := parent.child element (.fresh s.issuing s.issueNext)) rfl).mpr (.inr ⟨?_, ?_⟩)
    · rw [← scopes_eq]; exact member
    · exact scopes_fresh formed entry member
  exact kept.entered formed element locals formedT (fun item inside same => hangs item inside (Option.some.inj same).symm)
    fun _ excused => excused.grows formed formedT grow (by rw [enterScope_eq]) (by rw [enterScope_eq]; rfl)

/-- **An occurrence nothing hangs on is held**, which touches no condition. -/
theorem hold_rekinds {host : Occurrence} (unhung : Unhung s host.id) : Rekinds s (s.hold host) ∧ (s.hold host).openItems = s.openItems := by
  rw [Laws.Hooks.hold_eq, putHeld_eq]
  refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl s).items⟩,
    fun _ => .inl, fun _ => .inl, fun _ found => found, fun item inside => ⟨item, inside, .refl item⟩, fun id entry there => ?_, rfl⟩, rfl⟩
  dsimp only at there
  rw [Std.ExtTreeMap.getElem?_insert] at there
  split at there
  · rename_i is
    cases there
    exact .inr ⟨Std.LawfulEqCmp.eq_of_compare is ▸ unhung, rfl⟩
  · exact .inl ⟨entry, there, fun none_ => none_⟩

/-- Entering a Scope's occurrence, or waiting where an input is not there yet. -/
theorem enter_carried {header : Header} {payload : ScopePayload} {occurrence : Occurrence} {result : Option ScopeOccurrenceId}
    {unavailable : Except Failure (State × Option ScopeOccurrenceId)} (carried : Carried awaits ctx s)
    (hangs : result.isSome = true → ∀ item ∈ itemList s.openItems, homeOwner item = occurrence.id → awaits item) (formed : WellFormed ctx.program t)
    (waits : unavailable = .ok (t, result) → Carried awaits ctx t ∧ result = none)
    (ran : Feature.Scopes.enter ctx header payload occurrence unavailable s = .ok (t, result)) :
    Carried awaits ctx t ∧ ∀ scope, result = some scope → (∀ item ∈ itemList t.openItems, item ∈ itemList s.openItems ∧ item.scope ≠ scope) ∧
      t.slots.heldMap = s.slots.heldMap := by
  unfold Feature.Scopes.enter at ran
  simp only [bind, Except.bind] at ran
  split at ran
  · cases ran
  · split at ran
    · rename_i locals _
      cases ran
      have recorded : Carried awaits ctx (s.recordOwned occurrence locals) :=
        carried.journal (by unfold State.recordOwned; exact recordWrites_wellFormed carried.1 _) (by
          unfold State.recordOwned; rw [recordWrites_eq]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl s).items⟩, .same rfl rfl rfl rfl⟩)
          (by unfold State.recordOwned; rw [recordWrites_eq])
      have same : (s.recordOwned occurrence locals).openItems = s.openItems := by unfold State.recordOwned; rw [recordWrites_eq]
      refine ⟨⟨formed, recorded.2.entersHost recorded.1 header.id locals (fun item inside => hangs rfl item (same ▸ inside)) formed⟩, fun scope some_ => ⟨fun item inside => ?_, by rw [enterScope_eq]; unfold State.recordOwned; rw [recordWrites_eq]⟩⟩
      rw [enterScope_eq] at inside some_
      have old : item ∈ itemList (s.recordOwned occurrence locals).openItems := inside
      refine ⟨same ▸ old, fun lies => ?_⟩
      obtain ⟨entry, member, named⟩ := List.mem_map.mp (recorded.1.owned.itemScopes item old)
      exact scopes_fresh (parent := occurrence.scope) (element := header.id) recorded.1 entry member (named.trans (lies.trans (Option.some.inj some_).symm))
    · obtain ⟨carriedT, none_⟩ := waits ran
      exact ⟨carriedT, fun _ some_ => by rw [none_] at some_; cases some_⟩

/-- A reservation a begin may name holds no open item. -/
theorem endable_startable {scope : ScopeOccurrenceId} {id : OccurrenceId} (formed : WellFormed ctx.program s) (ready : Laws.State.Startable s scope id) : Endable ctx s id :=
  ⟨fun unit index fresh => by rw [ready.1.2.2.2 unit index fresh]; rfl, fun item inside own => by
    obtain ⟨occurrence, stands, named, -⟩ := formed.owned.itemOccurrences item inside
    exact absurd own ((ready.2 occurrence stands (named.trans own)).2.1 item inside).1⟩

/-- **`Hooks.enterSubProcess` keeps the invariant.** Of the begun occurrence it asks that what hangs on it is awaited where it is entered, and of the interrupted scope
occurrence that its owner, a Sub-Process, owns no other. -/
theorem enterSubProcess_carried {header : Header} {payload : ScopePayload} {occurrence : Occurrence} {entry : ScopeEntry}
    {result : Option ScopeOccurrenceId} (ops : Laws.Scopes.ScopesOps ctx.program (WellFormed ctx.program)) (carried : Carried awaits ctx s)
    (member : occurrence ∈ s.occurrences) (begun : occurrence.begun = true) (named : header.id = occurrence.element)
    (unowned : Laws.Flow.OwnsNone s occurrence.id)
    (ready : ∀ id ∈ entry.inner.toList, Laws.State.Beginnable s occurrence.scope id ∧ Laws.State.Unclaimed s id ∧
      ∀ found ∈ s.occurrences, found.id = id → found.scope = occurrence.scope)
    (hangs : result.isSome = true → ∀ item ∈ itemList s.openItems, homeOwner item = occurrence.id → awaits item)
    (clean : Unhung s occurrence.id) (empty : ∀ item ∈ itemList s.openItems, item.id.occurrence ∉ occurrence.id :: entry.inner.toList)
    (apart : ∀ id, (ctx.program.element? id).isSome = true → ctx.program.boundary? id = none)
    (sole : s.calledRoot occurrence.scope = false → ∀ o, (s.scopeOf? occurrence.scope).bind (·.occurrence) = some o →
      ∀ entry ∈ s.ownedBy o, entry.id = occurrence.scope)
    (ran : Feature.Scopes.enterSubProcess ctx header payload occurrence entry s = .ok (t, result)) :
    Carried awaits ctx t ∧ ∀ scope, result = some scope → (∀ item ∈ itemList t.openItems, item ∈ itemList s.openItems ∧ item.scope ≠ scope) ∧
      ∀ id : OccurrenceId, s.slots.heldMap[id]? = none → t.slots.heldMap[id]? = none := by
  have formed : WellFormed ctx.program t := (Laws.Scopes.enterSubProcess_keeps ops carried.1 member begun named unowned ready ran).1
  have holds : ∀ {b : State}, Carried awaits ctx b → (∀ item ∈ itemList b.openItems, item ∈ itemList s.openItems) → WellFormed ctx.program (b.hold occurrence) →
      Carried awaits ctx (b.hold occurrence) := fun {b} kept old formed =>
    have held := hold_rekinds (s := b) fun item inside => clean item (old item inside)
    kept.journal formed held.1 held.2
  have waits : ∀ {b : State}, Carried awaits ctx b → (Except.ok (Feature.Scopes.heldStart occurrence entry.inner b, none) : Except Failure (State × Option ScopeOccurrenceId)) = .ok (t, result) →
      occurrence ∈ b.occurrences → Shrinks s b → Carried awaits ctx t ∧ result = none := fun {b} kept same inside less => by
    cases same
    refine ⟨?_, rfl⟩
    have held := holds kept less.items (ops.hold _ _ kept.1 inside begun)
    unfold Feature.Scopes.heldStart at formed ⊢
    split at formed
    · rename_i reserved is
      refine held.signal (.cancel ?_) formed
      have may := less.ends (endable_startable carried.1 (ready reserved (by rw [is]; exact .head _)).1.1)
      exact may.same (by rw [Laws.Hooks.hold_eq, putHeld_eq]) (by rw [Laws.Hooks.hold_eq, putHeld_eq])
    · exact held
  have same_held : (Carried awaits ctx t ∧ ∀ scope, result = some scope → (∀ item ∈ itemList t.openItems, item ∈ itemList s.openItems ∧ item.scope ≠ scope) ∧
      t.slots.heldMap = s.slots.heldMap) → Carried awaits ctx t ∧ ∀ scope, result = some scope →
        (∀ item ∈ itemList t.openItems, item ∈ itemList s.openItems ∧ item.scope ≠ scope) ∧ ∀ id : OccurrenceId, s.slots.heldMap[id]? = none → t.slots.heldMap[id]? = none :=
    fun entered => ⟨entered.1, fun scope some_ => ⟨(entered.2 scope some_).1, fun _ none_ => by rw [(entered.2 scope some_).2]; exact none_⟩⟩
  unfold Feature.Scopes.enterSubProcess at ran
  split at ran
  · exact same_held (enter_carried carried hangs formed (fun same => by cases same; exact ⟨holds carried (fun _ inside => inside) formed, rfl⟩) ran)
  · exact same_held (enter_carried carried hangs formed (fun same => by cases same; exact ⟨holds carried (fun _ inside => inside) formed, rfl⟩) ran)
  · split at ran
    · cases ran
    · split at ran
      · cases ran
      · rename_i interrupting _
        dsimp only at ran
        cases clears : (interrupting && !ctx.program.standsParent header.id)
        · rw [clears] at ran
          exact same_held (enter_carried carried hangs formed (fun same => waits carried same member (.refl s)) ran)
        · rw [clears] at ran
          rw [Laws.Hooks.interruptInside_eq] at ran
          dsimp only at ran
          obtain ⟨wHolds, wMember, wReady, wSub⟩ := Laws.Scopes.withdrawHost_keeps (scope := occurrence.scope) ops carried.1 member begun ready
          obtain ⟨cleared, stays, -⟩ := ops.clear ctx.positionLe _ occurrence entry.inner wHolds wMember begun wReady
          have present : occurrence.scope ∈ scopeIds s := carried.1.owned.occurrenceScopes occurrence member
          have kept : Carried awaits ctx ((s.withdrawHost occurrence.scope).clearInside ctx.positionLe occurrence.scope (occurrence.id :: entry.inner.toList)) :=
            ⟨cleared, carried.2.interrupts carried.1 present (fun f openF x openX condition _ kind => (hungOn carried.1).bare carried.1 apart openF openX condition kind)
              sole empty cleared⟩
          have less : Shrinks s ((s.withdrawHost occurrence.scope).clearInside ctx.positionLe occurrence.scope (occurrence.id :: entry.inner.toList)) := by
            obtain ⟨cut, formedH⟩ := withdrawHost_cut carried.1 occurrence.scope
            exact cut.shrinks.trans (clear_shrinks formedH (cut_scopes cut ▸ present) _)
          have fewer : ∀ item ∈ itemList ((s.withdrawHost occurrence.scope).clearInside ctx.positionLe occurrence.scope (occurrence.id :: entry.inner.toList)).openItems,
              item ∈ itemList s.openItems := fun item inside => by
            have old := ((clearInside_cleared (le := ctx.positionLe) wHolds (by
              rcases withdrawHost_cases s occurrence.scope with same | ⟨host, same⟩ <;> rw [same]
              · exact present
              · rw [disarm_def]; exact present) _).items item).mp inside |>.1
            rcases withdrawHost_cases s occurrence.scope with same | ⟨host, same⟩ <;> rw [same] at old
            · exact old
            · obtain ⟨key, at_⟩ := mem_itemList.mp old
              rcases (Cut.disarm carried.1.rangeKeyed carried.1.attached host).items key with none_ | here
              · rw [none_] at at_; cases at_
              · exact mem_itemList.mpr ⟨key, here ▸ at_⟩
          generalize (s.withdrawHost occurrence.scope).clearInside ctx.positionLe occurrence.scope (occurrence.id :: entry.inner.toList) = c at ran cleared stays kept fewer less
          have marked : ∀ (b : State), b = c ∨ b = c.interrupt occurrence.scope → Carried awaits ctx b ∧ b.openItems = c.openItems ∧ b.occurrences = c.occurrences := fun b same => by
            rcases same with rfl | rfl
            · exact ⟨kept, rfl, rfl⟩
            · refine ⟨kept.journal (ops.interrupt _ _ cleared |> fun h => by rw [interrupt_eq]; exact h) ?_ ?_, ?_, ?_⟩ <;> rw [interrupt_eq]
              · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl c).items⟩, .same rfl rfl rfl rfl⟩
          have recorded : ∀ (b d : State), Carried awaits ctx b → d = b ∨ d = b.handling entry.handled → Carried awaits ctx d ∧ d.openItems = b.openItems ∧ d.occurrences = b.occurrences := fun b d keptB same => by
            rcases same with rfl | rfl
            · exact ⟨keptB, rfl, rfl⟩
            · refine ⟨keptB.journal (ops.handling _ _ keptB.1 |> fun h => by rw [handling_eq]; exact h) ?_ ?_, ?_, ?_⟩ <;> rw [handling_eq]
              · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl b).items⟩, .same rfl rfl rfl rfl⟩
          have first := marked (if ctx.interruptedEnds = true then c.interrupt occurrence.scope else c) (by split <;> simp)
          have second := recorded _ (if ctx.interruptionEndsInstance occurrence.scope = true then
            (if ctx.interruptedEnds = true then c.interrupt occurrence.scope else c).handling entry.handled
              else if ctx.interruptedEnds = true then c.interrupt occurrence.scope else c) first.1 (by split <;> simp)
          have marks : Shrinks s (if ctx.interruptionEndsInstance occurrence.scope = true then
            (if ctx.interruptedEnds = true then c.interrupt occurrence.scope else c).handling entry.handled
              else if ctx.interruptedEnds = true then c.interrupt occurrence.scope else c) := by
            repeat' split
            all_goals try rw [handling_eq]
            all_goals try rw [interrupt_eq]
            all_goals exact ⟨less.signals, less.tokens, less.issued, less.items, less.held, less.lasting⟩
          obtain ⟨kept', opens⟩ := enter_carried second.1 (fun some_ item inside => hangs some_ item (fewer item (first.2.1 ▸ second.2.1 ▸ inside))) formed
            (fun same => waits second.1 same (second.2.2 ▸ first.2.2 ▸ stays) marks) ran
          exact ⟨kept', fun scope some_ => ⟨fun item inside => ((opens scope some_).1 item inside).imp_left fun old => fewer item (first.2.1 ▸ second.2.1 ▸ old),
            fun id none_ => by rw [(opens scope some_).2]; exact marks.held.absent none_⟩⟩

/-- **An idle Scope's end only queues signals** (`Feature.Scopes.completeScope`). -/
theorem completeScope_carried {header : Header} {payload : ScopePayload} {scope : ScopeOccurrence} {owner : Occurrence}
    (carried : Carried awaits ctx s) (may : Endable ctx s owner.id) (formed : WellFormed ctx.program t) (ran : Feature.Scopes.completeScope ctx header payload scope owner s = .ok t) :
    Carried awaits ctx t := by
  refine ⟨formed, ?_⟩
  unfold Feature.Scopes.completeScope at ran
  dsimp only at ran
  split at ran
  · cases ran; exact (carried.2.signal (.complete may)).signal (.plain (by split <;> trivial))
  · cases ran; exact carried.2.signal (.complete may)

/-- An item that waits for no variable, put up for a reservation just made. -/
theorem Carried.stood (carried : Carried awaits ctx s) (element : ElementId) {scope : ScopeOccurrenceId} (stands : scope ∈ scopeIds s) (role : ActivationRole)
    (continuation : Continuation) {item : OpenItem} {held : Occurrence} {next : Nat} {table : _}
    (own : item.id.occurrence = (s.reserve element scope role continuation).2.id) (plain : item.kind.view.conditional = none)
    (room : Room ctx s item.kind item.element item.scope item.site) (calm : ∀ detail, item.kind = .job detail → Reruns detail.phase → ¬ Terminates ctx item.element)
    (grow : ∀ issue : Issue, ((s.reserve element scope role continuation).1.issued[issue]?).isSome = true → (table[issue]?).isSome = true)
    (shape : t = State.putItem { (s.reserve element scope role continuation).1 with issueNext := next, issued := table } item held)
    (formed : WellFormed ctx.program t) : Carried awaits ctx t := by
  subst shape
  have ready := Ready.of_formed carried.1
  have reserves := reserve_reserves s element scope role continuation none
  have kept : (s.reserve element scope role continuation).1.owners = s.owners ∧ (s.reserve element scope role continuation).1.logicalTimeMs = s.logicalTimeMs ∧
      Logged s (s.reserve element scope role continuation).1 := ⟨rfl, rfl, rfl, rfl⟩
  have fresh : ¬ OccurrenceIssued s (s.reserve element scope role continuation).2.id := reserves.fresh ready.issuer (reserves.placed ▸ stands)
  have keyed : KeyedBy (s.reserve element scope role continuation).1.openItems := reserves.itemMap.1 ▸ ready.keyed
  have other : ∀ x ∈ itemList s.openItems, x.id ≠ item.id := fun x inside same => fresh (own ▸ same ▸ ready.issued x inside)
  refine carried.apart formed item.id (by rw [putItem_eq]; exact reserves.scopeMap) (by rw [putItem_eq]; exact kept.1) (by rw [putItem_eq]; exact reserves.variables)
    (by rw [putItem_eq]; exact kept.2.1) (by rw [putItem_eq]; exact kept.2.2) (fun signal inside => by rw [putItem_eq]; exact (reserves.signals ▸ inside : signal ∈ allSignals (s.reserve element scope role continuation).1))
    (fun x inside same => absurd same (other x inside)) (fun x inside apart => ?_) (fun x inside => ?_)
    fun sorts => sorts.puts ready.issuer element scope role continuation none own room calm grow
  · obtain ⟨_, at_⟩ := mem_itemList.mp inside
    obtain rfl := ready.keyed _ _ at_
    rw [putItem_eq]; dsimp only
    rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right fun same => apart (Std.LawfulEqCmp.eq_of_compare same).symm, reserves.itemMap.1]; exact at_
  · rw [putItem_eq] at inside
    rcases (mem_itemList_insert keyed).mp inside with rfl | ⟨old, -⟩
    · exact .inr plain
    · exact .inl (reserves.itemMap.1 ▸ old)

/-- Entering a scope occurrence no occurrence owns, a loop's instance. -/
theorem Carried.entersFree {frame : Bool} (carried : Carried awaits ctx s) (element : ElementId) {parent : ScopeOccurrenceId} (locals : List (String × Value))
    (formed : WellFormed ctx.program (s.enterScope element parent locals none frame).1) : Carried awaits ctx (s.enterScope element parent locals none frame).1 := by
  have grow : ∀ entry ∈ s.scopes, entry ∈ (s.enterScope element parent locals none frame).1.scopes := fun entry member => by
    rw [enterScope_eq]; dsimp only
    rw [scopes_eq]; dsimp only
    refine (mem_scopeList_insert_at carried.1.distinct.scopesKeyed (k := parent.child element (.fresh s.issuing s.issueNext)) rfl).mpr (.inr ⟨?_, ?_⟩)
    · rw [← scopes_eq]; exact member
    · exact scopes_fresh carried.1 entry member
  exact ⟨formed, carried.2.entered carried.1 element locals formed (fun _ _ same => nomatch same)
    fun _ excused => excused.grows carried.1 formed grow (by rw [enterScope_eq]) (by rw [enterScope_eq]; rfl)⟩

/-- A loop's slot record is nothing a condition reads. -/
theorem Carried.run (carried : Carried awaits ctx s) (next : MultiInstanceRun) (formed : WellFormed ctx.program (Feature.MultiInstance.setRun s next)) :
    Carried awaits ctx (Feature.MultiInstance.setRun s next) :=
  carried.journal formed (by rw [Laws.MultiInstance.setRun_eq]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl s).items⟩, .same rfl rfl rfl rfl⟩)
    (by rw [Laws.MultiInstance.setRun_eq])

/-- **A clearing with no signal queued keeps the invariant**, a Terminate End's: nothing is excused by a firing, so none is missed. With one
queued it would not: a condition on the host's boundary, which this clearing leaves, may be excused by a firing it takes. -/
theorem Carried.clearsQuiet {le : Issue → Issue → Bool} {scope : ScopeOccurrenceId} {keep : List OccurrenceId} (carried : Carried awaits ctx s)
    (present : scope ∈ scopeIds s) (quiet : allSignals s = []) (empty : ∀ item ∈ itemList s.openItems, item.id.occurrence ∉ keep)
    (formedC : WellFormed ctx.program (s.clearInside le scope keep)) : Carried awaits ctx (s.clearInside le scope keep) := by
  have cleared := clearInside_cleared (le := le) carried.1 present keep
  have log : (s.clearInside le scope keep).writes = s.writes ∧ (s.clearInside le scope keep).draft.offered = s.draft.offered ∧
      (s.clearInside le scope keep).logicalTimeMs = s.logicalTimeMs := by
    unfold State.clearInside State.recordCancelled; exact ⟨rfl, rfl, rfl⟩
  refine ⟨formedC, carried.2.moved carried.1 formedC log.1 log.2.1 log.2.2 (fun _ _ _ _ excused => absurd excused (Excused.quiet quiet)) (fun x inside => .inr ?_) (clear_shrinks carried.1 present keep).sorts⟩
  obtain ⟨old, away⟩ := (cleared.items x).mp inside
  have outside : x.scope ∉ s.inside scope := fun within => away.elim (fun out => out ((inside_iff carried.1 present _).mp within)) (empty x old)
  exact ⟨old, clears_home carried.1 formedC present old outside⟩

/-- **The start Event's record holds with the lane's invariant.** -/
theorem starts_carried (formed : Laws.Starts.StartsOps (WellFormed ctx.program)) : Laws.Starts.StartsOps (Carried awaits ctx) where
  complete s occurrence leave writes rule carried member begun none_ :=
    carried.signal (.complete (endable_begun carried.1 member begun)) (formed.complete s occurrence leave writes rule carried.1 member begun none_)

/-- **The join's record holds with the lane's invariant**: a join wait is no open item. -/
theorem join_carried {settled : State → OccurrenceId → Prop} (formed : Laws.Flow.JoinOps ctx.program (WellFormed ctx.program) settled)
    (may : ∀ {u : State} {id}, WellFormed ctx.program u → settled u id → Endable ctx u id) :
    Laws.Flow.JoinOps ctx.program (Carried awaits ctx) settled where
  park s waiting carried stands parked := carried.journal (formed.park s waiting carried.1 stands parked) (by
    rw [park_eq]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl s).items⟩, .same rfl rfl rfl rfl⟩) (by rw [park_eq])
  unpark s consumed carried := carried.journal (formed.unpark s consumed carried.1) (by
    rw [unpark_eq]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl s).items⟩, .same rfl rfl rfl rfl⟩) (by rw [unpark_eq])
  parked s waiting carried := formed.parked s waiting carried.1
  begun s occurrence carried := formed.begun s occurrence carried.1
  reparked := formed.reparked
  unparked := formed.unparked
  complete s id leave writes rule carried held offered := carried.signal (.complete (may carried.1 held)) (formed.complete s id leave writes rule carried.1 held (offered.mono fun _ h => h.1))
  completed := formed.completed
  keyed s occurrence carried := formed.keyed s occurrence carried.1
  elementKeyed s occurrence carried := formed.elementKeyed s occurrence carried.1

/-- An element that loops is an Activity or a Scope, no Terminate End. -/
theorem unterminated_looping {element : ElementId} {loop : MultiInstance} (loops : Laws.MultiInstance.LoopOf ctx.program element loop) : ¬ Terminates ctx element := by
  refine unterminated_of ?_
  unfold Laws.MultiInstance.LoopOf at loops
  cases found : ctx.program.element? element with
  | none => rfl
  | some is => rw [found] at loops; cases is <;> simp_all [Element.envelope?, Element.event?]

/-- **Multi-Instance's record holds with the lane's invariant**, where the profile holds no counter: a body's scope occurrence binds nothing, an
instance's scope occurrence is owned by none (`Laws.State.Placed`). A body's own entry is no part of it (`Laws.MultiInstance.BodyOps`): the
walk proves that entry itself (`beginBody_upkept`), where nothing hangs on the occurrence yet. -/
theorem multiInstance_carried (formed : Laws.MultiInstance.MultiInstanceOps ctx.program (WellFormed ctx.program) Laws.State.Settled)
    (apart : ∀ id, (ctx.program.element? id).isSome = true → ctx.program.boundary? id = none)
    (uncounted : ctx.program.options.multiInstanceCounters = .none) (ordered : ctx.program.options.branchSchedule = .orderInvariant) :
    Laws.MultiInstance.MultiInstanceOps ctx.program (Carried awaits ctx) Laws.State.Settled where
  bodies s run carried := formed.bodies s run carried.1
  placed s run carried := formed.placed s run carried.1
  coherent s run carried := formed.coherent s run carried.1
  complete s id leave writes rule carried held none_ := carried.signal (.complete (endable_of carried.1 held.1 held.2.1)) (formed.complete s id leave writes rule carried.1 held none_)
  stage s element scope body dueMs priority carried stands free held stages anchored := by
    have staged := formed.stage s element scope body dueMs priority carried.1 stands free held stages (anchored.mono fun _ h => h.1)
    refine ⟨carried.stood element stands .element (.multiInstance body) rfl (by dsimp only; exact created_plain (job_plain _) _ _) (.other trivial) (fun _ _ _ => ?_)
      (fun _ found => tabled_insert _ _ _ _ (tabled_insert _ _ _ _ found)) (openInstanceJob_eq s dueMs priority element scope body) staged.1, staged.2⟩
    exact unterminated_staged stages
  standAfter s run index scope writes priority carried member active stands anchored := by
    have stood := formed.standAfter s run index scope writes priority carried.1 member active stands (anchored.mono fun _ h => h.1)
    exact ⟨carried.run _ stood.1, (carried.run _ stood.1).stood run.element (by rw [Laws.MultiInstance.setRun_eq]; exact stands) .job (.multiInstance run.occurrence) rfl
      (by dsimp only; exact created_plain (job_plain _) _ _) (.other trivial) (fun _ is phase => by
        dsimp only at is
        obtain ⟨_, same, kept⟩ := created_job is
        cases same
        rw [← kept] at phase
        rcases phase with ⟨_, no⟩ | no <;> cases no)
      (fun _ found => tabled_insert _ _ _ _ (tabled_insert _ _ _ _ found))
      (openInstanceAfterJob_eq (Feature.MultiInstance.setRun s { run with awaiting := run.awaiting.insert index writes }) s.logicalTimeMs priority run.element scope run.occurrence) stood.2.1, stood.2.2⟩
  begun s occurrence carried := formed.begun s occurrence carried.1
  housed s occurrence carried := formed.housed s occurrence carried.1
  keys s occurrence carried := formed.keys s occurrence carried.1
  linked s run carried := formed.linked s run carried.1
  issued s carried := formed.issued s carried.1
  keyed s carried := formed.keyed s carried.1
  slotScopesIssued s carried := formed.slotScopesIssued s carried.1
  enter s element parent locals carried stands source anchored :=
    have entered := formed.enter s element parent locals carried.1 stands source (anchored.mono fun _ h => h.1)
    ⟨carried.entersFree element locals entered.1, entered.2⟩
  bind s scope locals carried stands counters := by
    have bound := formed.bind s scope locals carried.1 stands counters
    obtain rfl := counters uncounted
    have unlogged : s.recordWrites [] = s := by rw [recordWrites_eq, List.append_nil]
    exact ⟨⟨bound.1, unlogged ▸ carried.2.bindsNothing scope []⟩, bound.2⟩
  begin s request carried names light stands body free loops anchored := by
    have begun := formed.begin s request carried.1 names light stands body free loops (anchored.mono fun _ h => h.1)
    obtain ⟨loop, loops⟩ := loops
    simp only [Laws.State.names, List.append_eq_nil_iff, Option.toList_eq_nil_iff] at names
    exact ⟨carried.signal (.begins (unterminated_looping loops) (fun _ same => by rw [names.1] at same; cases same)
      (fun _ same => by rw [names.2] at same; cases same) ⟨light.2, .inl light.1⟩) begun.1, begun.2⟩
  defer _ _ _ depth _ _ := by rw [ordered] at depth; cases depth
  record le s run index scope how results carried member active stands fits := by
    have ended := formed.record le s run index scope how results carried.1 member active stands fits
    obtain ⟨entry, inside, named⟩ := List.mem_map.mp stands
    have placed := (formed.placed s run carried.1 member _ (List.mem_of_getElem? active)).2 entry inside named
    subst named
    have formedL : WellFormed ctx.program (s.leaveScope le entry.id) := (leaveChild_wellFormed carried.1 inside placed.1).1
    exact ⟨(carried.leaves stands (by rw [scopeOf?_of_mem carried.1.distinct.scopesKeyed inside, Option.bind_some]; exact placed.2.2.2.1) apart formedL).run _ ended.1, ended.2⟩
  runs s base next loop carried held placed coherent opens anchored same linked only :=
    have set := formed.runs s base next loop carried.1 held placed coherent opens (anchored.mono fun _ h => h.1) same linked only
    ⟨carried.run _ set.1, set.2⟩
  write s scope writes writer carried offered := ⟨carried.signal (.write offered) (formed.write s scope writes writer carried.1 offered).1, (formed.write s scope writes writer carried.1 offered).2⟩
  recordWrites s facts carried := by
    have recorded := formed.recordWrites s facts carried.1
    exact ⟨carried.journal recorded.1 (by rw [recordWrites_eq]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl s).items⟩, .same rfl rfl rfl rfl⟩) (by rw [recordWrites_eq]), recorded.2⟩

/-! ## The walk of a completion

A completion disarms its host before it removes it. The disarming may take the firing that dooms an item still inside a scope occurrence
the host owns, so between the two such an item is neither accurate nor excused: the walk carries exactly the items the removal takes. -/

/-- The item lies inside a scope occurrence the host owns: what the host's removal takes beside its own and its attached items. -/
def Under (host : OccurrenceId) (s : State) (item : OpenItem) : Prop := ∃ entry ∈ s.ownedBy host, item.scope ∈ s.inside entry.id

/-- What a condition may be while its host completes. -/
def Parting (ctx : Ctx) (host : OccurrenceId) (s : State) (item : OpenItem) : Prop := Excused ctx s item ∨ Under host s item

theorem Under.congr {host : OccurrenceId} {item after : OpenItem} (scopes : t.scopeMap = s.scopeMap) (owners : t.owners = s.owners)
    (scope : after.scope = item.scope) (under : Under host s item) : Under host t after := by
  obtain ⟨entry, owned, lies⟩ := under
  exact ⟨entry, by unfold State.ownedBy at owned ⊢; rw [owners, scopes]; exact owned, by rw [scope, inside_congr scopes]; exact lies⟩

/-- **`Hooks.leave` in the lane**: disarming a host that holds no item of its own leaves every condition as it was, or inside what the host's
removal takes. -/
theorem Upkept.disarms {awaits : OpenItem → Prop} (kept : Upkept ctx awaits (Excused ctx) s) (formed : WellFormed ctx.program s) (host : OccurrenceId)
    (closed : ∀ item ∈ itemList s.openItems, item.id.occurrence ≠ host) : Upkept ctx awaits (Parting ctx host) (s.disarm host) := by
  have cut := Cut.disarm formed.rangeKeyed formed.attached host
  have formedT := disarm_wellFormed formed host
  have look : ∀ {x : OpenItem}, s.openItems[x.id]? = some x → x.attachedTo ≠ some host → (s.disarm host).openItems[x.id]? = some x := fun {x} stored apart => by
    rw [disarm_eq formed.rangeKeyed formed.attached]
    simp only [Std.ExtTreeMap.getElem?_filter', stored]
    exact Option.filter_eq_some_iff.mpr ⟨rfl, by simpa using apart⟩
  have spared : ∀ x ∈ itemList (s.disarm host).openItems, x ∈ itemList s.openItems ∧ x.attachedTo ≠ some host := fun x inside => by
    obtain ⟨key, at_⟩ := mem_itemList.mp inside
    rw [disarm_eq formed.rangeKeyed formed.attached] at at_
    simp only [Std.ExtTreeMap.getElem?_filter'] at at_
    obtain ⟨old, stays⟩ := Option.filter_eq_some_iff.mp at_
    exact ⟨mem_itemList.mpr ⟨key, old⟩, by simpa using stays⟩
  have parting : Upkept ctx awaits (Parting ctx host) s :=
    ⟨kept.1, fun item inside trigger condition => (kept.2 item inside trigger condition).imp_right (·.imp_right (·.imp_right .inl)), kept.sorts⟩
  refine parting.moved formed formedT cut.log.1 cut.log.2 cut.clock (fun x inside _ _ doom => ?_) (sorts := cut.sorts) fun x inside =>
    .inr ⟨(spared x inside).1, by unfold homeScope State.ownScope State.localScope? State.ownedBy; rw [cut.scopes, cut.owners],
      fun over _ => ⟨scopeOf?_congr cut.scopes over, by rw [cut.variables]⟩⟩
  obtain ⟨old, apart⟩ := spared x inside
  rcases doom with (⟨key, write, may, queued, f, withdraw, stored, withdraws, struck⟩ | waits) | under
  · obtain rfl : f.id = key := formed.distinct.items _ _ stored
    by_cases hangs : f.attachedTo = some host
    · rcases withdrawal_of withdraws with ⟨o, rfl, onF⟩ | ⟨o, rfl, onF⟩ | ⟨rfl, onF, -⟩
      · obtain rfl := Option.some.inj (onF.symm.trans hangs)
        rcases struck with own | on | under
        · exact absurd own (closed x old)
        · exact absurd on apart
        · exact .inr (Under.congr cut.scopes cut.owners rfl under)
      · obtain rfl := Option.some.inj (onF.symm.trans hangs)
        exact absurd struck apart
      · rw [onF] at hangs; cases hangs
    · exact .inl (.inl ⟨f.id, write, may, by rw [cut.queued]; exact queued, f, withdraw, look stored hangs, withdraws, struck.congr cut.scopes cut.owners rfl rfl rfl⟩)
  · exact .inl (.inr (waits.congr rfl rfl (fun root => by rw [calledRoot_same cut.scopes]; exact root) fun request queued => by rw [cut.queued]; exact queued))
  · exact .inr (Under.congr cut.scopes cut.owners rfl under)

/-- A change of nothing a condition, an offer or a firing reads keeps what a completion carries. -/
theorem Upkept.sameParting {awaits : OpenItem → Prop} {host : OccurrenceId} (kept : Upkept ctx awaits (Parting ctx host) s) (same : Rekinds s t)
    (items : t.openItems = s.openItems) : Upkept ctx awaits (Parting ctx host) t := by
  refine ⟨by rw [same.writes, same.offered]; exact kept.1, fun item inside trigger condition => ?_, kept.sorts.queues same.queues⟩
  rcases kept.2 item (items ▸ inside) trigger condition with accurate | ⟨write, waits, to⟩ | awaited | doom | under
  · exact .inl (accurate.reads same.scopes same.variables same.owners same.clock)
  · exact .inr (.inl ⟨write, by rw [same.writes, same.offered]; exact waits, to.1, same.offers write item.kind to.2⟩)
  · exact .inr (.inr (.inl awaited))
  · exact .inr (.inr (.inr (.inl (doom.moved same item.kind))))
  · exact .inr (.inr (.inr (.inr (under.congr same.scopes same.owners rfl))))

/-- What a firing inside a region strikes lies in the region too, or hangs on the region's owner. -/
theorem struck_inside (formed : WellFormed ctx.program s) {f x : OpenItem} {withdraw : Withdrawal} {region : ScopeOccurrenceId} {owner : OccurrenceId}
    (openF : f ∈ itemList s.openItems) (openX : x ∈ itemList s.openItems) (withdraws : withdrawal ctx f = some withdraw)
    (owns : (s.scopeOf? region).bind (·.occurrence) = some owner) (apartF : f.attachedTo ≠ some owner) (lies : f.scope ∈ s.inside region)
    (struck : Taken s x withdraw) : x.scope ∈ s.inside region ∨ x.attachedTo = some owner := by
  have keyed := formed.distinct.scopesKeyed
  have hung : ∀ {item : OpenItem} {o}, item ∈ itemList s.openItems → item.attachedTo = some o →
      ∃ occurrence ∈ s.occurrences, occurrence.id = o ∧ occurrence.begun = true ∧ occurrence.scope = item.scope :=
    fun inside hangs => formed.owned.attachments _ inside _ hangs
  have together : ∀ {a b : OpenItem} {o}, a ∈ itemList s.openItems → b ∈ itemList s.openItems → a.attachedTo = some o →
      (b.attachedTo = some o ∨ b.id.occurrence = o) → a.scope = b.scope := fun {a b o} inA inB onA onB => by
    obtain ⟨p, inP, sameP, -, scopeP⟩ := hung inA onA
    rcases onB with onB | own
    · obtain ⟨q, inQ, sameQ, -, scopeQ⟩ := hung inB onB
      rw [← scopeP, ← scopeQ, ← formed.owned.occurrenceKeys p inP, ← formed.owned.occurrenceKeys q inQ, sameP, sameQ]
    · obtain ⟨q, inQ, sameQ, -, scopeQ⟩ := formed.owned.itemOccurrences b inB
      rw [← scopeP, ← scopeQ, ← formed.owned.occurrenceKeys p inP, ← formed.owned.occurrenceKeys q inQ, sameP, sameQ, own]
  have placed : ∀ {o entry item}, entry ∈ s.ownedBy o → item ∈ itemList s.openItems → item.attachedTo = some o →
      entry.id.parent? = some item.scope := fun {o entry item} owned inside hangs => by
    obtain ⟨member, owns⟩ := mem_ownedBy owned
    obtain ⟨occurrence, stands, rfl, -, scope⟩ := hung inside hangs
    exact scope ▸ formed.ownedBelow entry member occurrence stands owns
  rcases withdrawal_of withdraws with ⟨o, rfl, onF⟩ | ⟨o, rfl, onF⟩ | ⟨rfl, -, -⟩
  · rcases struck with own | hangs | ⟨entry, owned, below⟩
    · exact .inl (together openF openX onF (.inr own) ▸ lies)
    · exact .inl (together openF openX onF (.inl hangs) ▸ lies)
    · refine .inl (inside_trans keyed lies (inside_trans keyed ?_ below))
      obtain ⟨segment, segments⟩ := Laws.State.ScopeOccurrenceId.parent?_eq_some.mp (placed owned openF onF)
      refine (mem_inside ..).mpr (.inr ((mem_nestedKeys_scopes keyed _ _).mpr ⟨entry, (mem_ownedBy owned).1, rfl, ?_⟩))
      rw [segments, below_cons]; simp
  · exact .inl (together openF openX onF (.inl struck) ▸ lies)
  · rcases struck with below | ⟨-, h, ownsF, hangs⟩
    · exact .inl (inside_trans keyed lies below)
    · obtain ⟨entry, at_, owner'⟩ := Option.bind_eq_some_iff.mp ownsF
      obtain ⟨member, named⟩ := scopeOf?_some at_
      have up := placed (by rw [ownedBy_eq formed.owners]; exact List.mem_filter.mpr ⟨member, by simpa using owner'⟩) openX hangs
      rcases inside_up keyed (formed.owned.itemScopes x openX) (named ▸ up) lies with same | within
      · rw [same, owns] at ownsF; cases ownsF; exact .inr hangs
      · exact .inl within

/-- **One scope occurrence of a completing host left**, the host holding no item: the others it owns stay to be left. -/
theorem Upkept.departs {awaits : OpenItem → Prop} {le : Issue → Issue → Bool} {host : OccurrenceId} {gone : ScopeOccurrence}
    (kept : Upkept ctx awaits (Parting ctx host) s) (formed : WellFormed ctx.program s) (member : gone ∈ s.scopes) (owns : gone.occurrence = some host)
    (free : ∀ item ∈ itemList s.openItems, item.id.occurrence ≠ host ∧ item.attachedTo ≠ some host)
    (formedT : WellFormed ctx.program (s.leaveScope le gone.id)) : Upkept ctx awaits (Parting ctx host) (s.leaveScope le gone.id) := by
  have present : gone.id ∈ scopeIds s := List.mem_map_of_mem member
  have keyed := formed.distinct.scopesKeyed
  have keyedT := formedT.distinct.scopesKeyed
  have left := leaveScope_left (le := le) formed present
  have fewer := (leaveScope_scopes_sublist (le := le) s gone.id).trans (clearInside_shrinks (le := le) s gone.id []).1
  have log : (s.leaveScope le gone.id).writes = s.writes ∧ (s.leaveScope le gone.id).draft.offered = s.draft.offered ∧
      (s.leaveScope le gone.id).logicalTimeMs = s.logicalTimeMs := by
    unfold State.leaveScope State.clearInside State.recordCancelled; exact ⟨rfl, rfl, rfl⟩
  have owner : (s.scopeOf? gone.id).bind (·.occurrence) = some host := by rw [scopeOf?_of_mem keyed member]; exact owns
  have hostIn : ∃ record ∈ s.occurrences, record.id = host := by
    obtain ⟨record, inside, named, _⟩ := formed.owned.scopeOwners gone member host owns
    exact ⟨record, inside, named⟩
  have outer : ∀ x ∈ itemList (s.leaveScope le gone.id).openItems, x ∈ itemList s.openItems ∧ x.scope ∉ s.inside gone.id := fun x inside =>
    have ⟨old, away⟩ := (left.items x).mp inside
    ⟨old, fun within => away ((inside_iff formed present _).mp within)⟩
  refine kept.leaves formed formedT left fewer log.1 log.2.1 log.2.2 (fun x inside conditional condition doom => ?_) (fun x open_ away within => ?_) (leave_shrinks formed present).sorts
  · obtain ⟨old, away⟩ := outer x inside
    have thereX := formedT.owned.itemScopes x inside
    have stands : ∀ {entry}, entry ∈ s.scopes → entry.id ∉ s.inside gone.id → entry ∈ (s.leaveScope le gone.id).scopes := fun member outside =>
      (left.scopes _).mpr ⟨member, fun within => outside ((inside_iff formed present _).mpr within)⟩
    have found : ∀ {entry}, entry ∈ (s.leaveScope le gone.id).scopes → (s.leaveScope le gone.id).scopeOf? entry.id = s.scopeOf? entry.id := fun {entry} member => by
      rw [scopeOf?_of_mem keyedT member, scopeOf?_of_mem keyed ((left.scopes _).mp member).1]
    have still : ∀ {o entry}, entry ∈ s.ownedBy o → x.scope ∈ s.inside entry.id →
        entry ∈ (s.leaveScope le gone.id).ownedBy o ∧ x.scope ∈ (s.leaveScope le gone.id).inside entry.id := fun {o entry} owned lies => by
      have own := mem_ownedBy owned
      refine ⟨?_, inside_onto keyed keyedT thereX lies⟩
      rw [ownedBy_eq formedT.owners]
      exact List.mem_filter.mpr ⟨stands own.1 fun within => away (inside_trans keyed within lies), by simp [own.2]⟩
    rcases doom with (⟨key, write, may, queued, f, withdraw, stored, withdraws, struck⟩ | waits) | ⟨entry, owned, lies⟩
    · have openF : f ∈ itemList s.openItems := mem_itemList.mpr ⟨_, stored⟩
      obtain rfl : f.id = key := formed.distinct.items _ _ stored
      have awayF : f.scope ∉ s.inside gone.id := fun within =>
        (struck_inside formed openF old withdraws owner (free f openF).2 within struck).elim away (free x old).2
      have openT : f ∈ itemList (s.leaveScope le gone.id).openItems := (left.items f).mpr ⟨openF, fun within => awayF ((inside_iff formed present _).mpr within)⟩
      have atT : (s.leaveScope le gone.id).openItems[f.id]? = some f := by
        obtain ⟨_, at_⟩ := mem_itemList.mp openT
        obtain rfl := formedT.distinct.items _ _ at_; exact at_
      refine .inl (.inl ⟨f.id, write, may, by rw [left.signals]; exact queued, f, withdraw, atT, withdraws, ?_⟩)
      cases withdraw with
      | arms gateway => exact struck
      | host o => exact struck.imp_right fun h => h.imp_right fun ⟨entry, owned, lies⟩ => ⟨entry, still owned lies⟩
      | inside region =>
        have same : region = f.scope := by rcases withdrawal_of withdraws with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ <;> cases h; rfl
        subst same
        obtain ⟨entry, member, named⟩ := List.mem_map.mp (formedT.owned.itemScopes f openT)
        rw [← named] at struck ⊢
        exact struck.imp (inside_onto keyed keyedT thereX) fun ⟨called, rest⟩ =>
          ⟨by rw [calledRoot_eq, found member, ← calledRoot_eq]; exact called, by rw [found member]; exact rest⟩
    · refine .inl (.inr (waits.congr rfl rfl (fun root => ?_) fun request queued => by rw [left.signals]; exact queued))
      obtain ⟨entry, member, named⟩ := List.mem_map.mp thereX
      rw [calledRoot_eq] at root ⊢
      rw [← named, found member, named]; exact root
    · exact .inr ⟨entry, still owned lies⟩
  · have awayS : x.scope ∉ s.inside gone.id := fun lies => away ((inside_iff formed present _).mp lies)
    have lies := (inside_iff formed present _).mpr within
    cases home : s.localScope? (homeOwner x) with
    | none =>
      have here : homeScope s x = x.scope := by unfold homeScope State.ownScope; rw [home]; rfl
      exact awayS (here ▸ lies)
    | some id =>
      have here : homeScope s x = id := by unfold homeScope State.ownScope; rw [home]; rfl
      obtain ⟨entry, ⟨member', owns', -⟩, rfl⟩ := localScope?_owned home
      refine owned_outside formed present open_ awayS member' owns' (by unfold homeOwner; cases hangs : x.attachedTo <;> simp) ⟨here ▸ within, fun same => ?_⟩
      rw [← same, scopeOf?_of_mem keyed member', Option.bind_some, owns'] at owner
      have := Option.some.inj owner
      unfold homeOwner at this
      cases hangs : x.attachedTo with
      | none => rw [hangs] at this; exact (free x open_).1 this
      | some o => rw [hangs] at this; exact (free x open_).2 (hangs.trans (congrArg some this))

/-- Leaving a scope occurrence that has an owner keeps a state well-formed. -/
theorem leaves_formed {le : Issue → Issue → Bool} {host : OccurrenceId} {gone : ScopeOccurrence} (formed : WellFormed ctx.program s)
    (member : gone ∈ s.scopes) (owns : gone.occurrence = some host) : WellFormed ctx.program (s.leaveScope le gone.id) := by
  have present : gone.id ∈ scopeIds s := List.mem_map_of_mem member
  obtain ⟨record, inside, named, _⟩ := formed.owned.scopeOwners gone member host owns
  have link := formed.ownedBelow gone member record inside (by rw [owns, named])
  have notRoot : gone.id ≠ State.root := fun same => by
    simp [(formed.rooted.2.1 gone member).mpr same] at link
  exact (leaveScope_left (le := le) formed present).wellFormed formed present notRoot (leaveScope_busy formed.busy formed.tokensIn formed.rangeKeyed gone.id)
    (leaveScope_indexed formed.holders gone.id) (leaveScope_retainedIn formed.retainedIn gone.id) (leaveScope_tokensIn formed.tokensIn gone.id)
    (leaveScope_owners formed.rangeKeyed formed.owners gone.id)
    (leaveScope_attached formed.rangeKeyed formed.attached gone.id)
    (leaveScope_elements formed.rangeKeyed formed.elements gone.id) (leaveScope_resumes formed.resumes gone.id)
    (leaveScope_reach formed.reach formed.tokensIn formed.rangeKeyed gone.id)
    (leaveScope_called formed.called formed.rangeKeyed gone.id)
    (leaveScope_refs formed.refs formed.distinct.apart le gone.id) (leaveScope_triggers formed.triggers gone.id)

/-- **The removal of a completing host settles what it carried**: every item inside what the host owns goes with it. -/
theorem Upkept.removes {awaits : OpenItem → Prop} {le : Issue → Issue → Bool} {record : Occurrence}
    (kept : Upkept ctx awaits (Parting ctx record.id) s) (formed : WellFormed ctx.program s) (member : record ∈ s.occurrences)
    (free : ∀ item ∈ itemList s.openItems, item.id.occurrence ≠ record.id ∧ item.attachedTo ≠ some record.id) :
    Upkept ctx awaits (Excused ctx) (s.removeOccurrence le record.id) := by
  obtain ⟨formedT, -⟩ := removeOccurrence_wellFormed (le := le) formed member free
  have absent := (Laws.Step.removeOccurrence_frame (le := le) formed member).2.1
  have parts := (removeOccurrence_kept (le := le) (id := record.id) formed
    (P := fun t => (∀ item ∈ itemList t.openItems, item.id.occurrence ≠ record.id ∧ item.attachedTo ≠ some record.id) ∧
      Upkept ctx awaits (Parting ctx record.id) t)
    (fun t entry formedT inside owns ⟨free, kept⟩ => by
      have present : entry.id ∈ scopeIds t := List.mem_map_of_mem inside
      have left := leaveScope_left (le := le) formedT present
      exact ⟨fun item stays => free item ((left.items item).mp stays).1, kept.departs formedT inside owns free (leaves_formed formedT inside owns)⟩)
    (fun u v aligned ⟨free, kept⟩ => by
      obtain ⟨reports, -, rfl⟩ := aligned
      exact ⟨free, kept.sameParting ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl u).items⟩, .same rfl rfl rfl rfl⟩ rfl⟩)
    (fun t _ _ ⟨free, kept⟩ => by
      rw [withoutRecord_eq]
      exact ⟨free, kept.sameParting ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl t).items⟩, .same rfl rfl rfl rfl⟩ rfl⟩)
    ⟨free, kept⟩).2
  refine ⟨parts.1, fun item inside trigger condition => (parts.2 item inside trigger condition).imp_right (·.imp_right (·.imp_right ?_)), parts.sorts⟩
  rintro (excused | ⟨entry, owned, -⟩)
  · exact excused
  · obtain ⟨inside, owns⟩ := mem_ownedBy owned
    obtain ⟨host, stands, named, -⟩ := formedT.owned.scopeOwners entry inside _ owns
    exact absurd (List.mem_map.mpr ⟨host, stands, named⟩) absent

/-- Between the disarming and the removal the scope occurrences stand still, so what the removal takes is one fixed set of awaited items: every
hook proved for any choice of what is awaited serves there. -/
theorem Upkept.fixes {awaits : OpenItem → Prop} {host : OccurrenceId} (kept : Upkept ctx awaits (Parting ctx host) s) :
    Upkept ctx (fun item => awaits item ∨ Under host s item) (Excused ctx) s :=
  ⟨kept.1, fun item inside trigger condition => (kept.2 item inside trigger condition).imp_right (·.imp_right fun rest => by
    rcases rest with awaited | excused | under
    · exact .inl (.inl awaited)
    · exact .inr excused
    · exact .inl (.inr under)), kept.sorts⟩

/-- Back again, at a later state with the same scope occurrences. -/
theorem Upkept.unfixes {awaits : OpenItem → Prop} {host : OccurrenceId} (kept : Upkept ctx (fun item => awaits item ∨ Under host s item) (Excused ctx) t)
    (scopes : t.scopeMap = s.scopeMap) (owners : t.owners = s.owners) : Upkept ctx awaits (Parting ctx host) t :=
  ⟨kept.1, fun item inside trigger condition => (kept.2 item inside trigger condition).imp_right (·.imp_right fun rest => by
    rcases rest with (awaited | under) | excused
    · exact .inl awaited
    · exact .inr (.inr (under.congr scopes owners rfl))
    · exact .inr (.inl excused)), kept.sorts⟩

/-- What closing or keeping leaves: a state cut from another, of whose items every one gone withdraws nothing when it fires. So what a firing
excuses stays excused. -/
theorem Upkept.cut {awaits : OpenItem → Prop} (kept : Upkept ctx awaits (Excused ctx) s) (formed : WellFormed ctx.program s) (formedT : WellFormed ctx.program t)
    (cut : Cut s t) (spares : ∀ f ∈ itemList s.openItems, withdrawal ctx f ≠ none → t.openItems[f.id]? = some f) : Upkept ctx awaits (Excused ctx) t := by
  have old : ∀ x ∈ itemList t.openItems, x ∈ itemList s.openItems := fun x inside => by
    obtain ⟨key, at_⟩ := mem_itemList.mp inside
    exact mem_itemList.mpr ⟨key, (cut.items key).elim (fun gone => by rw [gone] at at_; cases at_) fun same => same ▸ at_⟩
  refine kept.moved formed formedT cut.log.1 cut.log.2 cut.clock (fun x inside _ _ doom => ?_) (sorts := cut.sorts) fun x inside =>
    .inr ⟨old x inside, by unfold homeScope State.ownScope State.localScope? State.ownedBy; rw [cut.scopes, cut.owners],
      fun over _ => ⟨scopeOf?_congr cut.scopes over, by rw [cut.variables]⟩⟩
  rcases doom with ⟨key, write, may, queued, f, withdraw, stored, withdraws, struck⟩ | waits
  · obtain rfl : f.id = key := formed.distinct.items _ _ stored
    exact .inl ⟨f.id, write, may, by rw [cut.queued]; exact queued, f, withdraw, spares f (mem_itemList.mpr ⟨_, stored⟩) (by rw [withdraws]; simp), withdraws,
      struck.congr cut.scopes cut.owners rfl rfl rfl⟩
  · exact .inr (waits.congr rfl rfl (fun root => by rw [calledRoot_same cut.scopes]; exact root) fun request queued => by rw [cut.queued]; exact queued)

/-- **The start of a completing reservation and the closing of its items.** `bare`: no open item the occurrence holds withdraws anything when it
fires. An Event Sub-Process start's reservation is completed by nothing queued (`Laws.State.Typed`), and a boundary's or an arm's completes only
after its item is closed. -/
theorem Upkept.starts {awaits : OpenItem → Prop} (kept : Upkept ctx awaits (Excused ctx) s) (formed : WellFormed ctx.program s) (occurrence : Occurrence)
    (sourceType : String) (bare : ∀ item ∈ itemList s.openItems, item.id.occurrence = occurrence.id → withdrawal ctx item = none)
    (formedT : WellFormed ctx.program ((s.startReserved occurrence sourceType).1.closeOwnItems occurrence.id)) :
    Upkept ctx awaits (Excused ctx) ((s.startReserved occurrence sourceType).1.closeOwnItems occurrence.id) := by
  have items := Laws.State.startReserved_openItems s occurrence sourceType
  have keyed : KeyedBy (s.startReserved occurrence sourceType).1.openItems := items ▸ formed.distinct.items
  have same : Cut s (s.startReserved occurrence sourceType).1 := by
    unfold State.startReserved
    split
    · exact .refl s
    · exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun _ => .inr rfl, rfl, rfl, rfl, rfl⟩
  have closes : Cut (s.startReserved occurrence sourceType).1 ((s.startReserved occurrence sourceType).1.closeOwnItems occurrence.id) := by
    rw [closeOwnItems_eq _ _ keyed]
    exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, filter_cut _, rfl, rfl, rfl, rfl⟩
  refine kept.cut formed formedT (same.trans closes) fun f inside withdraws => ?_
  have apart : f.id.occurrence ≠ occurrence.id := fun own => withdraws (bare f inside own)
  obtain ⟨key, at_⟩ := mem_itemList.mp inside
  obtain rfl := formed.distinct.items _ _ at_
  rw [closeOwnItems_eq _ _ keyed, items]
  simp only [Std.ExtTreeMap.getElem?_filter', at_]
  exact Option.filter_eq_some_iff.mpr ⟨rfl, by simpa using apart⟩

/-- The write of a completion's outputs moves no scope occurrence. -/
theorem writeOutputs_still {scope : ScopeOccurrenceId} {writes : List (String × Value)} {writer : Writer}
    (ran : Feature.Data.writeOutputs ctx scope writes writer s = .ok t) : t.scopeMap = s.scopeMap ∧ t.owners = s.owners := by
  induction writes generalizing s with
  | nil => unfold Feature.Data.writeOutputs at ran; cases ran; exact ⟨rfl, rfl⟩
  | cons binding rest next =>
    unfold Feature.Data.writeOutputs at ran
    rw [List.foldlM_cons] at ran
    obtain ⟨mid, wrote, ran⟩ := Laws.ok_bind ran
    obtain ⟨scopes, owners⟩ := next ran
    obtain ⟨target, noted, ⟨-, note⟩, rfl⟩ := Laws.Data.write_noted wrote
    have first : noted.scopeMap = s.scopeMap ∧ noted.owners = s.owners := by
      cases note with
      | recorded facts => rw [recordWrites_eq]; exact ⟨rfl, rfl⟩
      | held over name => rw [holdTransient_eq]; exact ⟨rfl, rfl⟩
    have second : ∀ logged, (noted.setVariableAs logged target binding.1 binding.2).scopeMap = noted.scopeMap ∧
        (noted.setVariableAs logged target binding.1 binding.2).owners = noted.owners := fun logged => by
      unfold State.setVariableAs; split <;> exact ⟨rfl, rfl⟩
    exact ⟨scopes.trans ((second _).1.trans first.1), owners.trans ((second _).2.trans first.2)⟩

theorem retain_rekinds (s : State) (taken : List Issue) (added : List Compensable) :
    Rekinds s (s.retain taken added) ∧ (s.retain taken added).openItems = s.openItems := by
  unfold State.retain
  exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl s).items⟩, .same rfl rfl rfl rfl⟩, rfl⟩

theorem issuePosition_rekinds (s : State) : Rekinds s s.issuePosition.1 ∧ s.issuePosition.1.openItems = s.openItems := by
  unfold State.issuePosition
  exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl s).items⟩, .issues rfl rfl (tabled_insert _ _ _) rfl⟩, rfl⟩

/-- `Hooks.completed` retains a compensation record at most, which no condition, offer or firing reads. -/
theorem completed_rekinds {occurrence : Occurrence} (ran : Feature.Compensation.completed ctx occurrence s = .ok t) :
    Rekinds s t ∧ t.openItems = s.openItems := by
  unfold Feature.Compensation.completed at ran
  split at ran
  · cases ran; exact ⟨.refl _, rfl⟩
  · dsimp only at ran
    split at ran
    · cases ran; exact ⟨.refl _, rfl⟩
    · split at ran
      · cases ran; exact retain_rekinds ..
      · cases ran
        have first := issuePosition_rekinds s
        have second := retain_rekinds s.issuePosition.1
        exact ⟨first.1.trans (second _ _).1, (second _ _).2.trans first.2⟩

theorem Upkept.awaitsMore {awaits more : OpenItem → Prop} {doomed : State → OpenItem → Prop} (kept : Upkept ctx awaits doomed s)
    (implies : ∀ item, awaits item → more item) : Upkept ctx more doomed s :=
  ⟨kept.1, fun item inside trigger condition => (kept.2 item inside trigger condition).imp_right (·.imp_right (·.imp_left (implies item))), kept.sorts⟩

/-- The start of a reservation and the closing of its items cut. -/
theorem starts_cut (keyed : KeyedBy s.openItems) (occurrence : Occurrence) (sourceType : String) (id : OccurrenceId) :
    Cut s ((s.startReserved occurrence sourceType).1.closeOwnItems id) := by
  have items := Laws.State.startReserved_openItems s occurrence sourceType
  refine Cut.trans (t := (s.startReserved occurrence sourceType).1) ?_ ?_
  · unfold State.startReserved
    split
    · exact .refl s
    · exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun _ => .inr rfl, rfl, rfl, rfl, rfl⟩
  · rw [closeOwnItems_eq _ _ (items ▸ keyed)]
    exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, filter_cut _, rfl, rfl, rfl, rfl⟩

/-- What the walks read of the registered hooks: which function each of the pipeline's is, and that no listener is declared, which admission
refuses (`Laws.AdmissionRegistry.silent_of_admit`). -/
structure Pipeline (hooks : Hooks) (ctx : Ctx) : Prop where
  leave : hooks.leave = Feature.Subscriptions.leave
  begun : hooks.evaluateBegun = evaluateBegun
  taken : hooks.evaluateTaken = evaluateTaken
  write : hooks.writeOutputs = Feature.Data.writeOutputs
  completed : hooks.completed = Feature.Compensation.completed
  outflow : hooks.outflow = Feature.Flow.outflow
  instanceCompleted : hooks.instanceCompleted = Feature.MultiInstance.instanceCompleted
  instanceEnded : hooks.instanceEnded = Feature.MultiInstance.instanceEnded
  handlerCompleted : hooks.handlerCompleted = Feature.Compensation.handlerCompleted
  handlerEnded : hooks.handlerEnded = Feature.Compensation.handlerEnded
  silent : ∀ occurrence leave carried s, hooks.listen ctx occurrence leave carried s = .ok (s, .silent)

/-- **A completion keeps the lane's invariant**, up to its continuation (`continues`). `bare`: no open item the completing occurrence holds
withdraws anything when it fires. `clean`: writes a raise carried are offered only by a fresh occurrence, on which nothing hangs, before the unit
has logged any. `base` is any invariant of the hooks' contract that implies well-formedness: what the lane's walks read of a reached state
beside its conditions. -/
theorem complete_upkept {base : Program → State → Prop} {pick : Laws.Step.Pick} (implies : ∀ program state, base program state → WellFormed program state)
    (phases : Laws.Step.BodyPhases base pick) (pipes : Laws.Step.PipelinePhases base) {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : Laws.Step.HookContract hooks hookWrites base)
    (pipeline : Pipeline hooks ctx) (edge : ctx.program.options.conditionalRetrigger = .edge) (plain : NamesDecide ctx) {id : OccurrenceId}
    {leave : Leave} {outputs : Outputs} {rule : WriteRule} {offers : List WriteEvent} {after : State}
    (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (based : base ctx.program s)
    (unnamed : ∀ request, Laws.State.Queued s request → id ∉ Laws.State.names request)
    (unstaged : ∀ occurrence ∈ s.occurrences, occurrence.id = id → ¬ Laws.State.StagedInstance occurrence)
    (source : ∀ occurrence ∈ s.occurrences, occurrence.id = id →
      Laws.Flow.LeavesFrom (base ctx.program) ctx.program s occurrence leave)
    (origin : Laws.Step.CompletionFrom (base ctx.program) s id)
    (bare : ∀ item ∈ itemList s.openItems, item.id.occurrence = id → withdrawal ctx item = none)
    (clean : offers = [] ∨ s.writes.drop s.draft.offered = [] ∧ ∀ item ∈ itemList s.openItems, item.attachedTo ≠ some id)
    (continues : ∀ {occurrence : Occurrence} {leave : Leave} {writes : List (String × Value)} {u v : State}, base ctx.program u →
      Upkept ctx (fun _ => False) (Excused ctx) u → Laws.Step.ScopeStands u occurrence.scope →
      Laws.Flow.LeavesFrom (base ctx.program) ctx.program u occurrence leave →
      Step.continueAfter hooks ctx occurrence leave writes u = .ok v → Upkept ctx (fun _ => False) (Excused ctx) v)
    (ran : Step.complete hooks ctx id leave outputs rule offers s = .ok after) : Upkept ctx (fun _ => False) (Excused ctx) after := by
  have formed := implies _ _ based
  have facts := Proofs.State.stateFacts
  obtain ⟨occurrence, sourceType, caught, cut, found, _, catching, rest⟩ := Laws.Step.complete_ok ran
  obtain ⟨member, named⟩ := facts.found _ _ _ found
  obtain ⟨begunMember, begunFlag, begunId, begunScope, reservedScopes, begunElement, begunContinuation, reservedInstances⟩ :=
    facts.startReserved s occurrence sourceType member
  have closedHolds := pipes.startReserved _ s occurrence sourceType based member ⟨named ▸ unnamed, unstaged occurrence member named⟩ (named ▸ origin)
  have closedKept := kept.starts formed occurrence sourceType (named ▸ bare) (implies _ _ closedHolds)
  rw [named] at closedHolds closedKept
  have cuts := starts_cut formed.distinct.items occurrence sourceType id
  obtain ⟨closedFrame, closedFree⟩ := facts.closeOwnItems (s.startReserved occurrence sourceType).1 id
    (Laws.State.startReserved_openItems s occurrence sourceType ▸ formed.distinct.items)
  have inClosed := closedFrame.begun _ begunMember begunFlag
  have identity : (s.startReserved occurrence sourceType).2.id = id := begunId.trans named
  -- the offer of what a caught raise carried
  obtain ⟨caughtHolds, caughtFrame, caughtHung, caughtKept⟩ : base ctx.program caught ∧
      Laws.Step.BeginFrame ((s.startReserved occurrence sourceType).1.closeOwnItems id) caught ∧
      Laws.Step.Hung ((s.startReserved occurrence sourceType).1.closeOwnItems id) caught ∧
      Upkept ctx (fun _ => False) (Excused ctx) caught := by
    rcases Laws.Step.offerCaught_ok catching with ⟨-, rfl, -⟩ | evaluated
    · exact ⟨closedHolds, .refl _, fun item inside => ⟨item, inside, rfl, rfl⟩, closedKept⟩
    · obtain ⟨holds, frame, hung, -⟩ := contract.evaluateBegun _ _ _ _ _ _ _ _ closedHolds evaluated
      refine ⟨holds, frame, hung, ?_⟩
      rcases clean with none_ | ⟨paid, free⟩
      · subst none_
        unfold Step.offerCaught at catching
        cases catching
        exact closedKept
      rw [pipeline.begun] at evaluated
      obtain ⟨same, each⟩ := begun_upkept edge (closedKept.awaitsMore fun _ => False.elim) (implies _ _ closedHolds) (implies _ _ holds) inClosed (frame.occurrences _ inClosed)
        (fun _ none_ => by cases none_) (fun item inside _ _ hangs => by
          obtain ⟨key, at_⟩ := mem_itemList.mp inside
          have old := (cuts.items key).elim (fun gone => by rw [gone] at at_; cases at_) fun same => same ▸ at_
          exact absurd (identity ▸ hangs) (free item (mem_itemList.mpr ⟨key, old⟩)))
        (fun _ none_ => by cases none_) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
        (fun write waits => by rw [cuts.log.1, cuts.log.2, paid] at waits; cases waits) (.inr (.inl fun item inside => by
          obtain ⟨key, at_⟩ := mem_itemList.mp inside
          have old := (cuts.items key).elim (fun gone => by rw [gone] at at_; cases at_) fun same => same ▸ at_
          have apart := free item (mem_itemList.mpr ⟨key, old⟩)
          have away := closedFree item inside
          unfold opensItem
          simp [identity, apart, away])) evaluated
      refine ⟨by rw [same.writes, same.offered]; exact closedKept.1, fun item inside trigger condition => ?_, closedKept.sorts.rekinds same⟩
      rcases each item inside trigger condition with accurate | excused | ⟨own, -⟩
      · exact .inl accurate
      · exact .inr (.inr (.inr excused))
      · obtain ⟨old, inOld, sameId, -⟩ := hung item inside
        exact absurd (sameId.symm ▸ own.trans identity) (closedFree old inOld)
  rcases rest with ⟨-, rfl⟩ | ⟨begun, left, selected, leaving, made, choosing, heard⟩
  · exact caughtKept
  subst made
  have inCaught := caughtFrame.occurrences _ inClosed
  obtain ⟨leftHolds, leftFrame, detached⟩ := contract.leave _ _ _ _ caughtHolds inCaught leaving
  have begunLeft := leftFrame.begun _ inCaught begunFlag
  have ownCaught : ∀ item ∈ itemList caught.openItems, item.id.occurrence ≠ (s.startReserved occurrence sourceType).2.id := fun item inside => by
    obtain ⟨old, inOld, sameId, -⟩ := caughtHung item inside
    rw [identity, ← sameId]; exact closedFree old inOld
  have leftKept : Upkept ctx (fun _ => False) (Parting ctx (s.startReserved occurrence sourceType).2.id) left := by
    rw [pipeline.leave] at leaving
    cases leaving
    exact caughtKept.disarms (implies _ _ caughtHolds) _ ownCaught
  rcases heard with out | ⟨offered, writes, written, through, _, writing, finishes⟩
  · rcases out with raised | ⟨_, _, listened, -⟩
    · rw [pipeline.silent] at raised; cases raised
    · rw [pipeline.silent] at listened; cases listened
  obtain rfl : left = offered := by
    rcases through with silent | ⟨_, _, listened, -⟩
    · rw [pipeline.silent] at silent; cases silent; rfl
    · rw [pipeline.silent] at listened; cases listened
  have stands : Laws.Step.ScopeStands left (s.startReserved occurrence sourceType).2.scope := by
    obtain ⟨entry, inside, same⟩ := phases.housed _ s occurrence based member
    refine ⟨entry, ?_, same.trans begunScope.symm⟩
    rw [leftFrame.scopes, caughtFrame.scopes, closedFrame.scopes, reservedScopes]
    exact inside
  obtain ⟨writtenHolds, writtenFrame⟩ := contract.writeOutputs _ _ _ _ _ _ leftHolds stands writing
  have inWritten := writtenFrame.begun _ begunLeft begunFlag
  have writtenKept : Upkept ctx (fun _ => False) (Parting ctx (s.startReserved occurrence sourceType).2.id) written := by
    rw [pipeline.write] at writing
    obtain ⟨scopes, owners⟩ := writeOutputs_still writing
    exact (writeOutputs_upkept plain ⟨rfl, rfl⟩ (fun _ => stands) (implies _ _ leftHolds) leftKept.fixes writing).unfixes scopes owners
  have free : ∀ item ∈ itemList written.openItems, item.id.occurrence ≠ (s.startReserved occurrence sourceType).2.id ∧
      item.attachedTo ≠ some (s.startReserved occurrence sourceType).2.id := fun item inside => by
    have inLeft := writtenFrame.items item inside
    exact ⟨ownCaught item (leftFrame.items item inLeft), detached item inLeft⟩
  have toWritten : ∀ (later : State), (Laws.State.Keyed.Sub later.slots.instances written.slots.instances) →
      (∀ entry ∈ later.scopes, entry ∈ written.scopes) →
      Laws.Flow.LeavesFrom (base ctx.program) ctx.program later (s.startReserved occurrence sourceType).2 selected :=
    fun later instances scopes => ((source occurrence member named).chosen
      (by rw [← begunElement]; exact contract.select _ _ _ _ _ choosing)).shrink
      (by
        have := closedFrame.instances.trans ((caughtFrame.slots ▸ leftFrame.instances).trans (writtenFrame.instances.trans instances))
        rwa [reservedInstances] at this)
      (fun entry inside => by
        have := scopes entry inside
        rwa [writtenFrame.scopes, leftFrame.scopes, caughtFrame.scopes, closedFrame.scopes, reservedScopes] at this)
      begunId begunElement begunScope begunContinuation
  have ended : ∀ (u : State) key terminal, Rekinds u (u.recordEnd key terminal) ∧ (u.recordEnd key terminal).openItems = u.openItems := fun u _ _ => by
    unfold State.recordEnd
    exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl u).items⟩, .same rfl rfl rfl rfl⟩, rfl⟩
  cases finishes with
  | raised continuing =>
    obtain ⟨removedHolds, entry, inside, named⟩ := pipes.removeOccurrence _ ctx.positionLe written _ writtenHolds inWritten free
    have removedKept := writtenKept.removes (le := ctx.positionLe) (implies _ _ writtenHolds) inWritten free
    rw [identity] at removedHolds inside removedKept
    obtain ⟨removedScopes, removedInstances⟩ := facts.removeOccurrence written ctx.positionLe id
    obtain ⟨endedScopes, endedInstances⟩ := facts.recordEnd (written.removeOccurrence ctx.positionLe id) (written.keyOf
      (s.startReserved occurrence sourceType).2) .cancelled
    have ends := ended (written.removeOccurrence ctx.positionLe id) (written.keyOf (s.startReserved occurrence sourceType).2) .cancelled
    exact continues (pipes.recordEnd _ _ _ _ removedHolds) (removedKept.same ends.1 ends.2) ⟨entry, endedScopes.symm ▸ inside, named⟩
      (toWritten _ (fun k v found => removedInstances k v (endedInstances ▸ found)) (fun entry member => removedScopes entry (endedScopes ▸ member))) continuing
  | @left _ _ retained _ unraised retaining continuing =>
    obtain ⟨retainedHolds, retainedFrame⟩ := contract.completed _ _ _ _ writtenHolds inWritten retaining
    rw [pipeline.completed] at retaining
    have retains := completed_rekinds retaining
    have free' := fun item (inside : item ∈ itemList retained.openItems) => free item (retains.2 ▸ inside)
    obtain ⟨removedHolds, removedStands⟩ := pipes.removeOccurrence _ ctx.positionLe _ _ retainedHolds (retainedFrame.begun _ inWritten begunFlag) free'
    have removedKept := (writtenKept.sameParting retains.1 retains.2).removes (le := ctx.positionLe) (implies _ _ retainedHolds)
      (retainedFrame.begun _ inWritten begunFlag) free'
    rw [identity] at removedHolds removedStands removedKept
    obtain ⟨removedScopes, removedInstances⟩ := facts.removeOccurrence retained ctx.positionLe id
    have goes := continues removedHolds removedKept removedStands (toWritten _ (retainedFrame.instances.trans removedInstances)
      (fun entry member => retainedFrame.scopes ▸ removedScopes entry member)) continuing
    exact goes.same (ended _ _ _).1 (ended _ _ _).2

/-- What an offer leaves settled, marked offered, holds the lane's invariant with nothing owed or awaited. -/
theorem marked_upkept {heard : State} (settled : ∀ item ∈ itemList s.openItems, ∀ trigger, itemCondition? ctx item = some trigger →
      Accurate ctx s item trigger ∨ Excused ctx s item) (same : s.writes = heard.writes) (sorts : Sorts ctx s) :
    Upkept ctx (fun _ => False) (Excused ctx) (Step.markOffered .ran heard s) := by
  unfold Step.markOffered
  refine ⟨by simp [same], fun item inside trigger condition => (settled item inside trigger condition).imp
    (fun accurate => accurate.reads rfl rfl rfl rfl) fun excused => .inr (.inr ?_), sorts.marked _⟩
  rcases excused with ⟨key, write, may, queued, f, withdraw, stored, withdraws, struck⟩ | waits
  · exact .inl ⟨key, write, may, queued, f, withdraw, stored, withdraws, struck.congr rfl rfl rfl rfl rfl⟩
  · exact .inr (waits.congr rfl rfl (fun root => by rw [calledRoot_same rfl]; exact root) fun _ => id)

/-- **A completed occurrence's continuation keeps the lane's invariant.** `uncompensated`: no compensation run holds a context, so no handler
reports to one (`Proofs.Concurrency.no_holder`, of a program without a compensating element). -/
theorem continueAfter_upkept {hooks : Hooks} (pipeline : Pipeline hooks ctx) (edge : ctx.program.options.conditionalRetrigger = .edge)
    {src : State → Prop} (flow : Laws.Flow.OutflowOps ctx.program (Carried (fun _ => False) ctx) src)
    (multi : Laws.MultiInstance.MultiInstanceOps ctx.program (Carried (fun _ => False) ctx) Laws.State.Settled)
    {occurrence : Occurrence} {leave : Leave} {writes : List (String × Value)} {after : State}
    (formed : WellFormed ctx.program s) (uncompensated : ∀ scope, s.slots.compensation.holder? scope = none)
    (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (stands : Laws.Step.ScopeStands s occurrence.scope)
    (continues : Laws.Flow.LeavesFrom src ctx.program s occurrence leave)
    (ran : Step.continueAfter hooks ctx occurrence leave writes s = .ok after) : Upkept ctx (fun _ => False) (Excused ctx) after := by
  have present : ∀ {u : State}, u.scopeMap = s.scopeMap → occurrence.scope ∈ scopeIds u := fun same => by
    obtain ⟨entry, inside, named⟩ := stands
    rw [scopeIds, scopes_eq, same, ← scopes_eq]
    exact List.mem_map.mpr ⟨entry, inside, named⟩
  have offered : ∀ {interrupted offered}, Laws.Step.InstanceOffered hooks ctx occurrence s offered interrupted →
      Carried (fun _ => False) ctx offered ∧ offered.scopeMap = s.scopeMap := fun {interrupted offered} ⟨evaluated, evaluation, marked⟩ => by
    rw [pipeline.taken] at evaluation
    obtain ⟨same, settled⟩ := taken_upkept edge kept formed (fun _ inside => inside) evaluation
    have formedE : WellFormed ctx.program evaluated := by
      unfold evaluateTaken at evaluation
      obtain ⟨⟨mid, wrote⟩, offering, evaluation⟩ := Laws.ok_bind evaluation
      cases evaluation
      exact (offerBeside_settles edge (skip := fun _ => false) (fun _ _ => rfl) _ formed offering).1
    subst marked
    refine ⟨⟨?_, marked_upkept settled same.writes (kept.sorts.rekinds same)⟩, ?_⟩
    · rw [Laws.Step.markOffered_ran]; exact Laws.State.offered_wellFormed formedE _
    · rw [Laws.Step.markOffered_ran]; exact same.scopes
  have handled : ∀ {u : State}, Feature.Compensation.handlerCompleted ctx occurrence s = .ok u → False := fun ran => by
    obtain ⟨owner, holds, -⟩ := Laws.Compensation.handlerCompleted_spec ran
    rw [uncompensated] at holds; cases holds
  rcases Laws.Step.continueAfter_ok ran with same | ⟨unraised, flowed⟩ | ⟨body, _, ⟨made, rfl, -⟩ | ⟨made, done⟩⟩ | ⟨_, ended⟩ | done | ended
  · exact same ▸ kept
  · rw [pipeline.outflow] at flowed
    exact (Laws.Flow.outflow_keeps flow ⟨formed, kept⟩ stands unraised.2 continues flowed).2
  · exact (offered made).1.2
  · rw [pipeline.instanceCompleted] at done
    exact (Proofs.MultiInstance.instanceLeft_keeps multi (offered made).1 (present (offered made).2)
      (Laws.MultiInstance.instanceCompleted_left done)).2
  · rw [pipeline.instanceEnded] at ended
    exact (Proofs.MultiInstance.instanceLeft_keeps multi ⟨formed, kept⟩ (present rfl) (Laws.MultiInstance.instanceEnded_left ended)).2
  · rw [pipeline.handlerCompleted] at done; exact (handled done).elim
  · rw [pipeline.handlerEnded] at ended
    rcases Laws.Compensation.handlerEnded_spec ended with ⟨-, released⟩ | ⟨-, rfl⟩
    · exact (handled released).elim
    · exact kept

/-! ## The begin, from its opening to its behaviour -/

theorem subscribe_added {arming : Arming} {subscription : Subscription} {element : ElementId} {scope : ScopeOccurrenceId} {site : ItemSite}
    (ready : Ready s) (stands : scope ∈ scopeIds s) (room : ∀ kind, Room ctx s kind element scope site) (ran : subscribe ctx arming s subscription element scope site = .ok t) :
    Added ctx scope site s t ∧ Ready t ∧ scope ∈ scopeIds t := by
  unfold subscribe at ran
  obtain ⟨kind, waited, ran⟩ := Laws.ok_bind ran
  cases kind with
  | none => cases ran; exact ⟨.refl ready.keyed, ready, stands⟩
  | some kind =>
    cases ran
    have opened := ready.opens kind element stands site
    exact ⟨.opens ready kind element stands (fun detail is => absurd is (waitKind_plain waited detail)) site (fun _ => room kind), opened.1, opened.2 ▸ stands⟩

/-- `slots`: what the steps read of the slots, which none changes. -/
theorem added_fold {α : Type} {scope : ScopeOccurrenceId} {site : ItemSite} {step : State → α → Outcome} (slots : FeatureSlots)
    (each : ∀ {u v : State} {a : α}, Ready u → scope ∈ scopeIds u → u.slots = slots → step u a = .ok v → Added ctx scope site u v ∧ Ready v ∧ scope ∈ scopeIds v) :
    ∀ (list : List α) {s t : State}, Ready s → scope ∈ scopeIds s → s.slots = slots → list.foldlM step s = .ok t → Added ctx scope site s t ∧ Ready t ∧ scope ∈ scopeIds t
  | [], _, _, ready, stands, _, ran => by cases ran; exact ⟨.refl ready.keyed, ready, stands⟩
  | a :: rest, _, _, ready, stands, same, ran => by
    rw [List.foldlM_cons] at ran
    obtain ⟨mid, first, ran⟩ := Laws.ok_bind ran
    have one := each ready stands same first
    have more := added_fold slots each rest one.2.1 one.2.2 (one.1.slots.trans same) ran
    exact ⟨one.1.trans more.1, more.2⟩

/-- **What a begin opens beside its host hangs on it**: its boundaries, or its arms, in the host's own scope occurrence. -/
theorem openHost_added {host : Occurrence} {boundaries : Bool} (ready : Ready s) (stands : host.scope ∈ scopeIds s) (unheld : s.slots.heldMap[host.id]? = none)
    (ran : openHost ctx host boundaries s = .ok t) :
    ∃ site : ItemSite, site.host? = some host.id ∧ Added ctx host.scope site s t ∧ Ready t ∧ host.scope ∈ scopeIds t ∧ (boundaries = false → t = s) := by
  unfold openHost at ran
  split at ran
  · cases ran; exact ⟨.boundary host.id, rfl, .refl ready.keyed, ready, stands, fun _ => rfl⟩
  rename_i asks
  have asked : boundaries = true := by simpa using asks
  split at ran
  · split at ran
    · unfold gatewayArms at ran
      have ⟨added, more⟩ := added_fold (ctx := ctx) (site := .arm host.id) s.slots (fun {u v flow} ready stands _ ran => by
        dsimp only at ran
        split at ran
        · exact subscribe_added ready stands (fun _ => .other trivial) ran
        · cases ran) _ ready stands rfl ran
      exact ⟨_, rfl, added, more.1, more.2, fun no => by rw [asked] at no; cases no⟩
    · cases ran
  · have ⟨added, more⟩ := added_fold (ctx := ctx) (site := .boundary host.id) s.slots (fun {u v boundary} ready stands same ran =>
      subscribe_added ready stands (fun _ => ⟨nofun, nofun, fun _ is => by cases is; exact same ▸ unheld⟩) ran) _ ready stands rfl ran
    exact ⟨_, rfl, added, more.1, more.2, fun no => by rw [asked] at no; cases no⟩

/-- What the program has to say for the starts of one scope occurrence to be apart (`starts_apart`). -/
structure Apart (ctx : Ctx) : Prop where
  ids : (ctx.program.elements.map (·.header.id)).Nodup
  listed : ∀ process ∈ ctx.program.processes, process.children.Nodup

/-- An item hung on a begun occurrence, or lying in another scope occurrence than it, is not that occurrence's own. -/
theorem own_apart {program : Program} {host : Occurrence} (formed : WellFormed program s) (stands : host ∈ s.occurrences) (begun : host.begun = true)
    {item : OpenItem} (inside : item ∈ itemList s.openItems) (own : item.id.occurrence = host.id) :
    item.attachedTo = none ∧ item.scope = host.scope := by
  constructor
  · cases hangs : item.attachedTo with
    | none => rfl
    | some _ => rw [formed.attachedReserved item inside (by rw [hangs]; rfl) host stands own.symm] at begun; cases begun
  · obtain ⟨occurrence, present, named, lies⟩ := formed.owned.itemOccurrences item inside
    obtain rfl := Laws.Admission.Flow.unique_of_nodup_map formed.distinct.occurrences _ present _ stands (named.trans own)
    exact lies.2.symm

/-- What a begin's opening leaves its first evaluation to read (`begun_upkept`'s premises). -/
structure Opening (ctx : Ctx) (host : Occurrence) (boundaries : Bool) (opened : Option ScopeOccurrenceId) (caught : Bool) (s : State) : Prop where
  kept : Upkept ctx (opensItem host opened · = true) (Excused ctx) s
  attached : ∀ item ∈ itemList s.openItems, (itemCondition? ctx item).isSome = true → item.kind.view.conditional ≠ none → item.attachedTo = some host.id → boundaries = true
  starts : ∀ scope, opened = some scope → Listed ctx s scope
  own : ∀ item ∈ itemList s.openItems, item.id.occurrence = host.id → opened = none ∧ ((itemCondition? ctx item).isSome = true → caught = true)

/-- **`Hooks.openBegun` in the lane**: every condition it opens is awaited by the evaluation after it, on the host or on a start of the
scope occurrence entered, and none is the host's own. -/
theorem openBegun_opening {host : Occurrence} {boundaries caught : Bool} {opened : Option ScopeOccurrenceId} (apart : Apart ctx)
    (kept : Upkept ctx (opensItem host none · = true) (Excused ctx) s) (formed : WellFormed ctx.program s) (formed' : WellFormed ctx.program t)
    (stands : host ∈ t.occurrences) (begun : host.begun = true) (lies : host.scope ∈ scopeIds s) (unheld : s.slots.heldMap[host.id]? = none)
    (entered : ∀ scope, opened = some scope → scope ∈ scopeIds s ∧ EnteredFor s host scope)
    (unhung : ∀ item ∈ itemList s.openItems, (itemCondition? ctx item).isSome = true → item.kind.view.conditional ≠ none → item.attachedTo = some host.id → boundaries = true)
    (own : ∀ item ∈ itemList s.openItems, item.id.occurrence = host.id → opened = none ∧ ((itemCondition? ctx item).isSome = true → caught = true))
    (vacant : ∀ scope, opened = some scope → ∀ item ∈ itemList s.openItems, item.scope ≠ scope)
    (ran : openBegun ctx host boundaries opened s = .ok t) : Opening ctx host boundaries opened caught t ∧ Logged s t ∧ allSignals t = allSignals s := by
  unfold openBegun at ran
  obtain ⟨mid, hosted, ran⟩ := Laws.ok_bind ran
  obtain ⟨site, hangs, added, ready, lies', same⟩ := openHost_added (.of_formed formed) lies unheld hosted
  have wider : Upkept ctx (opensItem host opened · = true) (Excused ctx) s := kept.awaitsMore fun item opens => by
    unfold opensItem at opens ⊢; simp only [Option.any_none, Bool.or_false] at opens; rw [opens]; rfl
  have keptM : Upkept ctx (opensItem host opened · = true) (Excused ctx) mid := wider.added formed.distinct.items added fun item inside _ at_ =>
    .inr (.inl (by unfold opensItem OpenItem.attachedTo; rw [at_, hangs]; simp))
  have attachedM : ∀ item ∈ itemList mid.openItems, (itemCondition? ctx item).isSome = true → item.kind.view.conditional ≠ none → item.attachedTo = some host.id → boundaries = true :=
    fun item inside condition met on => by
      cases asks : boundaries with
      | true => rfl
      | false => rw [same asks] at inside; exact asks ▸ unhung item inside condition met on
  cases opened with
  | none =>
    cases ran
    refine ⟨⟨keptM, attachedM, nofun, fun item inside named => ⟨rfl, fun condition => ?_⟩⟩, added.log, added.queued⟩
    rcases added.adds item inside with old | ⟨-, at_⟩
    · exact (own item old named).2 condition
    · have free := (own_apart formed' stands begun inside named).1
      unfold OpenItem.attachedTo at free; rw [at_, hangs] at free; cases free
  | some scope =>
    dsimp only at ran
    obtain ⟨standing, below⟩ := entered scope rfl
    obtain ⟨segment, below⟩ := below.parent
    have other : host.scope ≠ scope := fun same => by
      have := congrArg (·.segments.length) same
      simp only [below, List.length_cons] at this; omega
    have standingM : scope ∈ scopeIds mid := by rw [scopeIds, scopes_eq, added.scopes, ← scopes_eq]; exact standing
    have empty : ∀ item ∈ itemList mid.openItems, item.scope ≠ scope := fun item inside is => by
      rcases added.adds item inside with old | ⟨at_, -⟩
      · exact vacant scope rfl item old is
      · exact other (at_.symm.trans is)
    have grown := openStarts_added ready standingM (starts_apart apart.ids apart.listed scope) empty ran
    refine ⟨⟨keptM.added ready.keyed grown fun item inside at_ _ => .inr (.inl (by unfold opensItem; rw [at_]; simp)), fun item inside condition met on => ?_,
      fun scope' is => ?_, fun item inside named => ?_⟩, added.log.trans grown.log, grown.queued.trans added.queued⟩
    · rcases grown.adds item inside with old | ⟨-, at_⟩
      · exact attachedM item old condition met on
      · unfold OpenItem.attachedTo at on; rw [at_] at on; cases on
    · cases is
      have on := openStarts_listed ready.keyed empty (starts_apart apart.ids apart.listed scope) ran
      have children : mid.childrenOf ctx.program scope = t.childrenOf ctx.program scope := by
        unfold State.childrenOf State.scopeOf?; rw [grown.scopes, grown.slots]
      rw [children] at on
      exact on.listed
    · have free := own_apart formed' stands begun inside named
      rcases grown.adds item inside with old | ⟨at_, -⟩
      · rcases added.adds item old with older | ⟨-, at_⟩
        · exact absurd (own item older named).1 nofun
        · have free := free.1
          unfold OpenItem.attachedTo at free; rw [at_, hangs] at free; cases free
      · exact absurd (free.2.symm.trans at_) other

/-- What the Timers of a begin's own do: nothing, or open items no condition is on, for a begin that enters no scope occurrence. -/
def TimersQuiet (base : State → Prop) (ctx : Ctx) (opened : Option ScopeOccurrenceId) (s t : State) : Prop :=
  t = s ∨ opened = none ∧ Logged s t ∧ base t ∧ Laws.Step.BeginFrame s t ∧
    (∀ awaits, Upkept ctx awaits (Excused ctx) s → Upkept ctx awaits (Excused ctx) t) ∧
      ∀ item ∈ itemList t.openItems, (itemCondition? ctx item).isSome = true → item ∈ itemList s.openItems

/-- **A begin keeps the lane's invariant, from its entry to its behaviour** (`Step.afterEntry`): what it opens is awaited, the outer dispatch
and the first evaluation settle it, and a firing of theirs that interrupts the occurrence takes what is left. The behaviour starts with every
condition accurate or excused, but a catch's own (`caught`), which it evaluates itself. -/
theorem afterEntry_upkept {base : Program → State → Prop} {pick : Laws.Step.Pick} (implies : ∀ program state, base program state → WellFormed program state)
    (phases : Laws.Step.BodyPhases base pick) {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : Laws.Step.HookContract hooks hookWrites base)
    (pipeline : Pipeline hooks ctx) (opening : hooks.openBegun = openBegun) (edge : ctx.program.options.conditionalRetrigger = .edge) (apart : Apart ctx)
    {host : Occurrence} {next : Step.Proceeds} {caught : Bool} {after : State} (based : base ctx.program s)
    (kept : Upkept ctx (opensItem host none · = true) (Excused ctx) s) (member : host ∈ s.occurrences) (begun : host.begun = true)
    (standing : Laws.Step.ScopeStands s host.scope) (unheld : s.slots.heldMap[host.id]? = none) (opens : Laws.Step.Opens ctx.program host s next.boundaries next.opened)
    (unhung : ∀ item ∈ itemList s.openItems, (itemCondition? ctx item).isSome = true → item.kind.view.conditional ≠ none → item.attachedTo = some host.id → next.boundaries = true)
    (own : ∀ item ∈ itemList s.openItems, item.id.occurrence = host.id →
      next.opened = none ∧ ((itemCondition? ctx item).isSome = true → caught = true))
    (single : caught = true → next.boundaries = false)
    (cut : (next.boundaries = false ∧ next.opened = none ∧ next.carried = []) ∨ (next.carried = [] ∧ s.draft.offered = s.writes.length) ∨
      (∀ opened timed, next.timers opened = .ok timed → timed = opened) ∧
        ((∀ signal ∈ allSignals after, signal ∈ allSignals s ∨ Shot signal) → Waits.carries))
    (vacant : ∀ scope, next.opened = some scope → ∀ item ∈ itemList s.openItems, item.scope ≠ scope)
    (times : ∀ {opened timed}, base ctx.program opened → Laws.Step.BeginFrame s opened → next.timers opened = .ok timed →
      TimersQuiet (base ctx.program) ctx next.opened opened timed)
    (behaves : ∀ {armed after}, base ctx.program armed → Laws.Step.BeginFrame s armed →
      Upkept ctx (fun item => item.id.occurrence = host.id ∧ caught = true) (Excused ctx) armed → next.behave armed = .ok after →
      Upkept ctx (fun _ => False) (Excused ctx) after)
    (ran : Step.afterEntry hooks ctx host next s = .ok after) : Upkept ctx (fun _ => False) (Excused ctx) after := by
  have formed := implies _ _ based
  obtain ⟨entry, inside, named⟩ := standing
  have lies : host.scope ∈ scopeIds s := named ▸ List.mem_map_of_mem inside
  have entered : ∀ scope, next.opened = some scope → scope ∈ scopeIds s ∧ EnteredFor s host scope := fun scope is => by
    have into := (opens.entered scope is).2
    obtain ⟨entry, member, named⟩ := into.stands
    exact ⟨named ▸ List.mem_map_of_mem member, .of_entered formed into⟩
  unfold Step.afterEntry at ran
  obtain ⟨opened, staging, ran⟩ := Laws.ok_bind ran
  obtain ⟨timed, timing, ran⟩ := Laws.ok_bind ran
  rw [pipeline.silent] at ran
  obtain ⟨⟨heard, listened⟩, listening, ran⟩ := Laws.ok_bind ran
  cases listening
  simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, beq_self_eq_true, Bool.and_true] at ran
  -- What stands after the opening and the Timers.
  obtain ⟨openedBase, openedFrame, ready, openedLog, openedSignals⟩ : base ctx.program opened ∧ Laws.Step.BeginFrame s opened ∧
      Opening ctx host next.boundaries next.opened caught opened ∧ Logged s opened ∧ allSignals opened = allSignals s := by
    unfold Step.openStage at staging
    split at staging
    · rename_i nothing
      cases staging
      simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at nothing
      refine ⟨based, .refl _, ⟨?_, unhung, fun scope is => (by rw [nothing.2] at is; cases is), own⟩, ⟨rfl, rfl⟩, rfl⟩
      rw [nothing.2]; exact kept
    · have ⟨openedBase, frame, _⟩ := contract.openBegun _ _ _ _ _ _ based member begun ⟨entry, inside, named⟩ opens staging
      rw [opening] at staging
      exact ⟨openedBase, frame, openBegun_opening apart kept formed (implies _ _ openedBase) (frame.occurrences _ member) begun lies unheld entered unhung own vacant staging⟩
  obtain ⟨timedBase, timedFrame, timedLog, ready⟩ : base ctx.program timed ∧ Laws.Step.BeginFrame s timed ∧ Logged s timed ∧
      Opening ctx host next.boundaries next.opened caught timed := by
    rcases times openedBase openedFrame timing with rfl | ⟨none_, log, timedBase, frame, keeps, back⟩
    · exact ⟨openedBase, openedFrame, openedLog, ready⟩
    · exact ⟨timedBase, openedFrame.trans frame, openedLog.trans log, keeps _ ready.kept, fun item inside condition => ready.attached item (back item inside condition) condition,
        fun scope is => (by rw [none_] at is; cases is), fun item inside named => ⟨none_, fun condition =>
          (ready.own item (back item inside condition) named).2 condition⟩⟩
  have formedT := implies _ _ timedBase
  split at ran
  · -- Nothing opened and nothing carried: the behaviour starts from the entry.
    rename_i nothing
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at nothing
    obtain ⟨⟨unasked, none_⟩, -⟩ := nothing
    refine behaves timedBase timedFrame ⟨ready.kept.1, fun item inside trigger condition => ?_, ready.kept.sorts⟩ ran
    have some_ : (itemCondition? ctx item).isSome = true := by rw [condition]; rfl
    by_cases calm : item.kind.view.conditional = none
    · exact .inl (.inl calm)
    refine (ready.kept.2 item inside trigger condition).imp_right (·.imp_right (·.imp_left fun opens => ?_))
    unfold opensItem at opens
    rw [none_] at opens
    simp only [Option.any_none, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at opens
    rcases opens with own_ | hangs
    · exact ⟨own_, (ready.own item inside own_).2 some_⟩
    · have := ready.attached item inside some_ calm hangs
      rw [unasked] at this; cases this
  rename_i something
  obtain ⟨⟨evaluated, interrupted⟩, evaluation, ran⟩ := Laws.ok_bind ran
  obtain ⟨evaluatedBase, evaluatedFrame, -⟩ := contract.evaluateBegun _ _ _ _ _ _ _ _ timedBase evaluation
  rw [pipeline.begun] at evaluation
  have cut' : next.carried ++ timed.writes.drop timed.draft.offered = [] ∨
      (∀ item ∈ itemList timed.openItems, opensItem host next.opened item = false) ∨
      (interrupted = true → (∀ signal ∈ allSignals evaluated, signal ∈ allSignals timed ∨ Shot signal) → Waits.carries) := by
    rcases cut with ⟨unasked, none_, carried⟩ | ⟨carried, paid⟩ | ⟨untimed, early⟩
    · exact absurd (by simp [unasked, none_, carried]) something
    · refine .inl ?_
      rw [carried, timedLog.1, timedLog.2, paid, List.drop_length]; rfl
    · refine .inr (.inr fun struck signals => early ?_)
      obtain rfl := untimed _ _ timing
      subst struck
      cases ran
      rw [← openedSignals]; exact signals
  obtain ⟨same, settled⟩ := begun_upkept edge ready.kept formedT (implies _ _ evaluatedBase) (timedFrame.occurrences _ member)
    (evaluatedFrame.occurrences _ (timedFrame.occurrences _ member))
    (fun scope is => .of_entered formedT (timedFrame.entered (opens.entered scope is).2)) ready.attached ready.starts
    (fun item inside named => (ready.own item inside named).1) (fun item inside condition named => single ((ready.own item inside named).2 condition))
    (fun write inside => List.mem_append_right _ inside) cut' evaluation
  have marked : Upkept ctx (fun item => item.id.occurrence = host.id ∧ caught = true ∧ interrupted = false) (Excused ctx)
      { evaluated with draft := { evaluated.draft with offered := timed.writes.length } } := by
    refine ⟨by simp [same.writes], fun item inside trigger condition => ?_, (ready.kept.sorts.rekinds same).marked _⟩
    rcases settled item inside trigger condition with accurate | excused | ⟨own_, went⟩
    · exact .inl (accurate.reads rfl rfl rfl rfl)
    · exact .inr (.inr (.inr (excused.moved ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl evaluated).items⟩ item.kind)))
    · obtain ⟨old, kind, at_, rfl⟩ := same.back formedT.distinct.items inside
      exact .inr (.inr (.inl ⟨own_, (ready.own old (mem_itemList.mpr ⟨_, at_⟩) own_).2 (by rw [show itemCondition? ctx old = _ from condition]; rfl), went⟩))
  have markedBase := phases.offered _ _ timed.writes.length evaluatedBase
  dsimp only at ran
  cases interrupted with
  | true => cases ran; exact marked.awaitsMore fun _ => nofun
  | false =>
    exact behaves markedBase ((timedFrame.trans evaluatedFrame).trans
      (Laws.Step.BeginFrame.of_eqs rfl rfl rfl rfl rfl rfl rfl (Laws.State.instanceOf_congr rfl rfl) rfl rfl))
      (marked.awaitsMore fun _ awaited => ⟨awaited.1, awaited.2.1⟩) ran

/-! ## An instance's start -/

/-- The same where no item is owed a write: none is owed one after, so the start may mark the writes offered. -/
theorem root_free (edge : ctx.program.options.conditionalRetrigger = .edge) {root : ScopeOccurrenceId} {interrupted : Bool}
    (settled : ∀ item ∈ itemList s.openItems, ∀ trigger, itemCondition? ctx item = some trigger →
      Accurate ctx s item trigger ∨ (item.site = .start ∧ item.scope = root) ∨ Excused ctx s item) (formed : WellFormed ctx.program s)
    (starts : Findable ctx s root) (ran : evaluateRoot ctx root s = .ok (t, interrupted)) : Rekinds s t ∧ Settled ctx t := by
  unfold evaluateRoot at ran
  obtain ⟨⟨mid, fired⟩, evaluation, ran⟩ := Laws.ok_bind ran
  obtain ⟨⟨firings, dropped⟩, -, ran⟩ := Laws.ok_bind ran
  obtain ⟨_, -, ran⟩ := Laws.ok_bind ran
  cases ran
  exact evaluated_free edge settled formed.distinct.items (standing_stored formed root)
    (fun item inside condition met lies => starts.found formed inside lies.1 lies.2 condition met) evaluation none firings dropped
    fun whole _ kind doom => doom.moved whole kind

/-! ## An Activity's begin -/

theorem opensItem_home {host : Occurrence} {item : OpenItem} (home : homeOwner item = host.id) : opensItem host none item = true := by
  unfold homeOwner at home
  unfold opensItem
  cases hangs : item.attachedTo with
  | none => rw [hangs] at home; simp only [Option.getD_none] at home; simp [home]
  | some other => rw [hangs] at home; simp only [Option.getD_some] at home; simp [home]

/-- A journal entry touches no condition. -/
theorem Upkept.records {awaits : OpenItem → Prop} (kept : Upkept ctx awaits (Excused ctx) s) (facts : List WriteFact) :
    Upkept ctx awaits (Excused ctx) (s.recordWrites facts) :=
  kept.same (by rw [recordWrites_eq]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl s).items⟩, .same rfl rfl rfl rfl⟩) (by rw [recordWrites_eq])

/-- **A frame entered with an occurrence's inputs, in the lane** (`Feature.Work.enterInputs`): only what hangs on it reads elsewhere after. -/
theorem enterInputs_awaits {awaits : OpenItem → Prop} {framed : Bool} {header : Header} {inputs : List (String × Value)} {host : Occurrence}
    (kept : Upkept ctx awaits (Excused ctx) s) (formed : WellFormed ctx.program s) (hangs : ∀ item ∈ itemList s.openItems, homeOwner item = host.id → awaits item)
    (formed' : WellFormed ctx.program (Feature.Work.enterInputs framed header inputs host s)) :
    Upkept ctx awaits (Excused ctx) (Feature.Work.enterInputs framed header inputs host s) := by
  unfold Feature.Work.enterInputs at formed' ⊢
  split
  · exact kept
  · rename_i some_
    rw [ite_eq_right some_] at formed'
    unfold State.recordOwned at formed' ⊢
    exact (kept.records _).entersHost (recordWrites_wellFormed formed _) header.id inputs (fun item inside => hangs item (by rw [recordWrites_eq] at inside; exact inside)) formed'

theorem enterInputs_upkept {framed : Bool} {header : Header} {inputs : List (String × Value)} {host : Occurrence}
    (kept : Upkept ctx (opensItem host none · = true) (Excused ctx) s) (formed : WellFormed ctx.program s)
    (formed' : WellFormed ctx.program (Feature.Work.enterInputs framed header inputs host s)) :
    Upkept ctx (opensItem host none · = true) (Excused ctx) (Feature.Work.enterInputs framed header inputs host s) :=
  enterInputs_awaits kept formed (fun _ _ home => opensItem_home home) formed'

/-- What a User Task's properties write is owed. -/
theorem enterProperties_upkept (plain : NamesDecide ctx) {awaits : OpenItem → Prop} {occurrence : Occurrence} {properties : List Mapping}
    (kept : Upkept ctx awaits (Excused ctx) s) (formed : WellFormed ctx.program s)
    (ran : Feature.Work.enterProperties Feature.Data.writeOutputs ctx occurrence properties s = .ok t) :
    WellFormed ctx.program t ∧ Upkept ctx awaits (Excused ctx) t :=
  Laws.Work.enterProperties_keeps (motive := fun u => WellFormed ctx.program u ∧ Upkept ctx awaits (Excused ctx) u)
    (fun _ _ _ _ _ held wrote => ⟨(Laws.Data.writeOutputs_keeps (Proofs.Step.dataOps Proofs.State.operations Proofs.State.stateFacts ctx.program) held.1 (fun same => by cases same) wrote).1,
      writeOutputs_upkept plain ⟨rfl, rfl⟩ (fun same => by cases same) held.1 held.2 wrote⟩) ⟨formed, kept⟩ ran

theorem evaluateMappings_none {context : EvalContext} {bindings : List (String × Value)}
    (evaluated : ctx.evaluateMappings context [] = .ok (some bindings)) : bindings = [] := by
  unfold Ctx.evaluateMappings Ctx.evaluateMappingsWith at evaluated
  simp only [bind, Except.bind, List.foldlM_nil, pure, Except.pure, ↓reduceIte, Except.ok.injEq, Option.some.injEq] at evaluated
  rw [← evaluated]
  exact List.eq_nil_of_length_eq_zero (by unfold lastWrites; rw [List.length_mergeSort]; rfl)

/-- **An Activity's entry in the lane** (`Hooks.enterActivity`): held, or entered with only what hangs on it to evaluate. `unmapped`: an
instance that is its own frame binds no inputs (`activity.inputMappings` at admission). -/
theorem enterActivity_upkept (plain : NamesDecide ctx) {header : Header} {payload : ActivityPayload} {host : Occurrence}
    {result : Option (List (String × Value))} (unmapped : Feature.Work.instanceFrames payload = true → payload.envelope.inputs = [])
    (kept : Upkept ctx (opensItem host none · = true) (Excused ctx) s) (formed : WellFormed ctx.program s) (formed' : WellFormed ctx.program t)
    (ran : Feature.Work.enterActivity Feature.Data.writeOutputs ctx header payload host s = .ok (t, result)) :
    (t = s.hold host ∧ result = none) ∨ Upkept ctx (opensItem host none · = true) (Excused ctx) t := by
  have locals : ∀ {u : State} {context : EvalContext} {inputs}, WellFormed ctx.program u → Upkept ctx (opensItem host none · = true) (Excused ctx) u →
      ctx.evaluateMappings context payload.envelope.inputs = .ok (some inputs) →
      WellFormed ctx.program (Feature.Work.enterLocal ctx.program header payload inputs host u) →
      Upkept ctx (opensItem host none · = true) (Excused ctx) (Feature.Work.enterLocal ctx.program header payload inputs host u) := by
    intro u context inputs formedU keptU evaluated formedL
    unfold Feature.Work.enterLocal at formedL ⊢
    split
    · rename_i frames
      rw [unmapped frames] at evaluated
      obtain rfl := evaluateMappings_none evaluated
      exact keptU.bindsNothing host.scope _
    · rename_i frameless
      rw [ite_eq_right frameless] at formedL
      exact enterInputs_upkept keptU formedU formedL
  unfold Feature.Work.enterActivity at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals cases ran
  all_goals first
    | exact .inl ⟨rfl, rfl⟩
    | exact .inr (locals formed kept (by assumption) formed')
    | (have wrote := enterProperties_upkept plain kept formed (by assumption)
       exact .inr (locals wrote.1 wrote.2 (by assumption) formed'))

/-- No condition is declared at an Activity. -/
theorem activity_conditionless (apart : ∀ id, (ctx.program.element? id).isSome = true → ctx.program.boundary? id = none) {id : ElementId}
    {found : Header × ActivityPayload} (activity : (ctx.program.element? id).bind (·.activity?) = some found) : conditionOf? ctx id = none := by
  obtain ⟨element, located, typed⟩ := Option.bind_eq_some_iff.mp activity
  unfold conditionOf? subscription?
  rw [apart id (by rw [located]; rfl), located]
  cases element <;> simp_all [Element.activity?, Element.event?, Element.start?]

/-- A Call's entered root is a called one. -/
theorem enterCalled_root (call : Occurrence) (values : List (String × Value)) (definition : DefinitionRef) (businessKey : Option String) :
    (s.enterCalled ctx.program call values definition businessKey).1.calledRoot (s.enterCalled ctx.program call values definition businessKey).2 = true := by
  rw [calledRoot_eq, scopeOf?_def, enterCalled_eq]
  simp [Option.filter]

/-- **An Activity's Timers are no condition's** (`Hooks.openTimers`). -/
theorem openTimers_quiet {base : State → Prop} (apart : ∀ id, (ctx.program.element? id).isSome = true → ctx.program.boundary? id = none) (ops : Laws.Work.WorkOps ctx.program (WellFormed ctx.program)) {hooks : Feature.Work.WorkHooks}
    {header : Header} {payload : ActivityPayload} {host : Occurrence} (formed : WellFormed ctx.program s) (member : host ∈ s.occurrences)
    (begun : host.begun = true) (activity : (ctx.program.element? host.element).bind (·.activity?) = some (header, payload))
    (based : base t) (frame : Laws.Step.BeginFrame s t) (ran : Feature.Work.openTimers hooks ctx payload host s = .ok t) :
    TimersQuiet base ctx none s t := by
  have listed : (payload.work.user?.map (·.timeouts)).getD [] = Laws.IL.timeoutsOf ctx.program host.element := by
    unfold Laws.IL.timeoutsOf
    rw [activity]
    cases found : payload.work.user? <;> simp [found]
  unfold Feature.Work.openTimers at ran
  rw [listed] at ran
  have walked := Laws.foldlM_holds (holds := fun u : State => WellFormed ctx.program u ∧ host ∈ u.occurrences ∧ Logged s u ∧
      (∀ awaits, Upkept ctx awaits (Excused ctx) s → Upkept ctx awaits (Excused ctx) u) ∧
        ∀ item ∈ itemList u.openItems, (itemCondition? ctx item).isSome = true → item ∈ itemList s.openItems) _
    (fun u timeout next declared held made => by
      obtain ⟨formedU, memberU, log, keeps, back⟩ := held
      obtain ⟨detail, -, made⟩ := Laws.ok_bind made
      cases made
      have opened := ops.openTimeout u detail host timeout.id formedU memberU begun (List.any_eq_true.mpr ⟨timeout, declared, by simp⟩)
      have plain : (OpenKind.timer detail).view.conditional = none := by unfold OpenKind.view; dsimp only; split <;> rfl
      have stands := formedU.owned.occurrenceScopes host memberU
      refine ⟨opened.1, opened.2, log.trans (Inert.opens (ctx := ctx) (.of_formed formedU) ⟨host.id, .subscription, .fresh u.issuing u.issueNext⟩ plain host.element stands _ none).log, fun awaits kept => (Carried.opens ⟨formedU, keeps awaits kept⟩ _ plain (by nofun) host.element stands _ (.other trivial) none opened.1).2, fun item inside condition => ?_⟩
      rcases (Inert.opens (ctx := ctx) (.of_formed formedU) item.id plain host.element stands _ none).adds item inside with old | other
      · exact back item old condition
      · obtain ⟨-, new, element, -, -, only⟩ := openSubscription_items formedU.distinct.items (.timer detail) host.element host.scope (.timeout host.id timeout.id)
        rcases only item inside with rfl | old
        · unfold itemCondition? at condition; rw [element, activity_conditionless apart activity] at condition; cases condition
        · exact back item old condition) _ _ ⟨formed, member, ⟨rfl, rfl⟩, fun _ kept => kept, fun _ inside _ => inside⟩ ran
  exact .inr ⟨rfl, walked.2.2.1, based, frame, walked.2.2.2⟩

/-- A called process's start is a start Event. -/
theorem calledStart_typed {process : CalledProcess} {start : Header} (found : ctx.program.calledStart? process = some start) :
    ((ctx.program.element? start.id).bind (·.start?)).isSome = true := by
  rw [Laws.IL.calledStart?_eq] at found
  obtain ⟨child, inside, picked⟩ := List.exists_of_findSome?_eq_some found
  cases typed : child.start? with
  | none => rw [typed] at picked; cases picked
  | some pair =>
    rw [typed] at picked
    obtain ⟨header, payload⟩ := pair
    simp only [Option.bind_some] at picked
    split at picked
    · cases picked
      unfold Program.processChildren at inside
      obtain ⟨id, -, looked⟩ := List.mem_filterMap.mp inside
      have named := Laws.IL.element?_header looked
      rw [Laws.Step.start?_header typed] at named
      rw [named, looked, Option.bind_some, typed]; rfl
    · cases picked

theorem enterCalled_items (call : Occurrence) (values : List (String × Value)) (definition : DefinitionRef) (businessKey : Option String) :
    (s.enterCalled ctx.program call values definition businessKey).1.openItems = s.openItems := by rw [enterCalled_eq]

/-- **A Call's invocation in the lane**: the root entered, its conditions opened, and the start queued whose begin evaluates them. -/
theorem invoked_upkept (apart : Apart ctx) (ops : Laws.Work.WorkOps ctx.program (WellFormed ctx.program)) {host : Occurrence} {values : List (String × Value)}
    {definition : DefinitionRef} {businessKey : Option String} {start : ElementId} {opened : State}
    (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (formed : WellFormed ctx.program s) (member : host ∈ s.occurrences)
    (begun : host.begun = true) (role : host.role = .element) (unowned : Laws.Flow.OwnsFrame s host.id)
    (typed : ((ctx.program.element? start).bind (·.start?)).isSome = true)
    (ran : openStarts ctx (s.enterCalled ctx.program host values definition businessKey).2 (s.enterCalled ctx.program host values definition businessKey).1 = .ok opened)
    (binds : Laws.IL.BindsProcess ctx.program host.element definition) :
    Upkept ctx (fun _ => False) (Excused ctx)
      (opened.signal (.begin { element := start, scope := (s.enterCalled ctx.program host values definition businessKey).2 })) := by
  obtain ⟨entered, -, root, inside, named⟩ := ops.enterCalled _ _ values _ businessKey formed member begun role binds unowned
  have carried : Carried (fun _ => False) ctx s := ⟨formed, kept⟩
  exact Upkept.called (carried.enterCalled _ _ _ _ entered).2 entered (named ▸ List.mem_map_of_mem inside) (enterCalled_root ..) (fun same => by
    obtain ⟨entry, present, id⟩ := List.mem_map.mp formed.rooted.1
    refine scopes_fresh (parent := host.scope) (element := host.element) formed entry present (id.trans (same.symm.trans ?_))
    rw [enterCalled_eq]) (starts_apart apart.ids apart.listed _) (fun item inside same => by
    rw [enterCalled_items] at inside
    obtain ⟨entry, present, id⟩ := List.mem_map.mp (formed.owned.itemScopes item inside)
    refine scopes_fresh (parent := host.scope) (element := host.element) formed entry present (id.trans (same.trans ?_))
    rw [enterCalled_eq]) typed ran

/-- **An Activity's behaviour in the lane** (`Hooks.behaveActivity`): it opens its own work's item, no condition's, or completes, or calls. A
Call opens the called process's conditions and queues the start whose begin evaluates them. `unstood`: no called process's start stands a job
(`job.asynchronous.calledStart` at admission). -/
theorem behaveActivity_upkept (apart : Apart ctx) (plain : NamesDecide ctx) (ops : Laws.Work.WorkOps ctx.program (WellFormed ctx.program)) {hooks : Feature.Work.WorkHooks}
    (openCalled : hooks.openCalled = openStarts) (unstood : ∀ process ∈ ctx.program.processes, ∀ start, ctx.program.calledStart? process = some start → ctx.program.startStands start.id = false)
    {header : Header} {payload : ActivityPayload} {host : Occurrence} {inputs : List (String × Value)} {arrived : State}
    (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (formed : WellFormed ctx.program s) (member : host ∈ s.occurrences)
    (begun : host.begun = true) (unstarted : (ctx.program.element? host.element).bind (·.start?) = none) (role : host.role = .element)
    (unowned : Laws.Flow.OwnsFrame s host.id)
    (activity : (ctx.program.element? host.element).bind (·.activity?) = some (header, payload))
    (ran : Feature.Work.behaveActivity hooks Feature.Data.writeOutputs ctx header payload host inputs arrived s = .ok t) :
    Upkept ctx (fun _ => False) (Excused ctx) t := by
  have isActivity : ((ctx.program.element? host.element).bind (·.activity?)).isSome = true := by rw [activity]; rfl
  have may : Endable ctx s host.id := endable_begun formed member begun
  have carried : Carried (fun _ => False) ctx s := ⟨formed, kept⟩
  have waits : ∀ {u : State} {kind : OpenKind}, Carried (fun _ => False) ctx u → (kind.created (u.definitionSuspended host.scope) host.element).view.conditional = none →
      WellFormed ctx.program (u.openItem kind host) → Upkept ctx (fun _ => False) (Excused ctx) (u.openItem kind host) :=
    fun held plain formed => (held.waits host plain formed).2
  unfold Feature.Work.behaveActivity at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals first
    | (cases ran; done)
    | (cases ran; exact kept.signal (.complete may))
    | (rename_i detail _
       cases ran
       exact waits carried (by simp [OpenKind.created, OpenKind.view]) (ops.openUserTask _ detail _ formed member begun unstarted role isActivity).1)
    | (cases ran; exact waits carried (by simp [OpenKind.created, OpenKind.view]) (ops.openMessage _ _ _ formed member begun unstarted role isActivity).1)
    | (cases ran
       have crossed : Carried (fun _ => False) ctx (s.crossJob ctx.program host) := carried.journal (ops.crossJob s host formed member) (by
         rw [crossJob_eq]; split
         · rw [activate_eq, issue_eq]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl s).items⟩, .issues rfl rfl (tabled_insert _ _ _) rfl⟩
         · exact .refl s) (by
         rw [crossJob_eq]; split
         · rw [activate_eq, issue_eq]
         · rfl)
       exact waits crossed (by simp [OpenKind.created, OpenKind.view])
         (Laws.Work.crossedEffect_keeps ops formed member begun unstarted role isActivity _))
    | skip
  · unfold Feature.Work.evaluateDecision at ran
    simp only [bind, Except.bind] at ran
    have decided : ∀ fact, Carried (fun _ => False) ctx (s.recordDecision fact) := fun fact => carried.journal (ops.decide s fact formed) (by
      rw [recordDecision_eq]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl s).items⟩, .same rfl rfl rfl rfl⟩) (by rw [recordDecision_eq])
    have wrote : ∀ {u v : State} {scope : ScopeOccurrenceId} {writes : List (String × Value)} {source : WriteSource},
        Feature.Data.writeOutputs ctx scope writes { rule := .outward, source } u = .ok v → Carried (fun _ => False) ctx u →
        Upkept ctx (fun _ => False) (Excused ctx) v :=
      fun ran held => writeOutputs_upkept plain ⟨rfl, rfl⟩ (fun same => by cases same) held.1 held.2 ran
    have still : ∀ fact, Endable ctx (s.recordDecision fact) host.id := fun fact => by
      exact may.same (by rw [recordDecision_eq]) (by rw [recordDecision_eq])
    repeat' split at ran
    all_goals cases ran
    all_goals first
      | exact (decided _).2.signal (.complete (still _))
      | exact ((decided _).2.signal (.write ⟨rfl, rfl⟩)).signal (.complete ((still _).signal _))
      | exact (wrote (by assumption) (decided _)).signal (.complete ((writeOutputs_shrinks (by assumption)).ends (still _)))
  · unfold Feature.Work.Call.invoke at ran
    simp only [bind, Except.bind] at ran
    repeat' split at ran
    all_goals first
      | (cases ran; done)
      | (rename_i stands
         rw [unstood _ (Laws.Work.calledProcess_mem (by assumption)) _ (by assumption)] at stands; cases stands)
      | skip
    cases ran
    rename_i opened _
    rw [openCalled] at opened
    refine invoked_upkept apart ops kept formed member begun role unowned (calledStart_typed (by assumption)) opened ?_
    obtain ⟨found, located, typed⟩ := Option.bind_eq_some_iff.mp activity
    refine .of_activity located typed (by rw [‹payload.work = _›, Laws.IL.call?_call]) ?_
    rw [Laws.Step.activity?_some typed, Laws.IL.header_activity]
    exact Laws.Work.calledProcess_bound (by assumption)

/-! ## The begin of each element kind -/

/-- A held occurrence touches no condition. -/
theorem Upkept.holds {awaits : OpenItem → Prop} (kept : Upkept ctx awaits (Excused ctx) s) {host : Occurrence} (unhung : Unhung s host.id) :
    Upkept ctx awaits (Excused ctx) (s.hold host) :=
  have held := hold_rekinds unhung
  kept.same held.1 held.2

/-- Nothing hangs on a begun occurrence bare of items. -/
theorem unhung_bare {host : Occurrence} (bare : ∀ item ∈ itemList s.openItems, item.attachedTo ≠ some host.id ∧ item.id.occurrence ≠ host.id) : Unhung s host.id :=
  fun item inside at_ => (bare item inside).1 (by unfold OpenItem.attachedTo; rw [at_]; rfl)

theorem enterInputs_slots (framed : Bool) (header : Header) (inputs : List (String × Value)) (host : Occurrence) :
    (Feature.Work.enterInputs framed header inputs host s).slots = s.slots := by
  rw [Laws.Work.enterInputs_eq]
  split
  · rfl
  · rw [enterScope_eq]; unfold State.recordOwned; rw [recordWrites_eq]

theorem enterInputs_items (framed : Bool) (header : Header) (inputs : List (String × Value)) (host : Occurrence) :
    (Feature.Work.enterInputs framed header inputs host s).openItems = s.openItems := by
  rw [Laws.Work.enterInputs_eq]
  split
  · rfl
  · rw [enterScope_eq]; unfold State.recordOwned; rw [recordWrites_eq]

/-- An Activity's entry opens and closes nothing. -/
theorem enterActivity_items {header : Header} {payload : ActivityPayload} {host : Occurrence} {result : Option (List (String × Value))}
    (ran : Feature.Work.enterActivity Feature.Data.writeOutputs ctx header payload host s = .ok (t, result)) : t.openItems = s.openItems := by
  have locals : ∀ {u : State} {inputs}, u.openItems = s.openItems →
      (Feature.Work.enterLocal ctx.program header payload inputs host u).openItems = s.openItems := fun {u inputs} same => by
    unfold Feature.Work.enterLocal
    split
    · unfold State.bindLocals; rw [recordWrites_eq]; exact same
    · rw [enterInputs_items]; exact same
  unfold Feature.Work.enterActivity at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals cases ran
  all_goals first
    | (rw [Laws.Hooks.hold_eq, putHeld_eq]; done)
    | exact locals rfl
    | exact locals (Laws.Work.enterProperties_keeps (motive := fun u => u.openItems = s.openItems)
        (fun _ _ _ _ _ held wrote => (Laws.Data.writeOutputs_inPlace wrote).2.2.2.2.2.trans held) rfl (by assumption))

/-- An Activity's entry that goes on holds nothing. -/
theorem enterActivity_held {header : Header} {payload : ActivityPayload} {host : Occurrence} {inputs : List (String × Value)}
    (ran : Feature.Work.enterActivity Feature.Data.writeOutputs ctx header payload host s = .ok (t, some inputs)) {id : OccurrenceId}
    (unheld : s.slots.heldMap[id]? = none) : t.slots.heldMap[id]? = none := by
  have locals : ∀ {u : State} {inputs}, u.slots.heldMap[id]? = none →
      (Feature.Work.enterLocal ctx.program header payload inputs host u).slots.heldMap[id]? = none := fun {u inputs} same => by
    unfold Feature.Work.enterLocal
    split
    · unfold State.bindLocals; rw [recordWrites_eq]; exact same
    · rw [enterInputs_slots]; exact same
  unfold Feature.Work.enterActivity at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals cases ran
  all_goals first
    | exact locals unheld
    | exact locals (Laws.Work.enterProperties_keeps (motive := fun u => u.slots.heldMap[id]? = none)
        (fun _ _ _ _ _ held wrote => (writeOutputs_shrinks wrote).held.absent held) unheld (by assumption))

/-- **An Activity's entry logs no write**, where its User Task has no properties, and queues nothing. -/
theorem enterActivity_logs {header : Header} {payload : ActivityPayload} {host : Occurrence} {inputs : List (String × Value)}
    (none_ : ∀ task, payload.work = .user task → task.properties = [])
    (ran : Feature.Work.enterActivity Feature.Data.writeOutputs ctx header payload host s = .ok (t, some inputs)) : Logged s t := by
  have empty : ((payload.work.user?.map (·.properties)).getD []) = [] := by
    cases work : payload.work <;> simp only [Work.user?, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some]
    exact none_ _ work
  unfold Feature.Work.enterActivity at ran
  dsimp only at ran
  rw [empty] at ran
  simp only [bind, Except.bind, List.isEmpty_nil, ite_true] at ran
  repeat' split at ran
  all_goals cases ran
  unfold Feature.Work.enterLocal
  split
  · unfold State.bindLocals; rw [recordWrites_eq]; exact ⟨rfl, rfl⟩
  · rw [Laws.Work.enterInputs_eq]
    split
    · exact ⟨rfl, rfl⟩
    · rw [enterScope_eq]; unfold State.recordOwned; rw [recordWrites_eq]; exact ⟨rfl, rfl⟩

/-- An interruption logs no write and queues nothing. -/
theorem interruptInside_logs (formed : WellFormed ctx.program s) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) (handled : Option InstanceFailure) :
    Logged s (ctx.interruptInside scope keep handled s) ∧ allSignals (ctx.interruptInside scope keep handled s) = allSignals s := by
  have cut : Cut s (s.withdrawHost scope) := by
    rcases withdrawHost_cases s scope with same | ⟨host, same⟩ <;> rw [same]
    · exact .refl _
    · exact .disarm formed.rangeKeyed formed.attached host
  have cleared : Logged s ((s.withdrawHost scope).clearInside ctx.positionLe scope keep) ∧
      allSignals ((s.withdrawHost scope).clearInside ctx.positionLe scope keep) = allSignals s :=
    ⟨cut.log.trans (by unfold State.clearInside State.recordCancelled; exact ⟨rfl, rfl⟩), (allSignals_clearInside ..).trans cut.queued⟩
  unfold Ctx.interruptInside
  dsimp only
  split <;> split <;> (try rw [handling_eq]) <;> (try rw [interrupt_eq]) <;> exact cleared

/-- **A Scope's entry that goes on logs no write and queues nothing.** -/
theorem enterSubProcess_logs {header : Header} {payload : ScopePayload} {occurrence : Occurrence} {entry : ScopeEntry} {scope : ScopeOccurrenceId}
    (formed : WellFormed ctx.program s) (ran : Feature.Scopes.enterSubProcess ctx header payload occurrence entry s = .ok (t, some scope)) :
    Logged s t ∧ allSignals t = allSignals s := by
  have enters : ∀ {u w : State}, Feature.Scopes.enter ctx header payload occurrence (.ok (w, none)) u = .ok (t, some scope) → Logged u t ∧ allSignals t = allSignals u := by
    intro u w ran
    unfold Feature.Scopes.enter at ran
    simp only [bind, Except.bind] at ran
    repeat' split at ran
    all_goals cases ran
    rw [enterScope_eq]; unfold State.recordOwned; rw [recordWrites_eq]
    exact ⟨⟨rfl, rfl⟩, rfl⟩
  unfold Feature.Scopes.enterSubProcess at ran
  dsimp only at ran
  repeat' split at ran
  all_goals first
    | cases ran; done
    | exact enters ran
    | (have clears := interruptInside_logs formed occurrence.scope (occurrence.id :: entry.inner.toList) entry.handled
       have into := enters ran
       exact ⟨clears.1.trans into.1, into.2.trans clears.2⟩)

/-- A Scope's entry that holds its occurrence found an input unavailable. -/
theorem enterSubProcess_waits {header : Header} {payload : ScopePayload} {occurrence : Occurrence} {entry : ScopeEntry}
    (ran : Feature.Scopes.enterSubProcess ctx header payload occurrence entry s = .ok (t, none)) :
    ∃ context, ctx.evaluateMappings context payload.envelope.inputs = .ok none := by
  have enters : ∀ {u : State} {unavailable}, Feature.Scopes.enter ctx header payload occurrence unavailable u = .ok (t, none) →
      ∃ context, ctx.evaluateMappings context payload.envelope.inputs = .ok none := by
    intro u unavailable ran
    unfold Feature.Scopes.enter at ran
    obtain ⟨inputs, evaluated, ran⟩ := Laws.ok_bind ran
    cases inputs with
    | none => exact ⟨_, evaluated⟩
    | some _ => cases ran
  unfold Feature.Scopes.enterSubProcess at ran
  dsimp only at ran
  repeat' split at ran
  all_goals first
    | cases ran; done
    | exact enters ran

/-- **Where an early interruption of a begin may stand**: the begin finds every earlier write offered and carries no offers; the start values it carries, if
any, are written only by a unit that may withdraw by them (`Waits.carries`), which its end state's queue may show. -/
def Early (ctx : Ctx) (element : ElementId) (offers : List WriteEvent) (writes : List (String × Value)) (s t : State) : Prop :=
  s.draft.offered = s.writes.length ∧ offers = [] ∧
    (writes = [] ∨ Unheld ctx element ∧ ((∀ signal ∈ allSignals t, signal ∈ allSignals s ∨ Shot signal) → Waits.carries))

/-- The hooks a begin runs, as `Kernel.Registry.hooks` registers them. -/
structure Begins (ctx : Ctx) (hooks : Hooks) (work : Feature.Work.WorkHooks) : Prop where
  openBegun : hooks.openBegun = openBegun
  evaluateRoot : hooks.evaluateRoot = evaluateRoot
  arriveStart : hooks.arriveStart = Feature.Starts.arriveStart
  enterActivity : hooks.enterActivity = Feature.Work.enterActivity Feature.Data.writeOutputs
  openTimers : hooks.openTimers = Feature.Work.openTimers work
  behaveActivity : hooks.behaveActivity = Feature.Work.behaveActivity work Feature.Data.writeOutputs
  openCalled : work.openCalled = openStarts
  opensArms : hooks.opensArms = Feature.Flow.opensArms
  arriveGateway : hooks.arriveGateway = Feature.Flow.arriveGateway
  arriveLink : hooks.arriveLink = Feature.Flow.arriveLink
  enterEvent : hooks.enterEvent = Feature.Work.enterEvent
  openCatch : hooks.openCatch = openCatch
  behaveCatch : hooks.behaveCatch = behaveCatch
  enterSubProcess : hooks.enterSubProcess = Feature.Scopes.enterSubProcess
  behaveSubProcess : hooks.behaveSubProcess = Feature.Scopes.behaveSubProcess
  standBefore : hooks.standBefore = Feature.Flow.standBefore
  enterBody : hooks.enterBody = Feature.MultiInstance.enterBody
  behaveBody : hooks.behaveBody = Feature.MultiInstance.behaveBody
  arriveThrow : hooks.arriveThrow = Feature.Propagation.arriveThrow
  unheard : ∀ event root s, hooks.processListen ctx event root s = .ok s

/-- What admission says of a program the lane walks. -/
structure Admits (ctx : Ctx) : Prop where
  edge : ctx.program.options.conditionalRetrigger = .edge
  plain : NamesDecide ctx
  apart : Apart ctx
  unbound : ∀ id, (ctx.program.element? id).isSome = true → ctx.program.boundary? id = none
  /-- An instance that is its own frame binds no inputs (`activity.inputMappings`). -/
  unmapped : ∀ id header payload, (ctx.program.element? id).bind (·.activity?) = some (header, payload) →
    Feature.Work.instanceFrames payload = true → payload.envelope.inputs = []
  named : ∀ element ∈ ctx.program.elements, ctx.program.element? element.header.id = some element
  /-- No User Task has properties (`work.user.property`). -/
  unpropertied : ∀ id header payload, (ctx.program.element? id).bind (·.activity?) = some (header, payload) → ∀ task, payload.work = .user task → task.properties = []
  /-- No Terminate End stands as a job (`job.asynchronous.event`). -/
  unmarked : ∀ element, (ctx.program.element? element).any (·.jobBefore) = true → ¬ Terminates ctx element
  ordered : ctx.program.options.branchSchedule = .orderInvariant
  /-- No body holds counters (`profile.multiInstanceCounters.cibLocals.orderInvariant`). -/
  uncounted : ctx.program.options.multiInstanceCounters = .none
  /-- No called start stands as its job (`job.asynchronous.calledStart`). -/
  unstood : ∀ process ∈ ctx.program.processes, ∀ start, ctx.program.calledStart? process = some start → ctx.program.startStands start.id = false

/-- An identity has one occurrence. -/
theorem same_occurrence {program : Program} (formed : WellFormed program s) {one two : Occurrence} (first : one ∈ s.occurrences) (second : two ∈ s.occurrences)
    (same : one.id = two.id) : one = two := by
  obtain ⟨id, at_⟩ := mem_occurrenceList.mp first
  obtain ⟨id', at'⟩ := mem_occurrenceList.mp second
  have keyed := formed.distinct.occurrencesKeyed _ _ at_
  have keyed' := formed.distinct.occurrencesKeyed _ _ at'
  rw [← keyed, same, keyed', at'] at at_
  exact (Option.some.inj at_).symm

/-- **An Activity's begin in the lane**: held, or run to its behaviour. `unhung` holds of a fresh occurrence, on which nothing hangs. -/
theorem beginActivity_upkept {base : Program → State → Prop} {pick : Laws.Step.Pick} (implies : ∀ program state, base program state → WellFormed program state)
    (phases : Laws.Step.BodyPhases base pick) {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : Laws.Step.HookContract hooks hookWrites base)
    (pipeline : Pipeline hooks ctx) {work : Feature.Work.WorkHooks} (begins : Begins ctx hooks work) (admits : Admits ctx)
    (ops : Laws.Work.WorkOps ctx.program (WellFormed ctx.program))
    {header : Header} {payload : ActivityPayload} {host : Occurrence} (based : base ctx.program s)
    (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (member : host ∈ s.occurrences) (begun : host.begun = true)
    (unheld : s.slots.heldMap[host.id]? = none) (drained : s.draft.offered = s.writes.length)
    (unstarted : (ctx.program.element? host.element).bind (·.start?) = none) (role : host.role = .element)
    (unowned : Laws.Flow.OwnsNone s host.id) (named : header.id = host.element)
    (activity : (ctx.program.element? host.element).bind (·.activity?) = some (header, payload))
    (unhung : ∀ item ∈ itemList s.openItems, (itemCondition? ctx item).isSome = true → item.kind.view.conditional ≠ none → item.attachedTo = some host.id →
      Step.opensBoundaries payload.envelope = true)
    (ran : Step.runStages hooks ctx host (Step.activityEntry hooks ctx header payload host) s = .ok t) :
    t = s.hold host ∨ Upkept ctx (fun _ => False) (Excused ctx) t := by
  obtain ⟨entered, _, entering, stages⟩ := Laws.Step.runStages_ok ran
  obtain ⟨inputs, entry, rfl⟩ := Laws.Step.activityEntry_ok entering
  obtain ⟨enteredBase, proceeds⟩ := contract.enterActivity _ _ _ _ _ _ _ based member begun named
    (Laws.Step.unscoped_of Laws.Step.activity?_scope? (by rw [activity]; rfl)) unowned entry
  rw [begins.enterActivity] at entry
  have items := enterActivity_items entry
  have ran_ := entry
  have entered_ := enterActivity_upkept admits.plain (admits.unmapped _ _ _ activity) (kept.awaitsMore fun _ => False.elim)
    (implies _ _ based) (implies _ _ enteredBase) entry
  rcases stages with ⟨nothing, rfl⟩ | ⟨next, proceeding, staged⟩
  · obtain rfl := Option.map_eq_none_iff.mp nothing
    rw [← begins.enterActivity] at entry
    rcases entered_ with ⟨held, -⟩ | -
    · exact .inl held
    · rcases Laws.Work.enterActivity_eq (begins.enterActivity ▸ entry) with ⟨held, -⟩ | ⟨_, _, some_, -⟩
      · exact .inl held
      · cases some_
  obtain ⟨inputs, rfl, rfl⟩ := Option.map_eq_some_iff.mp proceeding
  obtain ⟨stands, standing, roots⟩ := proceeds rfl
  have keptE := entered_.resolve_left fun held => nomatch held.2
  have logs := enterActivity_logs (admits.unpropertied _ _ _ activity) ran_
  refine .inr (afterEntry_upkept implies phases contract pipeline begins.openBegun admits.edge admits.apart (caught := false) enteredBase keptE stands begun standing (enterActivity_held ran_ unheld)
    ⟨fun opens => .inr (by rw [Laws.IL.activity_envelope activity]; exact Laws.Step.opensBoundaries_single opens), fun _ none_ => by cases none_⟩
    (fun item inside => unhung item (items ▸ inside)) (fun item inside same => ⟨rfl, fun condition => by
      obtain ⟨found, present, foundId, element, -⟩ := (implies _ _ enteredBase).owned.itemOccurrences item inside
      obtain rfl := same_occurrence (implies _ _ enteredBase) present stands (foundId.trans same)
      unfold itemCondition? at condition; rw [← element, activity_conditionless admits.unbound activity] at condition; cases condition⟩) nofun
    (.inr (.inl ⟨rfl, by rw [logs.1, logs.2]; exact drained⟩)) (fun _ none_ => by cases none_)
    (fun openedBase frame timing => ?_) (fun armedBase frame keptA behaved => ?_) staged)
  · have framed := (contract.openTimers _ _ _ _ _ _ openedBase (frame.occurrences _ stands) begun (frame.scopeStands standing) activity timing)
    dsimp only at timing
    rw [begins.openTimers] at timing
    exact openTimers_quiet admits.unbound ops (implies _ _ openedBase) (frame.occurrences _ stands) begun activity framed.1 framed.2.1 timing
  · dsimp only at behaved
    rw [begins.behaveActivity] at behaved
    exact behaveActivity_upkept admits.apart admits.plain ops begins.openCalled admits.unstood (keptA.awaitsMore fun _ awaited => nomatch awaited.2) (implies _ _ armedBase)
      (frame.occurrences _ stands) begun unstarted role (roots.of_scopes fun _ inside => frame.scopes ▸ inside) activity behaved

/-- A begin whose entry opens no scope occurrence and arms no Timer, and on whose occurrence nothing hangs, up to its behaviour. -/
theorem beginPlain_upkept {base : Program → State → Prop} {pick : Laws.Step.Pick} (implies : ∀ program state, base program state → WellFormed program state)
    (phases : Laws.Step.BodyPhases base pick) {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : Laws.Step.HookContract hooks hookWrites base)
    (pipeline : Pipeline hooks ctx) {work : Feature.Work.WorkHooks} (begins : Begins ctx hooks work) (admits : Admits ctx)
    {host : Occurrence} {boundaries : Bool} {behave : State → Outcome} (based : base ctx.program s)
    (kept : Upkept ctx (opensItem host none · = true) (Excused ctx) s) (member : host ∈ s.occurrences) (begun : host.begun = true)
    (standing : Laws.Step.ScopeStands s host.scope) (unheld : s.slots.heldMap[host.id]? = none) (opens : Laws.Step.Opens ctx.program host s boundaries none)
    (early : boundaries = false ∨ s.draft.offered = s.writes.length)
    (bare : ∀ item ∈ itemList s.openItems, item.attachedTo ≠ some host.id ∧ item.id.occurrence ≠ host.id)
    (behaves : ∀ {armed after}, base ctx.program armed → Laws.Step.BeginFrame s armed → Upkept ctx (fun _ => False) (Excused ctx) armed →
      behave armed = .ok after → Upkept ctx (fun _ => False) (Excused ctx) after)
    (ran : Step.afterEntry hooks ctx host { boundaries, behave } s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t :=
  afterEntry_upkept implies phases contract pipeline begins.openBegun admits.edge admits.apart (caught := false) based kept member begun standing unheld opens
    (fun item inside _ _ hangs => absurd hangs (bare item inside).1) (fun item inside same => absurd same (bare item inside).2) nofun
    (early.elim (fun none_ => .inl ⟨none_, rfl, rfl⟩) fun paid => .inr (.inl ⟨rfl, paid⟩)) (fun _ none_ => by cases none_)
    (fun _ _ timing => by cases timing; exact .inl rfl)
    (fun armedBase frame keptA behaved => behaves armedBase frame (keptA.awaitsMore fun _ awaited => nomatch awaited.2) behaved) ran

/-- **A Gateway's begin in the lane.** -/
theorem beginGateway_upkept {base : Program → State → Prop} {pick : Laws.Step.Pick} (implies : ∀ program state, base program state → WellFormed program state)
    (phases : Laws.Step.BodyPhases base pick) {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : Laws.Step.HookContract hooks hookWrites base)
    (pipeline : Pipeline hooks ctx) {work : Feature.Work.WorkHooks} (begins : Begins ctx hooks work) (admits : Admits ctx)
    {settled : State → OccurrenceId → Prop} (ops : Laws.Flow.JoinOps ctx.program (WellFormed ctx.program) settled)
    {header : Header} {payload : GatewayPayload} {host : Occurrence} (may : ∀ {u : State} {id}, WellFormed ctx.program u → settled u id → Endable ctx u id) (based : base ctx.program s)
    (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (member : host ∈ s.occurrences) (begun : host.begun = true)
    (standing : Laws.Step.ScopeStands s host.scope) (unheld : s.slots.heldMap[host.id]? = none) (drained : s.draft.offered = s.writes.length) (named : (ctx.program.element? host.element).bind (·.gateway?) = some (header, payload))
    (bare : ∀ item ∈ itemList s.openItems, item.attachedTo ≠ some host.id ∧ item.id.occurrence ≠ host.id)
    (ran : Step.runStages hooks ctx host (Step.gatewayEntry hooks ctx header payload host) s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  obtain ⟨element, found, gateway⟩ := Option.bind_eq_some_iff.mp named
  obtain ⟨_, _, entering, stages⟩ := Laws.Step.runStages_ok ran
  rw [Laws.Step.gatewayEntry_eq] at entering
  cases entering
  rcases stages with ⟨absent, _⟩ | ⟨_, proceeding, staged⟩
  · cases absent
  cases proceeding
  refine beginPlain_upkept implies phases contract pipeline begins admits based (kept.awaitsMore fun _ => False.elim) member begun standing unheld
    ⟨fun _ => .inr (by rw [Laws.IL.gateway_envelope named]; rfl), fun _ none_ => by cases none_⟩ (.inr drained) bare (fun armedBase frame keptA arrived => ?_) staged
  rw [begins.arriveGateway] at arrived
  exact (Laws.Flow.arriveGateway_keeps (join_carried ops may) ⟨implies _ _ armedBase, keptA⟩ (frame.occurrences _ member) begun
    ⟨element, gateway, .inl found⟩ arrived).2

/-- **A Link Event's begin in the lane.** -/
theorem beginLink_upkept {base : Program → State → Prop} {pick : Laws.Step.Pick} (implies : ∀ program state, base program state → WellFormed program state)
    (phases : Laws.Step.BodyPhases base pick) {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : Laws.Step.HookContract hooks hookWrites base)
    (pipeline : Pipeline hooks ctx) {work : Feature.Work.WorkHooks} (begins : Begins ctx hooks work) (admits : Admits ctx)
    {header : Header} {payload : EventPayload} {host : Occurrence} (based : base ctx.program s)
    (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (member : host ∈ s.occurrences) (begun : host.begun = true)
    (standing : Laws.Step.ScopeStands s host.scope) (unheld : s.slots.heldMap[host.id]? = none)
    (isLink : ∃ name, payload.role = .linkCatch name ∨ payload.role = .linkThrow name)
    (bare : ∀ item ∈ itemList s.openItems, item.attachedTo ≠ some host.id ∧ item.id.occurrence ≠ host.id)
    (ran : Step.runStages hooks ctx host (Step.eventEntry hooks ctx header payload host) s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  obtain ⟨_, _, entering, stages⟩ := Laws.Step.runStages_ok ran
  rw [Laws.Step.eventEntry_link isLink] at entering
  cases entering
  rcases stages with ⟨absent, _⟩ | ⟨_, proceeding, staged⟩
  · cases absent
  cases proceeding
  refine beginPlain_upkept implies phases contract pipeline begins admits based (kept.awaitsMore fun _ => False.elim) member begun standing unheld .nothing (.inl rfl) bare
    (fun armedBase frame keptA linked => ?_) staged
  rw [begins.arriveLink] at linked
  unfold Feature.Flow.arriveLink Feature.Flow.signalComplete at linked
  repeat' split at linked
  all_goals cases linked
  all_goals exact keptA.signal (.complete (endable_begun (implies _ _ armedBase) (frame.occurrences _ member) begun))

/-- An instance's delayed writes offered at its start Event's begin leave every condition accurate or excused. -/
theorem offerEntry_upkept {base : Program → State → Prop} (implies : ∀ program state, base program state → WellFormed program state)
    {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : Laws.Step.HookContract hooks hookWrites base)
    (pipeline : Pipeline hooks ctx) (edge : ctx.program.options.conditionalRetrigger = .edge) {host : Occurrence} {interrupted : Bool}
    (based : base ctx.program s) (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (member : host ∈ s.occurrences)
    (bare : ∀ item ∈ itemList s.openItems, item.attachedTo ≠ some host.id ∧ item.id.occurrence ≠ host.id)
    (ran : Step.offerEntry hooks ctx host s = .ok (t, interrupted)) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  obtain ⟨offered, offering, rfl⟩ := Laws.Step.offerEntry_ok ran
  obtain ⟨offeredBase, frame, -⟩ := contract.evaluateBegun _ _ _ _ _ _ _ _ based offering
  rw [pipeline.begun] at offering
  obtain ⟨same, settled⟩ := begun_upkept edge (kept.awaitsMore fun _ => False.elim) (implies _ _ based) (implies _ _ offeredBase) member
    (frame.occurrences _ member) (fun _ none_ => by cases none_) (fun item inside _ _ hangs => absurd hangs (bare item inside).1)
    (fun _ none_ => by cases none_) (fun _ _ _ => rfl) (fun item inside _ same => absurd same (bare item inside).2) (fun _ inside => inside)
    (.inr (.inl fun item inside => by unfold opensItem; simp [(bare item inside).1, (bare item inside).2])) offering
  refine ⟨by simp [same.writes], fun item inside trigger condition => ?_, (kept.sorts.rekinds same).marked _⟩
  rcases settled item inside trigger condition with accurate | excused | ⟨own, -⟩
  · exact .inl (accurate.reads rfl rfl rfl rfl)
  · exact .inr (.inr (.inr (excused.moved ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl offered).items⟩ item.kind)))
  · obtain ⟨old, kind, at_, rfl⟩ := same.back (implies _ _ based).distinct.items inside
    exact absurd own (bare old (mem_itemList.mpr ⟨_, at_⟩)).2

/-- **S, off what the items hold**: the scope occurrence of a start's item declares its Event Sub-Process (`StartsPlaced`), and a Conditional
start stands alone (`Sorts.single`). -/
theorem Sorts.findable (sorts : Sorts ctx s) (apart : Apart ctx) (formed : WellFormed ctx.program s) (scope : ScopeOccurrenceId) : Findable ctx s scope := by
  rintro item inside at_ rfl _ met
  refine ⟨?_, fun other inside' element lies passive => sorts.single item inside other inside' at_ (passive_start.mp passive) lies element met⟩
  obtain ⟨child, declared, startOf⟩ := sorts.starts item inside at_
  obtain ⟨placed, listed, start, member, named, under⟩ := formed.startsPlaced item inside at_
  rw [← childrenOf_declaredAt] at listed
  obtain ⟨header, payload, triggered, isScope, starts, found⟩ := startOf
  obtain ⟨start', member', named', under'⟩ := Laws.Subscriptions.startEvent_under found
  obtain rfl := Laws.Admission.Flow.unique_of_nodup_map apart.ids start member start' member' (named.trans named'.symm)
  obtain rfl := Laws.Admission.Flow.unique_of_nodup_map apart.ids child declared placed (children_declared listed)
    (by rw [Laws.Step.scope?_header isScope]; exact Option.some.inj (under'.symm.trans under))
  exact ⟨child, listed, header, payload, triggered, isScope, starts, found⟩

/-- **An instance's start in the lane** (`Step.openInstance`): what stood unevaluated on its root's starts is evaluated. -/
theorem openInstance_settles {hooks : Hooks} {work : Feature.Work.WorkHooks} (begins : Begins ctx hooks work) (admits : Admits ctx)
    {root : ScopeOccurrenceId} {interrupted : Bool} (formed : WellFormed ctx.program s) (bound : s.draft.offered ≤ s.writes.length)
    (settled : ∀ item ∈ itemList s.openItems, ∀ trigger, itemCondition? ctx item = some trigger →
      Accurate ctx s item trigger ∨ (item.site = .start ∧ item.scope = root) ∨ Excused ctx s item)
    (sorts : Sorts ctx s) (ran : Step.openInstance hooks ctx root s = .ok (t, interrupted)) :
    Settled ctx t ∧ t.draft.offered ≤ t.writes.length ∧ (∀ item ∈ itemList t.openItems, ∃ old ∈ itemList s.openItems, old.id = item.id ∧ old.attachedTo = item.attachedTo) ∧
      Sorts ctx t := by
  rw [Laws.Step.openInstance_eq, begins.unheard, begins.evaluateRoot] at ran
  obtain ⟨heard, listened, ran⟩ := Laws.ok_bind ran
  cases listened
  obtain ⟨⟨evaluated, cut⟩, evaluation, ran⟩ := Laws.ok_bind ran
  obtain ⟨same, each⟩ := root_free admits.edge settled formed (sorts.findable admits.apart formed root) evaluation
  have back : ∀ item ∈ itemList evaluated.openItems, ∃ old ∈ itemList s.openItems, old.id = item.id ∧ old.attachedTo = item.attachedTo :=
    fun item inside => by
      obtain ⟨old, kind, at_, rfl⟩ := same.back formed.distinct.items inside
      exact ⟨old, mem_itemList.mpr ⟨_, at_⟩, rfl, rfl⟩
  cases cut <;> simp only [Bool.false_eq_true, ↓reduceIte] at ran <;> cases ran
  · exact ⟨each, by rw [same.offered, same.writes]; exact bound, back, sorts.rekinds same⟩
  · rw [Laws.Step.markOffered_ran]
    refine ⟨fun item inside trigger condition => (each item inside trigger condition).imp (·.reads rfl rfl rfl rfl) fun excused => ?_, by simp [same.writes], back, (sorts.rekinds same).marked _⟩
    exact excused.moved ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl evaluated).items⟩ item.kind

/-- **A start Event's begin in the lane.** Where it starts its instance, the conditions on its root's starts may stand unevaluated: a called
root's, which the Call opened. The root's own were evaluated before the begin (`Step.beginRoot`), or it armed none (`Laws.Flow.DefersArming`). -/
theorem beginStart_upkept {base : Program → State → Prop} {pick : Laws.Step.Pick} (implies : ∀ program state, base program state → WellFormed program state)
    (phases : Laws.Step.BodyPhases base pick) {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : Laws.Step.HookContract hooks hookWrites base)
    (pipeline : Pipeline hooks ctx) {work : Feature.Work.WorkHooks} (begins : Begins ctx hooks work) (admits : Admits ctx)
    (ops : Laws.Starts.StartsOps (WellFormed ctx.program)) {header : Header} {payload : StartPayload} {host : Occurrence} (based : base ctx.program s)
    (bound : s.draft.offered ≤ s.writes.length) (sorts : Sorts ctx s)
    (settled : ∀ item ∈ itemList s.openItems, ∀ trigger, itemCondition? ctx item = some trigger → Accurate ctx s item trigger ∨
      (item.site = .start ∧ item.scope = host.scope ∧ Step.startsInstance s host.scope = true ∧ (host.scope == State.root && (ctx.program.standingStart? header.id).isNone) = false) ∨
        Excused ctx s item)
    (member : host ∈ s.occurrences) (begun : host.begun = true)
    (standing : Laws.Step.ScopeStands s host.scope) (unheld : s.slots.heldMap[host.id]? = none)
    (bare : ∀ item ∈ itemList s.openItems, item.attachedTo ≠ some host.id ∧ item.id.occurrence ≠ host.id)
    (ran : Step.runStages hooks ctx host (Step.startEntry hooks ctx header payload host) s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  obtain ⟨_, _, entering, stages⟩ := Laws.Step.runStages_ok ran
  rw [Laws.Step.startEntry_eq] at entering
  have arrive : ∀ {u v : State}, base ctx.program u → host ∈ u.occurrences → Upkept ctx (fun _ => False) (Excused ctx) u →
      hooks.arriveStart ctx header payload host u = .ok v → Upkept ctx (fun _ => False) (Excused ctx) v := fun baseU stands keptU arrived => by
    rw [begins.arriveStart] at arrived
    exact (Laws.Starts.arriveStart_keeps (starts_carried ops) ⟨implies _ _ baseU, keptU⟩ stands begun arrived).2
  have delayed : ∀ {u v : State}, base ctx.program u → host ∈ u.occurrences → Upkept ctx (fun _ => False) (Excused ctx) u →
      (∀ item ∈ itemList u.openItems, item.attachedTo ≠ some host.id ∧ item.id.occurrence ≠ host.id) →
      Step.offerDelayed hooks ctx host (hooks.arriveStart ctx header payload host) u = .ok v → Upkept ctx (fun _ => False) (Excused ctx) v :=
    fun baseU stands keptU bareU ran => by
      rw [Laws.Step.offerDelayed_eq] at ran
      obtain ⟨⟨offered, cut⟩, offering, ran⟩ := Laws.ok_bind ran
      obtain ⟨offeredBase, offeredFrame⟩ := Laws.Step.offerEntry_keeps contract phases.offered baseU offering
      have keptO := offerEntry_upkept implies contract pipeline admits.edge baseU keptU stands bareU offering
      dsimp only at ran
      split at ran
      · cases ran; exact keptO
      · exact arrive offeredBase (offeredFrame.occurrences _ stands) keptO ran
  -- A begin of an occurrence that opens nothing hands its behaviour a state whose items are the entered ones'.
  have proceed : ∀ {u : State}, base ctx.program u → host ∈ u.occurrences → Laws.Step.ScopeStands u host.scope → Upkept ctx (fun _ => False) (Excused ctx) u →
      (∀ item ∈ itemList u.openItems, item.attachedTo ≠ some host.id ∧ item.id.occurrence ≠ host.id) →
      Step.afterEntry hooks ctx host { behave := Step.offerDelayed hooks ctx host (hooks.arriveStart ctx header payload host) } u = .ok t →
      Upkept ctx (fun _ => False) (Excused ctx) t := fun {u} baseU stands standingU keptU bareU staged => by
    unfold Step.afterEntry Step.openStage at staged
    exact delayed baseU stands keptU bareU (by simpa [pipeline.silent, bind, Except.bind] using staged)
  split at entering
  · rename_i inner
    cases entering
    rcases stages with ⟨absent, _⟩ | ⟨_, proceeding, staged⟩
    · cases absent
    cases proceeding
    have kept : Upkept ctx (fun _ => False) (Excused ctx) s := Settled.upkept (fun item inside trigger condition =>
      (settled item inside trigger condition).imp_right fun rest => rest.resolve_left fun ⟨_, _, starts, _⟩ => by simp [starts] at inner) bound sorts
    exact beginPlain_upkept implies phases contract pipeline begins admits based (kept.awaitsMore fun _ => False.elim) member begun standing unheld .nothing (.inl rfl) bare
      (fun armedBase frame keptA arrived => arrive armedBase (frame.occurrences _ member) keptA arrived) staged
  rename_i inner
  have opens : Step.startsInstance s host.scope = true := by simpa using inner
  split at entering
  · rename_i evaluated
    cases entering
    rcases stages with ⟨absent, _⟩ | ⟨_, proceeding, staged⟩
    · cases absent
    cases proceeding
    exact proceed based member standing (Settled.upkept (fun item inside trigger condition =>
      (settled item inside trigger condition).imp_right fun rest => rest.resolve_left fun ⟨_, _, _, no⟩ => by rw [evaluated] at no; cases no) bound sorts) bare staged
  obtain ⟨⟨started, interrupted⟩, starting, entering⟩ := Laws.ok_bind entering
  obtain ⟨startedBase, startedFrame⟩ := Laws.Step.openInstance_keeps contract phases based starting
  obtain ⟨each, boundT, back, sorted⟩ := openInstance_settles begins admits (implies _ _ based) bound
    (fun item inside trigger condition => (settled item inside trigger condition).imp_right (·.imp_left fun h => ⟨h.1, h.2.1⟩)) sorts starting
  have bareT : ∀ item ∈ itemList started.openItems, item.attachedTo ≠ some host.id ∧ item.id.occurrence ≠ host.id := fun item inside => by
    obtain ⟨old, was, named, hung⟩ := back item inside
    rw [← hung, ← named]; exact bare old was
  cases interrupted <;> simp only [Bool.false_eq_true, ↓reduceIte] at entering <;> cases entering
  · rcases stages with ⟨absent, _⟩ | ⟨_, proceeding, staged⟩
    · cases absent
    cases proceeding
    exact proceed startedBase (startedFrame.occurrences _ member) (startedFrame.scopeStands standing) (each.upkept boundT sorted) bareT staged
  · rcases stages with ⟨_, rfl⟩ | ⟨_, proceeding, _⟩
    · exact each.upkept boundT sorted
    · cases proceeding

/-- An occurrence's own item, opened: it waits for what the occurrence itself does next. -/
theorem Upkept.waitsOwn {awaits : OpenItem → Prop} (kept : Upkept ctx awaits (Excused ctx) s) (formed : WellFormed ctx.program s) (kind : OpenKind)
    (host : Occurrence) (own : ∀ item : OpenItem, item.id.occurrence = host.id → awaits item)
    (formedT : WellFormed ctx.program (s.openItem kind host)) : Upkept ctx awaits (Excused ctx) (s.openItem kind host) := by
  have keyed := formed.distinct.items
  have fresh : ∀ item ∈ itemList s.openItems, item.id ≠ ⟨host.id, .wait, .fresh s.issuing (s.issueNext + 1)⟩ := fun item inside same => by
    have issued := (formed.issued.items item inside).2.2 s.issuing (s.issueNext + 1) (by rw [same])
    exact absurd (formed.issuer.below _ _ issued) (by omega)
  have adds : ∀ item ∈ itemList (s.openItem kind host).openItems, item ∈ itemList s.openItems ∨
      item.id.occurrence = host.id ∧ item.scope = host.scope ∧ item.site = .wait := fun item inside => by
    rw [openItem_eq, putItem_eq] at inside
    rcases (mem_itemList_insert keyed).mp inside with rfl | ⟨old, -⟩
    · exact .inr ⟨rfl, rfl, rfl⟩
    · exact .inl old
  refine kept.added (scope := host.scope) (site := .wait) keyed ⟨by rw [openItem_eq, putItem_eq], by rw [openItem_eq, putItem_eq], by rw [openItem_eq, putItem_eq],
    by rw [openItem_eq, putItem_eq], by rw [openItem_eq, putItem_eq]; exact ⟨rfl, rfl⟩, by rw [openItem_eq, putItem_eq]; rfl, fun item inside => ?_,
    fun item inside => (adds item inside).imp_right And.right, by rw [openItem_eq, putItem_eq], (·.waits keyed host formedT)⟩
    fun item inside _ _ => (adds item inside).imp_right fun new => .inl (own item new.1)
  obtain ⟨_, at_⟩ := mem_itemList.mp inside
  obtain rfl := keyed _ _ at_
  rw [openItem_eq, putItem_eq]; dsimp only
  rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right fun same => fresh item inside (Std.LawfulEqCmp.eq_of_compare same).symm]; exact at_

/-- An Event's frame, entered. -/
theorem enterEvent_upkept {header : Header} {payload : EventPayload} {host : Occurrence}
    (kept : Upkept ctx (opensItem host none · = true) (Excused ctx) s) (formed : WellFormed ctx.program s) (formed' : WellFormed ctx.program t)
    (ran : Feature.Work.enterEvent ctx header payload host s = .ok t) :
    Upkept ctx (opensItem host none · = true) (Excused ctx) t ∧ t.openItems = s.openItems ∧ t.slots = s.slots := by
  unfold Feature.Work.enterEvent at ran
  obtain ⟨inputs, -, ran⟩ := Laws.ok_bind ran
  cases ran
  exact ⟨enterInputs_upkept kept formed formed', enterInputs_items .., enterInputs_slots ..⟩

theorem openCatch_opens {subscription : Subscription} {host : Occurrence} (ran : openCatch ctx subscription host s = .ok t) :
    ∃ kind, t = s.openItem kind host := by
  unfold openCatch at ran
  obtain ⟨waits, -, ran⟩ := Laws.ok_bind ran
  split at ran
  · cases ran; exact ⟨_, rfl⟩
  · cases ran

theorem behaveCatch_rekinds {host : Occurrence} (keyed : KeyedBy s.openItems) (ran : behaveCatch ctx host s = .ok t) : Rekinds s t := by
  unfold behaveCatch at ran
  obtain ⟨⟨mid, fired⟩, evaluation, ran⟩ := Laws.ok_bind ran
  cases ran
  rw [evaluateItems_evaluations] at evaluation
  have whole := (evaluations_rekinds _ _ _ (fun pair inside old at_ met => by
    obtain ⟨item, member, made⟩ := List.mem_filterMap.mp inside
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp made
    rw [Laws.Hooks.ownItems_eq_filter keyed] at member
    obtain ⟨key, stored⟩ := mem_itemList.mp (List.mem_filter.mp member).1
    obtain rfl := keyed _ _ stored
    rw [stored] at at_; cases at_; exact met) evaluation).trans (fired_rekinds mid none [] fired)
  rwa [show mid.recordDropped [] = mid by rw [recordDropped_eq]; simp] at whole

/-- **A catch Event's begin in the lane**: its own item waits for its behaviour, which evaluates it. -/
theorem beginCatch_upkept {base : Program → State → Prop} {pick : Laws.Step.Pick} (implies : ∀ program state, base program state → WellFormed program state)
    (phases : Laws.Step.BodyPhases base pick) {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : Laws.Step.HookContract hooks hookWrites base)
    (pipeline : Pipeline hooks ctx) {work : Feature.Work.WorkHooks} (begins : Begins ctx hooks work) (admits : Admits ctx)
    {header : Header} {payload : EventPayload} {subscription : Subscription} {host : Occurrence} (based : base ctx.program s)
    (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (member : host ∈ s.occurrences) (begun : host.begun = true)
    (standing : Laws.Step.ScopeStands s host.scope) (unheld : s.slots.heldMap[host.id]? = none) (unstarted : (ctx.program.element? host.element).bind (·.start?) = none) (role : host.role = .element)
    (unowned : Laws.Flow.OwnsNone s host.id) (named : header.id = host.element) (isCatch : payload.role = .catch subscription)
    (reservable : Laws.IL.Reservable ctx.program host.element)
    (caught : (((ctx.program.element? host.element).bind (·.event?)).bind (·.2.catch?)).isSome = true)
    (bare : ∀ item ∈ itemList s.openItems, item.attachedTo ≠ some host.id ∧ item.id.occurrence ≠ host.id)
    (ran : Step.runStages hooks ctx host (Step.eventEntry hooks ctx header payload host) s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  obtain ⟨entered, _, entering, stages⟩ := Laws.Step.runStages_ok ran
  obtain ⟨⟨between, order⟩, rfl⟩ := Laws.Step.eventEntry_catch isCatch entering
  obtain ⟨entry, inside, entryNamed⟩ := standing
  have present : host.scope ∈ scopeIds s := List.mem_map.mpr ⟨entry, inside, entryNamed⟩
  have own : ∀ item : OpenItem, item.id.occurrence = host.id → opensItem host none item = true := fun item same => by
    unfold opensItem; simp [same]
  have kept' : Upkept ctx (opensItem host none · = true) (Excused ctx) s := kept.awaitsMore fun _ => False.elim
  have hangs : ∀ {u : State} {kind : OpenKind}, WellFormed ctx.program u → (∀ item ∈ itemList u.openItems, item.attachedTo ≠ some host.id) →
      ∀ item ∈ itemList (u.openItem kind host).openItems, item.attachedTo ≠ some host.id := fun formed free item inside => by
    rw [openItem_eq, putItem_eq] at inside
    rcases (mem_itemList_insert formed.distinct.items).mp inside with rfl | ⟨old, -⟩
    · exact nofun
    · exact free item old
  have free := fun item inside => (bare item inside).1
  obtain ⟨enteredBase, stands, still, keptE, freeE, unheldE⟩ : base ctx.program entered ∧ host ∈ entered.occurrences ∧ host.scope ∈ scopeIds entered ∧
      Upkept ctx (opensItem host none · = true) (Excused ctx) entered ∧ (∀ item ∈ itemList entered.openItems, item.attachedTo ≠ some host.id) ∧ entered.slots.heldMap[host.id]? = none := by
    rcases order with ⟨entering, opening⟩ | ⟨opening, entering⟩
    · obtain ⟨framed, framedStands, framedKept⟩ := contract.enterEvent _ _ _ _ _ _ based member begun named
        (Laws.Step.unscoped_of Laws.Step.event?_scope? (Option.isSome_of_isSome_bind caught)) unowned entering
      obtain ⟨opened, openedStands, scopes⟩ := contract.openCatch _ _ _ _ _ framed framedStands begun unstarted role reservable caught opening
      rw [begins.enterEvent] at entering
      rw [begins.openCatch] at opening
      obtain ⟨keptF, items, slots⟩ := enterEvent_upkept kept' (implies _ _ based) (implies _ _ framed) entering
      obtain ⟨kind, rfl⟩ := openCatch_opens opening
      exact ⟨opened, openedStands, by rw [scopeIds, scopes]; exact framedKept.stand _ present, keptF.waitsOwn (implies _ _ framed) kind host own (implies _ _ opened),
        hangs (implies _ _ framed) (items ▸ free), by rw [openItem_eq, putItem_eq]; dsimp only; rw [slots]; exact unheld⟩
    · obtain ⟨opened, openedStands, scopes⟩ := contract.openCatch _ _ _ _ _ based member begun unstarted role reservable caught opening
      obtain ⟨framed, framedStands, framedKept⟩ := contract.enterEvent _ _ _ _ _ _ opened openedStands begun named
        (Laws.Step.unscoped_of Laws.Step.event?_scope? (Option.isSome_of_isSome_bind caught)) (Laws.Flow.OwnsNone.of_scopes unowned fun _ inside => scopes ▸ inside) entering
      rw [begins.enterEvent] at entering
      rw [begins.openCatch] at opening
      obtain ⟨kind, rfl⟩ := openCatch_opens opening
      obtain ⟨keptF, items, slots⟩ := enterEvent_upkept (kept'.waitsOwn (implies _ _ based) kind host own (implies _ _ opened)) (implies _ _ opened) (implies _ _ framed) entering
      exact ⟨framed, framedStands, framedKept.stand _ (by rw [scopeIds, scopes]; exact present), keptF, items ▸ hangs (implies _ _ based) free,
        by rw [slots, openItem_eq, putItem_eq]; exact unheld⟩
  rcases stages with ⟨absent, _⟩ | ⟨_, proceeding, staged⟩
  · cases absent
  cases proceeding
  refine afterEntry_upkept implies phases contract pipeline begins.openBegun admits.edge admits.apart (caught := true) enteredBase keptE stands begun (List.mem_map.mp still) unheldE
    .nothing (fun item inside _ _ on => absurd on (freeE item inside)) (fun _ _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ => rfl) (.inl ⟨rfl, rfl, rfl⟩) (fun _ none_ => by cases none_)
    (fun _ _ timing => by cases timing; exact .inl rfl) (fun armedBase _ keptA behaved => ?_) staged
  dsimp only at behaved
  rw [begins.behaveCatch] at behaved
  exact catch_settles admits.edge (keptA.awaitsMore fun _ => And.left) (implies _ _ armedBase) behaved fun item kind excused =>
    excused.moved (behaveCatch_rekinds (implies _ _ armedBase).distinct.items behaved) kind

/-- **Nothing of its own is open on a begun Sub-Process's occurrence**: an own item waits for work or a trigger of an Activity or an Event, or on a reservation. -/
theorem scope_itemless (admits : Admits ctx) (formed : WellFormed ctx.program s) {host : Occurrence} (member : host ∈ s.occurrences) (begun : host.begun = true)
    (role : host.role = .element) {found : Header × ScopePayload} (scope : (ctx.program.element? host.element).bind (·.scope?) = some found)
    {item : OpenItem} (inside : item ∈ itemList s.openItems) : item.id.occurrence ≠ host.id := by
  intro same
  obtain ⟨other, present, otherId, element, -⟩ := formed.owned.itemOccurrences item inside
  obtain rfl := same_occurrence formed present member (otherId.trans same)
  obtain ⟨sited, jobs, -, fits⟩ := formed.sited item inside
  obtain ⟨node, located, typed⟩ := Option.bind_eq_some_iff.mp scope
  rw [element] at located
  have unjobbed : item.kind.view.job = none := by
    cases job : item.kind.view.job with
    | none => rfl
    | some job => have := (jobs _ job other member otherId).1; rw [begun] at this; cases this
  have sameRole := formed.itemRoles item inside other member otherId
  have activity : ((ctx.program.element? item.element).bind (·.activity?)).isSome = false := by
    rw [located]; cases node <;> simp_all [Element.activity?, Element.scope?]
  have event : ((ctx.program.element? item.element).bind (·.event?)).isSome = false := by
    rw [located]; cases node <;> simp_all [Element.event?, Element.scope?]
  have caught : (((ctx.program.element? item.element).bind (·.event?)).bind (·.2.catch?)).isSome = false := by
    cases known : (ctx.program.element? item.element).bind (·.event?) with
    | none => rfl
    | some _ => rw [known] at event; cases event
  unfold SiteFits at fits
  cases site : item.site <;> rw [site] at fits sameRole <;> dsimp only at fits
  case job => obtain ⟨job, kind, -⟩ := fits; rw [kind, job_view] at unjobbed; cases unjobbed
  case staged => obtain ⟨job, kind, -⟩ := fits; rw [kind, job_view] at unjobbed; cases unjobbed
  case delivery => obtain ⟨job, kind, -⟩ := fits; rw [kind, job_view] at unjobbed; cases unjobbed
  case timeout => rw [role] at sameRole; simp [ItemSite.role, ItemSite.siteView] at sameRole
  case boundary =>
    have bound := fits.2.1
    simp only [Declares] at bound
    rw [admits.unbound _ (by rw [located]; rfl)] at bound; cases bound
  case arm => have := fits.2.1; simp only [Declares] at this; rw [caught] at this; cases this
  case start =>
    obtain ⟨start, starts, startId, parent⟩ := fits.2
    have := admits.named start starts
    rw [startId, located] at this
    cases this
    cases node <;> simp_all [Element.start?, Element.scope?]
  case wait =>
    have unsubscribed : ¬ Subscribed item.kind := fun subscribed => by
      rcases fits.2 subscribed with is | is
      · rw [activity] at is; cases is
      · simp only [Declares] at is; rw [caught] at is; cases is
    obtain ⟨user, -, -, -, works, -⟩ := sited
    rw [activity] at user works
    rw [event] at works
    unfold Subscribed at unsubscribed
    cases kind : item.kind <;> rw [kind] at unjobbed user works unsubscribed <;>
      first | (rw [job_view] at unjobbed; cases unjobbed) | (simp_all [OpenKind.view] <;> split at unsubscribed <;> simp_all)

/-- A User Task's item withdraws nothing, so its occurrence may end. -/
theorem endable_task (admits : Admits ctx) (formed : WellFormed ctx.program s) {item : OpenItem} (inside : item ∈ itemList s.openItems)
    (task : item.kind.view.userTask.isSome = true) : Endable ctx s item.id.occurrence := by
  refine Endable.reopened formed inside ?_ (endable_fired formed inside)
  obtain ⟨sited, -, -, fits⟩ := formed.sited item inside
  obtain ⟨_, typed⟩ := Option.isSome_iff_exists.mp (sited.1 task)
  obtain ⟨node, located, typed⟩ := Option.bind_eq_some_iff.mp typed
  unfold SiteFits at fits
  cases site : item.site <;> rw [site] at fits <;> dsimp only at fits
  case boundary =>
    have bound := fits.2.1
    simp only [Declares] at bound
    rw [admits.unbound _ (by rw [located]; rfl)] at bound; cases bound
  case arm =>
    have caught := fits.2.1
    simp only [Declares] at caught
    rw [located] at caught
    cases node <;> simp_all [Element.event?, Element.activity?]
  case start =>
    obtain ⟨start, starts, startId, parent⟩ := fits.2
    have := admits.named start starts
    rw [startId, located] at this
    cases this
    cases node <;> simp_all [Element.start?, Element.activity?]
  all_goals exact withdrawal_calm (by rw [site]; trivial)

/-- **A Scope's begin in the lane**: held, or run to its behaviour. -/
theorem beginScope_upkept {base : Program → State → Prop} {pick : Laws.Step.Pick} (implies : ∀ program state, base program state → WellFormed program state)
    (phases : Laws.Step.BodyPhases base pick) {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : Laws.Step.HookContract hooks hookWrites base)
    (pipeline : Pipeline hooks ctx) {work : Feature.Work.WorkHooks} (begins : Begins ctx hooks work) (admits : Admits ctx)
    (ops : Laws.Scopes.ScopesOps ctx.program (WellFormed ctx.program)) (flow : Laws.Flow.FlowOps ctx.program (WellFormed ctx.program))
    {header : Header} {payload : ScopePayload} {host : Occurrence} {entry : ScopeEntry} {writes : List (String × Value)} (based : base ctx.program s)
    (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (member : host ∈ s.occurrences) (begun : host.begun = true)
    (role : host.role = .element) (named : header.id = host.element) (unowned : Laws.Flow.OwnsNone s host.id)
    (inScope : (ctx.program.element? host.element).bind (·.scope?) = some (header, payload))
    (enveloped : (ctx.program.element? host.element).bind (·.envelope?) = some payload.envelope)
    (clean : Unhung s host.id) (unheld : s.slots.heldMap[host.id]? = none) (early : Early ctx host.element entry.offers writes s t)
    (itemless : ∀ item ∈ itemList s.openItems, item.id.occurrence ≠ host.id)
    (inner : ∀ id ∈ entry.inner.toList, Laws.State.Beginnable s host.scope id ∧ Laws.State.Unclaimed s id ∧
      ∀ found ∈ s.occurrences, found.id = id → found.scope = host.scope)
    (calm : ∀ id, entry.inner = some id → ¬ Terminates ctx id.element)
    (sole : s.calledRoot host.scope = false → ∀ o, (s.scopeOf? host.scope).bind (·.occurrence) = some o →
      ∀ entry ∈ s.ownedBy o, entry.id = host.scope)
    (unhung : ∀ item ∈ itemList s.openItems, (itemCondition? ctx item).isSome = true → item.kind.view.conditional ≠ none → item.attachedTo = some host.id →
      Step.opensBoundaries payload.envelope = true)
    (ran : Step.runStages hooks ctx host (Step.scopeEntry hooks ctx header payload host entry writes) s = .ok t) :
    Upkept ctx (fun _ => False) (Excused ctx) t := by
  have own : ∀ item ∈ itemList s.openItems, item.id.occurrence ∉ host.id :: entry.inner.toList := fun item inside named => by
    rcases List.mem_cons.mp named with same | among
    · exact itemless item inside same
    · obtain ⟨occurrence, present, id, -⟩ := (implies _ _ based).owned.itemOccurrences item inside
      exact ((inner _ among).1.1.2 occurrence present id).2.1 item inside |>.1 rfl
  obtain ⟨written, _, entering, stages⟩ := Laws.Step.runStages_ok ran
  obtain ⟨entered, scope?, entry_, rest⟩ := Laws.Step.scopeEntry_ok entering
  obtain ⟨enteredBase, proceeds⟩ := contract.enterSubProcess _ _ _ _ _ _ _ _ based member begun named unowned inner entry_
  rw [begins.enterSubProcess] at entry_
  have enters := fun {awaits : OpenItem → Prop} (hangs : scope?.isSome = true → ∀ item ∈ itemList s.openItems, homeOwner item = host.id → awaits item) =>
    enterSubProcess_carried (awaits := awaits) ops ⟨implies _ _ based, kept.awaitsMore fun _ => False.elim⟩ member begun named unowned inner hangs clean own admits.unbound sole entry_
  rcases rest with ⟨rfl, rfl, rfl⟩ | ⟨scope, rfl, write, rfl⟩
  · rcases stages with ⟨_, rfl⟩ | ⟨_, proceeding, _⟩
    · have held : Upkept ctx (fun _ => False) (Excused ctx) entered := (enters fun some_ => by cases some_).1.2
      have settled : writes = [] := early.2.2.resolve_right fun ⟨open_, _⟩ => by
        obtain ⟨context, missing⟩ := enterSubProcess_waits entry_
        exact open_ _ _ inScope context missing
      exact held.same (by rw [holdWrites_eq]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl entered).items⟩,
        .same rfl rfl rfl rfl fun id entry there => by
          dsimp only at there; rw [Std.ExtTreeMap.getElem?_modify] at there
          split at there
          · rename_i same
            obtain ⟨old, before, rfl⟩ := Option.map_eq_some_iff.mp there
            exact ⟨old, Std.LawfulEqCmp.eq_of_compare same ▸ before, fun _ => settled⟩
          · exact ⟨entry, there, fun none_ => none_⟩⟩) (by rw [holdWrites_eq])
    · cases proceeding
  rcases stages with ⟨absent, _⟩ | ⟨_, proceeding, staged⟩
  · cases absent
  cases proceeding
  obtain ⟨⟨-, keptE⟩, opens⟩ := enters (awaits := fun item => homeOwner item = host.id ∧ item ∈ itemList s.openItems) fun _ item inside home => ⟨home, inside⟩
  obtain ⟨stands, standing, isEntered, ready⟩ := proceeds scope rfl
  have keptE' : Upkept ctx (opensItem host none · = true) (Excused ctx) entered := keptE.awaitsMore fun _ home => opensItem_home home.1
  obtain ⟨logged, signals⟩ := enterSubProcess_logs (implies _ _ based) entry_
  obtain ⟨writtenBase, writtenFrame, keptW, items, soon⟩ : base ctx.program written ∧ Laws.Step.BeginFrame entered written ∧
      Upkept ctx (opensItem host none · = true) (Excused ctx) written ∧ written.openItems = entered.openItems ∧
      (written.draft.offered = written.writes.length ∨ ((∀ signal ∈ allSignals t, signal ∈ allSignals written ∨ Shot signal) → Waits.carries)) := by
    rcases Laws.Step.writeStart_ok write with ⟨_, rfl⟩ | ⟨wrote_, local_, owned, wrote⟩
    · exact ⟨enteredBase, .refl _, keptE', rfl, .inl (by rw [logged.1, logged.2]; exact early.1)⟩
    · have wroteBase := (contract.writeOutputs _ _ _ _ _ _ enteredBase (Proofs.State.stateFacts.localScope _ _ _ owned) wrote).1
      have frame := contract.writeFrame _ _ _ _ _ _ wrote
      rw [pipeline.write] at wrote
      exact ⟨wroteBase, frame, writeOutputs_upkept admits.plain ⟨rfl, rfl⟩ (fun same => by cases same) (implies _ _ enteredBase) keptE' wrote,
        (Laws.Data.writeOutputs_inPlace wrote).2.2.2.2.2, .inr fun only => (early.2.2.resolve_left wrote_).2 fun signal inside => (only signal inside).imp_left fun old => by
          have in_ := Laws.Data.writeOutputs_inPlace wrote
          rw [← signals]; unfold allSignals at old ⊢; rw [← in_.1, ← in_.2.1]; exact old⟩
  have old := fun item inside => (opens scope rfl).1 item (items ▸ inside)
  refine (afterEntry_upkept implies phases contract pipeline begins.openBegun admits.edge admits.apart (caught := false) writtenBase keptW
    (writtenFrame.occurrences _ stands) begun (writtenFrame.scopeStands standing)
    (by rw [writtenFrame.slots]; exact (opens scope rfl).2 _ unheld)
    ⟨fun opens => .inr (by rw [enveloped]; exact Laws.Step.opensBoundaries_single opens), fun _ same => by cases same; exact ⟨role, writtenFrame.entered isEntered⟩⟩
    (fun item inside => unhung item (old item inside).1) (fun item inside same => absurd (same ▸ List.mem_cons_self ..) (own item (old item inside).1)) nofun
    (soon.elim (fun paid => .inr (.inl ⟨early.2.1, paid⟩)) fun soon => .inr (.inr ⟨fun _ _ timing => by cases timing; rfl, soon⟩))
    (fun _ some_ item inside => by cases some_; exact (old item inside).2) (fun _ _ timing => by cases timing; exact .inl rfl)
    (fun {armed after} armedBase frame keptA behaved => ?_) staged)
  dsimp only at behaved
  rw [Laws.Step.scopeBehave_eq] at behaved
  obtain ⟨installed, install, behaved⟩ := Laws.ok_bind behaved
  have keptA' : Upkept ctx (fun _ => False) (Excused ctx) armed := keptA.awaitsMore fun _ awaited => nomatch awaited.2
  have armedEntered := frame.entered (writtenFrame.entered isEntered)
  obtain ⟨installedBase, installFrame, keptI⟩ : base ctx.program installed ∧ Laws.Step.BeginFrame armed installed ∧
      Upkept ctx (fun _ => False) (Excused ctx) installed := by
    rcases Laws.Step.installLocals_ok install with rfl | wrote
    · exact ⟨armedBase, .refl _, keptA'⟩
    · have wroteBase := (contract.writeOutputs _ _ _ _ _ _ armedBase armedEntered.stands wrote).1
      have frame := contract.writeFrame _ _ _ _ _ _ wrote
      rw [pipeline.write] at wrote
      exact ⟨wroteBase, frame, writeOutputs_upkept admits.plain ⟨rfl, rfl⟩ (fun _ => armedEntered.stands) (implies _ _ armedBase) keptA' wrote⟩
  split at behaved
  · rw [begins.standBefore] at behaved
    exact (standBefore_carried flow ⟨implies _ _ installedBase, keptI⟩ (installFrame.entered armedEntered).stands
      (fun _ same => by cases same) (standingScopeStart_calm admits.named (by assumption)) behaved).2
  · have afterBase := contract.behaveSubProcess _ _ _ _ _ _ _ _ installedBase named
      (installFrame.occurrences _ (frame.occurrences _ (writtenFrame.occurrences _ stands))) role (installFrame.entered armedEntered)
      (installFrame.ready (frame.ready (writtenFrame.ready ready))) behaved
    rw [begins.behaveSubProcess] at behaved
    exact (behaveSubProcess_carried admits.named calm ⟨implies _ _ installedBase, keptI⟩ (implies _ _ afterBase) behaved).2

/-- **A loop body's begin in the lane.** -/
theorem beginBody_upkept {base : Program → State → Prop} {pick : Laws.Step.Pick} (implies : ∀ program state, base program state → WellFormed program state)
    (phases : Laws.Step.BodyPhases base pick) {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : Laws.Step.HookContract hooks hookWrites base)
    (pipeline : Pipeline hooks ctx) {work : Feature.Work.WorkHooks} (begins : Begins ctx hooks work) (admits : Admits ctx)
    (multi : Laws.MultiInstance.MultiInstanceOps ctx.program (Carried (fun _ => False) ctx) Laws.State.Settled)
    {header : Header} {envelope : Envelope} {loop : MultiInstance} {host : Occurrence} (based : base ctx.program s)
    (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (member : host ∈ s.occurrences) (begun : host.begun = true) (unheld : s.slots.heldMap[host.id]? = none) (drained : s.draft.offered = s.writes.length)
    (body : host.role = .multiInstanceBody) (named : header.id = host.element)
    (looped : ((ctx.program.element? header.id).bind (·.envelope?)).bind (·.multiInstance) = some loop)
    (newest : s.draft.started.getLast?.map (·.occurrence) = some (Laws.State.key s host)) (unentered : Laws.Flow.Unentered s host.id)
    (bare : ∀ item ∈ itemList s.openItems, item.attachedTo ≠ some host.id ∧ item.id.occurrence ≠ host.id)
    (ran : Step.runStages hooks ctx host (Step.bodyEntry hooks ctx header envelope loop host) s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  obtain ⟨entered, _, entering, stages⟩ := Laws.Step.runStages_ok ran
  obtain ⟨scope, entry, rfl⟩ := Laws.Step.bodyEntry_ok entering
  obtain ⟨enteredBase, proceeds⟩ := contract.enterBody _ _ _ _ _ _ _ _ based member begun body named looped newest unentered entry
  rw [begins.enterBody] at entry
  rcases Laws.MultiInstance.enterBody_spec entry with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases stages with ⟨_, rfl⟩ | ⟨_, proceeding, _⟩
    · exact kept.holds (unhung_bare bare)
    · cases proceeding
  rcases stages with ⟨absent, _⟩ | ⟨_, proceeding, staged⟩
  · cases absent
  cases proceeding
  obtain ⟨stands, standing⟩ := proceeds _ rfl
  have keptE : Upkept ctx (opensItem host none · = true) (Excused ctx) (s.enterScope header.id host.scope [] (some host.id)).1 :=
    (kept.awaitsMore fun _ => False.elim).entersHost (implies _ _ based) header.id [] (fun item _ home => opensItem_home home) (implies _ _ enteredBase)
  refine beginPlain_upkept implies phases contract pipeline begins admits enteredBase keptE stands begun standing (by rw [enterScope_eq]; exact unheld)
    ⟨fun _ => .inl body, fun _ none_ => by cases none_⟩ (.inr (by rw [enterScope_eq]; exact drained)) (fun item inside => bare item (by rw [enterScope_eq] at inside; exact inside)) (fun armedBase frame keptA behaved => ?_) staged
  rw [begins.behaveBody] at behaved
  exact (Proofs.MultiInstance.behaveBody_keeps multi looped entry ⟨implies _ _ armedBase, keptA⟩ (frame.occurrences _ stands) begun frame.scopes
    (congrArg (·.multiInstances) frame.slots) unentered.2 behaved).2

/-- A broadcast handed to the population touches no condition. -/
theorem Upkept.intents {awaits : OpenItem → Prop} (kept : Upkept ctx awaits (Excused ctx) s) (intents : List BroadcastIntent) :
    Upkept ctx awaits (Excused ctx) { s with batchIntents := intents } :=
  kept.same ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl s).items⟩, .same rfl rfl rfl rfl⟩ rfl

/-- **A throw's behaviour in the lane.** `quiet`: a Terminate End is reached by a token, and every signal batch comes before every token. -/
theorem arriveThrow_upkept (ops : Laws.Propagation.PropagationOps ctx.program (WellFormed ctx.program)) {header : Header} {payload : EventPayload}
    {thrown : Throw} {host : Occurrence} (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (formed : WellFormed ctx.program s)
    (member : host ∈ s.occurrences) (begun : host.begun = true) (unstarted : (ctx.program.element? host.element).bind (·.start?) = none) (role : host.role = .element)
    (event : ((ctx.program.element? host.element).bind (·.event?)).isSome = true) (quiet : thrown = .terminate → allSignals s = [])
    (own : ∀ item ∈ itemList s.openItems, item.id.occurrence ≠ host.id)
    (ran : Feature.Propagation.arriveThrow ctx header payload thrown host s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  have may : Endable ctx s host.id := endable_begun formed member begun
  unfold Feature.Propagation.arriveThrow at ran
  cases thrown with
  | none => cases ran; exact kept.signal (.complete may)
  | terminate =>
    cases ran
    have cleared := (Carried.clearsQuiet (awaits := fun _ => False) ⟨formed, kept⟩ (formed.owned.occurrenceScopes host member) (quiet rfl)
      (fun item inside => by simpa using own item inside) (ops.terminate ctx.positionLe s host formed member begun).1).2
    have still := (clear_shrinks (le := ctx.positionLe) formed (formed.owned.occurrenceScopes host member) [host.id]).ends may
    split
    · exact (cleared.signal (.complete still)).signal (.plain trivial)
    · exact cleared.signal (.complete still)
  | error record =>
    dsimp only at ran
    split at ran
    · cases ran
    · cases ran; exact (kept.signal (.complete may)).signal .raises
  | escalation record =>
    dsimp only at ran
    split at ran
    · cases ran
    · cases ran; exact kept.signal .raises
  | message record =>
    dsimp only at ran
    unfold Feature.Propagation.throwMessage at ran
    simp only [bind, Except.bind] at ran
    repeat' split at ran
    all_goals try cases ran
    · exact kept.signal (.complete may)
    · exact (Carried.waits (awaits := fun _ => False) ⟨formed, kept⟩ host (by simp [OpenKind.created, OpenKind.view])
        (ops.openEffect _ _ _ formed member begun unstarted role event)).2
  | signal record =>
    dsimp only at ran
    unfold Feature.Propagation.throwSignal at ran
    simp only [bind, Except.bind] at ran
    repeat' split at ran
    all_goals try cases ran
    have fired : ∀ (items : List OpenItem) (fire : OpenItem → Signal) (_ : ∀ item (u : State), Fits ctx u (fire item)) (u : State),
        Upkept ctx (fun _ => False) (Excused ctx) u →
        Upkept ctx (fun _ => False) (Excused ctx) (items.foldl (fun state item => state.signal (fire item)) u) := by
      intro items fire fits
      induction items with
      | nil => exact fun _ kept => kept
      | cons first rest ih => exact fun u kept => ih _ (kept.signal (fits _ _))
    have inert : ∀ (items : List OpenItem) (fire : OpenItem → Signal) (u : State), (items.foldl (fun state item => state.signal (fire item)) u).issued = u.issued ∧
        (items.foldl (fun state item => state.signal (fire item)) u).openItems = u.openItems := by
      intro items fire
      induction items with
      | nil => exact fun _ => ⟨rfl, rfl⟩
      | cons first rest ih => exact fun u => ⟨(ih _).1.trans (by dsimp only; rw [signal_eq]), (ih _).2.trans (by dsimp only; rw [signal_eq])⟩
    refine ((fired _ _ ?_ _ kept).intents _).signal (.complete (may.same (inert _ _ _).1 (inert _ _ _).2))
    exact fun _ _ => .fires
  | compensation record =>
    dsimp only at ran
    unfold Feature.Propagation.throwCompensation at ran
    split at ran
    · cases ran
    · cases ran; exact kept.signal (.plain trivial)
  | cancel => cases ran; exact (kept.signal (.complete may)).signal .raises
  | unlisted _ => cases ran

theorem enterInputs_signals (framed : Bool) (header : Header) (inputs : List (String × Value)) (host : Occurrence) :
    allSignals (Feature.Work.enterInputs framed header inputs host s) = allSignals s := by
  rw [Laws.Work.enterInputs_eq]
  split
  · rfl
  · rw [enterScope_eq]; unfold State.recordOwned; rw [recordWrites_eq]; rfl

/-- **A throw Event's begin in the lane.** Nothing is opened, so its behaviour starts from its entry. -/
theorem beginThrow_upkept {base : Program → State → Prop} (implies : ∀ program state, base program state → WellFormed program state)
    {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : Laws.Step.HookContract hooks hookWrites base)
    (pipeline : Pipeline hooks ctx) {work : Feature.Work.WorkHooks} (begins : Begins ctx hooks work)
    (ops : Laws.Propagation.PropagationOps ctx.program (WellFormed ctx.program))
    {header : Header} {payload : EventPayload} {thrown : Throw} {host : Occurrence} (based : base ctx.program s)
    (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (member : host ∈ s.occurrences) (begun : host.begun = true)
    (unstarted : (ctx.program.element? host.element).bind (·.start?) = none) (role : host.role = .element)
    (unowned : Laws.Flow.OwnsNone s host.id) (named : header.id = host.element) (isThrow : payload.role = .throw thrown)
    (event : (ctx.program.element? host.element).bind (·.event?) = some (header, payload)) (quiet : thrown = .terminate → allSignals s = [])
    (bare : ∀ item ∈ itemList s.openItems, item.attachedTo ≠ some host.id ∧ item.id.occurrence ≠ host.id)
    (ran : Step.runStages hooks ctx host (Step.eventEntry hooks ctx header payload host) s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  obtain ⟨entered, _, entering, stages⟩ := Laws.Step.runStages_ok ran
  obtain ⟨enters, rfl⟩ := Laws.Step.eventEntry_throw isThrow entering
  obtain ⟨enteredBase, stands, -⟩ := contract.enterEvent _ _ _ _ _ _ based member begun named
    (Laws.Step.unscoped_of Laws.Step.event?_scope? (by rw [event]; rfl)) unowned enters
  rw [begins.enterEvent] at enters
  unfold Feature.Work.enterEvent at enters
  obtain ⟨inputs, -, enters⟩ := Laws.ok_bind enters
  cases enters
  have items := enterInputs_items (s := s) (ctx.program.framesElement (.event header payload)) header inputs host
  have keptE : Upkept ctx (fun item => homeOwner item = host.id ∧ item ∈ itemList s.openItems) (Excused ctx)
      (Feature.Work.enterInputs (ctx.program.framesElement (.event header payload)) header inputs host s) :=
    enterInputs_awaits (kept.awaitsMore fun _ => False.elim) (implies _ _ based) (fun item inside home => ⟨home, inside⟩) (implies _ _ enteredBase)
  have bareHome : ∀ item ∈ itemList s.openItems, homeOwner item ≠ host.id := fun item inside home => by
    unfold homeOwner at home
    cases hangs : item.attachedTo with
    | none => rw [hangs] at home; exact (bare item inside).2 home
    | some other => rw [hangs] at home; exact (bare item inside).1 (hangs.trans (congrArg some home))
  rcases stages with ⟨absent, _⟩ | ⟨_, proceeding, staged⟩
  · cases absent
  cases proceeding
  unfold Step.afterEntry Step.openStage at staged
  have arrived : hooks.arriveThrow ctx header payload thrown host
      (Feature.Work.enterInputs (ctx.program.framesElement (.event header payload)) header inputs host s) = .ok t := by simpa [pipeline.silent, bind, Except.bind] using staged
  rw [begins.arriveThrow] at arrived
  exact arriveThrow_upkept ops (keptE.awaitsMore fun item awaited => bareHome item awaited.2 awaited.1) (implies _ _ enteredBase) stands begun unstarted role (by rw [event]; rfl)
    (fun is => by rw [enterInputs_signals]; exact quiet is) (fun item inside => (bare item (items ▸ inside)).2) arrived

/-- The elements a begin of `request` may begin: the one it names, or its reservation's. -/
def BeginsElement (s : State) (request : BeginRequest) (element : ElementId) : Prop :=
  element = request.element ∨ ∃ reserved ∈ s.occurrences, request.reserved = some reserved.id ∧ element = reserved.element

/-- The owner of the uncalled scope occurrence `scope` owns no other. Not every owner is one: a Call with inputs owns its frame and its called root. -/
def SoleAt (s : State) (scope : ScopeOccurrenceId) : Prop :=
  s.calledRoot scope = false → ∀ o, (s.scopeOf? scope).bind (·.occurrence) = some o → ∀ entry ∈ s.ownedBy o, entry.id = scope

/-- A Scope that begins or is released in `scope` lies in the only scope occurrence of its owner: that owner is a Scope too, never a Call. -/
def ScopeAlone (ctx : Ctx) (s : State) (element : ElementId) (scope : ScopeOccurrenceId) : Prop :=
  ((ctx.program.element? element).bind (·.scope?)).isSome = true → SoleAt s scope

theorem SoleAt.same {scope : ScopeOccurrenceId} (sole : SoleAt s scope) (scopes : t.scopeMap = s.scopeMap) (owners : t.owners = s.owners) : SoleAt t scope :=
  fun uncalled o owner below member => sole (by rw [← calledRoot_same scopes]; exact uncalled) o (by rw [← scopeOf?_congr scopes]; exact owner) below (by
    unfold State.ownedBy at member ⊢; rw [scopes, owners] at member; exact member)

theorem SoleOwners.same (sole : SoleOwners s) (scopes : t.scopeMap = s.scopeMap) (items : t.openItems = s.openItems) : SoleOwners t := by
  unfold SoleOwners at sole ⊢; rw [items, scopes_congr scopes]; exact sole

/-- **What a begun occurrence's dispatch ran, with what element it is of** (`Laws.Step.dispatch_unstarted`, whose first case does not say it): only a start Event runs a
start's entry. -/
theorem dispatch_ran {hooks : Hooks} {host : Occurrence} {entry : ScopeEntry} {writes : List (String × Value)}
    (ran : Step.dispatch hooks ctx host entry writes s = .ok t) :
    (∃ header payload, ((ctx.program.element? host.element).bind (·.start?)).isSome = true ∧
      Step.runStages hooks ctx host (Step.startEntry hooks ctx header payload host) s = .ok t) ∨
    ((ctx.program.element? host.element).bind (·.start?) = none ∧ (Laws.Step.BodyArrives hooks ctx host s t ∨ Laws.Step.Arrives hooks ctx host entry writes s t ∧
        (host.role = .multiInstanceBody → ((ctx.program.element? host.element).bind (·.envelope?)).bind (·.multiInstance) = none))) := by
  cases started : (ctx.program.element? host.element).bind (·.start?) with
  | some found =>
    obtain ⟨element, known, typed⟩ := Option.bind_eq_some_iff.mp started
    rcases Laws.Step.dispatch_unstarted ran with ⟨header, payload, ran⟩ | ⟨_, _, _, _, named, looped, -⟩ | ⟨unstarted, -⟩
    · exact .inl ⟨header, payload, rfl, ran⟩
    · rw [named, known] at looped
      cases element <;> simp_all [Element.start?, Element.envelope?]
    · rw [started] at unstarted; cases unstarted
  | none =>
    refine .inr ⟨rfl, ?_⟩
    have stages := ran
    unfold Step.dispatch at stages
    have staged : ∀ {enter : State → Except Failure (State × Option Step.Proceeds)}, Step.entryOf hooks ctx host entry writes s = enter s →
        Step.runStages hooks ctx host enter s = .ok t := fun same => Laws.Step.runStages_congr same ▸ stages
    obtain ⟨_, _, entering, -⟩ := Laws.Step.runStages_ok stages
    unfold Step.entryOf at entering staged
    dsimp only at entering staged
    have unwritten : ∀ {entered : Except Failure (State × Option Step.Proceeds)} {found}, (if writes.isEmpty then entered
        else .error (.semanticFailure .invariant "start-writes-without-scope")) = .ok found → writes.isEmpty = true := fun ran => by
      split at ran; assumption; cases ran
    cases known : ctx.program.element? host.element with
    | none => simp [known] at entering
    | some element =>
      simp only [known] at entering staged
      cases loop : Step.bodyLoop? element host with
      | some pair =>
        simp only [loop] at entering staged
        simp only [unwritten entering, ite_true] at staged
        unfold Step.bodyLoop? at loop; split at loop
        · obtain ⟨_, found, picked⟩ := Option.bind_eq_some_iff.mp loop
          obtain ⟨_, carried, rfl⟩ := Option.map_eq_some_iff.mp picked
          have named := Laws.IL.element?_header known
          exact .inl ⟨_, _, _, beq_iff_eq.mp ‹_›, named, by simp [named, known, found, carried], staged rfl⟩
        · cases loop
      | none =>
        simp only [loop] at entering staged
        have single : host.role = .multiInstanceBody → ((some element).bind (·.envelope?)).bind (·.multiInstance) = none := fun body => by
          simpa [Step.bodyLoop?, body] using loop
        refine .inr ⟨?_, single⟩
        cases element with
        | start header payload => rw [known] at started; simp [Element.start?] at started
        | activity header payload =>
          simp only [unwritten entering, ite_true] at staged
          exact .atActivity (Laws.IL.header_activity header payload ▸ Laws.IL.element?_header known) (by rw [known]; exact Laws.IL.activity?_activity header payload) (staged rfl)
        | scope header payload =>
          exact .atScope (Laws.IL.header_scope header payload ▸ Laws.IL.element?_header known) (by rw [known]; exact Laws.IL.scope?_scope header payload) (staged rfl)
        | gateway header payload =>
          simp only [unwritten entering, ite_true] at staged
          exact .atGateway (by rw [known]; exact Laws.IL.gateway?_gateway header payload) (staged rfl)
        | event header payload =>
          simp only [unwritten entering, ite_true] at staged
          have named := Laws.IL.element?_event known
          cases role : payload.role with
          | «catch» subscription =>
            exact .atCatch named (.inr ⟨_, Laws.IL.element?_mem known, Laws.IL.element?_header known,
              Laws.IL.envelope?_event header payload, .inl (by simp [Laws.IL.event?_event, Laws.IL.catch?_catch role])⟩)
              (by simp [known, Laws.IL.event?_event, Laws.IL.catch?_catch role]) role (staged rfl)
          | «throw» thrown => exact .atThrow named (by rw [known, Option.bind_some, Laws.IL.event?_event]) role (staged rfl)
          | linkCatch name => exact .atLink ⟨_, known, Laws.IL.header_event _ _⟩ ⟨name, .inl role⟩ (staged rfl)
          | linkThrow name => exact .atLink ⟨_, known, Laws.IL.header_event _ _⟩ ⟨name, .inr role⟩ (staged rfl)

/-- The registered laws the walk of a begin reads, all over `WellFormed`. -/
structure Lawful (ctx : Ctx) (settled : State → OccurrenceId → Prop) : Prop where
  work : Laws.Work.WorkOps ctx.program (WellFormed ctx.program)
  scopes : Laws.Scopes.ScopesOps ctx.program (WellFormed ctx.program)
  flow : Laws.Flow.FlowOps ctx.program (WellFormed ctx.program)
  join : Laws.Flow.JoinOps ctx.program (WellFormed ctx.program) settled
  ends : ∀ {u : State} {id}, WellFormed ctx.program u → settled u id → Endable ctx u id
  starts : Laws.Starts.StartsOps (WellFormed ctx.program)
  propagation : Laws.Propagation.PropagationOps ctx.program (WellFormed ctx.program)
  multi : Laws.MultiInstance.MultiInstanceOps ctx.program (WellFormed ctx.program) Laws.State.Settled

/-- Multi-Instance's record in the walk, from the one of `WellFormed` and the admission. -/
theorem Lawful.instances {settled : State → OccurrenceId → Prop} (laws : Lawful ctx settled) (admits : Admits ctx) :
    Laws.MultiInstance.MultiInstanceOps ctx.program (Carried (fun _ => False) ctx) Laws.State.Settled :=
  multiInstance_carried laws.multi admits.unbound admits.uncounted admits.ordered

theorem startsInstance_called {scope : ScopeOccurrenceId} (called : s.calledRoot scope = true) : Step.startsInstance s scope = true := by
  rw [calledRoot_eq] at called
  unfold Step.startsInstance
  cases found : s.scopeOf? scope with
  | none => rw [found] at called; cases called
  | some entry => rw [found] at called; simp_all

/-- **A begun occurrence's dispatch in the lane.** -/
theorem dispatch_upkept {base : Program → State → Prop} {pick : Laws.Step.Pick} (implies : ∀ program state, base program state → WellFormed program state)
    (phases : Laws.Step.BodyPhases base pick) {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : Laws.Step.HookContract hooks hookWrites base)
    (pipeline : Pipeline hooks ctx) {work : Feature.Work.WorkHooks} (begins : Begins ctx hooks work) (admits : Admits ctx)
    {settled : State → OccurrenceId → Prop} (laws : Lawful ctx settled) {host : Occurrence} {entry : ScopeEntry} {writes : List (String × Value)}
    (based : base ctx.program s)
    (kept : Waiting ctx (fun item => item.site = .start ∧ item.scope = host.scope ∧ (s.calledRoot host.scope = true ∧ host.scope ≠ State.root) ∧
      ((ctx.program.element? host.element).bind (·.start?)).isSome = true) s)
    (member : host ∈ s.occurrences) (begun : host.begun = true) (standing : Laws.Step.ScopeStands s host.scope) (unheld : s.slots.heldMap[host.id]? = none)
    (inner : ∀ id ∈ entry.inner.toList, Laws.State.Beginnable s host.scope id ∧ Laws.State.Unclaimed s id ∧
      ∀ found ∈ s.occurrences, found.id = id → found.scope = host.scope)
    (calm : ∀ id, entry.inner = some id → ¬ Terminates ctx id.element)
    (bodied : host.role = .multiInstanceBody → (((ctx.program.element? host.element).bind (·.envelope?)).bind (·.multiInstance)).isSome = true)
    (newest : s.draft.started.getLast?.map (·.occurrence) = some (Laws.State.key s host))
    (unrun : ∀ run ∈ s.slots.multiInstances, run.occurrence ≠ host.id) (unowned : ∀ scope ∈ s.scopes, scope.occurrence ≠ some host.id)
    (flowNode : host.role.isFlowNode = true) (sole : ScopeAlone ctx s host.element host.scope) (quiet : Terminates ctx host.element → allSignals s = [])
    (early : (ctx.program.element? host.element).bind (·.start?) = none → Early ctx host.element entry.offers writes s t)
    (bare : ∀ item ∈ itemList s.openItems, item.attachedTo ≠ some host.id ∧ item.id.occurrence ≠ host.id)
    (ran : Step.dispatch hooks ctx host entry writes s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  have element : (((ctx.program.element? host.element).bind (·.envelope?)).bind (·.multiInstance) = none ∨ host.role ≠ .multiInstanceBody) → host.role = .element := fun single => by
    cases body : host.role
    · rfl
    · rcases single with single | other
      · have := bodied body; rw [single] at this; cases this
      · exact absurd body other
    · simp [body] at flowNode
    · simp [body] at flowNode
  have plain : (ctx.program.element? host.element).bind (·.start?) = none → Upkept ctx (fun _ => False) (Excused ctx) s := fun unstarted =>
    kept.upkept fun item awaited => by rw [unstarted] at awaited; cases awaited.2.2.2
  rcases dispatch_ran ran with ⟨header, payload, isStart, ran⟩ | ⟨unstarted, arrives⟩
  · exact beginStart_upkept implies phases contract pipeline begins admits laws.starts based kept.1 kept.2.2 (fun item inside trigger condition =>
      (kept.2.1 item inside trigger condition).imp_right fun h => h.imp_left fun ⟨at_, lies, called, _⟩ => ⟨at_, lies, startsInstance_called called.1, by simp [called.2]⟩) member begun standing unheld bare ran
  have kept' := plain unstarted
  rcases arrives with ⟨header, envelope, loop, body, named, looped, ran⟩ | ⟨arrives, single⟩
  · exact beginBody_upkept implies phases contract pipeline begins admits (laws.instances admits) based kept' member begun unheld (early unstarted).1 body named looped newest ⟨unowned, unrun⟩ bare ran
  have role : host.role = .element := element (by
    by_cases body : host.role = .multiInstanceBody
    · exact .inl (single body)
    · exact .inr body)
  cases arrives with
  | atActivity named activity ran =>
    rcases beginActivity_upkept implies phases contract pipeline begins admits laws.work based kept' member begun unheld (early unstarted).1 unstarted role unowned named activity
      (fun item inside _ _ hangs => absurd hangs (bare item inside).1) ran with rfl | done
    · exact kept'.holds (unhung_bare bare)
    · exact done
  | atScope named inScope ran =>
    exact beginScope_upkept implies phases contract pipeline begins admits laws.scopes laws.flow based kept' member begun role named unowned inScope (Laws.IL.scope_envelope inScope) (unhung_bare bare) unheld (early unstarted)
      (fun item inside => (bare item inside).2) inner calm (sole (by rw [inScope]; rfl)) (fun item inside _ _ hangs => absurd hangs (bare item inside).1) ran
  | atGateway named ran => exact beginGateway_upkept implies phases contract pipeline begins admits laws.join laws.ends based kept' member begun standing unheld (early unstarted).1 named bare ran
  | atCatch named reservable caught isCatch ran =>
    exact beginCatch_upkept implies phases contract pipeline begins admits based kept' member begun standing unheld unstarted role unowned named isCatch reservable caught bare ran
  | atThrow named event isThrow ran =>
    exact beginThrow_upkept implies contract pipeline begins laws.propagation based kept' member begun unstarted role unowned named isThrow event
      (fun is => quiet ⟨_, _, event, by rw [isThrow, is]⟩) bare ran
  | atLink _ isLink ran => exact beginLink_upkept implies phases contract pipeline begins admits based kept' member begun standing unheld isLink bare ran

/-! ## A begin, and a release -/

theorem beginOccurrence_logs (request : BeginRequest) (role : ActivationRole) (sourceType : String) :
    (s.beginOccurrence request role sourceType).1.owners = s.owners ∧ (s.beginOccurrence request role sourceType).1.writes = s.writes ∧
      (s.beginOccurrence request role sourceType).1.draft.offered = s.draft.offered := by
  simp only [State.beginOccurrence, State.recordStart]
  (split <;> try split) <;> simp [State.activate, State.issueOccurrence, State.issue]

theorem beginOccurrence_transients (request : BeginRequest) (role : ActivationRole) (sourceType : String) :
    (s.beginOccurrence request role sourceType).1.transients = s.transients := by
  simp only [State.beginOccurrence, State.recordStart]
  (split <;> try split) <;> simp [State.activate, State.issueOccurrence, State.issue]

/-- Beginning an occurrence touches no condition. -/
theorem beginOccurrence_rekinds (formed : WellFormed program s) (request : BeginRequest) (role : ActivationRole) (sourceType : String) :
    Rekinds s (s.beginOccurrence request role sourceType).1 := by
  have begins := beginOccurrence_begins (state := s) request (fun _ => formed.distinct.occurrencesKeyed) role sourceType
  have logs := beginOccurrence_logs (s := s) request role sourceType
  refine ⟨⟨begins.scopeMap, logs.1, begins.variables, (beginOccurrence_keeps s request role sourceType).2.2, logs.2.1, logs.2.2,
    fun _ inside => by rw [begins.signals]; exact inside, by rw [begins.itemMap.1]; exact (Rekinds.refl s).items⟩,
    .issues begins.signals begins.tokens (fun issue found => ?_) begins.itemMap.1 (.of begins.slots) (beginOccurrence_transients request role sourceType)⟩
  simp only [State.beginOccurrence, State.recordStart]
  (split <;> try split) <;> simp only [State.activate, State.issueOccurrence, State.issue] <;>
    first | exact found | exact tabled_insert _ _ _ _ found | exact tabled_insert _ _ _ _ (tabled_insert _ _ _ _ found)

/-- **Nothing hangs on, or is, a begun occurrence's own**: it is fresh, or a reservation a begin may name. -/
theorem begun_bare (formed : WellFormed program s) (request : BeginRequest) (role : ActivationRole) (sourceType : String) (stands : request.scope ∈ scopeIds s)
    (admitted : ∀ id ∈ names request, Startable s request.scope id ∧ Unclaimed s id) :
    ∀ item ∈ itemList s.openItems, item.attachedTo ≠ some (s.beginOccurrence request role sourceType).2.id ∧
      item.id.occurrence ≠ (s.beginOccurrence request role sourceType).2.id := by
  have begins := beginOccurrence_begins (state := s) request (fun _ => formed.distinct.occurrencesKeyed) role sourceType
  have fresh : (∀ o ∈ s.occurrences, o.id ≠ (s.beginOccurrence request role sourceType).2.id) ∨
      ∃ reserved ∈ s.occurrences, reserved.id = (s.beginOccurrence request role sourceType).2.id ∧ request.reserved = some reserved.id := by
    rcases begins.source with ⟨reserved, facts⟩ | ⟨_, rekeyed⟩ | issued
    · exact .inr ⟨reserved, facts.member, facts.id.symm, facts.named⟩
    · exact .inl fun o inside same => rekeyed.fresh formed.issuer stands (same ▸ formed.issued.occurrences o inside)
    · exact .inl fun o inside same => issued.fresh formed.issuer stands (same ▸ formed.issued.occurrences o inside)
  intro item inside
  rcases fresh with fresh | ⟨reserved, member, same, named⟩
  · refine ⟨fun hangs => ?_, fun own => ?_⟩
    · obtain ⟨o, present, id, -⟩ := formed.owned.attachments item inside _ hangs
      exact fresh o present id
    · obtain ⟨o, present, id, -⟩ := formed.owned.itemOccurrences item inside
      exact fresh o present (id.trans own)
  · have := ((admitted reserved.id (by simp [names, named])).1.2 reserved member rfl).2.1 item inside
    rw [← same]; exact ⟨this.2, this.1⟩

theorem Waiting.same {awaits : OpenItem → Prop} (waiting : Waiting ctx awaits s) (same : Rekinds s t) (items : t.openItems = s.openItems) : Waiting ctx awaits t :=
  ⟨by rw [same.writes, same.offered]; exact waiting.1, fun item inside trigger condition =>
    (waiting.2.1 item (items ▸ inside) trigger condition).imp (·.reads same.scopes same.variables same.owners same.clock)
      (·.imp_right fun excused => excused.moved same item.kind), waiting.2.2.rekinds same⟩

/-- **A begin keeps every condition accurate or excused.** `quiet` is the one fact of reached states it reads (K in the README). -/
theorem begin_upkept {base : Program → State → Prop} {pick : Laws.Step.Pick} (implies : ∀ program state, base program state → WellFormed program state)
    (phases : Laws.Step.BodyPhases base pick) {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : Laws.Step.HookContract hooks hookWrites base)
    (pipeline : Pipeline hooks ctx) {work : Feature.Work.WorkHooks} (begins : Begins ctx hooks work) (admits : Admits ctx)
    {settled : State → OccurrenceId → Prop} (laws : Lawful ctx settled) {request : BeginRequest} (based : base ctx.program s)
    (kept : Waiting ctx (fun item => item.site = .start ∧ item.scope = request.scope ∧ (s.calledRoot request.scope = true ∧ request.scope ≠ State.root) ∧
      ((ctx.program.element? request.element).bind (·.start?)).isSome = true ∧ request.reserved = none) s)
    (held : Laws.State.HeldBegun s) (admitted : Laws.Step.Admitted s request) (origin : Laws.Step.BeginOrigin pick base ctx.program s request)
    (sole : ∀ element, BeginsElement s request element → ScopeAlone ctx s element request.scope)
    (calm : ∀ id, request.inner = some id → ¬ Terminates ctx id.element)
    (quiet : ∀ element, BeginsElement s request element → Terminates ctx element → allSignals s = [])
    (early : ∀ element, BeginsElement s request element → (ctx.program.element? element).bind (·.start?) = none → Early ctx element request.offers request.writes s t)
    (ran : Step.begin hooks ctx request s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  have formed := implies _ _ based
  obtain ⟨sourceType, begun, host, -, made, dispatched⟩ := Laws.Step.begin_ok ran
  have standing := Laws.Step.begin_scope ran
  have stands : request.scope ∈ scopeIds s := by obtain ⟨entry, inside, named⟩ := standing; exact named ▸ List.mem_map_of_mem inside
  have flowNode : host.role.isFlowNode = true := by
    have named : (s.beginOccurrence request (Step.roleOf ctx.program request) sourceType).2 = host := by rw [made]
    cases found : request.reserved.bind s.occurrence? with
    | none => rw [← named, Laws.State.beginOccurrence_role_fresh _ _ found]; exact Laws.Step.roleOf_isFlowNode
    | some reserved =>
      obtain ⟨id, reservedId, lookup⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨member, sameId⟩ := Laws.State.occurrence?_some lookup
      rw [← named, Laws.State.beginOccurrence_role_reserved _ _ found]
      exact ((admitted.2.1 id (by simp [Laws.State.names, reservedId])).1.2 reserved member sameId).2.2.2
  have facts := Laws.State.beginOccurrence_begins (state := s) request (fun _ => formed.distinct.occurrencesKeyed) (Step.roleOf ctx.program request) sourceType
  have same := beginOccurrence_rekinds formed request (Step.roleOf ctx.program request) sourceType
  have bare := begun_bare formed request (Step.roleOf ctx.program request) sourceType stands admitted.2.1
  have begunHolds := phases.begin _ s request (Step.roleOf ctx.program request) sourceType based standing admitted
    Laws.Step.roleOf_event (fun body => (Laws.Step.roleOf_body.mp body).1) rfl origin
  have begunMember := Proofs.State.stateFacts.begun s request (Step.roleOf ctx.program request) sourceType
  have newest := phases.newest _ s request (Step.roleOf ctx.program request) sourceType based
  have unrun := phases.unrun _ s request (Step.roleOf ctx.program request) sourceType based standing admitted
  have unowned := phases.unowned _ s request (Step.roleOf ctx.program request) sourceType based standing admitted
  have unheld := Laws.State.begin_unheld formed held (Step.roleOf ctx.program request) sourceType stands
    fun id reserved occurrence there same => ((admitted.2.1 id (by simp [Laws.State.names, reserved])).1.2 occurrence there same).1
  simp only [made] at unheld facts same bare begunHolds begunMember newest unrun unowned
  have items := facts.itemMap.1
  have scope := facts.scope
  have named : BeginsElement s request host.element := by
    rcases facts.source with ⟨reserved, is⟩ | ⟨reserved, is⟩ | is
    · exact .inr ⟨reserved, is.member, is.named, is.element⟩
    · exact .inr ⟨reserved, is.member, is.named, is.element⟩
    · exact .inl is.element
  have fresh : request.reserved = none → host.element = request.element := fun none_ => by
    rcases named with same | ⟨_, _, some_, _⟩
    · exact same
    · rw [none_] at some_; cases some_
  obtain ⟨entry, inside, id⟩ := standing
  refine dispatch_upkept implies phases contract pipeline begins admits laws begunHolds.1 ?_ begunMember.1 begunMember.2.1
    ⟨entry, begunMember.2.2.2 ▸ inside, id.trans scope.symm⟩ unheld begunHolds.2 calm (phases.bodied _ _ _ begunHolds.1 begunMember.1) newest unrun unowned flowNode ?_
    (fun terminates => by rw [facts.signals]; exact quiet _ named terminates) (fun unstarted => by
      have mine := early _ named unstarted
      unfold Early at mine ⊢; rw [same.writes, same.offered, facts.signals]; exact mine) (by rw [items]; exact bare) dispatched
  · have moved := kept.same same items
    refine ⟨moved.1, fun item here trigger condition => (moved.2.1 item here trigger condition).imp_right (·.imp_left fun ⟨at_, lies, called, isStart, none_⟩ => ?_), moved.2.2⟩
    rw [scope, calledRoot_same facts.scopeMap, fresh none_]
    exact ⟨at_, lies, called, isStart⟩
  · exact fun inScope => scope ▸ (sole _ named inScope).same facts.scopeMap same.owners

/-- **J, off what the items hold**: a condition's item hangs on an Activity or a Scope as its boundary alone; an arm hangs on a Gateway, and a
timeout or a delivery job is no condition's. -/
theorem unhung_condition (formed : WellFormed ctx.program s) {host : Occurrence} (member : host ∈ s.occurrences) (clean : Unhung s host.id)
    {envelope : Envelope} (enveloped : (ctx.program.element? host.element).bind (·.envelope?) = some envelope) {item : OpenItem}
    (inside : item ∈ itemList s.openItems) (met : item.kind.view.conditional ≠ none) : item.attachedTo ≠ some host.id := by
  intro hangs
  have fits := (formed.sited item inside).2.2.2
  unfold SiteFits at fits
  unfold OpenItem.attachedTo at hangs
  cases site : item.site <;> rw [site] at hangs fits <;> dsimp only at fits <;> try cases hangs
  · exact clean item inside site
  · have gateway : ((ctx.program.element? host.id.element).bind (·.gateway?)).isSome = true := fits.2.2
    rw [formed.owned.occurrenceElements host member] at gateway
    generalize ctx.program.element? host.element = found at gateway enveloped
    cases found with
    | none => cases enveloped
    | some element => cases element <;> simp_all [Element.gateway?, Element.envelope?]
  · obtain ⟨⟨timer, kind⟩, -⟩ := fits; exact met (by rw [kind]; cases open_ : timer.incidentOpen <;> simp [OpenKind.view, open_])
  · obtain ⟨job, kind, -⟩ := fits; exact met (by rw [kind]; cases open_ : job.incidentOpen <;> simp [OpenKind.view, open_])

theorem takeHeld_rekinds (s : State) (id : OccurrenceId) : Rekinds s (s.takeHeld id) ∧ (s.takeHeld id).openItems = s.openItems := by
  rw [takeHeld_def, dropHeld_eq]
  exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl s).items⟩, .same rfl rfl rfl rfl fun _ entry there => ⟨entry, by
    dsimp only at there; rw [Std.ExtTreeMap.getElem?_filter'] at there; exact (Option.filter_eq_some_iff.mp there).1, fun none_ => none_⟩⟩, rfl⟩

/-- **A release keeps every condition accurate or excused.** It runs the entry of an occurrence that is not fresh: its boundaries may be open already. -/
theorem releaseHeld_upkept {base : Program → State → Prop} {pick : Laws.Step.Pick} (implies : ∀ program state, base program state → WellFormed program state)
    (phases : Laws.Step.BodyPhases base pick) {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : Laws.Step.HookContract hooks hookWrites base)
    (pipeline : Pipeline hooks ctx) {work : Feature.Work.WorkHooks} (begins : Begins ctx hooks work) (admits : Admits ctx)
    {settled : State → OccurrenceId → Prop} (laws : Lawful ctx settled) {id : OccurrenceId} (based : base ctx.program s)
    (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (drained : s.draft.offered = s.writes.length)
    (silent : ∀ held, s.slots.heldMap[id]? = some held → held.writes = [])
    (sole : ∀ host ∈ s.occurrences, ScopeAlone ctx s host.element host.scope)
    (ran : Step.releaseHeld hooks ctx id s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  rcases Laws.Step.releaseHeld_ok ran with rfl | ⟨held, host, next, there, found, begun, role, listed, arrived, rfl⟩
  · exact kept
  obtain ⟨same, items⟩ := takeHeld_rekinds s id
  have keptT := kept.same same items
  have drainedT : (s.takeHeld id).draft.offered = (s.takeHeld id).writes.length := by rw [same.writes, same.offered]; exact drained
  have taken := phases.takeHeld _ _ id based
  have steady := Laws.State.takeHeld_steady s id
  obtain ⟨member, named⟩ := occurrence?_some found
  have stands : host ∈ (s.takeHeld id).occurrences := by rw [steady.occurrences]; exact member
  have owns : ∀ scope ∈ (s.takeHeld id).scopes, scope.occurrence ≠ some host.id := by
    rw [steady.scopes, named]; exact phases.ownsListed _ _ id based listed
  have clean : Unhung (s.takeHeld id) host.id := fun item inside at_ => by
    have none_ := kept.sorts.unhung item (items ▸ inside) _ at_
    rw [named, there] at none_; cases none_
  have unhung : ∀ {envelope}, (ctx.program.element? host.element).bind (·.envelope?) = some envelope → ∀ item ∈ itemList (s.takeHeld id).openItems,
      (itemCondition? ctx item).isSome = true → item.kind.view.conditional ≠ none → item.attachedTo = some host.id → Step.opensBoundaries envelope = true := fun enveloped item inside _ met hangs =>
    absurd hangs (unhung_condition (implies _ _ taken) stands clean enveloped inside met)
  have unheld : (s.takeHeld id).slots.heldMap[host.id]? = none := by
    rw [takeHeld_def, dropHeld_eq, named]; dsimp only
    rw [Std.ExtTreeMap.getElem?_filter', there]; simp [Option.filter]
  suffices done : Upkept ctx (fun _ => False) (Excused ctx) next by
    exact done.same (by rw [Laws.Step.recordActivation_eq]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl next).items⟩, .same rfl rfl rfl rfl⟩) (by rw [Laws.Step.recordActivation_eq])
  rcases Laws.Step.rearrive_ok arrived with ⟨header, payload, activity, ran⟩ | ⟨header, payload, inScope, ran⟩
  · rcases beginActivity_upkept implies phases contract pipeline begins admits laws.work taken keptT stands begun unheld drainedT (Laws.Step.activity_named activity).2 role owns
      (Laws.Step.activity_named activity).1 activity (unhung (Laws.IL.activity_envelope activity)) ran with rfl | done
    · exact keptT.holds clean
    · exact done
  · exact beginScope_upkept implies phases contract pipeline begins admits laws.scopes laws.flow taken keptT stands begun role (Laws.Step.scope_named inScope) owns inScope
      (Laws.IL.scope_envelope inScope) clean unheld ⟨drainedT, rfl, .inl (silent _ there)⟩ (fun item inside => scope_itemless admits (implies _ _ taken) stands begun role inScope inside) (fun _ inner => by cases inner) (fun _ inner => by cases inner)
      ((sole host member (by rw [inScope]; rfl)).same same.scopes same.owners) (unhung (Laws.IL.scope_envelope inScope)) ran

/-! ## The raise: it queues, and touches nothing a condition reads

In stage one a raise writes nothing: no profile of it selects catch variables, Error-path outputs or a Call's raised outputs, and none compensates an
Error exit. What is left queues signals, drops held entries and marks the draft offered. -/

/-- `t` is `s` but for what no condition, offer or firing reads, its queue grown at most, by what fits. -/
structure Untouched (ctx : Ctx) (s t : State) : Prop where
  requeues : Requeues s t
  items : t.openItems = s.openItems
  sorts : Sorts ctx s → Sorts ctx t
  tabled : ∀ issue : Issue, (s.issued[issue]?).isSome = true → (t.issued[issue]?).isSome = true

theorem Untouched.of (same : Rekinds s t) (items : t.openItems = s.openItems) : Untouched ctx s t :=
  ⟨same.toRequeues, items, fun sorts => sorts.queues same.queues, same.queues.tabled⟩

theorem Untouched.refl (s : State) : Untouched ctx s s := .of (.refl s) rfl

theorem Requeues.trans {u : State} (one : Requeues s t) (two : Requeues t u) : Requeues s u where
  scopes := two.scopes.trans one.scopes
  owners := two.owners.trans one.owners
  variables := two.variables.trans one.variables
  clock := two.clock.trans one.clock
  writes := two.writes.trans one.writes
  offered := two.offered.trans one.offered
  queued signal inside := two.queued signal (one.queued signal inside)
  items id := by
    obtain ⟨first, one⟩ := one.items id
    obtain ⟨second, two⟩ := two.items id
    exact ⟨fun item => second { item with kind := first item }, by rw [two, one, Option.map_map]; rfl⟩

theorem Untouched.trans {u : State} (one : Untouched ctx s t) (two : Untouched ctx t u) : Untouched ctx s u :=
  ⟨one.requeues.trans two.requeues, two.items.trans one.items, two.sorts ∘ one.sorts, fun issue found => two.tabled issue (one.tabled issue found)⟩

theorem Untouched.endable (untouched : Untouched ctx s t) {id : OccurrenceId} (endable : Endable ctx s id) : Endable ctx t id :=
  ⟨fun unit index fresh => untouched.tabled _ (endable.1 unit index fresh), fun item inside => endable.2 item (untouched.items ▸ inside)⟩

theorem Untouched.signal (untouched : Untouched ctx s t) {signal : Signal} (fits : Fits ctx s signal) :
    Untouched ctx s (t.signal signal) :=
  untouched.trans ⟨signal_requeues t signal, by rw [signal_eq], fun sorts => sorts.signal ⟨fits.1, fun id named => untouched.endable (fits.2 id named)⟩,
    by rw [signal_eq]; exact fun _ found => found⟩

/-- What a raise ends may end: its host, its thrower and whatever owns a scope occurrence it passes. -/
structure Raisers (ctx : Ctx) (s : State) (origin : Origin) : Prop where
  host : ∀ id, origin.host = some id → Endable ctx s id
  thrower : ((ctx.program.element? origin.element).bind (·.event?)).isSome = true → ∀ id, origin.thrower = some id → Endable ctx s id
  owner : ∀ entry ∈ s.scopes, ∀ id, entry.occurrence = some id → Endable ctx s id

theorem Raisers.moved {origin : Origin} (may : Raisers ctx s origin) (untouched : Untouched ctx s t) : Raisers ctx t origin :=
  ⟨fun id is => untouched.endable (may.host id is), fun event id is => untouched.endable (may.thrower event id is),
    fun entry inside id is => untouched.endable (may.owner entry (scopes_congr untouched.requeues.scopes ▸ inside) id is)⟩

theorem Untouched.held (untouched : Untouched ctx s t) (scope : ScopeOccurrenceId) : Untouched ctx s (t.withdrawHeld scope) :=
  untouched.trans (.of (by rw [withdrawHeld_eq]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl t).items⟩, .same rfl rfl rfl rfl (by have less := held_quiet t scope; rw [withdrawHeld_eq] at less; exact less.held)⟩) (by rw [withdrawHeld_eq]))

theorem Untouched.drops (untouched : Untouched ctx s t) (inside : List ScopeOccurrenceId) : Untouched ctx s (t.dropRuns inside) :=
  untouched.trans (.of (by rw [dropRuns_eq]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl t).items⟩, .same rfl rfl rfl rfl⟩) (by rw [dropRuns_eq]))

/-- Where every write is offered already, carrying the rest carries none. -/
theorem Untouched.carries (untouched : Untouched ctx s t) (drained : s.draft.offered = s.writes.length) (offers : List WriteEvent) :
    Untouched ctx s (t.carryUnoffered offers).1 := by
  refine untouched.trans (.of ?_ (by rw [carryUnoffered_eq]))
  rw [carryUnoffered_eq]
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, by show t.writes.length = t.draft.offered; rw [untouched.1.offered, untouched.1.writes, drained],
    fun _ inside => inside, (Rekinds.refl t).items⟩, .same rfl rfl rfl rfl⟩

/-- Where every write is offered already, what is carried on is what was carried. -/
theorem carried_none (drained : s.draft.offered = s.writes.length) {offers : List WriteEvent} (bare : offers = []) : (s.carryUnoffered offers).2 = [] := by
  rw [carryUnoffered_eq]
  dsimp only
  rw [bare, List.nil_append]
  exact List.drop_eq_nil_of_le (Nat.le_of_eq drained.symm)

/-- A catch of this trigger writes nothing. -/
def Silent (ctx : Ctx) (trigger : Trigger) : Prop := ∀ raised caught, ctx.catches raised trigger = some caught → caught.writes = []

/-- What a raise reads of the registered hooks and of admission in stage one. -/
structure Raises (ctx : Ctx) (propagation : Feature.Propagation.PropagationHooks) : Prop where
  mapped : propagation.mappedErrorOutputs = Feature.Work.mappedErrorOutputs Feature.Data.writeOutputs
  drops : propagation.dropRuns = Feature.Compensation.dropWithin
  unmapped : ctx.program.options.errorPathOutputs = .none
  uncalled : ctx.program.options.raisedCallOutputs = .none
  undetoured : ctx.program.options.errorExitCompensation = .drops
  contained : Feature.Propagation.propagatesFromHandler ctx = false
  boundaries : ∀ element, ∀ boundary ∈ Feature.Propagation.boundariesOf ctx element,
    boundary.envelope.asyncBefore = false ∧ Silent ctx boundary.subscription.trigger
  starts : ∀ state occurrence, ∀ start ∈ Feature.Propagation.eventSubProcesses ctx state occurrence, Silent ctx start.2.1.trigger

/-- What the chosen candidate writes is what its catch writes. -/
theorem best?_writes {α : Type} {raised : Raised} {trigger : α → Trigger} {candidates : List α} {chosen : α} {writes : List (String × Value)}
    (found : Feature.Propagation.best? ctx raised trigger candidates = some (chosen, writes)) :
    ∃ caught, ctx.catches raised (trigger chosen) = some caught ∧ writes = caught.writes := by
  unfold Feature.Propagation.best? at found
  obtain ⟨⟨caught, candidate⟩, folded, same⟩ := Option.map_eq_some_iff.mp found
  cases same
  refine ⟨caught, ?_, rfl⟩
  refine Laws.State.foldl_keeps (fun chosen => ∀ pair ∈ chosen, ctx.catches raised (trigger pair.2) = some pair.1) _
    candidates none (fun chosen candidate _ held pair member => ?_) (by simp) _ folded
  split at member
  · exact held pair member
  · cases member; assumption
  · split at member
    · cases member; assumption
    · exact held pair member

section Raise

variable {propagation : Feature.Propagation.PropagationHooks}

theorem mapped_nothing (raises : Raises ctx propagation) {origin : Origin} (ran : propagation.mappedErrorOutputs ctx origin [] s = .ok t) : t = s := by
  rw [raises.mapped] at ran
  unfold Feature.Work.mappedErrorOutputs at ran
  rw [raises.unmapped] at ran
  cases hosted : origin.host with
  | none => rw [hosted] at ran; cases ran
  | some host =>
    rw [hosted] at ran
    obtain ⟨_, -, ran⟩ := Laws.ok_bind ran
    simp only [List.filter_nil, List.isEmpty_nil, ↓reduceIte] at ran
    unfold Feature.Data.writeOutputs at ran
    cases ran
    rfl

theorem hostLeaves_untouched (raises : Raises ctx propagation) {origin : Origin} (may : Raisers ctx s origin) {removed : Option ScopeOccurrenceId}
    (ran : Feature.Propagation.hostLeaves propagation ctx origin removed s = .ok t) : Untouched ctx s t := by
  unfold Feature.Propagation.hostLeaves at ran
  split at ran
  · cases ran; exact .refl _
  · rename_i hosted
    split at ran
    · cases ran; exact .refl _
    · obtain ⟨written, wrote, made⟩ := Laws.ok_map ran
      subst made
      obtain rfl := mapped_nothing raises wrote
      split
      · exact .refl _
      · exact (Untouched.refl _).signal (.complete (may.host _ hosted))

theorem catchDecided_untouched (raises : Raises ctx propagation) {origin : Origin} (may : Raisers ctx s origin) {scope : ScopeOccurrenceId} {removed : Option ScopeOccurrenceId}
    (ran : Feature.Propagation.catchDecided propagation ctx origin scope [] removed s = .ok t) : Untouched ctx s t := by
  unfold Feature.Propagation.catchDecided at ran
  exact hostLeaves_untouched raises may (by simpa [bind, Except.bind] using ran)

theorem throwerLeaves_untouched {origin : Origin} {s : State} (may : Raisers ctx s origin) : Untouched ctx s (Feature.Propagation.throwerLeaves ctx origin s) := by
  unfold Feature.Propagation.throwerLeaves
  dsimp only
  split
  · rename_i standing event
    obtain ⟨id, thrown, found⟩ := Option.bind_eq_some_iff.mp standing
    exact (Untouched.refl _).signal (.complete ((occurrence?_some found).2 ▸ may.thrower (by rw [event]; rfl) id thrown))
  · exact .refl _

theorem fires_untouched (boundary : Boundary) (host : Option OccurrenceId) (scope : ScopeOccurrenceId) (offers : List WriteEvent) (s : State)
    (may : ∀ id, host = some id → Endable ctx s id) :
    Untouched ctx s (boundary.fire host none scope [] offers s) := by
  rw [Laws.Hooks.fire_eq]
  refine Untouched.signal ?_ (.plain trivial)
  split
  · cases host with
    | none => exact .refl _
    | some owner => exact (Untouched.refl _).signal (.cancel (may owner rfl))
  · exact .refl _

theorem undetoured_none (raises : Raises ctx propagation) {raised : Raised} {origin : Origin} {catcher : ScopeOccurrenceId} {element : ElementId}
    {inclusive : Bool} : Feature.Propagation.exitDetour propagation ctx raised origin catcher element inclusive s = none := by
  unfold Feature.Propagation.exitDetour
  rw [raises.undetoured]

theorem interrupted_untouched (raises : Raises ctx propagation) {occurrence : ScopeOccurrence} {parent : ScopeOccurrenceId}
    (ran : Feature.Propagation.interruptedOutputs ctx occurrence parent s = .ok t) : t = s := by
  unfold Feature.Propagation.interruptedOutputs at ran
  rw [raises.unmapped] at ran
  cases ran; rfl

theorem dropped_untouched (raises : Raises ctx propagation) (scope : ScopeOccurrenceId) (s : State) :
    Untouched ctx s ((propagation.dropRuns ctx scope s).withdrawHeld scope) := by
  rw [raises.drops]
  exact ((Untouched.refl s).drops _).held _

theorem leaves_untouched (raises : Raises ctx propagation) {raised : Raised} (uncancelled : raised.isCancel = false) {origin : Origin} (may : Raisers ctx s origin)
    {occurrence : ScopeOccurrence} {parent : ScopeOccurrenceId} {boundary : Boundary} {carried : Bool} (drained : s.draft.offered = s.writes.length)
    (inside : occurrence ∈ s.scopes) (unmarked : boundary.envelope.asyncBefore = false)
    (ran : Feature.Propagation.leaveOccurrence propagation ctx raised origin occurrence parent boundary [] s = .ok (t, carried)) : Untouched ctx s t := by
  unfold Feature.Propagation.leaveOccurrence at ran
  rw [uncancelled, undetoured_none raises, unmarked] at ran
  simp only [Bool.false_eq_true, ↓reduceIte] at ran
  split at ran
  · obtain ⟨decided, decision, ran⟩ := Laws.ok_bind ran
    obtain ⟨outputs, out, made⟩ := Laws.ok_map ran
    cases made
    obtain rfl := interrupted_untouched raises out
    have dropped := dropped_untouched raises occurrence.id s
    have before := (dropped.trans (catchDecided_untouched raises (may.moved dropped) decision)).carries drained origin.offers
    exact before.trans (fires_untouched _ _ _ _ _ fun id is => before.endable (may.owner occurrence inside id is))
  · obtain ⟨decided, decision, ran⟩ := Laws.ok_bind ran
    cases ran
    have before := catchDecided_untouched raises may decision
    have fired := before.trans (fires_untouched boundary occurrence.occurrence parent origin.offers decided fun id is => before.endable (may.owner occurrence inside id is))
    exact fired.trans (throwerLeaves_untouched (may.moved fired))

theorem exhausted_untouched (raises : Raises ctx propagation) {raised : Raised} {origin : Origin} (may : Raisers ctx s origin) {handler : Option ScopeOccurrenceId}
    (ran : Feature.Propagation.exhausted propagation ctx raised origin handler s = .ok t) : Untouched ctx s t := by
  unfold Feature.Propagation.exhausted at ran
  split at ran
  · obtain ⟨left, leaves, ran⟩ := Laws.ok_bind ran
    obtain ⟨_, -, ran⟩ := Laws.ok_bind ran
    cases ran
    exact (hostLeaves_untouched raises may leaves).signal (.plain trivial)
  · unfold Feature.Propagation.unhandledError at ran
    split at ran
    · obtain ⟨left, leaves, made⟩ := Laws.ok_map ran
      subst made
      exact (hostLeaves_untouched raises may leaves).signal (.plain trivial)
    · obtain ⟨left, leaves, ran⟩ := Laws.ok_bind ran
      split at ran
      · simp at ran
      · split at ran
        · cases ran; exact hostLeaves_untouched raises may leaves
        · simp at ran
  · obtain ⟨left, leaves, made⟩ := Laws.ok_map ran
    subst made
    have before := hostLeaves_untouched raises may leaves
    exact before.trans (throwerLeaves_untouched (may.moved before))
  · simp at ran

theorem level_starts {origin : Origin} {occurrence : ScopeOccurrence} {jumped : Option (Option ElementId)} {start : ElementId × Subscription × Bool}
    (inside : start ∈ Feature.Propagation.levelCandidates ctx origin s occurrence jumped) :
    start ∈ Feature.Propagation.eventSubProcesses ctx s occurrence := by
  unfold Feature.Propagation.levelCandidates at inside
  split at inside
  · unfold Feature.Propagation.handlerCandidates at inside
    dsimp only at inside
    split at inside
    · cases inside
    · split at inside
      · exact inside
      · split at inside
        · cases inside
        · exact (List.mem_filter.mp inside).1
  · unfold Feature.Propagation.jumpCandidates at inside
    dsimp only at inside
    split at inside
    · cases inside
    · exact inside

/-- An Event Sub-Process is a Scope, so no Terminate End. -/
theorem level_calm (names : ∀ element ∈ ctx.program.elements, ctx.program.element? element.header.id = some element) {occurrence : ScopeOccurrence}
    {start : ElementId × Subscription × Bool} (inside : start ∈ Feature.Propagation.eventSubProcesses ctx s occurrence) : ¬ Terminates ctx start.1 := by
  unfold Feature.Propagation.eventSubProcesses Feature.Propagation.startsOf at inside
  obtain ⟨child, listed, made⟩ := List.mem_filterMap.mp inside
  obtain ⟨⟨header, payload⟩, typed, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp made
  have present : child ∈ ctx.program.elements := by
    rcases Laws.State.childrenOf_mem listed with ⟨_, _, there⟩ | ⟨_, there⟩
    · obtain ⟨_, -, found⟩ := List.mem_filterMap.mp there
      exact Laws.IL.element?_mem found
    · exact (List.mem_filter.mp there).1
  refine unterminated_scope ?_
  dsimp only
  rw [← Laws.Step.scope?_header typed, names child present, Option.bind_some, typed]; rfl

theorem search_untouched (raises : Raises ctx propagation) (names : ∀ element ∈ ctx.program.elements, ctx.program.element? element.header.id = some element) {raised : Raised} (uncancelled : raised.isCancel = false) {origin : Origin} (may : Raisers ctx s origin)
    (drained : s.draft.offered = s.writes.length) (bare : origin.offers = []) {carried : Bool} : ∀ fuel jumped current,
      Feature.Propagation.searchScopes propagation ctx raised origin s fuel jumped current = .ok (t, carried) → Untouched ctx s t
  | 0, _, _, ran => exhausted_untouched raises may (Laws.Propagation.uncarried_ok (by simpa [Feature.Propagation.searchScopes] using ran)).1
  | _ + 1, _, none, ran => exhausted_untouched raises may (Laws.Propagation.uncarried_ok (by simpa [Feature.Propagation.searchScopes] using ran)).1
  | fuel + 1, jumped, some current, ran => by
    unfold Feature.Propagation.searchScopes at ran
    split at ran
    · simp at ran
    · rename_i occurrence found
      dsimp only at ran
      split at ran
      · rw [raises.contained] at ran
        exact exhausted_untouched raises may (Laws.Propagation.uncarried_ok ran).1
      · obtain ⟨passed, pass, ran⟩ := Laws.ok_bind ran
        obtain rfl : s = passed := by
          unfold Feature.Propagation.passCallOutputs at pass
          rw [raises.uncalled] at pass
          cases pass; rfl
        split at ran
        · rename_i element start interrupting writes handled
          obtain ⟨caught, catches, rfl⟩ := best?_writes handled
          have calm := level_calm names (level_starts (Laws.Propagation.decidedOnly_mem (Laws.Propagation.best?_mem handled)))
          have silent := raises.starts _ _ _ (level_starts (Laws.Propagation.decidedOnly_mem (Laws.Propagation.best?_mem handled))) _ _ catches
          rw [silent] at ran
          have undetoured : (if interrupting then Feature.Propagation.exitDetour propagation ctx raised origin occurrence.id element false s else none) = none := by
            split
            · exact undetoured_none raises
            · rfl
          simp only [undetoured] at ran
          obtain ⟨decided, decision, ran⟩ := Laws.ok_bind ran
          cases ran
          cases interrupting
          · have before := (catchDecided_untouched raises may decision).signal
              (.begins (request := { element, scope := occurrence.id, handled := Feature.Propagation.handledFailure decided raised origin, offers := origin.offers }) calm nofun nofun ⟨bare, .inl rfl⟩)
            exact before.trans (throwerLeaves_untouched (may.moved before))
          · have dropped := dropped_untouched raises occurrence.id s
            have decidedU := dropped.trans (catchDecided_untouched raises (may.moved dropped) decision)
            exact (decidedU.carries drained _).signal (.begins calm nofun nofun
              ⟨carried_none (by rw [decidedU.1.offered, decidedU.1.writes]; exact drained) bare, .inl rfl⟩)
        · rename_i boundary writes parent _ bounded _
          obtain ⟨caught, catches, rfl⟩ := best?_writes bounded
          have offered := Laws.Propagation.decidedOnly_mem (Laws.Propagation.best?_mem bounded)
          have ⟨unmarked, silent⟩ : boundary.envelope.asyncBefore = false ∧ Silent ctx boundary.subscription.trigger := by
            split at offered
            · split at offered
              · cases offered
              · exact raises.boundaries _ _ offered
            · cases offered
          rw [silent _ _ catches] at ran
          exact leaves_untouched raises uncancelled may drained (scopeOf?_some found).1 unmarked ran
        · exact search_untouched raises names uncancelled may drained bare fuel _ _ ran

/-- **A raise touches nothing a condition reads.** `drained`: a unit starts with every write offered. -/
theorem raise_untouched (raises : Raises ctx propagation) (names : ∀ element ∈ ctx.program.elements, ctx.program.element? element.header.id = some element) {raised : Raised} (uncancelled : raised.isCancel = false) {origin : Origin} (may : Raisers ctx s origin)
    (drained : s.draft.offered = s.writes.length) (bare : origin.offers = []) {carried : Bool}
    (ran : Feature.Propagation.raise propagation ctx raised origin s = .ok (t, carried)) : Untouched ctx s t := by
  unfold Feature.Propagation.raise at ran
  dsimp only at ran
  split at ran
  · rename_i host boundary writes hosted bounded
    obtain ⟨caught, catches, rfl⟩ := best?_writes bounded
    have offered := Laws.Propagation.decidedOnly_mem (Laws.Propagation.best?_mem bounded)
    have ⟨unmarked, silent⟩ : boundary.envelope.asyncBefore = false ∧ Silent ctx boundary.subscription.trigger := by
      split at offered
      · cases offered
      · exact raises.boundaries _ _ offered
    rw [silent _ _ catches, unmarked, show lastWrites ([] : List (String × Value)) = [] by simp [lastWrites, keyed]] at ran
    simp only [Bool.false_eq_true, ↓reduceIte] at ran
    obtain ⟨left, leaves, made⟩ := Laws.ok_map ran
    cases made
    obtain rfl := mapped_nothing raises leaves
    exact (((Untouched.refl _).carries drained _).signal (.complete (may.host _ hosted))).trans (fires_untouched _ _ _ _ _ nofun)
  · exact search_untouched raises names uncancelled may drained bare _ _ _ ran

end Raise

/-! ## The signals no hook of a begin or a completion runs -/

/-- **`Hooks.written` after a raise in the lane**: whatever it offers, an item is accurate, still owed a write or excused. -/
theorem offerWrites_upkept (edge : ctx.program.options.conditionalRetrigger = .edge) {writes : List WriteEvent}
    (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (formed : WellFormed ctx.program s)
    (ran : offerWrites ctx writes s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  unfold offerWrites at ran
  obtain ⟨⟨after, fired⟩, offered, ran⟩ := Laws.ok_bind ran
  cases ran
  obtain ⟨-, moved, -⟩ := offerBeside_settles edge (skip := fun _ => false) (fun _ _ => rfl) _ formed offered
  refine ⟨by rw [moved.writes, moved.offered]; exact kept.1, fun item inside trigger condition => ?_, kept.sorts.rekinds moved⟩
  rcases (kept.awaitsMore (more := fun _ => (false : Bool) = true) fun _ => False.elim).offersAny edge (skip := fun _ => false) (fun _ _ => rfl) formed offered
      (fun _ kind doom => doom.moved moved kind) item inside trigger condition with accurate | ⟨write, waits, -, to⟩ | skipped | doom
  · exact .inl accurate
  · exact .inr (.inl ⟨write, by rw [moved.writes, moved.offered]; exact waits, to⟩)
  · cases skipped
  · exact .inr (.inr (.inr doom))

/-- **`Hooks.removeVariables` of Data in the lane**: a deletion owes every condition that reads it. -/
theorem removeVariables_upkept (plain : NamesDecide ctx) {scope : ScopeOccurrenceId} {names : List String} {source : WriteSource}
    (formed : WellFormed ctx.program s) (kept : Upkept ctx (fun _ => False) (Excused ctx) s)
    (ran : Feature.Data.removeVariables ctx scope names source s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  unfold Feature.Data.removeVariables at ran
  cases ran
  induction names generalizing s with
  | nil => exact kept
  | cons name rest next =>
    simp only [List.foldl_cons]
    have both := Laws.Data.removeAt_induction (source := source) (state := s) (name := name) (owner := Feature.Data.itemOwner? ctx s scope name <|> s.owner? scope name)
      (fun u => WellFormed ctx.program u ∧ Upkept ctx (fun _ => False) (Excused ctx) u)
      (fun u target name ⟨formed, kept⟩ => ⟨removeVariable_wellFormed formed, kept.wrote (queues := by unfold State.removeVariable; exact .same rfl rfl rfl rfl) formed plain (removeVariable_wrote u target name) (removeVariable_alone u target name) rfl rfl fun item excused => by
        have same : (u.removeVariable target name).scopeMap = u.scopeMap ∧ (u.removeVariable target name).owners = u.owners ∧
            (u.removeVariable target name).openItems = u.openItems ∧ allSignals (u.removeVariable target name) = allSignals u := by
          unfold State.removeVariable; exact ⟨rfl, rfl, rfl, rfl⟩
        rcases excused with ⟨key, write, may, queued, f, withdraw, stored, withdraws, taken⟩ | waits
        · exact .inl ⟨key, write, may, by rw [same.2.2.2]; exact queued, f, withdraw, by rw [same.2.2.1]; exact stored, withdraws, taken.congr same.1 same.2.1 rfl rfl rfl⟩
        · exact .inr (waits.congr rfl rfl (fun root => by rw [calledRoot_same same.1]; exact root) fun _ inside => by rw [same.2.2.2]; exact inside)⟩)
      (fun u facts ⟨formed, kept⟩ => ⟨recordWrites_wellFormed formed facts, kept.records facts⟩) ⟨formed, kept⟩
    exact next both.1 both.2

/-- What a cut whose removed firings doomed nothing left open keeps: `Upkept.cut` asks that no withdrawing item goes at all. -/
theorem Upkept.cutBy {awaits : OpenItem → Prop} (kept : Upkept ctx awaits (Excused ctx) s) (formed : WellFormed ctx.program s) (formedT : WellFormed ctx.program t)
    (cut : Cut s t) (spares : ∀ f ∈ itemList s.openItems, ∀ withdraw, withdrawal ctx f = some withdraw → ∀ x ∈ itemList t.openItems, Taken s x withdraw →
      t.openItems[f.id]? = some f) : Upkept ctx awaits (Excused ctx) t := by
  have old : ∀ x ∈ itemList t.openItems, x ∈ itemList s.openItems := fun x inside => by
    obtain ⟨key, at_⟩ := mem_itemList.mp inside
    exact mem_itemList.mpr ⟨key, (cut.items key).elim (fun gone => by rw [gone] at at_; cases at_) fun same => same ▸ at_⟩
  refine kept.moved formed formedT cut.log.1 cut.log.2 cut.clock (fun x inside _ _ doom => ?_) (sorts := cut.sorts) fun x inside =>
    .inr ⟨old x inside, by unfold homeScope State.ownScope State.localScope? State.ownedBy; rw [cut.scopes, cut.owners],
      fun over _ => ⟨scopeOf?_congr cut.scopes over, by rw [cut.variables]⟩⟩
  rcases doom with ⟨key, write, may, queued, f, withdraw, stored, withdraws, struck⟩ | waits
  · obtain rfl : f.id = key := formed.distinct.items _ _ stored
    exact .inl ⟨f.id, write, may, by rw [cut.queued]; exact queued, f, withdraw, spares f (mem_itemList.mpr ⟨_, stored⟩) withdraw withdraws x inside struck, withdraws,
      struck.congr cut.scopes cut.owners rfl rfl rfl⟩
  · exact .inr (waits.congr rfl rfl (fun root => by rw [calledRoot_same cut.scopes]; exact root) fun request queued => by rw [cut.queued]; exact queued)

/-- **A queued cancellation keeps the lane's invariant**: what a firing it takes along would have withdrawn, it takes too. `bare`: no item the
occurrence itself holds withdraws anything (C in the README). -/
theorem cancel_upkept {le : Issue → Issue → Bool} {id : OccurrenceId} (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (formed : WellFormed ctx.program s)
    (bare : ∀ item ∈ itemList s.openItems, item.id.occurrence = id → withdrawal ctx item = none) :
    Upkept ctx (fun _ => False) (Excused ctx) (s.cancelOccurrence le id) := by
  cases found : s.occurrence? id with
  | none => rw [cancelOccurrence_absent found]; exact kept
  | some occurrence =>
    obtain ⟨member, named⟩ := occurrence?_some found
    have cut : Cut s (s.withdrawOccurrence id) := .withdraw formed (.host id)
    have closed := closeOwnItems_wellFormed formed id
    obtain ⟨withdrawn, -, same⟩ := withdrawAll (((s.closeOwnItems id).disarm id).scopes.filter (·.occurrence == some id)) _ (disarm_wellFormed closed id)
    rw [← withdrawOccurrence_eq formed.owners] at withdrawn same
    have old : ∀ x ∈ itemList (s.withdrawOccurrence id).openItems, s.openItems[x.id]? = some x ∧ (s.withdrawOccurrence id).openItems[x.id]? = some x := fun x inside => by
      obtain ⟨key, at_⟩ := mem_itemList.mp inside
      obtain rfl := withdrawn.distinct.items _ _ at_
      exact ⟨(cut.items x.id).elim (fun gone => by rw [gone] at at_; cases at_) fun same => same ▸ at_, at_⟩
    have spared : ∀ x ∈ itemList (s.withdrawOccurrence id).openItems, ¬ Taken s x (.host id) := fun x inside taken => by
      have none_ := (taken_iff formed (old x inside).1 (.host id)).mpr taken
      rw [show (Withdrawal.host id).withdrawFrom s = s.withdrawOccurrence id from rfl, (old x inside).2] at none_
      cases none_
    have keptW : Upkept ctx (fun _ => False) (Excused ctx) (s.withdrawOccurrence id) := kept.cutBy formed withdrawn cut fun f openF withdraw withdraws x inside struck => by
      obtain ⟨_, atF⟩ := mem_itemList.mp openF
      obtain rfl := formed.distinct.items _ _ atF
      refine (cut.items f.id).elim (fun gone => ?_) fun same => same.trans atF
      refine absurd ?_ (spared x inside)
      have openX : x ∈ itemList s.openItems := mem_itemList.mpr ⟨_, (old x inside).1⟩
      have hanging : f.attachedTo = some id → Taken s x (.host id) := fun hangs => by
        rcases withdrawal_of withdraws with ⟨p, rfl, onF⟩ | ⟨p, rfl, onF⟩ | ⟨-, onF, -⟩
        · obtain rfl := Option.some.inj (onF.symm.trans hangs); exact struck
        · obtain rfl := Option.some.inj (onF.symm.trans hangs); exact .inr (.inl struck)
        · rw [onF] at hangs; cases hangs
      rcases (taken_iff formed atF (.host id)).mp gone with own | hangs | ⟨entry, owned, lies⟩
      · rw [bare f openF own] at withdraws; cases withdraws
      · exact hanging hangs
      · by_cases hangs : f.attachedTo = some id
        · exact hanging hangs
        · obtain ⟨inside_, owns⟩ := mem_ownedBy owned
          rcases struck_inside formed openF openX withdraws (by rw [scopeOf?_of_mem formed.distinct.scopesKeyed inside_]; exact owns) hangs lies struck with within | on
          · exact .inr (.inr ⟨entry, owned, within⟩)
          · exact .inr (.inl on)
    have free : ∀ item ∈ itemList (s.withdrawOccurrence id).openItems, item.id.occurrence ≠ occurrence.id ∧ item.attachedTo ≠ some occurrence.id := fun item inside =>
      ⟨fun own => spared item inside (.inl (own.trans named)), fun on => spared item inside (.inr (.inl (named ▸ on)))⟩
    have parting : Upkept ctx (fun _ => False) (Parting ctx occurrence.id) (s.withdrawOccurrence id) :=
      ⟨keptW.1, fun item inside trigger condition => (keptW.2 item inside trigger condition).imp_right (·.imp_right (·.imp_right .inl)), keptW.sorts⟩
    have cancels := cancelOccurrence_some (le := le) found
    obtain ⟨ended, cancelled, made⟩ := cancels
    rw [made]
    have stays : occurrence ∈ (s.withdrawOccurrence id).occurrences := by
      rw [same, disarm_eq closed.rangeKeyed closed.attached]
      refine mem_occurrenceList_filter_val.mpr ⟨by rw [closeOwnItems_def]; exact member, ?_⟩
      cases begunFlag : occurrence.begun
      · rw [Bool.false_or, Bool.not_eq_true', List.any_eq_false]
        intro reserving held _
        obtain ⟨heldOld, attached⟩ := List.mem_filter.mp held
        obtain ⟨host, hosted, hostNamed, rest⟩ := closed.owned.attachments reserving heldOld _ (by simpa only [beq_iff_eq] using attached)
        rw [closeOwnItems_def] at hosted
        rw [nodup_map_eq formed.distinct.occurrences hosted member (hostNamed.trans named.symm)] at rest
        simp only [rest.1, Bool.true_eq_false] at begunFlag
      · simp only [List.any_filter, Bool.true_or]
    have removed := parting.removes (le := le) withdrawn stays free
    rw [named] at removed
    exact removed.same ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl _).items⟩, .same rfl rfl rfl rfl⟩ rfl

/-- An instance's end leaves nothing open. -/
theorem ended_empty {le : Issue → Issue → Bool} {status : InstanceStatus} {failure : Option InstanceFailure} {program : Program} (formed : WellFormed program s) :
    ∀ item, item ∉ itemList (Step.endInstance le status failure s).openItems := fun item inside => by
  obtain ⟨present, -, reach⟩ := formed.rooted
  rw [show (Step.endInstance le status failure s).openItems = (s.clearInside le State.root).openItems by rw [Laws.Step.endInstance_eq]] at inside
  obtain ⟨old, outside | kept⟩ := ((clearInside_cleared (le := le) formed present []).items item).mp inside
  · obtain ⟨entry, member, named⟩ := List.mem_map.mp (formed.owned.itemScopes item old)
    exact absurd (named ▸ reach entry member) outside
  · cases kept

/-- **An instance's end leaves no condition open.** -/
theorem endInstance_upkept {le : Issue → Issue → Bool} {status : InstanceStatus} {failure : Option InstanceFailure} (formed : WellFormed ctx.program s)
    (bound : s.draft.offered ≤ s.writes.length) (sorts : Sorts ctx s) : Upkept ctx (fun _ => False) (Excused ctx) (Step.endInstance le status failure s) := by
  obtain ⟨present, -, reach⟩ := formed.rooted
  have cleared := clearInside_cleared (le := le) formed present []
  have log : (Step.endInstance le status failure s).writes = s.writes ∧ (Step.endInstance le status failure s).draft.offered = s.draft.offered ∧
      (Step.endInstance le status failure s).openItems = (s.clearInside le State.root).openItems := by
    rw [Laws.Step.endInstance_eq]; unfold State.clearInside State.recordCancelled; exact ⟨rfl, rfl, rfl⟩
  refine ⟨by rw [log.1, log.2.1]; exact bound, fun item inside => ?_, by
    rw [Laws.Step.endInstance_eq]
    exact ((clear_shrinks (le := le) formed present []).sorts sorts).same rfl rfl rfl rfl⟩
  rw [log.2.2] at inside
  obtain ⟨old, outside | kept⟩ := (cleared.items item).mp inside
  · obtain ⟨entry, member, named⟩ := List.mem_map.mp (formed.owned.itemScopes item old)
    exact absurd (named ▸ reach entry member) outside
  · cases kept

/-! ## The unit of a queued signal -/

/-- What a queued firing ran: its item's, where it is still open, else nothing. `Laws.Step.Performed` names neither. -/
theorem fire_ran {hooks : Hooks} {key : ItemKey} {fired : Fired} {p : State} (ran : Step.dispatchSignal hooks ctx (.fire key fired) p = .ok t) :
    (∃ item, p.openItems[key]? = some item ∧ Step.fireItem hooks ctx item fired p = .ok t) ∨ p.openItems[key]? = none ∧ t = p := by
  obtain ⟨-, -, ran⟩ := Laws.Step.perform_ok (Laws.Step.dispatchSignal_eq ▸ ran)
  simp only [Step.signalWork] at ran
  split at ran
  · rename_i item found; exact .inl ⟨item, found, ran⟩
  · rename_i found; exact .inr ⟨found, (Except.ok.inj ran).symm⟩

/-- What the walk reads of a reached state between two units beside its conditions and its queues: each a fact of the reached
states of an admitted program that another invariant keeps (`EntersOnce`, `Unframed`, `HeldBegun`, `Absence`). -/
structure Standing (ctx : Ctx) (s : State) : Prop where
  /-- The owner of a scope occurrence an Event Sub-Process start stands in owns no other. -/
  owners : SoleOwners s
  begins : ∀ request, Signal.begin request ∈ allSignals s → ∀ element, BeginsElement s request element → ScopeAlone ctx s element request.scope
  taken : ∀ flow scope source, Token.flow flow scope source ∈ allQueuedTokens s → ∀ target, ctx.program.target? flow = some target → ScopeAlone ctx s target scope
  released : ∀ host ∈ s.occurrences, ScopeAlone ctx s host.element host.scope
  /-- An occurrence owns one uncalled scope occurrence at most, which the commit reads. -/
  once : ∀ a ∈ s.scopes, ∀ b ∈ s.scopes, ∀ o, a.occurrence = some o → b.occurrence = some o → a.calledInstance = none → b.calledInstance = none → a.id = b.id
  held : Laws.State.HeldBegun s
  uncancelled : ∀ raised origin, Signal.raise raised origin ∈ allSignals s → raised.isCancel = false
  uncompensated : ∀ scope activity trigger leave resume, Signal.compensate scope activity trigger leave resume ∉ allSignals s
  unready : ∀ scope trigger ordinal, Signal.compensationReady scope trigger ordinal ∉ allSignals s

/-- No work lies in a Call's frame, so the owner of the scope occurrence it lies in owns no other. -/
theorem soleAt_of (kept : Proofs.Concurrency.Sole.EntersOnce ctx.program s) {scope : ScopeOccurrenceId}
    (free : Proofs.Concurrency.Unframed.NoFrame s scope) : SoleAt s scope := by
  intro uncalled o owner entry owned
  obtain ⟨holder, at_, owns⟩ := Option.bind_eq_some_iff.mp owner
  obtain ⟨stands, named⟩ := scopeOf?_some at_
  obtain ⟨inside, ownsEntry⟩ := mem_ownedBy owned
  have none_ : holder.calledInstance = none := by
    rw [calledRoot_eq, at_] at uncalled
    cases called : holder.calledInstance <;> simp_all
  rw [← named]
  exact kept.lone holder stands entry inside o owns ownsEntry none_ (free.open_ holder stands named)

/-- **What a unit reads of the state it starts from, from the invariants that hold there**, where no batch runs. -/
theorem standing_of (formed : WellFormed ctx.program s) (nested : Laws.IL.ILNested ctx.program) (kept : Proofs.Concurrency.Sole.EntersOnce ctx.program s)
    (unframed : Proofs.Concurrency.Unframed.Unframed ctx.program s) (held : HeldBegun s) (excluded : Proofs.Concurrency.Schedules.Excluded s) (batch : s.batchSignals = []) :
    Standing ctx s where
  owners item inside site entry stands named uncalled o owns := Proofs.Concurrency.Sole.owner_sole formed kept nested inside site stands named uncalled owns
  begins request inside _ _ _ := soleAt_of kept (unframed.names _ (.begins (.inl inside) rfl))
  taken flow scope source inside _ _ _ := soleAt_of kept (unframed.names _ (.flow inside))
  released host member _ := soleAt_of kept (unframed.names _ (.occurrence member rfl))
  once := kept.once
  held := held
  uncancelled raised origin inside := by
    cases cancels : raised.isCancel with
    | false => rfl
    | true =>
      have carried : Sum.inr origin ∈ Laws.Step.triggersOf (allSignals s) := List.mem_filterMap.mpr ⟨_, inside, by simp [cancels]⟩
      rw [excluded.free.queued] at carried; cases carried
  uncompensated scope activity trigger leave resume inside := by
    have carried : Sum.inl trigger ∈ Laws.Step.triggersOf (allSignals s) := List.mem_filterMap.mpr ⟨_, inside, rfl⟩
    rw [excluded.free.queued] at carried; cases carried
  unready scope trigger ordinal inside := by
    simp only [allSignals, batch, List.append_nil] at inside
    obtain ⟨key, found⟩ := mem_values.mp inside
    exact excluded.unready key scope trigger ordinal found

/-- The hooks a signal's work runs beside a begin's and a completion's. -/
structure Signals (ctx : Ctx) (hooks : Hooks) (subscriptions : SubscriptionsHooks) (work : Feature.Work.WorkHooks)
    (propagation : Feature.Propagation.PropagationHooks) : Prop where
  trigger : hooks.trigger = trigger subscriptions
  flow : subscriptions.standBefore = Feature.Flow.standBefore
  activities : hooks.triggerActivity = Feature.Work.triggerActivity work Feature.Data.writeOutputs
  raise : hooks.raise = Feature.Propagation.raise propagation
  written : hooks.written = offerWrites
  remove : hooks.removeVariables = Feature.Data.removeVariables
  /-- No Signal carries variables. -/
  bare : ctx.program.options.signalPayload = .none

/-- A queued firing hands a start nothing: a Conditional's has no values, a Signal's no variables. -/
theorem Signals.valued {hooks : Hooks} {subscriptions : SubscriptionsHooks} {work : Feature.Work.WorkHooks}
    {propagation : Feature.Propagation.PropagationHooks} (signals : Signals ctx hooks subscriptions work propagation) {g : OpenItem} {fired : Fired} {p : State}
    (firing : (∃ write, fired = .condition write) ∨ ∃ firing, fired = .signal firing) : Valued subscriptions ctx g fired p := by
  intro _ _ subscription interrupting state values _ admitted _
  refine .inl ?_
  rcases firing with ⟨write, rfl⟩ | ⟨firing, rfl⟩ <;> unfold admitFiring at admitted <;> dsimp only at admitted
  · split at admitted <;> cases admitted; rfl
  · repeat' split at admitted
    all_goals first | cases admitted; done | skip
    unfold signalVariables at admitted
    rw [signals.bare] at admitted
    dsimp only at admitted
    split at admitted <;> cases admitted; rfl

/-- Popping a signal leaves every other one queued. -/
theorem popped_signals {unit : UnitKey} {next : Signal} (found : s.queuedSignals[unit]? = some next) :
    ∀ signal ∈ allSignals s, signal = next ∨ signal ∈ allSignals { s with queuedSignals := s.queuedSignals.erase unit } := by
  intro signal inside
  rcases List.mem_append.mp inside with keyed | batch
  · obtain ⟨key, at_⟩ := mem_values.mp keyed
    by_cases same : key = unit
    · subst same; rw [found] at at_; exact .inl (Option.some.inj at_).symm
    · refine .inr (List.mem_append_left _ (mem_values.mpr ⟨key, ?_⟩))
      rw [Std.ExtTreeMap.getElem?_erase, ite_eq_right fun equal => same (Std.LawfulEqCmp.eq_of_compare equal).symm]; exact at_
  · exact .inr (List.mem_append_right _ batch)

/-- **Popping a signal that is neither a firing nor a begin** leaves every condition accurate or excused. -/
theorem Settled.pops (settled : Settled ctx s) {unit : UnitKey} {next : Signal} (found : s.queuedSignals[unit]? = some next)
    (firing : ∀ key fired, next ≠ .fire key fired) (begins : ∀ request, next ≠ .begin request) :
    Settled ctx { s with queuedSignals := s.queuedSignals.erase unit } := fun item inside trigger condition => by
  have popped := popped_signals found
  rcases settled item inside trigger condition with accurate | ⟨key, write, may, queued, f, withdraw, stored, withdraws, struck⟩ | ⟨at_, root, other, queued, lies⟩
  · exact .inl (accurate.reads rfl rfl rfl rfl)
  · exact .inr (.inl ⟨key, write, may, (popped _ queued).resolve_left fun same => firing _ _ same.symm, f, withdraw, stored, withdraws, struck.congr rfl rfl rfl rfl rfl⟩)
  · exact .inr (.inr ⟨at_, by rw [calledRoot_same rfl]; exact root, other, (popped _ queued).resolve_left fun same => begins _ same.symm, lies⟩)

theorem reserve_untouched (s : State) (element : ElementId) (scope : ScopeOccurrenceId) : Untouched ctx s (s.reserve element scope).1 := by
  simp only [State.reserve, State.activate, State.issueOccurrence, State.issue]
  exact .of ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl s).items⟩,
    .issues rfl rfl (fun _ found => tabled_insert _ _ _ _ (tabled_insert _ _ _ _ found)) rfl⟩ rfl

/-- Everything the walk of the closure's units takes: the registered hooks, their contract over `base`, and what admission says. -/
structure Lane (ctx : Ctx) (base : Program → State → Prop) (pick : Laws.Step.Pick) (hooks : Hooks) (hookWrites : Laws.Step.PipelineWrites)
    (work : Feature.Work.WorkHooks) (subscriptions : SubscriptionsHooks) (propagation : Feature.Propagation.PropagationHooks)
    (settledAt : State → OccurrenceId → Prop) : Prop where
  implies : ∀ program state, base program state → WellFormed program state
  phases : Laws.Step.BodyPhases base pick
  pipes : Laws.Step.PipelinePhases base
  contract : Laws.Step.HookContract hooks hookWrites base
  pipeline : Pipeline hooks ctx
  begins : Begins ctx hooks work
  signals : Signals ctx hooks subscriptions work propagation
  admits : Admits ctx
  raises : Raises ctx propagation
  laws : Lawful ctx settledAt
  unheld : ∀ state, base ctx.program state → ∀ scope, state.slots.compensation.holder? scope = none

section Lane

variable {base : Program → State → Prop} {pick : Laws.Step.Pick} {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites}
  {work : Feature.Work.WorkHooks} {subscriptions : SubscriptionsHooks} {propagation : Feature.Propagation.PropagationHooks}
  {settledAt : State → OccurrenceId → Prop} (lane : Lane ctx base pick hooks hookWrites work subscriptions propagation settledAt)

include lane

theorem Lane.continues {occurrence : Occurrence} {leave : Leave} {writes : List (String × Value)} {u v : State} (based : base ctx.program u)
    (kept : Upkept ctx (fun _ => False) (Excused ctx) u) (stands : Laws.Step.ScopeStands u occurrence.scope)
    (leaves : Laws.Flow.LeavesFrom (base ctx.program) ctx.program u occurrence leave)
    (ran : Step.continueAfter hooks ctx occurrence leave writes u = .ok v) : Upkept ctx (fun _ => False) (Excused ctx) v :=
  continueAfter_upkept lane.pipeline lane.admits.edge (flow_carried lane.laws.flow) (lane.laws.instances lane.admits) (lane.implies _ _ based)
    (lane.unheld _ based) kept stands (leaves.mono fun _ held => lane.implies _ _ held) ran

/-- The unit of a queued completion, popped. -/
theorem Lane.completes {id : OccurrenceId} {leave : Leave} {outputs : Outputs} {rule : WriteRule} {unit : UnitKey} {p : State} (based : base ctx.program s)
    (is : p = { s with queuedSignals := s.queuedSignals.erase unit }) (poppedBase : base ctx.program p)
    (kept : Upkept ctx (fun _ => False) (Excused ctx) p) (head : Signal.complete id leave outputs rule ∈ allSignals s)
    (bare : ∀ item ∈ itemList p.openItems, item.id.occurrence = id → withdrawal ctx item = none)
    (ran : Step.complete hooks ctx id leave outputs rule [] p = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  have free := lane.phases.completeQueued _ _ _ _ _ _ based head
  refine complete_upkept lane.implies lane.phases lane.pipes lane.contract lane.pipeline lane.admits.edge lane.admits.plain kept poppedBase
    ?_ ?_ ?_ ?_ bare (.inl rfl) lane.continues ran
  · exact fun request queued => free.1 request (Laws.State.Queued.shrink (before := s) (after := p) (is ▸ allSignals_unqueue)
      (is ▸ fun _ inside => inside) queued)
  · subst is; exact free.2
  · subst is
    exact fun occurrence member named => ⟨s, based, fun _ _ kept => kept, fun _ kept => kept,
      .inl ⟨⟨occurrence, member, rfl, rfl, rfl, rfl⟩, fun selected same flow inside => .inr ⟨selected, _, _, inside, by rw [named, ← same]; exact head⟩⟩⟩
  · subst is; exact .inl ⟨s, based, ⟨_, _, _, head⟩, _, _, rfl⟩

/-- The unit of a queued occurrence, popped: a fresh one, on which nothing hangs. -/
theorem Lane.occurs {element : ElementId} {scope : ScopeOccurrenceId} {leave : Leave} {writes : List (String × Value)} {rule : WriteRule}
    {offers : List WriteEvent} {unit : UnitKey} {p : State} (based : base ctx.program s) (is : p = { s with queuedSignals := s.queuedSignals.erase unit })
    (poppedBase : base ctx.program p) (kept : Upkept ctx (fun _ => False) (Excused ctx) p) (drained : p.draft.offered = p.writes.length)
    (found : s.queuedSignals[unit]? = some (.occur element scope leave writes rule offers)) (stands : Laws.Step.ScopeStands p scope)
    (ran : Step.complete hooks ctx (p.reserve element scope).2.id leave (.values writes) rule offers (p.reserve element scope).1 = .ok t) :
    Upkept ctx (fun _ => False) (Excused ctx) t := by
  have facts := Proofs.State.stateFacts
  have head : Signal.occur element scope leave writes rule offers ∈ allSignals s := mem_allSignals_of found
  have taken : ∃ leave writes rule offers, Laws.State.Popped (base ctx.program) (.occur element scope leave writes rule offers) p :=
    ⟨_, _, _, _, s, unit, based, found, is⟩
  obtain ⟨reserved, free⟩ := lane.phases.reserve _ _ element scope poppedBase stands ⟨s, based, .inl ⟨_, _, _, _, _, head⟩⟩ taken
  obtain ⟨occurrences, elementIs, scopeIs, fresh, scopes, instances, flows⟩ := facts.reserve p element scope
  have formedP := lane.implies _ _ poppedBase
  have unissued := fresh (lane.phases.issuer _ _ poppedBase) stands.mem
  have untouched := reserve_untouched (ctx := ctx) p element scope
  have free_ : ∀ occurrence ∈ p.occurrences, occurrence.id ≠ (p.reserve element scope).2.id := fun occurrence old same =>
    unissued (same ▸ lane.phases.issued _ _ _ poppedBase old)
  refine complete_upkept lane.implies lane.phases lane.pipes lane.contract lane.pipeline lane.admits.edge lane.admits.plain
    (kept.requeued untouched.requeues untouched.items untouched.sorts) reserved free (fun occurrence member named staged => ?_) (fun occurrence member named => ?_)
    (.inr ⟨p, element, scope, poppedBase, stands, rfl, rfl, taken⟩) (fun item inside own => ?_) (.inr ⟨?_, fun item inside hangs => ?_⟩) lane.continues ran
  · rcases occurrences _ member with old | new
    · exact absurd named (free_ _ old)
    · obtain ⟨-, -, body, continues⟩ := staged
      rw [new, flows] at continues
      cases continues
  · rcases occurrences _ member with old | new
    · exact absurd named (free_ _ old)
    rw [new]
    refine ⟨s, based, fun _ _ kept => ?_, fun entry kept => ?_,
      .inr ⟨_, _, _, _, by rw [elementIs, scopeIs]; exact head, flows, fun selected same flow inside => .inr ⟨selected, same, inside⟩⟩⟩
    · rw [instances, is] at kept; exact kept
    · rw [scopes, is] at kept; exact kept
  · obtain ⟨occurrence, old, named, -⟩ := formedP.owned.itemOccurrences item (untouched.2 ▸ inside)
    exact absurd (named.trans own) (free_ _ old)
  · rw [untouched.1.writes, untouched.1.offered]
    exact List.drop_eq_nil_of_le (Nat.le_of_eq drained.symm)
  · obtain ⟨occurrence, old, named, -⟩ := formedP.owned.attachments item (untouched.2 ▸ inside) _ hangs
    exact free_ _ old named

/-- The unit of a queued raise, popped. -/
theorem Lane.raised {raised : Raised} {origin : Origin} {unit : UnitKey} {p r : State} {carried : Bool} (based : base ctx.program s)
    (is : p = { s with queuedSignals := s.queuedSignals.erase unit }) (poppedBase : base ctx.program p) (kept : Upkept ctx (fun _ => False) (Excused ctx) p)
    (drained : p.draft.offered = p.writes.length) (uncancelled : raised.isCancel = false) (bare : origin.offers = []) (found : s.queuedSignals[unit]? = some (.raise raised origin))
    (ran : hooks.raise ctx raised origin p = .ok (r, carried)) (wrote : t = r ∨ hooks.written ctx origin.offers r = .ok t) :
    Upkept ctx (fun _ => False) (Excused ctx) t := by
  obtain ⟨raisable, settledHost⟩ := lane.phases.raisable _ _ _ _ _ based found
  rw [← is] at raisable settledHost
  have after := lane.contract.raise _ _ _ _ _ _ poppedBase raisable settledHost ⟨s, unit, based, found, is⟩ ran
  rw [lane.signals.raise] at ran
  have formedP := lane.implies _ _ poppedBase
  have untouched := raise_untouched lane.raises lane.admits.named uncancelled
    ⟨fun id is => have settled := settledHost id is; endable_of formedP settled.1 settled.2.1,
      fun event id is => endable_of formedP ((raisable event).2.1 id is) fun o there same => (raisable event).2.2 o there (is.trans (congrArg some same.symm)),
      fun entry inside id is => endable_owner formedP inside is⟩ drained bare ran
  have keptR := kept.requeued untouched.requeues untouched.items untouched.sorts
  rcases wrote with rfl | wrote
  · exact keptR
  · rw [lane.signals.written] at wrote
    exact offerWrites_upkept lane.admits.edge keptR (lane.implies _ _ after) wrote

/-- **A queued signal's unit keeps every condition accurate, owed or excused**, whichever signal it is. -/
theorem Lane.signal {next : Signal} {unit : UnitKey} {p : State} (based : base ctx.program s) (settled : Settled ctx s) (still : s.draft.offered = s.writes.length) (sorted : Sorts ctx p)
    (fits : @Fits Waits.all ctx s next)
    (loaded : ∀ request, next = .begin request → request.writes = [] ∨ ((∀ signal ∈ allSignals t, signal ∈ allSignals p ∨ Shot signal) → Waits.carries))
    (standing : Standing ctx s)
    (issuer : s.issuing = unit) (picked : pick.TakesSignal s.queuedSignals unit next) (is : p = { s with queuedSignals := s.queuedSignals.erase unit })
    (ran : Step.dispatchSignal hooks ctx next p = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  have formed := lane.implies _ _ based
  have bound : s.draft.offered ≤ s.writes.length := Nat.le_of_eq still
  have poppedBase : base ctx.program p := is ▸ lane.phases.unqueue _ _ _ issuer based
  have formedP := lane.implies _ _ poppedBase
  have found := picked.queued
  have head : next ∈ allSignals s := mem_allSignals_of found
  have popped : ∀ signal ∈ allSignals s, signal = next ∨ signal ∈ allSignals p := is ▸ popped_signals found
  have fewer : ∀ signal ∈ allSignals p, signal ∈ allSignals s := is ▸ allSignals_unqueue
  have items : p.openItems = s.openItems := by rw [is]
  have scopes : p.scopeMap = s.scopeMap := by rw [is]
  have owners : p.owners = s.owners := by rw [is]
  have variables : p.variables = s.variables := by rw [is]
  have clock : p.logicalTimeMs = s.logicalTimeMs := by rw [is]
  have slots : p.slots = s.slots := by rw [is]
  have standingOccurrences : p.occurrences = s.occurrences := by rw [is]
  have log : Logged s p := by rw [is]; exact ⟨rfl, rfl⟩
  have drained : p.draft.offered = p.writes.length := by rw [log.1, log.2]; exact still
  have quietly : (∀ key fired, next ≠ .fire key fired) → (∀ request, next ≠ .begin request) → Upkept ctx (fun _ => False) (Excused ctx) p :=
    fun firing begins => (show Settled ctx p from is ▸ settled.pops found firing begins).upkept (Nat.le_of_eq drained) sorted
  have begins : ∀ request, next = .begin request → ¬ Terminates ctx request.element ∧ (∀ id, request.reserved = some id → ¬ Terminates ctx id.element) ∧
      ∀ id, request.inner = some id → ¬ Terminates ctx id.element := @Sorted.begins Waits.all _ _ fits.1
  have early : ∀ request, next = .begin request → request.offers = [] ∧ (request.writes = [] ∨ Unheld ctx request.element ∧ request.reserved = none) := fun request same =>
    ⟨(@Sorted.early Waits.all _ _ fits.1 request same).1, (@Sorted.early Waits.all _ _ fits.1 request same).2.imp_right (·.2)⟩
  have bare : ∀ raised origin, next = .raise raised origin → origin.offers = [] := @Sorted.bare Waits.all _ _ fits.1
  have offered : ∀ scope writes writer, next = .write scope writes writer → writer.offered = true ∧ writer.transients = [] := @Sorted.offered Waits.all _ _ fits.1
  have firing : ∀ key fired, next = .fire key fired → (∃ write, fired = .condition write) ∨ ∃ firing, fired = .signal firing := @Sorted.firing Waits.all _ _ fits.1
  cases Laws.Step.dispatchSignal_ok ran with
  | onRaise ran wrote =>
    exact lane.raised based is poppedBase (quietly (fun _ _ is => by cases is) (fun _ is => by cases is)) drained (standing.uncancelled _ _ head) (bare _ _ rfl) found ran wrote
  | onBegin begun =>
    have admitted := lane.phases.admittedSignal _ _ _ _ based found
    rw [← is] at admitted
    refine begin_upkept lane.implies lane.phases lane.contract lane.pipeline lane.begins lane.admits lane.laws poppedBase
      (settled.begins bound sorted log items scopes owners variables clock popped) (by rw [is]; exact standing.held) admitted
      (.inr ⟨s, based, .inl ⟨unit, picked, is⟩, Laws.Step.dispatchBegin_stands ran⟩) (fun element names inScope => (standing.begins _ head element (by unfold BeginsElement at names ⊢; rwa [standingOccurrences] at names) inScope).same scopes owners)
      (begins _ rfl).2.2
      (fun element names terminates => absurd terminates (by
        rcases names with rfl | ⟨reserved, there, named, rfl⟩
        · exact (begins _ rfl).1
        · rw [← formedP.owned.occurrenceElements reserved there]; exact (begins _ rfl).2.1 _ named))
      (fun element names unstarted => ⟨drained, (early _ rfl).1, (loaded _ rfl).elim .inl fun free => (early _ rfl).2.imp_right fun held =>
        ⟨(by
          rcases names with rfl | ⟨reserved, there, named, rfl⟩
          · exact held.1
          · rw [held.2] at named; cases named), free⟩⟩) begun
  | onComplete ran =>
    exact lane.completes based is poppedBase (quietly (fun _ _ is => by cases is) (fun _ is => by cases is)) head (items ▸ (fits.2 _ (.inl ⟨_, _, _, rfl⟩)).2) ran
  | onWrite stands ran =>
    rw [lane.pipeline.write] at ran
    exact writeOutputs_upkept lane.admits.plain (offered _ _ _ rfl) (fun _ => stands) formedP (quietly (fun _ _ is => by cases is) (fun _ is => by cases is)) ran
  | onRemove stands ran =>
    rw [lane.signals.remove] at ran
    exact removeVariables_upkept lane.admits.plain formedP (quietly (fun _ _ is => by cases is) (fun _ is => by cases is)) ran
  | onOccur stands ran => exact lane.occurs based is poppedBase (quietly (fun _ _ is => by cases is) (fun _ is => by cases is)) drained found stands ran
  | onCancel => exact cancel_upkept (quietly (fun _ _ is => by cases is) (fun _ is => by cases is)) formedP (items ▸ (fits.2 _ (.inr rfl)).2)
  | onFire fired =>
    have hosts := hosts_of formed standing.owners lane.admits.unbound
    rcases fire_ran ran with ⟨item, stored, fires⟩ | ⟨gone, same⟩
    · rw [items] at stored
      obtain rfl := formed.distinct.items _ _ stored
      exact fireItem_upkept lane.admits.plain lane.signals.trigger lane.signals.flow lane.signals.activities lane.admits.unbound formed hosts (settled.but _ _) bound
        (mem_itemList.mpr ⟨_, stored⟩) sorted (.inr ⟨(firing _ _ rfl).elim (fun ⟨write, is⟩ => ⟨write, .inl is⟩) fun is => ⟨none, .inr is⟩, ⟨scopes.symm, owners.symm, variables.symm, clock.symm, log.1.symm, log.2.symm, fewer,
          by rw [items]; exact (Rekinds.refl s).items⟩, items, formedP, popped⟩) (lane.signals.valued (firing _ _ rfl)) fires
    · subst same
      refine Settled.upkept (fun item inside trigger condition => ?_) (Nat.le_of_eq drained) sorted
      rcases settled item (items ▸ inside) trigger condition with accurate | ⟨key, write, may, queued, f, withdraw, stored, withdraws, struck⟩ | ⟨at_, root, other, queued, lies⟩
      · exact .inl (accurate.reads scopes variables owners clock)
      · refine .inr (.inl ⟨key, write, may, (popped _ queued).resolve_left fun is => ?_, f, withdraw, items ▸ stored, withdraws, struck.congr scopes owners rfl rfl rfl⟩)
        cases is; rw [items, stored] at gone; cases gone
      · exact .inr (.inr ⟨at_, by rw [calledRoot_same scopes]; exact root, other, (popped _ queued).resolve_left nofun, lies⟩)
  | onEndInstance => exact endInstance_upkept formedP (Nat.le_of_eq drained) sorted
  | onCompensate _ _ => exact absurd head (standing.uncompensated _ _ _ _ _)
  | onCompensationReady _ _ => exact absurd head (standing.unready _ _ _)
  | onRelease ran =>
    refine releaseHeld_upkept lane.implies lane.phases lane.contract lane.pipeline lane.begins lane.admits lane.laws poppedBase (quietly (fun _ _ is => by cases is) (fun _ is => by cases is))
      drained (fun held there => sorted.silent _ held there)
      (fun host member inScope => (standing.released host (standingOccurrences ▸ member) inScope).same scopes owners) ran

end Lane

/-! ## The end of a unit -/

/-- What the end of a unit reads of the hooks beside `Lane`: no listener of an Activity's cancellation or of a process runs, since admission
refuses them, and the hooks keep the transitions and the issuer a body started from. -/
structure Concludes (hooks : Hooks) (hookWrites : Laws.Step.PipelineWrites) (ctx : Ctx) : Prop where
  /-- A cancelled Call's called root is copied back into the draft's removed frames, although no listener wrote it. -/
  uncalled : ∀ occurrence s t, hooks.cancelled ctx occurrence s = .ok t → ∃ frames, t = { s with draft := { s.draft with frames } }
  unheard : ∀ event root s t, hooks.processListen ctx event root s = .ok t → t = s
  framing : Laws.Step.Framing hooks hookWrites WellFormed

theorem Settled.same (settled : Settled ctx s) (items : t.openItems = s.openItems) (scopes : t.scopeMap = s.scopeMap) (owners : t.owners = s.owners)
    (variables : t.variables = s.variables) (clock : t.logicalTimeMs = s.logicalTimeMs) (queued : ∀ signal ∈ allSignals s, signal ∈ allSignals t) :
    Settled ctx t := fun item inside trigger condition => by
  rcases settled item (items ▸ inside) trigger condition with accurate | ⟨key, write, may, waits, f, withdraw, stored, withdraws, struck⟩ | waits
  · exact .inl (accurate.reads scopes variables owners clock)
  · exact .inr (.inl ⟨key, write, may, queued _ waits, f, withdraw, items ▸ stored, withdraws, struck.congr scopes owners rfl rfl rfl⟩)
  · exact .inr (.inr (waits.congr rfl rfl (fun root => by rw [calledRoot_same scopes]; exact root) fun _ => queued _))

/-- A list no longer than one it holds part of holds all of it. -/
theorem fewer_all {α : Type} {after before : List α} (fewer : Laws.State.Fewer after before) (long : before.length ≤ after.length) :
    ∀ x ∈ before, x ∈ after := by
  obtain ⟨kept, perm, sub⟩ := fewer
  have same := sub.eq_of_length_le (by rw [← perm.length_eq]; exact long)
  exact fun x inside => perm.mem_iff.mpr (same ▸ inside)

/-- A conclusion's notices change at most the draft's removed frames where no listener runs. -/
theorem Concludes.notified {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (ends : Concludes hooks hookWrites ctx) {start folded : State}
    (framed : Laws.Step.Framed WellFormed start ctx.program s) (notified : Laws.Step.Notified hooks ctx s folded) :
    Laws.Step.Framed WellFormed start ctx.program folded ∧ ∃ frames, folded = { s with draft := { s.draft with frames } } :=
  Laws.Step.notified_keeps (P := fun t => Laws.Step.Framed WellFormed start ctx.program t ∧ ∃ frames, t = { s with draft := { s.draft with frames } })
    (fun _ _ _ held ran => ⟨(ends.framing.contract _).cancelled _ _ _ _ held.1 ran, by
      obtain ⟨_, rfl⟩ := held.2
      obtain ⟨frames, rfl⟩ := ends.uncalled _ _ _ ran
      exact ⟨frames, rfl⟩⟩)
    (fun _ _ _ held ran => by rw [ends.unheard _ _ _ _ ran]; exact held) ⟨framed, _, rfl⟩ notified

/-- What stands between two units: every condition accurate or excused, every write offered and no batch running. -/
structure Rests (ctx : Ctx) (s : State) : Prop where
  settled : Settled ctx s
  drained : s.draft.offered = s.writes.length
  sorts : Sorts ctx s
  batches : s.batchSignals = [] ∧ s.batchTokens = [] ∧ s.batchIntents = []

/-- **A unit's end leaves every condition accurate or excused**: it offers every write no stage offered, so what an item was owed it reads. -/
theorem Concludes.settles {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (ends : Concludes hooks hookWrites ctx)
    (written : hooks.written = offerWrites) (edge : ctx.program.options.conditionalRetrigger = .edge) {unit : UnitKey} {cause : Cause}
    {element : Option ElementId} {owner : ScopeOccurrenceId} {mid after : State}
    (framed : Laws.Step.Framed WellFormed { s with issuing := unit, issueNext := 0 } ctx.program mid) (formed : WellFormed ctx.program s)
    (unrun : s.transitions.contains unit = false) (unseeded : unit ≠ .ofRoot .seed)
    (kept : Upkept ctx (fun _ => False) (Excused ctx) mid) (ran : Step.conclude hooks ctx unit cause element owner mid = .ok after) : Rests ctx after := by
  obtain ⟨-, folded, wrote, grouped, notified, offers, rfl, -, -, signals, -⟩ :=
    Laws.Step.conclude_grows ends.framing framed formed.queues unrun unseeded ran
  obtain ⟨framed, frames, same⟩ := ends.notified framed notified
  replace kept : Upkept ctx (fun _ => False) (Excused ctx) folded :=
    same ▸ kept.same ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ inside => inside, (Rekinds.refl mid).items⟩, .same rfl rfl rfl rfl⟩ rfl
  obtain ⟨offered, offering, rfl⟩ := offers
  have fresh : folded.transitions.contains unit = false := by rw [framed.2.1.1]; exact unrun
  have formedJ := ends.framing.phases.journal _ folded unit (folded.draft.transition cause element owner) framed.1
    (Laws.State.getElem?_of_contains fresh) (Laws.State.transition_started ..) (Laws.State.transition_ended ..)
  rw [written] at offering
  have settled : Settled ctx offered ∧ offered.draft.offered = offered.writes.length ∧ Sorts ctx offered := by
    have moves : Rekinds { folded with transitions := folded.transitions.insert unit (folded.draft.transition cause element owner), offerRounds := folded.offerCounted unit, draft := {}, writes := [] } offered := by
      have ran := offering
      unfold offerWrites at ran
      obtain ⟨⟨_, _⟩, beside, ran⟩ := Laws.ok_bind ran
      cases ran
      exact (offerBeside_settles edge (skip := fun _ => false) (fun _ _ => rfl) _ formedJ beside).2.1
    have sortsJ : Sorts ctx { folded with transitions := folded.transitions.insert unit (folded.draft.transition cause element owner), offerRounds := folded.offerCounted unit, draft := {}, writes := [] } :=
      kept.sorts.same rfl rfl rfl rfl
    refine ⟨(written_settles (journalled := { folded with transitions := folded.transitions.insert unit (folded.draft.transition cause element owner), offerRounds := folded.offerCounted unit, draft := {}, writes := [] })
      edge kept ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩ rfl formedJ offering (fun item kind doom => Excused.moved moves.toRequeues
      (doom.imp (fun ⟨key, write, may, waits, f, withdraw, stored, withdraws, struck⟩ => ⟨key, write, may, waits, f, withdraw, stored, withdraws, struck.congr rfl rfl rfl rfl rfl⟩)
        fun waits => waits.congr rfl rfl (fun root => by rw [calledRoot_same rfl]; exact root) fun _ => id) kind)).2, by rw [moves.offered, moves.writes]; rfl,
      sortsJ.rekinds moves⟩
  have queued : Settled ctx (Step.queueReleases ctx folded.writes offered) := by
    rw [Laws.Step.queueReleases_eq]
    exact settled.1.same rfl rfl rfl rfl rfl fun signal inside => by
      rw [allSignals_append]; exact List.mem_append_left _ inside
  have sorted : Sorts ctx ((Step.queueReleases ctx folded.writes offered).queueBatch unit grouped) := by
    have among : ∀ {α : Type} {after before : List α}, Laws.State.Fewer after before → ∀ x ∈ after, x ∈ before := fun ⟨_, perm, sub⟩ x inside => sub.subset (perm.mem_iff.mp inside)
    refine Shrinks.sorts (s := Step.queueReleases ctx folded.writes offered) ⟨among (Laws.State.allSignals_queueBatch _ unit grouped), among (Laws.State.allQueuedTokens_queueBatch _ unit grouped),
      by rw [Laws.State.queueBatch_grouped_eq], by rw [Laws.State.queueBatch_grouped_eq]; exact fun _ inside => inside,
      by rw [Laws.State.queueBatch_grouped_eq]; exact .of rfl, by rw [Laws.State.queueBatch_grouped_eq]⟩ ?_
    exact Laws.Step.queueReleases_induction (Sorts ctx) (fun _ _ held => held.signal (.plain trivial)) ctx folded.writes offered settled.2.2
  have empty := (Laws.State.queueBatch_unbatched (Step.queueReleases ctx folded.writes offered) unit grouped).1
  have long : (allSignals (Step.queueReleases ctx folded.writes offered)).length ≤ (allSignals ((Step.queueReleases ctx folded.writes offered).queueBatch unit grouped)).length := by
    rw [allSignals, allSignals, List.length_append, List.length_append, empty, List.length_nil, List.length_map, List.length_map,
      Std.ExtTreeMap.length_toList, Std.ExtTreeMap.length_toList]
    exact Nat.le_of_eq signals.symm
  have all := fewer_all (Laws.State.allSignals_queueBatch _ unit grouped) long
  refine ⟨(queued.same (t := (Step.queueReleases ctx folded.writes offered).queueBatch unit grouped) ?_ ?_ ?_ ?_ ?_ all).same rfl rfl rfl rfl rfl fun _ inside => inside,
    ?_, sorted.same rfl rfl rfl rfl, Laws.State.queueBatch_unbatched (Step.queueReleases ctx folded.writes offered) unit grouped⟩
  case refine_6 =>
    show ((Step.queueReleases ctx folded.writes offered).queueBatch unit grouped).draft.offered = ((Step.queueReleases ctx folded.writes offered).queueBatch unit grouped).writes.length
    rw [Laws.State.queueBatch_grouped_eq, Laws.Step.queueReleases_eq]
    exact settled.2.1
  all_goals rw [Laws.State.queueBatch_grouped_eq]

section Unit

variable {base : Program → State → Prop} {pick : Laws.Step.Pick} {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites}
  {work : Feature.Work.WorkHooks} {subscriptions : SubscriptionsHooks} {propagation : Feature.Propagation.PropagationHooks}
  {settledAt : State → OccurrenceId → Prop} (lane : Lane ctx base pick hooks hookWrites work subscriptions propagation settledAt)

include lane

/-- **The sole completion a unit queued, run within it** (`Step.absorb`). -/
theorem Lane.absorbs {before : Nat} {u v : State} (based : base ctx.program u) (kept : Upkept ctx (fun _ => False) (Excused ctx) u)
    (ran : Step.absorb hooks ctx before u = .ok v) : Upkept ctx (fun _ => False) (Excused ctx) v := by
  rcases Laws.Step.absorb_ok ran with rfl | ⟨id, leave, writes, rule, sole, completed⟩
  · exact kept
  have head : Signal.complete id leave writes rule ∈ allSignals u :=
    List.mem_append_right _ (List.mem_of_mem_drop (i := before) (sole ▸ List.mem_singleton_self _))
  have fewer := Laws.State.allSignals_batch (s := u) (List.take_sublist before u.batchSignals)
  have still : ∀ signal ∈ allSignals u, signal = .complete id leave writes rule ∨ signal ∈ allSignals { u with batchSignals := u.batchSignals.take before } := by
    intro signal inside
    rcases List.mem_append.mp inside with keyed | batch
    · exact .inr (List.mem_append_left _ keyed)
    · rw [← List.take_append_drop before u.batchSignals, sole] at batch
      rcases List.mem_append.mp batch with early | late
      · exact .inr (List.mem_append_right _ early)
      · exact .inl (List.mem_singleton.mp late)
  have dropped : Upkept ctx (fun _ => False) (Excused ctx) { u with batchSignals := u.batchSignals.take before } := by
    refine ⟨kept.1, fun item inside trigger condition => ?_, kept.sorts.taken fewer (fun _ inside => inside) rfl fun _ inside => inside⟩
    rcases kept.2 item inside trigger condition with accurate | ⟨write, waits, to⟩ | awaited | ⟨key, write, may, queued, f, withdraw, stored, withdraws, struck⟩ | ⟨at_, root, other, queued, lies⟩
    · exact .inl (accurate.reads rfl rfl rfl rfl)
    · exact .inr (.inl ⟨write, waits, to.1, (offer_congr (s := u) (t := { u with batchSignals := u.batchSignals.take before }) rfl rfl write item).trans to.2⟩)
    · cases awaited
    · exact .inr (.inr (.inr (.inl ⟨key, write, may, (still _ queued).resolve_left nofun, f, withdraw, stored, withdraws, struck.congr rfl rfl rfl rfl rfl⟩)))
    · exact .inr (.inr (.inr (.inr ⟨at_, by rw [calledRoot_same rfl]; exact root, other, (still _ queued).resolve_left nofun, lies⟩)))
  have free := lane.phases.completeQueued _ _ _ _ _ _ based head
  refine complete_upkept lane.implies lane.phases lane.pipes lane.contract lane.pipeline lane.admits.edge lane.admits.plain dropped
    (lane.phases.dequeue _ _ _ based (Laws.Step.unqueues_take sole)) ?_ free.2 ?_ (.inl ⟨u, based, ⟨_, _, _, head⟩, _, _, rfl⟩) ((kept.sorts.signals _ head).2 _ (.inl ⟨_, _, _, rfl⟩)).2
    (.inl rfl) lane.continues completed
  · exact fun request queued => free.1 request (Laws.State.Queued.shrink (before := u) (after := { u with batchSignals := u.batchSignals.take before }) fewer
      (fun _ inside => inside) queued)
  · exact fun occurrence member named => ⟨u, based, fun _ _ kept => kept, fun _ kept => kept,
      .inl ⟨⟨occurrence, member, rfl, rfl, rfl, rfl⟩, fun selected same flow inside => .inr ⟨selected, _, _, inside, by rw [named, ← same]; exact head⟩⟩⟩

/-- **One micro-step, whatever its body**: where the body keeps `base`, the conditions and the frame of a state `b`
with the same journal (`b` still queues what the unit took), its end leaves every condition accurate or
excused. -/
theorem Lane.unit (ends : Concludes hooks hookWrites ctx)
    {unit : UnitKey} {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId} {body : State → Outcome} {after : State}
    {b : State} (formed : WellFormed ctx.program b) (journal : b.transitions = s.transitions)
    (byBody : ∀ next, body { s with issuing := unit, issueNext := 0 } = .ok next → base ctx.program next ∧
      Laws.Step.Framed WellFormed { b with issuing := unit, issueNext := 0 } ctx.program next ∧ Upkept ctx (fun _ => False) (Excused ctx) next)
    (ran : Step.microStep hooks ctx unit cause element owner body s = .ok after) : Rests ctx after := by
  obtain ⟨unrun, unseeded, next, mid, ran, absorbed, concluded⟩ := Laws.Step.microStep_ok ran
  obtain ⟨based, framed, kept⟩ := byBody _ ran
  exact ends.settles lane.signals.written lane.admits.edge
    (Laws.Step.absorb_keeps (ends.framing.body _) (ends.framing.pipeline _) framed absorbed) formed (journal ▸ unrun) unseeded
    (lane.absorbs based kept absorbed) concluded

end Unit

/-! ## The units that are no signal -/

/-- What the units that are no signal read beside `Lane`: the hooks of an idle scope occurrence, that no flow and no called process has a
listener, and that no flow targets a start Event (`Kernel.Admission.Flow`). -/
structure Idles (ctx : Ctx) (hooks : Hooks) (work : Feature.Work.WorkHooks) : Prop where
  scope : hooks.completeScope = Feature.Scopes.completeScope
  call : hooks.completeCall = Feature.Work.completeCall work Feature.Data.writeOutputs
  body : hooks.completeBody = Feature.MultiInstance.completeBody
  unlistened : ∀ process ∈ ctx.program.processes, ∀ event root s t, work.calledListen ctx process event root s = .ok t → t = s
  untaken : ∀ flow scope source s taken listened, hooks.take ctx flow scope source s = .ok (taken, listened) → taken = s ∧ listened = .silent

/-- An Activity's own completion writes owe every condition that reads them. -/
theorem completionLocals_upkept (plain : NamesDecide ctx) {inLoop : Bool} {place : Feature.Work.LocalPlace} {source : WriteSource}
    {scope : ScopeOccurrenceId} {locals : List (String × Value)} (formed : WellFormed ctx.program s) (kept : Upkept ctx (fun _ => False) (Excused ctx) s)
    (ran : Feature.Work.completionLocals Feature.Data.writeOutputs ctx inLoop place source scope locals s = .ok t) :
    Upkept ctx (fun _ => False) (Excused ctx) t := by
  unfold Feature.Work.completionLocals at ran
  split at ran
  · unfold Feature.Work.localWrites at ran
    simp only [bind, Except.bind] at ran
    repeat' split at ran
    all_goals first
      | (cases ran; done)
      | (cases ran; exact kept)
      | (cases ran; exact kept.signal (.write ⟨rfl, rfl⟩))
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals first
    | (cases ran; done)
    | (cases ran; exact kept)
    | exact writeOutputs_upkept plain ⟨rfl, rfl⟩ (fun _ => Laws.State.mem_of_stands ‹_›) formed kept ran

/-- What may end may still end behind an Activity's own completion writes. -/
theorem completionLocals_ends {inLoop : Bool} {place : Feature.Work.LocalPlace} {source : WriteSource}
    {scope : ScopeOccurrenceId} {locals : List (String × Value)} {id : OccurrenceId} (may : Endable ctx s id)
    (ran : Feature.Work.completionLocals Feature.Data.writeOutputs ctx inLoop place source scope locals s = .ok t) : Endable ctx t id := by
  unfold Feature.Work.completionLocals at ran
  split at ran
  · unfold Feature.Work.localWrites at ran
    simp only [bind, Except.bind] at ran
    repeat' split at ran
    all_goals first
      | (cases ran; done)
      | (cases ran; exact may)
      | (cases ran; exact may.signal _)
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals first
    | (cases ran; done)
    | (cases ran; exact may)
    | exact (writeOutputs_shrinks ran).ends may

section Unit

variable {base : Program → State → Prop} {pick : Laws.Step.Pick} {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites}
  {work : Feature.Work.WorkHooks} {subscriptions : SubscriptionsHooks} {propagation : Feature.Propagation.PropagationHooks}
  {settledAt : State → OccurrenceId → Prop} (lane : Lane ctx base pick hooks hookWrites work subscriptions propagation settledAt)
  (idles : Idles ctx hooks work)

include lane idles

/-- **An idle scope occurrence's unit**: a Scope's end, a Call's return or a loop body's end. -/
theorem Lane.idle {scope : ScopeOccurrence} (based : base ctx.program s) (kept : Upkept ctx (fun _ => False) (Excused ctx) s)
    (member : scope ∈ s.scopes) (ran : Step.completeIdleScope hooks ctx scope s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  have formed := lane.implies _ _ based
  obtain ⟨_, occurrence, link, found, completed⟩ := Laws.Step.completeIdleScope_ok ran
  obtain ⟨owned, named⟩ := Proofs.State.stateFacts.found _ _ _ found
  rw [← named] at link
  have may : Endable ctx s occurrence.id := endable_owner formed member link
  rcases completed with ⟨_, _, ran⟩ | ⟨_, _, ran⟩ | ⟨_, _, _, ran⟩
  · have after := lane.implies _ _ (lane.contract.completeScope _ _ _ _ _ _ _ based member owned link ran)
    rw [idles.scope] at ran
    exact (completeScope_carried ⟨formed, kept⟩ may after ran).2
  · rw [idles.call] at ran
    unfold Feature.Work.completeCall at ran
    split at ran
    · unfold Feature.Work.Call.returnFromCall at ran
      obtain ⟨process, called, listening⟩ := Laws.ok_bind ran
      obtain ⟨heard, listened, copying⟩ := Laws.ok_bind listening
      rw [idles.unlistened _ (Laws.Work.calledProcess_mem called) _ _ _ _ listened] at copying
      obtain ⟨_, -, writing⟩ := Laws.ok_bind copying
      split at writing
      case h_2 => cases writing
      obtain ⟨first, made, localizing⟩ := Laws.ok_bind writing
      obtain ⟨passed, wrote, completing⟩ := Laws.ok_bind localizing
      cases completing
      have firstKept : WellFormed ctx.program first ∧ Upkept ctx (fun _ => False) (Excused ctx) first ∧ Endable ctx first occurrence.id := by
        split at made
        · cases made; exact ⟨formed, kept, may⟩
        · split at made
          · exact ⟨(Laws.Data.writeOutputs_keeps (Proofs.Step.dataOps Proofs.State.operations Proofs.State.stateFacts ctx.program) formed (fun same => by cases same) made).1,
              writeOutputs_upkept lane.admits.plain ⟨rfl, rfl⟩ (fun same => by cases same) formed kept made,
              (writeOutputs_shrinks made).ends may⟩
          · cases made; exact ⟨lane.laws.work.write _ _ _ _ formed, kept.signal (.write ⟨rfl, rfl⟩), may.signal _⟩
      exact (completionLocals_upkept lane.admits.plain firstKept.1 firstKept.2.1 wrote).signal (.complete (completionLocals_ends firstKept.2.2 wrote))
    all_goals cases ran
  · rw [idles.body] at ran
    exact (Proofs.MultiInstance.completeBody_keeps (lane.laws.instances lane.admits) ⟨formed, kept⟩ ran).2

omit idles in
/-- **An offered join's unit.** -/
theorem Lane.offers {waiting : Parked} {slot : List Parked} {gateway : ElementId} {scope : ScopeOccurrenceId} {named : OccurrenceId} {unit : UnitKey}
    (listed : ∀ w ∈ slot, w ∈ s.slots.parked) (based : base ctx.program { s with issuing := unit, issueNext := 0 })
    (kept : Upkept ctx (fun _ => False) (Excused ctx) { s with issuing := unit, issueNext := 0 })
    (ran : Step.offerParked hooks ctx s waiting slot = .ok (some (gateway, scope, named, t)))
    (keyed : UnitKey.offerUnit? named (Step.offerRound s named) = some unit) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  obtain ⟨_, occurrence, _, _, ⟨waiting, parked, named, element, targeted, isGateway⟩, found, rfl, offerUnit, keyedOffer, offering⟩ :=
    Laws.Step.offerParked_ok listed ran
  obtain rfl : offerUnit = unit := Option.some.inj (keyedOffer.symm.trans keyed)
  obtain ⟨member, same⟩ := Proofs.State.stateFacts.found _ _ _ found
  rw [lane.begins.arriveGateway] at offering
  exact (Laws.Flow.arriveGateway_keeps (join_carried lane.laws.join lane.laws.ends) ⟨lane.implies _ _ based, kept⟩ member
    (lane.phases.parkedBegun _ _ _ _ based parked member (same.trans named.symm))
    ⟨element, isGateway, .inr ⟨waiting, parked, named.trans same.symm, targeted⟩⟩ offering).2

/-- **A flow token's unit**: its target's job, or its target's begin. A token moves only where no signal is queued. -/
theorem Lane.arrives {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} (based : base ctx.program s)
    (settled : Settled ctx s) (still : s.draft.offered = s.writes.length) (sorts : Sorts ctx s)
    (sole : ∀ target, ctx.program.target? flow = some target → ScopeAlone ctx s target scope) (held : Laws.State.HeldBegun s) (quiet : allSignals s = [])
    (present : Laws.Step.TakenFlow (base ctx.program) ctx.program flow scope source s) (ran : Step.arrive hooks ctx flow scope source s = .ok t) :
    Upkept ctx (fun _ => False) (Excused ctx) t := by
  have bound : s.draft.offered ≤ s.writes.length := Nat.le_of_eq still
  obtain ⟨target, ends, taken, goes, ⟨stands, took⟩, rest⟩ := Laws.Step.arrive_ok ran
  obtain ⟨rfl, rfl⟩ : taken = s ∧ goes = true := by
    rcases took with ⟨raised, -⟩ | ⟨silent, went⟩ | ⟨heard, _, _, listening, -⟩
    · cases (idles.untaken _ _ _ _ _ _ raised).2
    · exact ⟨(idles.untaken _ _ _ _ _ _ silent).1, went⟩
    · cases (idles.untaken _ _ _ _ _ _ listening).2
  rcases rest with ⟨off, -⟩ | ⟨-, ⟨marked, stands, opened⟩ | ⟨_, begun⟩⟩
  · cases off
  · rw [lane.begins.standBefore] at opened
    exact (standBefore_carried lane.laws.flow ⟨lane.implies _ _ based, settled.upkept bound sorts⟩ stands
      (fun _ same => by cases same; exact ends) (lane.admits.unmarked _ marked) opened).2
  · exact begin_upkept lane.implies lane.phases lane.contract lane.pipeline lane.begins lane.admits lane.laws based
      ⟨bound, fun item inside trigger condition => (settled item inside trigger condition).imp_right .inr, sorts⟩ held Laws.Step.admitted_fresh
      (.inl ⟨rfl, rfl, .inl ⟨flow, source, ⟨ends, rfl⟩, present⟩⟩)
      (fun element names => by
        rcases names with rfl | ⟨_, _, reserved, _⟩
        · exact sole _ ends
        · cases reserved) nofun (fun _ _ _ => quiet) (fun _ _ _ => ⟨still, rfl, .inl rfl⟩) begun

end Unit

theorem Standing.enters (standing : Standing ctx s) (unit : UnitKey) (next : Nat) : Standing ctx { s with issuing := unit, issueNext := next } where
  owners := standing.owners
  begins := standing.begins
  taken := standing.taken
  released := standing.released
  once := standing.once
  held := standing.held
  uncancelled := standing.uncancelled
  uncompensated := standing.uncompensated
  unready := standing.unready

section Step

variable {base : Program → State → Prop} {pick : Laws.Step.Pick} {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites}
  {work : Feature.Work.WorkHooks} {subscriptions : SubscriptionsHooks} {propagation : Feature.Propagation.PropagationHooks}
  {settledAt : State → OccurrenceId → Prop} (lane : Lane ctx base pick hooks hookWrites work subscriptions propagation settledAt)
  (idles : Idles ctx hooks work) (ends : Concludes hooks hookWrites ctx) (pipeline : Laws.Step.PipelineKeeps hooks base)

include lane idles ends pipeline

/-- **One step of the closure, whichever unit it runs, takes a settled state to a settled one.** `standing` are the facts of
reached states the README lists. -/
theorem Lane.step (closing : Laws.Step.ClosurePhases base)
    {unit : UnitKey} {after : State} (based : base ctx.program s) (between : Laws.Step.Between s) (rests : Rests ctx s) (standing : Standing ctx s)
    (ready : Waits.loads → Waits.carries)
    (step : Laws.Step.FireStep pick hooks ctx unit s after) : Rests ctx after := by
  obtain ⟨settled, drained, sorts, batches⟩ := rests
  have formed := lane.implies _ _ based
  have facts := Proofs.State.stateFacts
  have enters : s.transitions.contains unit = false → unit ≠ .ofRoot .seed → base ctx.program { s with issuing := unit, issueNext := 0 } ∧
      Laws.Step.Framed WellFormed { s with issuing := unit, issueNext := 0 } ctx.program { s with issuing := unit, issueNext := 0 } := fun unrun unseeded =>
    ⟨closing.enterUnit _ _ _ based unrun unseeded between, ends.framing.phases.enterUnit _ _ _ formed unrun unseeded between, ⟨rfl, rfl⟩,
      .refl _, .refl _, .refl _⟩
  have settledE : Settled ctx { s with issuing := unit, issueNext := 0 } := settled.same rfl rfl rfl rfl rfl fun _ inside => inside
  have sortsE : Sorts ctx { s with issuing := unit, issueNext := 0 } := sorts.same rfl rfl rfl rfl
  have standingE := standing.enters unit 0
  have bound : s.draft.offered ≤ s.writes.length := Nat.le_of_eq drained
  have kept : Upkept ctx (fun _ => False) (Excused ctx) { s with issuing := unit, issueNext := 0 } := settledE.upkept bound sortsE
  cases step with
  | signal picked ran =>
    have opened := Laws.Step.microStep_ok ran
    obtain ⟨holds, framed⟩ := enters opened.1 opened.2.1
    exact lane.unit (s := { s with queuedSignals := s.queuedSignals.erase unit }) ends formed rfl (fun _ dispatched =>
      ⟨Laws.Step.signal_keeps lane.contract lane.phases facts pipeline holds rfl picked dispatched,
        Laws.Step.signal_keeps (pick := .free) (ends.framing.contract _) (ends.framing.body _) facts (ends.framing.pipeline _) framed rfl picked.queued dispatched,
        lane.signal holds settledE drained (sortsE.taken (allSignals_unqueue (s := { s with issuing := unit, issueNext := 0 })) (fun _ inside => inside) rfl (fun _ inside => inside) (.of rfl) rfl)
          (Fits.mode (two := Waits.all) (fun _ => trivial) (sortsE.signals _ (mem_allSignals_of picked.queued)))
          (fun request same => ((sortsE.signals _ (mem_allSignals_of picked.queued)).1.early request same).2.imp_right fun loaded _ => ready loaded.1)
          standingE rfl picked rfl dispatched⟩) ran
  | token quiet picked ran =>
    rename_i token
    have taken : Laws.Step.TokenTaken pick ctx.program { s with issuing := unit, issueNext := 0 } token
        { (s.takeToken unit) with issuing := unit, issueNext := 0 } :=
      ⟨quiet, unit, picked, by rw [Laws.State.takeToken_eq, Laws.State.takeToken_eq] <;> simp only [Laws.State.reachReported_def]⟩
    cases token with
    | deferred scope action =>
      obtain ⟨_, _, ran⟩ := (Laws.Step.microStep_ok (Laws.Step.moveToken_deferred ran)).2.2
      exact absurd ran.1 Laws.Step.runDeferred_refused
    | begin request => exact absurd rfl (sorts.undeferred _ (List.mem_append_left _ (mem_values.mpr ⟨_, picked.queued⟩)) request)
    | flow flow scope source =>
      have moved := Laws.Step.moveToken_flow ran
      have transitions : s.transitions = (s.takeToken unit).transitions := by rw [Laws.State.takeToken_eq]
      obtain ⟨holds, framed⟩ := enters (transitions ▸ (Laws.Step.microStep_ok moved).1) (Laws.Step.microStep_ok moved).2.1
      have none_ : allSignals s = [] := by simp only [allSignals, Laws.Step.firstBreadth_eq_none.mp quiet, batches.1, List.map_nil, List.append_nil]
      obtain ⟨p, is⟩ : ∃ p, p = { (s.takeToken unit) with issuing := unit, issueNext := 0 } := ⟨_, rfl⟩
      have popped : ∀ {inv : State → Prop}, inv (State.takeToken { s with issuing := unit, issueNext := 0 } unit) → inv p := fun held => by
        rw [is]; exact Laws.State.takeToken_issuing s unit unit 0 ▸ held
      obtain ⟨items, scopes, owners, variables, clock, writes, offered, empty⟩ : p.openItems = s.openItems ∧ p.scopeMap = s.scopeMap ∧ p.owners = s.owners ∧
          p.variables = s.variables ∧ p.logicalTimeMs = s.logicalTimeMs ∧ p.writes = s.writes ∧ p.draft.offered = s.draft.offered ∧ allSignals p = allSignals s := by
        rw [is, Laws.State.takeToken_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have issued : p.issued = s.issued := by rw [is, Laws.State.takeToken_eq]
      have tokens : ∀ token ∈ allQueuedTokens p, token ∈ allQueuedTokens s := fun token inside => by
        rw [is, Laws.State.takeToken_eq] at inside
        rcases List.mem_append.mp inside with keyed | batch
        · obtain ⟨key, at_⟩ := mem_values.mp keyed
          rw [Std.ExtTreeMap.getElem?_erase] at at_
          split at at_
          · cases at_
          · exact List.mem_append_left _ (mem_values.mpr ⟨key, at_⟩)
        · exact List.mem_append_right _ batch
      rw [← is] at taken
      refine lane.unit ends formed transitions (fun _ arrived => ?_) moved
      rw [← is] at arrived
      have holdsP : base ctx.program p := popped (inv := base ctx.program) (lane.phases.untoken _ _ _ rfl holds)
      have framedP := popped (inv := Laws.Step.Framed WellFormed { s with issuing := unit, issueNext := 0 } ctx.program) ((ends.framing.body _).untoken _ _ _ rfl framed)
      have present : Laws.Step.TakenFlow (base ctx.program) ctx.program flow scope source p := ⟨_, _, holds, taken.free, rfl, rfl⟩
      exact ⟨Laws.Step.arrive_keeps lane.contract lane.phases facts holdsP present arrived,
        Laws.Step.arrive_keeps (ends.framing.contract _) (ends.framing.body _) facts framedP ⟨_, _, framed, taken.free, rfl, rfl⟩ arrived,
        lane.arrives idles holdsP (settled.same items scopes owners variables clock (by rw [empty]; exact fun _ inside => inside))
          (by rw [writes, offered]; exact drained)
          (sorts.taken (by rw [empty]; exact fun _ inside => inside) tokens issued (by rw [items]; exact fun _ inside => inside)
            (by rw [is, Laws.State.takeToken_eq]; exact .of rfl) (by rw [is, Laws.State.takeToken_eq])) (fun target ends inScope => (standing.taken _ _ _ (List.mem_append_left _ (mem_values.mpr ⟨_, picked.queued⟩)) target ends inScope).same scopes owners)
          (by rw [is, Laws.State.takeToken_eq]; exact standing.held) (empty.trans none_) present arrived⟩
  | idle member _ ran =>
    have opened := Laws.Step.microStep_ok ran
    obtain ⟨holds, framed⟩ := enters opened.1 opened.2.1
    exact lane.unit ends formed rfl (fun _ completed =>
      ⟨Laws.Step.completeIdleScope_keeps lane.contract facts holds member completed,
        Laws.Step.completeIdleScope_keeps (ends.framing.contract _) facts framed member completed, lane.idle idles holds kept member completed⟩) ran
  | offer listed offered keyed ran =>
    have opened := Laws.Step.microStep_ok ran
    obtain ⟨holds, framed⟩ := enters opened.1 opened.2.1
    exact lane.unit ends formed rfl (fun _ made => by
      simp only [Except.ok.injEq] at made
      subst made
      exact ⟨Laws.Step.offer_keeps lane.contract lane.phases facts listed holds offered keyed,
        Laws.Step.offer_keeps (ends.framing.contract _) (ends.framing.body _) facts listed framed offered keyed,
        lane.offers listed holds kept offered keyed⟩) ran
  | finish ran =>
    have opened := Laws.Step.microStep_ok ran
    obtain ⟨holds, framed⟩ := enters opened.1 opened.2.1
    exact lane.unit ends formed rfl (fun _ ended => by
      simp only [Except.ok.injEq] at ended
      subst ended
      exact ⟨lane.phases.endInstance _ _ _ _ _ holds (by simp [Laws.State.completed_ne_failed]),
        (ends.framing.body _).endInstance _ _ _ _ _ framed (by simp [Laws.State.completed_ne_failed]), endInstance_upkept (lane.implies _ _ holds) bound sortsE⟩) ran

end Step

/-! ## The inputs -/

/-- What the input transitions read: their hooks, and what the admission of `orderInvariant` says of the profile
(`Kernel.Admission.Profile.orderClasses`) and of the work an effect result completes (`Kernel.Admission.Work`). -/
structure Inputs (ctx : Ctx) (hooks : Hooks) : Prop where
  user : hooks.completeUserTask = Feature.Work.completeUserTask Feature.Data.writeOutputs
  update : hooks.updateUserTask = Feature.Work.updateUserTask
  effect : hooks.effectResult = Feature.Work.effectResult Feature.Data.applyOpsAt Feature.Data.writeOutputs
  retry : hooks.retryIncident = Feature.Work.retryIncident
  retries : hooks.setJobRetries = Feature.Subscriptions.setJobRetries
  cancel : hooks.cancelIncidentProcess = Feature.Work.cancelIncidentProcess
  localValues : ctx.program.options.localValues = .outputSet
  submission : ctx.program.options.submission = .outputSet
  failure : ctx.program.options.technicalFailure = .hostFailure
  unmapped : ctx.program.options.errorPathOutputs = .none
  /-- No Script Task is admitted (`work.script`). -/
  unscripted : ∀ id header payload, (ctx.program.element? id).bind (·.activity?) = some (header, payload) →
    payload.work.reader?.any Sum.isLeft = false
  /-- No error definition of an external task has an expression (`work.service.externalErrorDefinition.expression`). -/
  undefined : ∀ id header payload, (ctx.program.element? id).bind (·.activity?) = some (header, payload) →
    ∀ declared, payload.work.service?.bind (·.declared) = some declared → ∀ definition ∈ declared.errorDefinitions, definition.expression = none
  /-- An admitted condition is a Simple Boolean, which reads variables alone (`event.condition.foreign`). -/
  delivered : hooks.delivered = Feature.Subscriptions.delivered
  /-- A Message delivers no variables but its payload's (`DeliveryVariables.mappedOnly`). -/
  mapped : ctx.program.options.deliveryVariables = .mappedOnly
  /-- An Event Sub-Process whose start maps a payload is never held (`Laws.AdmissionRegistry.heldSilent_of_admit`). -/
  unheld : ∀ element header payload, (ctx.program.element? element).bind (·.scope?) = some (header, payload) → ∀ subscription interrupting,
    ctx.eventStart payload = some (subscription, interrupting) → subscription.outputs ≠ [] → Unheld ctx element
  timeless : ∀ element trigger, conditionOf? ctx element = some trigger → ∀ (context : EvalContext) atMs,
    ctx.evaluate { context with nowMs := atMs } trigger.condition = ctx.evaluate context trigger.condition

/-- **Moving the clock changes no condition.** -/
theorem Inputs.clocked {hooks : Hooks} (inputs : Inputs ctx hooks) (settled : Settled ctx s) (atMs : Nat) :
    Settled ctx { s with logicalTimeMs := atMs } := fun item inside trigger condition => by
  rcases settled item inside trigger condition with (other | ⟨detail, value, has, last, reads⟩) | ⟨key, write, may, waits, f, withdraw, stored, withdraws, struck⟩ | waits
  · exact .inl (.inl other)
  · refine .inl (.inr ⟨detail, value, has, last, ?_⟩)
    rw [← reads]
    unfold predicateHolds State.evalContext
    rw [visible_congr (s := s) (t := { s with logicalTimeMs := atMs }) rfl rfl,
      show homeScope { s with logicalTimeMs := atMs } item = homeScope s item from rfl]
    rw [← inputs.timeless _ _ condition { variables := s.visible ctx.program (homeScope s item), nowMs := s.logicalTimeMs, bounds := ctx.program.options.bounds } atMs]
  · exact .inr (.inl ⟨key, write, may, waits, f, withdraw, stored, withdraws, struck.congr rfl rfl rfl rfl rfl⟩)
  · exact .inr (.inr (waits.congr rfl rfl (fun root => by rw [calledRoot_same rfl]; exact root) fun _ => id))

/-- Where no definition has an expression, a worker's report defines no Error. -/
theorem definedError_none {context : EvalContext} {lenient : Bool} : ∀ definitions : List ExternalErrorDefinition,
    (∀ definition ∈ definitions, definition.expression = none) → Feature.Work.definedError ctx context lenient definitions = .ok none
  | [], _ => by simp only [Feature.Work.definedError]
  | definition :: rest, none_ => by
    unfold Feature.Work.definedError
    rw [none_ definition List.mem_cons_self]
    have later := definedError_none (context := context) (lenient := lenient) rest fun other inside => none_ other (List.mem_cons_of_mem _ inside)
    cases definition.errorRef <;> exact later

/-- Where every write is offered, a raise takes none along. -/
theorem Upkept.raises (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (drained : s.draft.offered = s.writes.length) (event : Raised) (origin : Origin) (bare : origin.offers = [] := by rfl) :
    Upkept ctx (fun _ => False) (Excused ctx) (s.raiseCarrying event origin) := by
  have untouched := (Untouched.carries (ctx := ctx) (.refl s) drained origin.offers).signal
    (signal := .raise event { origin with offers := (s.carryUnoffered origin.offers).2 }) (.raises (carried_none drained bare))
  exact kept.requeued untouched.requeues untouched.items untouched.sorts

/-- **An effect's raise carries no write**: nothing was written since the input, and the raise writes nothing. -/
theorem raiseFrom_upkept (unmapped : ctx.program.options.errorPathOutputs = .none) {item : OpenItem} {place : Feature.Work.LocalPlace} {code : String}
    {message : Option String} {patch : List (String × Value)} (drained : s.draft.offered = s.writes.length)
    (kept : Upkept ctx (fun _ => False) (Excused ctx) s)
    (ran : Feature.Work.raiseFrom Feature.Data.writeOutputs ctx item place code message [] patch s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  have still : ∀ source scope, Feature.Work.raisedLocals Feature.Data.writeOutputs ctx place source scope [] s = .ok s := fun _ _ => by
    unfold Feature.Work.raisedLocals; cases place <;> rfl
  unfold Feature.Work.raiseFrom at ran
  rw [unmapped] at ran
  cases patch with
  | cons => simp [bind, Except.bind] at ran
  | nil =>
    simp only [bind, Except.bind, List.isEmpty_nil, ite_self, ↓reduceIte, Bool.not_true, Bool.false_eq_true, still] at ran
    repeat' split at ran
    all_goals first
      | (cases ran; done)
      | (cases ran
         exact kept.raises drained _ _)

/-- A result's own values owe every condition that reads them. -/
theorem installResult_upkept (plain : NamesDecide ctx) (writes : ∀ state scope values writer, WellFormed ctx.program state → WellFormed ctx.program (state.signal (.write scope values writer)))
    {apply : Ctx → ScopeOccurrenceId → (Unit → Except Failure (Option ScopeOccurrenceId)) → WriteSource → List VariableOp → State → Outcome}
    {inLoop : Bool} {start : ScopeOccurrenceId} {own : Unit → Except Failure (Option ScopeOccurrenceId)} {source : WriteSource}
    {operations : List VariableOp} {values : List (String × Value)} (formed : WellFormed ctx.program s) (kept : Upkept ctx (fun _ => False) (Excused ctx) s)
    (ran : Feature.Work.installResult apply Feature.Data.writeOutputs ctx false inLoop start own source operations values s = .ok t) :
    WellFormed ctx.program t ∧ Upkept ctx (fun _ => False) (Excused ctx) t := by
  unfold Feature.Work.installResult at ran
  simp only [Bool.false_eq_true, ↓reduceIte] at ran
  split at ran
  · cases ran; exact ⟨formed, kept⟩
  split at ran
  · exact ⟨(Laws.Data.writeOutputs_keeps (Proofs.Step.dataOps Proofs.State.operations Proofs.State.stateFacts ctx.program) formed (fun same => by cases same) ran).1,
      writeOutputs_upkept plain ⟨rfl, rfl⟩ (fun same => by cases same) formed kept ran⟩
  · cases ran; exact ⟨writes _ _ _ _ formed, kept.signal (.write ⟨rfl, rfl⟩)⟩

/-- What may end may still end behind a result's own values. -/
theorem installResult_ends {apply : Ctx → ScopeOccurrenceId → (Unit → Except Failure (Option ScopeOccurrenceId)) → WriteSource → List VariableOp → State → Outcome}
    {inLoop : Bool} {start : ScopeOccurrenceId} {own : Unit → Except Failure (Option ScopeOccurrenceId)} {source : WriteSource}
    {operations : List VariableOp} {values : List (String × Value)} {id : OccurrenceId} (may : Endable ctx s id)
    (ran : Feature.Work.installResult apply Feature.Data.writeOutputs ctx false inLoop start own source operations values s = .ok t) : Endable ctx t id := by
  unfold Feature.Work.installResult at ran
  simp only [Bool.false_eq_true, ↓reduceIte] at ran
  split at ran
  · cases ran; exact may
  split at ran
  · exact (writeOutputs_shrinks ran).ends may
  · cases ran; exact may.signal _

theorem effectCompletion_fits {place : Feature.Work.LocalPlace} {rule : LocalValues} {id : OccurrenceId} {writes locals : List (String × Value)} (may : Endable ctx s id) :
    Fits ctx s (Feature.Work.effectCompletion place rule id writes locals) := by
  unfold Feature.Work.effectCompletion
  repeat' split
  all_goals exact .complete may

/-- **An effect's result** queues, writes and completes, or raises, and leaves every condition accurate, owed or excused. -/
theorem effectResult_upkept {hooks : Hooks} (inputs : Inputs ctx hooks) (plain : NamesDecide ctx)
    (writes : ∀ state scope values writer, WellFormed ctx.program state → WellFormed ctx.program (state.signal (.write scope values writer)))
    {item : OpenItem} {outcome : EffectOutcome} (formed : WellFormed ctx.program s) (drained : s.draft.offered = s.writes.length)
    (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (may : Endable ctx s item.id.occurrence) (ran : hooks.effectResult ctx item outcome s = .ok t) :
    Upkept ctx (fun _ => False) (Excused ctx) t := by
  rw [inputs.effect] at ran
  have script : ((((ctx.program.element? item.element).bind (·.activity?)).map (·.2)).bind (·.work.reader?)).any Sum.isLeft = false := by
    cases found : (ctx.program.element? item.element).bind (·.activity?) with
    | none => rfl
    | some pair => exact inputs.unscripted _ _ _ found
  have undefined : ∀ context lenient, Feature.Work.definedError ctx context lenient
      ((((((ctx.program.element? item.element).bind (·.activity?)).map (·.2)).bind (·.work.service?)).bind (·.declared)).elim [] (·.errorDefinitions)) = .ok none := by
    intro context lenient
    refine definedError_none _ ?_
    cases found : (ctx.program.element? item.element).bind (·.activity?) with
    | none => simp
    | some pair =>
      cases declared : pair.2.work.service?.bind (·.declared) with
      | none => simp [declared]
      | some work => simpa [declared] using inputs.undefined _ _ _ found work declared
  have rule : (LocalValues.outputSet == LocalValues.activityLocals) = false := rfl
  have rule' : (LocalValues.outputSet == LocalValues.outputSet) = true := rfl
  unfold Feature.Work.effectResult Feature.Work.technicalFailure at ran
  dsimp only at ran
  rw [inputs.failure, inputs.localValues, script] at ran
  simp only [undefined, rule, rule', Bool.and_false, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at ran
  repeat' split at ran
  all_goals (try cases ran)
  all_goals first
    | (have installed := installResult_upkept plain writes formed kept (by assumption)
       refine (completionLocals_upkept plain installed.1 installed.2 (by assumption)).signal (effectCompletion_fits ?_)
       refine completionLocals_ends ?_ (by assumption)
       exact installResult_ends may (by assumption))
    | exact raiseFrom_upkept inputs.unmapped drained kept ran

/-- `Step.offerBegun` offers a result's writes and marks them. -/
theorem offerBegun_upkept {hooks : Hooks} (written : hooks.written = offerWrites) (edge : ctx.program.options.conditionalRetrigger = .edge)
    (formed : WellFormed ctx.program s) (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (ran : Step.offerBegun hooks ctx s = .ok t) :
    Upkept ctx (fun _ => False) (Excused ctx) t := by
  unfold Step.offerBegun at ran
  obtain ⟨offered, offering, ran⟩ := Laws.ok_bind ran
  cases ran
  rw [written] at offering
  have moves : Rekinds s offered := by
    have ran := offering
    unfold offerWrites at ran
    obtain ⟨⟨_, _⟩, beside, ran⟩ := Laws.ok_bind ran
    cases ran
    exact (offerBeside_settles edge (skip := fun _ => false) (fun _ _ => rfl) _ formed beside).2.1
  have settled : Settled ctx offered :=
    (written_settles edge kept ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩ rfl formed offering fun item kind doom => Excused.moved moves doom kind).2
  exact (settled.same (t := { offered with draft := { offered.draft with offered := s.writes.length } }) rfl rfl rfl rfl rfl fun _ inside => inside).upkept
    (Nat.le_of_eq (congrArg List.length moves.writes.symm)) ((kept.sorts.rekinds moves).marked _)

/-- **A job's or a Timer's retries** touch no condition: the item stays what it is, and a cycle Timer opens its next occurrence. -/
theorem setJobRetries_upkept {item : OpenItem} {retries : Nat} {failed : Option FailedRun} (formed : WellFormed ctx.program s)
    (formedT : WellFormed ctx.program t) (kept : Upkept ctx (fun _ => False) (Excused ctx) s) (member : item ∈ itemList s.openItems)
    (ran : Feature.Subscriptions.setJobRetries ctx item retries failed s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  have carried : Carried (fun _ => False) ctx s := ⟨formed, kept⟩
  have same : ∀ other ∈ itemList s.openItems, other.id = item.id → other = item := fun other inside named => by
    obtain ⟨_, at_⟩ := mem_itemList.mp inside
    obtain ⟨_, at'⟩ := mem_itemList.mp member
    obtain rfl := formed.distinct.items _ _ at_
    obtain rfl := formed.distinct.items _ _ at'
    rw [named, at'] at at_; exact (Option.some.inj at_).symm
  cases job : item.kind.view.job with
  | some detail =>
    obtain ⟨next, rfl, phase, -⟩ := Laws.Subscriptions.setJobRetries_incident job ran
    refine (carried.rekind item.id (job_plain next) (fun other inside named => ?_) (fun detail is other found => ?_) formedT).2
    rotate_left
    · cases is
      obtain rfl := same other (mem_itemList.mpr ⟨_, found⟩) (formed.distinct.items _ _ found)
      exact ⟨_, job_kind job, phase.symm⟩
    rw [same other inside named]
    cases kind : item.kind with
    | conditional => rw [kind] at job; simp [OpenKind.view] at job
    | _ => first | exact job_plain _ | (unfold OpenKind.view; dsimp only; first | rfl | (split <;> rfl)) | rfl
  | none =>
    cases waits : item.kind.view.timer with
    | none => unfold Feature.Subscriptions.setJobRetries at ran; rw [job, waits] at ran; cases ran
    | some timer =>
      have plain : item.kind.view.conditional = none := (conditional_alone _).resolve_right fun none_ => by rw [waits] at none_; cases none_.1
      have timers : ∀ detail : TimerDetail, (OpenKind.timer detail).view.conditional = none := fun detail =>
        (conditional_alone _).resolve_right fun none_ => by have := none_.1; unfold OpenKind.view at this; dsimp only at this; split at this <;> cases this
      obtain ⟨next, armed, rfl, -, -, -, -, -, -, rfl | ⟨following, follows, rfl⟩⟩ := Laws.Subscriptions.setJobRetries_timer job waits ran
      · exact (carried.rekind item.id (timers next) (fun other inside named => same other inside named ▸ plain) nofun formedT).2
      · have timed : item.kind.view.timer.isSome = true := by rw [waits]; rfl
        obtain ⟨reservable, repeating⟩ := (formed.sited item member).1.timer waits
        have sited := timer_sited following reservable fun _ => repeating (followUp_recurs follows)
        have stands := formed.owned.itemScopes item member
        have opened := openSubscription_wellFormed formed (.timer following) item.element stands
          (site := item.site) (fun id hung => formed.owned.attachments item member id (by rwa [openItem_attachedTo_def]))
          (triggers_await.1 following) sited.1
          (jobStands := fun _ found => by rw [sited.2] at found; cases found)
          (timedRole := fun _ => (formed.sited item member).2.2.1 timed)
          (fits := SiteFits.rekindTimer (formed.sited item member).2.2.2 timed following)
          (placed := formed.startsPlaced item member)
        have inside := openSubscription_mem formed member (.timer following) item.element stands item.site
        exact ((carried.opens _ (timers following) (fun _ => nofun) item.element stands item.site
          (kept.sorts.room formed.distinct.items member (timed_plain timed) (timers following)) none opened).rekind item.id (timers next)
          (fun other present named => by rw [opened.distinct.items.eq_of_id present inside named]; exact plain) nofun formedT).2

/-- What an input fires: a due item, or the receiver of a delivery. -/
abbrev Picked (hooks : Hooks) (ctx : Ctx) (s : State) (g : OpenItem) (fired : Fired) : Prop :=
  (g ∈ itemList s.openItems ∧ ∃ atMs, fired = .timer atMs) ∨ ∃ data, hooks.delivered ctx data s = .ok (g, fired)

/-- **What an input's firing hands a start**: nothing, or a mapped payload, to an Event Sub-Process that is never held. -/
theorem Inputs.valued {hooks : Hooks} {subscriptions : SubscriptionsHooks} {work : Feature.Work.WorkHooks} {propagation : Feature.Propagation.PropagationHooks}
    (inputs : Inputs ctx hooks) (signals : Signals ctx hooks subscriptions work propagation) (loads : Waits.loads) {g : OpenItem} {fired : Fired}
    (picked : Picked hooks ctx s g fired) : Valued subscriptions ctx g fired s := by
  have carries : ∀ delivery, fired = .message delivery → delivery.variables = [] := by
    rintro delivery rfl
    rcases picked with ⟨-, _, other⟩ | ⟨data, ran⟩
    · cases other
    rw [inputs.delivered] at ran
    unfold Feature.Subscriptions.delivered at ran
    dsimp only at ran
    have off : (ctx.program.options.deliveryVariables == .installs) = false := by rw [inputs.mapped]; rfl
    cases bare : data.variables with
    | cons =>
      rw [bare] at ran
      cases trigger : data.trigger <;> rw [trigger] at ran <;> simp only [off, List.isEmpty_cons, Bool.not_false, Bool.and_true, Bool.true_and] at ran
      · cases ran
      · repeat' split at ran
        all_goals cases ran
    | nil =>
      repeat' split at ran
      all_goals cases ran
      all_goals exact bare
  intro eventSubProcess parent subscription interrupting state values start admitted unstood
  obtain ⟨⟨header, payload⟩, scope, start⟩ := Option.bind_eq_some_iff.mp start
  by_cases outputs : subscription.outputs = []
  · cases fired with
    | condition write => exact signals.valued (.inl ⟨write, rfl⟩) eventSubProcess parent subscription interrupting state values (by rw [scope]; exact start) admitted unstood
    | signal firing => exact signals.valued (.inr ⟨firing, rfl⟩) eventSubProcess parent subscription interrupting state values (by rw [scope]; exact start) admitted unstood
    | timer =>
      refine .inl ?_
      unfold admitFiring at admitted
      dsimp only at admitted
      repeat' split at admitted
      all_goals cases admitted
      all_goals rfl
    | message delivery =>
      refine .inl ?_
      unfold admitFiring at admitted
      dsimp only at admitted
      obtain ⟨_, -, admitted⟩ := Laws.ok_bind admitted
      split at admitted
      · cases admitted
      split at admitted
      · cases admitted
      obtain ⟨_, -, admitted⟩ := Laws.ok_bind admitted
      split at admitted
      · cases admitted
      have empty : ∀ {mapped : List (String × Value)} {payload : Value}, payloadBindings ctx s.logicalTimeMs subscription.outputs payload = .ok mapped → mapped = [] := fun maps => by
        rw [outputs] at maps
        unfold payloadBindings Ctx.requireMappings Ctx.requireMappingsWith at maps
        simp [Ctx.evaluateMappingsWith, lastWrites, keyed, bind, Except.bind, pure, Except.pure] at maps
        exact maps
      split at admitted
      all_goals
        obtain ⟨mapped, maps, admitted⟩ := Laws.ok_bind admitted
        first
        | (cases maps; done)
        | obtain ⟨_, -, admitted⟩ := Laws.ok_bind admitted
          cases admitted
          rw [carries _ rfl, List.append_nil]
          first | exact empty maps | (cases maps; rfl)
  · exact .inr ⟨loads, inputs.unheld _ _ _ scope _ _ start outputs⟩

section Transitions

variable {base : Program → State → Prop} {pick : Laws.Step.Pick} {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites}
  {work : Feature.Work.WorkHooks} {subscriptions : SubscriptionsHooks} {propagation : Feature.Propagation.PropagationHooks}
  {settledAt : State → OccurrenceId → Prop} (lane : Lane ctx base pick hooks hookWrites work subscriptions propagation settledAt)
  (inputs : Inputs ctx hooks)

include lane inputs

/-- **A running instance's input**: a command, an effect's result, a job's failure, a delivery or a due job. -/
theorem Lane.transitions {transition : State → Outcome}
    (loads : Waits.loads ∨ ∀ item fired, Picked hooks ctx s item fired → item ∈ itemList s.openItems → Step.fireItem hooks ctx item fired s = .ok t → Valued subscriptions ctx item fired s) (runs : Laws.Step.RunsTransition hooks ctx transition) (based : base ctx.program s)
    (after : base ctx.program t) (settled : Settled ctx s) (drained : s.draft.offered = s.writes.length) (sorts : Sorts ctx s) (sole : SoleOwners s)
    (ran : transition s = .ok t) : Upkept ctx (fun _ => False) (Excused ctx) t := by
  have formed := lane.implies _ _ based
  have formedT := lane.implies _ _ after
  have kept : Upkept ctx (fun _ => False) (Excused ctx) s := settled.upkept (Nat.le_of_eq drained) sorts
  have carried : Carried (fun _ => False) ctx s := ⟨formed, kept⟩
  have same : ∀ item ∈ itemList s.openItems, ∀ other ∈ itemList s.openItems, other.id = item.id → other = item := fun item member other inside named => by
    obtain ⟨_, at_⟩ := mem_itemList.mp inside
    obtain ⟨_, at'⟩ := mem_itemList.mp member
    obtain rfl := formed.distinct.items _ _ at_
    obtain rfl := formed.distinct.items _ _ at'
    rw [named, at'] at at_; exact (Option.some.inj at_).symm
  rcases runs with ⟨data, rfl⟩ | ⟨data, rfl⟩ | ⟨data, _, _, rfl⟩ | fires
  · have accepted := Laws.Step.command_ok ran
    clear ran
    cases accepted with
    | completeUserTask open_ task activity ran =>
      rw [inputs.user] at ran
      unfold Feature.Work.completeUserTask at ran
      rw [inputs.submission] at ran
      simp only [bind, Except.bind] at ran
      repeat' split at ran
      all_goals first
        | (cases ran; done)
        | exact absurd ‹(SubmissionRule.outputSet == SubmissionRule.installsVariables) = true› (by decide +kernel)
        | (cases ran; exact kept.signal (.complete (endable_task lane.admits formed open_ (by simp [task]))))
        | (cases ‹Except.ok s = Except.ok _›; cases ran; exact kept.signal (.complete (endable_task lane.admits formed open_ (by simp [task]))))
    | @updateUserTask item task _ open_ is ran =>
      rw [inputs.update] at ran
      unfold Feature.Work.updateUserTask at ran
      obtain ⟨next, -, ran⟩ := Laws.ok_bind ran
      cases ran
      refine (carried.rekind item.id (by simp [OpenKind.view]) (fun other inside named => ?_) (fun _ is => by cases is) formedT).2
      rw [same item open_ other inside named]
      exact (conditional_alone _).resolve_right fun none_ => by rw [is] at none_; cases none_.2.2.2
    | @retryIncident item detail open_ is ran =>
      rw [inputs.retry] at ran
      unfold Feature.Work.retryIncident at ran
      split at ran
      cases ran
      refine (carried.rekind item.id (by simp [OpenKind.view]) (fun other inside named => ?_) (fun _ is => by cases is) formedT).2
      rw [same item open_ other inside named]
      exact (conditional_alone _).resolve_right fun none_ => by rw [is] at none_; cases none_.2.2.1
    | retryJob open_ ran => rw [inputs.retries] at ran; exact setJobRetries_upkept formed formedT kept open_ ran
    | cancelIncidentProcess ran => rw [inputs.cancel] at ran; cases ran; exact kept.signal (.plain trivial)
    | write queued => exact queued ▸ kept.signal (.write ⟨rfl, rfl⟩)
    | remove queued => exact queued ▸ kept.signal (.plain trivial)
  · obtain ⟨_, open_, effect, result, resulted, done⟩ := Laws.Step.deliverEffectResult_ok ran
    have formedR := lane.implies _ _ (lane.contract.effectResult _ _ _ _ _ based open_ effect resulted)
    have keptR := effectResult_upkept inputs lane.admits.plain (fun _ _ _ _ holds => lane.laws.work.write _ _ _ _ holds) formed drained kept
      (endable_worked formed open_ (.inl fun awaits => by rw [awaits.1] at effect; cases effect)) resulted
    rcases done with rfl | offering
    · exact keptR
    · exact offerBegun_upkept lane.signals.written lane.admits.edge formedR keptR offering
  · obtain ⟨item, _, _, found, ran⟩ := Laws.Step.jobFailure_ok ran
    have open_ : item ∈ itemList s.openItems := by
      rcases found with ⟨_, found⟩ | ⟨_, found⟩ <;> exact Laws.Hooks.itemDetail?_mem found
    rw [inputs.retries] at ran
    exact setJobRetries_upkept formed formedT kept open_ ran
  · obtain ⟨item, fired, picked, ran⟩ := fires _ _ ran
    have open_ : item ∈ itemList s.openItems := picked.elim (·.1) fun ⟨_, delivered⟩ => lane.contract.delivered _ _ _ _ _ delivered
    exact fireItem_upkept lane.admits.plain lane.signals.trigger lane.signals.flow lane.signals.activities lane.admits.unbound formed
      (hosts_of formed sole lane.admits.unbound) (settled.but _ _) (Nat.le_of_eq drained) open_ sorts (.inl rfl) (loads.elim (inputs.valued lane.signals · picked) (· _ _ picked open_ ran)) ran

end Transitions

/-! ## An instance's own start -/

/-- What a root start reads beside a running instance's inputs. -/
structure Roots (ctx : Ctx) (hooks : Hooks) : Prop where
  openRoot : hooks.openRoot = Feature.Subscriptions.openRoot
  /-- No root start marked `camunda:asyncBefore` leaves a Conditional handler behind its job (`Laws.AdmissionRegistry.unarmed_of_admit`). -/
  unarmed : ∀ start, (ctx.program.standingStart? start).isSome = true → ∀ child ∈ ctx.program.children none, ∀ id,
    StartOf ctx child id → conditionOf? ctx id = none

/-- A new instance's root holds the one scope occurrence, which no occurrence owns. -/
theorem fresh_sole (bare : ∀ entry ∈ s.scopes, entry.occurrence = none) (scope : ScopeOccurrenceId) : SoleAt s scope := fun _ o owner => by
  cases found : s.scopeOf? scope with
  | none => rw [found] at owner; cases owner
  | some entry => rw [found, Option.bind_some, bare entry (scopeOf?_some found).1] at owner; cases owner

section RootStart

variable {base : Program → State → Prop} {pick : Laws.Step.Pick} {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites}
  {work : Feature.Work.WorkHooks} {subscriptions : SubscriptionsHooks} {propagation : Feature.Propagation.PropagationHooks}
  {settledAt : State → OccurrenceId → Prop} (lane : Lane ctx base pick hooks hookWrites work subscriptions propagation settledAt)
  (roots : Roots ctx hooks)

include lane roots

/-- **A new instance's root, open**: every item stands on an Event Sub-Process start of the root, and every write but the trigger's
own is offered. -/
theorem Lane.rootOpens {payload : StartPayload} {trigger : StartTrigger} (based : base ctx.program s) (empty : s.openItems = ∅)
    (stands : Laws.Step.ScopeStands s State.root) (drained : s.draft.offered ≤ s.writes.length)
    (sorts : Sorts ctx s) (ran : Laws.Step.RootOpened hooks ctx payload trigger s t) :
    base ctx.program t ∧ t.scopes = s.scopes ∧ t.scopeMap = s.scopeMap ∧ t.slots = s.slots ∧ t.draft.offered ≤ t.writes.length ∧ Sorts ctx t ∧
      (∀ item ∈ itemList t.openItems, item.scope = State.root) ∧ OnStarts ctx State.root (s.childrenOf ctx.program State.root) t := by
  obtain ⟨kept, scopes⟩ := Laws.Step.rootOpened_keeps lane.contract lane.phases based stands ran
  obtain ⟨started, values, written, valued, wrote, opens⟩ := ran
  obtain ⟨atMs, rfl⟩ := lane.contract.startValues _ _ _ _ _ _ valued
  have clocked := lane.phases.clock _ _ atMs based
  have standsC : Laws.Step.ScopeStands { s with logicalTimeMs := atMs } State.root := stands
  have writtenBase := (lane.contract.writeOutputs _ _ _ _ _ _ clocked standsC wrote).1
  have frame := lane.contract.writeFrame _ _ _ _ _ _ wrote
  rw [lane.pipeline.write] at wrote
  rw [roots.openRoot] at opens
  have place := Laws.Data.writeOutputs_inPlace wrote
  have none_ : written.openItems = ∅ := place.2.2.2.2.2.trans empty
  have standing : State.root ∈ scopeIds written := by
    obtain ⟨entry, inside, named⟩ := frame.scopeStands standsC
    exact named ▸ List.mem_map_of_mem inside
  have added := openStarts_added (.of_formed (lane.implies _ _ writtenBase)) standing (starts_apart lane.admits.apart.ids lane.admits.apart.listed _) (fun item inside => by
    obtain ⟨_, at_⟩ := mem_itemList.mp inside
    rw [none_] at at_; simp at at_) opens
  have children : written.childrenOf ctx.program State.root = s.childrenOf ctx.program State.root := by
    rw [childrenOf_eq, childrenOf_eq, scopeOf?_congr place.2.2.2.2.1, frame.slots]; rfl
  refine ⟨kept, scopes, added.scopes.trans place.2.2.2.2.1, added.slots.trans frame.slots, ?_, added.sorts ((writeOutputs_shrinks wrote).sorts
      (sorts.same rfl rfl rfl rfl)), fun item inside => ?_, ?_⟩
  · rw [added.log.1, added.log.2]
    exact (writeOutputs_upkept (awaits := fun _ => False) lane.admits.plain ⟨rfl, rfl⟩ (fun same => by cases same) (lane.implies _ _ clocked)
      ⟨drained, fun item inside => by
        obtain ⟨_, at_⟩ := mem_itemList.mp inside
        rw [show ({ s with logicalTimeMs := atMs } : State).openItems = ∅ from empty] at at_; simp at at_, sorts.same rfl rfl rfl rfl⟩ wrote).1
  · rcases added.adds item inside with old | ⟨lies, -⟩
    · obtain ⟨_, at_⟩ := mem_itemList.mp old
      rw [none_] at at_; simp at at_
    · exact lies
  · exact children ▸ openRoot_listed (s := { s with logicalTimeMs := atMs }) empty wrote (starts_apart lane.admits.apart.ids lane.admits.apart.listed _) opens

/-- **A new instance's start**: its job, or its root's first evaluation and the start's begin, leaves every condition accurate, owed or
excused. -/
theorem Lane.starts {start : ElementId} {trigger : StartTrigger} (based : base ctx.program s) (empty : s.openItems = ∅)
    (bare : ∀ entry ∈ s.scopes, entry.occurrence = none ∧ entry.element = none ∧ entry.calledInstance = none)
    (drained : s.draft.offered ≤ s.writes.length) (sorts : Sorts ctx s)
    (unheld : s.slots.held = []) (ran : Step.beginRoot hooks ctx start trigger s = .ok t) :
    Upkept ctx (fun _ => False) (Excused ctx) t := by
  have facts := Proofs.State.stateFacts
  have children : ∀ child ∈ s.childrenOf ctx.program State.root, child ∈ ctx.program.children none := fun child inside => by
    rw [childrenOf_eq] at inside
    cases found : s.scopeOf? State.root with
    | none => simpa [found] using inside
    | some entry =>
      have plain := bare entry (scopeOf?_some found).1
      simpa [found, plain.2.1, plain.2.2] using inside
  rw [Laws.Step.beginRoot_eq] at ran
  split at ran
  · cases ran
  rename_i payload rooted
  have startElement : ((ctx.program.element? start).bind (·.start?)).isSome = true := by
    obtain ⟨child, member, header, carried, typed, named⟩ := Laws.IL.rootStart?_child rooted
    have found := lane.admits.named child (List.mem_filter.mp member).1
    have same : child.header.id = start := by cases child <;> simp_all [Element.start?, Element.header]
    rw [← same, found, Option.bind_some, typed]; rfl
  split at ran
  · rename_i marked
    obtain ⟨stands, opened, rootOpened, stood⟩ := Laws.Step.standRoot_ok ran
    obtain ⟨openedBase, scopes, -, -, -, sorted, inRoot, on⟩ := lane.rootOpens roots based empty stands drained sorts rootOpened
    have standing : (ctx.program.standingStart? start).isSome = true := by
      unfold Program.standingStart?; rw [rooted]; simp [Option.filter, marked]
    have free : ∀ item ∈ itemList opened.openItems, itemCondition? ctx item = none := fun item inside => by
      obtain ⟨-, child, listed, startOf⟩ := on.stands item inside (inRoot item inside)
      exact roots.unarmed start standing child (children child listed) _ startOf
    have markedBase : base ctx.program (Step.markOffered .ran opened opened) := by
      rw [Laws.Step.markOffered_ran]; exact lane.phases.offered _ _ _ openedBase
    have keptM : Upkept ctx (fun _ => False) (Excused ctx) (Step.markOffered .ran opened opened) := by
      rw [Laws.Step.markOffered_ran]
      exact ⟨Nat.le_refl _, fun item inside trigger condition => (by rw [free item inside] at condition; cases condition), sorted.marked _⟩
    have standsM : Laws.Step.ScopeStands (Step.markOffered .ran opened opened) State.root := by
      obtain ⟨entry, inside, named⟩ := stands
      exact ⟨entry, by rw [Laws.Step.markOffered_ran]; exact scopes ▸ inside, named⟩
    rw [lane.begins.standBefore] at stood
    exact (standBefore_carried lane.laws.flow ⟨lane.implies _ _ markedBase, keptM⟩ standsM
      (fun _ same => by cases same) (unterminated_start startElement) stood).2
  · obtain ⟨opened, opening, ran⟩ := Laws.ok_bind ran
    obtain ⟨stands, rootOpened⟩ := Laws.Step.openRootStart_ok opening
    obtain ⟨⟨started, interrupted⟩, starting, ran⟩ := Laws.ok_bind ran
    obtain ⟨openedBase, scopes, scopeMap, slots, bound, sorted, inRoot, on⟩ := lane.rootOpens roots based empty stands drained sorts rootOpened
    have formedO := lane.implies _ _ openedBase
    have starts : ∀ item ∈ itemList opened.openItems, item.site = .start ∧ item.scope = State.root := fun item inside =>
      ⟨passive_start.mp (on.stands item inside (inRoot item inside)).1, inRoot item inside⟩
    obtain ⟨settled, boundT, -, sortedT⟩ := openInstance_settles lane.begins lane.admits formedO bound
      (fun item inside _ _ => .inr (.inl (starts item inside))) sorted starting
    cases interrupted with
    | true => cases ran; exact settled.upkept boundT sortedT
    | false =>
      replace ran : Step.begin hooks ctx { element := start, scope := State.root } started = .ok t := ran
      rw [Laws.Step.openInstance_eq, lane.begins.unheard, lane.begins.evaluateRoot] at starting
      obtain ⟨heard, listened, starting⟩ := Laws.ok_bind starting
      cases listened
      obtain ⟨⟨evaluated, cut⟩, evaluation, starting⟩ := Laws.ok_bind starting
      obtain ⟨evaluatedBase, frame⟩ := lane.contract.evaluateRoot _ _ _ _ _ openedBase (lane.begins.evaluateRoot ▸ evaluation)
      cases cut <;> simp only [Bool.false_eq_true, ↓reduceIte] at starting <;> cases starting
      refine begin_upkept lane.implies lane.phases lane.contract lane.pipeline lane.begins lane.admits lane.laws evaluatedBase
        ⟨boundT, fun item inside trigger condition => (settled item inside trigger condition).imp_right .inr, sortedT⟩ (fun entry inside => by rw [frame.slots, slots, unheld] at inside; cases inside) Laws.Step.admitted_fresh
        (.inl ⟨rfl, rfl, .inr ⟨rfl, rfl, Laws.Step.rootStart?_declared rooted⟩⟩)
        (fun _ _ _ => fresh_sole (fun entry inside => (bare entry (scopes ▸ frame.scopes ▸ inside)).1) _) nofun (fun element names terminates => ?_)
        (fun element names unstarted => by
          rcases names with rfl | ⟨_, _, reserved, _⟩
          · exact absurd startElement (by rw [show (ctx.program.element? _).bind (·.start?) = none from unstarted]; simp)
          · cases reserved) ran
      rcases names with rfl | ⟨_, _, reserved, _⟩
      · obtain ⟨header, thrown, found, -⟩ := terminates
        change ((ctx.program.element? _).bind _) = _ at found
        generalize ctx.program.element? _ = stored at startElement found
        cases stored with
        | none => cases startElement
        | some element => cases element <;> simp_all [Element.start?, Element.event?]
      · cases reserved

end RootStart

/-! ## A whole closure, along any schedule -/

/-- **What else the closure carries**: an invariant its own steps keep, each proved of the hooks apart from the lane, that gives what a unit reads of
the state it starts from (`Standing`). -/
structure Extras (ctx : Ctx) (hooks : Hooks) (extra : State → Prop) : Prop where
  steps : ∀ unit state after, extra state → Laws.Step.Between state → Laws.Step.FireStep .free hooks ctx unit state after → extra after
  cleared : ∀ state, extra state → extra { state with reporting := [] }
  stands : ∀ state, extra state → state.batchSignals = [] → Standing ctx state

/-- What the closure carries of the registered hooks beside the conditions. -/
structure Beside (program : Program) (s : State) : Prop where
  unframed : Proofs.Concurrency.Unframed.Held program s
  unready : Proofs.Concurrency.Schedules.Unready s
  once : Proofs.Concurrency.Sole.Held program s
  held : Laws.Step.HeldInv program s

/-- **The registered hooks carry it.** -/
theorem beside_extras (plain : Proofs.Concurrency.Absence.Plain ctx.program) (il : Laws.IL.ILNested ctx.program) :
    Extras ctx Registry.hooks (Beside ctx.program) where
  steps unit state after beside between step := by
    have unframed := Laws.Step.fireStep_carries Proofs.Concurrency.Unframed.kept_contract Proofs.Concurrency.Unframed.kept_phases.toClosurePhases
      Proofs.State.stateFacts Proofs.Concurrency.Unframed.kept_complete Proofs.Step.registered_framing (fun _ _ kept => kept.1) beside.unframed between step
    have holds := Proofs.Concurrency.Held.held_contract
    exact {
      unframed := unframed.1
      unready := Proofs.Concurrency.Schedules.fireStep_unready Proofs.Concurrency.Absence.absent_contract
        Proofs.Concurrency.Absence.absent_phases.toClosurePhases Proofs.State.stateFacts Proofs.Concurrency.Absence.absent_complete
        Proofs.Step.registered_framing (fun _ _ kept => kept.1) beside.unframed.absence between beside.unready
        (fun key => by rw [Std.ExtTreeMap.get?_eq_getElem?]; exact Proofs.Concurrency.Absence.no_run (unframed.1.absence.2 plain) key) step
      once := (Laws.Step.fireStep_carries Proofs.Concurrency.Sole.once_contract Proofs.Concurrency.Sole.once_phases.toClosurePhases Proofs.State.stateFacts
        Proofs.Concurrency.Sole.once_complete Proofs.Step.registered_framing (fun _ _ kept => kept.1) beside.once between step).1
      held := (Laws.Step.fireStep_carries holds (Laws.Step.phases_held Proofs.Step.phases).toClosurePhases Proofs.State.stateFacts
        (Laws.Step.complete_keeps holds (Laws.Step.bodyPhases_held Proofs.Step.bodyPhases) (Laws.Step.pipelinePhases_held Proofs.Step.pipelinePhases)
          Proofs.State.stateFacts) Proofs.Step.registered_framing (fun _ _ kept => kept.1) beside.held between step).1 }
  cleared state beside := {
    unframed := Proofs.Concurrency.Unframed.kept_phases.toClosurePhases.unreport _ _ beside.unframed
    unready := beside.unready
    once := Proofs.Concurrency.Sole.once_phases.toClosurePhases.unreport _ _ beside.once
    held := (Laws.Step.phases_held Proofs.Step.phases).toClosurePhases.unreport _ _ beside.held }
  stands state beside batch := standing_of beside.once.1 il beside.once.2 (beside.unframed.2.2 plain il) beside.held.2 ⟨beside.unframed.2.1 plain, beside.unready⟩ batch

section Closure

variable {base : Program → State → Prop} {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites}
  {work : Feature.Work.WorkHooks} {subscriptions : SubscriptionsHooks} {propagation : Feature.Propagation.PropagationHooks}
  {settledAt : State → OccurrenceId → Prop} (lane : Lane ctx base .free hooks hookWrites work subscriptions propagation settledAt)
  (idles : Idles ctx hooks work) (ends : Concludes hooks hookWrites ctx) (pipeline : Laws.Step.PipelineKeeps hooks base)
  (closing : Laws.Step.ClosurePhases base)
  {extra : State → Prop} (extras : Extras ctx hooks extra)

include lane idles ends pipeline closing extras

/-- **Every micro-step of a closure, whichever unit it runs, leads from rest to rest.** -/
theorem Lane.moves {unit : UnitKey} {after : State} (held : ((base ctx.program s ∧ Laws.Step.Between s) ∧ Rests ctx s) ∧ extra s)
    (ready : Waits.loads → Waits.carries) (step : Laws.Step.FireStep .free hooks ctx unit s after) : ((base ctx.program after ∧ Laws.Step.Between after) ∧ Rests ctx after) ∧ extra after :=
  ⟨⟨Laws.Step.fireStep_carries lane.contract closing Proofs.State.stateFacts pipeline ends.framing lane.implies held.1.1.1 held.1.1.2 step,
    lane.step idles ends pipeline closing held.1.1.1 held.1.1.2 held.1.2 (extras.stands _ held.2 held.1.2.batches.1) ready step⟩, extras.steps _ _ _ held.2 held.1.1.2 step⟩

/-- Emptying the reach reports moves nothing a condition reads. -/
theorem Lane.cleared (held : ((base ctx.program s ∧ Laws.Step.Between s) ∧ Rests ctx s) ∧ extra s) :
    ((base ctx.program { s with reporting := [] } ∧ Laws.Step.Between { s with reporting := [] }) ∧ Rests ctx { s with reporting := [] }) ∧ extra { s with reporting := [] } :=
  ⟨⟨⟨closing.unreport _ _ held.1.1.1, held.1.1.2.untabled, held.1.1.2.seed, held.1.1.2.seeded⟩,
    held.1.2.settled.same rfl rfl rfl rfl rfl fun _ inside => inside, held.1.2.drained, held.1.2.sorts.same rfl rfl rfl rfl, held.1.2.batches⟩,
    extras.cleared _ held.2⟩

/-- **Along every schedule, every point a closure reaches holds each open condition accurate or excused.** -/
theorem Lane.schedules {m m' : Proofs.Concurrency.Metered.Metered} {trace : List Proofs.Concurrency.Metered.Action}
    (ready : Waits.loads → Waits.carries) (reach : Proofs.Concurrency.Metered.MReaches hooks (Proofs.Concurrency.Schedules.general ctx) m trace m')
    (held : ((base ctx.program m.state ∧ Laws.Step.Between m.state) ∧ Rests ctx m.state) ∧ extra m.state) :
    ((base ctx.program m'.state ∧ Laws.Step.Between m'.state) ∧ Rests ctx m'.state) ∧ extra m'.state :=
  Proofs.Concurrency.Schedules.general_keeps (P := fun s => ((base ctx.program s ∧ Laws.Step.Between s) ∧ Rests ctx s) ∧ extra s)
    (fun _ _ _ held step => lane.moves idles ends pipeline closing extras held ready step)
    (fun _ held => lane.cleared idles ends pipeline closing extras held) reach held

/-- The closure `Step.settle` runs, whose context `orderInvariant` keeps the input's (`Laws.Step.settleCtx_orderInvariant`). -/
theorem Lane.settle (ready : Waits.loads → Waits.carries) (context : ∀ log state, Step.settleCtx ctx log state = ctx) {fuel bound : Nat} {log : Step.RunLog} {round : List SlotKey}
    {after : State × Step.RunLog} (held : ((base ctx.program s ∧ Laws.Step.Between s) ∧ Rests ctx s) ∧ extra s)
    (ran : Step.settle hooks ctx fuel bound log round s = .ok after) :
    ((base ctx.program after.1 ∧ Laws.Step.Between after.1) ∧ Rests ctx after.1) ∧ extra after.1 :=
  Laws.Step.settle_induction (fun s => ((base ctx.program s ∧ Laws.Step.Between s) ∧ Rests ctx s) ∧ extra s)
    (fun log _ before _ held step => lane.moves idles ends pipeline closing extras held ready (by
      have fired := step.fire (pick := .free); rwa [context log before] at fired))
    (fun _ held => lane.cleared idles ends pipeline closing extras held) fuel bound log round s after held ran

omit idles extras in
/-- **An input on a running instance opens its closure at rest**: from a state whose every condition is accurate, its journal and draft
reset and its clock advanced (`start`). -/
theorem Lane.input (inputs : Inputs ctx hooks) {transition : State → Outcome} (runs : Laws.Step.RunsTransition hooks ctx transition)
    {cause : Cause} {before start moved : State}
    (loads : Waits.loads ∨ ∀ next, transition { start with issuing := .ofRoot .input, issueNext := 0 } = .ok next → ∀ item fired, Picked hooks ctx { start with issuing := .ofRoot .input, issueNext := 0 } item fired →
      item ∈ itemList start.openItems → Step.fireItem hooks ctx item fired { start with issuing := .ofRoot .input, issueNext := 0 } = .ok next →
        Valued subscriptions ctx item fired { start with issuing := .ofRoot .input, issueNext := 0 }) (settled : Settled ctx before) (sorts : Sorts ctx before) (clock : start = before ∨ ∃ atMs, start = { before with logicalTimeMs := atMs })
    (based : base ctx.program start) (between : Laws.Step.Between start) (first : Laws.State.InputStart start) (drained : start.draft.offered = start.writes.length)
    (sole : SoleOwners start) (ran : Step.microStep hooks ctx (.ofRoot .input) cause none State.root transition start = .ok moved) :
    (base ctx.program moved ∧ Laws.Step.Between moved) ∧ Rests ctx moved := by
  have sortsS : Sorts ctx start := by
    rcases clock with rfl | ⟨atMs, rfl⟩
    · exact sorts
    · exact sorts.same rfl rfl rfl rfl
  have settledS : Settled ctx start := by
    rcases clock with rfl | ⟨atMs, rfl⟩
    · exact settled
    · exact inputs.clocked settled atMs
  have formed := lane.implies _ _ based
  have opened := Laws.Step.microStep_ok ran
  have holds := closing.enterUnit _ _ _ based opened.1 opened.2.1 between
  have framed : Laws.Step.Framed WellFormed { start with issuing := .ofRoot .input, issueNext := 0 } ctx.program { start with issuing := .ofRoot .input, issueNext := 0 } :=
    ⟨ends.framing.phases.enterUnit _ _ _ formed opened.1 opened.2.1 between, ⟨rfl, rfl⟩, .refl _, .refl _, .refl _⟩
  refine ⟨Laws.Step.microStep_carries lane.contract closing pipeline ends.framing lane.implies based between
    (fun _ keeps keepPhases kept _ transitioned => Laws.Step.transition_keeps keeps keepPhases runs kept first transitioned) ran, ?_⟩
  have settledE : Settled ctx { start with issuing := .ofRoot .input, issueNext := 0 } := settledS.same rfl rfl rfl rfl rfl fun _ inside => inside
  refine lane.unit ends formed rfl (fun next made => ?_) ran
  have nextBase := Laws.Step.transition_keeps lane.contract lane.phases runs holds first made
  exact ⟨nextBase, Laws.Step.transition_keeps (ends.framing.contract _) (ends.framing.body _) runs framed first made,
    lane.transitions inputs (loads.imp_right (· _ made)) runs holds nextBase settledE drained (sortsS.same rfl rfl rfl rfl) sole made⟩

omit idles extras in
/-- **A new instance opens its closure at rest.** -/
theorem Lane.began (roots : Roots ctx hooks) {element : ElementId} {trigger : StartTrigger} {cause : Cause} {named : Option ElementId} {start moved : State}
    (based : base ctx.program start) (between : Laws.Step.Between start) (empty : start.openItems = ∅)
    (bare : ∀ entry ∈ start.scopes, entry.occurrence = none ∧ entry.element = none ∧ entry.calledInstance = none)
    (drained : start.draft.offered ≤ start.writes.length) (sorts : Sorts ctx start) (unheld : start.slots.held = [])
    (ran : Step.microStep hooks ctx (.ofRoot .input) cause named State.root (Step.beginRoot hooks ctx element trigger) start = .ok moved) :
    (base ctx.program moved ∧ Laws.Step.Between moved) ∧ Rests ctx moved := by
  have formed := lane.implies _ _ based
  have facts := Proofs.State.stateFacts
  have opened := Laws.Step.microStep_ok ran
  have holds := closing.enterUnit _ _ _ based opened.1 opened.2.1 between
  have framed : Laws.Step.Framed WellFormed { start with issuing := .ofRoot .input, issueNext := 0 } ctx.program { start with issuing := .ofRoot .input, issueNext := 0 } :=
    ⟨ends.framing.phases.enterUnit _ _ _ formed opened.1 opened.2.1 between, ⟨rfl, rfl⟩, .refl _, .refl _, .refl _⟩
  refine ⟨Laws.Step.microStep_carries lane.contract closing pipeline ends.framing lane.implies based between
    (fun _ keeps keepPhases kept _ begun => Laws.Step.beginRoot_keeps keeps keepPhases facts kept begun) ran, ?_⟩
  exact lane.unit ends formed rfl (fun next made => ⟨Laws.Step.beginRoot_keeps lane.contract lane.phases facts holds made,
    Laws.Step.beginRoot_keeps (ends.framing.contract _) (ends.framing.body _) facts framed made,
    lane.starts roots holds empty bare drained (sorts.same rfl rfl rfl rfl) unheld made⟩) ran

/-- **A commit hands the next input a settled state whose items hold what the walk reads**, from a closure that queues no signal. -/
theorem Lane.commits {start : State} {after : State} {schedule : BranchSchedule} {log : Step.RunLog}
    (held : ((base ctx.program s ∧ Laws.Step.Between s) ∧ Rests ctx s) ∧ extra s) (counted : CountersFrom start s)
    (quiet : Step.firstBreadth s.queuedSignals = none) (made : Step.orderJournal schedule start (.ok (s, log)) = .ok after) : Settled ctx after ∧ Sorts ctx after := by
  have formed := lane.implies _ _ held.1.1.1
  have none_ : allSignals s = [] := by simp only [allSignals, Laws.Step.firstBreadth_eq_none.mp quiet, held.1.2.batches.1, List.map_nil, List.append_nil]
  exact ⟨fun item inside trigger condition => .inl (commit_accurate formed counted held.1.2.batches held.1.2.sorts.lasting (extras.stands _ held.2 held.1.2.batches.1).once
    (held.1.2.settled.quiet none_) made item inside trigger condition),
    commit_sorts formed counted held.1.2.batches held.1.2.sorts made⟩

end Closure

/-! ## A whole input: opened, run, committed, and handed to the next -/

open Kernel.Proofs.Concurrency (Absence.Plain)

/-- **What a conclusion opens is nothing**: it rekinds what stands and offers it. -/
theorem Concludes.empties {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (ends : Concludes hooks hookWrites ctx)
    (written : hooks.written = offerWrites) (edge : ctx.program.options.conditionalRetrigger = .edge) {unit : UnitKey} {cause : Cause}
    {element : Option ElementId} {owner : ScopeOccurrenceId} {mid after : State}
    (framed : Laws.Step.Framed WellFormed { s with issuing := unit, issueNext := 0 } ctx.program mid) (formed : WellFormed ctx.program s)
    (unrun : s.transitions.contains unit = false) (unseeded : unit ≠ .ofRoot .seed)
    (none_ : ∀ item, item ∉ itemList mid.openItems) (ran : Step.conclude hooks ctx unit cause element owner mid = .ok after) :
    ∀ item, item ∉ itemList after.openItems := by
  obtain ⟨-, folded, wrote, grouped, notified, offers, rfl, -⟩ :=
    Laws.Step.conclude_grows ends.framing framed formed.queues unrun unseeded ran
  obtain ⟨framed, frames, same⟩ := ends.notified framed notified
  obtain ⟨offered, offering, rfl⟩ := offers
  have fresh : folded.transitions.contains unit = false := by rw [framed.2.1.1]; exact unrun
  have formedJ := ends.framing.phases.journal _ folded unit (folded.draft.transition cause element owner) framed.1
    (Laws.State.getElem?_of_contains fresh) (Laws.State.transition_started ..) (Laws.State.transition_ended ..)
  rw [written] at offering
  unfold offerWrites at offering
  obtain ⟨⟨_, _⟩, beside, offering⟩ := Laws.ok_bind offering
  cases offering
  have moves := (offerBeside_settles edge (skip := fun _ => false) (fun _ _ => rfl) _ formedJ beside).2.1
  intro item inside
  dsimp only at inside
  rw [Laws.State.queueBatch_grouped_eq, Laws.Step.queueReleases_eq] at inside
  obtain ⟨old, member, -⟩ := moves.queues.items item inside
  exact none_ old (by rw [same] at member; exact member)

/-- **How a closure ends, with what it carries**: stopped, with no signal queued, or by the instance's completion from a state the closure's
invariant holds of (`Laws.Step.settle_ok_settled`, which says no invariant of that state). -/
theorem settle_last {hooks : Hooks} {ctx : Ctx} (invariant : State → Prop)
    (preserved : ∀ log unit before after, invariant before → Laws.Step.ClosureStep hooks ctx log unit before after → invariant after)
    (cleared : ∀ state, invariant state → invariant { state with reporting := [] }) :
    ∀ (fuel work : Nat) (log : Step.RunLog) (round : List SlotKey) (state : State) (after : State × Step.RunLog), invariant state →
      Step.settle hooks ctx fuel work log round state = .ok after → after.1.status ≠ .running ∨ Step.firstBreadth after.1.queuedSignals = none ∨
        ∃ last earlier, invariant last ∧ Step.microStep hooks (Step.settleCtx ctx earlier last) (.ofRoot (.idle [])) (.idle State.root) none State.root
          (fun state => .ok (Step.endInstance (Step.settleCtx ctx earlier last).positionLe .completed none state)) last = .ok after.1 := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro work log round entered after entering ran
    have holds := cleared _ entering
    rcases Laws.Step.settle_entry rfl ran with
      ⟨rfl, stopped | ⟨_, quiet⟩⟩ | ⟨_, _, stepping, ⟨rfl, rfl, _, ends⟩ | ⟨_, _, _, next⟩⟩
    · exact .inl stopped
    · exact .inr (.inl quiet.1.1)
    · obtain ⟨-, -, -, stepped⟩ := ends
      exact .inr (.inr ⟨_, log, holds, stepped⟩)
    · obtain ⟨more, later, _⟩ := next
      subst more; exact ih _ (Nat.lt_succ_self _) _ _ _ _ _ (preserved _ _ _ _ holds stepping) later

/-- **What a committed state hands the next input.** An instance that has ended takes none, so nothing is said of its conditions. -/
structure Handed (ctx : Ctx) (s : State) : Prop where
  settled : s.status = .running → Settled ctx s
  sorts : Sorts ctx s
  beside : Beside ctx.program s
  committed : Laws.State.Committed s
  unbatched : s.batchSignals = []
  rested : Laws.Step.Rested Registry.hooks ctx.program s

/-- **An input's own micro-step keeps what the closure carries beside.** -/
theorem Beside.opens (plain : Proofs.Concurrency.Absence.Plain ctx.program) {unit : UnitKey} {cause : Cause} {element : Option ElementId}
    {owner : ScopeOccurrenceId} {body : State → Outcome} {start moved : State} (beside : Beside ctx.program start) (between : Laws.Step.Between start)
    (byBody : ∀ {pick : Laws.Step.Pick} (keep : Program → State → Prop), Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites keep →
      Laws.Step.BodyPhases keep pick → keep ctx.program { start with issuing := unit, issueNext := 0 } →
      ∀ next, body { start with issuing := unit, issueNext := 0 } = .ok next → keep ctx.program next)
    (ran : Step.microStep Registry.hooks ctx unit cause element owner body start = .ok moved) : Beside ctx.program moved := by
  have holds := Proofs.Concurrency.Held.held_contract
  have heldPhases := (Laws.Step.phases_held Proofs.Step.phases).toClosurePhases
  have heldKeeps := Laws.Step.complete_keeps holds (Laws.Step.bodyPhases_held Proofs.Step.bodyPhases)
    (Laws.Step.pipelinePhases_held Proofs.Step.pipelinePhases) Proofs.State.stateFacts
  have unframed := (Laws.Step.microStep_carries Proofs.Concurrency.Unframed.kept_contract Proofs.Concurrency.Unframed.kept_phases.toClosurePhases
    Proofs.Concurrency.Unframed.kept_complete Proofs.Step.registered_framing (fun _ _ kept => kept.1) beside.unframed between byBody ran).1
  refine ⟨unframed, ?_, (Laws.Step.microStep_carries Proofs.Concurrency.Sole.once_contract Proofs.Concurrency.Sole.once_phases.toClosurePhases
    Proofs.Concurrency.Sole.once_complete Proofs.Step.registered_framing (fun _ _ kept => kept.1) beside.once between byBody ran).1,
    (Laws.Step.microStep_carries holds heldPhases heldKeeps Proofs.Step.registered_framing (fun _ _ kept => kept.1) beside.held between byBody ran).1⟩
  obtain ⟨unrun, unseeded, -⟩ := Laws.Step.microStep_ok ran
  have framing := Proofs.Step.registered_framing
  have formed := beside.once.1
  have framed : Laws.Step.Framed WellFormed { start with issuing := unit, issueNext := 0 } ctx.program { start with issuing := unit, issueNext := 0 } :=
    ⟨framing.phases.enterUnit _ _ _ formed unrun unseeded between, ⟨rfl, rfl⟩, .refl _, .refl _, .refl _⟩
  have entered := heldPhases.enterUnit _ _ _ beside.held unrun unseeded between
  obtain ⟨mid, ⟨_, framedMid⟩, concluded⟩ := Laws.Step.microStep_concludes heldPhases.toBodyPhases heldKeeps (framing.body _) (framing.pipeline _)
    (fun next made => ⟨byBody _ holds heldPhases.toBodyPhases entered next made, byBody _ (framing.contract _) (framing.body _) framed next made⟩) ran
  exact Proofs.Concurrency.Schedules.conclude_unready framing framedMid unrun concluded beside.unready
    fun key => by rw [Std.ExtTreeMap.get?_eq_getElem?]; exact Proofs.Concurrency.Absence.no_run (unframed.absence.2 plain) key

/-- Moving the clock keeps it. -/
theorem Beside.clocked (beside : Beside program s) {at? : Option Nat} (ran : Step.advanceClock at? s = .ok t) : Beside program t where
  unframed := Laws.Step.advanceClock_keeps Proofs.Concurrency.Unframed.kept_phases.toBodyPhases beside.unframed ran
  unready := by rcases Laws.Step.advanceClock_ok ran with rfl | ⟨_, rfl⟩ <;> exact beside.unready
  once := Laws.Step.advanceClock_keeps Proofs.Concurrency.Sole.once_phases.toBodyPhases beside.once ran
  held := Laws.Step.advanceClock_keeps (Laws.Step.phases_held Proofs.Step.phases).toBodyPhases beside.held ran

/-- The state an input finds, its journal, its draft and its log emptied (`Step.onRunning`). -/
abbrev reset (s : State) : State :=
  { s with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := s.nextOrder }

theorem Beside.reset (beside : Beside program s) (committed : Laws.State.Committed s) : Beside program (reset s) :=
  have formed := Laws.State.reset_wellFormed beside.once.1 committed
  { unframed := ⟨formed, fun plain => (beside.unframed.2.1 plain).same rfl rfl, fun plain nested =>
      Proofs.Concurrency.Unframed.still (beside.unframed.2.2 plain nested)⟩
    unready := beside.unready
    once := ⟨formed, beside.once.2.fewer fun _ inside => inside⟩
    held := ⟨formed, beside.held.2.same rfl rfl⟩ }

/-- A fresh instance has it. -/
theorem Beside.fresh (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    Beside program ((State.initial instanceId variables businessKey).queueBatch (.ofRoot .seed)) where
  unframed := Proofs.Concurrency.Unframed.kept_phases.queueBatch _ _ _ _ (Laws.Step.groupsRoots_none _) (Laws.Step.groupsQueued_initial _ _ _)
    (Laws.State.Journalled.seed _) ⟨Proofs.Step.initial_wellFormed _ instanceId variables businessKey,
      fun _ => Proofs.Concurrency.Absence.free_initial instanceId variables businessKey, fun _ _ => Proofs.Concurrency.Unframed.unframed_initial instanceId variables businessKey⟩
  unready key scope trigger ordinal queued := by
    rw [Laws.State.queueBatch_grouped_eq, Laws.State.initial_eq] at queued
    simp at queued
  once := Proofs.Concurrency.Sole.once_phases.queueBatch _ _ _ _ (Laws.Step.groupsRoots_none _) (Laws.Step.groupsQueued_initial _ _ _)
    (Laws.State.Journalled.seed _) ⟨Proofs.Step.initial_wellFormed _ instanceId variables businessKey, Proofs.Concurrency.Sole.once_initial instanceId variables businessKey⟩
  held := (Laws.Step.phases_held Proofs.Step.phases).queueBatch _ _ _ _ (Laws.Step.groupsRoots_none _) (Laws.Step.groupsQueued_initial _ _ _)
    (Laws.State.Journalled.seed _) (Laws.Step.initial_held _ instanceId variables businessKey)

/-- What a fresh instance holds: nothing but its root. -/
theorem fresh_bare (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) {start : State} {at? : Option Nat}
    (clocked : Step.advanceClock at? ((State.initial instanceId variables businessKey).queueBatch (.ofRoot .seed)) = .ok start) :
    start.openItems = ∅ ∧ (∀ entry ∈ start.scopes, entry.occurrence = none ∧ entry.element = none ∧ entry.calledInstance = none) ∧
      start.draft.offered ≤ start.writes.length ∧ start.slots.held = [] ∧ Sorts ctx start := by
  have shape : (allSignals start = [] ∧ allQueuedTokens start = []) ∧ start.openItems = ∅ ∧
      start.scopes = (State.initial instanceId variables businessKey).scopes ∧ start.draft.offered ≤ start.writes.length ∧ start.slots.held = [] ∧ start.transients = [] := by
    rcases Laws.Step.advanceClock_ok clocked with rfl | ⟨_, rfl⟩ <;> rw [Laws.State.queueBatch_grouped_eq, Laws.State.initial_eq] <;>
      exact ⟨⟨by simp [allSignals], by simp [allQueuedTokens]⟩, rfl, rfl, Nat.zero_le _, List.eq_nil_iff_forall_not_mem.mpr fun _ inside => by
        rw [Laws.State.held_eq, Laws.State.mem_heldList] at inside; simp at inside, rfl⟩
  obtain ⟨⟨signals, tokens⟩, items, scopes, drained, held, lasting⟩ := shape
  have nothing : ∀ item, item ∉ itemList start.openItems := fun item inside => by
    obtain ⟨_, at_⟩ := mem_itemList.mp inside
    rw [items] at at_; simp at at_
  refine ⟨items, fun entry inside => ?_, drained, held, ?_⟩
  · rw [scopes, Laws.State.initial_eq] at inside
    rcases Laws.State.mem_scopeList_insert_cases inside with old | rfl
    · obtain ⟨_, at_⟩ := Laws.State.mem_scopeList.mp old
      simp at at_
    · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨fun _ inside => (by rw [signals] at inside; cases inside), fun item inside => absurd inside (nothing item), fun _ inside => (by rw [tokens] at inside; cases inside),
      fun item inside => absurd inside (nothing item), fun item inside => absurd inside (nothing item), fun item inside => absurd inside (nothing item), lasting,
      fun id entry there => by
        have listed : (⟨id, entry.scope⟩ : Held) ∈ start.slots.held := by rw [Laws.State.held_eq]; exact Laws.State.mem_heldList.mpr (by rw [there]; rfl)
        rw [held] at listed; cases listed⟩

section Input

open Kernel.Proofs.Concurrency.Absence (absent_contract absent_phases absent_complete)

variable {work : Feature.Work.WorkHooks} {subscriptions : SubscriptionsHooks} {propagation : Feature.Propagation.PropagationHooks}
  {settledAt : State → OccurrenceId → Prop}
  (lane : Lane ctx Proofs.Concurrency.Absence.Held .free Registry.hooks Proofs.Step.registeredWrites work subscriptions propagation settledAt)
  (idles : Idles ctx Registry.hooks work) (ends : Concludes Registry.hooks Proofs.Step.registeredWrites ctx)
  (plain : Proofs.Concurrency.Absence.Plain ctx.program) (nested : Laws.IL.ILNested ctx.program)
  (context : ∀ log state, Step.settleCtx ctx log state = ctx)

include lane idles ends plain nested context

/-- **A closure opened at rest commits a state that hands the next input what it read.** -/
theorem Lane.hands (ready : Waits.loads → Waits.carries) {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId} {body : State → Outcome} {fuel bound : Nat}
    {start moved after : State} {settled : State × Step.RunLog}
    (based : Proofs.Concurrency.Absence.Held ctx.program start) (between : Laws.Step.Between start)
    (unqueued : start.queuedTokens = ∅ ∧ start.transitions = ∅ ∧ Laws.State.IdleTracked start) (seeded : Laws.Step.Seeded Registry.hooks ctx start)
    (keys : ∀ occurrence ∈ start.occurrences, occurrence.id.scope = occurrence.scope)
    (byBody : ∀ {pick : Laws.Step.Pick} (keep : Program → State → Prop), Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites keep →
      Laws.Step.BodyPhases keep pick → keep ctx.program { start with issuing := .ofRoot .input, issueNext := 0 } →
      ∀ next, body { start with issuing := .ofRoot .input, issueNext := 0 } = .ok next → keep ctx.program next)
    (stepped : Step.microStep Registry.hooks ctx (.ofRoot .input) cause element owner body start = .ok moved)
    (held : ((Proofs.Concurrency.Absence.Held ctx.program moved ∧ Laws.Step.Between moved) ∧ Rests ctx moved) ∧ Beside ctx.program moved)
    (settling : Step.settleFrom Registry.hooks ctx fuel bound (.ofRoot .input) start moved = .ok settled)
    (made : Step.orderJournal ctx.program.options.branchSchedule start (.ok settled) = .ok after) : Handed ctx after := by
  have facts := Proofs.State.stateFacts
  have framing := Proofs.Step.registered_framing
  have closing := absent_phases.toClosurePhases
  have extras := beside_extras (ctx := ctx) plain nested
  have over : ∀ program s, Proofs.Concurrency.Absence.Held program s → WellFormed program s := fun _ _ kept => kept.1
  rw [Laws.Step.settleFrom_settle absent_contract closing facts absent_complete framing over based between unqueued seeded byBody stepped] at settling
  have tracked := Laws.Step.first_tracked absent_contract closing facts absent_complete framing over based between unqueued.2.2 byBody stepped settling
  have journalled := Laws.Step.first_journalled absent_contract closing facts absent_complete framing over based between byBody stepped settling
  have last := lane.settle idles ends absent_complete closing extras ready context held settling
  have relative := Proofs.Step.registered_keysAux
  have overKeys : ∀ program s, Proofs.State.KeysAux start program s → WellFormed program s := fun _ _ kept => kept.1
  have movedKeys := Laws.Step.microStep_carries (relative.contract start) (relative.phases start) (relative.pipeline start) framing overKeys
    ⟨over _ _ based, .refl _, keys⟩ between byBody stepped
  have ⟨⟨formed, counted, keyed⟩, _⟩ := Laws.Step.settle_carries (relative.contract start) (relative.phases start) facts (relative.pipeline start) framing overKeys
    _ _ _ _ _ _ movedKeys.1 movedKeys.2 settling
  have batches := last.1.2.batches
  have spec := Laws.Step.orderJournal_spec formed counted batches made
  have quiet := Laws.Step.settle_quiet settling journalled
  have committed := Laws.Step.orderJournal_committed made formed counted batches keyed tracked last.1.1.2.seeded
  have beside := last.2
  refine ⟨fun running => ?_, commit_sorts formed counted batches last.1.2.sorts made, ?_, committed, (Laws.Step.compact_kept spec).batchSignals.trans batches.1,
    Laws.Step.orderJournal_rested framing.offers rfl formed counted batches keyed quiet made⟩
  · have ending := settle_last (fun s => ((Proofs.Concurrency.Absence.Held ctx.program s ∧ Laws.Step.Between s) ∧ Rests ctx s) ∧ Beside ctx.program s)
      (fun log _ before _ held step => lane.moves idles ends absent_complete closing extras held ready (by
        have fired := step.fire (pick := .free); rwa [context log before] at fired))
      (fun _ held => lane.cleared idles ends absent_complete closing extras held) _ _ _ _ _ _ held settling
    rcases ending with stopped | quiet | ⟨before, earlier, rest, ran⟩
    · exact absurd ((Laws.Step.compact_kept spec).status.symm.trans running) stopped
    · exact (lane.commits idles ends absent_complete closing extras last counted quiet made).1
    · have none_ : ∀ item, item ∉ itemList settled.1.openItems := by
        have formedB := rest.1.1.1.1
        rw [context] at ran
        obtain ⟨unrun, unseeded, next, mid, body, absorbed, concluded⟩ := Laws.Step.microStep_ok ran
        cases body
        have framed : Laws.Step.Framed WellFormed { before with issuing := .ofRoot (.idle []), issueNext := 0 } ctx.program
            { before with issuing := .ofRoot (.idle []), issueNext := 0 } :=
          ⟨framing.phases.enterUnit _ _ _ formedB unrun unseeded rest.1.1.2, ⟨rfl, rfl⟩, .refl _, .refl _, .refl _⟩
        have framedE := (framing.body _).endInstance _ ctx.positionLe _ .completed none framed (by simp)
        have still : mid = _ := (Laws.Step.absorb_ok absorbed).resolve_right fun ⟨_, _, _, _, sole, _⟩ => by
          rw [Laws.Step.endInstance_eq] at sole
          dsimp only at sole
          rw [show ∀ s : State, (s.clearInside ctx.positionLe State.root).batchSignals = s.batchSignals from fun _ => by unfold State.clearInside; rfl] at sole
          dsimp only at sole
          rw [rest.1.2.batches.1, List.drop_nil] at sole
          cases sole
        subst still
        refine ends.empties lane.signals.written lane.admits.edge framedE formedB unrun unseeded (fun item inside => ?_) concluded
        exact ended_empty framed.1 item inside
      exact fun item inside => by
        obtain ⟨old, member, -⟩ := Laws.Step.compact_items spec inside
        exact absurd member (none_ old)
  · exact {
      unframed := Proofs.Concurrency.Unframed.kept_phases.runOrder _ _ _ settled.2 beside.unframed counted batches keyed _ made
      unready := fun key scope trigger ordinal queued => by rw [committed.unsignalled] at queued; simp at queued
      once := Proofs.Concurrency.Sole.once_phases.runOrder _ _ _ settled.2 beside.once counted batches keyed _ made
      held := (Laws.Step.phases_held Proofs.Step.phases).runOrder _ _ _ settled.2 beside.held counted batches keyed _ made }

omit lane idles ends plain nested context in
/-- The reset state an input's clock moved: what the walk's opening reads of it. -/
theorem Handed.opened (plain : Proofs.Concurrency.Absence.Plain ctx.program) (nested : Laws.IL.ILNested ctx.program) {before start : State} {at? : Option Nat}
    (handed : Handed ctx before) (clocked : Step.advanceClock at? (reset before) = .ok start) :
    Proofs.Concurrency.Absence.Held ctx.program start ∧ Laws.Step.Between start ∧ Beside ctx.program start ∧ SoleOwners start ∧
      start.draft.offered = start.writes.length ∧ (∀ occurrence ∈ start.occurrences, occurrence.id.scope = occurrence.scope) := by
  have committed := handed.committed
  have beside := (handed.beside.reset committed).clocked clocked
  have between := Laws.Step.advanceClock_between (Laws.Step.reset_between committed) clocked
  have batch : start.batchSignals = [] := by rcases Laws.Step.advanceClock_ok clocked with rfl | ⟨_, rfl⟩ <;> exact handed.unbatched
  exact ⟨beside.unframed.absence, between, beside, ((beside_extras plain nested).stands _ beside batch).owners,
    by rcases Laws.Step.advanceClock_ok clocked with rfl | ⟨_, rfl⟩ <;> rfl,
    by rcases Laws.Step.advanceClock_ok clocked with rfl | ⟨_, rfl⟩ <;> exact committed.keyed⟩

omit idles context in
/-- **An input on a running instance opens its closure at rest** from what the last commit handed on. -/
theorem Lane.enters (inputs : Inputs ctx Registry.hooks) {at? : Option Nat} {cause : Cause}
    {transition : State → Outcome} {before start moved : State}
    (loads : Waits.loads ∨ ∀ next, transition { start with issuing := .ofRoot .input, issueNext := 0 } = .ok next → ∀ item fired, Picked Registry.hooks ctx { start with issuing := .ofRoot .input, issueNext := 0 } item fired →
      item ∈ itemList start.openItems → Step.fireItem Registry.hooks ctx item fired { start with issuing := .ofRoot .input, issueNext := 0 } = .ok next →
        Valued subscriptions ctx item fired { start with issuing := .ofRoot .input, issueNext := 0 }) (handed : Handed ctx before) (running : before.status = .running)
    (runs : Laws.Step.RunsTransition Registry.hooks ctx transition) (clocked : Step.advanceClock at? (reset before) = .ok start)
    (stepped : Step.microStep Registry.hooks ctx (.ofRoot .input) cause none State.root transition start = .ok moved) :
    ((Proofs.Concurrency.Absence.Held ctx.program moved ∧ Laws.Step.Between moved) ∧ Rests ctx moved) ∧ Beside ctx.program moved := by
  obtain ⟨based, between, beside, sole, drained, keys⟩ := handed.opened plain nested clocked
  have first := Laws.Step.reset_inputStart handed.committed handed.rested clocked
  have byBody : ∀ {pick : Laws.Step.Pick} (keep : Program → State → Prop), Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites keep →
      Laws.Step.BodyPhases keep pick → keep ctx.program { start with issuing := .ofRoot .input, issueNext := 0 } →
      ∀ next, transition { start with issuing := .ofRoot .input, issueNext := 0 } = .ok next → keep ctx.program next :=
    fun _ keeps keepPhases kept _ transitioned => Laws.Step.transition_keeps keeps keepPhases runs kept first transitioned
  have rests := lane.input ends absent_complete absent_phases.toClosurePhases inputs runs (before := reset before) loads
    ((handed.settled running).same rfl rfl rfl rfl rfl fun _ inside => inside) (handed.sorts.same rfl rfl rfl rfl)
    (Laws.Step.advanceClock_ok clocked) based between first drained sole stepped
  exact ⟨rests, beside.opens plain between byBody stepped⟩

/-- **An input on a running instance hands on what it was handed.** -/
theorem Lane.takes (loads : Waits.loads) (ready : Waits.loads → Waits.carries) (inputs : Inputs ctx Registry.hooks) {input : Input} {transition : State → Outcome} {before after : State} (handed : Handed ctx before)
    (runs : Laws.Step.RunsTransition Registry.hooks ctx transition) (ran : Step.onRunning Registry.hooks ctx input (some before) transition = .ok after) :
    Handed ctx after := by
  obtain ⟨state, start, moved, settled, present, running, clocked, stepped, settling, made⟩ := Laws.Step.onRunning_ok ran
  cases present
  obtain ⟨based, between, beside, sole, drained, keys⟩ := handed.opened plain nested clocked
  have committed := handed.committed
  have first := Laws.Step.reset_inputStart committed handed.rested clocked
  have framing := Proofs.Step.registered_framing
  have byBody : ∀ {pick : Laws.Step.Pick} (keep : Program → State → Prop), Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites keep →
      Laws.Step.BodyPhases keep pick → keep ctx.program { start with issuing := .ofRoot .input, issueNext := 0 } →
      ∀ next, transition { start with issuing := .ofRoot .input, issueNext := 0 } = .ok next → keep ctx.program next :=
    fun _ keeps keepPhases kept _ transitioned => Laws.Step.transition_keeps keeps keepPhases runs kept first transitioned
  have seeded := Laws.Step.rested_seeded (ctx := ctx) framing.offers rfl
    (Laws.Step.tagged_of_covers (handed.beside.once.1).parkedIndexed) committed.keyed running handed.rested clocked
  exact lane.hands idles ends plain nested context ready based between (Laws.Step.reset_unqueued committed clocked) seeded keys byBody stepped
    (lane.enters ends plain nested inputs (.inl loads) handed running runs clocked stepped) settling made

omit idles nested context in
/-- **A new instance opens its closure at rest.** -/
theorem Lane.enters_start (roots : Roots ctx Registry.hooks) {payload : StartInput} {variables : List (String × Value)} {element : ElementId}
    {trigger : StartTrigger} {start moved : State}
    (clocked : Step.advanceClock payload.atMs ((State.initial payload.instanceId variables payload.businessKey).queueBatch (.ofRoot .seed)) = .ok start)
    (stepped : Step.microStep Registry.hooks ctx (.ofRoot .input) (.input .start) (some element) State.root (Step.beginRoot Registry.hooks ctx element trigger) start = .ok moved) :
    ((Proofs.Concurrency.Absence.Held ctx.program moved ∧ Laws.Step.Between moved) ∧ Rests ctx moved) ∧ Beside ctx.program moved := by
  have beside := (Beside.fresh (program := ctx.program) payload.instanceId variables payload.businessKey).clocked clocked
  have between := Laws.Step.advanceClock_between (Proofs.State.initial_between payload.instanceId variables payload.businessKey).1 clocked
  obtain ⟨empty, bare, drained, unheld, sorts⟩ := fresh_bare (ctx := ctx) _ _ _ clocked
  exact ⟨lane.began ends absent_complete absent_phases.toClosurePhases roots beside.unframed.absence between empty bare drained sorts unheld stepped,
    beside.opens plain between (fun _ keeps keepPhases kept _ begun => Laws.Step.beginRoot_keeps keeps keepPhases Proofs.State.stateFacts kept begun) stepped⟩

/-- **A new instance hands the next input a state that has all of it.** -/
theorem Lane.starts_handed (ready : Waits.loads → Waits.carries) (roots : Roots ctx Registry.hooks) {payload : StartInput} {variables : List (String × Value)} {element : ElementId} {trigger : StartTrigger}
    {start moved after : State} {settled : State × Step.RunLog} {fuel bound : Nat}
    (clocked : Step.advanceClock payload.atMs ((State.initial payload.instanceId variables payload.businessKey).queueBatch (.ofRoot .seed)) = .ok start)
    (stepped : Step.microStep Registry.hooks ctx (.ofRoot .input) (.input .start) (some element) State.root (Step.beginRoot Registry.hooks ctx element trigger) start = .ok moved)
    (settling : Step.settleFrom Registry.hooks ctx fuel bound (.ofRoot .input) start moved = .ok settled)
    (made : Step.orderJournal ctx.program.options.branchSchedule start (.ok settled) = .ok after) : Handed ctx after := by
  have facts := Proofs.State.stateFacts
  have beside := (Beside.fresh (program := ctx.program) payload.instanceId variables payload.businessKey).clocked clocked
  have fresh := Proofs.State.initial_between payload.instanceId variables payload.businessKey
  have between := Laws.Step.advanceClock_between fresh.1 clocked
  have byBody : ∀ {pick : Laws.Step.Pick} (keep : Program → State → Prop), Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites keep →
      Laws.Step.BodyPhases keep pick → keep ctx.program { start with issuing := .ofRoot .input, issueNext := 0 } →
      ∀ next, Step.beginRoot Registry.hooks ctx element trigger { start with issuing := .ofRoot .input, issueNext := 0 } = .ok next → keep ctx.program next :=
    fun _ keeps keepPhases kept _ begun => Laws.Step.beginRoot_keeps keeps keepPhases facts kept begun
  exact lane.hands idles ends plain nested context ready beside.unframed.absence between (Laws.Step.initial_unqueued clocked) (Laws.Step.initial_seeded clocked)
    (by rcases Laws.Step.advanceClock_ok clocked with rfl | ⟨_, rfl⟩ <;> exact fresh.2) byBody stepped
    (lane.enters_start ends plain roots clocked stepped) settling made

end Input

/-! ## From admission to what the walk assumes -/

section Wiring

open Kernel.Laws.AdmissionRegistry (StageOne)
open Kernel.Laws.Admission.Subscriptions (Read)

/-- A context the interpreter builds over the registered hooks for a program of stage one: whose catches, starts and Simple Booleans it answers. -/
structure Wired (ctx : Ctx) : Prop where
  stage : StageOne ctx.program
  catches : ctx.catches = Feature.Subscriptions.catches
  eventStart : ctx.eventStart = fun payload => (Feature.Scopes.eventStart payload).map fun (start, declared) =>
    (start, Feature.Subscriptions.startInterrupts start declared)
  boolean : ∀ context body, ctx.evaluate context (.simpleBoolean body) = .value (.bool (Feature.Data.simpleBoolean context.variables body))
  literal : ∀ context value, ctx.evaluate context (.literal value) = .value value
  declared : Laws.Hooks.Declared ctx

/-- Data's evaluators with fixed answers read the names a text declares alone. -/
theorem declared_answered {answers : Answers} (evaluates : ctx.evaluate = fun reads => Feature.Data.evaluate { reads with answers })
    (constructs : ctx.construct = fun reads => Feature.Data.construct Feature.Data.evaluate { reads with answers }) : Laws.Hooks.Declared ctx :=
  ⟨fun {context _ _} same => by rw [evaluates]; exact Laws.Data.evaluate_reads (context := { context with answers }) same,
    fun {context _ _} same => by rw [constructs]; exact Laws.Data.construct_reads (context := { context with answers }) same⟩

/-- Every context an input's closure runs in is one. -/
theorem wired_input {program : Program} (stage : StageOne program) {before : Option State} {input : Input} :
    Wired (Laws.Step.inputCtx Registry.hooks program before input) where
  stage := by rw [Laws.Step.inputCtx_program]; exact stage
  catches := by rw [(Laws.Step.inputCtx_queries ..).1, Laws.Registry.hooks_catches]
  eventStart := by rw [(Laws.Step.inputCtx_queries ..).2, Laws.Registry.hooks_eventStart]
  boolean context body := by
    have kept : ∀ (ctx : Ctx) chain resumed, (Step.withTakeOrder ctx before chain resumed).evaluate = ctx.evaluate := fun ctx chain resumed => by
      obtain ⟨_, same⟩ := Laws.Step.withTakeOrder_cases ctx before chain resumed
      rw [same]
    cases input <;> simp only [Laws.Step.inputCtx, kept, Step.issuerContext, Step.context, Registry.hooks, Feature.Data.evaluate]
  literal context value := by
    have kept : ∀ (ctx : Ctx) chain resumed, (Step.withTakeOrder ctx before chain resumed).evaluate = ctx.evaluate := fun ctx chain resumed => by
      obtain ⟨_, same⟩ := Laws.Step.withTakeOrder_cases ctx before chain resumed
      rw [same]
    cases input <;> simp only [Laws.Step.inputCtx, kept, Step.issuerContext, Step.context, Registry.hooks, Feature.Data.evaluate]
  declared := by
    have evaluates : ∀ (ctx : Ctx) chain resumed, (Step.withTakeOrder ctx before chain resumed).evaluate = ctx.evaluate := fun ctx chain resumed => by
      obtain ⟨_, same⟩ := Laws.Step.withTakeOrder_cases ctx before chain resumed
      rw [same]
    have constructs : ∀ (ctx : Ctx) chain resumed, (Step.withTakeOrder ctx before chain resumed).construct = ctx.construct := fun ctx chain resumed => by
      obtain ⟨_, same⟩ := Laws.Step.withTakeOrder_cases ctx before chain resumed
      rw [same]
    refine declared_answered (answers := Step.inputAnswers input) ?_ ?_ <;> cases input <;>
      simp only [Laws.Step.inputCtx, evaluates, constructs, Step.issuerContext, Step.context, Registry.hooks]

/-- Inputs are unavailable only by a Data Association whose source fails. -/
theorem unavailable_mapping {context : EvalContext} {mappings : List Mapping} (unavailable : ctx.evaluateMappings context mappings = .ok none) :
    ∃ mapping ∈ mappings, mapping.dialect = .dataAssociation ∧ ∃ code, ctx.evaluateSource context mapping.source = .failure code := by
  unfold Ctx.evaluateMappings Ctx.evaluateMappingsWith at unavailable
  obtain ⟨⟨made, available⟩, folded, unavailable⟩ := Laws.ok_bind unavailable
  dsimp only at unavailable
  split at unavailable
  · cases unavailable
  rename_i missing
  have walk : ∀ (rest : List Mapping) (start : List (String × Value) × Bool), (∀ mapping ∈ rest, mapping ∈ mappings) → start.2 = true →
      rest.foldlM (init := start) (fun (made, available) mapping =>
        match ctx.evaluateSource context mapping.source with
        | .value value => .ok (made ++ [(mapping.target, value)], available)
        | .unsupported code => .error (.unsupported code)
        | .request request => .error (.request request)
        | .failure code =>
          match mapping.dialect with
          | .dataAssociation => .ok (made, false)
          | .ioParameter => .error (.rolledBack code)
          | .callVariable => .ok (made ++ [(mapping.target, .null .untyped)], available)) = Except.ok (ε := Failure) (made, available) →
      ∃ mapping ∈ mappings, mapping.dialect = .dataAssociation ∧ ∃ code, ctx.evaluateSource context mapping.source = .failure code := by
    intro rest
    induction rest with
    | nil => intro start _ open_ ran; cases ran; exact absurd open_ missing
    | cons mapping rest ih =>
      intro start within open_ ran
      rw [List.foldlM_cons] at ran
      obtain ⟨next, stepped, ran⟩ := Laws.ok_bind ran
      have later := fun {next : List (String × Value) × Bool} (still : next.2 = true) ran => ih next (fun other inside => within other (.tail _ inside)) still ran
      dsimp only at stepped
      split at stepped
      · cases stepped; exact later (by exact open_) ran
      · cases stepped
      · cases stepped
      · split at stepped
        · exact ⟨mapping, within _ (.head _), ‹_›, _, ‹_›⟩
        · cases stepped
        · cases stepped; exact later (by exact open_) ran
  exact walk mappings ([], true) (fun _ inside => inside) rfl folded

theorem event_of {element : Element} {header : Header} {payload : EventPayload} (typed : element.event? = some (header, payload)) :
    element = .event header payload := by
  cases element <;> simp_all [Element.event?]

theorem catch_of {payload : EventPayload} {subscription : Subscription} (caught : payload.catch? = some subscription) :
    payload.role = .catch subscription := by
  unfold EventPayload.catch? at caught
  split at caught <;> simp_all

theorem kind_of {payload : ScopePayload} {start : Subscription} {declared : Bool} (starts : Feature.Scopes.eventStart payload = some (start, declared)) :
    payload.kind.start? = some start := by
  unfold Feature.Scopes.eventStart at starts
  split at starts
  · rename_i kind
    rw [kind]; cases starts; rfl
  · cases starts
  · cases starts

variable (wired : Wired ctx)
include wired

theorem Wired.options : ctx.program.options = Laws.Admission.Profile.standards ctx.program.options :=
  Laws.AdmissionRegistry.standards_of_admit wired.stage.admitted wired.stage.invariant

theorem Wired.edge : ctx.program.options.conditionalRetrigger = .edge := by rw [wired.options]; rfl

theorem Wired.reads {element : Element} (member : element ∈ ctx.program.elements) :
    (∀ envelope, element.envelope? = some envelope → ∀ boundary ∈ envelope.boundaries, Read ctx.program.options boundary.subscription) ∧
    (∀ header payload subscription, element.event? = some (header, payload) → payload.catch? = some subscription → Read ctx.program.options subscription) ∧
    ∀ header payload start, element.scope? = some (header, payload) → payload.kind.start? = some start → Read ctx.program.options start :=
  Laws.AdmissionRegistry.read_of_admit wired.stage.admitted Laws.Step.envelope?_some event_of catch_of Laws.Step.scope?_some Laws.Step.start?_some
    Laws.Scopes.eventSubProcess_of_start? member

/-- A started scope's subscription is the one its kind carries. -/
theorem Wired.starts {payload : ScopePayload} {start : Subscription × Bool} (starts : ctx.eventStart payload = some start) :
    payload.kind.start? = some start.1 := by
  rw [wired.eventStart] at starts
  obtain ⟨⟨carried, declared⟩, scoped_, rfl⟩ := Option.map_eq_some_iff.mp starts
  exact kind_of scoped_

/-- **Every subscription the walk looks up by an element is one admission read.** -/
theorem Wired.subscribed {element : ElementId} {subscription : Subscription} (found : Kernel.subscription? ctx element = some subscription) :
    Read ctx.program.options subscription := by
  unfold Kernel.subscription? at found
  split at found
  · rename_i host boundary located
    cases found
    obtain ⟨member, envelope, has, inside, -⟩ := Laws.IL.boundary?_declared located
    exact (wired.reads member).1 envelope has boundary inside
  · dsimp only at found
    rw [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_some_iff] at found
    rcases found with caught | ⟨-, started⟩
    · obtain ⟨⟨header, payload⟩, evented, caught⟩ := Option.bind_eq_some_iff.mp caught
      obtain ⟨host, located, evented⟩ := Option.bind_eq_some_iff.mp evented
      exact (wired.reads (Laws.IL.element?_mem located)).2.1 header payload _ evented caught
    · obtain ⟨⟨header, payload⟩, scope, started⟩ := Option.bind_eq_some_iff.mp started
      obtain ⟨host, located, scope⟩ := Option.bind_eq_some_iff.mp scope
      obtain ⟨parent, -, located⟩ := Option.bind_eq_some_iff.mp located
      obtain ⟨start, starts, rfl⟩ := Option.map_eq_some_iff.mp started
      exact (wired.reads (Laws.IL.element?_mem located)).2.2 header payload _ scope (wired.starts starts)

theorem Wired.condition {element : ElementId} {trigger : ConditionTrigger} (found : conditionOf? ctx element = some trigger) :
    (trigger.variableName = none ∧ trigger.variableEvents = []) ∧ ∃ body, trigger.condition = .simpleBoolean body := by
  obtain ⟨subscription, subscribed, conditional⟩ := Option.bind_eq_some_iff.mp found
  have read := wired.subscribed subscribed
  have plain := read.unfiltered wired.edge _ conditional
  exact ⟨⟨Option.isNone_iff_eq_none.mp plain.1, List.isEmpty_iff.mp plain.2⟩, read.boolean (by rw [wired.options]; rfl) _ conditional⟩

/-- A catch admission read writes nothing: no catch variable is admitted (`event.catchVariable`). -/
theorem Wired.silent {subscription : Subscription} (read : Read ctx.program.options subscription) : Silent ctx subscription.trigger := by
  intro raised caught found
  have refused : ctx.program.options.errorCatchVariables = .refused := by rw [wired.options]; rfl
  rw [wired.catches] at found
  unfold Feature.Subscriptions.catches at found
  split at found
  · rename_i catcher kind
    obtain ⟨⟨code, message⟩, -, ranked⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨rank, -, made⟩ := Option.bind_eq_some_iff.mp ranked
    cases made
    simp only [(read.uncoded refused _ kind).1, (read.uncoded refused _ kind).2, Feature.Subscriptions.caughtVariable, Option.toList_none, List.map_nil,
      List.append_nil]
  · rename_i catcher kind
    obtain ⟨code, -, ranked⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨rank, -, made⟩ := Option.bind_eq_some_iff.mp ranked
    cases made
    simp only [read.unescalated refused _ kind, Feature.Subscriptions.caughtVariable, Option.toList_none, List.map_nil]
  · split at found
    · cases found; rfl
    · cases found
  all_goals cases found

omit wired in
theorem activity_member {id : ElementId} {header : Header} {payload : ActivityPayload} (found : (ctx.program.element? id).bind (·.activity?) = some (header, payload)) :
    Element.activity header payload ∈ ctx.program.elements := by
  obtain ⟨element, located, typed⟩ := Option.bind_eq_some_iff.mp found
  exact Laws.Step.activity?_some typed ▸ Laws.IL.element?_mem located

/-- **What the walk asks of admission holds of every program of stage one.** -/
theorem Wired.admits : Admits ctx where
  edge := wired.edge
  plain := ⟨fun _ _ found => (wired.condition found).1, wired.declared⟩
  apart := {
    ids := (Laws.Admission.Flow.ids_of_references (Laws.AdmissionRegistry.references_of_admit wired.stage.admitted)).1
    listed := fun _ => Laws.Admission.Scopes.membership_nodup (Laws.AdmissionRegistry.membership_of_admit wired.stage.admitted) }
  unbound id located := by
    cases found : ctx.program.boundary? id with
    | none => rfl
    | some pair =>
      obtain ⟨member, envelope, has, inside, named⟩ := Laws.IL.boundary?_declared (host := pair.1) (boundary := pair.2) found
      have absent := (Laws.Admission.Flow.ids_of_references (Laws.AdmissionRegistry.references_of_admit wired.stage.admitted)).2.2 _ member _ has _ inside
      rw [named] at absent; rw [absent] at located; cases located
  unmapped id header payload found framed := by
    unfold Feature.Work.instanceFrames at framed
    simp only [Bool.and_eq_true] at framed
    exact Laws.AdmissionRegistry.loopInputs_of_admit wired.stage.admitted wired.stage.invariant (activity_member found) framed.1.1
  named := (Laws.AdmissionRegistry.canonical_of_admit wired.stage.admitted).element
  unpropertied id header payload found task isUser := Laws.AdmissionRegistry.unpropertied_of_admit wired.stage.admitted (activity_member found) isUser
  unmarked id stands terminates := by
    obtain ⟨header, payload, found, role⟩ := terminates
    obtain ⟨element, located, evented⟩ := Option.bind_eq_some_iff.mp found
    rw [located, Option.any_some] at stands
    exact Laws.AdmissionRegistry.unterminated_of_admit wired.stage.admitted Laws.Step.marks_of_event (Laws.IL.element?_mem located) stands evented
      (by simp only [EventPayload.throw?, role])
  ordered := wired.stage.invariant
  uncounted := by rw [wired.options]; rfl
  unstood process listed start found := by
    rw [Laws.IL.calledStart?_eq] at found
    obtain ⟨child, inside, picked⟩ := List.exists_of_findSome?_eq_some found
    obtain ⟨⟨header, payload⟩, typed, picked⟩ := Option.bind_eq_some_iff.mp picked
    dsimp only at picked
    split at picked
    · cases picked
      obtain ⟨id, lists, located⟩ := Laws.IL.mem_processChildren_found inside
      have parentless := Laws.Admission.Scopes.membership_called (Laws.AdmissionRegistry.membership_of_admit wired.stage.admitted) listed lists located
      have named := Laws.IL.element?_header located
      cases Laws.Step.start?_some typed
      have unmarked := Laws.AdmissionRegistry.calledUnstood_of_admit wired.stage.admitted listed (Laws.IL.element?_mem located) parentless
        (by rw [show start.id = id from named]; exact lists)
      unfold Program.startStands
      rw [show start.id = id from named, located, Option.any_some, typed, Option.any_some]
      exact unmarked
    · cases picked

theorem Wired.raises : Raises ctx Registry.propagationHooks where
  mapped := by simp only [Registry.propagationHooks]
  drops := by simp only [Registry.propagationHooks]
  unmapped := by rw [wired.options]; rfl
  uncalled := by rw [wired.options]; rfl
  undetoured := by rw [wired.options]; rfl
  contained := by unfold Feature.Propagation.propagatesFromHandler; rw [wired.options]; rfl
  boundaries element boundary inside := by
    unfold Feature.Propagation.boundariesOf at inside
    cases found : (ctx.program.element? element).bind (·.envelope?) with
    | none => rw [found] at inside; cases inside
    | some envelope =>
      rw [found] at inside
      obtain ⟨host, located, has⟩ := Option.bind_eq_some_iff.mp found
      have member := Laws.IL.element?_mem located
      exact ⟨Laws.AdmissionRegistry.boundaryMarks_of_admit wired.stage.admitted member has _ inside, wired.silent ((wired.reads member).1 _ has _ inside)⟩
  starts state occurrence start inside := by
    unfold Feature.Propagation.eventSubProcesses Feature.Propagation.startsOf at inside
    obtain ⟨child, among, made⟩ := List.mem_filterMap.mp inside
    obtain ⟨⟨header, payload⟩, scope, made⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨began, starts, rfl⟩ := Option.map_eq_some_iff.mp made
    have member : child ∈ ctx.program.elements := by
      rcases Laws.State.childrenOf_mem among with ⟨_, _, listed⟩ | ⟨_, listed⟩
      · exact Laws.IL.mem_processChildren listed
      · exact Laws.IL.mem_children listed
    exact wired.silent ((wired.reads member).2.2 _ _ _ scope (wired.starts starts))

omit wired in
theorem signals_registered (bare : ctx.program.options.signalPayload = .none) : Signals ctx Registry.hooks Registry.subscriptionsHooks Registry.workHooks Registry.propagationHooks where
  trigger := Laws.Registry.hooks_trigger
  flow := Laws.Registry.subscriptionsHooks_standBefore
  activities := Laws.Registry.hooks_triggerActivity
  raise := by simp only [Registry.hooks]
  written := Laws.Registry.hooks_written
  remove := Laws.Registry.hooks_removeVariables
  bare := bare

theorem Wired.mute (event : ListenerEvent) (root : ScopeOccurrenceId) (s : State) : Registry.hooks.processListen ctx event root s = .ok s := by
  have unheard := Laws.AdmissionRegistry.unheard_of_admit wired.stage.admitted
  rw [Laws.Registry.hooks_processListen]
  exact Laws.Listeners.processListen_silent unheard.1 unheard.2

theorem Wired.begins : Begins ctx Registry.hooks Registry.workHooks where
  openBegun := Laws.Registry.hooks_openBegun
  evaluateRoot := Laws.Registry.hooks_evaluateRoot
  arriveStart := Laws.Registry.hooks_arriveStart
  enterActivity := Laws.Registry.hooks_enterActivity
  openTimers := Laws.Registry.hooks_openTimers
  behaveActivity := Laws.Registry.hooks_behaveActivity
  openCalled := Laws.Registry.workHooks_openCalled
  opensArms := Laws.Registry.hooks_opensArms
  arriveGateway := Laws.Registry.hooks_arriveGateway
  arriveLink := Laws.Registry.hooks_arriveLink
  enterEvent := Laws.Registry.hooks_enterEvent
  openCatch := Laws.Registry.hooks_openCatch
  behaveCatch := Laws.Registry.hooks_behaveCatch
  enterSubProcess := Laws.Registry.hooks_enterSubProcess
  behaveSubProcess := Laws.Registry.hooks_behaveSubProcess
  standBefore := Laws.Registry.hooks_standBefore
  enterBody := Laws.Registry.hooks_enterBody
  behaveBody := Laws.Registry.hooks_behaveBody
  arriveThrow := Laws.Registry.hooks_arriveThrow
  unheard := wired.mute

theorem Wired.pipeline : Pipeline Registry.hooks ctx where
  leave := Laws.Registry.hooks_leave
  begun := Laws.Registry.hooks_evaluateBegun
  taken := Laws.Registry.hooks_evaluateTaken
  write := Laws.Registry.hooks_writeOutputs
  completed := Laws.Registry.hooks_completed
  outflow := Laws.Registry.hooks_outflow
  instanceCompleted := Laws.Registry.hooks_instanceCompleted
  instanceEnded := Laws.Registry.hooks_instanceEnded
  handlerCompleted := Laws.Registry.hooks_handlerCompleted
  handlerEnded := Laws.Registry.hooks_handlerEnded
  silent _ _ _ _ := by rw [Laws.Registry.hooks_listen]; exact Laws.Listeners.listen_silent (Laws.AdmissionRegistry.silent_of_admit wired.stage.admitted)

theorem Wired.idles : Idles ctx Registry.hooks Registry.workHooks where
  scope := Laws.Registry.hooks_completeScope
  call := Laws.Registry.hooks_completeCall
  body := Laws.Registry.hooks_completeBody
  unlistened process listed event root s t ran := by
    rw [Laws.Registry.workHooks_calledListen] at ran
    unfold Feature.Listeners.calledListen Feature.Listeners.listenProcess at ran
    simp only [(Laws.AdmissionRegistry.unheard_of_admit wired.stage.admitted).2 process listed, List.filter_nil, Feature.Listeners.runAt] at ran
    exact (Except.ok.inj ran).symm
  untaken flow scope source s taken listened ran := by
    rw [Laws.Registry.hooks_take, Laws.Listeners.take_silent (Laws.AdmissionRegistry.takeSilent_of_admit wired.stage.admitted)] at ran
    cases ran; exact ⟨rfl, rfl⟩

theorem Wired.concludes : Concludes Registry.hooks Proofs.Step.registeredWrites ctx where
  uncalled _ _ _ ran := by
    rw [Laws.Registry.hooks_cancelled] at ran
    refine Laws.Listeners.cancelledEnds_silent (Laws.AdmissionRegistry.silent_of_admit wired.stage.admitted) (fun element process called => ?_) ran
    obtain ⟨_, _, resolved⟩ := Laws.Registry.listenersHooks_calledProcess called
    exact (Laws.AdmissionRegistry.unheard_of_admit wired.stage.admitted).2 _ (Laws.Work.calledProcess_mem resolved)
  unheard _ _ _ _ ran := by rw [wired.mute] at ran; exact (Except.ok.inj ran).symm
  framing := Proofs.Step.registered_framing

theorem Wired.inputs : Inputs ctx Registry.hooks where
  user := Laws.Registry.hooks_completeUserTask
  update := Laws.Registry.hooks_updateUserTask
  effect := Laws.Registry.hooks_effectResult
  retry := Laws.Registry.hooks_retryIncident
  retries := Laws.Registry.hooks_setJobRetries
  cancel := Laws.Registry.hooks_cancelIncidentProcess
  localValues := by rw [wired.options]; rfl
  submission := by rw [wired.options]; rfl
  failure := by rw [wired.options]; rfl
  unmapped := by rw [wired.options]; rfl
  unscripted id header payload found := by
    have unscripted := (Laws.AdmissionRegistry.work_of_admit wired.stage.admitted wired.stage.invariant (activity_member found)).1
    cases kind : payload.work with
    | script work => exact absurd kind (unscripted work)
    | _ => unfold Work.reader?; rfl
  undefined id header payload found declared named := by
    obtain ⟨work, service, named⟩ := Option.bind_eq_some_iff.mp named
    have kind : payload.work = .service work := by
      unfold Work.service? at service
      split at service <;> simp_all
    exact (Laws.AdmissionRegistry.work_of_admit wired.stage.admitted wired.stage.invariant (activity_member found)).2 work kind declared named
  delivered := Laws.Registry.hooks_delivered
  mapped := by rw [wired.options]; rfl
  unheld element header payload scope subscription interrupting start outputs := by
    intro header' payload' again context unavailable
    rw [scope] at again; cases again
    obtain ⟨mapping, inside, associates, code, failed⟩ := unavailable_mapping unavailable
    obtain ⟨found, located, typed⟩ := Option.bind_eq_some_iff.mp scope
    have member := Laws.IL.element?_mem located
    have shaped := Laws.Step.scope?_some typed
    obtain ⟨body, source, reads⟩ := Laws.AdmissionRegistry.scopeAssociation_of_admit wired.stage.admitted wired.stage.invariant (shaped ▸ member) inside associates
    rw [source, Laws.Hooks.evaluateSource_expression] at failed
    rcases reads with ⟨name, rfl⟩ | ⟨condition, rfl⟩ | ⟨value, rfl⟩
    · have silent := Laws.AdmissionRegistry.heldSilent_of_admit wired.stage.admitted wired.stage.invariant member
        ⟨by rw [shaped]; rfl, .inl ⟨mapping, .inl (by rw [shaped]; exact inside), associates, .inr (by rw [source, Laws.IL.variableSource_names]; nofun)⟩⟩ typed (wired.starts start)
      exact outputs (Laws.IL.outputs_of_catchWrites silent)
    · rw [wired.boolean] at failed; cases failed
    · rw [wired.literal] at failed; cases failed
  timeless element trigger found context atMs := by
    obtain ⟨body, condition⟩ := (wired.condition found).2
    rw [condition, wired.boolean, wired.boolean]

theorem Wired.roots : Roots ctx Registry.hooks where
  openRoot := Laws.Registry.hooks_openRoot
  unarmed start stands child among id starts := by
    cases conditional : conditionOf? ctx id with
    | none => rfl
    | some trigger =>
      exfalso
      obtain ⟨header, payload, triggered, scope, began, begins⟩ := starts
      have rooted := stands
      unfold Program.standingStart? at rooted
      obtain ⟨own, rootStart⟩ := Option.isSome_iff_exists.mp rooted
      obtain ⟨element, inside, picked⟩ := List.exists_of_findSome?_eq_some (Option.eq_some_of_filter_eq_some rootStart)
      obtain ⟨⟨own, carried⟩, typed, picked⟩ := Option.bind_eq_some_iff.mp picked
      dsimp only at picked
      split at picked
      case isFalse => cases picked
      rename_i named
      have shape := Laws.Step.start?_some typed
      have named : element.header.id = start := by rw [shape]; exact beq_iff_eq.mp named
      have placed := List.mem_filter.mp inside
      simp only [Option.isNone_none, Bool.true_and, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at placed
      have subscribed : Kernel.subscription? ctx id = some triggered.1 := by
        obtain ⟨event, below, called, under⟩ := Laws.Subscriptions.startEvent_under begins
        have located : ctx.program.element? id = some event := called ▸ wired.admits.named event below
        have around : ctx.program.element? header.id = some child := by
          have self := wired.admits.named child (Laws.IL.mem_children among)
          rwa [show child.header = header by rw [Laws.Step.scope?_some scope]; rfl] at self
        have unhosted := wired.admits.unbound id (by rw [located]; rfl)
        obtain ⟨⟨own, carried⟩, starting, parent⟩ := Option.bind_eq_some_iff.mp under
        have uncaught : event.event? = none := by rw [Laws.Step.start?_some starting]; rfl
        unfold Kernel.subscription?
        simp only [unhosted, located, Option.bind_some, uncaught, Option.bind_none, starting, show own.parent = some header.id from parent, around, scope,
          began, Option.map_some]
        rfl
      refine Laws.AdmissionRegistry.unarmed_of_admit wired.stage.admitted wired.stage.invariant placed.1 (by unfold Laws.Flow.DefersArming; rw [named]; exact stands)
        (.enters child) (.root ⟨by rw [typed]; rfl, placed.2.1, placed.2.2⟩ (subscription := triggered.1) ?_ ⟨header, payload, scope, wired.starts began⟩ ?_)
      · unfold Program.siblings
        rw [placed.2.1]
        have none_ : ctx.program.processes.find? (·.children.contains element.header.id) = none := by
          have out := placed.2.2
          unfold Program.inCalledProcess at out
          rw [List.find?_eq_none]; exact fun process listed holds => by
            rw [List.any_eq_false] at out; exact out process listed holds
        rw [none_]; exact among
      · unfold Laws.Flow.Conditional
        rw [conditionOf?, subscribed, Option.bind_some] at conditional
        rw [conditional]; rfl

omit wired in
theorem lawful : Lawful ctx Laws.State.Settled where
  work := Proofs.Step.registeredOps_wellFormed.work _
  scopes := Proofs.Step.registeredOps_wellFormed.scopes _
  flow := Proofs.Step.registeredOps_wellFormed.flow _
  join := Proofs.Step.registeredOps_wellFormed.join _
  ends formed settled := endable_of formed settled.1 settled.2.1
  starts := Proofs.Step.registeredOps_wellFormed.starts _
  propagation := Proofs.Step.registeredOps_wellFormed.propagation _
  multi := (Proofs.Step.registeredOps_wellFormed.multiInstance _).toMultiInstanceOps

theorem Wired.plain : Proofs.Concurrency.Absence.Plain ctx.program :=
  Proofs.Concurrency.Absence.plain_of wired.stage.uncompensated (by rw [wired.options]; intro same; cases same)

theorem Wired.nested : Laws.IL.ILNested ctx.program :=
  Laws.AdmissionRegistry.ilNested_of_admit wired.stage.admitted fun _ => Laws.Step.activity?_scope?

/-- **The walk's premises hold of the registered hooks and every program of stage one.** -/
theorem Wired.lane : Lane ctx Proofs.Concurrency.Absence.Held .free Registry.hooks Proofs.Step.registeredWrites Registry.workHooks Registry.subscriptionsHooks
    Registry.propagationHooks Laws.State.Settled where
  implies _ _ held := held.1
  phases := Proofs.Concurrency.Absence.absent_phases.toClosurePhases.toBodyPhases
  pipes := Proofs.Concurrency.Absence.absent_pipeline Proofs.Step.pipelinePhases
  contract := Proofs.Concurrency.Absence.absent_contract
  pipeline := wired.pipeline
  begins := wired.begins
  signals := signals_registered (by rw [wired.options]; rfl)
  admits := wired.admits
  raises := wired.raises
  laws := lawful
  unheld _ held scope := Proofs.Concurrency.Absence.no_holder held.1 (held.2 wired.plain) scope

end Wiring

/-! ## Every committed input of every program of stage one -/

end Moded

section Final

local instance : Waits := .all

open Kernel.Laws.AdmissionRegistry (StageOne)

/-- Two contexts one program's inputs run in look up the same conditions. -/
theorem Wired.sameCondition {ctx' : Ctx} (wired : Wired ctx) (wired' : Wired ctx') (same : ctx'.program = ctx.program) (id : ElementId) :
    conditionOf? ctx' id = conditionOf? ctx id := by
  unfold conditionOf? Kernel.subscription?
  rw [same, wired'.eventStart, wired.eventStart]

theorem sorts_across {ctx' : Ctx} (program : ctx'.program = ctx.program) (starts : ctx'.eventStart = ctx.eventStart)
    (quiet : allSignals s = []) (sorts : Sorts ctx s) : Sorts ctx' s where
  signals signal inside := by rw [quiet] at inside; cases inside
  stood item inside detail job reruns := by
    unfold Terminates; rw [program]; exact sorts.stood item inside detail job reruns
  undeferred := sorts.undeferred
  starts item inside site := by
    obtain ⟨child, member, header, payload, triggered, scope, began, begins⟩ := sorts.starts item inside site
    exact ⟨child, program ▸ member, header, payload, triggered, scope, by rw [starts]; exact began, by unfold startEvent? at begins ⊢; rw [program]; exact begins⟩
  single := sorts.single
  unhung := sorts.unhung
  lasting := sorts.lasting
  silent := sorts.silent

/-- **What one input hands on, the next one takes in its own context**: a committed state queues nothing, so its conditions are accurate, and
an admitted condition reads variables alone, whoever issues the input that reads it. -/
theorem Handed.across {ctx' : Ctx} (wired : Wired ctx) (wired' : Wired ctx') (same : ctx'.program = ctx.program) (handed : Handed ctx s) :
    Handed ctx' s := by
  have quiet : allSignals s = [] := by
    simp only [allSignals, handed.committed.unsignalled, handed.unbatched]; rfl
  refine ⟨fun running item inside trigger condition => .inl ?_, sorts_across same (by rw [wired.eventStart, wired'.eventStart]) quiet handed.sorts,
    same ▸ handed.beside, handed.committed, handed.unbatched, same ▸ handed.rested⟩
  have condition : conditionOf? ctx item.element = some trigger := by rw [← wired.sameCondition wired' same]; exact condition
  rcases (handed.settled running).quiet quiet item inside trigger condition with other | ⟨detail, value, kind, last, reads⟩
  · exact .inl other
  refine .inr ⟨detail, value, kind, last, ?_⟩
  obtain ⟨body, simple⟩ := (wired.condition condition).2
  unfold predicateHolds at reads ⊢
  rw [simple, wired.boolean] at reads
  rw [simple, wired'.boolean, same]
  exact reads

/-- **Between inputs**: what `s` holds for whichever input of `program` comes next. -/
def Rested (program : Program) (s : State) : Prop := ∀ ctx, Wired ctx → ctx.program = program → Handed ctx s

theorem Handed.rests (wired : Wired ctx) (handed : Handed ctx s) : Rested ctx.program s := fun _ wired' same => handed.across wired wired' same

/-- An input's closure runs every unit in the one context the input fixes (`Laws.Step.settleCtx_orderInvariant`). -/
theorem input_context {program : Program} (stage : StageOne program) (before : Option State) (input : Input) (log : Step.RunLog) (state : State) :
    Step.settleCtx (Laws.Step.inputCtx Registry.hooks program before input) log state = Laws.Step.inputCtx Registry.hooks program before input := by
  rw [Laws.Step.inputCtx_orderInvariant stage.invariant]
  exact Laws.Step.settleCtx_orderInvariant stage.invariant

/-- **Q3, over the interpreter**: a start of a program of stage one, and every input that commits from what the last one left, leaves every open
condition of a running instance accurate, with everything the next input reads. -/
theorem step_rests {program : Program} (stage : StageOne program) {before : Option State} {input : Input} {after : State}
    (entry : ∀ state, before = some state → Rested program state) (ran : Step.step Registry.hooks program before input = .ok after) :
    Rested program after := by
  rcases Laws.Step.step_ok ran with ⟨payload, rfl, rfl, started⟩ | ⟨running, transition, runs, ran⟩
  · obtain ⟨start, initial, moved, settled, clocked, stepped, settling, made, -⟩ := started.ran
    have wired := wired_input stage (before := none) (input := .start payload)
    have handed := wired.lane.starts_handed wired.idles wired.concludes wired.plain wired.nested (input_context stage none _) (fun _ => trivial) wired.roots clocked stepped settling made
    rw [← Laws.Step.inputCtx_program (hooks := Registry.hooks) (program := program) (before := none) (input := .start payload)]
    exact handed.rests wired
  · have wired := wired_input stage (before := before) (input := input)
    obtain ⟨state, _, _, _, present, -⟩ := Laws.Step.onRunning_ok ran
    subst present
    have handed := wired.lane.takes wired.idles wired.concludes wired.plain wired.nested (input_context stage _ _) trivial (fun _ => trivial) wired.inputs
      (entry state rfl _ wired Laws.Step.inputCtx_program) runs ran
    rw [← Laws.Step.inputCtx_program (hooks := Registry.hooks) (program := program) (before := some state) (input := input)]
    exact handed.rests wired

/-- A state some run of `program` commits. -/
inductive Commits (program : Program) : State → Prop where
  | start {input : Input} {after : State} : Step.step Registry.hooks program none input = .ok after → Commits program after
  | input {before after : State} {input : Input} : Commits program before → Step.step Registry.hooks program (some before) input = .ok after →
      Commits program after

/-- **Every state a run of a program of stage one commits hands on what the next input reads.** -/
theorem commits_rest {program : Program} (stage : StageOne program) (commits : Commits program s) : Rested program s := by
  induction commits with
  | start ran => exact step_rests stage (fun _ none_ => by cases none_) ran
  | input _ ran ih => exact step_rests stage (fun _ present => by cases present; exact ih) ran

/-- **Every condition a committed running instance leaves open is accurate**, read by any later input. -/
theorem commits_accurate {program : Program} (stage : StageOne program) (commits : Commits program s) (running : s.status = .running)
    {ctx : Ctx} (wired : Wired ctx) (same : ctx.program = program) :
    ∀ item ∈ itemList s.openItems, ∀ trigger, itemCondition? ctx item = some trigger → Accurate ctx s item trigger := by
  have handed := commits_rest stage commits ctx wired same
  exact (handed.settled running).quiet (by simp only [allSignals, handed.committed.unsignalled, handed.unbatched]; rfl)

open Kernel.Proofs.Concurrency (Metered.MReaches Metered.Metered Metered.Action Schedules.general) in
/-- **Q3, along every schedule**: from the micro-step that takes an input on a committed instance, whatever unit runs next and in whatever order,
every open condition is accurate or excused at every point. -/
theorem input_schedules {program : Program} (stage : StageOne program) {before start moved : State} {input : Input} {transition : State → Outcome}
    {at? : Option Nat} {cause : Cause} (commits : Commits program before) (running : before.status = .running)
    (runs : Laws.Step.RunsTransition Registry.hooks (Laws.Step.inputCtx Registry.hooks program (some before) input) transition)
    (clocked : Step.advanceClock at? (reset before) = .ok start)
    (stepped : Step.microStep Registry.hooks (Laws.Step.inputCtx Registry.hooks program (some before) input) (.ofRoot .input) cause none State.root
      transition start = .ok moved)
    {m m' : Metered.Metered} {trace : List Metered.Action} (first : m.state = moved)
    (reach : Metered.MReaches Registry.hooks (Schedules.general (Laws.Step.inputCtx Registry.hooks program (some before) input)) m trace m') :
    Settled (Laws.Step.inputCtx Registry.hooks program (some before) input) m'.state := by
  have wired := wired_input stage (before := some before) (input := input)
  have opened := wired.lane.enters wired.concludes wired.plain wired.nested wired.inputs (.inl trivial)
    (commits_rest stage commits _ wired Laws.Step.inputCtx_program) running runs clocked stepped
  exact (wired.lane.schedules wired.idles wired.concludes Proofs.Concurrency.Absence.absent_complete
    Proofs.Concurrency.Absence.absent_phases.toClosurePhases (beside_extras wired.plain wired.nested) (fun _ => trivial) reach (first ▸ opened)).1.2.settled

open Kernel.Proofs.Concurrency (Metered.MReaches Metered.Metered Metered.Action Schedules.general) in
/-- The same from the micro-step that begins an instance. -/
theorem start_schedules {program : Program} (stage : StageOne program) {payload : StartInput} {variables : List (String × Value)} {element : ElementId}
    {start moved : State}
    (clocked : Step.advanceClock payload.atMs ((State.initial payload.instanceId variables payload.businessKey).queueBatch (.ofRoot .seed)) = .ok start)
    (stepped : Step.microStep Registry.hooks (Laws.Step.inputCtx Registry.hooks program none (.start payload)) (.ofRoot .input) (.input .start) (some element)
      State.root (Step.beginRoot Registry.hooks (Laws.Step.inputCtx Registry.hooks program none (.start payload)) element payload.trigger) start = .ok moved)
    {m m' : Metered.Metered} {trace : List Metered.Action} (first : m.state = moved)
    (reach : Metered.MReaches Registry.hooks (Schedules.general (Laws.Step.inputCtx Registry.hooks program none (.start payload))) m trace m') :
    Settled (Laws.Step.inputCtx Registry.hooks program none (.start payload)) m'.state := by
  have wired := wired_input stage (before := none) (input := .start payload)
  have opened := wired.lane.enters_start wired.concludes wired.plain wired.roots clocked stepped
  exact (wired.lane.schedules wired.idles wired.concludes Proofs.Concurrency.Absence.absent_complete
    Proofs.Concurrency.Absence.absent_phases.toClosurePhases (beside_extras wired.plain wired.nested) (fun _ => trivial) reach (first ▸ opened)).1.2.settled

end Final

end K5bAccuracy

#print axioms K5bAccuracy.offer_accurate
#print axioms K5bAccuracy.co_offer
#print axioms K5bAccuracy.stale_fires
#print axioms K5bAccuracy.chosen_unsignalled
#print axioms K5bAccuracy.picked_unsignalled
#print axioms K5bAccuracy.accurate_unsignalled
#print axioms K5bAccuracy.accurate_beside
#print axioms K5bAccuracy.evaluate_records
#print axioms K5bAccuracy.offer_mixed
#print axioms K5bAccuracy.reach_same
#print axioms K5bAccuracy.offer_mixed_error
#print axioms K5bAccuracy.read_or_offered
#print axioms K5bAccuracy.Upkept.wrote
#print axioms K5bAccuracy.evaluations_record
#print axioms K5bAccuracy.offerBeside_ones
#print axioms K5bAccuracy.Requeues.offers
#print axioms K5bAccuracy.offerBeside_settles
#print axioms K5bAccuracy.Upkept.offers
#print axioms K5bAccuracy.Upkept.moved
#print axioms K5bAccuracy.Upkept.entered
#print axioms K5bAccuracy.Upkept.leaves
#print axioms K5bAccuracy.evaluateItems_settle
#print axioms K5bAccuracy.begun_settles
#print axioms K5bAccuracy.Upkept.offersAny
#print axioms K5bAccuracy.Findable.found
#print axioms K5bAccuracy.Sorts.findable
#print axioms K5bAccuracy.unhung_condition
#print axioms K5bAccuracy.commit_sorts
#print axioms K5bAccuracy.standing_of
#print axioms K5bAccuracy.beside_extras
#print axioms K5bAccuracy.root_settles
#print axioms K5bAccuracy.catch_settles
#print axioms K5bAccuracy.interrupted_struck
#print axioms K5bAccuracy.written_settles
#print axioms K5bAccuracy.journalled_reads
#print axioms K5bAccuracy.openStarts_listed
#print axioms K5bAccuracy.OnStarts.listed
#print axioms K5bAccuracy.starts_apart
#print axioms K5bAccuracy.EnteredFor.of_entered
#print axioms K5bAccuracy.taken_iff
#print axioms K5bAccuracy.DoomedHere.between
#print axioms K5bAccuracy.DoomedHere.moved
#print axioms K5bAccuracy.DoomedHere.of_interrupted
#print axioms K5bAccuracy.offerBeside_launched
#print axioms K5bAccuracy.begun_upkept
#print axioms K5bAccuracy.Taken.covers
#print axioms K5bAccuracy.fired_leaves
#print axioms K5bAccuracy.taken_upkept
#print axioms K5bAccuracy.openRoot_listed
#print axioms K5bAccuracy.initial_empty
#print axioms K5bAccuracy.hungOn
#print axioms K5bAccuracy.HungOn.bare
#print axioms K5bAccuracy.hosts_of
#print axioms K5bAccuracy.HungOn.unmixed
#print axioms K5bAccuracy.unbegun_owns_nothing
#print axioms K5bAccuracy.Cut.refl
#print axioms K5bAccuracy.Cut.trans
#print axioms K5bAccuracy.filter_cut
#print axioms K5bAccuracy.Cut.close
#print axioms K5bAccuracy.Cut.disarm
#print axioms K5bAccuracy.Cut.inside
#print axioms K5bAccuracy.Cut.all
#print axioms K5bAccuracy.Cut.withdraw
#print axioms K5bAccuracy.Inert.of_same
#print axioms K5bAccuracy.Inert.refl
#print axioms K5bAccuracy.Inert.trans
#print axioms K5bAccuracy.Inert.signal
#print axioms K5bAccuracy.Inert.held
#print axioms K5bAccuracy.Inert.heldOf
#print axioms K5bAccuracy.Inert.close
#print axioms K5bAccuracy.Ready.same
#print axioms K5bAccuracy.Ready.of_formed
#print axioms K5bAccuracy.Ready.signal
#print axioms K5bAccuracy.Ready.heldOf
#print axioms K5bAccuracy.Ready.opens
#print axioms K5bAccuracy.Inert.opens
#print axioms K5bAccuracy.fired_settles
#print axioms K5bAccuracy.withdrawInside_wellFormed
#print axioms K5bAccuracy.withdraw_wellFormed
#print axioms K5bAccuracy.Behind.next
#print axioms K5bAccuracy.Fires.signal
#print axioms K5bAccuracy.Fires.heldOf
#print axioms K5bAccuracy.Fires.opens
#print axioms K5bAccuracy.cut_scopes
#print axioms K5bAccuracy.Fires.idle
#print axioms K5bAccuracy.Fires.withdraws
#print axioms K5bAccuracy.after_fires
#print axioms K5bAccuracy.sublist_whole
#print axioms K5bAccuracy.owned_outside
#print axioms K5bAccuracy.Inert.clears
#print axioms K5bAccuracy.Fires.held
#print axioms K5bAccuracy.job_plain
#print axioms K5bAccuracy.Fires.stood
#print axioms K5bAccuracy.withdrawal_boundary
#print axioms K5bAccuracy.standBoundary_fires
#print axioms K5bAccuracy.targets_queue
#print axioms K5bAccuracy.fireBoundary_fires
#print axioms K5bAccuracy.fireCatch_fires
#print axioms K5bAccuracy.withdrawal_start
#print axioms K5bAccuracy.interruptInside_fires
#print axioms K5bAccuracy.fireEventStart_fires
#print axioms K5bAccuracy.Fires.whole
#print axioms K5bAccuracy.withdrawal_calm
#print axioms K5bAccuracy.fireJob_fires
#print axioms K5bAccuracy.fireInstance_fires
#print axioms K5bAccuracy.fireDelivery_fires
#print axioms K5bAccuracy.scheduleDelivery_inert
#print axioms K5bAccuracy.trigger_left
#print axioms K5bAccuracy.trigger_settles
#print axioms K5bAccuracy.stands_flow
#print axioms K5bAccuracy.writeOutputs_upkept
#print axioms K5bAccuracy.withdrawal_activity
#print axioms K5bAccuracy.triggerActivity_upkept
#print axioms K5bAccuracy.fireItem_upkept
#print axioms K5bAccuracy.Moves.visible
#print axioms K5bAccuracy.Moves.home
#print axioms K5bAccuracy.compact_moves
#print axioms K5bAccuracy.commit_accurate
#print axioms K5bAccuracy.Settled.quiet
#print axioms K5bAccuracy.Excused.moved
#print axioms K5bAccuracy.openStarts_added
#print axioms K5bAccuracy.Upkept.added
#print axioms K5bAccuracy.Upkept.called
#print axioms K5bAccuracy.Settled.begins
#print axioms K5bAccuracy.Upkept.bindsNothing
#print axioms K5bAccuracy.flow_carried
#print axioms K5bAccuracy.starts_carried
#print axioms K5bAccuracy.join_carried
#print axioms K5bAccuracy.behaveSubProcess_carried
#print axioms K5bAccuracy.completeScope_carried
#print axioms K5bAccuracy.Upkept.interrupts
#print axioms K5bAccuracy.enterSubProcess_carried
#print axioms K5bAccuracy.Carried.leaves
#print axioms K5bAccuracy.Carried.clearsQuiet
#print axioms K5bAccuracy.Upkept.disarms
#print axioms K5bAccuracy.Upkept.removes
#print axioms K5bAccuracy.Upkept.fixes
#print axioms K5bAccuracy.Upkept.unfixes
#print axioms K5bAccuracy.Upkept.cut
#print axioms K5bAccuracy.Upkept.starts
#print axioms K5bAccuracy.writeOutputs_still
#print axioms K5bAccuracy.completed_rekinds
#print axioms K5bAccuracy.starts_cut
#print axioms K5bAccuracy.complete_upkept
#print axioms K5bAccuracy.marked_upkept
#print axioms K5bAccuracy.continueAfter_upkept
#print axioms K5bAccuracy.openBegun_opening
#print axioms K5bAccuracy.afterEntry_upkept
#print axioms K5bAccuracy.enterActivity_upkept
#print axioms K5bAccuracy.openTimers_quiet
#print axioms K5bAccuracy.behaveActivity_upkept
#print axioms K5bAccuracy.evaluated_free
#print axioms K5bAccuracy.root_free
#print axioms K5bAccuracy.beginActivity_upkept
#print axioms K5bAccuracy.beginPlain_upkept
#print axioms K5bAccuracy.beginGateway_upkept
#print axioms K5bAccuracy.beginLink_upkept
#print axioms K5bAccuracy.offerEntry_upkept
#print axioms K5bAccuracy.openInstance_settles
#print axioms K5bAccuracy.beginStart_upkept
#print axioms K5bAccuracy.beginCatch_upkept
#print axioms K5bAccuracy.beginScope_upkept
#print axioms K5bAccuracy.beginBody_upkept
#print axioms K5bAccuracy.arriveThrow_upkept
#print axioms K5bAccuracy.beginThrow_upkept
#print axioms K5bAccuracy.scope_itemless
#print axioms K5bAccuracy.dispatch_ran
#print axioms K5bAccuracy.dispatch_upkept
#print axioms K5bAccuracy.begin_upkept
#print axioms K5bAccuracy.releaseHeld_upkept
#print axioms K5bAccuracy.raise_untouched
#print axioms K5bAccuracy.offerWrites_upkept
#print axioms K5bAccuracy.removeVariables_upkept
#print axioms K5bAccuracy.Upkept.cutBy
#print axioms K5bAccuracy.cancel_upkept
#print axioms K5bAccuracy.endInstance_upkept
#print axioms K5bAccuracy.Settled.pops
#print axioms K5bAccuracy.Lane.completes
#print axioms K5bAccuracy.Lane.occurs
#print axioms K5bAccuracy.Lane.signal
#print axioms K5bAccuracy.fewer_all
#print axioms K5bAccuracy.Concludes.settles
#print axioms K5bAccuracy.Lane.absorbs
#print axioms K5bAccuracy.Lane.unit
#print axioms K5bAccuracy.completionLocals_upkept
#print axioms K5bAccuracy.Lane.idle
#print axioms K5bAccuracy.Lane.offers
#print axioms K5bAccuracy.Lane.arrives
#print axioms K5bAccuracy.Lane.step
#print axioms K5bAccuracy.Inputs.clocked
#print axioms K5bAccuracy.definedError_none
#print axioms K5bAccuracy.raiseFrom_upkept
#print axioms K5bAccuracy.installResult_upkept
#print axioms K5bAccuracy.effectResult_upkept
#print axioms K5bAccuracy.offerBegun_upkept
#print axioms K5bAccuracy.setJobRetries_upkept
#print axioms K5bAccuracy.Lane.transitions
#print axioms K5bAccuracy.fresh_sole
#print axioms K5bAccuracy.Lane.rootOpens
#print axioms K5bAccuracy.Lane.starts
#print axioms K5bAccuracy.Lane.moves
#print axioms K5bAccuracy.Lane.cleared
#print axioms K5bAccuracy.Lane.schedules
#print axioms K5bAccuracy.Lane.settle
#print axioms K5bAccuracy.Lane.input
#print axioms K5bAccuracy.Lane.began
#print axioms K5bAccuracy.Lane.commits
#print axioms K5bAccuracy.Concludes.empties
#print axioms K5bAccuracy.settle_last
#print axioms K5bAccuracy.Beside.opens
#print axioms K5bAccuracy.Beside.clocked
#print axioms K5bAccuracy.Beside.reset
#print axioms K5bAccuracy.Beside.fresh
#print axioms K5bAccuracy.fresh_bare
#print axioms K5bAccuracy.Lane.hands
#print axioms K5bAccuracy.Handed.opened
#print axioms K5bAccuracy.Lane.takes
#print axioms K5bAccuracy.Lane.starts_handed
#print axioms K5bAccuracy.step_rests
#print axioms K5bAccuracy.commits_accurate
#print axioms K5bAccuracy.input_schedules
#print axioms K5bAccuracy.start_schedules
#print axioms K5bAccuracy.Wired.lane
