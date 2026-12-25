module

public import Kernel.Laws.Hooks.Cells
public import Kernel.Laws.Subscriptions
public import Kernel.Laws.Subscriptions.Placed
public import Kernel.Laws.Hooks.Refs
public import Kernel.Laws.State.Chain
public import Kernel.Laws.State.Tree
public import Kernel.Laws.State.Writes
public import Kernel.Laws.State.RemovalKeeps
public import Kernel.Laws.State.RangeScopes
public import Kernel.Laws.State.Begin
import all Init.Data.List.Sort.Basic
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.Items
import all Kernel.State.Tree
import all Kernel.State.Wait
import all Kernel.State.Occurrence
import all Kernel.State.Removal
import all Kernel.State.Summarized
import all Kernel.State.Token
import all Kernel.State.Raise
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.Laws.IL.Reads
import all Kernel.Feature.Subscriptions.Conditions

/-! Pilot (K5b): the footprint of a whole offer, moved from the spikes under the laws of the feature that owns it. -/

@[expose] public section

section
/-! Trial T2: an offer to accurate Conditional items changes nothing, so two units that both offer an item commute
whatever the other one's write does to it; and where a stale item can meet two enabled units at all. -/

namespace PilotAccuracy
open Kernel Kernel.Laws.State
open Kernel.Feature.Subscriptions

/-- The state's operations keep what the subscriptions' laws ask (`Kernel.Proofs.Step.subscriptionsOps`). -/
class OpsHold : Prop where
  fills : ∀ program, Laws.Subscriptions.SubscriptionsOps program (WellFormed program)

variable [OpsHold] {ctx : Ctx} {s t : State}

/-- `t` is `s` but for the join-reach index and its reports, which no evaluation reads. -/
def Same (s t : State) : Prop := ∃ reachIn reporting, t = { s with reachIn, reporting }

theorem Same.refl (s : State) : Same s s := ⟨_, _, rfl⟩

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

/-! ## Where a stale item can meet two units -/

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

/-! ## A write out of reach is not seen, and one within reach is offered -/

variable {program : Program}

/-! ## The write an item reads is offered to it -/

/-! ## The invariant inside a unit -/

/-- `item` is `old`, perhaps under another kind: a job is one of the same phase, a Conditional was one, and a Signal's wait is the same. -/
structure Alike (old item : OpenItem) : Prop where
  id : old.id = item.id
  site : old.site = item.site
  element : old.element = item.element
  scope : old.scope = item.scope
  job : ∀ detail, item.kind = .job detail → ∃ was, old.kind = .job was ∧ was.phase = detail.phase
  conditional : item.kind.view.conditional ≠ none → old.kind.view.conditional ≠ none
  signal : ∀ detail, item.kind.view.signal = some detail → old.kind.view.signal = some detail

theorem Alike.refl (item : OpenItem) : Alike item item := ⟨rfl, rfl, rfl, rfl, fun detail kind => ⟨detail, kind, rfl⟩, fun met => met, fun _ is => is⟩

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
  signal detail is := one.signal detail (two.signal detail is)

/-- No boundary in `s` hangs on `id`. -/
def Unhung (s : State) (id : OccurrenceId) : Prop := ∀ item ∈ itemList s.openItems, item.site ≠ .boundary id

/-- `s` holds the occurrence `id` too, and `entry` keeps writes only where its entry there did. -/
def HeldIn (s : State) (id : OccurrenceId) (entry : HeldEntry) : Prop :=
  ∃ old, s.slots.heldMap[id]? = some old ∧ (old.writes = [] → entry.writes = [])

/-- What `t` holds `s` did, and no entry gained writes. -/
def HoldsOnly (s t : State) : Prop := ∀ (id : OccurrenceId) entry, t.slots.heldMap[id]? = some entry → HeldIn s id entry

theorem HoldsOnly.kept (same : t.slots.heldMap = s.slots.heldMap) : HoldsOnly s t := fun _ entry there => ⟨entry, same ▸ there, fun none_ => none_⟩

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

section Moded
variable [Waits]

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
    (was : ∀ old, s.openItems[id]? = some old → kind.view.conditional ≠ none → old.kind.view.conditional ≠ none)
    (mute : kind.view.signal = none := by first | exact conditional_unsignalled _ | exact timer_unsignalled _ | exact incident_unsignalled _) : Rekinds s (s.rekindItem id kind) := by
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
    exact ⟨old, mem_itemList.mpr ⟨_, stored⟩, rfl, rfl, rfl, rfl, fun detail job => absurd job (apart detail), was old stored, fun _ is => absurd (mute.symm.trans is) nofun⟩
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
  all_goals first | exact .refl s | (refine rekind_rekinds s _ _ (fun _ no => by cases no) fun old stored _ => was old stored (by rw [‹item.kind.view.conditional = some _›]; exact Option.some_ne_none _))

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
      refine evaluations_formed rest next _ (Laws.Subscriptions.evaluateItem_keeps (OpsHold.fills _) formed own step)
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
        refine Laws.Subscriptions.fireAll_keeps (OpsHold.fills _) _ _ _
          ((OpsHold.fills _).recordDropped _ dropped kept.1) fun item inside => ?_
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

/-! ## Entering, leaving and opening: what stands above an item's home is what it reads -/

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

/-! ## The first evaluation: what a begin, a catch and an instance's start evaluate themselves -/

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

/-! ## The unit's conclusion -/

/-! ## What a begin opens on the starts of the scope occurrence it entered -/

/-! ## What a firing withdraws, read off the scope occurrences and the item's place alone -/

/-! ## The firing: what it withdraws covers what the firings it withdraws would have -/

/-! ## A firing, read off its function

A firing withdraws at once, then only does what touches no condition: it closes its own item, drops held entries, queues
signals, opens a job or the next Timer. -/

section Adds
variable {P Q : Signal → Prop}

end Adds

/-! ### The firing that clears

An interrupting Event Sub-Process that stands its `asyncBefore` clears the scope occurrence it fires in at its firing
(`Ctx.interruptInside`), so what stays is read through a smaller scope tree. -/

section Clears
variable {le : Issue → Issue → Bool} {scope : ScopeOccurrenceId}

end Clears

/-! ### The firing functions -/

/-! ### The dispatch -/

/-! ### The whole unit: `Step.fireItem` -/

/-! ## The commit: a renaming moves what a condition reads and changes none of it -/

variable {f : ScopeOccurrenceId → ScopeOccurrenceId} {h : OccurrenceId → OccurrenceId}

section Commits

end Commits

/-! ## A called process's conditions, from the Call to the called start -/

/-! ## An instance that is its own frame binds nothing -/

/-! ## A price sample for the wiring: Flow's record -/

variable {awaits : OpenItem → Prop}

/-! ## Work's record, and the fields too wide for the lane -/

/-! ## The walk of a completion

A completion disarms its host before it removes it. The disarming may take the firing that dooms an item still inside a scope occurrence
the host owns, so between the two such an item is neither accurate nor excused: the walk carries exactly the items the removal takes. -/

/-! ## The begin, from its opening to its behaviour -/

/-! ## An instance's start -/

/-! ## An Activity's begin -/

end Moded

end PilotAccuracy

end

section
/-! Scratch (K5b Q3, second half): what resolving the contests of one evaluation reads. `resolveContests` asks a state three
things: whether the firing of one item withdraws another that is stored, whether it interrupts the scope occurrence another
lies in, and the occurrence of one whose firing is dropped. Each is a few entries: the withdrawing item's host and the scope
occurrences that host owns, the scope occurrences around both items, and the records of the items' own occurrences. -/

namespace PilotContests

open Kernel Kernel.Laws.State Kernel.Laws.Cells Kernel.Feature.Subscriptions

variable [PilotAccuracy.OpsHold] {ctx : Ctx} {program : Program} {s s' : State}

/-- The accuracy facts used here hold in whichever mode a stage waits. -/
local instance : PilotAccuracy.Waits := .all

/-! ## Which items a withdrawal takes -/

/-- The occurrence whose boundaries the interruption of the scope occurrence `x` withdraws (`State.withdrawHost`). -/
def hostOf (s : State) (x : ScopeOccurrenceId) : Option OccurrenceId :=
  if s.calledRoot x then none else (s.scopeOf? x).bind (·.occurrence)

/-- Whether the withdrawal takes the stored `item`. -/
def lost (s : State) (item : OpenItem) : Withdrawal → Bool
  | .host h => item.id.occurrence == h || (item.attachedTo == some h || (s.ownedBy h).any fun entry => (s.inside entry.id).contains item.scope)
  | .arms g => item.attachedTo == some g
  | .inside x => (hostOf s x).any (fun h => item.attachedTo == some h) || (s.inside x).contains item.scope

theorem disarm_stored (ready : RangeKeyed s) (indexed : AttachedIndexed s) (host : OccurrenceId) (key : ItemKey) :
    (s.disarm host).openItems[key]? = (s.openItems[key]?).filter fun item => !(item.attachedTo == some host) := by
  rw [disarm_eq ready indexed]
  simp only [Std.ExtTreeMap.getElem?_filter']
  rfl

theorem withdrawInside_stored (ready : RangeKeyed s) (scope : ScopeOccurrenceId) (key : ItemKey) :
    (s.withdrawInside scope).openItems[key]? = (s.openItems[key]?).filter fun item => !(s.inside scope).contains item.scope := by
  rw [withdrawInside_eq_of ready]
  simp only [Std.ExtTreeMap.getElem?_filter']

theorem filter_filter {α : Type} (o : Option α) (p q : α → Bool) : (o.filter p).filter q = o.filter fun a => p a && q a := by
  cases o with
  | none => rfl
  | some a => cases first : p a <;> cases second : q a <;> simp [Option.filter, first, second]

theorem withdrawAll_stored (key : ItemKey) : ∀ (scopes : List ScopeOccurrence) (t : State), RangeKeyed t →
    (scopes.foldl (fun t entry => t.withdrawInside entry.id) t).openItems[key]? =
      (t.openItems[key]?).filter fun item => !scopes.any fun entry => (t.inside entry.id).contains item.scope
  | [], t, _ => by
    simp only [List.foldl_nil, List.any_nil, Bool.not_false]
    cases t.openItems[key]? <;> rfl
  | entry :: rest, t, ready => by
    rw [List.foldl_cons, withdrawAll_stored key rest _ (PilotAccuracy.ranged_withdrawInside ready _), withdrawInside_stored ready, filter_filter]
    have same : ∀ x, (t.withdrawInside entry.id).inside x = t.inside x := inside_congr (by rw [withdrawInside_eq])
    congr 1
    funext item
    simp only [same, List.any_cons, Bool.not_or]

/-- **What a withdrawal leaves of an entry**: the item stored there unless `lost` says it takes it. -/
theorem withdraw_stored (ready : RangeKeyed s) (indexed : AttachedIndexed s) (withdraw : Withdrawal) {key : ItemKey} :
    (withdraw.withdrawFrom s).openItems[key]? = (s.openItems[key]?).filter fun item => !lost s item withdraw := by
  cases withdraw with
  | arms gateway => exact disarm_stored ready indexed gateway key
  | host id =>
    unfold Withdrawal.withdrawFrom
    dsimp only
    have closed := Laws.Subscriptions.rangeKeyed_closeOwnItems ready id
    have attached := closeOwnItems_attached ready.items indexed id
    have scopes : ((s.closeOwnItems id).disarm id).scopeMap = s.scopeMap := by rw [disarm_eq closed attached, closeOwnItems_eq _ _ ready.items]
    have inner : ∀ x, ((s.closeOwnItems id).disarm id).inside x = s.inside x := inside_congr scopes
    have own : (s.closeOwnItems id).openItems[key]? = (s.openItems[key]?).filter fun item => item.id.occurrence != id := by
      rw [closeOwnItems_eq _ _ ready.items]
      simp only [Std.ExtTreeMap.getElem?_filter']
    rw [withdrawOccurrence_def, withdrawAll_stored key _ _ (PilotAccuracy.ranged_disarm closed attached id), disarm_stored closed attached, own,
      filter_filter, filter_filter]
    simp only [inner, lost, Bool.not_or, bne, Bool.and_assoc]
  | inside scope =>
    unfold Withdrawal.withdrawFrom
    dsimp only
    have kept : ∀ host, hostOf s scope = host → (match host with
        | some host => (s.disarm host).withdrawInside scope
        | none => s.withdrawInside scope).openItems[key]? = (s.openItems[key]?).filter fun item => !lost s item (.inside scope) := by
      intro host found
      simp only [lost, found]
      cases host with
      | none => dsimp only; rw [withdrawInside_stored ready]; simp only [Option.any_none, Bool.false_or]
      | some host =>
        have same : (s.disarm host).inside scope = s.inside scope := inside_congr (by rw [disarm_eq ready indexed]) scope
        dsimp only
        rw [withdrawInside_stored (PilotAccuracy.ranged_disarm ready indexed host), disarm_stored ready indexed, filter_filter, same]
        simp only [Option.any_some, Bool.not_or]
    rw [← kept _ rfl]
    unfold State.withdrawHost hostOf
    cases s.calledRoot scope with
    | true => rfl
    | false => cases (s.scopeOf? scope).bind (·.occurrence) <;> rfl

theorem withdrawnBy_contains (formed : WellFormed program s) (item : OpenItem) (key : ItemKey) :
    (withdrawnBy ctx s item).contains key =
      (withdrawal ctx item).any fun withdraw => key != item.id && (s.openItems[key]?).any fun stored => lost s stored withdraw := by
  unfold withdrawnBy
  cases withdrawal ctx item with
  | none => rfl
  | some withdraw =>
    rw [Option.any_some, Bool.eq_iff_iff, List.contains_iff_mem, List.mem_map]
    simp only [List.mem_filter, mem_itemsInOrder, mem_itemList_keyed formed.distinct.items, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true',
      Option.any_eq_true]
    constructor
    · rintro ⟨open_, ⟨stored, apart, gone⟩, rfl⟩
      refine ⟨apart, open_, stored, ?_⟩
      rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, withdraw_stored formed.rangeKeyed formed.attached, stored] at gone
      cases taken : lost s open_ withdraw with
      | true => rfl
      | false => rw [Option.filter_some, taken] at gone; cases gone
    · rintro ⟨apart, open_, stored, taken⟩
      obtain rfl := formed.distinct.items _ _ stored
      refine ⟨open_, ⟨stored, apart, ?_⟩, rfl⟩
      rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, withdraw_stored formed.rangeKeyed formed.attached, stored, Option.filter_some, taken]
      rfl

/-! ## The entries that decides -/

/-- What asks whether a withdrawal takes an item in `scope`, or interrupts the scope occurrence `scope`. -/
inductive LostReads (s : State) (scope : ScopeOccurrenceId) : Withdrawal → Cell → Prop where
  | owners {h} : LostReads s scope (.host h) (.owners h)
  | owned {h k} : k ∈ (s.owners.getD h ∅).keys → LostReads s scope (.host h) (.scope k)
  | around {x} : LostReads s scope (.inside x) (.scope x)
  | own {w} : LostReads s scope w (.scope scope)

theorem contains_seen {x y : ScopeOccurrenceId} (agree : (Cell.scope y).Agree s s') : (s'.inside x).contains y = (s.inside x).contains y := by
  simp only [Cell.Agree] at agree
  rw [← insideHas_inside, ← insideHas_inside]
  simp only [insideHas_def, Std.ExtTreeMap.contains_eq_isSome_getElem?, agree]

theorem ownedBy_seen {h : OccurrenceId} (index : (Cell.owners h).Agree s s') (agree : ∀ k ∈ (s.owners.getD h ∅).keys, (Cell.scope k).Agree s s') :
    s'.ownedBy h = s.ownedBy h := by
  simp only [Cell.Agree] at index
  have inner : s'.owners.getD h ∅ = s.owners.getD h ∅ := by simp only [Std.ExtTreeMap.getD_eq_getD_getElem?, index]
  simp only [State.ownedBy, ownedIn, inner]
  refine filterMap_same _ fun k inside => ?_
  have := agree k inside
  simp only [Cell.Agree] at this
  rw [this]

theorem lost_seen {item : OpenItem} {withdraw : Withdrawal} (agree : ∀ c, LostReads s item.scope withdraw c → c.Agree s s') :
    lost s' item withdraw = lost s item withdraw := by
  cases withdraw with
  | arms => rfl
  | host h => simp only [lost, ownedBy_seen (agree _ .owners) fun k inside => agree _ (.owned inside), contains_seen (agree _ .own)]
  | inside x =>
    have at_ := agree _ .around
    simp only [Cell.Agree] at at_
    have found : s'.scopeOf? x = s.scopeOf? x := by simp only [State.scopeOf?, at_]
    have hosts : hostOf s' x = hostOf s x := by unfold hostOf State.calledRoot; rw [found]
    simp only [lost, contains_seen (agree _ .own), hosts]

theorem region_contains (withdraw : Withdrawal) (y : ScopeOccurrenceId) : (withdraw.region s).contains y =
    match withdraw with
    | .host h => (s.ownedBy h).any fun entry => (s.inside entry.id).contains y
    | .arms _ => false
    | .inside x => (s.inside x).contains y := by
  cases withdraw with
  | arms => rfl
  | inside => rfl
  | host h =>
    unfold Withdrawal.region
    dsimp only
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.mem_flatMap, List.any_eq_true]
    simp only [List.contains_iff_mem]

theorem region_seen {y : ScopeOccurrenceId} {withdraw : Withdrawal} (agree : ∀ c, LostReads s y withdraw c → c.Agree s s') :
    (withdraw.region s').contains y = (withdraw.region s).contains y := by
  rw [region_contains, region_contains]
  cases withdraw with
  | arms => rfl
  | host h => simp only [ownedBy_seen (agree _ .owners) fun k inside => agree _ (.owned inside), contains_seen (agree _ .own)]
  | inside x => exact contains_seen (agree _ .own)

/-! ## Resolving a contest reads no more -/

/-- What resolving the contests of `items` reads: the entry of each, what decides whether one's firing takes another or
interrupts the scope occurrence it lies in, and what names the occurrence of one that is dropped. -/
inductive ContestReads (ctx : Ctx) (items : List OpenItem) (s : State) : Cell → Prop where
  | entry {a} : a ∈ items → ContestReads ctx items s (.item a.id)
  | taken {a b stored withdraw c} : a ∈ items → b ∈ items → withdrawal ctx a = some withdraw → s.openItems[b.id]? = some stored →
      LostReads s stored.scope withdraw c → ContestReads ctx items s c
  | around {a b withdraw c} : a ∈ items → b ∈ items → withdrawal ctx a = some withdraw → LostReads s b.scope withdraw c → ContestReads ctx items s c
  | record {a} : a ∈ items → ContestReads ctx items s (.record a.id.occurrence)
  | named {a occurrence c} : a ∈ items → s.occurrenceMap[a.id.occurrence]? = some occurrence → Chain occurrence.scope c → ContestReads ctx items s c
  | instanceId : ContestReads ctx items s .instanceId

theorem foldl_inv_congr {α β : Type} {P : α → Prop} {f g : α → β → α} : ∀ (l : List β), (∀ a, ∀ b ∈ l, P a → f a b = g a b ∧ P (f a b)) →
    ∀ a, P a → l.foldl f a = l.foldl g a ∧ P (l.foldl f a)
  | [], _, _, held => ⟨rfl, held⟩
  | b :: rest, each, a, held => by
    obtain ⟨same, kept⟩ := each a b (List.mem_cons_self ..) held
    rw [List.foldl_cons, List.foldl_cons, ← same]
    exact foldl_inv_congr rest (fun a b inside => each a b (List.mem_cons_of_mem _ inside)) _ kept

theorem foldlM_inv_congr {α β ε : Type} {P : α → Prop} {f g : α → β → Except ε α} : ∀ (l : List β),
    (∀ a, ∀ b ∈ l, P a → f a b = g a b ∧ ∀ c, f a b = .ok c → P c) → ∀ a, P a → l.foldlM f a = l.foldlM g a
  | [], _, _, _ => rfl
  | b :: rest, each, a, held => by
    obtain ⟨same, kept⟩ := each a b (List.mem_cons_self ..) held
    rw [List.foldlM_cons, List.foldlM_cons, ← same]
    cases ran : f a b with
    | error => rfl
    | ok c => exact foldlM_inv_congr rest (fun a b inside => each a b (List.mem_cons_of_mem _ inside)) c (kept c ran)

theorem contestOf_congr {linked linked' : OpenItem → OpenItem → Bool} {fired : List OpenItem} (same : ∀ a ∈ fired, ∀ b ∈ fired, linked a b = linked' a b) :
    ∀ (fuel : Nat) (members : List OpenItem), (∀ m ∈ members, m ∈ fired) → contestOf linked fired fuel members = contestOf linked' fired fuel members
  | 0, _, _ => rfl
  | fuel + 1, members, held => by
    have grown : (fired.filter fun item => members.any fun member => member.id == item.id || linked member item) =
        fired.filter fun item => members.any fun member => member.id == item.id || linked' member item :=
      List.filter_congr fun item inside => by
        rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
        exact exists_congr fun member => and_congr_right fun there => by rw [same member (held member there) item inside]
    unfold contestOf
    dsimp only
    rw [grown]
    split
    · rfl
    · exact contestOf_congr same fuel _ fun m inside => (List.mem_filter.mp inside).1

/-- A contest's walk asks only what its own members are withdrawn by. -/
theorem walk_congr {withdraws withdraws' : OpenItem → OpenItem → Bool} {pending contest : List OpenItem}
    (same : ∀ a, ∀ b ∈ contest, withdraws a b = withdraws' a b) : walk ctx withdraws pending contest = walk ctx withdraws' pending contest := by
  let P : List OpenItem × List OpenItem → Prop := fun progress => ∀ a ∈ progress.1, a ∈ contest
  have fire : ∀ (progress : List OpenItem × List OpenItem) (member : OpenItem), P progress →
      ((progress.1.filter fun other => other.id != member.id && !withdraws member other, progress.2 ++ [member]) : List OpenItem × List OpenItem) =
        (progress.1.filter fun other => other.id != member.id && !withdraws' member other, progress.2 ++ [member]) ∧
      P (progress.1.filter fun other => other.id != member.id && !withdraws member other, progress.2 ++ [member]) := fun progress member held =>
    ⟨by rw [List.filter_congr fun other inside => by rw [same member other (held other inside)]],
      fun a inside => held a (List.mem_filter.mp inside).1⟩
  obtain ⟨first, kept⟩ := foldl_inv_congr (P := P) (f := fun progress member =>
        if progress.1.any (·.id == member.id) then
          (progress.1.filter fun other => other.id != member.id && !withdraws member other, progress.2 ++ [member]) else progress)
      (g := fun progress member =>
        if progress.1.any (·.id == member.id) then
          (progress.1.filter fun other => other.id != member.id && !withdraws' member other, progress.2 ++ [member]) else progress) pending
      (fun progress member _ held => by
        split
        · exact fire progress member held
        · exact ⟨rfl, held⟩) (contest, []) fun a inside => inside
  unfold walk
  dsimp only
  rw [← first]
  congr 1
  refine foldlM_inv_congr (P := P) _ (fun progress choice _ held => ?_) _ kept
  have listed : ∀ member ∈ progress.1.filter fun member => ctx.program.publicId member.element == choice.element, member ∈ contest :=
    fun member inside => held member (List.mem_filter.mp inside).1
  have asked : ((progress.1.filter fun member => ctx.program.publicId member.element == choice.element).any fun member =>
        (progress.1.filter fun member => ctx.program.publicId member.element == choice.element).any (withdraws member ·)) =
      (progress.1.filter fun member => ctx.program.publicId member.element == choice.element).any fun member =>
        (progress.1.filter fun member => ctx.program.publicId member.element == choice.element).any (withdraws' member ·) := by
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    refine exists_congr fun member => and_congr_right fun _ => ?_
    rw [List.any_eq_true, List.any_eq_true]
    exact exists_congr fun other => and_congr_right fun inside => by rw [same member other (listed other inside)]
  obtain ⟨folded, keeps⟩ := foldl_inv_congr (P := P)
    (f := fun progress member => ((progress.1.filter fun other => other.id != member.id && !withdraws member other, progress.2 ++ [member]) : List OpenItem × List OpenItem))
    (g := fun progress member => (progress.1.filter fun other => other.id != member.id && !withdraws' member other, progress.2 ++ [member]))
    (progress.1.filter fun member => ctx.program.publicId member.element == choice.element) (fun progress member _ held => fire progress member held) progress held
  rw [asked]
  split
  · exact ⟨rfl, fun _ ran => by cases ran⟩
  · exact ⟨by rw [← folded], fun _ ran => by cases ran; exact keeps⟩

/-- The firings the contests of `fired` leave, one contest at a time (`resolveContests`). -/
def settled (ctx : Ctx) (withdraws : OpenItem → OpenItem → Bool) (pending fired : List OpenItem) : Except Failure (List OpenItem × List ItemKey) :=
  fired.foldlM (fun (firings, handled) item => do
    if handled.contains item.id then pure (firings, handled)
    else
      match contestOf (fun a b => withdraws a b || withdraws b a) fired fired.length [item] with
      | [only] => pure (firings ++ [only], handled ++ [only.id])
      | contest => pure (firings ++ (← walk ctx withdraws pending contest), handled ++ contest.map (·.id))) ([], [])

theorem settled_congr {withdraws withdraws' : OpenItem → OpenItem → Bool} {pending fired : List OpenItem}
    (same : ∀ a, ∀ b ∈ fired, withdraws a b = withdraws' a b) : settled ctx withdraws pending fired = settled ctx withdraws' pending fired := by
  unfold settled
  refine Laws.Hooks.foldlM_congr (fun item inside made => ?_) _
  obtain ⟨firings, handled⟩ := made
  dsimp only
  have one : ∀ m ∈ [item], m ∈ fired := fun m there => by rw [List.mem_singleton.mp there]; exact inside
  rw [← contestOf_congr (linked := fun a b => withdraws a b || withdraws b a) (linked' := fun a b => withdraws' a b || withdraws' b a)
    (fun a ina b inb => by rw [same a b inb, same b a ina]) fired.length [item] one]
  have among := Laws.Subscriptions.contestOf_sub (linked := fun a b => withdraws a b || withdraws b a) fired.length [item] one
  split
  · rfl
  · split
    · rfl
    · rw [walk_congr fun a b there => same a b (among b there)]

theorem settled_from {withdraws : OpenItem → OpenItem → Bool} {pending fired firings : List OpenItem} {handled : List ItemKey}
    (ran : settled ctx withdraws pending fired = .ok (firings, handled)) : ∀ x ∈ firings, x ∈ fired ∨ x ∈ pending := by
  unfold settled at ran
  refine Laws.foldlM_holds (holds := fun pair : List OpenItem × List ItemKey => ∀ x ∈ pair.1, x ∈ fired ∨ x ∈ pending) _
    (fun pair item next inside held stepped => ?_) _ _ (by simp) ran
  obtain ⟨made, seen⟩ := pair
  dsimp only at stepped
  have one : ∀ m ∈ [item], m ∈ fired := fun m there => by rw [List.mem_singleton.mp there]; exact inside
  split at stepped
  · cases stepped; exact held
  · split at stepped
    · rename_i only contested
      cases stepped
      intro x member
      rcases List.mem_append.mp member with old | new
      · exact held x old
      · rw [List.mem_singleton.mp new]
        exact .inl (Laws.Subscriptions.contestOf_sub _ [item] one only (by rw [contested]; exact List.mem_singleton_self _))
    · obtain ⟨walked, walking, stepped⟩ := Laws.ok_bind stepped
      cases stepped
      intro x member
      rcases List.mem_append.mp member with old | new
      · exact held x old
      · exact (PilotAccuracy.walk_from walking x new).imp_left fun there => Laws.Subscriptions.contestOf_sub _ [item] one x there

/-- Whether one of `fired`'s firing takes another, as `resolveContests` looks it up. -/
def takesOf (ctx : Ctx) (s : State) (fired : List OpenItem) (member other : OpenItem) : Bool :=
  (((fired.map fun item => (item.id, withdrawnBy ctx s item)).lookup member.id).getD []).contains other.id

theorem takesOf_congr {fired : List OpenItem} {other : OpenItem}
    (same : ∀ a ∈ fired, (withdrawnBy ctx s' a).contains other.id = (withdrawnBy ctx s a).contains other.id) (member : OpenItem) :
    takesOf ctx s' fired member other = takesOf ctx s fired member other := by
  unfold takesOf
  induction fired with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.lookup_cons]
    split
    · exact same a (List.mem_cons_self ..)
    · exact ih fun a inside => same a (List.mem_cons_of_mem _ inside)

/-- The items an earlier write's firing does not take. -/
def standing (ctx : Ctx) (s : State) (earlier fired : List OpenItem) : List OpenItem :=
  fired.filter fun item => !((earlier.filter fun item => (withdrawal ctx item).isSome).flatMap (withdrawnBy ctx s)).contains item.id

theorem resolve_eq (s : State) (earlier fired : List OpenItem) : resolveContests ctx s earlier fired =
    match settled ctx (takesOf ctx s (standing ctx s earlier fired)) (earlier.filter fun item => (withdrawal ctx item).isSome) (standing ctx s earlier fired) with
    | .error failure => .error failure
    | .ok (firings, _) => if !overtakes ctx s (earlier ++ firings) then .ok (firings, [])
        else if overtakes ctx s (earlier ++ (settleOvertaken ctx s firings).1) then .error (.unsupported "interrupted-before-wait")
        else .ok (settleOvertaken ctx s firings) := by
  have unfolded : resolveContests ctx s earlier fired =
      (settled ctx (takesOf ctx s (standing ctx s earlier fired)) (earlier.filter fun item => (withdrawal ctx item).isSome) (standing ctx s earlier fired)).bind
        fun (firings, _) => if !overtakes ctx s (earlier ++ firings) then .ok (firings, [])
          else if overtakes ctx s (earlier ++ (settleOvertaken ctx s firings).1) then .error (.unsupported "interrupted-before-wait")
          else .ok (settleOvertaken ctx s firings) := by
    unfold resolveContests settled takesOf standing
    refine congr (congrArg Except.bind ?_) (funext fun made => ?_)
    · refine Laws.Hooks.foldlM_congr (fun item _ made => ?_) _
      obtain ⟨firings, handled⟩ := made
      dsimp only
      split
      · rfl
      · generalize contestOf _ _ _ _ = group
        rcases group with _ | ⟨one, _ | ⟨two, rest⟩⟩ <;> rfl
    obtain ⟨firings, handled⟩ := made
    dsimp only
    cases overtakes ctx s (earlier ++ firings) with
    | false => rfl
    | true => cases settleOvertaken ctx s firings; rfl
  rw [unfolded]
  cases settled ctx (takesOf ctx s (standing ctx s earlier fired)) (earlier.filter fun item => (withdrawal ctx item).isSome) (standing ctx s earlier fired) <;> rfl

theorem find?_same {α : Type} {p q : α → Bool} : ∀ (l : List α), (∀ a ∈ l, p a = q a) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: rest, same => by
    rw [List.find?_cons, List.find?_cons, same a (List.mem_cons_self ..), find?_same rest fun a inside => same a (List.mem_cons_of_mem _ inside)]

/-- **What resolving the contests of one evaluation reads**, success or refusal. -/
theorem resolveContests_seen (formed : WellFormed program s) (formed' : WellFormed program s') {earlier fired : List OpenItem}
    (agree : ∀ c, ContestReads ctx (earlier ++ fired) s c → c.Agree s s') :
    resolveContests ctx s' earlier fired = resolveContests ctx s earlier fired := by
  have taken : ∀ a ∈ earlier ++ fired, ∀ b ∈ earlier ++ fired, (withdrawnBy ctx s' a).contains b.id = (withdrawnBy ctx s a).contains b.id := fun a ina b inb => by
    rw [withdrawnBy_contains formed, withdrawnBy_contains formed']
    cases withdraws : withdrawal ctx a with
    | none => rfl
    | some withdraw =>
      have entry := agree _ (.entry inb)
      simp only [Cell.Agree] at entry
      rw [Option.any_some, Option.any_some, entry]
      cases stored : s.openItems[b.id]? with
      | none => rfl
      | some there => rw [Option.any_some, Option.any_some, lost_seen fun c reads => agree c (.taken ina inb withdraws stored reads)]
  have around : ∀ a ∈ earlier ++ fired, ∀ b ∈ earlier ++ fired, interruptsAround ctx s' a b = interruptsAround ctx s a b := fun a ina b inb => by
    unfold interruptsAround
    cases withdraws : withdrawal ctx a with
    | none => rfl
    | some withdraw => rw [Option.any_some, Option.any_some, region_seen fun c reads => agree c (.around ina inb withdraws reads)]
  have over : ∀ sequence : List OpenItem, (∀ x ∈ sequence, x ∈ earlier ++ fired) → overtakes ctx s' sequence = overtakes ctx s sequence := fun sequence among => by
    unfold overtakes
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    refine exists_congr fun pair => and_congr_right fun inside => ?_
    obtain ⟨later, index⟩ := pair
    have there : later ∈ sequence := (List.mem_zipIdx' inside).2 ▸ List.getElem_mem _
    dsimp only
    rw [List.any_eq_true, List.any_eq_true]
    refine exists_congr fun first => and_congr_right fun before => ?_
    have at_ := around later (among later there) first (among first (List.mem_of_mem_take before))
    unfold interruptsAround at at_
    cases withdraws : withdrawal ctx later with
    | none => rfl
    | some withdraw => rw [withdraws, Option.any_some, Option.any_some] at at_; simp only [Option.map_some, Option.getD_some, at_]
  have left : standing ctx s' earlier fired = standing ctx s earlier fired := by
    unfold standing
    refine List.filter_congr fun item inside => ?_
    congr 1
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_flatMap, List.mem_flatMap]
    refine exists_congr fun a => and_congr_right fun there => ?_
    rw [← List.contains_iff_mem, ← List.contains_iff_mem, taken a (List.mem_append_left _ (List.mem_filter.mp there).1) item (List.mem_append_right _ inside)]
  have standing_sub : ∀ x ∈ standing ctx s earlier fired, x ∈ earlier ++ fired := fun x inside => List.mem_append_right _ (List.mem_filter.mp inside).1
  rw [resolve_eq, resolve_eq, left, settled_congr (withdraws' := takesOf ctx s (standing ctx s earlier fired)) fun a b inb =>
    takesOf_congr (fun a ina => taken a (standing_sub a ina) b (standing_sub b inb)) a]
  cases ran : settled ctx (takesOf ctx s (standing ctx s earlier fired)) (earlier.filter fun item => (withdrawal ctx item).isSome) (standing ctx s earlier fired) with
  | error => rfl
  | ok made =>
    obtain ⟨firings, handled⟩ := made
    have from_ : ∀ x ∈ firings, x ∈ earlier ++ fired := fun x inside => (settled_from ran x inside).elim (standing_sub x) fun pending =>
      List.mem_append_left _ (List.mem_filter.mp pending).1
    have both : ∀ more : List OpenItem, (∀ x ∈ more, x ∈ firings) → ∀ x ∈ earlier ++ more, x ∈ earlier ++ fired := fun more fewer x inside =>
      (List.mem_append.mp inside).elim (List.mem_append_left _) fun there => from_ x (fewer x there)
    have dropped : settleOvertaken ctx s' firings = settleOvertaken ctx s firings := by
      unfold settleOvertaken
      split
      · rfl
      · clear ran both
        induction firings with
        | nil => rfl
        | cons item rest ih =>
          have sub := fun x inside => from_ x (List.mem_cons_of_mem _ inside)
          have next := ih sub
          rw [List.foldr_cons, List.foldr_cons, next]
          have fewer := (Laws.Subscriptions.settleOvertaken_settles ctx s rest).1
          unfold settleOvertaken at fewer
          rename_i mode
          rw [mode] at fewer
          dsimp only at fewer
          generalize List.foldr _ _ rest = made at fewer ⊢
          obtain ⟨fires, facts⟩ := made
          have here := from_ item (List.mem_cons_self ..)
          have found : fires.find? (interruptsAround ctx s' · item) = fires.find? (interruptsAround ctx s · item) :=
            find?_same _ fun later inside => around later (sub later (fewer later inside)) item here
          have keyed : ∀ a ∈ earlier ++ fired, s'.occurrence? a.id.occurrence = s.occurrence? a.id.occurrence ∧
              ∀ occurrence, s.occurrence? a.id.occurrence = some occurrence → s'.keyOf occurrence = s.keyOf occurrence := fun a ina =>
            ⟨occurrence?_seen (agree _ (.record ina)), fun occurrence stands =>
              keyOf_seen (fun c chain => agree c (.named ina (Option.filter_eq_some_iff.mp stands).1 chain)) (agree _ .instanceId)⟩
          dsimp only
          rw [found]
          cases later_ : fires.find? (interruptsAround ctx s · item) with
          | none => rfl
          | some later =>
            have there := keyed later (sub later (fewer later (List.mem_of_find?_eq_some later_)))
            have own := keyed item here
            simp only [Option.bind_eq_bind, Option.bind_some, own.1, there.1]
            cases first : s.occurrence? item.id.occurrence with
            | none => rfl
            | some one =>
              cases second : s.occurrence? later.id.occurrence with
              | none => rfl
              | some two => simp only [Option.bind_some, own.2 one first, there.2 two second]
    simp only [dropped, over _ (both firings fun _ inside => inside),
      over _ (both _ (Laws.Subscriptions.settleOvertaken_settles ctx s firings).1)]

end PilotContests

end

section
/-! Scratch (K5b reprice Q3): the `written` clause's locality half filled for the registered offer
(`Feature.Subscriptions.offerWrites`), in Subscriptions' own vocabulary: what one write's offer reads of the state and the
evaluator (`Laws.Hooks.Declared`, which `Laws.Data.evaluate_reads` discharges for the registered evaluator). -/

namespace PilotQ3.Offer

open Kernel Kernel.Laws.State Kernel.Laws.Cells Kernel.Feature.Subscriptions
open Kernel.Laws.Hooks (Declared)

/-! ## The predicate: the evaluator frame law suffices -/

/-- **A Conditional's predicate reads the names its condition declares at its home scope, and the clock**: through
`Declared`, the evaluator frame law (`Laws.Data.evaluate_reads` for the registered evaluator). -/
theorem predicateHolds_reads {ctx : Ctx} (declared : Declared ctx) {scope : ScopeOccurrenceId} {condition : Expression} {s s' : State}
    (agree : ∀ c, EvalAt scope (expressionReads condition) c → c.Agree s s') :
    predicateHolds ctx s' scope condition = predicateHolds ctx s scope condition := by
  obtain ⟨variables, context, alike⟩ := evalContext_sameAt (program := ctx.program) agree
  unfold predicateHolds
  rw [context, declared.expression alike]

/-! ## Where an item's condition reads from -/

/-- What an item's home scope reads: its owner's entry of the owner index and the scope occurrences listed there. -/
inductive HomeReads (s : State) (item : OpenItem) : Cell → Prop where
  | owners : HomeReads s item (.owners (homeOwner item))
  | scope {k} : k ∈ (s.owners.getD (homeOwner item) ∅).keys → HomeReads s item (.scope k)

theorem homeScope_seen {s s' : State} {item : OpenItem} (agree : ∀ c, HomeReads s item c → c.Agree s s') :
    homeScope s' item = homeScope s item := by
  have index := agree _ .owners
  simp only [Cell.Agree] at index
  have inner : s'.owners.getD (homeOwner item) ∅ = s.owners.getD (homeOwner item) ∅ := by
    simp only [Std.ExtTreeMap.getD_eq_getD_getElem?, index]
  have owned : s'.ownedBy (homeOwner item) = s.ownedBy (homeOwner item) := by
    simp only [State.ownedBy, ownedIn, inner]
    refine filterMap_same _ fun k inside => ?_
    have := agree _ (.scope inside)
    simp only [Cell.Agree] at this
    rw [this]
  simp only [homeScope, State.ownScope, State.localScope?, owned]

/-! ## How deep an item sits -/

private theorem depthGo_step {s : State} : ∀ (fuel : Nat) (x : ScopeOccurrenceId) (behind : List ScopeOccurrenceId) (levels : Nat),
    behind.Nodup → (∀ y ∈ behind, y ∈ s.scopeMap ∧ x.segments.length < y.segments.length) → s.scopeMap.size ≤ fuel + behind.length →
    depth.go s (fuel + 1) x levels = depth.go s fuel x levels
  | 0, x, behind, levels, distinct, standing, enough => by
    cases found : (s.scopeOf? x).bind (·.parent) with
    | none => simp only [depth.go, found]
    | some parent =>
      obtain ⟨stands, -⟩ := climbs_parent found
      have := (List.nodup_cons.mpr ⟨fun inside => absurd (standing x inside).2 (Nat.lt_irrefl _), distinct⟩).length_le_of_subset
        (l₂ := s.scopeMap.keys) fun y inside => by
          rcases List.mem_cons.mp inside with rfl | later
          · exact Std.ExtTreeMap.mem_keys.mpr stands
          · exact Std.ExtTreeMap.mem_keys.mpr (standing y later).1
      rw [Std.ExtTreeMap.length_keys] at this
      simp only [List.length_cons] at this
      omega
  | fuel + 1, x, behind, levels, distinct, standing, enough => by
    cases found : (s.scopeOf? x).bind (·.parent) with
    | none => simp only [depth.go, found]
    | some parent =>
      obtain ⟨stands, segment, longer⟩ := climbs_parent found
      have next := depthGo_step (s := s) fuel parent (x :: behind) (levels + 1)
        (List.nodup_cons.mpr ⟨fun inside => absurd (standing x inside).2 (Nat.lt_irrefl _), distinct⟩)
        (fun y inside => by
          rcases List.mem_cons.mp inside with rfl | later
          · exact ⟨stands, by rw [longer]; simp⟩
          · have := standing y later
            rw [longer] at this
            exact ⟨this.1, by have := this.2; simp only [List.length_cons] at this; omega⟩)
        (by simp only [List.length_cons]; omega)
      rw [depth.go.eq_def, depth.go.eq_def (fuel := fuel + 1)]
      simp only [found]
      exact next

private theorem depthGo_enough (s : State) (x : ScopeOccurrenceId) (levels more : Nat) :
    depth.go s (s.scopeMap.size + more) x levels = depth.go s s.scopeMap.size x levels := by
  induction more with
  | zero => rfl
  | succ more ih =>
    rw [← ih, ← Nat.add_assoc]
    exact depthGo_step _ x [] levels .nil (fun _ h => (nomatch h)) (by simp only [List.length_nil]; omega)

/-- **An item's depth reads the scope occurrences above its scope**, and no count of the others. -/
theorem depth_seen {s s' : State} {item : OpenItem} (agree : ∀ y, Above item.scope y → (Cell.scope y).Agree s s') :
    depth s' item = depth s item := by
  have walk : ∀ fuel y levels, Above item.scope y → depth.go s' fuel y levels = depth.go s fuel y levels := by
    intro fuel
    induction fuel with
    | zero => intro y levels _; cases s'.scopeOf? y <;> cases s.scopeOf? y <;> rfl
    | succ fuel ih =>
      intro y levels above
      have same : s'.scopeOf? y = s.scopeOf? y := by
        have := agree y above
        simp only [Cell.Agree] at this
        simp only [State.scopeOf?, this]
      cases found : (s.scopeOf? y).bind (·.parent) with
      | none => simp only [depth.go, same, found]
      | some parent =>
        obtain ⟨_, segment, longer⟩ := climbs_parent found
        rw [depth.go.eq_def, depth.go.eq_def (state := s)]
        simp only [same, found]
        exact ih parent (levels + 1) (List.IsSuffix.trans ⟨[segment], by simp [longer]⟩ above)
  unfold depth
  rw [← depthGo_enough s' item.scope _ s.scopeMap.size, ← depthGo_enough s item.scope _ s'.scopeMap.size, Nat.add_comm s.scopeMap.size,
    walk _ _ _ (List.suffix_refl _)]

/-! ## The candidates one write is offered to -/

theorem itemList_filter (m : OpenItems) (p : OpenItem → Bool) :
    itemList (m.filter fun _ item => p item) = (itemList m).filter p := by
  simp only [itemList, Std.ExtTreeMap.toList_filter, List.filter_map]; rfl

theorem offer_seen {ctx : Ctx} {s s' : State} {write : WriteEvent} {item : OpenItem}
    (home : ∀ c, HomeReads s item c → c.Agree s s') (above : ∀ y, Above (homeScope s item) y → (Cell.scope y).Agree s s') :
    offer ctx s' write item = offer ctx s write item := by
  unfold offer
  rw [homeScope_seen home, inSubtree_seen above]

/-! ## Composition from one state, the later footprint read off the run -/

/-- The footprint `G` gives the state and result `f` leaves from `s`. -/
def after {α : Type} (f : State → Except Failure (State × α)) (G : α → State → Kernel.Laws.Cells.Footprint) (s : State) : Kernel.Laws.Cells.Footprint :=
  match f s with
  | .ok (t, a) => G a t
  | .error _ => ⟨fun _ => False, fun _ => False⟩

/-! ## One item's evaluation -/

/-- The kind an edge evaluation records for `item`, read `value`. -/
def recorded (detail : ConditionalWaitDetail) (value : Bool) : OpenKind := .conditional { detail with lastValue := some value }

/-- What evaluating `item` reads: where its condition reads from, the names it declares there and the clock; under
`edge` also the item's own entry, which it records the value in. -/
inductive EvalReads (ctx : Ctx) (item : OpenItem) (trigger : ConditionTrigger) (s : State) : Cell → Prop where
  | home {c} : HomeReads s item c → EvalReads ctx item trigger s c
  | eval {c} : EvalAt (homeScope s item) (expressionReads trigger.condition) c → EvalReads ctx item trigger s c
  | own : ctx.program.options.conditionalRetrigger = .edge → EvalReads ctx item trigger s (.item item.id)

/-- What it writes under `edge`: the item's entry, and every scan the entry before or after satisfies. -/
inductive EvalWrites (ctx : Ctx) (item : OpenItem) (s : State) : Cell → Prop where
  | own : ctx.program.options.conditionalRetrigger = .edge → EvalWrites ctx item s (.item item.id)
  | scan {p detail} : ctx.program.options.conditionalRetrigger = .edge → item.kind.view.conditional = some detail →
      ((s.openItems[item.id]?).any p ∨ ∃ value, (s.openItems[item.id]?).any fun stored => p { stored with kind := recorded detail value }) →
      EvalWrites ctx item s (.itemsWhere p)

/-- A rekind of `id` to `kind`, in two states that hold one entry at `id`, keeps every scan they agreed on. -/
theorem rekind_scan {s s' : State} {id : ItemKey} {kind : OpenKind} {p : OpenItem → Bool}
    (own : s'.openItems[id]? = s.openItems[id]?) (scan : (s'.openItems.filter fun _ item => p item) = s.openItems.filter fun _ item => p item) :
    ((s'.rekindItem id kind).openItems.filter fun _ item => p item) = (s.rekindItem id kind).openItems.filter fun _ item => p item := by
  refine Std.ExtTreeMap.ext_getElem? fun k => ?_
  have at_ := congrArg (·[k]?) scan
  simp only [Std.ExtTreeMap.getElem?_filter'] at at_
  simp only [State.rekindItem, Std.ExtTreeMap.getElem?_filter', Std.ExtTreeMap.getElem?_modify]
  split
  · rename_i same
    rw [Std.LawfulEqCmp.eq_of_compare same] at own ⊢
    rw [own]
  · exact at_

/-- A rekind leaves a scan neither the entry before nor after satisfies. -/
theorem rekind_unscanned {s : State} {id : ItemKey} {kind : OpenKind} {p : OpenItem → Bool}
    (before : (s.openItems[id]?).any p = false) (after : (s.openItems[id]?).any (fun stored => p { stored with kind }) = false) :
    ((s.rekindItem id kind).openItems.filter fun _ item => p item) = s.openItems.filter fun _ item => p item := by
  refine Std.ExtTreeMap.ext_getElem? fun k => ?_
  simp only [State.rekindItem, Std.ExtTreeMap.getElem?_filter', Std.ExtTreeMap.getElem?_modify]
  split
  · rename_i same
    obtain rfl := Std.LawfulEqCmp.eq_of_compare same
    cases found : s.openItems[id]? with
    | none => rfl
    | some stored =>
      rw [found] at before after
      simp only [Option.any_some] at before after
      simp [Option.filter, before, after]
  · rfl

theorem rekind_item {s : State} {id k : ItemKey} {kind : OpenKind} (other : id ≠ k) :
    (Cell.item k).Agree s (s.rekindItem id kind) := by
  simp only [Cell.Agree, State.rekindItem, Std.ExtTreeMap.getElem?_modify]
  split
  · rename_i same; exact absurd (Std.LawfulEqCmp.eq_of_compare same) other
  · rfl

/-- **One item's evaluation is local**, in either retrigger mode, from any state. -/
theorem evaluateItem_local {ctx : Ctx} (declared : Declared ctx) (item : OpenItem) (trigger : ConditionTrigger) {Holds : State → Prop}
    (s : State) :
    LocalAt Holds (evaluateItem ctx item trigger) ⟨EvalReads ctx item trigger s, EvalWrites ctx item s⟩ s := by
  intro s' _ agree t a ran
  have home := homeScope_seen (s := s) (s' := s') fun c h => agree c (.home h)
  have value := predicateHolds_reads (s := s) (s' := s') declared (scope := homeScope s item) (condition := trigger.condition)
    fun c h => agree c (.eval h)
  unfold evaluateItem at ran ⊢
  cases conditional : item.kind.view.conditional with
  | none =>
    simp only [conditional] at ran ⊢
    cases ran
    refine ⟨s', rfl, fun c => ⟨fun w _ => ?_, fun _ => ⟨.refl c _, .refl c _⟩⟩⟩
    cases w with
    | own mode => exact agree _ (.own mode)
    | scan _ some _ => rw [conditional] at some; cases some
  | some detail =>
    simp only [conditional, bind, Except.bind] at ran ⊢
    rw [home, value]
    cases holds : predicateHolds ctx s (homeScope s item) trigger.condition with
    | error e => rw [holds] at ran; cases ran
    | ok v =>
      rw [holds] at ran
      dsimp only at ran ⊢
      cases mode : ctx.program.options.conditionalRetrigger with
      | eachWrite =>
        rw [mode] at ran; cases ran
        refine ⟨s', rfl, fun c => ⟨fun w => ?_, fun _ => ⟨.refl c _, .refl c _⟩⟩⟩
        cases w with
        | own edge => rw [mode] at edge; cases edge
        | scan edge => rw [mode] at edge; cases edge
      | edge =>
        rw [mode] at ran; cases ran
        refine ⟨_, rfl, fun c => ⟨fun w scanned => ?_, fun unwritten => ?_⟩⟩
        · have own := agree _ (.own mode)
          simp only [Cell.Agree] at own
          cases w with
          | own _ => simp only [Cell.Agree, State.rekindItem, Std.ExtTreeMap.getElem?_modify_self, own]
          | scan _ _ _ => exact rekind_scan own (scanned trivial)
        · refine ⟨?_, ?_⟩
          · cases c with
            | item k =>
              by_cases same : item.id = k
              · subst same; exact absurd (.own mode) unwritten
              · exact rekind_item same
            | itemsWhere p =>
              have before : (s.openItems[item.id]?).any p = false := by
                cases h : (s.openItems[item.id]?).any p
                · rfl
                · exact absurd (.scan mode conditional (.inl h)) unwritten
              have after : (s.openItems[item.id]?).any (fun stored => p { stored with kind := recorded detail v }) = false := by
                cases h : (s.openItems[item.id]?).any (fun stored => p { stored with kind := recorded detail v })
                · rfl
                · exact absurd (.scan mode conditional (.inr ⟨v, h⟩)) unwritten
              simp only [Cell.Agree]
              exact rekind_unscanned before after
            | _ => rfl
          · have own := agree _ (.own mode)
            simp only [Cell.Agree] at own
            cases c with
            | item k =>
              by_cases same : item.id = k
              · subst same; exact absurd (.own mode) unwritten
              · exact rekind_item same
            | itemsWhere p =>
              have before : (s'.openItems[item.id]?).any p = false := by
                rw [own]
                cases h : (s.openItems[item.id]?).any p
                · rfl
                · exact absurd (.scan mode conditional (.inl h)) unwritten
              have after : (s'.openItems[item.id]?).any (fun stored => p { stored with kind := recorded detail v }) = false := by
                rw [own]
                cases h : (s.openItems[item.id]?).any (fun stored => p { stored with kind := recorded detail v })
                · rfl
                · exact absurd (.scan mode conditional (.inr ⟨v, h⟩)) unwritten
              simp only [Cell.Agree]
              exact rekind_unscanned before after
            | _ => rfl

/-! ## A sort whose order agrees on its members -/

theorem merge_congr {α : Type} {le le' : α → α → Bool} : ∀ (xs ys : List α),
    (∀ a ∈ xs ++ ys, ∀ b ∈ xs ++ ys, le a b = le' a b) → List.merge xs ys le = List.merge xs ys le'
  | [], ys, _ => by simp
  | x :: xs, [], _ => by simp
  | x :: xs, y :: ys, same => by
    have here : le x y = le' x y := same x (by simp) y (by simp)
    have left : ∀ a, a ∈ xs ++ y :: ys → a ∈ x :: xs ++ y :: ys := fun a inside => List.mem_cons_of_mem x inside
    have right : ∀ a, a ∈ x :: xs ++ ys → a ∈ x :: xs ++ y :: ys := fun a inside => by
      rcases List.mem_append.mp inside with l | r
      · exact List.mem_append_left _ l
      · exact List.mem_append_right _ (List.mem_cons_of_mem y r)
    rw [List.cons_merge_cons, List.cons_merge_cons, here]
    split
    · rw [merge_congr xs (y :: ys) fun a inside b inside' => same a (left a inside) b (left b inside')]
    · rw [merge_congr (x :: xs) ys fun a inside b inside' => same a (right a inside) b (right b inside')]
termination_by xs ys => xs.length + ys.length

open List.MergeSort.Internal in
theorem mergeSort_congr {α : Type} {le le' : α → α → Bool} : ∀ (l : List α),
    (∀ a ∈ l, ∀ b ∈ l, le a b = le' a b) → l.mergeSort le = l.mergeSort le'
  | [], _ => by simp
  | [a], _ => by simp
  | a :: b :: xs, same => by
    have : (splitInTwo ⟨a :: b :: xs, rfl⟩).1.1.length < xs.length + 1 + 1 := by simp [List.MergeSort.Internal.splitInTwo_fst]; omega
    have : (splitInTwo ⟨a :: b :: xs, rfl⟩).2.1.length < xs.length + 1 + 1 := by simp [List.MergeSort.Internal.splitInTwo_snd]; omega
    have whole := List.MergeSort.Internal.splitInTwo_fst_append_splitInTwo_snd (⟨a :: b :: xs, rfl⟩ : { l : List α // l.length = xs.length + 2 })
    have inFirst : ∀ c ∈ (splitInTwo (⟨a :: b :: xs, rfl⟩ : { l : List α // l.length = xs.length + 2 })).1.1, c ∈ a :: b :: xs :=
      fun c inside => by have m := List.mem_append_left (splitInTwo (⟨a :: b :: xs, rfl⟩ : { l : List α // l.length = xs.length + 2 })).2.1 inside; rw [whole] at m; exact m
    have inSecond : ∀ c ∈ (splitInTwo (⟨a :: b :: xs, rfl⟩ : { l : List α // l.length = xs.length + 2 })).2.1, c ∈ a :: b :: xs :=
      fun c inside => by have m := List.mem_append_right (splitInTwo (⟨a :: b :: xs, rfl⟩ : { l : List α // l.length = xs.length + 2 })).1.1 inside; rw [whole] at m; exact m
    unfold List.mergeSort
    dsimp only
    rw [mergeSort_congr _ fun c inside d inside' => same c (inFirst c inside) d (inFirst d inside'),
      mergeSort_congr _ fun c inside d inside' => same c (inSecond c inside) d (inSecond d inside')]
    refine merge_congr _ _ fun c inside d inside' => same c ?_ d ?_
    · rcases List.mem_append.mp inside with l | r
      · exact inFirst c (List.mem_mergeSort.mp l)
      · exact inSecond c (List.mem_mergeSort.mp r)
    · rcases List.mem_append.mp inside' with l | r
      · exact inFirst d (List.mem_mergeSort.mp l)
      · exact inSecond d (List.mem_mergeSort.mp r)
termination_by l => l.length

/-! ## One write's offer -/

abbrev Foot := Kernel.Laws.Cells.Footprint

theorem LocalAt.select {α β : Type} {Holds : State → Prop} {sel : State → β} {g : β → State → Except Failure (State × α)}
    {F : Foot} {R : Cell → Prop} {s : State} (localG : LocalAt Holds (g (sel s)) F s)
    (seen : ∀ s', Holds s' → (∀ c, R c → c.Agree s s') → sel s' = sel s) :
    LocalAt Holds (fun s => g (sel s) s) ⟨fun c => R c ∨ F.reads c, F.writes⟩ s := by
  intro s' holds agree t a ran
  dsimp only at ran ⊢
  rw [seen s' holds fun c r => agree c (.inl r)]
  exact localG s' holds (fun c r => agree c (.inr r)) t a ran

/-- Each item of `l`, evaluated in order from the state the one before leaves; answers those that fire after `fired`. -/
def chain (ctx : Ctx) (fired : List OpenItem) : List (OpenItem × ConditionTrigger) → State → Except Failure (State × List OpenItem)
  | [] => fun s => .ok (s, fired)
  | (item, trigger) :: rest => andThen (evaluateItem ctx item trigger) fun fires => chain ctx (if fires then fired ++ [item] else fired) rest

theorem chain_eq (ctx : Ctx) : ∀ (l : List (OpenItem × ConditionTrigger)) (s : State) (fired : List OpenItem),
    l.foldlM (m := Except Failure) (fun (state, fired) (item, trigger) => do
      let (state, fires) ← evaluateItem ctx item trigger state
      pure (state, if fires then fired ++ [item] else fired)) (s, fired) = chain ctx fired l s
  | [], s, fired => rfl
  | (item, trigger) :: rest, s, fired => by
    simp only [List.foldlM_cons, chain, andThen, bind, Except.bind]
    cases evaluateItem ctx item trigger s with
    | error e => rfl
    | ok r => obtain ⟨t, fires⟩ := r; exact chain_eq ctx rest t _

/-- The offered items of `write` in the order they are evaluated. -/
def ordered (skip : OpenItem → Bool) (ctx : Ctx) (write : WriteEvent) (s : State) : List (OpenItem × ConditionTrigger) :=
  ((writeCandidates ctx s write).filter fun offer => !skip offer.1).mergeSort fun (left, _) (right, _) =>
    depth s left < depth s right || (depth s left == depth s right && ctx.positionLe left.position right.position)

/-- The contests `fired` resolves to after `earlier`, read at the state the evaluations left. -/
def contested (ctx : Ctx) (earlier fired : List OpenItem) (t : State) :
    Except Failure (State × (List OpenItem × List DroppedFact)) :=
  match resolveContests ctx t earlier fired with
  | .error e => .error e
  | .ok r => .ok (t, r)

theorem fireAll_eq (w : Option WriteEvent) (items : List OpenItem) (s : State) :
    fireAll w items s = { s with batchSignals := s.batchSignals ++ items.map fun item => Signal.fire item.id (.condition w) } := by
  unfold fireAll
  induction items generalizing s with
  | nil => simp
  | cons item rest ih => rw [List.foldl_cons, ih]; simp [State.signal]

/-- The firings queued and the dropped facts drafted. -/
def finish (write : Option WriteEvent) (earlier : List OpenItem) (r : List OpenItem × List DroppedFact) (t : State) :
    Except Failure (State × List OpenItem) :=
  .ok (fireAll write r.1 (t.recordDropped r.2), earlier ++ r.1)

def runningCells : Foot := ⟨(· = .running), (· = .running)⟩

theorem finish_local (write : Option WriteEvent) (earlier : List OpenItem) (r : List OpenItem × List DroppedFact) (t : State) :
    LocalAt (fun _ => True) (finish write earlier r) runningCells t := by
  intro t' _ agree u b ran
  unfold finish at ran ⊢
  cases ran
  have running := agree _ rfl
  refine ⟨_, rfl, fun c => ⟨fun w _ => ?_, fun nw => ⟨?_, ?_⟩⟩⟩
  · cases w
    simp only [Cell.Agree, runningOf, Prod.mk.injEq] at running ⊢
    simp only [fireAll_eq, State.recordDropped]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := running
    simp only [h1, h2, h3, h4, h5, h6, h7, and_self]
  · cases c <;> first | exact absurd rfl nw | simp [Cell.Agree, seatIn, runningOf, fireAll_eq, State.recordDropped]
  · cases c <;> first | exact absurd rfl nw | simp [Cell.Agree, seatIn, runningOf, fireAll_eq, State.recordDropped]

/-- One write's offer after `earlier` fired. -/
def offerStep (skip : OpenItem → Bool) (ctx : Ctx) (earlier : List OpenItem) (write : WriteEvent) :
    State → Except Failure (State × List OpenItem) :=
  andThen (fun s => chain ctx [] (ordered skip ctx write s) s) fun fired =>
    andThen (contested ctx earlier fired) (finish write earlier)

/-! ## The offer of every write -/

def offerFold (skip : OpenItem → Bool) (ctx : Ctx) : List WriteEvent → List OpenItem → State → Except Failure (State × List OpenItem)
  | [], earlier => fun s => .ok (s, earlier)
  | w :: ws, earlier => andThen (offerStep skip ctx earlier w) fun earlier' => offerFold skip ctx ws earlier'

theorem fold_eq (skip : OpenItem → Bool) (ctx : Ctx) : ∀ (ws : List WriteEvent) (s : State) (earlier : List OpenItem),
    ws.foldlM (m := Except Failure) (fun (state, earlier) write => do
      let offered := (writeCandidates ctx state write).filter fun offer => !skip offer.1
      let ordered := offered.mergeSort fun (left, _) (right, _) =>
        depth state left < depth state right || (depth state left == depth state right && ctx.positionLe left.position right.position)
      let (state, fired) ← ordered.foldlM (fun (state, fired) (item, trigger) => do
        let (state, fires) ← evaluateItem ctx item trigger state
        pure (state, if fires then fired ++ [item] else fired)) (state, [])
      let (firings, dropped) ← resolveContests ctx state earlier fired
      pure (fireAll (some write) firings (state.recordDropped dropped), earlier ++ firings)) (s, earlier) =
      offerFold skip ctx ws earlier s
  | [], s, earlier => rfl
  | w :: ws, s, earlier => by
    simp only [List.foldlM_cons, offerFold, offerStep, andThen, ordered, contested, finish]
    rw [chain_eq]
    simp only [bind, Except.bind, pure, Except.pure]
    cases chain ctx [] _ s with
    | error e => rfl
    | ok r =>
      obtain ⟨t, fired⟩ := r
      dsimp only
      cases resolveContests ctx t earlier fired with
      | error e => rfl
      | ok r => obtain ⟨firings, dropped⟩ := r; exact fold_eq skip ctx ws _ _

theorem offerBeside_eq (skip : OpenItem → Bool) (ctx : Ctx) (writes : List WriteEvent) (s : State) :
    offerBeside skip ctx writes s = offerFold skip ctx writes [] s := by
  unfold offerBeside
  exact fold_eq skip ctx writes s []

/-! ## The failure half, and the step to `Local` -/

theorem FailsAt.bind' {α β : Type} {Holds Then : State → Prop} {f : State → Except Failure (State × α)}
    {g : α → State → Except Failure (State × β)} {F : Foot} {G : α → State → Foot} {s : State}
    (localF : LocalAt Holds f F s) (failsF : FailsAt Holds f F s) (failsG : ∀ t a, f s = .ok (t, a) → FailsAt Then (g a) (G a t) t)
    (keeps : ∀ s' t a, Holds s' → (∀ c, F.reads c → c.Agree s s') → f s' = .ok (t, a) → Then t) :
    FailsAt Holds (andThen f g) (F.seq (after f G s)) s := by
  intro s' holds agree e ran
  have agreeF : ∀ c, F.reads c → c.Agree s s' := fun c r => agree c (.inl r)
  unfold andThen at ran ⊢
  cases ranF : f s with
  | error e0 =>
    obtain ⟨e', failed⟩ := failsF s' holds agreeF e0 ranF
    rw [failed]; exact ⟨e', rfl⟩
  | ok made =>
    obtain ⟨t, a⟩ := made
    rw [ranF] at ran
    obtain ⟨t', ranF', cells⟩ := localF s' holds agreeF t a ranF
    rw [ranF']
    refine failsG t a ranF t' (keeps s' t' a holds agreeF ranF') (fun c reads => ?_) e ran
    have later : (after f G s).reads c := by unfold after; rw [ranF]; exact reads
    by_cases written : F.writes c
    · exact (cells c).1 written fun scan => agree c (.inr ⟨.inr scan, later⟩)
    · have kept := (cells c).2 written
      exact kept.1.symm.trans ((agree c (.inr ⟨.inl written, later⟩)).trans kept.2)

theorem FailsAt.select {α β : Type} {Holds : State → Prop} {sel : State → β} {g : β → State → Except Failure (State × α)}
    {F : Foot} {R : Cell → Prop} {s : State} (failsG : FailsAt Holds (g (sel s)) F s)
    (seen : ∀ s', Holds s' → (∀ c, R c → c.Agree s s') → sel s' = sel s) :
    FailsAt Holds (fun s => g (sel s) s) ⟨fun c => R c ∨ F.reads c, F.writes⟩ s := by
  intro s' holds agree e ran
  dsimp only at ran ⊢
  rw [seen s' holds fun c r => agree c (.inl r)]
  exact failsG s' holds (fun c r => agree c (.inr r)) e ran

theorem FailsAt.never {α : Type} {Holds : State → Prop} {f : State → Except Failure (State × α)} {F : Foot} {s : State}
    (ok : ∀ e, f s ≠ .error e) : FailsAt Holds f F s := fun _ _ _ e ran => absurd ran (ok e)

theorem FailsAt.weaken {α : Type} {Holds Fewer : State → Prop} {f : State → Except Failure (State × α)} {F : Foot} {s : State}
    (fails : FailsAt Holds f F s) (implies : ∀ s, Fewer s → Holds s) : FailsAt Fewer f F s :=
  fun s' atS' => fails s' (implies s' atS')

theorem evaluateItem_fails {ctx : Ctx} (declared : Declared ctx) (item : OpenItem) (trigger : ConditionTrigger) {Holds : State → Prop}
    (s : State) : FailsAt Holds (evaluateItem ctx item trigger) ⟨EvalReads ctx item trigger s, EvalWrites ctx item s⟩ s := by
  intro s' _ agree e ran
  have home := homeScope_seen (s := s) (s' := s') fun c h => agree c (.home h)
  have value := predicateHolds_reads (s := s) (s' := s') declared (scope := homeScope s item) (condition := trigger.condition)
    fun c h => agree c (.eval h)
  unfold evaluateItem at ran ⊢
  cases conditional : item.kind.view.conditional with
  | none => simp only [conditional] at ran; cases ran
  | some detail =>
    simp only [conditional, bind, Except.bind] at ran ⊢
    rw [home, value]
    cases holds : predicateHolds ctx s (homeScope s item) trigger.condition with
    | error e => exact ⟨e, rfl⟩
    | ok v =>
      rw [holds] at ran
      dsimp only at ran
      cases mode : ctx.program.options.conditionalRetrigger <;> rw [mode] at ran <;> cases ran

end PilotQ3.Offer

end

section
/-! Scratch (K5b Q3, second half): the footprint of a whole offer, told once from the state the offer starts in. Of the
open items an offer touches only those whose condition reads a name of the batch (`wakes`); it evaluates them, records what
they read, resolves the contests of those that fire and queues the firings. `offer_mixed` lets the others be left out where
each of them is accurate or lies out of the writes' reach (`Readied`). -/

namespace PilotOffered

open Kernel Kernel.Laws.Cells Kernel.Feature.Subscriptions PilotQ3.Offer PilotContests
open Kernel.Laws.State
open Kernel.Laws.Hooks (Declared)

local instance : PilotAccuracy.Waits := .all

variable [PilotAccuracy.OpsHold] {ctx : Ctx} {program : Program} {names : List String} {W : OpenItem → Bool} {scans : Prop} {s s' t : State}

/-- A property of an item no evaluation changes. -/
def Blind (W : OpenItem → Bool) : Prop := ∀ (item : OpenItem) (kind : OpenKind), kind.view.conditional.isSome = item.kind.view.conditional.isSome → W { item with kind } = W item

/-! ## A step that is local and fails alike -/

theorem Runs.widen {α : Type} {Holds : State → Prop} {f : State → Except Failure (State × α)} {F G : Kernel.Laws.Cells.Footprint}
    (runs : Runs Holds f F s) (reads : ∀ c, F.reads c → G.reads c) (writes : ∀ c, F.writes c → G.writes c)
    (covers : ∀ c, G.writes c → ¬ c.Scan → G.reads c) : Runs Holds f G s :=
  ⟨runs.located.widen reads writes fun c written keyed => .inr (covers c written keyed),
    fun s' holds agree => runs.fails s' holds fun c inside => agree c (reads c inside)⟩

/-- A run whose answer is read through a function that asks the state nothing. -/
theorem Runs.map {α β : Type} {Holds : State → Prop} {f : State → Except Failure (State × α)} {g : State → Except Failure (State × β)}
    {F : Kernel.Laws.Cells.Footprint} (runs : Runs Holds f F s) (h : α → β) (same : ∀ u, g u = (f u).map fun made => (made.1, h made.2)) :
    Runs Holds g F s := by
  refine ⟨fun s' holds agree t b ran => ?_, fun s' holds agree e ran => ?_⟩ <;> rw [same] at ran ⊢
  · cases first : f s with
    | error => rw [first] at ran; cases ran
    | ok made =>
      rw [first] at ran; cases ran
      obtain ⟨t', ran', cells⟩ := runs.located s' holds agree _ _ first
      exact ⟨t', by rw [ran']; rfl, cells⟩
  · cases first : f s with
    | ok => rw [first] at ran; cases ran
    | error =>
      obtain ⟨e', ran'⟩ := runs.fails s' holds agree _ first
      exact ⟨e', by rw [ran']; rfl⟩

theorem Runs.next {α β : Type} {Holds Then : State → Prop} {f : State → Except Failure (State × α)}
    {g : α → State → Except Failure (State × β)} {F : Kernel.Laws.Cells.Footprint} (covers : ∀ c, F.writes c → ¬ c.Scan → F.reads c)
    (one : Runs Holds f F s) (holds : Holds s) (two : ∀ t a, f s = .ok (t, a) → Runs Then (g a) F t)
    (keeps : ∀ s' t a, Holds s' → (∀ c, F.reads c → c.Agree s s') → f s' = .ok (t, a) → Then t) : Runs Holds (andThen f g) F s where
  located := one.located.next covers holds (fun t a ran => (two t a ran).located) keeps
  fails := fun s' held agree =>
    FailsAt.bind' (G := fun _ _ => F) one.located one.fails (fun t a ran => (two t a ran).fails) keeps s' held fun c reads => by
      refine agree c (reads.elim id fun later => ?_)
      have := later.2
      unfold after at this
      split at this
      · exact this
      · cases this

/-! ## The items a batch wakes -/

/-- Whether the item waits for a condition that reads one of the names. The kind counts: a job that stands on a Conditional's element, before
its begin or after its end, waits for none, and an evaluation leaves it (`evaluateItem`). -/
def wakes (ctx : Ctx) (names : List String) (item : OpenItem) : Bool :=
  item.kind.view.conditional.isSome && (itemCondition? ctx item).any fun trigger => names.any fun name =>
    (expressionReads trigger.condition).all || (expressionReads trigger.condition).names.contains name

theorem wakes_iff {item : OpenItem} : wakes ctx names item = true ↔ item.kind.view.conditional.isSome = true ∧
    ∃ trigger, itemCondition? ctx item = some trigger ∧ ∃ name ∈ names, Laws.IL.Holds (expressionReads trigger.condition) name := by
  unfold wakes Laws.IL.Holds
  simp only [Bool.and_eq_true, Option.any_eq_true, List.any_eq_true, Bool.or_eq_true, List.contains_iff_mem]

/-- Another kind that waits for a condition alike is woken alike. -/
theorem wakes_kind {item : OpenItem} {kind : OpenKind} (keeps : kind.view.conditional.isSome = item.kind.view.conditional.isSome) :
    wakes ctx names { item with kind } = wakes ctx names item := by
  show (kind.view.conditional.isSome && _) = (item.kind.view.conditional.isSome && _)
  rw [keeps]
  rfl

theorem wakes_blind : Blind (wakes ctx names) := fun _ _ => wakes_kind

/-- `item` stands in `s` and is one of `W`, the items a batch wakes or those a unit opened itself. -/
def Woken (W : OpenItem → Bool) (s : State) (item : OpenItem) : Prop :=
  s.openItems[item.id]? = some item ∧ W item = true

/-- What evaluating the items `W` reads, with the scan for them where `scans`. -/
inductive OfferReads (ctx : Ctx) (W : OpenItem → Bool) (scans : Prop) (s : State) : Cell → Prop where
  | running : OfferReads ctx W scans s .running
  | clock : OfferReads ctx W scans s .clock
  | instanceId : OfferReads ctx W scans s .instanceId
  | scan : scans → OfferReads ctx W scans s (.itemsWhere W)
  | entry {item} : Woken W s item → OfferReads ctx W scans s (.item item.id)
  | home {item c} : Woken W s item → HomeReads s item c → OfferReads ctx W scans s c
  | above {item y} : Woken W s item → Above (homeScope s item) y → OfferReads ctx W scans s (.scope y)
  | deep {item y} : Woken W s item → Above item.scope y → OfferReads ctx W scans s (.scope y)
  | binding {item trigger y name} : Woken W s item → itemCondition? ctx item = some trigger → Above (homeScope s item) y →
      Laws.IL.Holds (expressionReads trigger.condition) name → OfferReads ctx W scans s (.binding y name)
  | record {item} : Woken W s item → OfferReads ctx W scans s (.record item.id.occurrence)
  | named {item occurrence y} : Woken W s item → s.occurrenceMap[item.id.occurrence]? = some occurrence → Above occurrence.scope y →
      OfferReads ctx W scans s (.scope y)

inductive OfferWrites (W : OpenItem → Bool) (s : State) : Cell → Prop where
  | running : OfferWrites W s .running
  | entry {item} : Woken W s item → OfferWrites W s (.item item.id)
  | scan {item p kind} : Woken W s item → kind.view.conditional.isSome = true → p { item with kind } = true → OfferWrites W s (.itemsWhere p)

/-- **What an offer of a batch of `names` reads and writes.** -/
def offerCells (ctx : Ctx) (W : OpenItem → Bool) (scans : Prop) (s : State) : Kernel.Laws.Cells.Footprint := ⟨OfferReads ctx W scans s, OfferWrites W s⟩

theorem offer_covers (c : Cell) (written : (offerCells ctx W scans s).writes c) (keyed : ¬ c.Scan) : (offerCells ctx W scans s).reads c := by
  cases written with
  | running => exact .running
  | entry woken => exact .entry woken
  | scan => exact (keyed trivial).elim

/-! ## Along the offer -/

/-- What an offer changes of what it reads: the kinds of items alone. -/
structure Onward (s t : State) : Prop where
  scopes : t.scopeMap = s.scopeMap
  owners : t.owners = s.owners
  variables : t.variables = s.variables
  occurrences : t.occurrenceMap = s.occurrenceMap
  items : ∀ id : ItemKey, ∃ kind : OpenItem → OpenKind, (∀ item, (kind item).view.conditional.isSome = item.kind.view.conditional.isSome) ∧
    t.openItems[id]? = (s.openItems[id]?).map fun (item : OpenItem) => { item with kind := kind item }

theorem Onward.refl (s : State) : Onward s s :=
  ⟨rfl, rfl, rfl, rfl, fun id => ⟨(·.kind), fun _ => rfl, by cases s.openItems[id]? <;> rfl⟩⟩

theorem Onward.trans {u : State} (one : Onward s t) (two : Onward t u) : Onward s u where
  scopes := two.scopes.trans one.scopes
  owners := two.owners.trans one.owners
  variables := two.variables.trans one.variables
  occurrences := two.occurrences.trans one.occurrences
  items id := by
    obtain ⟨first, keeps1, at1⟩ := one.items id
    obtain ⟨second, keeps2, at2⟩ := two.items id
    exact ⟨fun item => second { item with kind := first item }, fun item => (keeps2 _).trans (keeps1 item), by rw [at2, at1, Option.map_map]; rfl⟩

theorem Onward.stored (onward : Onward s t) {id : ItemKey} {item : OpenItem} (found : t.openItems[id]? = some item) :
    ∃ old, s.openItems[id]? = some old ∧ ∃ kind : OpenKind, kind.view.conditional.isSome = old.kind.view.conditional.isSome ∧ item = { old with kind } := by
  obtain ⟨kind, keeps, at_⟩ := onward.items id
  rw [found] at at_
  obtain ⟨old, stored, same⟩ := Option.map_eq_some_iff.mp at_.symm
  exact ⟨old, stored, _, keeps old, same.symm⟩

/-- An item the batch wakes, perhaps under the kind it had before its evaluation. -/
def Known (W : OpenItem → Bool) (s : State) (item : OpenItem) : Prop := ∃ old kind, Woken W s old ∧ item = { old with kind }

theorem homeScope_onward (onward : Onward s t) (item : OpenItem) (kind : OpenKind) : homeScope t { item with kind } = homeScope s item := by
  unfold homeScope State.ownScope State.localScope? State.ownedBy
  rw [onward.owners, onward.scopes]
  rfl

theorem HomeReads.back (onward : Onward s t) {item : OpenItem} {kind : OpenKind} {c : Cell} (reads : HomeReads t { item with kind } c) : HomeReads s item c := by
  cases reads with
  | owners => exact .owners
  | scope inside => rw [onward.owners] at inside; exact .scope inside

/-! ## The four steps of one write's offer -/

variable {writes : List WriteEvent} {write : WriteEvent}

variable {skip : OpenItem → Bool}

/-- The skip that leaves out, besides what `skip` does, what the batch does not wake. -/
def asleep (skip : OpenItem → Bool) (ctx : Ctx) (names : List String) (item : OpenItem) : Bool := skip item || !wakes ctx names item

theorem candidates_filtered (formed : WellFormed program s) : ((writeCandidates ctx s write).filter fun offer => !asleep skip ctx names offer.1) =
    ((itemList (s.openItems.filter fun _ item => wakes ctx names item)).filterMap (offer ctx s write)).filter fun offer => !skip offer.1 := by
  have split_ : ((writeCandidates ctx s write).filter fun offer => !asleep skip ctx names offer.1) =
      ((writeCandidates ctx s write).filter fun offer => wakes ctx names offer.1).filter fun offer => !skip offer.1 := by
    rw [List.filter_filter]; exact congrArg (List.filter · _) (funext fun offer => by unfold asleep; rw [Bool.not_or, Bool.not_not])
  rw [split_]
  refine congrArg _ ?_
  rw [Laws.Subscriptions.offered_eq ctx formed, PilotQ3.Offer.itemList_filter, List.filterMap_filter, List.filter_filterMap]
  refine filterMap_same _ fun item _ => ?_
  unfold offer
  cases itemCondition? ctx item with
  | none => simp
  | some trigger =>
    dsimp only [Option.bind_some]
    split <;> cases woken : wakes ctx names item <;> simp [Option.filter, woken]

theorem ordered_woken {pair : OpenItem × ConditionTrigger} (formed : WellFormed program s) (inside : pair ∈ ordered (asleep skip ctx names) ctx write s) :
    Woken (wakes ctx names) s pair.1 ∧ itemCondition? ctx pair.1 = some pair.2 := by
  obtain ⟨candidate, awake⟩ := List.mem_filter.mp (List.mem_mergeSort.mp inside)
  obtain ⟨stored, condition⟩ := PilotAccuracy.candidate_stored formed.distinct.items candidate
  refine ⟨⟨stored, ?_⟩, condition⟩
  unfold asleep at awake
  rw [Bool.not_or, Bool.not_not, Bool.and_eq_true] at awake
  exact awake.2

/-- Which items one write is offered to, and in which order, reads the woken ones alone. -/
theorem ordered_same (formed : WellFormed program s) (formed' : WellFormed program s') (agree : ∀ c, OfferReads ctx (wakes ctx names) True s c → c.Agree s s') :
    ordered (asleep skip ctx names) ctx write s' = ordered (asleep skip ctx names) ctx write s := by
  have scan := agree _ (.scan trivial)
  simp only [Cell.Agree] at scan
  have same : ((writeCandidates ctx s' write).filter fun offer => !asleep skip ctx names offer.1) =
      (writeCandidates ctx s write).filter fun offer => !asleep skip ctx names offer.1 := by
    rw [candidates_filtered formed, candidates_filtered formed', scan]
    refine congrArg _ ?_
    refine filterMap_same _ fun item inside => ?_
    rw [PilotQ3.Offer.itemList_filter] at inside
    obtain ⟨listed, awake⟩ := List.mem_filter.mp inside
    have woken : Woken (wakes ctx names) s item := ⟨(mem_itemList_keyed formed.distinct.items).mp listed, awake⟩
    exact offer_seen (fun c home => agree c (.home woken home)) fun y above => agree _ (.above woken above)
  unfold ordered
  rw [same]
  refine mergeSort_congr _ fun a ina b inb => ?_
  have own : ∀ pair ∈ (writeCandidates ctx s write).filter fun offer => !asleep skip ctx names offer.1, depth s' pair.1 = depth s pair.1 := fun pair inside =>
    depth_seen fun y above => agree _ (.deep (ordered_woken (write := write) formed (List.mem_mergeSort.mpr inside)).1 above)
  obtain ⟨l, lt⟩ := a
  obtain ⟨r, rt⟩ := b
  simp only [own _ ina, own _ inb]

theorem evaluate_onward {from_ : State} {item : OpenItem} {trigger : ConditionTrigger} {fires : Bool} (before : Onward from_ s) (stands : from_.openItems[item.id]? = some item) (ran : evaluateItem ctx item trigger s = .ok (t, fires)) : Onward s t := by
  unfold evaluateItem at ran
  cases seen : item.kind.view.conditional with
  | none => simp only [seen] at ran; cases ran; exact .refl s
  | some detail =>
    simp only [seen, bind, Except.bind] at ran
    split at ran
    · cases ran
    · split at ran <;> cases ran
      · exact .refl s
      · rename_i value _ _ _
        rw [rekindItem_eq]
        obtain ⟨kind, keeps, there⟩ := before.items item.id
        rw [stands, Option.map_some] at there
        refine ⟨rfl, rfl, rfl, rfl, fun id => ⟨fun old => if compare item.id id = .eq ∧ old.kind.view.conditional.isSome = true then .conditional { detail with lastValue := some value } else old.kind,
          fun old => ?_, ?_⟩⟩
        · dsimp only
          split
          · rename_i both; rw [both.2]; rfl
          · rfl
        simp only [Std.ExtTreeMap.getElem?_modify]
        split
        · rename_i same
          cases Std.LawfulEqCmp.eq_of_compare same
          rw [there]
          simp [keeps item, seen]
        · rename_i other
          cases s.openItems[id]? <;> simp [other]

theorem evaluate_step {from_ : State} {item : OpenItem} {trigger : ConditionTrigger} {fires : Bool} (before : Onward from_ s) (stands : from_.openItems[item.id]? = some item)
    (ran : evaluateItem ctx item trigger s = .ok (t, fires)) : Onward from_ t := before.trans (evaluate_onward before stands ran)

/-- A known item is stored where an offer from `s` has come, in what a Conditional is. -/
theorem Known.entry {item : OpenItem} (known : Known W s item) : OfferReads ctx W scans s (.item item.id) := by
  obtain ⟨old, kind, woken, rfl⟩ := known
  exact show OfferReads ctx W scans s (.item old.id) from .entry woken

/-- **One evaluation stays within the offer's footprint.** -/
theorem evaluate_runs (declared : Declared ctx) {item : OpenItem} {trigger : ConditionTrigger} (woken : Woken W s item)
    (condition : itemCondition? ctx item = some trigger) (onward : Onward s t) {Holds : State → Prop} :
    Runs Holds (evaluateItem ctx item trigger) (offerCells ctx W scans s) t := by
  refine Runs.widen ⟨evaluateItem_local declared item trigger t, evaluateItem_fails declared item trigger t⟩ (fun c reads => ?_) (fun c written => ?_) offer_covers
  · cases reads with
    | home home => exact .home woken (HomeReads.back (kind := item.kind) onward home)
    | eval evaluated =>
      rw [show homeScope t item = homeScope s item from homeScope_onward onward item item.kind] at evaluated
      cases evaluated with
      | clock => exact .clock
      | seen seen =>
        cases seen with
        | scope above => exact .above woken above
        | binding above held => exact .binding woken condition above held
    | own => exact .entry woken
  · cases written with
    | own => exact .entry woken
    | @scan p detail has _ touched =>
      obtain ⟨kind, keeps, at_⟩ := onward.items item.id
      rw [woken.1, Option.map_some] at at_
      rw [at_] at touched
      rcases touched with before | ⟨value, after⟩
      · exact .scan woken (by rw [keeps item, ‹item.kind.view.conditional = some detail›]; rfl) (by simpa using before)
      · exact .scan (kind := recorded detail value) woken rfl (by simpa using after)

/-- The evaluations of one write, from anywhere along the offer. -/
theorem chain_runs (declared : Declared ctx) : ∀ (l : List (OpenItem × ConditionTrigger)) (fired : List OpenItem) (t : State),
    (∀ pair ∈ l, Woken W s pair.1 ∧ itemCondition? ctx pair.1 = some pair.2) → Onward s t →
      Runs (fun _ => True) (chain ctx fired l) (offerCells ctx W scans s) t
  | [], fired, t, _, _ => by
    refine ⟨fun s' _ agree u a ran => ?_, fun _ _ _ e ran => by simp only [chain] at ran; cases ran⟩
    simp only [chain] at ran ⊢
    cases ran
    refine ⟨s', rfl, fun c => ⟨fun written before => ?_, fun _ => ⟨.refl c _, .refl c _⟩⟩⟩
    by_cases scan : c.Scan
    · exact before scan
    · exact agree c (offer_covers c written scan)
  | (item, trigger) :: rest, fired, t, each, onward => by
    simp only [chain]
    obtain ⟨woken, condition⟩ := each _ (List.mem_cons_self ..)
    exact Runs.next offer_covers (evaluate_runs declared woken condition onward) trivial
      (fun u fires ran => chain_runs declared rest _ u (fun pair inside => each pair (List.mem_cons_of_mem _ inside)) (evaluate_step onward woken.1 ran))
      fun _ _ _ _ _ _ => trivial

/-! ## The footprint is told from the state the offer starts in -/

theorem Woken.back (blind : Blind W) (onward : Onward s t) {item : OpenItem} (woken : Woken W t item) : Known W s item := by
  obtain ⟨old, stored, kind, keeps, rfl⟩ := onward.stored woken.1
  exact ⟨old, kind, ⟨stored, (blind _ _ keeps).symm.trans woken.2⟩, rfl⟩

theorem cells_back (blind : Blind W) (onward : Onward s t) :
    (∀ c, (offerCells ctx W scans t).reads c → (offerCells ctx W scans s).reads c) ∧ ∀ c, (offerCells ctx W scans t).writes c → (offerCells ctx W scans s).writes c := by
  refine ⟨fun c reads => ?_, fun c written => ?_⟩
  · cases reads with
    | running => exact .running
    | clock => exact .clock
    | instanceId => exact .instanceId
    | scan asked => exact .scan asked
    | entry woken => exact (woken.back blind onward).entry
    | home woken home =>
      obtain ⟨old, kind, before, rfl⟩ := woken.back blind onward
      exact .home before (HomeReads.back onward home)
    | above woken above =>
      obtain ⟨old, kind, before, rfl⟩ := woken.back blind onward
      rw [homeScope_onward onward] at above
      exact .above before above
    | deep woken above =>
      obtain ⟨old, kind, before, rfl⟩ := woken.back blind onward
      exact .deep before above
    | binding woken condition above held =>
      obtain ⟨old, kind, before, rfl⟩ := woken.back blind onward
      rw [homeScope_onward onward] at above
      exact .binding before condition above held
    | record woken =>
      obtain ⟨old, kind, before, rfl⟩ := woken.back blind onward
      exact show OfferReads ctx W scans s (.record old.id.occurrence) from .record before
    | named woken stands above =>
      obtain ⟨old, kind, before, rfl⟩ := woken.back blind onward
      rw [onward.occurrences] at stands
      exact .named before stands above
  · cases written with
    | running => exact .running
    | entry woken =>
      obtain ⟨old, kind, before, rfl⟩ := woken.back blind onward
      exact show OfferWrites W s (.item old.id) from .entry before
    | scan woken conditional met =>
      obtain ⟨old, kind, before, rfl⟩ := woken.back blind onward
      exact .scan before conditional met

theorem region_told {a : OpenItem} {y : ScopeOccurrenceId} {withdraw : Withdrawal} {c : Cell} (onward : Onward s t) (one : Known W s a)
    (withdraws : withdrawal ctx a = some withdraw) (reads : LostReads t y withdraw c) : c = .scope y ∨ OfferReads ctx W scans s c := by
  obtain ⟨old, kind, woken, rfl⟩ := one
  cases reads with
  | own => exact .inl rfl
  | around =>
    refine .inr ?_
    unfold withdrawal at withdraws
    split at withdraws
    · split at withdraws
      · split at withdraws <;> cases withdraws
      · cases withdraws
    · cases withdraws
    · dsimp only at withdraws
      split at withdraws <;> cases withdraws
      exact .deep woken (List.suffix_refl _)
    all_goals cases withdraws
  | @owners h =>
    have host : homeOwner old = h := by
      unfold withdrawal at withdraws
      split at withdraws
      · rename_i host sited
        split at withdraws
        · split at withdraws <;> cases withdraws
          unfold homeOwner OpenItem.attachedTo
          rw [show old.site = .boundary h from sited]
          rfl
        · cases withdraws
      · cases withdraws
      · dsimp only at withdraws
        split at withdraws <;> cases withdraws
      all_goals cases withdraws
    exact .inr (.home woken (host ▸ .owners))
  | @owned h k inside =>
    have host : homeOwner old = h := by
      unfold withdrawal at withdraws
      split at withdraws
      · rename_i host sited
        split at withdraws
        · split at withdraws <;> cases withdraws
          unfold homeOwner OpenItem.attachedTo
          rw [show old.site = .boundary h from sited]
          rfl
        · cases withdraws
      · cases withdraws
      · dsimp only at withdraws
        split at withdraws <;> cases withdraws
      all_goals cases withdraws
    rw [onward.owners] at inside
    exact .inr (.home woken (.scope (by rw [host]; exact inside)))

theorem lost_told {a b : OpenItem} {withdraw : Withdrawal} {c : Cell} (onward : Onward s t) (one : Known W s a) (two : Woken W s b)
    (withdraws : withdrawal ctx a = some withdraw) (reads : LostReads t b.scope withdraw c) : OfferReads ctx W scans s c :=
  (region_told onward one withdraws reads).elim (fun own => own ▸ .deep two (List.suffix_refl _)) id

/-- **What resolving the contests of woken items reads is within the offer's footprint.** -/
theorem contests_told {items : List OpenItem} (known : ∀ a ∈ items, Known W s a) (onward : Onward s t) {c : Cell}
    (reads : ContestReads ctx items t c) : OfferReads ctx W scans s c := by
  cases reads with
  | entry inside => exact (known _ inside).entry
  | @taken a b stored withdraw _ ina inb withdraws found reads =>
    obtain ⟨old, kind, woken, rfl⟩ := known _ inb
    obtain ⟨before, there, other, _, rfl⟩ := onward.stored found
    rw [show s.openItems[old.id]? = some old from woken.1] at there
    cases there
    exact lost_told onward (known _ ina) woken withdraws reads
  | @around a b withdraw _ ina inb withdraws reads =>
    obtain ⟨old, kind, woken, rfl⟩ := known _ inb
    exact lost_told onward (known _ ina) woken withdraws reads
  | record inside =>
    obtain ⟨old, kind, woken, rfl⟩ := known _ inside
    exact show OfferReads ctx W scans s (.record old.id.occurrence) from .record woken
  | named inside stands chain =>
    obtain ⟨old, kind, woken, rfl⟩ := known _ inside
    rw [onward.occurrences] at stands
    cases chain with
    | scope above => exact .named woken stands above
  | instanceId => exact .instanceId

theorem contested_runs {earlier fired : List OpenItem} (known : ∀ a ∈ earlier ++ fired, Known W s a) (onward : Onward s t) (formed : WellFormed program t) :
    Runs (WellFormed program) (contested ctx earlier fired) (offerCells ctx W scans s) t := by
  have same : ∀ t', WellFormed program t' → (∀ c, (offerCells ctx W scans s).reads c → c.Agree t t') →
      resolveContests ctx t' earlier fired = resolveContests ctx t earlier fired := fun t' formed' agree =>
    resolveContests_seen formed formed' fun c reads => agree c (contests_told known onward reads)
  refine ⟨fun t' formed' agree u r ran => ?_, fun t' formed' agree e ran => ?_⟩
  · unfold contested at ran ⊢
    rw [same t' formed' agree]
    cases h : resolveContests ctx t earlier fired with
    | error e => rw [h] at ran; cases ran
    | ok r' =>
      rw [h] at ran; cases ran
      refine ⟨t', rfl, fun c => ⟨fun written before => ?_, fun _ => ⟨.refl c _, .refl c _⟩⟩⟩
      by_cases scan : c.Scan
      · exact before scan
      · exact agree c (offer_covers c written scan)
  · unfold contested at ran ⊢
    rw [same t' formed' agree]
    cases h : resolveContests ctx t earlier fired with
    | error e => exact ⟨e, rfl⟩
    | ok r => rw [h] at ran; cases ran

theorem finish_runs {write : Option WriteEvent} {earlier : List OpenItem} {r : List OpenItem × List DroppedFact} :
    Runs (fun _ => True) (finish write earlier r) (offerCells ctx W scans s) t :=
  Runs.widen ⟨finish_local write earlier r t, FailsAt.never fun e ran => by unfold finish at ran; cases ran⟩
    (fun c reads => by cases reads; exact .running) (fun c written => by cases written; exact .running) offer_covers

/-! ## One write's offer -/

theorem offerStep_one (skip : OpenItem → Bool) (earlier : List OpenItem) : offerStep skip ctx earlier write s = PilotAccuracy.offerOne skip ctx write (s, earlier) := by
  unfold offerStep PilotAccuracy.offerOne PilotAccuracy.evaluations andThen contested finish
  rw [chain_eq]
  unfold PilotQ3.Offer.ordered PilotAccuracy.before
  dsimp only
  cases chain ctx [] _ s with
  | error => rfl
  | ok made =>
    obtain ⟨u, fired⟩ := made
    dsimp only
    cases resolveContests ctx u earlier fired <;> rfl

theorem chain_onward {from_ : State} : ∀ (l : List (OpenItem × ConditionTrigger)) (fired : List OpenItem) (s : State) {t : State} {fires : List OpenItem},
    (∀ pair ∈ l, from_.openItems[pair.1.id]? = some pair.1) → Onward from_ s → chain ctx fired l s = .ok (t, fires) → Onward from_ t
  | [], _, s, _, _, _, onward, ran => by simp only [chain] at ran; cases ran; exact onward
  | (item, trigger) :: rest, fired, s, t, fires, each, onward, ran => by
    simp only [chain, andThen] at ran
    cases step : evaluateItem ctx item trigger s with
    | error => rw [step] at ran; cases ran
    | ok made =>
      obtain ⟨u, fire⟩ := made
      rw [step] at ran
      exact chain_onward rest _ u (fun pair inside => each pair (List.mem_cons_of_mem _ inside)) (evaluate_step onward (each _ (List.mem_cons_self ..)) step) ran

theorem finish_onward {write : Option WriteEvent} {earlier later : List OpenItem} {r : List OpenItem × List DroppedFact} (ran : finish write earlier r s = .ok (t, later)) : Onward s t := by
  unfold finish at ran
  cases ran
  rw [fireAll_eq]
  exact ⟨rfl, rfl, rfl, rfl, fun id => ⟨(·.kind), fun _ => rfl, by simp only [State.recordDropped]; cases s.openItems[id]? <;> rfl⟩⟩

/-- What the evaluations of one write leave: a well-formed state, onward from the one before, and firings of the items evaluated. -/
theorem ordered_chain (formed : WellFormed ctx.program s) {fired : List OpenItem} (ran : chain ctx [] (ordered (asleep skip ctx names) ctx write s) s = .ok (t, fired)) :
    WellFormed ctx.program t ∧ Onward s t ∧ ∀ x ∈ fired, Woken (wakes ctx names) s x := by
  have each : ∀ pair ∈ ordered (asleep skip ctx names) ctx write s, Woken (wakes ctx names) s pair.1 ∧ itemCondition? ctx pair.1 = some pair.2 :=
    fun pair inside => ordered_woken formed inside
  have onward := chain_onward _ _ _ (fun pair inside => (each pair inside).1.1) (.refl s) ran
  rw [← chain_eq] at ran
  refine ⟨(PilotAccuracy.evaluations_formed _ s [] formed (fun pair inside conditional =>
    ⟨pair.1, mem_itemList.mpr ⟨_, (each pair inside).1.1⟩, rfl, conditional⟩) (by simp) ran).1, onward, fun x inside => ?_⟩
  rcases PilotAccuracy.evaluations_fired _ s [] ran x inside with none_ | ⟨trigger, among⟩
  · cases none_
  · exact (each _ among).1

/-- **One write's offer stays within the batch's footprint**, from anywhere along it, and fails alike. -/
theorem offerStep_runs (declared : Declared ctx) {earlier : List OpenItem} (known : ∀ a ∈ earlier, Known (wakes ctx names) s a) (onward : Onward s t)
    (formed : WellFormed ctx.program t) :
    Runs (WellFormed ctx.program) (offerStep (asleep skip ctx names) ctx earlier write) (offerCells ctx (wakes ctx names) True s) t := by
  have first : Runs (WellFormed ctx.program) (fun u => chain ctx [] (ordered (asleep skip ctx names) ctx write u) u) (offerCells ctx (wakes ctx names) True s) t := by
    have inner := chain_runs (W := wakes ctx names) (scans := True) (s := t) declared (ordered (asleep skip ctx names) ctx write t) [] t
      (fun pair inside => ordered_woken formed inside) (.refl t)
    have seen : ∀ s', WellFormed ctx.program s' → (∀ c, OfferReads ctx (wakes ctx names) True t c → c.Agree t s') →
        ordered (asleep skip ctx names) ctx write s' = ordered (asleep skip ctx names) ctx write t := fun s' formed' agree => ordered_same formed formed' agree
    refine Runs.widen (F := ⟨fun c => OfferReads ctx (wakes ctx names) True t c ∨ (offerCells ctx (wakes ctx names) True t).reads c, (offerCells ctx (wakes ctx names) True t).writes⟩)
      ⟨LocalAt.select (sel := ordered (asleep skip ctx names) ctx write) (g := chain ctx []) (inner.located.weaken fun _ _ => trivial) seen,
        FailsAt.select (sel := ordered (asleep skip ctx names) ctx write) (g := chain ctx []) (inner.fails.weaken fun _ _ => trivial) seen⟩
      (fun c reads => (cells_back wakes_blind onward).1 c (reads.elim id id)) (cells_back wakes_blind onward).2 offer_covers
  refine Runs.next (Then := WellFormed ctx.program) offer_covers first formed (fun u fired ran => ?_) fun s' u fired formed' _ ran => (ordered_chain formed' ran).1
  obtain ⟨formedU, stepped, woken⟩ := ordered_chain formed ran
  exact Runs.next (Then := fun _ => True) offer_covers
    (contested_runs (fun a inside => (List.mem_append.mp inside).elim (known a) fun there => (woken a there).back wakes_blind onward) (onward.trans stepped) formedU) formedU
    (fun v r _ => finish_runs) fun _ _ _ _ _ _ => trivial

theorem offerStep_kept (edge : ctx.program.options.conditionalRetrigger = .edge) {earlier later : List OpenItem} (known : ∀ a ∈ earlier, Known (wakes ctx names) s a)
    (onward : Onward s t) (formed : WellFormed ctx.program t) {u : State} (ran : offerStep (asleep skip ctx names) ctx earlier write t = .ok (u, later)) :
    WellFormed ctx.program u ∧ Onward s u ∧ ∀ a ∈ later, Known (wakes ctx names) s a := by
  refine ⟨(PilotAccuracy.offerOne_settles edge formed (offerStep_one (asleep skip ctx names) earlier ▸ ran)).1, ?_⟩
  unfold offerStep andThen at ran
  cases evaluated : chain ctx [] (ordered (asleep skip ctx names) ctx write t) t with
  | error => simp only [evaluated] at ran; cases ran
  | ok made =>
    obtain ⟨v, fired⟩ := made
    obtain ⟨-, stepped, woken⟩ := ordered_chain formed evaluated
    simp only [evaluated] at ran
    unfold contested at ran
    cases resolved : resolveContests ctx v earlier fired with
    | error => simp only [resolved] at ran; cases ran
    | ok r =>
      obtain ⟨firings, dropped⟩ := r
      simp only [resolved] at ran
      refine ⟨(onward.trans stepped).trans (finish_onward ran), fun a inside => ?_⟩
      unfold finish at ran
      cases ran
      rcases List.mem_append.mp inside with old | new
      · exact known a old
      · exact (PilotAccuracy.contests_from resolved a new).elim (fun there => (woken a there).back wakes_blind onward) (known a)

/-! ## The whole offer -/

theorem offerFold_runs (declared : Declared ctx) (edge : ctx.program.options.conditionalRetrigger = .edge) :
    ∀ (writes : List WriteEvent) (earlier : List OpenItem) (t : State), (∀ a ∈ earlier, Known (wakes ctx names) s a) → Onward s t → WellFormed ctx.program t →
      Runs (WellFormed ctx.program) (offerFold (asleep skip ctx names) ctx writes earlier) (offerCells ctx (wakes ctx names) True s) t
  | [], earlier, t, _, _, _ => by
    refine ⟨fun s' _ agree u a ran => ?_, fun _ _ _ e ran => by simp only [offerFold] at ran; cases ran⟩
    simp only [offerFold] at ran ⊢
    cases ran
    refine ⟨s', rfl, fun c => ⟨fun written before => ?_, fun _ => ⟨.refl c _, .refl c _⟩⟩⟩
    by_cases scan : c.Scan
    · exact before scan
    · exact agree c (offer_covers c written scan)
  | write :: rest, earlier, t, known, onward, formed => by
    simp only [offerFold]
    refine Runs.next (Then := WellFormed ctx.program) offer_covers (offerStep_runs declared known onward formed) formed (fun u later ran => ?_)
      fun s' u later formed' _ ran => (PilotAccuracy.offerOne_settles edge formed' (offerStep_one (asleep skip ctx names) earlier ▸ ran)).1
    obtain ⟨formedU, onwardU, knownU⟩ := offerStep_kept edge known onward formed ran
    exact offerFold_runs declared edge rest later u knownU onwardU formedU

/-! ## Leaving the sleeping items out changes nothing where they are accurate -/

/-- **What an offer asks of the state it runs in**: a condition not skipped that reads none of the batch's names is accurate,
or none of the writes reaches it. -/
def Readied (skip : OpenItem → Bool) (ctx : Ctx) (writes : List WriteEvent) (s : State) : Prop :=
  ∀ item trigger, s.openItems[item.id]? = some item → skip item = false → itemCondition? ctx item = some trigger → wakes ctx (writes.map (·.name)) item = false →
    PilotAccuracy.Accurate ctx s item trigger ∨ ∀ write ∈ writes, offer ctx s write item = none

theorem offer_onward (onward : Onward s t) {item : OpenItem} {kind : OpenKind} (none_ : offer ctx s write item = none) : offer ctx t write { item with kind } = none := by
  unfold offer at none_ ⊢
  rw [homeScope_onward onward, inSubtree_seen (s := s) (s' := t) fun y _ => by simp only [Cell.Agree, onward.scopes]]
  rw [show itemCondition? ctx { item with kind } = itemCondition? ctx item from rfl]
  cases condition : itemCondition? ctx item with
  | none => rfl
  | some trigger =>
    rw [condition] at none_
    simp only [Option.bind_some] at none_ ⊢
    split at none_
    · cases none_
    · rename_i unmet; rw [ite_eq_right unmet]

theorem offerOne_congr {skip skip' : OpenItem → Bool} {earlier : List OpenItem} (same : ∀ pair ∈ writeCandidates ctx s write, skip pair.1 = skip' pair.1) :
    PilotAccuracy.offerOne skip ctx write (s, earlier) = PilotAccuracy.offerOne skip' ctx write (s, earlier) := by
  unfold PilotAccuracy.offerOne
  rw [List.filter_congr fun pair inside => by rw [same pair inside]]

/-- The sleeping items that are accurate, by key. -/
noncomputable def quiet (ctx : Ctx) (names : List String) (s : State) (key : ItemKey) : Bool :=
  (s.openItems[key]?).any fun item => !wakes ctx names item && @decide (∀ trigger, itemCondition? ctx item = some trigger → PilotAccuracy.Accurate ctx s item trigger) (Classical.propDecidable _)

/-- Leaving out what is quiet leaves out what sleeps. -/
theorem quiet_asleep (edge : ctx.program.options.conditionalRetrigger = .edge) (blind : ∀ item kind, skip { item with kind } = skip item)
    (formed : WellFormed ctx.program s) (ready : Readied skip ctx writes s) :
    offerBeside (fun item => skip item || quiet ctx (writes.map (·.name)) s item.id) ctx writes s = offerBeside (asleep skip ctx (writes.map (·.name))) ctx writes s := by
  rw [PilotAccuracy.offerBeside_ones, PilotAccuracy.offerBeside_ones]
  have general : ∀ (rest : List WriteEvent), (∀ write ∈ rest, write ∈ writes) → ∀ (cur : State) (earlier : List OpenItem), WellFormed ctx.program cur → Onward s cur →
      (∀ a ∈ earlier, Known (wakes ctx (writes.map (·.name))) s a) →
      rest.foldlM (fun from_ write => PilotAccuracy.offerOne (fun item => skip item || quiet ctx (writes.map (·.name)) s item.id) ctx write from_) (cur, earlier) =
        rest.foldlM (fun from_ write => PilotAccuracy.offerOne (asleep skip ctx (writes.map (·.name))) ctx write from_) (cur, earlier) := by
    intro rest
    induction rest with
    | nil => intros; rfl
    | cons write rest ih =>
      intro among cur earlier formedC onward known
      have one : PilotAccuracy.offerOne (fun item => skip item || quiet ctx (writes.map (·.name)) s item.id) ctx write (cur, earlier) =
          PilotAccuracy.offerOne (asleep skip ctx (writes.map (·.name))) ctx write (cur, earlier) := offerOne_congr fun pair inside => by
        obtain ⟨stored, condition⟩ := PilotAccuracy.candidate_stored formedC.distinct.items inside
        obtain ⟨old, before, kind, keeps, renamed⟩ := onward.stored stored
        obtain ⟨item, trigger⟩ := pair
        dsimp only at renamed stored condition before ⊢
        subst renamed
        have before : s.openItems[old.id]? = some old := before
        unfold quiet asleep
        cases skipped : skip { old with kind } with
        | true => rfl
        | false =>
        have unskipped : skip old = false := (blind old kind).symm.trans skipped
        rw [Bool.false_or, Bool.false_or]
        rw [show ({ old with kind } : OpenItem).id = old.id from rfl, before, Option.any_some,
          wakes_kind keeps]
        cases awake : wakes ctx (writes.map (·.name)) old with
        | true => rfl
        | false =>
          rw [Bool.not_false, Bool.true_and]
          refine @decide_eq_true _ (Classical.propDecidable _) fun other met => ?_
          refine (ready old other before unskipped met awake).resolve_right fun out => ?_
          unfold writeCandidates at inside
          obtain ⟨key, -, found⟩ := List.mem_filterMap.mp inside
          obtain ⟨stood, at_, found⟩ := Option.bind_eq_some_iff.mp found
          have named : stood = { old with kind } := by
            unfold offer at found
            obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
            split at found <;> cases found
            rfl
          subst named
          have unoffered := offer_onward (item := old) (kind := kind) onward (out write (among write (List.mem_cons_self ..)))
          exact Option.some_ne_none _ (found.symm.trans unoffered)
      rw [List.foldlM_cons, List.foldlM_cons, one]
      cases stepped : PilotAccuracy.offerOne (asleep skip ctx (writes.map (·.name))) ctx write (cur, earlier) with
      | error => rfl
      | ok made =>
        obtain ⟨next, later⟩ := made
        obtain ⟨formedN, onwardN, knownN⟩ := offerStep_kept edge known onward formedC ((offerStep_one _ earlier).trans stepped)
        exact ih (fun write inside => among write (List.mem_cons_of_mem _ inside)) next later formedN onwardN knownN
  exact general writes (fun _ inside => inside) s [] formed (.refl s) (by simp)

/-- **The offer the hook makes is the offer to the woken items alone**, in what it fires, the state it leaves and how it fails. -/
theorem offer_woken (edge : ctx.program.options.conditionalRetrigger = .edge) [Std.TransCmp ctx.issuerOrder] (blind : ∀ item kind, skip { item with kind } = skip item)
    (formed : WellFormed ctx.program s) (ready : Readied skip ctx writes s) :
    (∀ t fired, offerBeside skip ctx writes s = .ok (t, fired) →
      ∃ t', offerBeside (asleep skip ctx (writes.map (·.name))) ctx writes s = .ok (t', fired) ∧ PilotAccuracy.Same t t') ∧
    ∀ failure, offerBeside skip ctx writes s = .error failure →
      offerBeside (asleep skip ctx (writes.map (·.name))) ctx writes s = .error failure := by
  have held : PilotAccuracy.Quiet ctx (quiet ctx (writes.map (·.name)) s) s := ⟨formed.distinct.items, fun id item trigger calm stored condition => by
    unfold quiet at calm
    rw [stored, Option.any_some, Bool.and_eq_true] at calm
    exact @of_decide_eq_true _ (Classical.propDecidable _) calm.2 trigger condition⟩
  have same := quiet_asleep edge blind formed ready
  -- Which items are quiet is settled; unfolding it below would evaluate the woken test.
  generalize quiet ctx (writes.map (·.name)) s = hush at held same
  refine ⟨fun t fired ran => ?_, fun failure ran => ?_⟩
  · obtain ⟨after, there, moved⟩ := PilotAccuracy.offer_mixed edge skip hush writes held ran
    exact ⟨after, same.symm.trans there, moved⟩
  · exact same.symm.trans (PilotAccuracy.offer_mixed_error edge skip hush writes held ran)

theorem same_agree (same : PilotAccuracy.Same s t) (c : Cell) : c.Agree s t := by
  obtain ⟨_, _, rfl⟩ := same
  cases c <;> rfl

/-- **An offer beside the items `skip` leaves out**: where every condition it does not concern is accurate, or out of the writes'
reach, it reads and writes what `offerCells` says and nothing else, fires the same, and fails wherever it fails from a state that
agrees there. -/
theorem offered_runs (declared : Declared ctx) (edge : ctx.program.options.conditionalRetrigger = .edge) [Std.TransCmp ctx.issuerOrder]
    (blind : ∀ item kind, skip { item with kind } = skip item)
    (writes : List WriteEvent) {s : State} (formed : WellFormed ctx.program s) (ready : Readied skip ctx writes s) :
    Runs (fun s => WellFormed ctx.program s ∧ Readied skip ctx writes s) (offerBeside skip ctx writes) (offerCells ctx (wakes ctx (writes.map (·.name))) True s) s := by
  have runs := offerFold_runs (skip := skip) (names := writes.map (·.name)) declared edge writes [] s (by simp) (.refl s) formed
  obtain ⟨ok, error⟩ := offer_woken edge blind formed ready
  refine ⟨fun s' ⟨formed', ready'⟩ agree t a ran => ?_, fun s' ⟨formed', ready'⟩ agree e ran => ?_⟩ <;>
    obtain ⟨ok', error'⟩ := offer_woken edge blind formed' ready'
  · cases first : offerBeside skip ctx writes s with
    | error => rw [first] at ran; cases ran
    | ok made =>
      obtain ⟨u, fired⟩ := made
      rw [first] at ran
      cases ran
      obtain ⟨v, woken, near⟩ := ok _ _ first
      rw [offerBeside_eq] at woken
      obtain ⟨v', woken', cells⟩ := runs.located s' formed' agree v a woken
      rw [← offerBeside_eq] at woken'
      cases second : offerBeside skip ctx writes s' with
      | error failure => rw [error' failure second] at woken'; cases woken'
      | ok made =>
        obtain ⟨u', fired'⟩ := made
        obtain ⟨w, again, near'⟩ := ok' _ _ second
        rw [woken'] at again
        cases again
        refine ⟨u', rfl, fun c => ⟨fun written before => ?_, fun unwritten => ?_⟩⟩
        · exact (same_agree near c).trans (((cells c).1 written before).trans (same_agree near' c).symm)
        · exact ⟨((cells c).2 unwritten).1.trans (same_agree near c).symm, ((cells c).2 unwritten).2.trans (same_agree near' c).symm⟩
  · cases first : offerBeside skip ctx writes s with
    | ok => rw [first] at ran; cases ran
    | error failure =>
      have woken := error _ first
      rw [offerBeside_eq] at woken
      obtain ⟨e', woken'⟩ := runs.fails s' formed' agree failure woken
      rw [← offerBeside_eq] at woken'
      cases second : offerBeside skip ctx writes s' with
      | error => exact ⟨_, rfl⟩
      | ok made =>
        obtain ⟨u', fired'⟩ := made
        obtain ⟨w, again, -⟩ := ok' _ _ second
        rw [woken'] at again
        cases again

end PilotOffered

end

section
/-! ## The hook, in the vocabulary of `Kernel.Laws.Hooks` -/
namespace Kernel.Laws.Subscriptions
open Kernel Kernel.Laws.State Kernel.Feature.Subscriptions PilotOffered
open Kernel.Laws.Hooks (Declared Ready Wakes)

variable [PilotAccuracy.OpsHold] {ctx : Ctx}

theorem wakes_neutral {names : List String} {s : State} {item : OpenItem} : Wakes ctx names s item ↔ Woken (wakes ctx names) s item := by
  refine ⟨fun ⟨stands, waits, trigger, condition, name, inside, holds⟩ => ⟨stands, wakes_iff.mpr ⟨waits, trigger, condition, name, inside, holds⟩⟩, fun ⟨stands, woken⟩ => ?_⟩
  obtain ⟨waits, trigger, condition, name, inside, holds⟩ := wakes_iff.mp woken
  exact ⟨stands, waits, trigger, condition, name, inside, holds⟩

/-- **What a commit offers reads and writes**: `Ready` states run `offerWrites` within the cells of the items the batch wakes. -/
theorem offerWrites_runs (declared : Declared ctx) (edge : ctx.program.options.conditionalRetrigger = .edge) [Std.TransCmp ctx.issuerOrder]
    (writes : List WriteEvent) {s : State} (formed : WellFormed ctx.program s) (ready : Ready (predicateHolds ctx) ctx writes s) :
    Runs (fun s => WellFormed ctx.program s ∧ Ready (predicateHolds ctx) ctx writes s) (fun u => (offerWrites ctx writes u).map (·, ()))
      (Hooks.offerCells ctx (writes.map (·.name)) (wakes ctx (writes.map (·.name))) s) s := by
  have back : ∀ u, Ready (predicateHolds ctx) ctx writes u → Readied (fun _ => false) ctx writes u := fun u ready item trigger stands _ condition asleep => by
    refine (ready item trigger stands condition fun woken => by rw [(wakes_neutral.mp woken).2] at asleep; cases asleep).imp id fun apart write inside => ?_
    unfold offer
    rw [condition, Option.bind_some, show homeScope u item = Hooks.homeOf u item from rfl, apart write inside, Bool.and_false]
    rfl
  have runs := (offered_runs declared edge (fun _ _ => rfl) writes formed (back s ready)).map (g := fun u => (offerWrites ctx writes u).map (·, ())) (fun _ => ()) fun u => by
    unfold offerWrites
    cases offerBeside (fun _ => false) ctx writes u <;> rfl
  have reads : ∀ c, OfferReads ctx (wakes ctx (writes.map (·.name))) True s c → Hooks.OfferReads ctx (writes.map (·.name)) (wakes ctx (writes.map (·.name))) s c := fun c read => by
    cases read with
    | running => exact .running
    | clock => exact .clock
    | instanceId => exact .instanceId
    | scan => exact .scan
    | entry woken => exact .entry (wakes_neutral.mpr woken)
    | home woken seen => cases seen with
      | owners => exact .owners (wakes_neutral.mpr woken)
      | scope inside => exact .home (wakes_neutral.mpr woken) inside
    | above woken over => exact .above (wakes_neutral.mpr woken) over
    | deep woken over => exact .deep (wakes_neutral.mpr woken) over
    | binding woken condition over holds => exact .binding (wakes_neutral.mpr woken) condition over holds
    | record woken => exact .record (wakes_neutral.mpr woken)
    | named woken found over => exact .named (wakes_neutral.mpr woken) found over
  have whole := runs.widen (G := Hooks.offerCells ctx (writes.map WriteEvent.name) (wakes ctx (writes.map WriteEvent.name)) s) reads
    (fun c written => by
      cases written with
      | running => exact .running
      | entry woken => exact .entry (wakes_neutral.mpr woken)
      | scan woken waits hit => exact .scan (wakes_neutral.mpr woken) waits hit)
    fun c written keyed => by
      cases written with
      | running => exact .running
      | entry woken => exact .entry woken
      | scan => exact (keyed trivial).elim
  exact ⟨fun s' ⟨formed', ready'⟩ => whole.located s' ⟨formed', back s' ready'⟩, fun s' ⟨formed', ready'⟩ => whole.fails s' ⟨formed', back s' ready'⟩⟩

end Kernel.Laws.Subscriptions
end
