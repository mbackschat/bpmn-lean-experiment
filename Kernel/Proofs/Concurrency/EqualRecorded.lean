module

public import Kernel.Proofs.Concurrency.EqualWoken
import all Kernel.State
import all Kernel.State.Tree
import all Kernel.Hooks
import all Kernel.Feature.Data
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.IL.Reads

/-! # Spike: what an open Conditional recorded last is what its condition is now

Of a condition that names what it reads (`named`): a JUEL text may read the clock or the issuing user. Two concurrent writers are
never admitted beside one that does not, since each decides it.

Stated against the one place that evaluates conditions after a write, `offerWrites`: every open Conditional has its condition's
value recorded, or waits for a write still to be offered that reaches it (`Awaited`). Writing a variable adds the write to
those to be offered, and offering them all leaves every value recorded. The vocabulary is the subscriptions' own recorded
value, the variables and the scope occurrences. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Laws.State Kernel.Feature.Subscriptions

/-- Each open Conditional has its condition's value recorded, or one of `writes` is offered to it. -/
def Awaited (ctx : Ctx) (writes : List WriteEvent) (s : State) : Prop :=
  ∀ (k : ItemKey) item, s.openItems[k]? = some item → named ctx item.element = true → Recorded ctx s item ∨ ∃ write ∈ writes, (offer ctx s write item).isSome = true

theorem Awaited.nil {ctx : Ctx} {s : State} : Awaited ctx [] s ↔ RecordedAt ctx (named ctx) s :=
  ⟨fun held k item found names => (held k item found names).elim id fun ⟨_, inside, _⟩ => (by cases inside), fun held k item found names => .inl (held k item found names)⟩

/-- **A text that names what it reads is evaluated from the variables alone**, at any time and with any answers: what keeps a recorded
value the current one from one input to the next. -/
theorem evaluate_named {context context' : EvalContext} (same : context.variables = context'.variables) {text : Expression}
    (names : (expressionReads text).all = false) : Feature.Data.evaluate context text = Feature.Data.evaluate context' text := by
  cases text <;> first | (cases names; done) | simp [Feature.Data.evaluate, same]

/-! ## The evaluations record -/

theorem Seat.condition {ctx : Ctx} {was item : OpenItem} (seat : Seat was item) : itemCondition? ctx item = itemCondition? ctx was := by
  simp only [itemCondition?, seat.element]

theorem Seat.offered {ctx : Ctx} {s t : State} {was item : OpenItem} (seat : Seat was item) (kin : Rekinded s t) (write : WriteEvent) :
    (offer ctx t write item).isSome = (offer ctx s write was).isSome := by
  simp only [offer, seat.condition, kin.home, seat.home, kin.subtree]
  cases itemCondition? ctx was with
  | none => rfl
  | some trigger => simp only [Option.bind_some]; split <;> rfl

/-- One evaluation records the value at its item and leaves every other. -/
theorem evaluateItem_records {ctx : Ctx} (edge : ctx.program.options.conditionalRetrigger = .edge) {item : OpenItem} {trigger : ConditionTrigger}
    {s t : State} {fires : Bool} (stored : s.openItems[item.id]? = some item) (conditioned : itemCondition? ctx item = some trigger)
    (ran : evaluateItem ctx item trigger s = .ok (t, fires)) :
    (∀ k, k ≠ item.id → t.openItems[k]? = s.openItems[k]?) ∧ ∀ found, t.openItems[item.id]? = some found → Recorded ctx t found := by
  rcases evaluateItem_edge edge ran with ⟨none_, rfl, rfl⟩ | ⟨detail, value, held, read, rfl, rfl⟩
  · refine ⟨fun _ _ => rfl, fun found at_ => ?_⟩
    rw [stored] at at_; cases at_
    intro _ detail _ some_; rw [none_] at some_; cases some_
  · refine ⟨fun k other => by rw [rekindItem_found, if_neg (Ne.symm other)], fun found at_ => ?_⟩
    rw [rekindItem_found, if_pos rfl, stored, Option.map_some] at at_
    cases at_
    intro trigger' detail' conditioned' held'
    obtain rfl : trigger = trigger' := Option.some.inj (conditioned.symm.trans conditioned')
    rw [conditional_view] at held'; cases held'
    have same := reading_item (ctx := ctx) (s := s) (item := item) (other := { item with kind := .conditional { detail with lastValue := some value } })
      rfl rfl rfl trigger
    exact ⟨value, rfl, by rw [(rekindItem_rekinded s _ _).reading]; exact same.trans read⟩

/-- **A write's evaluations record the value of every item offered**, and leave recorded what was. -/
theorem offerFold_records {ctx : Ctx} (edge : ctx.program.options.conditionalRetrigger = .edge) :
    ∀ (offered : List (OpenItem × ConditionTrigger)) {s t : State} {fired fired' : List OpenItem},
      (∀ p ∈ offered, s.openItems[p.1.id]? = some p.1 ∧ itemCondition? ctx p.1 = some p.2) → (offered.map (·.1.id)).Nodup →
      offered.foldlM (offerStep ctx) (s, fired) = .ok (t, fired') →
      Evaluated (fun _ => true) s t ∧ ∀ k item, t.openItems[k]? = some item →
        ((∀ was, s.openItems[k]? = some was → Recorded ctx s was) ∨ ∃ p ∈ offered, p.1.id = k) → Recorded ctx t item
  | [], s, t, fired, fired', _, _, ran => by
    cases ran
    exact ⟨.refl s, fun k item found held => held.elim (fun recorded => recorded item found) fun ⟨_, inside, _⟩ => by cases inside⟩
  | p :: offered, s, t, fired, fired', stored, distinct, ran => by
    rw [List.foldlM_cons] at ran
    obtain ⟨⟨mid, between⟩, one, ran⟩ := Laws.Step.bind_ok ran
    unfold offerStep at one
    obtain ⟨⟨evaluated, fires⟩, evaluation, one⟩ := Laws.Step.bind_ok one
    cases one
    obtain ⟨at_, conditioned⟩ := stored p (.head _)
    obtain ⟨others, here⟩ := evaluateItem_records edge at_ conditioned evaluation
    have made : Evaluated (fun _ => true) s mid := by
      rcases evaluateItem_edge edge evaluation with ⟨_, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩
      · exact .refl _
      · exact rekindItem_evaluated _ fun _ _ => rfl
    rw [List.map_cons, List.nodup_cons] at distinct
    have stored' : ∀ q ∈ offered, mid.openItems[q.1.id]? = some q.1 ∧ itemCondition? ctx q.1 = some q.2 := fun q inside => by
      rw [others q.1.id fun same => distinct.1 (same ▸ List.mem_map_of_mem inside)]; exact stored q (.tail _ inside)
    obtain ⟨rest, records⟩ := offerFold_records edge offered stored' distinct.2 ran
    refine ⟨made.trans rest, fun k item found held => records k item found ?_⟩
    by_cases same : k = p.1.id
    · subst same; exact .inl here
    · rcases held with recorded | ⟨q, inside, named⟩
      · exact .inl fun was found' => (recorded was (others k same ▸ found')).evaluated made.kin
      · rcases List.mem_cons.mp inside with rfl | inside
        · exact absurd named.symm same
        · exact .inr ⟨q, inside, named⟩

/-- **The one place that evaluates conditions after a write leaves every value recorded.** -/
theorem offerWrites_records {ctx : Ctx} (edge : ctx.program.options.conditionalRetrigger = .edge) {writes : List WriteEvent} {s t : State}
    (formed : WellFormed ctx.program s) (awaited : Awaited ctx writes s) (ran : offerWrites ctx writes s = .ok t) :
    RecordedAt ctx (named ctx) t := by
  have fold : ∀ (writes : List WriteEvent) {s : State} {earlier : List OpenItem} {last : State × List OpenItem}, WellFormed ctx.program s →
      Awaited ctx writes s → writes.foldlM (offerOne ctx) (s, earlier) = .ok last → Awaited ctx [] last.1 := by
    intro writes
    induction writes with
    | nil => intro s earlier last _ awaited ran; cases ran; exact awaited
    | cons write rest ih =>
      intro s earlier last formed awaited ran
      rw [List.foldlM_cons] at ran
      obtain ⟨⟨mid, later⟩, one, ran⟩ := Laws.Step.bind_ok ran
      refine ih (offerOne_formed formed one) (fun k item found names => ?_) ran
      unfold offerOne at one
      obtain ⟨⟨u, fired⟩, inner, one⟩ := Laws.Step.bind_ok one
      obtain ⟨firings, _, one⟩ := Laws.Step.bind_ok one
      cases one
      have candidate : ∀ p ∈ (writeCandidates ctx s write).mergeSort (offerLe ctx s), s.openItems[p.1.id]? = some p.1 ∧ itemCondition? ctx p.1 = some p.2 :=
        fun p inside => by
          rw [List.mem_mergeSort, Laws.Subscriptions.offered_eq ctx formed] at inside
          obtain ⟨item, member, made⟩ := List.mem_filterMap.mp inside
          rw [(offer_some made).1]
          exact ⟨(mem_itemList_keyed formed.distinct.items).mp member, (offer_some made).2⟩
      have distinct : (((writeCandidates ctx s write).mergeSort (offerLe ctx s)).map (·.1.id)).Nodup := by
        refine ((List.mergeSort_perm _ _).map _).nodup_iff.mpr ?_
        refine List.pairwise_map.mpr ((candidates_sorted formed write).imp fun {a b} lt same => ?_)
        rw [same] at lt; simp [Std.ReflCmp.compare_self] at lt
      obtain ⟨made, records⟩ := offerFold_records edge _ candidate distinct inner
      have shown := fireAll_evaluated (asked := fun _ => true) (some write) firings u
      have whole := made.trans shown
      rw [fireAll_eq] at found
      obtain ⟨was, at_, seat⟩ := made.seats k item found
      have recorded : ((∀ was, s.openItems[k]? = some was → Recorded ctx s was) ∨ ∃ p ∈ (writeCandidates ctx s write).mergeSort (offerLe ctx s), p.1.id = k) →
          Recorded ctx (fireAll (some write) firings u) item := fun held => (records k item found held).evaluated shown.kin
      rcases awaited k was at_ (seat.element ▸ names) with held | ⟨other, inside, offered⟩
      · exact .inl (recorded (.inl fun was' at' => by rw [at_] at at'; cases at'; exact held))
      · rcases List.mem_cons.mp inside with rfl | inside
        · refine .inl (recorded (.inr ?_))
          obtain ⟨p, made⟩ := Option.isSome_iff_exists.mp offered
          refine ⟨p, List.mem_mergeSort.mpr ?_, by rw [(offer_some made).1]; exact formed.distinct.items k was at_⟩
          rw [Laws.Subscriptions.offered_eq ctx formed]
          exact List.mem_filterMap.mpr ⟨was, mem_itemList.mpr ⟨k, at_⟩, made⟩
        · exact .inr ⟨other, inside, (seat.offered whole.kin other).trans offered⟩
  rw [offerWrites_eq] at ran
  cases folded : writes.foldlM (offerOne ctx) (s, []) with
  | error e => rw [folded] at ran; cases ran
  | ok last => rw [folded] at ran; cases ran; exact Awaited.nil.mp (fold writes formed awaited folded)

/-! ## A write awaits its offer -/

/-- No Conditional filters the writes it is offered: what admission guarantees of a profile that retriggers on an edge
(`event.condition.filter`). -/
def Unfiltered (ctx : Ctx) : Prop := ∀ id trigger, conditionOf? ctx id = some trigger → trigger.variableName = none ∧ trigger.variableEvents = []

section Written

variable {s t : State} {target : ScopeOccurrenceId}

theorem frame_other {program : Program} (scopes : t.scopeMap = s.scopeMap) {x : ScopeOccurrenceId} (same : t.variables[x]? = s.variables[x]?) :
    t.frame program x = s.frame program x := by
  have own : t.ownVariables x = s.ownVariables x := by
    rw [ownVariables_eq, ownVariables_eq, Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getD_eq_getD_getElem?, same]
  have shows : t.shows program x = s.shows program x := by
    funext name; simp only [State.shows, State.scopeOf?, scopes]
  simp only [State.frame, own, shows]

/-- A climb that arrives arrives with more steps to spare. -/
theorem climbsTo_more {owner : ScopeOccurrenceId} : ∀ {fuel : Nat} {x : ScopeOccurrenceId}, State.climbsTo s owner fuel x = true →
    ∀ more, State.climbsTo s owner (more + fuel) x = true
  | 0, _, climbed, _ => by cases climbed
  | fuel + 1, x, climbed, more => by
    rw [← Nat.add_assoc, State.climbsTo]
    rw [State.climbsTo] at climbed
    split at climbed
    · rename_i here; rw [if_pos here]
    · rename_i here
      rw [if_neg here]
      split at climbed
      · cases climbed
      · rename_i called
        rw [if_neg called]
        split at climbed
        · exact climbsTo_more climbed more
        · cases climbed

/-- **A write is seen only from the subtree of the scope occurrence it lands in.** -/
theorem visible_beyond {program : Program} (scopes : t.scopeMap = s.scopeMap) (others : ∀ x, x ≠ target → t.variables[x]? = s.variables[x]?)
    {base : ScopeOccurrenceId} (beyond : s.inSubtree target base = false) : t.visible program base = s.visible program base := by
  have found : ∀ x, t.scopeOf? x = s.scopeOf? x := fun x => by simp only [State.scopeOf?, scopes]
  have walk : ∀ segments (x : ScopeOccurrenceId) (same : x.segments = segments), (∀ fuel, State.climbsTo s target fuel x = false) →
      State.visible.go t program segments x same = State.visible.go s program segments x same := by
    intro segments
    induction segments with
    | nil =>
      intro x same climbs
      have : x = State.root := ScopeOccurrenceId.ext (by simp [same, State.root, ScopeOccurrenceId.ofSegments_segments])
      subst this
      have other : State.root ≠ target := fun here => by have := climbs 1; rw [here] at this; simp [State.climbsTo] at this
      simp only [State.visible.go]; exact frame_other scopes (others _ other)
    | cons segment rest ih =>
      intro x same climbs
      have other : x ≠ target := fun here => by have := climbs 1; rw [here] at this; simp [State.climbsTo] at this
      simp only [State.visible.go, frame_other scopes (others x other), State.calledRoot, State.stands, found]
      by_cases called : ((s.scopeOf? x).bind fun x => x.calledInstance).isSome = true
      · simp only [called, ite_true]
      · by_cases stands : (s.scopeOf? x).isSome = true
        · simp only [called, stands, ite_true, ite_false, Bool.false_eq_true]
          refine congrArg _ (ih (x.up same) rfl fun fuel => ?_)
          have := climbs (fuel + 1)
          have up : (s.scopeOf? x).bind (·.parent) = some (x.up same) := by
            obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp stands
            have named := (Option.filter_eq_some_iff.mp (show (s.scopeMap[x]?).filter (·.id == x) = some entry from found)).2
            rw [found, Option.bind_some]
            show entry.id.parent? = _
            rw [beq_iff_eq.mp named]
            exact ScopeOccurrenceId.parent?_eq_some.mpr ⟨segment, by simp [same]⟩
          rw [State.climbsTo, if_neg (by simpa using other), if_neg (by simpa only [State.calledRoot] using called), up] at this
          exact this
        · simp only [called, stands, ite_false, Bool.false_eq_true]
  refine walk _ base rfl fun fuel => ?_
  cases climbed : State.climbsTo s target fuel base with
  | false => rfl
  | true =>
    have := climbsTo_more climbed (s.scopeMap.size + 1)
    rw [climbsTo_enough, beyond] at this; cases this

/-- **A change of one scope occurrence's variables leaves every value recorded or awaiting the write it logs.** -/
theorem written_awaited {ctx : Ctx} (unfiltered : Unfiltered ctx) {writes : List WriteEvent} (awaited : Awaited ctx writes s) (items : t.openItems = s.openItems)
    (owners : t.owners = s.owners) (scopes : t.scopeMap = s.scopeMap) (clock : t.logicalTimeMs = s.logicalTimeMs)
    (others : ∀ x, x ≠ target → t.variables[x]? = s.variables[x]?) (name : String) (kind : VariableEvent) :
    Awaited ctx (writes ++ [{ scope := target, name, kind }]) t := by
  intro k item found names
  have home : homeScope t item = homeScope s item := homeScope_congr owners scopes item
  have subtree : ∀ owner x, t.inSubtree owner x = s.inSubtree owner x := fun owner x => inSubtree_seen (fun y _ => by simp only [Cell.Agree, scopes]) owner
  rcases awaited k item (items ▸ found) names with recorded | ⟨write, inside, offered⟩
  · cases conditioned : itemCondition? ctx item with
    | none => exact .inl fun trigger _ some_ => by rw [conditioned] at some_; cases some_
    | some trigger =>
      cases beyond : s.inSubtree target (homeScope s item) with
      | true =>
        refine .inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
        obtain ⟨name_, events⟩ := unfiltered item.element trigger conditioned
        simp [offer, conditioned, passes, name_, events, home, subtree, beyond]
      | false =>
        refine .inl fun trigger' detail conditioned' held => ?_
        obtain ⟨value, last, read⟩ := recorded trigger' detail conditioned' held
        refine ⟨value, last, ?_⟩
        rw [← read]
        have context : t.evalContext ctx.program (homeScope s item) = s.evalContext ctx.program (homeScope s item) := by
          simp only [State.evalContext, clock, visible_beyond scopes others beyond]
        simp only [reading, home, predicateHolds, context]
  · refine .inr ⟨write, List.mem_append_left _ inside, ?_⟩
    simp only [offer, home, subtree] at offered ⊢; exact offered

/-- The keeper at `State.setVariable`. -/
theorem setVariable_awaited {ctx : Ctx} (unfiltered : Unfiltered ctx) {writes : List WriteEvent} (awaited : Awaited ctx writes s) (name : String) (value : Value) :
    ∃ event, (s.setVariable target name value).writes = s.writes ++ [event] ∧ Awaited ctx (writes ++ [event]) (s.setVariable target name value) :=
  ⟨_, by rw [setVariable_eq],
    written_awaited (t := s.setVariable target name value) unfiltered awaited (by rw [setVariable_eq]) (by rw [setVariable_eq]) (by rw [setVariable_eq])
      (by rw [setVariable_eq]) (fun x other => by
        simp only [setVariable_eq, Std.ExtTreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq, if_neg (Ne.symm other)]) name _⟩

end Written

end Kernel.Proofs.Concurrency.Equal
