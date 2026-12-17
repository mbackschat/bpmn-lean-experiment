module

public import Kernel.Proofs.Concurrency.EqualOffers
public import Kernel.Proofs.Concurrency.EqualWriter
public import Kernel.Laws.Registry
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.Tree
import all Kernel.Hooks
import all Kernel.Step
import all Kernel.Step.Commit
import all Kernel.Step.Finish
import all Kernel.Step.Release
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.Laws.IL.Reads

/-! # Spike: the end of a unit that wrote, the open Conditionals it wakes included

`conclude` offers the unit's writes to every open Conditional of the scopes they reach. A condition that reads no written name has
its value recorded (`Recorded`), so evaluating it again changes nothing and reads nothing the account must name; what is read
and written is the conditions of which a written name decides (`woken`). -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step Kernel.Feature.Subscriptions
open Kernel.Laws.Hooks (Declared)
open Kernel.Laws.IL (SameAt)

/-! ## What one open item is read from -/

/-- The cells the offer reads an open item's condition from: its host's scope occurrences, those above it and above its home, and
what the condition reads there. -/
inductive SeatReads (ctx : Ctx) (s : State) (item : OpenItem) : Cell → Prop where
  | owners : SeatReads ctx s item (.owners (homeOwner item))
  | owned {x} : x ∈ s.owners.getD (homeOwner item) ∅ → SeatReads ctx s item (.scope x)
  | above {x} : Above item.scope x → SeatReads ctx s item (.scope x)
  | home {x} : Above (homeScope s item) x → SeatReads ctx s item (.scope x)
  | reads {trigger c} : itemCondition? ctx item = some trigger → EvalAt (homeScope s item) (expressionReads trigger.condition) c →
      SeatReads ctx s item c

theorem homeScope_seen {s s' : State} {item : OpenItem} (owners : (Cell.owners (homeOwner item)).Agree s s')
    (scopes : ∀ x ∈ s.owners.getD (homeOwner item) ∅, (Cell.scope x).Agree s s') : homeScope s' item = homeScope s item := by
  simp only [Cell.Agree] at owners scopes
  have index : s'.owners.getD (homeOwner item) ∅ = s.owners.getD (homeOwner item) ∅ := by
    rw [Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getD_eq_getD_getElem?, owners]
  have owned : s'.ownedBy (homeOwner item) = s.ownedBy (homeOwner item) := by
    unfold State.ownedBy ownedIn
    rw [index]
    exact filterMap_same _ fun x inside => by rw [scopes x (by simpa using inside)]
  simp only [homeScope, State.ownScope, State.localScope?, owned]

/-- A climb whose fuel and steps behind it outnumber the standing scope occurrences never runs out. -/
private theorem depthGo_step {s : State} : ∀ (fuel : Nat) (x : ScopeOccurrenceId) (levels : Nat) (behind : List ScopeOccurrenceId),
    behind.Nodup → (∀ y ∈ behind, y ∈ s.scopeMap ∧ x.segments.length < y.segments.length) → s.scopeMap.size ≤ fuel + behind.length →
    depth.go s (fuel + 1) x levels = depth.go s fuel x levels
  | 0, x, levels, behind, distinct, standing, enough => by
    unfold depth.go
    cases found : (s.scopeOf? x).bind (·.parent) with
    | none => rfl
    | some parent =>
      obtain ⟨stands, _⟩ := climbs_parent found
      have more : (x :: behind).Nodup := List.nodup_cons.mpr ⟨fun inside => absurd (standing x inside).2 (Nat.lt_irrefl _), distinct⟩
      have := more.length_le_of_subset (l₂ := s.scopeMap.keys) fun y inside => Std.ExtTreeMap.mem_keys.mpr <| by
        rcases List.mem_cons.mp inside with rfl | later
        · exact stands
        · exact (standing y later).1
      rw [Std.ExtTreeMap.length_keys, List.length_cons] at this
      omega
  | fuel + 1, x, levels, behind, distinct, standing, enough => by
    unfold depth.go
    cases found : (s.scopeOf? x).bind (·.parent) with
    | none => rfl
    | some parent =>
      obtain ⟨stands, segment, longer⟩ := climbs_parent found
      exact depthGo_step fuel parent (levels + 1) (x :: behind)
        (List.nodup_cons.mpr ⟨fun inside => absurd (standing x inside).2 (Nat.lt_irrefl _), distinct⟩)
        (fun y inside => by
          rcases List.mem_cons.mp inside with rfl | later
          · exact ⟨stands, by rw [longer]; simp⟩
          · have := standing y later
            rw [longer] at this
            exact ⟨this.1, by have := this.2; simp only [List.length_cons] at this; omega⟩)
        (by simp only [List.length_cons]; omega)

private theorem depthGo_enough (s : State) (x : ScopeOccurrenceId) (levels more : Nat) :
    depth.go s (s.scopeMap.size + more) x levels = depth.go s s.scopeMap.size x levels := by
  induction more with
  | zero => rfl
  | succ more ih => rw [← ih, ← Nat.add_assoc]; exact depthGo_step _ x levels [] .nil (fun _ h => (nomatch h)) (by simp)

/-- **How deep an item sits is read from the scope occurrences above its own**, and from no count of the others. -/
theorem depth_seen {s s' : State} {item : OpenItem} (agree : ∀ x, Above item.scope x → (Cell.scope x).Agree s s') :
    depth s' item = depth s item := by
  have walk : ∀ fuel x levels, Above item.scope x → depth.go s' fuel x levels = depth.go s fuel x levels := by
    intro fuel
    induction fuel with
    | zero => intro x levels _; rfl
    | succ fuel ih =>
      intro x levels above
      have same : s'.scopeOf? x = s.scopeOf? x := by
        have := agree x above
        simp only [Cell.Agree] at this
        simp only [State.scopeOf?, this]
      unfold depth.go; rw [same]
      cases found : (s.scopeOf? x).bind (·.parent) with
      | none => rfl
      | some parent =>
        obtain ⟨_, segment, longer⟩ := climbs_parent found
        exact ih parent (levels + 1) (List.IsSuffix.trans ⟨[segment], by simp [longer]⟩ above)
  unfold Feature.Subscriptions.depth
  rw [← depthGo_enough s _ _ s'.scopeMap.size, ← depthGo_enough s' _ _ s.scopeMap.size, Nat.add_comm s'.scopeMap.size]
  exact walk _ _ _ (List.suffix_refl _)

/-- A condition reads what its expression declares. -/
theorem predicate_seen {ctx : Ctx} (declared : Declared ctx) {scope : ScopeOccurrenceId} {condition : Expression} {s s' : State}
    (agree : ∀ c, EvalAt scope (expressionReads condition) c → c.Agree s s') :
    predicateHolds ctx s' scope condition = predicateHolds ctx s scope condition := by
  obtain ⟨variables, context, alike⟩ := evalContext_sameAt (program := ctx.program) agree
  unfold predicateHolds
  rw [context, declared.expression alike]

theorem reading_seen {ctx : Ctx} (declared : Declared ctx) {s s' : State} {item : OpenItem} {trigger : ConditionTrigger}
    (home : homeScope s' item = homeScope s item) (agree : ∀ c, EvalAt (homeScope s item) (expressionReads trigger.condition) c → c.Agree s s') :
    reading ctx s' item trigger = reading ctx s item trigger := by
  unfold reading; rw [home]; exact predicate_seen declared agree

theorem alike_of {ctx : Ctx} (declared : Declared ctx) {s s' : State} {item : OpenItem} (agree : ∀ c, SeatReads ctx s item c → c.Agree s s') :
    Alike ctx s s' item := by
  have home := homeScope_seen (agree _ .owners) fun x inside => agree _ (.owned inside)
  exact ⟨home, depth_seen fun x above => agree _ (.above above), inSubtree_seen fun x above => agree _ (.home above),
    fun trigger conditioned => reading_seen declared home fun c reads => agree c (.reads conditioned reads)⟩

/-! ## The conditions a write of some names decides -/

/-- Whether the element waits for a condition that reads one of `names`. -/
def woken (ctx : Ctx) (names : NameSet) (element : ElementId) : Bool :=
  (conditionOf? ctx element).any fun trigger => (expressionReads trigger.condition).meets names

/-- Whether the element's condition names what it reads. A text that does not may read the clock or the issuing user, which
change between two inputs without a write, so its recorded value need not be the one it has. -/
def named (ctx : Ctx) (element : ElementId) : Bool :=
  (conditionOf? ctx element).all fun trigger => !(expressionReads trigger.condition).all

/-- A condition no written name decides names what it reads: any write decides one that does not. -/
theorem named_of_beside {ctx : Ctx} {names : NameSet} (some_ : names.names ≠ []) {element : ElementId} (beside : woken ctx names element = false) :
    named ctx element = true := by
  unfold woken at beside; unfold named
  cases conditioned : conditionOf? ctx element with
  | none => rfl
  | some trigger =>
    rw [conditioned, Option.any_some] at beside
    rw [Option.all_some]
    cases all : (expressionReads trigger.condition).all with
    | false => rfl
    | true =>
      unfold NameSet.meets at beside
      cases empty : names.names with
      | nil => exact absurd empty some_
      | cons => simp [all, empty] at beside

/-- What offering a write of `names` reads: the open items whose conditions read one of them, each from where it sits. -/
inductive WokenReads (ctx : Ctx) (names : NameSet) (s : State) : Cell → Prop where
  | items : WokenReads ctx names s (.itemsWhere (woken ctx names ·.element))
  | item {k : ItemKey} {item : OpenItem} : s.openItems[k]? = some item → woken ctx names item.element = true → WokenReads ctx names s (.item k)
  | seat {k : ItemKey} {item : OpenItem} {c : Cell} : s.openItems[k]? = some item → woken ctx names item.element = true → SeatReads ctx s item c → WokenReads ctx names s c

/-- A state with the same open items, scope occurrences and owners reads the same cells. -/
theorem WokenReads.of_still {ctx : Ctx} {names : NameSet} {s t : State} {c : Cell} (reads : WokenReads ctx names t c)
    (items : t.openItems = s.openItems) (owners : t.owners = s.owners) (scopes : t.scopeMap = s.scopeMap) : WokenReads ctx names s c := by
  cases reads with
  | items => exact .items
  | item found wakes => exact .item (items ▸ found) wakes
  | seat found wakes seat =>
    refine .seat (items ▸ found) wakes ?_
    cases seat with
    | owners => exact .owners
    | owned inside => exact .owned (owners ▸ inside)
    | above above => exact .above above
    | home above => exact .home (homeScope_congr owners scopes _ ▸ above)
    | reads conditioned reads => exact .reads conditioned (homeScope_congr owners scopes _ ▸ reads)

/-- What it writes: the kinds of those items, and so every scan one of them may satisfy. -/
inductive WokenWrites (asked : ElementId → Bool) (s : State) : Cell → Prop where
  | item {k : ItemKey} {item : OpenItem} : s.openItems[k]? = some item → asked item.element = true → WokenWrites asked s (.item k)
  | scan {k : ItemKey} {item : OpenItem} {kind : OpenKind} {p : OpenItem → Bool} : s.openItems[k]? = some item → asked item.element = true → p { item with kind } = true → WokenWrites asked s (.itemsWhere p)

/-- Every open Conditional's last recorded value is the one its condition has now, at the elements `at_` holds of. -/
def RecordedAt (ctx : Ctx) (at_ : ElementId → Bool) (s : State) : Prop :=
  ∀ (k : ItemKey) item, s.openItems[k]? = some item → at_ item.element = true → Recorded ctx s item

theorem sameAsked_of {asked : ElementId → Bool} {s s' : State} (agree : (Cell.itemsWhere (asked ·.element)).Agree s s') :
    SameAsked asked s.openItems s'.openItems := fun k => by
  have := congrArg (·[k]?) agree
  simp only [Std.ExtTreeMap.getElem?_filter'] at this
  exact this

theorem twinned_of {ctx : Ctx} (declared : Declared ctx) {names : NameSet} {s s' : State} (formed : WellFormed ctx.program s)
    (formed' : WellFormed ctx.program s') (recorded : RecordedAt ctx (!woken ctx names ·) s) (recorded' : RecordedAt ctx (!woken ctx names ·) s')
    (agree : ∀ c, WokenReads ctx names s c → c.Agree s s') : Twinned ctx (woken ctx names) s s' where
  formed := formed
  formed' := formed'
  items := sameAsked_of (agree _ .items)
  alike _ _ found held := alike_of declared fun c reads => agree c (.seat found held reads)
  recorded k item found other := recorded k item found (by simp [other])
  recorded' k item found other := recorded' k item found (by simp [other])

section Cells

variable {asked : ElementId → Bool} {s s' t t' : State}

theorem evaluated_item (made : Evaluated asked s t) {k : ItemKey} (unwritten : ¬ WokenWrites asked s (.item k)) : t.openItems[k]? = s.openItems[k]? := by
  have other := made.other k
  cases after : t.openItems[k]? with
  | some item =>
    obtain ⟨was, found, seat⟩ := made.seats k item after
    have skip : asked item.element = false := by
      cases held : asked item.element with
      | false => rfl
      | true => exact absurd (.item found (seat.element ▸ held)) unwritten
    rw [after, show Option.filter (fun x => !asked x.element) (some item) = some item by simp [Option.filter, skip]] at other
    exact (Option.filter_eq_some_iff.mp other.symm).1.symm
  | none =>
    cases before : s.openItems[k]? with
    | none => rfl
    | some item =>
      have skip : asked item.element = false := by
        cases held : asked item.element with
        | false => rfl
        | true => exact absurd (.item before held) unwritten
      rw [after, before] at other
      simp [Option.filter, skip] at other

theorem evaluated_scan (made : Evaluated asked s t) {p : OpenItem → Bool} (unwritten : ¬ WokenWrites asked s (.itemsWhere p)) :
    (t.openItems.filter fun _ item => p item) = s.openItems.filter fun _ item => p item :=
  Std.ExtTreeMap.ext_getElem? fun k => by
    rw [Std.ExtTreeMap.getElem?_filter', Std.ExtTreeMap.getElem?_filter']
    by_cases written : WokenWrites asked s (.item k)
    · cases written with
      | @item _ item found held =>
        have quiet : ∀ kind, p { item with kind } = false := fun kind => by
          cases hit : p { item with kind } with
          | false => rfl
          | true => exact absurd (.scan found held hit) unwritten
        have before : (s.openItems[k]?).filter p = none := by rw [found]; simp [Option.filter, show p item = false from quiet item.kind]
        rw [before]
        cases after : t.openItems[k]? with
        | none => rfl
        | some later =>
          obtain ⟨was, found', seat⟩ := made.seats k later after
          rw [found] at found'; cases found'
          have : later = { item with kind := later.kind } := by
            obtain ⟨id, site, scope, element, position⟩ := seat
            cases later; cases item; simp_all
          rw [this]; simp [Option.filter, quiet]
    · rw [evaluated_item made written]

theorem WokenWrites.of_items {s t : State} {c : Cell} (written : WokenWrites asked s c) (items : t.openItems = s.openItems) : WokenWrites asked t c := by
  cases written with
  | item found held => exact .item (items ▸ found) held
  | scan found held hit => exact .scan (items ▸ found) held hit

theorem SameAsked.turn {m m' : OpenItems} (same : SameAsked asked m m') {k : ItemKey} {item : OpenItem} (found : m[k]? = some item)
    (held : asked item.element = true) : m'[k]? = some item := by
  have at_ := same k
  rw [found, show Option.filter (asked ·.element) (some item) = some item by simp [Option.filter, held]] at at_
  exact (Option.filter_eq_some_iff.mp at_).1

theorem SameAsked.symm {m m' : OpenItems} (same : SameAsked asked m m') : SameAsked asked m' m := fun k => (same k).symm

theorem WokenWrites.turn {c : Cell} (written : WokenWrites asked s' c) (same : SameAsked asked s.openItems s'.openItems) : WokenWrites asked s c := by
  cases written with
  | item found held => exact .item (same.symm.turn found held) held
  | scan found held hit => exact .scan (same.symm.turn found held) held hit

/-- What two states make of their offers agrees at every item written. -/
theorem evaluated_both (same : SameAsked asked s.openItems s'.openItems) (made : Evaluated asked s t) (made' : Evaluated asked s' t')
    (items : SameAsked asked t.openItems t'.openItems) {k : ItemKey} (written : WokenWrites asked s (.item k)) :
    t'.openItems[k]? = t.openItems[k]? := by
  cases written with
  | @item _ item found held =>
    cases after : t.openItems[k]? with
    | some later =>
      obtain ⟨was, found', seat⟩ := made.seats k later after
      rw [found] at found'; cases found'
      exact items.turn after (by rw [← seat.element]; exact held)
    | none =>
      cases after' : t'.openItems[k]? with
      | none => rfl
      | some later =>
        obtain ⟨was, found', seat⟩ := made'.seats k later after'
        rw [same.turn found held] at found'; cases found'
        have := items.symm.turn after' (by rw [← seat.element]; exact held)
        rw [after] at this; cases this

theorem evaluated_scan_both (same : SameAsked asked s.openItems s'.openItems) (made : Evaluated asked s t) (made' : Evaluated asked s' t')
    (items : SameAsked asked t.openItems t'.openItems) {p : OpenItem → Bool}
    (before : (s'.openItems.filter fun _ item => p item) = s.openItems.filter fun _ item => p item) :
    (t'.openItems.filter fun _ item => p item) = t.openItems.filter fun _ item => p item :=
  Std.ExtTreeMap.ext_getElem? fun k => by
    rw [Std.ExtTreeMap.getElem?_filter', Std.ExtTreeMap.getElem?_filter']
    by_cases written : WokenWrites asked s (.item k)
    · rw [evaluated_both same made made' items written]
    · rw [evaluated_item made written, evaluated_item made' fun h => written (h.turn same)]
      have := congrArg (·[k]?) before
      simpa only [Std.ExtTreeMap.getElem?_filter'] using this

end Cells

/-! ## The end as one state -/

theorem evaluateItem_kin {ctx : Ctx} {item : OpenItem} {trigger : ConditionTrigger} {s t : State} {fires : Bool}
    (ran : evaluateItem ctx item trigger s = .ok (t, fires)) : Rekinded s t := by
  unfold evaluateItem at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals cases ran
  all_goals first | exact .refl s | exact rekindItem_rekinded s _ _

/-- What one write's offers make of a state: they record readings and queue firings. -/
theorem offerOne_shape {ctx : Ctx} {s t : State} {earlier later : List OpenItem} {write : WriteEvent}
    (ran : offerOne ctx (s, earlier) write = .ok (t, later)) :
    Rekinded s t ∧ ∃ fired : List (ItemKey × Fired), t.batchSignals = s.batchSignals ++ fired.map fun p => .fire p.1 p.2 := by
  unfold offerOne at ran
  obtain ⟨⟨u, fired⟩, inner, ran⟩ := Laws.Step.bind_ok ran
  obtain ⟨firings, _, ran⟩ := Laws.Step.bind_ok ran
  cases ran
  have kin : Rekinded s u := by
    refine Laws.foldlM_holds (holds := fun pair : State × List OpenItem => Rekinded s pair.1) _ (fun pair p next _ held stepped => ?_) _ _ (.refl s) inner
    unfold offerStep at stepped
    obtain ⟨⟨evaluated, fires⟩, evaluation, stepped⟩ := Laws.Step.bind_ok stepped
    cases stepped
    exact held.trans (evaluateItem_kin evaluation)
  refine ⟨kin.trans (fireAll_evaluated (asked := fun _ => true) _ _ _).kin, firings.map fun item => (item.id, .condition (some write)), ?_⟩
  rw [fireAll_eq, offerFold_signals inner, List.map_map]; rfl

theorem offered_shape {ctx : Ctx} {writes : List WriteEvent} {s t : State} (ran : offerWrites ctx writes s = .ok t) :
    Rekinded s t ∧ ∃ fired : List (ItemKey × Fired), t.batchSignals = s.batchSignals ++ fired.map fun p => .fire p.1 p.2 := by
  have fold : ∀ (writes : List WriteEvent) {s : State} {earlier : List OpenItem} {last : State × List OpenItem},
      writes.foldlM (offerOne ctx) (s, earlier) = .ok last →
      Rekinded s last.1 ∧ ∃ fired : List (ItemKey × Fired), last.1.batchSignals = s.batchSignals ++ fired.map fun p => .fire p.1 p.2 := by
    intro writes
    induction writes with
    | nil => intro s earlier last ran; cases ran; exact ⟨.refl s, [], by simp⟩
    | cons write rest ih =>
      intro s earlier last ran
      rw [List.foldlM_cons] at ran
      obtain ⟨⟨mid, later⟩, one, ran⟩ := Laws.Step.bind_ok ran
      obtain ⟨kin, fired, grown⟩ := offerOne_shape one
      obtain ⟨kin', more, grown'⟩ := ih ran
      exact ⟨kin.trans kin', fired ++ more, by rw [grown', grown]; simp⟩
  rw [offerWrites_eq] at ran
  cases folded : writes.foldlM (offerOne ctx) (s, []) with
  | error e => rw [folded] at ran; cases ran
  | ok last => rw [folded] at ran; cases ran; exact fold writes folded

/-- The end from what the offers made: `signals` queued under the unit's keys beside its tokens. -/
def endedWith (unit : UnitKey) (cause : Cause) (element : Option ElementId) (owner : ScopeOccurrenceId) (s : State)
    (items : OpenItems) (reach : ReachIndex) (reporting : List ScopeOccurrenceId) (signals : List Signal) : State :=
  { (({ journalDraft unit cause element owner s with openItems := items, reachIn := reach, reporting, batchSignals := signals } : State).queueBatch unit)
    with issuing := .ofRoot .seed, issueNext := 0 }

/-- The unit's end, its writes offered. -/
def wokenEnded (ctx : Ctx) (unit : UnitKey) (cause : Cause) (element : Option ElementId) (owner : ScopeOccurrenceId) (s : State) : Outcome :=
  (offerWrites ctx (s.writes.drop s.draft.offered) (journalDraft unit cause element owner s)).map fun t =>
    endedWith unit cause element owner s t.openItems t.reachIn t.reporting (t.batchSignals ++ (releases ctx s.writes s).map (.release ·.id))

/-- The unit's signals open no group. -/
def Plainly : Signal → Prop
  | .fire _ _ => True
  | .release _ => True
  | _ => False

theorem groupKey_fire {hooks : Hooks} (ctx : Ctx) (s : State) (id : ItemKey) (fired : Fired) :
    groupKey? ctx s (signalWork hooks ctx (.fire id fired)) = .ok none := by
  have : finishOf? ctx s (signalWork hooks ctx (.fire id fired)) = none := by
    unfold finishOf? signalWork; cases ctx.program.options.branchSchedule <;> rfl
  have quiet : readyKey? s (signalWork hooks ctx (.fire id fired)) = .ok none := by unfold readyKey? signalWork; rfl
  simp only [groupKey?, finishKey?, this, quiet, bind, Except.bind]

/-- **The end of a unit that wrote**, on hooks that offer its writes to the open Conditionals. -/
theorem conclude_woken {hooks : Hooks} {ctx : Ctx} (offers : hooks.written = offerWrites) {unit : UnitKey} {cause : Cause} {element : Option ElementId}
    {owner : ScopeOccurrenceId} {s : State} (written : Written s) :
    conclude hooks ctx unit cause element owner s = wokenEnded ctx unit cause element owner s := by
  obtain ⟨signals, intents, cancelled⟩ := written
  have grouped : ∀ (t : State) (found : List Signal), (∀ signal ∈ found, Plainly signal) → found.mapM (fun signal =>
      groupKey? ctx t (signalWork hooks ctx signal)) = .ok (found.map fun _ => none) := by
    intro t found plain
    induction found with
    | nil => rfl
    | cons first rest ih =>
      have one : groupKey? ctx t (signalWork hooks ctx first) = .ok none := by
        have := plain first (.head _)
        cases first <;> simp only [Plainly] at this
        · exact groupKey_fire ctx t _ _
        · exact groupKey_release ctx t _
      simp only [List.map_cons, List.mapM_cons, one, ih fun signal inside => plain signal (.tail _ inside), bind, Except.bind, pure, Except.pure]
  have fresh : ∀ (t : State) (found : List Signal), groupsFresh t (found.map fun _ => none) = true := by
    intro t found
    induction found with
    | nil => exact groupsFresh_nil t
    | cons first rest ih => rw [List.map_cons, groupsFresh_none]; exact ih
  have none_ : ∀ found : List Signal, (fun index : Nat => ((found.map fun _ => (none : Option UnitKey))[index]?).join) = fun _ => none := by
    intro found; funext index; rw [List.getElem?_map]; cases found[index]? <;> rfl
  unfold conclude wokenEnded
  simp only [cancelled, List.foldlM_nil, pure, Except.pure, bind, Except.bind, offers]
  cases offered : offerWrites ctx (s.writes.drop s.draft.offered) (journalDraft unit cause element owner s) with
  | error e => rfl
  | ok t =>
    obtain ⟨kin, fired, batch⟩ := offered_shape offered
    have same : releases ctx s.writes t = releases ctx s.writes s :=
      releases_names fun c reads => by cases reads <;> (rw [kin.rest]; simp [Cell.Agree, journalDraft_eq])
    have empty : (journalDraft unit cause element owner s).batchSignals = [] := by simp [journalDraft_eq, signals]
    rw [empty, List.nil_append] at batch
    have plain : ∀ signal ∈ t.batchSignals ++ (releases ctx s.writes s).map (.release ·.id), Plainly signal := by
      intro signal inside
      rcases List.mem_append.mp inside with h | h
      · rw [batch] at h; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; exact trivial
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; exact trivial
    simp only [queueReleases_eq, same, grouped _ _ plain, fresh, Bool.not_true, Bool.false_eq_true, ite_false, none_, Except.map, endedWith]
    congr 1
    conv => lhs; rw [kin.rest]

/-! ## The end is local -/

/-- What the state of a unit's end is, for its offers to be read: its journalled state well-formed, and the recorded value of every
open Conditional no written name decides the one it has now. -/
structure Offering (ctx : Ctx) (names : NameSet) (unit : UnitKey) (cause : Cause) (element : Option ElementId) (owner : ScopeOccurrenceId)
    (s : State) : Prop extends Written s where
  formed : WellFormed ctx.program (journalDraft unit cause element owner s)
  recorded : RecordedAt ctx (!woken ctx names ·) (journalDraft unit cause element owner s)

inductive OfferReads (ctx : Ctx) (names : NameSet) (unit : UnitKey) (s : State) : Cell → Prop where
  | ended {c} : EndReads ctx unit s c → OfferReads ctx names unit s c
  | woken {c} : WokenReads ctx names s c → OfferReads ctx names unit s c

inductive OfferWrites (ctx : Ctx) (names : NameSet) (unit : UnitKey) (s : State) : Cell → Prop where
  | ended {c} : EndWrites unit s c → OfferWrites ctx names unit s c
  | woken {c} : WokenWrites (woken ctx names) s c → OfferWrites ctx names unit s c

theorem wokenEnded_local {ctx : Ctx} [Std.TransCmp ctx.issuerOrder] (edge : ctx.program.options.conditionalRetrigger = .edge) (declared : Declared ctx)
    {names : NameSet} {unit : UnitKey} {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId} {s : State}
    (at_ : Offering ctx names unit cause element owner s)
    (contests : ∀ s', Offering ctx names unit cause element owner s' → (∀ c, OfferReads ctx names unit s c → c.Agree s s') →
      Contests ctx (woken ctx names) (journalDraft unit cause element owner s) (journalDraft unit cause element owner s')) :
    LocalAt (Offering ctx names unit cause element owner) (lift (wokenEnded ctx unit cause element owner))
      ⟨OfferReads ctx names unit s, OfferWrites ctx names unit s⟩ s := by
  intro s' at' agree t a ran
  have ended : ∀ c, EndReads ctx unit s c → c.Agree s s' := fun c reads => agree c (.ended reads)
  have run := ended _ (.own .running)
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have report := ended _ (.own .idled)
  simp only [Cell.Agree] at report
  have tokens : ∀ index, s'.queuedTokens[unit.tokenUnit index]? = s.queuedTokens[unit.tokenUnit index]? :=
    fun index => ended _ (.own (.token index))
  have found : releases ctx s'.writes s' = releases ctx s.writes s := by
    rw [r6]; exact releases_names fun c reads => ended c (.releases reads)
  have made := lift_ok.mp ran
  unfold wokenEnded at made
  cases offered : offerWrites ctx (s.writes.drop s.draft.offered) (journalDraft unit cause element owner s) with
  | error e => rw [offered] at made; cases made
  | ok u =>
    rw [offered] at made
    have shifted : ∀ c, WokenReads ctx names (journalDraft unit cause element owner s) c →
        c.Agree (journalDraft unit cause element owner s) (journalDraft unit cause element owner s') := by
      intro c reads
      have back : WokenReads ctx names s c :=
        reads.of_still (by simp [journalDraft_eq]) (by simp [journalDraft_eq]) (by simp [journalDraft_eq])
      have at_ := agree c (.woken back)
      have still : ∀ t : State, (c.Agree t (journalDraft unit cause element owner t)) := by
        intro t
        cases back with
        | items => simp [Cell.Agree, journalDraft_eq]
        | item _ _ => simp [Cell.Agree, journalDraft_eq]
        | seat held wakes seat =>
          cases seat with
          | reads conditioned reads => cases reads with
            | seen reads => cases reads <;> simp [Cell.Agree, journalDraft_eq]
            | clock => simp [Cell.Agree, journalDraft_eq]
          | _ => simp [Cell.Agree, journalDraft_eq]
      exact (still s).symm.trans (at_.trans (still s'))
    obtain ⟨u', offered', twinned, kin, kin', more, batch, batch'⟩ := offerWrites_same edge
      (twinned_of declared at_.formed at'.formed at_.recorded at'.recorded shifted) (contests s' at' agree) offered
    have written' : wokenEnded ctx unit cause element owner s' = .ok (endedWith unit cause element owner s' u'.openItems u'.reachIn u'.reporting
        (u'.batchSignals ++ (releases ctx s.writes s).map (.release ·.id))) := by
      unfold wokenEnded
      rw [show s'.writes.drop s'.draft.offered = s.writes.drop s.draft.offered by rw [r6, r7], offered']
      simp only [Except.map, found]
    have signals : u'.batchSignals = u.batchSignals := by
      rw [batch, batch']; simp only [journalDraft_eq]; rw [at_.signals, at'.signals]
    cases made
    refine ⟨_, lift_ok.mpr written', fun c => ?_⟩
    rw [signals]
    have items : ∀ t : State, (journalDraft unit cause element owner t).openItems = t.openItems := fun t => by simp [journalDraft_eq]
    have same : SameAsked (woken ctx names) (journalDraft unit cause element owner s).openItems (journalDraft unit cause element owner s').openItems := by
      rw [items, items]; exact sameAsked_of (agree _ (.woken .items))
    have lifts : ∀ {t : State} {c}, WokenWrites (woken ctx names) (journalDraft unit cause element owner t) c ↔ WokenWrites (woken ctx names) t c :=
      fun {t c} => ⟨fun h => h.of_items (items t).symm, fun h => h.of_items (items t)⟩
    have opened : ∀ (t : State) m r q found, (endedWith unit cause element owner t m r q found).openItems = m := fun t m r q found => by
      simp only [endedWith, queueBatch_grouped_eq]
    cases c
    case item key =>
      simp only [Cell.Agree, opened]
      refine ⟨fun h _ => ?_, fun unwritten => ?_⟩
      · cases h with
        | ended h => cases h
        | woken h => exact evaluated_both same kin kin' twinned.items (lifts.mpr h)
      · have one : ¬ WokenWrites (woken ctx names) (journalDraft unit cause element owner s) (.item key) := fun h => unwritten (.woken (lifts.mp h))
        have two : ¬ WokenWrites (woken ctx names) (journalDraft unit cause element owner s') (.item key) := fun h => one (h.turn same)
        exact ⟨(evaluated_item kin one).trans (by rw [items]), (evaluated_item kin' two).trans (by rw [items])⟩
    case itemsWhere p =>
      simp only [Cell.Agree, opened]
      refine ⟨fun h before => ?_, fun unwritten => ?_⟩
      · exact evaluated_scan_both same kin kin' twinned.items (by rw [items, items]; exact before trivial)
      · have one : ¬ WokenWrites (woken ctx names) (journalDraft unit cause element owner s) (.itemsWhere p) := fun h => unwritten (.woken (lifts.mp h))
        have two : ¬ WokenWrites (woken ctx names) (journalDraft unit cause element owner s') (.itemsWhere p) := fun h => one (h.turn same)
        exact ⟨(evaluated_scan kin one).trans (by rw [items]), (evaluated_scan kin' two).trans (by rw [items])⟩
    all_goals simp only [endedWith, queueBatch_grouped_eq, journalDraft_eq, r1, r3, tokens, at_.intents, at'.intents, List.isEmpty_nil, ite_true]
    case running => exact ⟨fun _ _ => rfl, fun h => absurd (.ended .running) h⟩
    case transition key =>
      by_cases same : unit = key
      · subst same; exact ⟨fun _ _ => by simp [Cell.Agree, r7], fun h => absurd (.ended .transition) h⟩
      · exact ⟨fun h => by rcases h with h | h <;> cases h; exact absurd rfl same, fun _ => by simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, same]⟩
    case signal key =>
      simp only [Cell.Agree]
      refine ⟨fun h _ => (inserted_getElem? _ _ _).1 (h.casesOn (fun h => ended _ (.own h)) (fun h => nomatch h)), fun unwritten => ?_⟩
      exact ⟨(inserted_getElem? (m' := s.queuedSignals) _ _ _).2 fun x _ same => unwritten (same ▸ .ended (.release x.2)),
        (inserted_getElem? (m' := s.queuedSignals) _ _ _).2 fun x _ same => unwritten (same ▸ .ended (.release x.2))⟩
    case token key =>
      simp only [Cell.Agree]
      refine ⟨fun h _ => (inserted_getElem? _ _ _).1 (h.casesOn (fun h => ended _ (.own h)) (fun h => nomatch h)), fun unwritten => ?_⟩
      · have apart : ∀ x ∈ s.batchTokens.zipIdx, unit.tokenUnit x.2 ≠ key := fun x _ same => unwritten (same ▸ .ended (.token x.2))
        exact ⟨(inserted_getElem? (m' := s.queuedTokens) _ _ _).2 apart, (inserted_getElem? (m' := s.queuedTokens) _ _ _).2 apart⟩
    case idled key =>
      by_cases same : s.issuing = key
      · subst same; exact ⟨fun _ _ => idleReport_congr _ report, fun h => absurd (.ended .idled) h⟩
      · exact ⟨fun h => by rcases h with h | h <;> cases h; exact absurd rfl same, fun _ => ⟨idleReport_other _ _ same, idleReport_other _ _ same⟩⟩
    all_goals exact ⟨fun h => (by rcases h with h | h <;> cases h), fun _ => ⟨rfl, rfl⟩⟩

end Kernel.Proofs.Concurrency.Equal
