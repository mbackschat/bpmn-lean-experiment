module

public import Kernel.Proofs.Concurrency.EqualClimb
public import Kernel.Laws.Subscriptions
public import Kernel.Laws.Data
public import Kernel.Laws.Admission.Profile
public import Kernel.Proofs.Concurrency.EqualPair
public import Kernel.Laws.Step.Jobs
public import Kernel.Laws.Registry
import all Kernel.Feature.Listeners
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Stale
import all Kernel.Step.Commit
import all Kernel.Step.Release
import all Kernel.Proofs.Concurrency.EqualPair
import all Kernel.State
import all Kernel.State.Summarized
import all Kernel.State.Tree
import all Kernel.State.Wait
import all Kernel.State.Variables
import all Kernel.State.Items
import all Kernel.Hooks
import all Kernel.Feature.Data
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.Laws.Admission.Profile

/-! Scratch (K5b option A calibration): the Data gate's Data-local lemma, the unit-boundary invariant `EdgeRecorded` that
the `sound` half of the Conditional offer clauses needs under `ConditionalRetrigger.edge`, and its closing law: an offer of
the pending writes turns the mid-unit form (`Pending`) into `EdgeRecorded`. -/

@[expose] public section

namespace K5bEdge

open Kernel Kernel.Feature.Subscriptions Kernel.Laws.State Kernel.Step

/-! ## The Data gate -/

namespace Gate

/-- Outside `TechnicalFailure.incident` Data offers every writer's writes. -/
theorem offers_of_ne {ctx : Ctx} (writer : Writer) (other : ctx.program.options.technicalFailure ≠ .incident) :
    Feature.Data.offers ctx writer = true := by
  unfold Feature.Data.offers
  cases h : ctx.program.options.technicalFailure with
  | hostFailure => simp
  | incident => exact absurd h other

/-- **Under `orderInvariant` every write Data makes is offered**: profile admission leaves `technicalFailure` at its
standards reading (`Laws.Admission.Profile.standards_of_options`), so the gate never honours `Writer.offered = false`. -/
theorem offers_of_orderInvariant {reach : Admission.Profile.Reach} {ctx : Ctx}
    (admitted : Admission.Profile.options reach ctx.program.options = none)
    (invariant : ctx.program.options.branchSchedule = .orderInvariant) (writer : Writer) :
    Feature.Data.offers ctx writer = true := by
  apply offers_of_ne
  rw [Laws.Admission.Profile.standards_of_options admitted invariant]
  simp [Laws.Admission.Profile.standards]

/-- **A write Data makes under the gate is logged**: it sets its variable through `State.setVariable`, which appends its
write event to `State.writes`, never through `State.setUnoffered`. -/
theorem write_logged {ctx : Ctx} {writer : Writer} {scope : ScopeOccurrenceId} {state after : State}
    {binding : String × Value} (offered : Feature.Data.offers ctx writer = true)
    (ran : Feature.Data.write ctx writer scope state binding = .ok after) :
    ∃ target noted, after = noted.setVariable target binding.1 binding.2 ∧
      (noted = state.holdTransient target binding.1 ∨ noted = state.recordWrite target binding.1 (some binding.2) writer.source) := by
  obtain ⟨name, value⟩ := binding
  unfold Feature.Data.write at ran
  dsimp only at ran
  cases lands : Feature.Data.landing ctx writer.rule scope state name with
  | error failure =>
    simp only [lands, bind, Except.bind] at ran
    split at ran <;> cases ran
  | ok target =>
    simp only [lands, bind, Except.bind] at ran
    split at ran
    · cases ran
    · split at ran
      · cases ran
      · cases ran
        refine ⟨target, if writer.transients.contains name then state.holdTransient target name
          else state.recordWrite target name (some value) writer.source, ?_, ?_⟩
        · simp only [offered, State.setVariableAs, ↓reduceIte]
        · dsimp only
          split
          · exact .inl rfl
          · exact .inr rfl

end Gate

/-! ## The invariant -/

namespace Edge

/-- **An open item's edge record holds at `s`**: a Conditional item records, as its last value, its predicate's value at
`s`, read where its condition reads from (`homeScope`). -/
def Recorded (ctx : Ctx) (s : State) (item : OpenItem) : Prop :=
  ∀ detail trigger, item.kind.view.conditional = some detail → itemCondition? ctx item = some trigger →
    ∃ value, predicateHolds ctx s (homeScope s item) trigger.condition = .ok value ∧ detail.lastValue = some value

/-- **`EdgeRecorded`**: every open item's edge record holds. The unit-boundary invariant the `sound` half of the
`written`, `evaluateTaken` and `evaluateBegun` clauses needs under `ConditionalRetrigger.edge`: an offer then changes an
item, and fires it, only where the write changed its predicate's value. -/
def EdgeRecorded (ctx : Ctx) (s : State) : Prop :=
  ∀ (key : ItemKey) item, s.openItems[key]? = some item → Recorded ctx s item

/-- What an edge record reads of the state besides the item: the scope tree, the owner index, the variables and the
clock. -/
structure Base (s t : State) : Prop where
  scopes : t.scopeMap = s.scopeMap
  owners : t.owners = s.owners
  variables : t.variables = s.variables
  clock : t.logicalTimeMs = s.logicalTimeMs

theorem Base.refl (s : State) : Base s s := ⟨rfl, rfl, rfl, rfl⟩

theorem Base.trans {s t u : State} (first : Base s t) (second : Base t u) : Base s u :=
  ⟨second.scopes.trans first.scopes, second.owners.trans first.owners, second.variables.trans first.variables,
    second.clock.trans first.clock⟩

theorem visible_base {s t : State} (base : Base s t) (program : Program) (x : ScopeOccurrenceId) :
    t.visible program x = s.visible program x := by
  have frame : ∀ y, t.frame program y = s.frame program y := by
    intro y; simp only [State.frame, State.ownVariables, State.shows, State.scopeOf?, base.scopes, base.variables]
  unfold State.visible
  suffices walk : ∀ segments (y : ScopeOccurrenceId) (same : y.segments = segments),
      State.visible.go t program segments y same = State.visible.go s program segments y same from walk _ _ rfl
  intro segments
  induction segments with
  | nil => intro y same; simp only [State.visible.go, frame]
  | cons segment rest ih =>
    intro y same
    simp only [State.visible.go, frame, State.calledRoot, State.stands, State.scopeOf?, base.scopes, ih] <;> rfl

theorem predicateHolds_base {ctx : Ctx} {s t : State} (base : Base s t) (x : ScopeOccurrenceId) (condition : Expression) :
    predicateHolds ctx t x condition = predicateHolds ctx s x condition := by
  unfold predicateHolds
  simp only [State.evalContext, visible_base base, base.clock]

theorem homeScope_base {s t : State} (base : Base s t) (item : OpenItem) : homeScope t item = homeScope s item := by
  simp only [homeScope, State.ownScope, State.localScope?, State.ownedBy, base.owners, base.scopes]

theorem inSubtree_base {s t : State} (base : Base s t) (owner x : ScopeOccurrenceId) :
    t.inSubtree owner x = s.inSubtree owner x :=
  Kernel.Proofs.Concurrency.Equal.inSubtree_seen (fun y _ => by
    simp only [Kernel.Proofs.Concurrency.Equal.Cell.Agree, base.scopes]) owner

theorem Recorded.base {ctx : Ctx} {s t : State} {item : OpenItem} (base : Base s t) (recorded : Recorded ctx s item) :
    Recorded ctx t item := by
  intro detail trigger conditional condition
  obtain ⟨value, holds, last⟩ := recorded detail trigger conditional condition
  exact ⟨value, by rw [homeScope_base base, predicateHolds_base base]; exact holds, last⟩

/-- What an offer keeps of an item: everything but its kind's payload. -/
def Shape (item : OpenItem) : ItemKey × ElementId × ScopeOccurrenceId × ItemSite × Bool :=
  (item.id, item.element, item.scope, item.site, item.kind.view.conditional.isSome)

theorem itemCondition_shape {ctx : Ctx} {a b : OpenItem} (same : Shape a = Shape b) : itemCondition? ctx a = itemCondition? ctx b := by
  simp only [Shape, Prod.mk.injEq] at same
  simp only [itemCondition?, same.2.1]

theorem homeScope_shape {s : State} {a b : OpenItem} (same : Shape a = Shape b) : homeScope s a = homeScope s b := by
  simp only [Shape, Prod.mk.injEq] at same
  simp only [homeScope, homeOwner, OpenItem.attachedTo, same.1, same.2.2.1, same.2.2.2.1]

/-! ## One item's evaluation under `edge` -/

/-- An edge evaluation leaves the state, for an item that is not Conditional, or records the predicate's value. -/
theorem evaluateItem_edge {ctx : Ctx} (edge : ctx.program.options.conditionalRetrigger = .edge) {item : OpenItem}
    {trigger : ConditionTrigger} {s t : State} {fires : Bool} (ran : evaluateItem ctx item trigger s = .ok (t, fires)) :
    (item.kind.view.conditional = none ∧ t = s) ∨ ∃ detail value, item.kind.view.conditional = some detail ∧
      predicateHolds ctx s (homeScope s item) trigger.condition = .ok value ∧
        t = s.rekindItem item.id (.conditional { detail with lastValue := some value }) := by
  unfold evaluateItem at ran
  cases conditional : item.kind.view.conditional with
  | none => simp only [conditional] at ran; cases ran; exact .inl ⟨rfl, rfl⟩
  | some detail =>
    simp only [conditional, bind, Except.bind] at ran
    cases holds : predicateHolds ctx s (homeScope s item) trigger.condition with
    | error e => rw [holds] at ran; cases ran
    | ok value =>
      rw [holds] at ran
      dsimp only at ran
      rw [edge] at ran
      cases ran
      exact .inr ⟨detail, value, rfl, rfl, rfl⟩

theorem rekind_base (s : State) (id : ItemKey) (kind : OpenKind) : Base s (s.rekindItem id kind) := ⟨rfl, rfl, rfl, rfl⟩

theorem rekind_self (s : State) (id : ItemKey) (kind : OpenKind) :
    (s.rekindItem id kind).openItems[id]? = (s.openItems[id]?).map fun item => { item with kind } := by
  simp only [State.rekindItem, Std.ExtTreeMap.getElem?_modify_self]

theorem rekind_other (s : State) {id k : ItemKey} (kind : OpenKind) (other : id ≠ k) :
    (s.rekindItem id kind).openItems[k]? = s.openItems[k]? := by
  simp only [State.rekindItem, Std.ExtTreeMap.getElem?_modify]
  split
  · rename_i same; exact absurd (Std.LawfulEqCmp.eq_of_compare same) other
  · rfl

/-! ## The offer of a list of writes closes the edge records it reaches -/

/-- The key `k` holds an item whose edge record holds. -/
def Done (ctx : Ctx) (s : State) (k : ItemKey) : Prop := ∃ item, s.openItems[k]? = some item ∧ Recorded ctx s item

/-- What an offer keeps of the state it starts from: what edge records read, every item but its kind's payload, and the
micro-step's writes and how many of them are offered. -/
structure Kept (s t : State) : Prop where
  base : Base s t
  shape : ∀ k : ItemKey, (t.openItems[k]?).map Shape = (s.openItems[k]?).map Shape
  writes : t.writes = s.writes
  offered : t.draft.offered = s.draft.offered

theorem Kept.refl (s : State) : Kept s s := ⟨.refl s, fun _ => rfl, rfl, rfl⟩

theorem Kept.trans {s t u : State} (first : Kept s t) (second : Kept t u) : Kept s u :=
  ⟨first.base.trans second.base, fun k => (second.shape k).trans (first.shape k), second.writes.trans first.writes,
    second.offered.trans first.offered⟩

theorem Done.base {ctx : Ctx} {s t : State} {k : ItemKey} (base : Base s t) (same : t.openItems[k]? = s.openItems[k]?)
    (done : Done ctx s k) : Done ctx t k := by
  obtain ⟨item, found, recorded⟩ := done
  exact ⟨item, same.trans found, recorded.base base⟩

/-- A key whose item is not Conditional holds its edge record vacuously. -/
theorem Done.unconditional {ctx : Ctx} {s : State} {k : ItemKey} {item : OpenItem} (found : s.openItems[k]? = some item)
    (plain : item.kind.view.conditional.isSome = false) : Done ctx s k :=
  ⟨item, found, fun detail _ conditional _ => by rw [conditional] at plain; cases plain⟩

/-- A key whose item has no Conditional trigger holds its edge record vacuously. -/
theorem Done.untriggered {ctx : Ctx} {s : State} {k : ItemKey} {item : OpenItem} (found : s.openItems[k]? = some item)
    (none_ : itemCondition? ctx item = none) : Done ctx s k :=
  ⟨item, found, fun _ _ _ condition => by rw [condition] at none_; cases none_⟩

theorem found_of_shape {s : State} {k : ItemKey} {item : OpenItem} (shape : (s.openItems[k]?).map Shape = some (Shape item)) :
    ∃ current, s.openItems[k]? = some current ∧ Shape current = Shape item := by
  cases found : s.openItems[k]? with
  | none => rw [found] at shape; cases shape
  | some current => rw [found] at shape; exact ⟨current, rfl, Option.some.inj shape⟩

/-- **One edge evaluation keeps every edge record and records the evaluated item's**, from the state whose item at the
evaluated key has the evaluated item's shape. -/
theorem evaluateItem_done {ctx : Ctx} (edge : ctx.program.options.conditionalRetrigger = .edge) {item : OpenItem}
    {trigger : ConditionTrigger} {s t : State} {fires : Bool}
    (shape : (s.openItems[item.id]?).map Shape = some (Shape item)) (condition : itemCondition? ctx item = some trigger)
    (ran : evaluateItem ctx item trigger s = .ok (t, fires)) :
    Kept s t ∧ (∀ k, Done ctx s k → Done ctx t k) ∧ Done ctx t item.id := by
  obtain ⟨current, found, same⟩ := found_of_shape shape
  rcases evaluateItem_edge edge ran with ⟨plain, rfl⟩ | ⟨detail, value, conditional, holds, rfl⟩
  · refine ⟨.refl _, fun _ done => done, Done.unconditional found ?_⟩
    have := congrArg (fun x => x.2.2.2.2) same
    simp only [Shape] at this
    rw [this, plain]; rfl
  · have base := rekind_base s item.id (.conditional { detail with lastValue := some value })
    have currentConditional : current.kind.view.conditional.isSome = true := by
      have := congrArg (fun x => x.2.2.2.2) same
      simp only [Shape] at this
      rw [this, conditional]; rfl
    refine ⟨⟨base, fun k => ?_, rfl, rfl⟩, fun k done => ?_, ?_⟩
    · by_cases other : item.id = k
      · subst other
        rw [rekind_self, found]
        simp only [Option.map_some, Shape, Laws.State.conditional_view, Option.isSome_some, currentConditional]
      · rw [rekind_other s _ other]
    · by_cases other : item.id = k
      · subst other
        refine ⟨_, by rw [rekind_self, found]; rfl, fun detail' trigger' kind condition' => ?_⟩
        rw [Laws.State.conditional_view] at kind
        cases kind
        have newShape : Shape { current with kind := .conditional { detail with lastValue := some value } } = Shape item := by
          rw [← same]; simp only [Shape, Laws.State.conditional_view, Option.isSome_some, currentConditional]
        rw [itemCondition_shape newShape, condition] at condition'
        cases condition'
        exact ⟨value, by rw [homeScope_shape newShape, homeScope_base base, predicateHolds_base base]; exact holds, rfl⟩
      · exact done.base base (rekind_other s _ other)
    · refine ⟨_, by rw [rekind_self, found]; rfl, fun detail' trigger' kind condition' => ?_⟩
      rw [Laws.State.conditional_view] at kind
      cases kind
      have newShape : Shape { current with kind := .conditional { detail with lastValue := some value } } = Shape item := by
        rw [← same]; simp only [Shape, Laws.State.conditional_view, Option.isSome_some, currentConditional]
      rw [itemCondition_shape newShape, condition] at condition'
      cases condition'
      exact ⟨value, by rw [homeScope_shape newShape, homeScope_base base, predicateHolds_base base]; exact holds, rfl⟩

/-- One write's evaluation chain, as `offerBeside` folds it. -/
def chainStep (ctx : Ctx) : State × List OpenItem → OpenItem × ConditionTrigger → Except Failure (State × List OpenItem) :=
  fun (state, fired) (item, trigger) => do
    let (state, fires) ← evaluateItem ctx item trigger state
    pure (state, if fires then fired ++ [item] else fired)

/-- **The chain records every item it evaluates and keeps every record.** -/
theorem chain_done {ctx : Ctx} (edge : ctx.program.options.conditionalRetrigger = .edge) :
    ∀ (l : List (OpenItem × ConditionTrigger)) (s t : State) (fired fired' : List OpenItem),
      (∀ p ∈ l, (s.openItems[p.1.id]?).map Shape = some (Shape p.1) ∧ itemCondition? ctx p.1 = some p.2) →
      l.foldlM (chainStep ctx) (s, fired) = .ok (t, fired') →
      Kept s t ∧ (∀ k, Done ctx s k → Done ctx t k) ∧ ∀ p ∈ l, Done ctx t p.1.id
  | [], s, t, fired, fired', _, ran => by
    simp only [List.foldlM_nil, pure, Except.pure] at ran
    cases ran
    exact ⟨.refl s, fun _ done => done, fun _ inside => by cases inside⟩
  | (item, trigger) :: rest, s, t, fired, fired', each, ran => by
    simp only [List.foldlM_cons] at ran
    obtain ⟨⟨u, more⟩, stepped, ran⟩ := Laws.ok_bind ran
    simp only [chainStep] at stepped
    obtain ⟨⟨u', fires⟩, evaluated, stepped⟩ := Laws.ok_bind stepped
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at stepped
    obtain ⟨rfl, -⟩ := stepped
    have head := each (item, trigger) (List.mem_cons_self ..)
    obtain ⟨kept, keeps, own⟩ := evaluateItem_done edge head.1 head.2 evaluated
    have tail := chain_done edge rest u' t _ fired' (fun p inside => by
      refine ⟨?_, (each p (List.mem_cons_of_mem _ inside)).2⟩
      rw [kept.shape]; exact (each p (List.mem_cons_of_mem _ inside)).1) ran
    refine ⟨kept.trans tail.1, fun k done => tail.2.1 k (keeps k done), fun p inside => ?_⟩
    rcases List.mem_cons.mp inside with rfl | later
    · exact tail.2.1 _ own
    · exact tail.2.2 p later

/-- One write's offer, as `offerBeside` folds it. -/
def writeStep (skip : OpenItem → Bool) (ctx : Ctx) : State × List OpenItem → WriteEvent → Except Failure (State × List OpenItem) :=
  fun (state, earlier) write => do
    let offered := (writeCandidates ctx state write).filter fun offer => !skip offer.1
    let ordered := offered.mergeSort fun (left, _) (right, _) =>
      depth state left < depth state right || (depth state left == depth state right && ctx.positionLe left.position right.position)
    let (state, fired) ← ordered.foldlM (chainStep ctx) (state, [])
    let (firings, dropped) ← resolveContests ctx state earlier fired
    pure (fireAll (some write) firings (state.recordDropped dropped), earlier ++ firings)

theorem offerBeside_fold (skip : OpenItem → Bool) (ctx : Ctx) (writes : List WriteEvent) (s : State) :
    offerBeside skip ctx writes s = writes.foldlM (writeStep skip ctx) (s, []) := by
  unfold offerBeside writeStep chainStep
  rfl

theorem offer_some {ctx : Ctx} {s : State} {write : WriteEvent} {item : OpenItem} {p : OpenItem × ConditionTrigger}
    (found : offer ctx s write item = some p) : p.1 = item ∧ itemCondition? ctx item = some p.2 := by
  unfold offer at found
  cases condition : itemCondition? ctx item with
  | none => rw [condition] at found; cases found
  | some trigger =>
    rw [condition] at found
    simp only [Option.bind_some] at found
    split at found
    · cases found; exact ⟨rfl, rfl⟩
    · cases found

theorem offer_of {ctx : Ctx} {s : State} {write : WriteEvent} {item : OpenItem} {trigger : ConditionTrigger}
    (condition : itemCondition? ctx item = some trigger) (passed : passes trigger write = true)
    (inside : s.inSubtree write.scope (homeScope s item) = true) : offer ctx s write item = some (item, trigger) := by
  unfold offer
  simp [condition, passed, inside]

theorem fireAll_eq (w : Option WriteEvent) (items : List OpenItem) (s : State) :
    fireAll w items s = { s with batchSignals := s.batchSignals ++ items.map fun item => Signal.fire item.id (.condition w) } := by
  unfold fireAll
  induction items generalizing s with
  | nil => simp
  | cons item rest ih => rw [List.foldl_cons, ih]; simp [State.signal]

/-- **One write's offer records every item it reaches and keeps every record**, from a well-formed state. -/
theorem writeStep_done {program : Program} {ctx : Ctx} (edge : ctx.program.options.conditionalRetrigger = .edge)
    {skip : OpenItem → Bool} {sw t : State} {earlier later : List OpenItem} {write : WriteEvent} (formed : WellFormed program sw)
    (ran : writeStep skip ctx (sw, earlier) write = .ok (t, later)) :
    Kept sw t ∧ (∀ k, Done ctx sw k → Done ctx t k) ∧ ∀ k item trigger, sw.openItems[k]? = some item →
      itemCondition? ctx item = some trigger → skip item = false → passes trigger write = true →
        sw.inSubtree write.scope (homeScope sw item) = true → Done ctx t k := by
  unfold writeStep at ran
  obtain ⟨⟨u, fired⟩, chained, ran⟩ := Laws.ok_bind ran
  obtain ⟨⟨firings, dropped⟩, -, ran⟩ := Laws.ok_bind ran
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
  obtain ⟨rfl, -⟩ := ran
  have candidates : ∀ p, p ∈ writeCandidates ctx sw write ↔ ∃ a ∈ itemList sw.openItems, offer ctx sw write a = some p := by
    intro p; rw [Laws.Subscriptions.offered_eq ctx formed]; exact List.mem_filterMap
  have chain := chain_done edge _ sw u [] fired (fun p inside => by
    have candidate := (List.mem_filter.mp (List.mem_mergeSort.mp inside)).1
    obtain ⟨a, listed, offered⟩ := (candidates p).mp candidate
    obtain ⟨same, condition⟩ := offer_some offered
    obtain ⟨k, found⟩ := Laws.State.mem_itemList.mp listed
    have keyed := formed.distinct.items k a found
    subst keyed
    rw [same, found]
    exact ⟨rfl, condition⟩) chained
  have last : Kept u (fireAll (some write) firings (u.recordDropped dropped)) := by
    rw [fireAll_eq]; exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl, rfl, rfl⟩
  refine ⟨chain.1.trans last, fun k done => (chain.2.1 k done).base last.base (by rw [fireAll_eq]; rfl), ?_⟩
  intro k item trigger found condition unskipped passed inside
  have keyed := formed.distinct.items k item found
  subst keyed
  have member : (item, trigger) ∈ (writeCandidates ctx sw write).filter fun offer => !skip offer.1 :=
    List.mem_filter.mpr ⟨(candidates _).mpr ⟨item, Laws.State.mem_itemList.mpr ⟨_, found⟩, offer_of condition passed inside⟩,
      by simp [unskipped]⟩
  exact (chain.2.2 _ (List.mem_mergeSort.mpr member)).base last.base (by rw [fireAll_eq]; rfl)

/-- **The offer of a list of writes records every item one of them reaches**, from a well-formed state, every state
the fold passes being well-formed by `Laws.Subscriptions.offerBeside_keeps`. -/
theorem fold_done {program : Program} {ctx : Ctx} (edge : ctx.program.options.conditionalRetrigger = .edge)
    (ops : Laws.Subscriptions.SubscriptionsOps program (WellFormed program)) {skip : OpenItem → Bool}
    (skipShape : ∀ a b, Shape a = Shape b → skip a = skip b)
    (unfiltered : ∀ item trigger write, itemCondition? ctx item = some trigger → passes trigger write = true)
    {s0 : State} (formed0 : WellFormed program s0) :
    ∀ (ws pre : List WriteEvent) (sw t : State) (earlier later : List OpenItem), offerBeside skip ctx pre s0 = .ok (sw, earlier) →
      ws.foldlM (writeStep skip ctx) (sw, earlier) = .ok (t, later) →
      Kept sw t ∧ (∀ k, Done ctx sw k → Done ctx t k) ∧ ∀ w ∈ ws, ∀ k item trigger, sw.openItems[k]? = some item →
        itemCondition? ctx item = some trigger → skip item = false → sw.inSubtree w.scope (homeScope sw item) = true → Done ctx t k
  | [], _, sw, t, earlier, later, _, ran => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, -⟩ := ran
    exact ⟨.refl _, fun _ done => done, fun _ inside => by cases inside⟩
  | w :: ws, pre, sw, t, earlier, later, reached, ran => by
    simp only [List.foldlM_cons] at ran
    obtain ⟨⟨sw', earlier'⟩, stepped, ran⟩ := Laws.ok_bind ran
    have formed : WellFormed program sw := Laws.Subscriptions.offerBeside_keeps ops formed0 reached
    have reached' : offerBeside skip ctx (pre ++ [w]) s0 = .ok (sw', earlier') := by
      rw [offerBeside_fold, List.foldlM_append, ← offerBeside_fold, reached]
      simp only [bind, Except.bind, List.foldlM_cons, List.foldlM_nil, stepped]; rfl
    obtain ⟨kept, keeps, covers⟩ := writeStep_done edge formed stepped
    obtain ⟨kept', keeps', covers'⟩ := fold_done edge ops skipShape unfiltered formed0 ws (pre ++ [w]) sw' t earlier' later reached' ran
    refine ⟨kept.trans kept', fun k done => keeps' k (keeps k done), fun w' inside k item trigger found condition unskipped within => ?_⟩
    rcases List.mem_cons.mp inside with rfl | later
    · exact keeps' k (covers k item trigger found condition unskipped (unfiltered _ _ _ condition) within)
    · have shape := kept.shape k
      rw [found] at shape
      obtain ⟨current, found', same⟩ := found_of_shape shape
      refine covers' w' later k current trigger found' (by rw [itemCondition_shape same]; exact condition)
        (by rw [skipShape _ _ same]; exact unskipped) ?_
      rw [homeScope_shape same, homeScope_base kept.base, inSubtree_base kept.base]; exact within

/-- What an item needs at the offer's start to hold its edge record after it: a record already, or a write of the
offered list that reaches it and an offer that does not skip it. -/
def Covered (ctx : Ctx) (skip : OpenItem → Bool) (writes : List WriteEvent) (s : State) (item : OpenItem) : Prop :=
  Recorded ctx s item ∨ (skip item = false ∧ ∃ w ∈ writes, s.inSubtree w.scope (homeScope s item) = true)

/-- **The closing law: an offer that reaches every stale item leaves `EdgeRecorded`**, and keeps what records read, the
items' shapes and the micro-step's writes. -/
theorem offerBeside_closes {program : Program} {ctx : Ctx} (edge : ctx.program.options.conditionalRetrigger = .edge)
    (ops : Laws.Subscriptions.SubscriptionsOps program (WellFormed program)) {skip : OpenItem → Bool}
    (skipShape : ∀ a b, Shape a = Shape b → skip a = skip b)
    (unfiltered : ∀ item trigger write, itemCondition? ctx item = some trigger → passes trigger write = true)
    {writes : List WriteEvent} {s t : State} {fired : List OpenItem} (formed : WellFormed program s)
    (covered : ∀ (k : ItemKey) item, s.openItems[k]? = some item → Covered ctx skip writes s item)
    (ran : offerBeside skip ctx writes s = .ok (t, fired)) : Kept s t ∧ EdgeRecorded ctx t := by
  rw [offerBeside_fold] at ran
  obtain ⟨kept, keeps, covers⟩ := fold_done edge ops skipShape unfiltered formed writes [] s t [] fired rfl ran
  refine ⟨kept, fun k item found => ?_⟩
  have shape := kept.shape k
  rw [found] at shape
  obtain ⟨before, found0, same⟩ := found_of_shape shape.symm
  have pick : ∀ {it}, Done ctx t k → t.openItems[k]? = some it → Recorded ctx t it := by
    intro it done at_
    obtain ⟨it', at', recorded⟩ := done
    rw [at_] at at'; cases at'; exact recorded
  rcases covered k before found0 with recorded | ⟨unskipped, w, inside, within⟩
  · exact pick (keeps k ⟨before, found0, recorded⟩) found
  · cases condition : itemCondition? ctx before with
    | none => exact pick (Done.untriggered found (by rw [itemCondition_shape same.symm]; exact condition)) found
    | some trigger => exact pick (covers w inside k before trigger found0 condition unskipped within) found

/-! ## The arrival unit keeps `EdgeRecorded` -/

/-- **The mid-unit form**: a well-formed state each of whose items holds its edge record or is reached by a write of the
micro-step that no stage offered yet. -/
def Pending (ctx : Ctx) (program : Program) (s : State) : Prop :=
  WellFormed program s ∧ ∀ (k : ItemKey) item, s.openItems[k]? = some item →
    Covered ctx (fun _ => false) (s.writes.drop s.draft.offered) s item

/-- A stage that keeps the mid-unit form: the premise each stage the unit runs but does not own supplies. -/
def KeepsPending (ctx : Ctx) (program : Program) (f : State → Outcome) : Prop :=
  ∀ s t, Pending ctx program s → f s = .ok t → Pending ctx program t

theorem Covered.base {ctx : Ctx} {skip : OpenItem → Bool} {writes : List WriteEvent} {s t : State} {item : OpenItem}
    (base : Base s t) (covered : Covered ctx skip writes s item) : Covered ctx skip writes t item := by
  rcases covered with recorded | ⟨unskipped, w, inside, within⟩
  · exact .inl (recorded.base base)
  · exact .inr ⟨unskipped, w, inside, by rw [homeScope_base base, inSubtree_base base]; exact within⟩

/-- A state edit that keeps what records read, the items, the writes and how many are offered keeps the mid-unit form. -/
theorem Pending.frame {ctx : Ctx} {program : Program} {s t : State} (pending : Pending ctx program s) (formed : WellFormed program t)
    (base : Base s t) (items : t.openItems = s.openItems) (writes : t.writes = s.writes) (offered : t.draft.offered = s.draft.offered) :
    Pending ctx program t :=
  ⟨formed, fun k item found => by
    rw [items] at found
    have := pending.2 k item found
    rw [writes, offered]
    exact this.base base⟩

theorem EdgeRecorded.pending {ctx : Ctx} {program : Program} {s : State} (formed : WellFormed program s)
    (recorded : EdgeRecorded ctx s) : Pending ctx program s :=
  ⟨formed, fun k item found => .inl (recorded k item found)⟩

theorem EdgeRecorded.frame {ctx : Ctx} {s t : State} (recorded : EdgeRecorded ctx s) (base : Base s t)
    (items : t.openItems = s.openItems) : EdgeRecorded ctx t := fun k item found =>
  (recorded k item (items ▸ found)).base base

theorem skipNothing (a b : OpenItem) (_ : Shape a = Shape b) : (fun _ => false : OpenItem → Bool) a = (fun _ => false : OpenItem → Bool) b := rfl

/-- **The take stage keeps the mid-unit form, and where its listeners ran leaves every record held**, for the
registered offer of their writes (`Feature.Subscriptions.evaluateTaken`). -/
theorem takeFlow_keeps {program : Program} {hooks : Hooks} {ctx : Ctx} (edge : ctx.program.options.conditionalRetrigger = .edge)
    (ops : Laws.Subscriptions.SubscriptionsOps program (WellFormed program))
    (unfiltered : ∀ item trigger write, itemCondition? ctx item = some trigger → passes trigger write = true)
    (evaluated : hooks.evaluateTaken = Feature.Subscriptions.evaluateTaken)
    (marked : ∀ s n, WellFormed program s → WellFormed program { s with draft := { s.draft with offered := n } })
    {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource}
    (take : ∀ s t listened, Pending ctx program s → hooks.take ctx flow scope source s = .ok (t, listened) → Pending ctx program t)
    {s t : State} {goes : Bool} (pending : Pending ctx program s) (ran : takeFlow hooks ctx flow scope source s = .ok (t, goes)) :
    Pending ctx program t := by
  unfold takeFlow at ran
  obtain ⟨_, -, ran⟩ := Laws.ok_bind ran
  obtain ⟨⟨heard, listened⟩, took, ran⟩ := Laws.ok_bind ran
  have heardPending := take _ _ _ pending took
  dsimp only at ran
  split at ran
  · cases ran; exact heardPending
  · split at ran
    · cases ran; exact heardPending
    · obtain ⟨⟨after, interrupted⟩, offered, ran⟩ := Laws.ok_bind ran
      cases ran
      rw [evaluated] at offered
      unfold Feature.Subscriptions.evaluateTaken at offered
      obtain ⟨⟨u, wrote⟩, folded, offered⟩ := Laws.ok_bind offered
      cases offered
      obtain ⟨kept, recorded⟩ := offerBeside_closes edge ops skipNothing unfiltered heardPending.1
        (fun k item found => heardPending.2 k item found) folded
      have formed := Laws.Subscriptions.offerBeside_keeps ops heardPending.1 folded
      rename_i notRaised notSilent
      have ran' : listened = .ran := by cases listened <;> simp_all
      subst ran'
      simp only [markOffered]
      exact (EdgeRecorded.pending (marked _ _ formed) (recorded.frame ⟨rfl, rfl, rfl, rfl⟩ rfl))

/-- `Hooks.written` of the registered offer, from the journalled state, closes every record the pending writes reach. -/
theorem written_closes {program : Program} {ctx : Ctx} (edge : ctx.program.options.conditionalRetrigger = .edge)
    (ops : Laws.Subscriptions.SubscriptionsOps program (WellFormed program))
    (unfiltered : ∀ item trigger write, itemCondition? ctx item = some trigger → passes trigger write = true)
    {writes : List WriteEvent} {s t : State} (formed : WellFormed program s)
    (covered : ∀ (k : ItemKey) item, s.openItems[k]? = some item → Covered ctx (fun _ => false) writes s item)
    (ran : Feature.Subscriptions.offerWrites ctx writes s = .ok t) : EdgeRecorded ctx t := by
  unfold Feature.Subscriptions.offerWrites at ran
  obtain ⟨⟨u, fired⟩, folded, ran⟩ := Laws.ok_bind ran
  cases ran
  exact (offerBeside_closes edge ops skipNothing unfiltered formed covered folded).2

theorem queueReleases_frame (ctx : Ctx) (writes : List WriteEvent) (s : State) :
    Base s (queueReleases ctx writes s) ∧ (queueReleases ctx writes s).openItems = s.openItems := by
  unfold queueReleases
  generalize releases ctx writes s = found
  induction found generalizing s with
  | nil => exact ⟨.refl s, rfl⟩
  | cons o rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨base, items⟩ := ih (s.signal (.release o.id))
    exact ⟨(⟨rfl, rfl, rfl, rfl⟩ : Base s (s.signal (.release o.id))).trans base, items⟩

/-- **`conclude` turns the mid-unit form into `EdgeRecorded`**, given that the cancelled occurrences' end listeners and the
process end keep the mid-unit form and the journal keeps the state well-formed. -/
theorem conclude_records {program : Program} {hooks : Hooks} {ctx : Ctx} (edge : ctx.program.options.conditionalRetrigger = .edge)
    (ops : Laws.Subscriptions.SubscriptionsOps program (WellFormed program))
    (unfiltered : ∀ item trigger write, itemCondition? ctx item = some trigger → passes trigger write = true)
    (written : hooks.written = Feature.Subscriptions.offerWrites)
    {unit : UnitKey} {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId}
    (journalled : ∀ s, WellFormed program s → WellFormed program (journalDraft unit cause element owner s))
    (cancelled : ∀ o, KeepsPending ctx program (hooks.cancelled ctx o)) (ended : KeepsPending ctx program (processEnd hooks ctx))
    {s t : State} (pending : Pending ctx program s) (ran : conclude hooks ctx unit cause element owner s = .ok t) :
    EdgeRecorded ctx t := by
  unfold conclude at ran
  obtain ⟨s1, told, ran⟩ := Laws.ok_bind ran
  have pending1 : Pending ctx program s1 :=
    Laws.foldlM_holds (holds := Pending ctx program) _ (fun b o after _ holds stepped => cancelled o b after holds stepped) _ _ pending told
  obtain ⟨s2, endRan, ran⟩ := Laws.ok_bind ran
  have pending2 := ended _ _ pending1 endRan
  obtain ⟨s3, offered, ran⟩ := Laws.ok_bind ran
  rw [written] at offered
  have journalBase : Base s2 (journalDraft unit cause element owner s2) := ⟨rfl, rfl, rfl, rfl⟩
  have recorded := written_closes edge ops unfiltered (journalled _ pending2.1)
    (fun k item found => (pending2.2 k item found).base journalBase) offered
  obtain ⟨releasedBase, releasedItems⟩ := queueReleases_frame ctx s2.writes s3
  have released := recorded.frame releasedBase releasedItems
  obtain ⟨groups, -, ran⟩ := Laws.ok_bind ran
  split at ran
  · cases ran
  · split at ran
    · cases ran
    · cases ran
      exact released.frame ⟨rfl, rfl, rfl, rfl⟩ rfl

/-- What an arrival that goes on does at the flow's target: stand its `asyncBefore` job, or begin it. -/
def arriveTarget (hooks : Hooks) (ctx : Ctx) (flow : FlowId) (scope : ScopeOccurrenceId) (element : ElementId) (state : State) :
    Outcome :=
  if (ctx.program.element? element).any (·.jobBefore) then do
    requireScope state scope
    hooks.standBefore ctx element (some flow) scope state
  else begin hooks ctx { element, scope, incoming := some flow } state

theorem mapError_ok {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {a : α} (ran : x.mapError f = .ok a) : x = .ok a := by
  cases x with
  | error e => cases ran
  | ok b => cases ran; rfl

/-- **The arrival unit keeps `EdgeRecorded`.** From a well-formed state whose every item holds its edge record, the unit
of a flow token leaves every item holding its edge record, given the premises each stage it does not own supplies in
its owner's vocabulary: the take listeners, the target's begin or job, the absorbed completion, the cancelled
occurrences' end listeners and the process end keep the mid-unit form (`Pending`); the plain edits keep `WellFormed`. -/
theorem arrivalUnit_keeps {program : Program} {hooks : Hooks} {ctx : Ctx} (edge : ctx.program.options.conditionalRetrigger = .edge)
    (ops : Laws.Subscriptions.SubscriptionsOps program (WellFormed program))
    (unfiltered : ∀ item trigger write, itemCondition? ctx item = some trigger → passes trigger write = true)
    (written : hooks.written = Feature.Subscriptions.offerWrites)
    (evaluated : hooks.evaluateTaken = Feature.Subscriptions.evaluateTaken)
    {unit : UnitKey} {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {element : ElementId}
    (target : ctx.program.target? flow = some element)
    (taken : ∀ s, WellFormed program s → WellFormed program (s.takeToken unit))
    (opened : ∀ s, WellFormed program s → WellFormed program { s with issuing := unit, issueNext := 0 })
    (marked : ∀ s n, WellFormed program s → WellFormed program { s with draft := { s.draft with offered := n } })
    (journalled : ∀ s, WellFormed program s →
      WellFormed program (journalDraft unit (.arrive flow) (ctx.program.target? flow) scope s))
    (take : ∀ s t listened, Pending ctx program s → hooks.take ctx flow scope source s = .ok (t, listened) → Pending ctx program t)
    (ofTarget : KeepsPending ctx program (arriveTarget hooks ctx flow scope element))
    (ofAbsorb : ∀ before, KeepsPending ctx program (absorb hooks ctx before))
    (cancelled : ∀ o, KeepsPending ctx program (hooks.cancelled ctx o)) (ended : KeepsPending ctx program (processEnd hooks ctx))
    {s t : State} (formed : WellFormed program s) (recorded : EdgeRecorded ctx s)
    (ran : Kernel.Proofs.Concurrency.Equal.tokenUnit hooks ctx unit (.flow flow scope source) s = .ok t) : EdgeRecorded ctx t := by
  unfold Kernel.Proofs.Concurrency.Equal.tokenUnit moveToken at ran
  dsimp only at ran
  cases moved : microStep hooks ctx unit (.arrive flow) (ctx.program.target? flow) scope (arrive hooks ctx flow scope source)
    (s.takeToken unit) with
  | error e => rw [moved] at ran; cases ran
  | ok m =>
    rw [moved] at ran
    simp only [Except.map, Except.ok.injEq] at ran
    subst ran
    refine EdgeRecorded.frame (s := m) ?_ ⟨rfl, rfl, rfl, rfl⟩ rfl
    have start : Pending ctx program (s.takeToken unit) :=
      EdgeRecorded.pending (taken s formed) (recorded.frame ⟨rfl, rfl, rfl, rfl⟩ rfl)
    unfold microStep at moved
    have inner := mapError_ok moved
    split at inner
    · cases inner
    · dsimp only at inner
      have issuing : Pending ctx program { s.takeToken unit with issuing := unit, issueNext := 0 } :=
        start.frame (opened _ start.1) ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl
      obtain ⟨next, body, inner⟩ := Laws.ok_bind inner
      have body := Laws.Step.deferred_ok body
      have afterBody : Pending ctx program next := by
        unfold arrive at body
        rw [target] at body
        dsimp only at body
        obtain ⟨⟨heard, goes⟩, took, body⟩ := Laws.ok_bind body
        have heardPending := takeFlow_keeps edge ops unfiltered evaluated marked take issuing took
        dsimp only at body
        split at body
        · cases body; exact heardPending
        · exact ofTarget _ _ heardPending (by unfold arriveTarget; exact body)
      obtain ⟨absorbed, absorbRan, inner⟩ := Laws.ok_bind inner
      have absorbRan := Laws.Step.deferred_ok absorbRan
      have afterAbsorb := ofAbsorb _ _ _ afterBody absorbRan
      exact conclude_records edge ops unfiltered written journalled cancelled ended afterAbsorb (Laws.Step.deferred_ok inner)

/-- **The registered take keeps the mid-unit form on a flow with no take listener**, which admission makes every flow
(`Admission/Listeners.lean` `siteRefusal`): it changes nothing. -/
theorem take_keeps {program : Program} {ctx : Ctx} {listeners : Feature.Listeners.ListenersHooks} {flow : FlowId} {scope : ScopeOccurrenceId}
    {source : Option FlowSource} (silent : ∀ taken, ctx.program.flow? flow = some taken → taken.listeners = []) :
    ∀ s t listened, Pending ctx program s → Feature.Listeners.take listeners ctx flow scope source s = .ok (t, listened) →
      Pending ctx program t := by
  intro s t listened pending ran
  unfold Feature.Listeners.take at ran
  split at ran
  · cases ran; exact pending
  · rename_i taken found
    rw [silent taken found] at ran
    simp only [List.isEmpty_nil, ite_true] at ran
    cases ran; exact pending

/-- **The registered arrival unit keeps `EdgeRecorded`**: `arrivalUnit_keeps` for `Registry.hooks`, its take and both
offers filled, on a flow with no take listener. -/
theorem arrivalUnit_registered {program : Program} {ctx : Ctx} (edge : ctx.program.options.conditionalRetrigger = .edge)
    (ops : Laws.Subscriptions.SubscriptionsOps program (WellFormed program))
    (unfiltered : ∀ item trigger write, itemCondition? ctx item = some trigger → passes trigger write = true)
    {unit : UnitKey} {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {element : ElementId}
    (target : ctx.program.target? flow = some element)
    (silent : ∀ taken, ctx.program.flow? flow = some taken → taken.listeners = [])
    (taken : ∀ s, WellFormed program s → WellFormed program (s.takeToken unit))
    (opened : ∀ s, WellFormed program s → WellFormed program { s with issuing := unit, issueNext := 0 })
    (marked : ∀ s n, WellFormed program s → WellFormed program { s with draft := { s.draft with offered := n } })
    (journalled : ∀ s, WellFormed program s →
      WellFormed program (journalDraft unit (.arrive flow) (ctx.program.target? flow) scope s))
    (ofTarget : KeepsPending ctx program (arriveTarget Registry.hooks ctx flow scope element))
    (ofAbsorb : ∀ before, KeepsPending ctx program (absorb Registry.hooks ctx before))
    (cancelled : ∀ o, KeepsPending ctx program (Registry.hooks.cancelled ctx o))
    (ended : KeepsPending ctx program (processEnd Registry.hooks ctx))
    {s t : State} (formed : WellFormed program s) (recorded : EdgeRecorded ctx s)
    (ran : Kernel.Proofs.Concurrency.Equal.tokenUnit Registry.hooks ctx unit (.flow flow scope source) s = .ok t) :
    EdgeRecorded ctx t :=
  arrivalUnit_keeps edge ops unfiltered Laws.Registry.hooks_written Laws.Registry.hooks_evaluateTaken target taken opened
    marked journalled (by rw [Laws.Registry.hooks_take]; exact take_keeps silent) ofTarget ofAbsorb cancelled ended formed
    recorded ran

/-! ## The Data-local fact: a write changes what an item sees only below its scope -/

theorem climbsTo_mono (s : State) (owner : ScopeOccurrenceId) :
    ∀ fuel more x, s.climbsTo owner fuel x = true → s.climbsTo owner (fuel + more) x = true := by
  intro fuel
  induction fuel with
  | zero => intro more x found; rw [Laws.State.climbsTo_zero] at found; cases found
  | succ fuel ih =>
    intro more x found
    rw [show fuel + 1 + more = (fuel + more) + 1 by omega, Laws.State.climbsTo_succ]
    rw [Laws.State.climbsTo_succ] at found
    split at found
    · simp only [*, ite_true]
    · rename_i other
      simp only [other, Bool.false_eq_true, ite_false]
      split at found
      · cases found
      · rename_i opened
        simp only [opened, Bool.false_eq_true, ite_false]
        split at found
        · rename_i parent _
          exact ih more parent found
        · cases found

/-- Outside `target`'s subtree every fuel's walk misses it. -/
theorem climbsTo_false {s : State} {target x : ScopeOccurrenceId} (outside : s.inSubtree target x = false) (fuel : Nat) :
    s.climbsTo target fuel x = false := by
  cases found : s.climbsTo target fuel x with
  | false => rfl
  | true =>
    have more := climbsTo_mono s target fuel (s.scopeMap.size + 1) x found
    rw [Nat.add_comm, Kernel.Proofs.Concurrency.Equal.climbsTo_enough] at more
    rw [more] at outside; cases outside

/-- **A logged write at `target` leaves what every scope occurrence outside `target`'s subtree sees**: the visible chain
from `x` climbs the same parents the subtree walk does and stops at the same called root, so it never reads `target`'s
frame. The fact the Data-owned stages need to keep `Pending`: an item the write may change lies in its subtree, which its
logged event covers. -/
theorem visible_setVariable_far {s : State} {program : Program} {target x : ScopeOccurrenceId} {name : String} {value : Value}
    (outside : s.inSubtree target x = false) :
    (s.setVariable target name value).visible program x = s.visible program x := by
  obtain ⟨go, start, zero, ended, step⟩ := Laws.State.visible_go s program
  obtain ⟨go', start', zero', ended', step'⟩ := Laws.State.visible_go (s.setVariable target name value) program
  have found : ∀ y, (s.setVariable target name value).scopeOf? y = s.scopeOf? y := fun _ => rfl
  have walk : ∀ fuel y, s.climbsTo target (fuel + 1) y = false → go' fuel (some y) = go fuel (some y) := by
    intro fuel
    induction fuel with
    | zero => intro y _; rw [zero, zero']
    | succ fuel ih =>
      intro y missed
      rw [step, step']
      rw [Laws.State.climbsTo_succ] at missed
      have other : (y == target) = false := by
        cases same : (y == target) with
        | false => rfl
        | true => simp only [same, ite_true] at missed; cases missed
      have own : (s.setVariable target name value).ownVariables y = s.ownVariables y := by
        simp only [State.ownVariables, State.setVariable]
        rw [Std.ExtTreeMap.getD_insert]
        have : compare target y ≠ .eq := by
          intro eq
          have := Std.LawfulEqCmp.eq_of_compare eq
          subst this
          simp at other
        simp only [this, ite_false]
      have calledSame : (s.setVariable target name value).calledRoot y = s.calledRoot y := rfl
      simp only [own, calledSame]
      have showsSame : (s.setVariable target name value).shows program y = s.shows program y := rfl
      simp only [showsSame]
      congr 1
      simp only [other, Bool.false_eq_true, ite_false] at missed
      split
      · rfl
      · rename_i opened
        simp only [opened, Bool.false_eq_true, ite_false] at missed
        rw [found y]
        cases link : (s.scopeOf? y).bind (·.parent) with
        | none => cases fuel with
          | zero => rw [zero, zero']
          | succ fuel => rw [ended, ended']
        | some parent =>
          rw [link] at missed
          exact ih parent missed
  rw [start, start']
  exact walk _ x (climbsTo_false outside _)

/-! ## Removal: clearing a scope occurrence leaves what an item outside it sees -/

/-- **A clearing leaves the variables every scope occurrence whose chain avoids the cleared interior sees** (the visible
half of Q3's removal point for `State.clearInside`, stated over its transition law `ClearsInside`): the chain from
`home` climbs the same parents, and every frame on it, the cleared scope occurrence's own included, keeps its bindings.
Which items have such a chain, and that the others are removed or kept with their own frames, is the rest of the point. -/
theorem clears_visible {before after : State} {scope : ScopeOccurrenceId} {keep : List OccurrenceId} {program : Program}
    (keyedBefore : ScopesKeyed before.scopeMap) (keyedAfter : ScopesKeyed after.scopeMap)
    (clears : ClearsInside before after scope keep) {home : ScopeOccurrenceId}
    (outside : ∀ y, Within before home y → ¬ StrictlyWithin before y scope) :
    after.visible program home = before.visible program home := by
  have found : ∀ y, Within before home y → after.scopeOf? y = before.scopeOf? y := by
    intro y within
    cases hb : before.scopeOf? y with
    | some e =>
      obtain ⟨member, named⟩ := scopeOf?_some hb
      have kept : e ∈ after.scopes := by
        by_cases same : e.id = scope
        · exact clears.scopeStays e member same
        · exact clears.scopesOutside e member fun strict => outside y within (named ▸ strict)
      rw [← named]; exact find?_record keyedAfter kept
    | none =>
      cases ha : after.scopeOf? y with
      | none => rfl
      | some e =>
        obtain ⟨member, named⟩ := scopeOf?_some ha
        have := find?_record keyedBefore (clears.noNewScopes e member)
        rw [named, hb] at this; cases this
  have own : ∀ y, Within before home y → after.variables.getD y ∅ = before.variables.getD y ∅ := by
    intro y within
    simp only [Std.ExtTreeMap.getD_eq_getD_getElem?]
    cases hb : before.variables[y]? with
    | some entries =>
      by_cases same : y = scope
      · subst same; rw [clears.variablesOwn entries hb]
      · rw [clears.variablesOutside y entries hb fun inside => outside y within ⟨inside, same⟩]
    | none =>
      cases ha : after.variables[y]? with
      | none => rfl
      | some entries => rw [clears.noNewVariables y entries ha] at hb; cases hb
  obtain ⟨go, start, zero, ended, step⟩ := Laws.State.visible_go before program
  obtain ⟨go', start', zero', ended', step'⟩ := Laws.State.visible_go after program
  have walk : ∀ fuel y, Within before home y → go' fuel (some y) = go fuel (some y) := by
    intro fuel
    induction fuel with
    | zero => intro y _; rw [zero, zero']
    | succ fuel ih =>
      intro y within
      rw [step, step']
      have ownY : after.ownVariables y = before.ownVariables y := by
        simp only [State.ownVariables, own y within]
      have showsY : after.shows program y = before.shows program y := by
        funext name; simp only [State.shows, found y within]
      have calledY : after.calledRoot y = before.calledRoot y := by
        simp only [State.calledRoot, found y within]
      rw [ownY, showsY, calledY, found y within]
      congr 1
      split
      · rfl
      · cases link : (before.scopeOf? y).bind (·.parent) with
        | none => cases fuel with
          | zero => rw [zero, zero']
          | succ fuel => rw [ended, ended']
        | some parent => exact ih parent (within.trans (within_parent link))
  rw [start, start']
  exact walk _ home (.refl _)

/-! ## The begin's first evaluation -/

/-- One item of a begin's first evaluation, as `evaluateItems` folds it. -/
def itemsStep (ctx : Ctx) : State × List OpenItem → OpenItem → Except Failure (State × List OpenItem) :=
  fun (state, fired) item =>
    match itemCondition? ctx item with
    | none => pure (state, fired)
    | some trigger => do
      let (state, fires) ← evaluateItem ctx item trigger state
      pure (state, if fires then fired ++ [item] else fired)

theorem evaluateItems_fold (ctx : Ctx) (items : List OpenItem) (s : State) :
    evaluateItems ctx items s = items.foldlM (itemsStep ctx) (s, []) := by
  unfold evaluateItems itemsStep; rfl

/-- **A begin's first evaluation records every item it is given and keeps every record** (stage 4b on the path no
outer-dispatch firing interrupted): what restores `EdgeRecorded` for the items the begin armed, once they are among those
given (`State.attachedItems` of the host, `standingStarts` of the scope occurrence it opened). -/
theorem evaluateItems_done {ctx : Ctx} (edge : ctx.program.options.conditionalRetrigger = .edge) :
    ∀ (l : List OpenItem) (s t : State) (fired fired' : List OpenItem),
      (∀ item ∈ l, (s.openItems[item.id]?).map Shape = some (Shape item)) →
      l.foldlM (itemsStep ctx) (s, fired) = .ok (t, fired') →
      Kept s t ∧ (∀ k, Done ctx s k → Done ctx t k) ∧ ∀ item ∈ l, Done ctx t item.id
  | [], s, t, fired, fired', _, ran => by
    simp only [List.foldlM_nil, pure, Except.pure] at ran
    cases ran
    exact ⟨.refl s, fun _ done => done, fun _ inside => by cases inside⟩
  | item :: rest, s, t, fired, fired', each, ran => by
    simp only [List.foldlM_cons] at ran
    obtain ⟨⟨u, more⟩, stepped, ran⟩ := Laws.ok_bind ran
    have head := each item (List.mem_cons_self ..)
    have later : ∀ u, Kept s u → ∀ p ∈ rest, (u.openItems[p.id]?).map Shape = some (Shape p) := fun u kept p inside => by
      rw [kept.shape]; exact each p (List.mem_cons_of_mem _ inside)
    simp only [itemsStep] at stepped
    split at stepped
    · rename_i none_
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at stepped
      obtain ⟨rfl, -⟩ := stepped
      have tail := evaluateItems_done edge rest s t _ fired' (later s (.refl s)) ran
      refine ⟨tail.1, tail.2.1, fun p inside => ?_⟩
      rcases List.mem_cons.mp inside with rfl | other
      · obtain ⟨current, found, same⟩ := found_of_shape (by rw [tail.1.shape]; exact head)
        exact Done.untriggered found (by rw [itemCondition_shape same]; exact none_)
      · exact tail.2.2 p other
    · rename_i trigger condition
      obtain ⟨⟨u', fires⟩, evaluated, stepped⟩ := Laws.ok_bind stepped
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at stepped
      obtain ⟨rfl, -⟩ := stepped
      obtain ⟨kept, keeps, own⟩ := evaluateItem_done edge head condition evaluated
      have tail := evaluateItems_done edge rest u' t _ fired' (later u' kept) ran
      refine ⟨kept.trans tail.1, fun k done => tail.2.1 k (keeps k done), fun p inside => ?_⟩
      rcases List.mem_cons.mp inside with rfl | other
      · exact tail.2.1 _ own
      · exact tail.2.2 p other

end Edge

end K5bEdge
