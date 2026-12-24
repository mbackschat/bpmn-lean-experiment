module

public import Caught
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.Hooks
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Conditions

/-! Scratch (K5b Q3, second half): a unit evaluates the items it opened itself. Those it picks hang on fresh reservations of its own, so
all it reads beside its own cells is the place it works in and the names their conditions read, which the opening's account covers. -/

@[expose] public section

namespace K5bOwn

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bWaking K5bHung K5bHosted K5bQ3.Offer
open Kernel.Laws.State hiding ordered HangsOn
open Kernel.Laws.Hooks (Declared)
open Kernel.Feature.Subscriptions

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v : UnitKey} {W : OpenItem → Bool}

/-! ## The run -/

/-- The items of `items` with a condition, each with it. -/
def paired (ctx : Ctx) (items : List OpenItem) : List (OpenItem × ConditionTrigger) := items.filterMap fun item => (itemCondition? ctx item).map (item, ·)

theorem mem_paired {items : List OpenItem} {pair : OpenItem × ConditionTrigger} (inside : pair ∈ paired ctx items) :
    pair.1 ∈ items ∧ itemCondition? ctx pair.1 = some pair.2 := by
  obtain ⟨item, among, made⟩ := List.mem_filterMap.mp inside
  obtain ⟨trigger, condition, rfl⟩ := Option.map_eq_some_iff.mp made
  exact ⟨among, condition⟩

theorem items_chain : ∀ (items : List OpenItem) (u : State) (fired : List OpenItem),
    items.foldlM (m := Except Failure) (fun (state, fired) item =>
      match itemCondition? ctx item with
      | none => pure (state, fired)
      | some trigger => do
        let (state, fires) ← evaluateItem ctx item trigger state
        pure (state, if fires then fired ++ [item] else fired)) (u, fired) = chain ctx fired (paired ctx items) u
  | [], _, _ => rfl
  | item :: rest, u, fired => by
    rw [List.foldlM_cons]
    unfold paired
    cases condition : itemCondition? ctx item with
    | none =>
      rw [List.filterMap_cons_none (by rw [condition]; rfl)]
      exact items_chain rest u fired
    | some trigger =>
      rw [List.filterMap_cons_some (b := (item, trigger)) (by rw [condition]; rfl)]
      simp only [chain, andThen, bind, Except.bind]
      cases evaluateItem ctx item trigger u with
      | error => rfl
      | ok made => obtain ⟨w, fires⟩ := made; exact items_chain rest w _

theorem evaluateItems_chain (items : List OpenItem) (u : State) : evaluateItems ctx items u = chain ctx [] (paired ctx items) u := items_chain items u []

/-- What evaluating items `W` of its own reads and writes. -/
def ownCells (ctx : Ctx) (v : UnitKey) (W : OpenItem → Bool) (s : State) : Kernel.Proofs.Concurrency.Equal.Footprint :=
  ⟨fun c => Owns v c ∨ OfferReads ctx W False s c, OfferWrites W s⟩

theorem own_covers (c : Cell) (written : (ownCells ctx v W s).writes c) (keyed : ¬ c.Scan) : (ownCells ctx v W s).reads c :=
  .inr (offer_covers (scans := False) c written keyed)

theorem own_back (blind : Blind W) (onward : Onward s t) :
    (∀ c, (ownCells ctx v W t).reads c → (ownCells ctx v W s).reads c) ∧ ∀ c, (ownCells ctx v W t).writes c → (ownCells ctx v W s).writes c :=
  ⟨fun c => Or.imp id ((cells_back blind onward).1 c), (cells_back (ctx := ctx) (scans := False) blind onward).2⟩

/-- The items `sel` picks are evaluated in the order it gives them. -/
def evaluated (ctx : Ctx) (sel : State → List OpenItem) (u : State) : Except Failure (State × List OpenItem) := chain ctx [] (paired ctx (sel u)) u

theorem evaluated_over {F : Kernel.Proofs.Concurrency.Equal.Footprint} (covers : ∀ c, F.writes c → ¬ c.Scan → F.reads c) (reads : ∀ c, OfferReads ctx W False s c → F.reads c)
    (writes : ∀ c, OfferWrites W s c → F.writes c) (declared : Declared ctx) (blind : Blind W) {Holds : State → Prop} {sel : State → List OpenItem} (onward : Onward s t)
    (seen : ∀ t', Holds t' → (∀ c, F.reads c → c.Agree t t') → sel t' = sel t)
    (woken : ∀ item ∈ sel t, (itemCondition? ctx item).isSome = true → Woken W t item) : Runs Holds (evaluated ctx sel) F t := by
  have inner := chain_runs (W := W) (scans := False) (s := t) declared (paired ctx (sel t)) [] t
    (fun pair inside => ⟨woken _ (mem_paired inside).1 (by rw [(mem_paired inside).2]; rfl), (mem_paired inside).2⟩) (.refl t)
  refine Runs.widen (F := ⟨fun c => F.reads c ∨ (offerCells ctx W False t).reads c, (offerCells ctx W False t).writes⟩)
    ⟨LocalAt.select (sel := sel) (g := fun items => chain ctx [] (paired ctx items)) (inner.located.weaken fun _ _ => trivial) seen,
      FailsAt.select (sel := sel) (g := fun items => chain ctx [] (paired ctx items)) (inner.fails.weaken fun _ _ => trivial) seen⟩
    (fun c read => read.elim id fun read => reads c ((cells_back blind onward).1 c read)) (fun c written => writes c ((cells_back (ctx := ctx) (scans := False) blind onward).2 c written)) covers

theorem evaluated_runs (declared : Declared ctx) (blind : Blind W) {Holds : State → Prop} {sel : State → List OpenItem} (onward : Onward s t)
    (seen : ∀ t', Holds t' → (∀ c, Owns v c → c.Agree t t') → sel t' = sel t)
    (woken : ∀ item ∈ sel t, (itemCondition? ctx item).isSome = true → Woken W t item) : Runs Holds (evaluated ctx sel) (ownCells ctx v W s) t :=
  evaluated_over own_covers (fun _ => .inr) (fun _ => id) declared blind onward (fun t' held agree => seen t' held fun c own => agree c (.inl own)) woken

theorem evaluated_kept {sel : State → List OpenItem} (formed : WellFormed ctx.program s)
    (woken : ∀ item ∈ sel s, (itemCondition? ctx item).isSome = true → Woken W s item) {fired : List OpenItem} (ran : evaluated ctx sel s = .ok (t, fired)) :
    WellFormed ctx.program t ∧ Onward s t ∧ ∀ a ∈ fired, Woken W s a := by
  have each : ∀ pair ∈ paired ctx (sel s), Woken W s pair.1 := fun pair inside => woken _ (mem_paired inside).1 (by rw [(mem_paired inside).2]; rfl)
  unfold evaluated at ran
  have onward := chain_onward _ _ _ (fun pair inside => (each pair inside).1) (.refl s) ran
  rw [← chain_eq] at ran
  refine ⟨(K5bAccuracy.evaluations_formed _ s [] formed (fun pair inside conditional =>
    ⟨pair.1, mem_itemList.mpr ⟨_, (each pair inside).1⟩, rfl, conditional⟩) (by simp) ran).1, onward, fun x inside => ?_⟩
  rcases K5bAccuracy.evaluations_fired _ s [] ran x inside with none_ | ⟨trigger, among⟩
  · cases none_
  · exact each _ among

/-- What keeps to the evaluation's cells keeps to those of the unit's own evaluation. -/
theorem own_wide {α : Type} {Holds : State → Prop} {f : State → Except Failure (State × α)} (runs : Runs Holds f (offerCells ctx W False s) t) : Runs Holds f (ownCells ctx v W s) t :=
  runs.widen (fun _ => .inr) (fun _ => id) own_covers

/-- The items `sel` picks are evaluated, their contests resolved and the firings queued. -/
def settled (ctx : Ctx) (sel : State → List OpenItem) : State → Except Failure (State × List OpenItem) :=
  andThen (evaluated ctx sel) fun fired => andThen (contested ctx [] fired) fun r => finish none [] r

theorem settled_over {F : Kernel.Proofs.Concurrency.Equal.Footprint} (covers : ∀ c, F.writes c → ¬ c.Scan → F.reads c) (reads : ∀ c, OfferReads ctx W False s c → F.reads c)
    (writes : ∀ c, OfferWrites W s c → F.writes c) (declared : Declared ctx) (blind : Blind W) {Holds : State → Prop} (implies : ∀ u, Holds u → WellFormed ctx.program u)
    {sel : State → List OpenItem} (selected : ∀ u, Holds u → ∀ item ∈ sel u, (itemCondition? ctx item).isSome = true → Woken W u item)
    (onward : Onward s t) (at_ : Holds t) (seen : ∀ t', Holds t' → (∀ c, F.reads c → c.Agree t t') → sel t' = sel t) :
    Runs Holds (settled ctx sel) F t := by
  have wide : ∀ {α : Type} {Holds : State → Prop} {f : State → Except Failure (State × α)} {t : State}, Runs Holds f (offerCells ctx W False s) t → Runs Holds f F t :=
    fun runs => runs.widen reads writes covers
  refine Runs.next (Then := WellFormed ctx.program) covers (evaluated_over covers reads writes declared blind onward seen (selected t at_)) at_ (fun u fired ran => ?_)
    fun s' u fired at' _ ran => (evaluated_kept (implies _ at') (selected _ at') ran).1
  obtain ⟨formed, stepped, woken⟩ := evaluated_kept (implies t at_) (selected t at_) ran
  exact Runs.next (Then := fun _ => True) covers
    (wide (contested_runs (fun a inside => (List.mem_append.mp inside).elim (fun none_ => by cases none_) fun there => (woken a there).back blind onward) (onward.trans stepped) formed)) formed
    (fun w r _ => wide finish_runs) fun _ _ _ _ _ _ => trivial

theorem settled_runs (declared : Declared ctx) (blind : Blind W) {Holds : State → Prop} (implies : ∀ u, Holds u → WellFormed ctx.program u) {sel : State → List OpenItem}
    (selected : ∀ u, Holds u → ∀ item ∈ sel u, (itemCondition? ctx item).isSome = true → Woken W u item)
    (onward : Onward s t) (at_ : Holds t) (seen : ∀ t', Holds t' → (∀ c, Owns v c → c.Agree t t') → sel t' = sel t) :
    Runs Holds (settled ctx sel) (ownCells ctx v W s) t :=
  settled_over own_covers (fun _ => .inr) (fun _ => id) declared blind implies selected onward at_ fun t' held agree => seen t' held fun c own => agree c (.inl own)

theorem settled_kept (blind : Blind W) {sel : State → List OpenItem} (formed : WellFormed ctx.program t)
    (selected : ∀ item ∈ sel t, (itemCondition? ctx item).isSome = true → Woken W t item) (onward : Onward s t) {u : State} {firings : List OpenItem}
    (ran : settled ctx sel t = .ok (u, firings)) : Onward s u ∧ ∀ a ∈ firings, Known W s a := by
  unfold settled andThen at ran
  cases first : evaluated ctx sel t with
  | error => simp only [first] at ran; cases ran
  | ok made =>
    obtain ⟨w, fired⟩ := made
    obtain ⟨-, stepped, woken⟩ := evaluated_kept formed selected first
    simp only [first] at ran
    unfold contested at ran
    cases resolved : resolveContests ctx w [] fired with
    | error => simp only [resolved] at ran; cases ran
    | ok r =>
      obtain ⟨fires, dropped⟩ := r
      simp only [resolved] at ran
      refine ⟨(onward.trans stepped).trans (finish_onward ran), fun a inside => ?_⟩
      unfold finish at ran
      cases ran
      exact (K5bAccuracy.contests_from resolved a inside).elim (fun there => (woken a there).back blind onward) fun none_ => by cases none_

/-! ## What it reads, told -/

/-- `item` is one the unit opened as it began `owner` at `τ`: it hangs on a reservation of the unit's own, on `host` or on nothing else, and
its subscription is one that beginning `owner` opens. -/
structure Own (ctx : Ctx) (v : UnitKey) (owner : Element) (host : OccurrenceId) (τ : ScopeOccurrenceId) (s : State) (item : OpenItem) : Prop where
  keyed : Of v item.id.ordinal
  numbered : Of v item.id.occurrence.ordinal
  homed : Of v (homeOwner item).ordinal ∨ homeOwner item = host
  frames : ∀ x ∈ (s.owners.getD (homeOwner item) ∅).keys, ∃ (parent : ScopeOccurrenceId) (name : ElementId) (index : Nat), x = parent.child name (.fresh v index)
  scope : Within v τ item.scope
  home : Within v τ (homeScope s item)
  recorded : ∀ occurrence, s.occurrenceMap[item.id.occurrence]? = some occurrence → Within v τ occurrence.scope
  subscribed : ∃ subscription, Laws.Flow.Held ctx.program true owner subscription ∧ Kernel.subscription? ctx item.element = some subscription
  hangs : HangsOn ctx.program item owner.header.id

theorem within_read {names : ElementId → String → Prop} {program : Program} {effect : Effect} {place : Place} (places : effect.places place) (stands : place.scope ∈ s.scopeMap)
    {x y : ScopeOccurrenceId} (within : Within v place.scope x) (above : Above x y) : Read names program v s effect (.scope y) := by
  rcases within with rfl | ⟨name, index, rfl⟩
  · exact .placed places stands (.scope above)
  · exact (above_child above).elim (fun same => by subst same; exact .own (.scope ⟨_, rfl⟩)) fun above => .placed places stands (.scope above)

theorem conditional_unsignalled {kind : OpenKind} (waits : kind.view.conditional.isSome = true) : kind.view.signal = none := by
  cases kind with
  | timer | job => unfold OpenKind.view at waits ⊢; dsimp only at waits ⊢; split at waits <;> cases waits
  | conditional => rfl
  | _ => cases waits

theorem rekinded {program : Program} {item : OpenItem} {kind : OpenKind} {id : ElementId} (hangs : HangsOn program item id) : HangsOn program { item with kind } id := by
  cases hangs with
  | wait site => exact .wait (item := { item with kind }) site
  | boundary site => exact .boundary (item := { item with kind }) site
  | arm site => exact .arm (item := { item with kind }) site
  | start site found under => exact .start (item := { item with kind }) site found under
  | called site found parent at_ rooted process among calls => exact .called (item := { item with kind }) site found parent at_ rooted process among calls

/-- **Evaluating its own items is told** by any effect that covers opening subscriptions of the begun element. -/
theorem own_told {owner : Element} {host : OccurrenceId} {place : Place} {effect : Effect} (covers : Covers ctx owner place effect) (mine : Mine ctx.program v s effect host) (stands : place.scope ∈ s.scopeMap)
    (each : ∀ item, Woken W s item → Own ctx v owner host place.scope s item) : Told (conditionReads ctx) ctx.program v s effect (ownCells ctx v W s) where
  writes c written := by
    cases written with
    | running => exact .own .running
    | entry woken => exact .own (.item (each _ woken).keyed)
    | @scan item p kind woken conditional met =>
      have own := each _ woken
      refine .opened (item := { item with kind }) (.inl own.numbered) (fun detail waits => ?_) ⟨_, ?_, covers.opens _ rfl⟩ (fun name named scope => ?_) met
      · rw [show ({ item with kind } : OpenItem).kind = kind from rfl, conditional_unsignalled conditional] at waits; cases waits
      · exact rekinded own.hangs
      · obtain ⟨trigger, condition, holds⟩ := named
        obtain ⟨subscription, held, declared⟩ := own.subscribed
        unfold conditionOf? at condition
        rw [show ({ item with kind } : OpenItem).element = item.element from rfl, declared, Option.bind_some] at condition
        exact covers.reads _ ⟨subscription, held, .inr ⟨trigger, condition, holds⟩⟩
  reads c read := by
    rcases read with owned | read
    · exact .own owned
    cases read with
    | running => exact .own .running
    | clock => exact .clock
    | instanceId => exact .instanceId
    | scan no => exact no.elim
    | entry woken => exact .own (.item (each _ woken).keyed)
    | home woken home =>
      have own := each _ woken
      cases home with
      | owners => exact own.homed.elim (fun own => .own (.owners own)) fun same => by rw [same]; exact mine.read .owners
      | scope inside => obtain ⟨parent, name, index, rfl⟩ := own.frames _ inside; exact .own (.scope ⟨index, rfl⟩)
    | above woken above => exact within_read covers.places stands (each _ woken).home above
    | deep woken above => exact within_read covers.places stands (each _ woken).scope above
    | binding woken condition above held =>
      have own := each _ woken
      obtain ⟨subscription, holds, declared⟩ := own.subscribed
      unfold itemCondition? conditionOf? at condition
      rw [declared, Option.bind_some] at condition
      have reads := fun scope => covers.reads (scope, _) ⟨subscription, holds, .inr ⟨_, condition, held⟩⟩
      rcases own.home with same | ⟨name, index, same⟩ <;> rw [same] at above
      · exact .binding covers.places stands above (reads _)
      · exact (above_child above).elim (fun same => by subst same; exact .own (.binding _ ⟨_, rfl⟩)) fun above => .binding covers.places stands above (reads _)
    | record woken => exact .own (.record (each _ woken).numbered)
    | named woken found above => exact within_read covers.places stands ((each _ woken).recorded _ found) above

end K5bOwn

#print axioms K5bOwn.own_told
#print axioms K5bOwn.settled_runs
