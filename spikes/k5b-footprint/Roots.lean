module

public import Begins
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.State.Tree
import all Kernel.Hooks
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Conditions

/-! Scratch (K5b Q3, second half): `Hooks.evaluateRoot`, the first evaluation of a called instance's Event Sub-Process starts. Its Call's unit
opened them, the called start's evaluates them, alone in the called instance (`Equal.First`). -/

@[expose] public section

namespace K5bRoots

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bWaking K5bEvaluates K5bHung K5bOwn K5bBegins K5bQ3.Offer
open Kernel.Laws.State hiding ordered HangsOn
open Kernel.Laws.Flow (WorkUnit Walked)
open Kernel.Feature.Subscriptions
open K5bAccuracy (Wired)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v : UnitKey} {root : ScopeOccurrenceId}

/-- An item standing on an Event Sub-Process start of the called root. -/
def onRoot (root : ScopeOccurrenceId) (item : OpenItem) : Bool := item.scope == root && item.passive

theorem onRoot_blind (root : ScopeOccurrenceId) : Blind (onRoot root) := fun _ _ _ => rfl

/-- The called start as it evaluates its root: nothing stands on the root's starts but what stood as the unit began. -/
structure Rooted (ctx : Ctx) (root : ScopeOccurrenceId) (s u : State) : Prop where
  formed : WellFormed ctx.program u
  stood : ∀ (key : ItemKey) item, u.openItems[key]? = some item → onRoot root item = true → ∃ old, s.openItems[key]? = some old ∧ onRoot root old = true

/-- What it reads and writes: its evaluation's cells, the root's entry and the process bound there. -/
def rootCells (ctx : Ctx) (root : ScopeOccurrenceId) (s : State) : Kernel.Proofs.Concurrency.Equal.Footprint where
  reads c := (askedCells ctx (onRoot root) False [root] s).reads c ∨ c = .calls root
  writes := OfferWrites (onRoot root) s

theorem root_covers (c : Cell) (written : (rootCells ctx root s).writes c) (keyed : ¬ c.Scan) : (rootCells ctx root s).reads c :=
  .inl (asked_covers (scans := False) c written keyed)

/-- Two such states that agree on what stood there hold the same items there. -/
theorem stood_same {s' : State} (formed : WellFormed ctx.program s) (one : Rooted ctx root s s) (two : Rooted ctx root s s') (agree : ∀ c, (rootCells ctx root s).reads c → c.Agree s s') {q : OpenItem → Bool}
    (inside : ∀ item, q item = true → onRoot root item = true) : (itemList s'.openItems).filter q = (itemList s.openItems).filter q := by
  rw [← K5bQ3.Offer.itemList_filter, ← K5bQ3.Offer.itemList_filter]
  refine congrArg itemList (Std.ExtTreeMap.ext_getElem? fun key => ?_)
  rw [Std.ExtTreeMap.getElem?_filter, Std.ExtTreeMap.getElem?_filter]
  by_cases stands : ∃ old, s.openItems[key]? = some old ∧ onRoot root old = true
  · obtain ⟨old, found, on⟩ := stands
    have keyed := formed.distinct.items _ _ found
    have same : (Cell.item old.id).Agree s s' := agree _ (.inl (.inl (.entry ⟨by rw [keyed]; exact found, on⟩)))
    rw [show s'.openItems[key]? = s.openItems[key]? from keyed ▸ same]
  · have none_ : ∀ u : State, Rooted ctx root s u → ∀ item, u.openItems[key]? = some item → q item = false := fun u rooted item found => by
      cases asked : q item with
      | false => rfl
      | true => exact absurd (rooted.stood _ _ found (inside item asked)) stands
    have left := none_ s one
    have right := none_ s' two
    cases found : s.openItems[key]? <;> cases found' : s'.openItems[key]? <;> simp_all [Option.pfilter]

/-- The root's starts are picked alike. -/
theorem starts_same {s' : State} (one : Rooted ctx root s s) (two : Rooted ctx root s s') (agree : ∀ c, (rootCells ctx root s).reads c → c.Agree s s') :
    standingStarts ctx s' root = standingStarts ctx s root := by
  have scope : (Cell.scope root).Agree s s' := agree _ (.inl (.inr ⟨root, List.mem_singleton.mpr rfl, rfl⟩))
  have bound : (Cell.calls root).Agree s s' := agree _ (.inr rfl)
  have level : s'.childrenOf ctx.program root = s.childrenOf ctx.program root := by
    unfold State.childrenOf State.scopeOf?
    rw [show s'.scopeMap[root]? = s.scopeMap[root]? from scope, show s'.slots.instances[root]? = s.slots.instances[root]? from bound]
  unfold standingStarts
  rw [level]
  refine congrArg (List.filterMap · _) (funext fun child => ?_)
  simp only [bind]
  refine congrArg (Option.bind child.scope?) (funext fun typed => ?_)
  refine congrArg (Option.bind (ctx.eventStart typed.2)) (funext fun _ => congrArg (Option.bind (startEvent? ctx typed.1.id)) (funext fun start => ?_))
  rw [Laws.State.itemsIn_eq one.formed.elements, Laws.State.itemsIn_eq two.formed.elements, find?_filtered, find?_filtered]
  exact congrArg List.head? (stood_same (q := fun item => item.byElement == some start.value && onRoot root item) one.formed one two agree fun item asked => (Bool.and_eq_true_iff.mp asked).2)

/-- What it picks stands on the root. -/
theorem starts_woken {u : State} (rooted : Rooted ctx root s u) : ∀ item ∈ standingStarts ctx u root, (itemCondition? ctx item).isSome = true → Woken (onRoot root) u item := by
  intro item inside _
  unfold standingStarts at inside
  obtain ⟨child, -, made⟩ := List.mem_filterMap.mp inside
  obtain ⟨⟨header, payload⟩, -, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨-, -, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨start, -, made⟩ := Option.bind_eq_some_iff.mp made
  rw [Laws.State.itemsIn_eq rooted.formed.elements] at made
  obtain ⟨listed, -⟩ := List.mem_filter.mp (List.mem_of_find?_eq_some made)
  obtain ⟨key, found⟩ := mem_itemList.mp listed
  exact ⟨by rw [rooted.formed.distinct.items _ _ found]; exact found, List.find?_some made⟩

/-- `evaluateRoot` in its two parts: under `ConditionalRetrigger.edge` no called start's firing repeats. -/
theorem root_parts (edge : ctx.program.options.conditionalRetrigger = .edge) (u : State) : Registry.hooks.evaluateRoot ctx root u =
    andThen (settled ctx (standingStarts ctx · root)) (fun firings w => .ok (w, takes ctx (fun _ => false) [root] w firings)) u := by
  rw [Laws.Registry.hooks_evaluateRoot]
  unfold evaluateRoot andThen K5bOwn.settled andThen contested finish evaluated calledStartWrites
  simp only [bind, Except.bind, pure, Except.pure, edge]
  rw [evaluateItems_chain]
  cases chain ctx [] _ u with
  | error => rfl
  | ok fired =>
    dsimp only
    cases resolveContests ctx fired.1 [] fired.2 with
    | error => rfl
    | ok => simp [takes]

theorem evaluateRoot_runs (wired : Wired ctx) (at_ : Rooted ctx root s s) : Runs (Rooted ctx root s) (Registry.hooks.evaluateRoot ctx root) (rootCells ctx root s) s := by
  rw [funext (root_parts (ctx := ctx) (root := root) wired.edge)]
  have offers : ∀ c, OfferReads ctx (onRoot root) False s c → (rootCells ctx root s).reads c := fun _ read => .inl (.inl read)
  refine Runs.next (Then := fun _ => True) root_covers
    (settled_over (W := onRoot root) (s := s) root_covers offers (fun _ => id) wired.declared (onRoot_blind root) (fun _ held => held.formed) (fun _ held => starts_woken held) (.refl s) at_
      fun t' held agree => starts_same at_ held agree) at_ (fun u firings ran => ?_) fun _ _ _ _ _ _ => trivial
  obtain ⟨onward, known⟩ := settled_kept (onRoot_blind root) at_.formed (starts_woken at_) (.refl s) ran
  exact runs_answer root_covers fun t' _ agree => takes_seen (scans := False) onward known fun c read => agree c (.inl read)

/-! ## What it does, told -/

/-- What stands on the called root's starts as the called start begins: its Call opened each on a subscription its entry holds, and the law
names no use of it, since it hangs on every Call that may have entered the process (`HangsOn.called`). -/
structure Called (ctx : Ctx) (call : Element) (root : ScopeOccurrenceId) (s : State) : Prop where
  subscribed : ∀ (key : ItemKey) item, s.openItems[key]? = some item → onRoot root item = true →
    ∃ subscription, Laws.Flow.Held ctx.program true call subscription ∧ Kernel.subscription? ctx item.element = some subscription
  unnamed : ∀ (key : ItemKey) item, s.openItems[key]? = some item → onRoot root item = true → ∀ id, ¬ UsedAt ctx.program item id

/-- The effect works alone in the called instance, at `place`, and reads what the Call's entry is charged with reading. -/
structure Founds (ctx : Ctx) (call : Element) (place : Place) (effect : Effect) : Prop where
  reads : ∀ cell, (openingEffect ctx call place).reads cell → effect.reads cell
  places : effect.places place
  sole : effect.sole place.scope

/-- What evaluating a called root does: it reads its starts' conditions, alone there. -/
def rootEffect (ctx : Ctx) (call : Element) (place : Place) : Effect where
  opens _ := False
  uses _ := False
  ends _ := False
  reads := (openingEffect ctx call place).reads
  writes _ := False
  removes _ := False
  places := (· = place)
  sole := (· = place.scope)

theorem rootEffect_founds {call : Element} {place : Place} : Founds ctx call place (rootEffect ctx call place) := ⟨fun _ => id, rfl, rfl⟩

theorem root_told {call : Element} {place : Place} {effect : Effect} (formed : WellFormed ctx.program s) (stands : place.scope ∈ s.scopeMap) (called : Called ctx call place.scope s)
    (founds : Founds ctx call place effect) : Told (conditionReads ctx) ctx.program v s effect (rootCells ctx place.scope s) := by
  have evaluated : Told (conditionReads ctx) ctx.program v s effect (offerCells ctx (onRoot place.scope) False s) := evaluation_told formed (fun no => no.elim) fun item woken => by
    have at_ : item.scope = place.scope := by have := (Bool.and_eq_true_iff.mp woken.2).1; simpa using this
    have seated : item.id.occurrence.scope = place.scope := by
      obtain ⟨waited, inside, named, _, scope⟩ := formed.owned.itemOccurrences _ (mem_itemList.mpr ⟨_, woken.1⟩)
      rw [← named, formed.owned.occurrenceKeys _ inside, scope, at_]
    refine ⟨woken.1, fun id used => absurd used (called.unnamed _ _ woken.1 woken.2 id), fun name named scope => ?_, .inr ⟨seated ▸ founds.sole, ⟨place, founds.places, seated.symm⟩, called.unnamed _ _ woken.1 woken.2, by
      have passive := (Bool.and_eq_true_iff.mp woken.2).2
      unfold OpenItem.passive ItemSite.passive at passive
      unfold OpenItem.attachedTo ItemSite.host?
      generalize item.site = site at passive ⊢
      cases site <;> first | rfl | cases passive⟩⟩
    obtain ⟨trigger, condition, holds⟩ := named
    obtain ⟨subscription, held, declared⟩ := called.subscribed _ _ woken.1 woken.2
    unfold conditionOf? at condition
    rw [declared, Option.bind_some] at condition
    exact founds.reads _ ⟨subscription, held, .inr ⟨trigger, condition, holds⟩⟩
  refine ⟨evaluated.writes, fun c read => ?_⟩
  rcases read with (read | ⟨y, among, rfl⟩) | rfl
  · exact evaluated.reads c read
  · obtain rfl := List.mem_singleton.mp among
    exact .placed founds.places stands (.scope (List.suffix_refl _))
  · exact .placed founds.places stands (.calls (List.suffix_refl _))

/-- **The second half of Q3 for `evaluateRoot`.** The unit is charged through its Call's entry, whose walk the called start belongs to. -/
theorem evaluateRoot_held (wired : Wired ctx) {call : Element} {place : Place} (at_ : Rooted ctx place.scope s s) (stands : place.scope ∈ s.scopeMap) (called : Called ctx call place.scope s) :
    Runs (Rooted ctx place.scope s) (Registry.hooks.evaluateRoot ctx place.scope) (rootCells ctx place.scope s) s ∧
      (∀ effect, Founds ctx call place effect → Told (conditionReads ctx) ctx.program v s effect (rootCells ctx place.scope s)) ∧
      ∀ bounded unit chain, Walked ctx.program unit (.enters call) chain →
        Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (rootEffect ctx call place) :=
  ⟨evaluateRoot_runs wired at_, fun _ founds => root_told at_.formed stands called founds, fun bounded _ _ walked =>
    ⟨(opening_sound (place := place) (bounded := bounded) wired walked).reads, fun _ no => no.elim, fun _ no => no.elim, fun _ no => no.elim, fun _ no => no.elim, fun _ no => no.elim⟩⟩

end K5bRoots

#print axioms K5bRoots.evaluateRoot_held
