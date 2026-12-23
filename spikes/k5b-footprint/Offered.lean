module

public import Offer
public import Contests
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.Items
import all Kernel.State.Tree
import all Kernel.State.Wait
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.Laws.IL.Reads

/-! Scratch (K5b Q3, second half): the footprint of a whole offer, told once from the state the offer starts in. Of the
open items an offer touches only those whose condition reads a name of the batch (`wakes`); it evaluates them, records what
they read, resolves the contests of those that fire and queues the firings. `offer_mixed` lets the others be left out where
each of them is accurate or lies out of the writes' reach (`Readied`). -/

@[expose] public section

namespace K5bOffered

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Feature.Subscriptions K5bQ3.Offer K5bContests
open Kernel.Laws.State hiding ordered
open Kernel.Laws.Hooks (Declared)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {program : Program} {names : List String} {W : OpenItem → Bool} {scans : Prop} {s s' t : State}

/-- A property of an item no evaluation changes. -/
def Blind (W : OpenItem → Bool) : Prop := ∀ (item : OpenItem) (kind : OpenKind), kind.view.conditional.isSome = item.kind.view.conditional.isSome → W { item with kind } = W item


/-! ## A step that is local and fails alike -/

/-- `f` from `s` reads and writes within `F`, and fails from every state that agrees with `s` there. -/
structure Runs {α : Type} (Holds : State → Prop) (f : State → Except Failure (State × α)) (F : Kernel.Proofs.Concurrency.Equal.Footprint) (s : State) : Prop where
  located : LocalAt Holds f F s
  fails : FailsAt Holds f F s

theorem Runs.widen {α : Type} {Holds : State → Prop} {f : State → Except Failure (State × α)} {F G : Kernel.Proofs.Concurrency.Equal.Footprint}
    (runs : Runs Holds f F s) (reads : ∀ c, F.reads c → G.reads c) (writes : ∀ c, F.writes c → G.writes c)
    (covers : ∀ c, G.writes c → ¬ c.Scan → G.reads c) : Runs Holds f G s :=
  ⟨runs.located.widen reads writes fun c written keyed => .inr (covers c written keyed),
    fun s' holds agree => runs.fails s' holds fun c inside => agree c (reads c inside)⟩

/-- A run whose answer is read through a function that asks the state nothing. -/
theorem Runs.map {α β : Type} {Holds : State → Prop} {f : State → Except Failure (State × α)} {g : State → Except Failure (State × β)}
    {F : Kernel.Proofs.Concurrency.Equal.Footprint} (runs : Runs Holds f F s) (h : α → β) (same : ∀ u, g u = (f u).map fun made => (made.1, h made.2)) :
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
    {g : α → State → Except Failure (State × β)} {F : Kernel.Proofs.Concurrency.Equal.Footprint} (covers : ∀ c, F.writes c → ¬ c.Scan → F.reads c)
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
def offerCells (ctx : Ctx) (W : OpenItem → Bool) (scans : Prop) (s : State) : Kernel.Proofs.Concurrency.Equal.Footprint := ⟨OfferReads ctx W scans s, OfferWrites W s⟩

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
  rw [Laws.Subscriptions.offered_eq ctx formed, K5bQ3.Offer.itemList_filter, List.filterMap_filter, List.filter_filterMap]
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
  obtain ⟨stored, condition⟩ := K5bAccuracy.candidate_stored formed.distinct.items candidate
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
    rw [K5bQ3.Offer.itemList_filter] at inside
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

theorem evaluate_formed {item : OpenItem} {trigger : ConditionTrigger} {fires : Bool} (formed : WellFormed ctx.program s) (stored : Laws.Subscriptions.Stored s item)
    (ran : evaluateItem ctx item trigger s = .ok (t, fires)) : WellFormed ctx.program t :=
  Laws.Subscriptions.evaluateItem_keeps Proofs.Step.subscriptionsOps formed stored ran

/-- A known item is stored where an offer from `s` has come, in what a Conditional is. -/
theorem Known.entry {item : OpenItem} (known : Known W s item) : OfferReads ctx W scans s (.item item.id) := by
  obtain ⟨old, kind, woken, rfl⟩ := known
  exact show OfferReads ctx W scans s (.item old.id) from .entry woken

theorem Known.of {item : OpenItem} (woken : Woken W s item) : Known W s item := ⟨item, item.kind, woken, rfl⟩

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

theorem offerStep_one (skip : OpenItem → Bool) (earlier : List OpenItem) : offerStep skip ctx earlier write s = K5bAccuracy.offerOne skip ctx write (s, earlier) := by
  unfold offerStep K5bAccuracy.offerOne K5bAccuracy.evaluations andThen contested finish
  rw [chain_eq]
  unfold K5bQ3.Offer.ordered K5bAccuracy.before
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
  refine ⟨(K5bAccuracy.evaluations_formed _ s [] formed (fun pair inside conditional =>
    ⟨pair.1, mem_itemList.mpr ⟨_, (each pair inside).1.1⟩, rfl, conditional⟩) (by simp) ran).1, onward, fun x inside => ?_⟩
  rcases K5bAccuracy.evaluations_fired _ s [] ran x inside with none_ | ⟨trigger, among⟩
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
  refine ⟨(K5bAccuracy.offerOne_settles edge formed (offerStep_one (asleep skip ctx names) earlier ▸ ran)).1, ?_⟩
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
      · exact (K5bAccuracy.contests_from resolved a new).elim (fun there => (woken a there).back wakes_blind onward) (known a)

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
      fun s' u later formed' _ ran => (K5bAccuracy.offerOne_settles edge formed' (offerStep_one (asleep skip ctx names) earlier ▸ ran)).1
    obtain ⟨formedU, onwardU, knownU⟩ := offerStep_kept edge known onward formed ran
    exact offerFold_runs declared edge rest later u knownU onwardU formedU

/-! ## Leaving the sleeping items out changes nothing where they are accurate -/

/-- **What an offer asks of the state it runs in**: a condition not skipped that reads none of the batch's names is accurate,
or none of the writes reaches it. -/
def Readied (skip : OpenItem → Bool) (ctx : Ctx) (writes : List WriteEvent) (s : State) : Prop :=
  ∀ item trigger, s.openItems[item.id]? = some item → skip item = false → itemCondition? ctx item = some trigger → wakes ctx (writes.map (·.name)) item = false →
    K5bAccuracy.Accurate ctx s item trigger ∨ ∀ write ∈ writes, offer ctx s write item = none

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
    K5bAccuracy.offerOne skip ctx write (s, earlier) = K5bAccuracy.offerOne skip' ctx write (s, earlier) := by
  unfold K5bAccuracy.offerOne
  rw [List.filter_congr fun pair inside => by rw [same pair inside]]

/-- The sleeping items that are accurate, by key. -/
noncomputable def quiet (ctx : Ctx) (names : List String) (s : State) (key : ItemKey) : Bool :=
  (s.openItems[key]?).any fun item => !wakes ctx names item && @decide (∀ trigger, itemCondition? ctx item = some trigger → K5bAccuracy.Accurate ctx s item trigger) (Classical.propDecidable _)

/-- Leaving out what is quiet leaves out what sleeps. -/
theorem quiet_asleep (edge : ctx.program.options.conditionalRetrigger = .edge) (blind : ∀ item kind, skip { item with kind } = skip item)
    (formed : WellFormed ctx.program s) (ready : Readied skip ctx writes s) :
    offerBeside (fun item => skip item || quiet ctx (writes.map (·.name)) s item.id) ctx writes s = offerBeside (asleep skip ctx (writes.map (·.name))) ctx writes s := by
  rw [K5bAccuracy.offerBeside_ones, K5bAccuracy.offerBeside_ones]
  have general : ∀ (rest : List WriteEvent), (∀ write ∈ rest, write ∈ writes) → ∀ (cur : State) (earlier : List OpenItem), WellFormed ctx.program cur → Onward s cur →
      (∀ a ∈ earlier, Known (wakes ctx (writes.map (·.name))) s a) →
      rest.foldlM (fun from_ write => K5bAccuracy.offerOne (fun item => skip item || quiet ctx (writes.map (·.name)) s item.id) ctx write from_) (cur, earlier) =
        rest.foldlM (fun from_ write => K5bAccuracy.offerOne (asleep skip ctx (writes.map (·.name))) ctx write from_) (cur, earlier) := by
    intro rest
    induction rest with
    | nil => intros; rfl
    | cons write rest ih =>
      intro among cur earlier formedC onward known
      have one : K5bAccuracy.offerOne (fun item => skip item || quiet ctx (writes.map (·.name)) s item.id) ctx write (cur, earlier) =
          K5bAccuracy.offerOne (asleep skip ctx (writes.map (·.name))) ctx write (cur, earlier) := offerOne_congr fun pair inside => by
        obtain ⟨stored, condition⟩ := K5bAccuracy.candidate_stored formedC.distinct.items inside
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
      cases stepped : K5bAccuracy.offerOne (asleep skip ctx (writes.map (·.name))) ctx write (cur, earlier) with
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
      ∃ t', offerBeside (asleep skip ctx (writes.map (·.name))) ctx writes s = .ok (t', fired) ∧ K5bAccuracy.Same t t') ∧
    ∀ failure, offerBeside skip ctx writes s = .error failure →
      offerBeside (asleep skip ctx (writes.map (·.name))) ctx writes s = .error failure := by
  have held : K5bAccuracy.Quiet ctx (quiet ctx (writes.map (·.name)) s) s := ⟨formed.distinct.items, fun id item trigger calm stored condition => by
    unfold quiet at calm
    rw [stored, Option.any_some, Bool.and_eq_true] at calm
    exact @of_decide_eq_true _ (Classical.propDecidable _) calm.2 trigger condition⟩
  have same := quiet_asleep edge blind formed ready
  -- Which items are quiet is settled; unfolding it below would evaluate the woken test.
  generalize quiet ctx (writes.map (·.name)) s = hush at held same
  refine ⟨fun t fired ran => ?_, fun failure ran => ?_⟩
  · obtain ⟨after, there, moved⟩ := K5bAccuracy.offer_mixed edge skip hush writes held ran
    exact ⟨after, same.symm.trans there, moved⟩
  · exact same.symm.trans (K5bAccuracy.offer_mixed_error edge skip hush writes held ran)

theorem same_agree (same : K5bAccuracy.Same s t) (c : Cell) : c.Agree s t := by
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

/-- **`written`, the registered hook**, which skips no item. -/
theorem written_runs (declared : Declared ctx) (edge : ctx.program.options.conditionalRetrigger = .edge) [Std.TransCmp ctx.issuerOrder]
    (writes : List WriteEvent) {s : State} (formed : WellFormed ctx.program s) (ready : Readied (fun _ => false) ctx writes s) :
    Runs (fun s => WellFormed ctx.program s ∧ Readied (fun _ => false) ctx writes s) (lift (Registry.hooks.written ctx writes)) (offerCells ctx (wakes ctx (writes.map (·.name))) True s) s :=
  (offered_runs declared edge (fun _ _ => rfl) writes formed ready).map (fun _ => ()) fun u => by
    rw [Laws.Registry.hooks_written]
    unfold lift offerWrites
    cases offerBeside (fun _ => false) ctx writes u <;> rfl

end K5bOffered

#print axioms K5bOffered.written_runs
