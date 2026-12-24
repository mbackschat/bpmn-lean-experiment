module

public import Own
public import Evaluates
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.State.Removal
import all Kernel.State.Tree
import all Kernel.Hooks
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.IL.Reads
import all Kernel.IL.Footprint
import all Kernel.Laws.IL.Reads

/-! Scratch (K5b Q3, second half): the hooks in which a begin evaluates what it opened, `behaveCatch` and `evaluateBegun`. -/

@[expose] public section

namespace K5bBegins

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bWaking K5bEvaluates K5bHung K5bHosted K5bCaught K5bOwn K5bQ3.Offer
open Kernel.Laws.State hiding ordered HangsOn
open Kernel.Laws.Hooks (Declared)
open Kernel.Laws.Flow (WorkUnit Walked)
open Kernel.Feature.Subscriptions
open K5bAccuracy (Wired)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v : UnitKey} {W : OpenItem → Bool}

/-! ## Picking the unit's own items -/

/-- Two states that agree on what the unit owns hold the same items of a kind that only it keys. -/
theorem picked_same {q : OpenItem → Bool} {s' : State} (mine : ∀ (key : ItemKey) item, s.openItems[key]? = some item → q item = true → Of v key.ordinal)
    (mine' : ∀ (key : ItemKey) item, s'.openItems[key]? = some item → q item = true → Of v key.ordinal) (agree : ∀ c, Owns v c → c.Agree s s') :
    (itemList s'.openItems).filter q = (itemList s.openItems).filter q := by
  rw [← K5bQ3.Offer.itemList_filter, ← K5bQ3.Offer.itemList_filter]
  refine congrArg itemList (Std.ExtTreeMap.ext_getElem? fun key => ?_)
  rw [Std.ExtTreeMap.getElem?_filter, Std.ExtTreeMap.getElem?_filter]
  by_cases own : Of v key.ordinal
  · rw [show s'.openItems[key]? = s.openItems[key]? from agree _ (.item own)]
  · have none_ : ∀ u : State, (∀ (key : ItemKey) item, u.openItems[key]? = some item → q item = true → Of v key.ordinal) →
        ∀ item, u.openItems[key]? = some item → q item = false := fun u mine item found => by
      cases asked : q item with
      | false => rfl
      | true => exact absurd (mine _ _ found asked) own
    have one := none_ s mine
    have two := none_ s' mine'
    cases found : s.openItems[key]? <;> cases found' : s'.openItems[key]? <;> simp_all [Option.pfilter]

/-- An own item stays one along an evaluation, under any kind. -/
theorem _root_.K5bOwn.Own.onward {owner : Element} {host : OccurrenceId} {τ : ScopeOccurrenceId} {item : OpenItem} (own : Own ctx v owner host τ s item) (onward : Onward s t) (kind : OpenKind) :
    Own ctx v owner host τ t { item with kind } where
  keyed := own.keyed
  numbered := own.numbered
  homed := own.homed
  frames := by rw [onward.owners]; exact own.frames
  scope := own.scope
  home := by rw [homeScope_onward onward]; exact own.home
  recorded := by rw [onward.occurrences]; exact own.recorded
  subscribed := own.subscribed
  hangs := rekinded own.hangs

/-! ## A question at the end -/

/-- A step that answers what it reads off the state. -/
theorem runs_answer {α : Type} {Holds : State → Prop} {F : Kernel.Proofs.Concurrency.Equal.Footprint} (covers : ∀ c, F.writes c → ¬ c.Scan → F.reads c) {q : State → α}
    (same : ∀ t', Holds t' → (∀ c, F.reads c → c.Agree t t') → q t' = q t) : Runs Holds (fun u => .ok (u, q u)) F t := by
  refine ⟨fun t' held agree u a done => ?_, fun _ _ _ _ failed => by cases failed⟩
  cases done
  refine ⟨t', by rw [same t' held agree], fun c => ⟨fun written scan => ?_, fun _ => ⟨.refl c _, .refl c _⟩⟩⟩
  by_cases keyed : c.Scan
  · exact scan keyed
  · exact agree c (covers c written keyed)

/-- A step that goes on by what it reads off the state. -/
theorem runs_branch {α : Type} {Holds : State → Prop} {F : Kernel.Proofs.Concurrency.Equal.Footprint} {q : State → Bool} {f g : State → Except Failure (State × α)} (at_ : Holds t)
    (same : ∀ t', Holds t' → (∀ c, F.reads c → c.Agree t t') → q t' = q t) (yes : q t = true → Runs Holds f F t) (no : q t = false → Runs Holds g F t) :
    Runs Holds (fun u => if q u = true then f u else g u) F t := by
  cases asked : q t with
  | true =>
    refine ⟨fun t' held agree => ?_, fun t' held agree => ?_⟩ <;> simp only [asked, same t' held agree, ite_true]
    · exact (yes asked).located t' held agree
    · exact (yes asked).fails t' held agree
  | false =>
    refine ⟨fun t' held agree => ?_, fun t' held agree => ?_⟩ <;> simp only [asked, same t' held agree, Bool.false_eq_true, ite_false]
    · exact (no asked).located t' held agree
    · exact (no asked).fails t' held agree

/-! ## `behaveCatch` -/

/-- The begin of a catch Event once it waits: whatever waits on its occurrence is its own item. -/
structure Waiting (ctx : Ctx) (v : UnitKey) (occurrence : Occurrence) (s : State) : Prop where
  formed : WellFormed ctx.program s
  stands : s.occurrenceMap[occurrence.id]? = some occurrence
  framing : Framing occurrence v s
  mine : ∀ (key : ItemKey) item, s.openItems[key]? = some item → (item.id.occurrence == occurrence.id) = true →
    Of v key.ordinal ∧ item.site = .wait ∧ item.element = occurrence.element ∧ item.scope = occurrence.scope

def onOccurrence (occurrence : Occurrence) (item : OpenItem) : Bool := item.id.occurrence == occurrence.id

theorem behaveCatch_runs (occurrence : Occurrence) (u : State) : behaveCatch ctx occurrence u =
    (evaluated ctx (·.ownItems occurrence.id) u).map fun made => fireAll none made.2 made.1 := by
  unfold behaveCatch evaluated
  rw [evaluateItems_chain]
  cases chain ctx [] (paired ctx (u.ownItems occurrence.id)) u <;> rfl

/-- **The second half of Q3 for `behaveCatch`.** -/
theorem behaveCatch_held (wired : Wired ctx) {occurrence : Occurrence} {owner : Element} {header : Header} {payload : EventPayload} {subscription : Subscription}
    (declared : ctx.program.element? occurrence.element = some owner) (typed : owner.event? = some (header, payload)) (catches : payload.catch? = some subscription)
    (own : Of v occurrence.id.ordinal) (stands : occurrence.scope ∈ s.scopeMap) (at_ : Waiting ctx v occurrence s) :
    Runs (Waiting ctx v occurrence) (lift (Registry.hooks.behaveCatch ctx occurrence)) (ownCells ctx v (onOccurrence occurrence) s) s ∧
      (∀ effect, Covers ctx owner ⟨occurrence.scope, occurrence.element⟩ effect → Told (conditionReads ctx) ctx.program v s effect (ownCells ctx v (onOccurrence occurrence) s)) ∧
      ∀ bounded unit chain, Walked ctx.program unit (.enters owner) chain →
        Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (openingEffect ctx owner ⟨occurrence.scope, occurrence.element⟩) := by
  have picks : ∀ u, WellFormed ctx.program u → u.ownItems occurrence.id = (itemList u.openItems).filter (onOccurrence occurrence) :=
    fun u formed => Laws.Hooks.ownItems_eq_filter formed.distinct.items _
  have blind : Blind (onOccurrence occurrence) := fun _ _ _ => rfl
  have woken : ∀ u, WellFormed ctx.program u → ∀ item ∈ u.ownItems occurrence.id, (itemCondition? ctx item).isSome = true → Woken (onOccurrence occurrence) u item := fun u formed item inside _ => by
    rw [picks u formed] at inside
    obtain ⟨listed, named⟩ := List.mem_filter.mp inside
    obtain ⟨key, found⟩ := mem_itemList.mp listed
    exact ⟨by rw [formed.distinct.items _ _ found]; exact found, named⟩
  refine ⟨?_, fun effect covers => own_told covers (.inl own) stands fun item woken => ?_, fun bounded unit chain walked => opening_sound wired walked⟩
  · refine (Runs.next (Then := fun _ => True) (g := fun fired u => .ok (fireAll none fired u, ())) own_covers
      (evaluated_runs (sel := (·.ownItems occurrence.id)) wired.declared blind (.refl s) (fun t' held agree => ?_) (woken s at_.formed)) at_ (fun u fired _ => ?_) fun _ _ _ _ _ _ => trivial).map id fun u => ?_
    · rw [picks _ held.formed, picks _ at_.formed]
      exact picked_same (fun key item found asked => (at_.mine key item found asked).1) (fun key item found asked => (held.mine key item found asked).1) agree
    · refine (own_wide (finish_runs (ctx := ctx) (W := onOccurrence occurrence) (scans := False) (s := s) (write := none) (earlier := []) (r := (fired, [])))).map
        (fun _ => ()) fun w => ?_
      simp only [finish, Except.map, State.recordDropped, List.append_nil]
    · rw [Laws.Registry.hooks_behaveCatch]
      unfold lift andThen
      rw [behaveCatch_runs]
      cases evaluated ctx (·.ownItems occurrence.id) u <;> rfl
  · obtain ⟨keyed, site, element, scope⟩ := at_.mine _ _ woken.1 woken.2
    have named : item.id.occurrence = occurrence.id := by simpa [onOccurrence] using woken.2
    have home : homeOwner item = occurrence.id := by unfold homeOwner OpenItem.attachedTo; rw [site]; exact named
    have of := catch_of wired declared typed catches (fun _ => .ok none) fun _ _ _ picked => by cases picked
    exact {
      keyed, numbered := named ▸ own, homed := .inr home
      frames := fun x inside => by
        rw [home] at inside
        obtain ⟨⟨name, index, same⟩, -⟩ := at_.framing x (Std.ExtTreeMap.mem_keys.mp inside)
        exact ⟨_, name, index, same⟩
      scope := .inl scope
      home := by unfold homeScope; rw [home, scope]; exact (ownScope_framed (.refl _ s) at_.framing fun c _ => .refl c s).2
      recorded := fun found record => by rw [named, at_.stands] at record; cases record; exact .inl rfl
      subscribed := ⟨subscription, .caught typed catches, element ▸ of.declared⟩
      hangs := of.hangs item element site }

/-! ## `evaluateBegun` -/

/-- An item the begin of `host` opened: on its boundaries or arms, or on a start of the scope occurrence it entered. -/
def hung (host : Occurrence) (boundaries : Bool) (opened : Option ScopeOccurrenceId) (item : OpenItem) : Bool :=
  (boundaries && item.attachedTo == some host.id) || (opened == some item.scope && item.passive)

/-- The begin as it evaluates what it opened: what hangs on it is the unit's own. -/
structure Hosting (ctx : Ctx) (v : UnitKey) (owner : Element) (host : Occurrence) (boundaries : Bool) (opened : Option ScopeOccurrenceId) (s : State) : Prop where
  formed : WellFormed ctx.program s
  mine : ∀ (key : ItemKey) item, s.openItems[key]? = some item → hung host boundaries opened item = true → Of v key.ordinal
  each : ∀ (key : ItemKey) item, s.openItems[key]? = some item → hung host boundaries opened item = true → (itemCondition? ctx item).isSome = true →
    Own ctx v owner host.id host.scope s item
  /-- The scope occurrence it entered is a Scope's, of its own element, not a called process's root. -/
  entered : ∀ x, opened = some x → (∃ name index, x = host.scope.child name (.fresh v index)) ∧ ∃ entry, s.scopeOf? x = some entry ∧ entry.calledInstance = none

theorem Hosting.onward {owner : Element} {host : Occurrence} {boundaries : Bool} {opened : Option ScopeOccurrenceId} (at_ : Hosting ctx v owner host boundaries opened s)
    (formed : WellFormed ctx.program t) (onward : Onward s t) : Hosting ctx v owner host boundaries opened t where
  formed := formed
  mine key item found asked := by
    obtain ⟨old, stored, kind, -, rfl⟩ := onward.stored found
    exact at_.mine key old stored asked
  each key item found asked condition := by
    obtain ⟨old, stored, kind, -, rfl⟩ := onward.stored found
    exact (at_.each key old stored asked condition).onward onward kind
  entered x named := by unfold State.scopeOf?; rw [onward.scopes]; exact at_.entered x named

/-- What the begin evaluates, in the order it opened it: its boundaries or arms, then the starts. -/
def begunItems (ctx : Ctx) (host : Occurrence) (boundaries : Bool) (opened : Option ScopeOccurrenceId) (u : State) : List OpenItem :=
  (if boundaries then inOpenOrder ctx.positionLe (u.attachedItems host.id) else []) ++ (opened.map (standingStarts ctx u)).getD []

/-- The items with a condition the begin opened. -/
def awaited (ctx : Ctx) (host : Occurrence) (boundaries : Bool) (opened : Option ScopeOccurrenceId) (item : OpenItem) : Bool :=
  hung host boundaries opened item && (itemCondition? ctx item).isSome

theorem awaited_blind (host : Occurrence) (boundaries : Bool) (opened : Option ScopeOccurrenceId) : Blind (awaited ctx host boundaries opened) := fun _ _ _ => rfl

theorem find?_filtered {α : Type} (p q : α → Bool) (l : List α) : (l.filter p).find? q = (l.filter fun a => p a && q a).head? := by
  induction l with
  | nil => rfl
  | cons a rest ih => cases one : p a <;> cases two : q a <;> simp [one, two, ih]

/-- The starts of the scope occurrence it entered are picked alike. -/
theorem standingStarts_same {owner : Element} {host : Occurrence} {boundaries : Bool} {x : ScopeOccurrenceId} {s' : State} (at_ : Hosting ctx v owner host boundaries (some x) s)
    (at' : Hosting ctx v owner host boundaries (some x) s') (agree : ∀ c, Owns v c → c.Agree s s') : standingStarts ctx s' x = standingStarts ctx s x := by
  obtain ⟨⟨name, index, child⟩, entry, found, uncalled⟩ := at_.entered x rfl
  have looked : s'.scopeOf? x = some entry := by
    have := agree (.scope x) (child ▸ .scope ⟨index, rfl⟩)
    simp only [Cell.Agree] at this
    unfold State.scopeOf? at found ⊢
    rw [this]; exact found
  have level : ∀ u : State, u.scopeOf? x = some entry → u.childrenOf ctx.program x = ctx.program.children entry.element := fun u found => by
    unfold State.childrenOf; simp only [found, Option.bind_some, uncalled]
  unfold standingStarts
  rw [level s found, level s' looked]
  refine congrArg (List.filterMap · _) (funext fun child => ?_)
  simp only [bind]
  refine congrArg (Option.bind child.scope?) (funext fun typed => ?_)
  refine congrArg (Option.bind (ctx.eventStart typed.2)) (funext fun _ => congrArg (Option.bind (startEvent? ctx typed.1.id)) (funext fun start => ?_))
  rw [Laws.State.itemsIn_eq at_.formed.elements, Laws.State.itemsIn_eq at'.formed.elements, find?_filtered, find?_filtered]
  have hung_ : ∀ item : OpenItem, (item.byElement == some start.value && (item.scope == x && item.passive)) = true → hung host boundaries (some x) item = true := fun item asked => by
    simp only [Bool.and_eq_true, beq_iff_eq] at asked
    unfold hung
    simp [asked.2.1, asked.2.2]
  rw [picked_same (fun key item found asked => at_.mine key item found (hung_ item asked)) (fun key item found asked => at'.mine key item found (hung_ item asked)) agree]

theorem begunItems_same {owner : Element} {host : Occurrence} {boundaries : Bool} {opened : Option ScopeOccurrenceId} {s' : State} (at_ : Hosting ctx v owner host boundaries opened s)
    (at' : Hosting ctx v owner host boundaries opened s') (agree : ∀ c, Owns v c → c.Agree s s') : begunItems ctx host boundaries opened s' = begunItems ctx host boundaries opened s := by
  unfold begunItems
  congr 1
  · cases boundaries with
    | false => rfl
    | true =>
      simp only [ite_true]
      rw [attachedItems_eq at_.formed.attached, attachedItems_eq at'.formed.attached]
      have hung_ : ∀ item : OpenItem, (item.attachedTo == some host.id) = true → hung host true opened item = true := fun item asked => by unfold hung; simp only [asked, Bool.and_self, Bool.true_or]
      rw [picked_same (fun key item found asked => at_.mine key item found (hung_ item asked)) (fun key item found asked => at'.mine key item found (hung_ item asked)) agree]
  · cases opened with
    | none => rfl
    | some x => exact standingStarts_same at_ at' agree

/-- What it picks stands, and hangs on the begin. -/
theorem begunItems_woken {owner : Element} {host : Occurrence} {boundaries : Bool} {opened : Option ScopeOccurrenceId} (at_ : Hosting ctx v owner host boundaries opened s) :
    ∀ item ∈ begunItems ctx host boundaries opened s, (itemCondition? ctx item).isSome = true → Woken (awaited ctx host boundaries opened) s item := by
  intro item inside condition
  have stood : ∀ {q : OpenItem → Bool}, item ∈ (itemList s.openItems).filter q → s.openItems[item.id]? = some item ∧ q item = true := fun inside => by
    obtain ⟨listed, asked⟩ := List.mem_filter.mp inside
    obtain ⟨key, found⟩ := mem_itemList.mp listed
    exact ⟨by rw [at_.formed.distinct.items _ _ found]; exact found, asked⟩
  suffices s.openItems[item.id]? = some item ∧ hung host boundaries opened item = true from ⟨this.1, by unfold awaited; rw [this.2, condition]; rfl⟩
  unfold begunItems at inside
  rcases List.mem_append.mp inside with attached | started
  · cases boundaries with
    | false => cases attached
    | true =>
      simp only [ite_true, mem_inOpenOrder] at attached
      rw [attachedItems_eq at_.formed.attached] at attached
      obtain ⟨found, asked⟩ := stood attached
      exact ⟨found, by unfold hung; simp only [asked, Bool.and_self, Bool.true_or]⟩
  · cases opened with
    | none => cases started
    | some x =>
      simp only [Option.map_some, Option.getD_some] at started
      unfold standingStarts at started
      obtain ⟨child, -, made⟩ := List.mem_filterMap.mp started
      obtain ⟨⟨header, payload⟩, -, made⟩ := Option.bind_eq_some_iff.mp made
      obtain ⟨-, -, made⟩ := Option.bind_eq_some_iff.mp made
      obtain ⟨start, -, made⟩ := Option.bind_eq_some_iff.mp made
      rw [Laws.State.itemsIn_eq at_.formed.elements] at made
      obtain ⟨found, -⟩ := stood (List.mem_of_find?_eq_some made)
      have asked := List.find?_some made
      simp only [Bool.and_eq_true, beq_iff_eq] at asked
      exact ⟨found, by unfold hung; simp [asked.1, asked.2]⟩

/-! ### The hook -/

theorem fold_formed (edge : ctx.program.options.conditionalRetrigger = .edge) {skip : OpenItem → Bool} : ∀ (writes : List WriteEvent) (earlier : List OpenItem) (u : State) {w : State}
    {later : List OpenItem}, WellFormed ctx.program u → offerFold skip ctx writes earlier u = .ok (w, later) → WellFormed ctx.program w
  | [], _, _, _, _, formed, ran => by simp only [offerFold] at ran; cases ran; exact formed
  | write :: rest, earlier, u, w, later, formed, ran => by
    simp only [offerFold, andThen] at ran
    cases stepped : offerStep skip ctx earlier write u with
    | error => rw [stepped] at ran; cases ran
    | ok made =>
      rw [stepped] at ran
      exact fold_formed edge rest made.2 made.1 (K5bAccuracy.offerOne_settles edge formed (offerStep_one skip earlier ▸ stepped)).1 ran

/-- The scope occurrences whose removal interrupts the begin. -/
def around (host : Occurrence) (opened : Option ScopeOccurrenceId) : List ScopeOccurrenceId := host.scope :: opened.toList

theorem interrupts_takes (host : Occurrence) (opened : Option ScopeOccurrenceId) (u : State) (fired : List OpenItem) :
    fired.any (interrupts ctx u host opened) = takes ctx (·.removes host.id) (around host opened) u fired := by
  unfold takes interrupts around
  refine any_same fun item _ => ?_
  cases withdrawal ctx item with
  | none => rfl
  | some => cases opened <;> simp [Bool.or_assoc]

/-- What an evaluation ends in: the unit's own items, then the question about every firing. -/
def begunRest (ctx : Ctx) (host : Occurrence) (boundaries : Bool) (opened : Option ScopeOccurrenceId) (wrote : List OpenItem) : State → Except Failure (State × Bool) :=
  andThen (K5bOwn.settled ctx (begunItems ctx host boundaries opened)) fun firings u => .ok (u, takes ctx (·.removes host.id) (around host opened) u (wrote ++ firings))

/-- `evaluateBegun` in its three parts. -/
theorem begun_parts (host : Occurrence) (boundaries : Bool) (opened : Option ScopeOccurrenceId) (writes : List WriteEvent) (u : State) :
    Registry.hooks.evaluateBegun ctx host boundaries opened writes u =
      andThen (offerBeside (opensItem host opened) ctx writes) (fun wrote w =>
        if takes ctx (·.removes host.id) (around host opened) w wrote = true then .ok (w, true) else begunRest ctx host boundaries opened wrote w) u := by
  rw [Laws.Registry.hooks_evaluateBegun]
  unfold evaluateBegun andThen
  simp only [bind, Except.bind, pure, Except.pure, interrupts_takes]
  cases offerBeside (opensItem host opened) ctx writes u with
  | error => rfl
  | ok made =>
    obtain ⟨w, wrote⟩ := made
    dsimp only
    split
    · rfl
    · unfold begunRest K5bOwn.settled andThen contested finish evaluated begunItems
      rw [evaluateItems_chain]
      cases chain ctx [] _ w with
      | error => rfl
      | ok fired =>
        dsimp only
        cases resolveContests ctx fired.1 [] fired.2 <;> simp

/-- What `evaluateBegun` reads and writes: the offer's cells, the scope occurrences it asks about, and those of its own evaluation. -/
def begunCells (ctx : Ctx) (v : UnitKey) (host : Occurrence) (boundaries : Bool) (opened : Option ScopeOccurrenceId) (writes : List WriteEvent) (s : State) :
    Kernel.Proofs.Concurrency.Equal.Footprint where
  reads c := (askedCells ctx (wakes ctx (writes.map (·.name))) True (around host opened) s).reads c ∨ (ownCells ctx v (awaited ctx host boundaries opened) s).reads c
  writes c := (offerCells ctx (wakes ctx (writes.map (·.name))) True s).writes c ∨ (ownCells ctx v (awaited ctx host boundaries opened) s).writes c

theorem begun_covers {host : Occurrence} {boundaries : Bool} {opened : Option ScopeOccurrenceId} {writes : List WriteEvent} (c : Cell)
    (written : (begunCells ctx v host boundaries opened writes s).writes c) (keyed : ¬ c.Scan) : (begunCells ctx v host boundaries opened writes s).reads c :=
  written.imp (fun written => asked_covers c written keyed) (fun written => own_covers c written keyed)

theorem takes_append (gone : Withdrawal → Bool) (asked : List ScopeOccurrenceId) (u : State) (one two : List OpenItem) :
    takes ctx gone asked u (one ++ two) = (takes ctx gone asked u one || takes ctx gone asked u two) := List.any_append

theorem begun_runs (wired : Wired ctx) [Std.TransCmp ctx.issuerOrder] {writes : List WriteEvent} {owner : Element} {host : Occurrence} {boundaries : Bool} {opened : Option ScopeOccurrenceId}
    (at_ : Hosting ctx v owner host boundaries opened s) (ready : Readied (opensItem host opened) ctx writes s) :
    Runs (fun u => Hosting ctx v owner host boundaries opened u ∧ Readied (opensItem host opened) ctx writes u) (Registry.hooks.evaluateBegun ctx host boundaries opened writes)
      (begunCells ctx v host boundaries opened writes s) s := by
  rw [funext (begun_parts (ctx := ctx) host boundaries opened writes)]
  have offered := offered_runs wired.declared wired.edge (opensItem_blind host opened) writes at_.formed ready
  have first : Runs (fun u => Hosting ctx v owner host boundaries opened u ∧ Readied (opensItem host opened) ctx writes u) (offerBeside (opensItem host opened) ctx writes)
      (begunCells ctx v host boundaries opened writes s) s :=
    (⟨offered.located.weaken fun _ held => ⟨held.1.formed, held.2⟩, offered.fails.weaken fun _ held => ⟨held.1.formed, held.2⟩⟩ : Runs _ _ _ s).widen
      (fun _ read => .inl (.inl read)) (fun _ => .inl) begun_covers
  have after : ∀ u t fired, Hosting ctx v owner host boundaries opened u → Readied (opensItem host opened) ctx writes u → offerBeside (opensItem host opened) ctx writes u = .ok (t, fired) →
      Hosting ctx v owner host boundaries opened t ∧ Onward u t ∧ ∀ a ∈ fired, Known (wakes ctx (writes.map (·.name))) u a := fun u t fired at_ ready ran => by
    obtain ⟨onward, known⟩ := offered_kept wired.edge (opensItem_blind host opened) at_.formed ready ran
    exact ⟨at_.onward (fold_formed wired.edge writes [] u at_.formed (offerBeside_eq .. ▸ ran)) onward, onward, known⟩
  refine Runs.next (Then := Hosting ctx v owner host boundaries opened) begun_covers first ⟨at_, ready⟩ (fun t wrote ran => ?_) fun s' t wrote held _ ran => (after s' t wrote held.1 held.2 ran).1
  obtain ⟨hosting, onward, known⟩ := after s t wrote at_ ready ran
  refine runs_branch hosting (fun t' _ agree => takes_seen onward known fun c read => agree c (.inl read)) (fun _ => runs_answer begun_covers fun _ _ _ => rfl) fun _ => ?_
  have own := settled_runs (Holds := Hosting ctx v owner host boundaries opened) (sel := begunItems ctx host boundaries opened) wired.declared (awaited_blind host boundaries opened)
    (fun _ held => held.formed) (fun _ held => begunItems_woken held) onward hosting fun t' held agree => begunItems_same hosting held agree
  refine Runs.next (Then := fun _ => True) begun_covers (own.widen (fun _ => .inr) (fun _ => .inr) begun_covers) hosting (fun u firings settled => ?_) fun _ _ _ _ _ _ => trivial
  obtain ⟨onward', known'⟩ := settled_kept (awaited_blind host boundaries opened) hosting.formed (begunItems_woken hosting) onward settled
  refine runs_answer begun_covers fun t' _ agree => ?_
  rw [takes_append, takes_append, takes_seen onward' known fun c read => agree c (.inl read),
    takes_seen (scans := False) onward' known' fun c read => agree c (read.elim (fun read => .inr (.inr read)) fun asked => .inl (.inr asked))]

/-- **What an element reads as it begins is charged** to every unit whose walk enters it, whether the walk stops there or runs through. -/
theorem begins_charged {owner : Element} {unit : WorkUnit} {chain : List ElementId} (walked : Walked ctx.program unit (.enters owner) chain) {name : String}
    (held : Laws.IL.Holds (beginReads ctx.program owner) name) : ∃ found, (unit.account ctx.program).footprint found ∧ Kernel.Proofs.Concurrency.Bridge.Holds found.reads name := by
  by_cases stops : Laws.Flow.Stops unit.walk owner
  · exact ⟨_, ⟨_, _, walked, .inl (.inl ⟨stops, rfl⟩)⟩, held⟩
  · refine ⟨_, ⟨_, _, walked, .inl (.inr ⟨stops, rfl⟩)⟩, ?_⟩
    show Laws.IL.Holds (footprint ctx.program owner).reads name
    unfold footprint
    exact Laws.IL.NameSet.union_holds (.inl (Laws.IL.NameSet.union_holds (.inl (Laws.IL.NameSet.union_holds (.inl held)))))

/-- What the begin's evaluation does: it opens what hangs on its element, writes the batch and wakes what the writes reach. It goes on with
an occurrence that may have been held, so it reads what the begin reads: every name whose write releases it. -/
def evaluatingEffect (ctx : Ctx) (owner : Element) (host : OccurrenceId) (place : Place) (writes : List WriteEvent) (s : State) : Effect where
  opens := (openingEffect ctx owner place).opens
  uses := (wakingEffect ctx writes s).uses
  ends _ := False
  reads cell := Laws.IL.Holds (beginReads ctx.program owner) cell.2 ∨ (openingEffect ctx owner place).reads cell ∨ (wakingEffect ctx writes s).reads cell
  writes := (wakingEffect ctx writes s).writes
  removes _ := False
  places := (· = place)
  acts := (· = host)

/-- **The second half of Q3 for `evaluateBegun`.** -/
theorem evaluateBegun_held (wired : Wired ctx) [Std.TransCmp ctx.issuerOrder] {writes : List WriteEvent} {owner : Element} {host : Occurrence} {boundaries : Bool} {opened : Option ScopeOccurrenceId}
    (at_ : Hosting ctx v owner host boundaries opened s) (ready : Readied (opensItem host opened) ctx writes s) (stands : host.scope ∈ s.scopeMap)
    (mine : Mine ctx.program v s (evaluatingEffect ctx owner host.id ⟨host.scope, host.element⟩ writes s) host.id) :
    Runs (fun u => Hosting ctx v owner host boundaries opened u ∧ Readied (opensItem host opened) ctx writes u) (Registry.hooks.evaluateBegun ctx host boundaries opened writes)
        (begunCells ctx v host boundaries opened writes s) s ∧
      Told (conditionReads ctx) ctx.program v s (evaluatingEffect ctx owner host.id ⟨host.scope, host.element⟩ writes s) (begunCells ctx v host boundaries opened writes s) ∧
      ∀ bounded unit chain, Walked ctx.program unit (.enters owner) chain → (∀ write ∈ writes, Charged ctx.program unit write.name) →
        Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (evaluatingEffect ctx owner host.id ⟨host.scope, host.element⟩ writes s) := by
  refine ⟨begun_runs wired at_ ready, ?_, fun bounded unit chain walked charged => ?_⟩
  · have offer : Told (conditionReads ctx) ctx.program v s (evaluatingEffect ctx owner host.id ⟨host.scope, host.element⟩ writes s) (offerCells ctx (wakes ctx (writes.map (·.name))) True s) :=
      offer_told at_.formed (fun name inside => by
        obtain ⟨write, among, rfl⟩ := List.mem_map.mp inside
        exact ⟨write.scope, write, among, rfl⟩) fun _ woken => by
          obtain ⟨one, two, three, four⟩ := waking_wakes wired at_.formed woken
          exact ⟨one, two, fun name reads scope => .inr (.inr (three name reads scope)), four.imp id fun first => first.sole.elim⟩
    have own : Told (conditionReads ctx) ctx.program v s (evaluatingEffect ctx owner host.id ⟨host.scope, host.element⟩ writes s) (ownCells ctx v (awaited ctx host boundaries opened) s) :=
      own_told (place := ⟨host.scope, host.element⟩) ⟨fun _ => id, fun _ read => .inr (.inl read), rfl⟩ mine stands fun item woken => by
        obtain ⟨hangs, condition⟩ := Bool.and_eq_true_iff.mp woken.2
        exact at_.each _ _ woken.1 hangs condition
    refine ⟨fun c written => written.elim (offer.writes c) (own.writes c), fun c read => read.elim (fun read => read.elim (offer.reads c) ?_) (own.reads c)⟩
    rintro ⟨y, among, rfl⟩
    rcases List.mem_cons.mp among with rfl | among
    · exact .placed (place := ⟨host.scope, host.element⟩) rfl stands (.scope (List.suffix_refl _))
    · obtain ⟨⟨name, index, rfl⟩, -⟩ := at_.entered y (Option.mem_toList.mp among)
      exact .own (.scope ⟨index, rfl⟩)
  · have opening := opening_sound (place := ⟨host.scope, host.element⟩) (bounded := bounded) wired walked
    have waking := waking_sound (bounded := bounded) wired charged at_.formed
    exact ⟨fun cell read => read.elim (begins_charged walked) fun read => read.elim (opening.reads cell) (waking.reads cell), waking.writes, opening.opens, waking.uses, fun _ ends => ends.elim, fun _ removes => removes.elim⟩

end K5bBegins

#print axioms K5bBegins.behaveCatch_held
#print axioms K5bBegins.evaluateBegun_held
