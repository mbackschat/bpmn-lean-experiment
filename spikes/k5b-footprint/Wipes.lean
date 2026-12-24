module

public import Fires
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Tree
import all Kernel.State.Busy
import all Kernel.State.Slots
import all Kernel.State.Removal
import Kernel.Laws.State.Fire

/-! Scratch (K5b Q3, second half): an interrupting firing withdraws at once what its host's cancellation, or its Event Sub-Process's begin,
will clear: open items, what hangs on a host, and what is held inside a scope occurrence. The operations compose and fold (`Step`). -/

@[expose] public section

namespace K5bWipes

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bWaking K5bBegins K5bEnters K5bDisarms K5bInterrupts K5bRaised K5bCuts K5bFires
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)

variable {ctx : Ctx} {s t u : State} {v : UnitKey}

/-! ## What is withdrawn, and where -/

/-- The part of the state a withdrawal takes from: open items by their keys, all that hangs on some hosts, all that waits or is held in some
scope occurrences. `asks` is what finds those. -/
structure Area where
  own : ItemKey → Prop
  host : OccurrenceId → Prop
  region : ScopeOccurrenceId → Prop
  asks : Cell → Prop
  plain : ∀ c, asks c → ¬ c.Scan

def Area.closes (a : Area) (key : ItemKey) : Prop := a.own key ∨ ∃ x, a.region x ∧ atOrBelow x key.occurrence.scope = true

inductive WipeWrites (a : Area) (s : State) : Cell → Prop where
  | running : WipeWrites a s .running
  | idled : WipeWrites a s (.idled s.issuing)
  | item {key : ItemKey} {item} : s.openItems[key]? = some item → a.closes key → WipeWrites a s (.item key)
  | itemsWhere {key : ItemKey} {item} {p : OpenItem → Bool} : s.openItems[key]? = some item → a.closes key → p item = true → WipeWrites a s (.itemsWhere p)
  | attached {key : ItemKey} {item host} : s.openItems[key]? = some item → a.closes key → item.attachedTo = some host → WipeWrites a s (.attached host)
  | hosted {host c} : a.host host → DisarmWrites host s c → WipeWrites a s c
  | held {x c} : a.region x → Withdrawn x s c → WipeWrites a s c

inductive WipeReads (a : Area) (s : State) : Cell → Prop where
  | own {c} : WipeWrites a s c → ¬ c.Scan → WipeReads a s c
  | hosted {host c} : a.host host → DisarmReads host s c → WipeReads a s c
  | asks {c} : a.asks c → WipeReads a s c

def wipeCells (a : Area) (s : State) : Kernel.Proofs.Concurrency.Equal.Footprint := ⟨WipeReads a s, WipeWrites a s⟩

theorem wipe_covers {a : Area} (c : Cell) (written : (wipeCells a s).writes c) (keyed : ¬ c.Scan) : (wipeCells a s).reads c := .own written keyed

theorem wipe_plain {a : Area} {c : Cell} (read : (wipeCells a s).reads c) : ¬ c.Scan := by
  cases read with
  | own _ keyed => exact keyed
  | hosted _ read => cases read <;> first | assumption | exact fun h => h
  | asks asked => exact a.plain _ asked

/-- What two states a withdrawal runs in have in common: the same waits and is held where it takes from. -/
structure Alike (ctx : Ctx) (a : Area) (s u : State) : Prop where
  formed : WellFormed ctx.program u
  runless : u.slots.compensation.runMap = ∅
  items : ∀ key, a.closes key → u.openItems[key]? = s.openItems[key]?
  held : ∀ x, a.region x → ∀ id : OccurrenceId, atOrBelow x id.scope = true → u.slots.heldMap[id]? = s.slots.heldMap[id]?

/-- `t` holds what `s` does, less items, reservations and held entries. -/
structure Fewer (s t : State) : Prop where
  scopes : t.scopeMap = s.scopeMap
  owners : t.owners = s.owners
  issuing : t.issuing = s.issuing
  instance_ : t.instanceId = s.instanceId
  items : ∀ (key : ItemKey) item, t.openItems[key]? = some item → s.openItems[key]? = some item
  records : ∀ (id : OccurrenceId) o, t.occurrenceMap[id]? = some o → s.occurrenceMap[id]? = some o
  held : ∀ (id : OccurrenceId) entry, t.slots.heldMap[id]? = some entry → s.slots.heldMap[id]? = some entry

theorem Fewer.refl (s : State) : Fewer s s := ⟨rfl, rfl, rfl, rfl, fun _ _ => id, fun _ _ => id, fun _ _ => id⟩

theorem Fewer.trans (one : Fewer s t) (two : Fewer t u) : Fewer s u :=
  ⟨two.scopes.trans one.scopes, two.owners.trans one.owners, two.issuing.trans one.issuing, two.instance_.trans one.instance_, fun k i found => one.items k i (two.items k i found),
    fun k i found => one.records k i (two.records k i found), fun k i found => one.held k i (two.held k i found)⟩

theorem Fewer.withdrawn {x : ScopeOccurrenceId} (fewer : Fewer s t) {c : Cell} (written : Withdrawn x t c) : Withdrawn x s c := by
  cases written with
  | held inside found => exact .held inside (fewer.held _ _ found)
  | scanned inside found hit => exact .scanned inside (fewer.held _ _ found) hit
  | idled => rw [fewer.issuing]; exact .idled

theorem Fewer.writes {a : Area} (fewer : Fewer s t) {c : Cell} (written : WipeWrites a t c) : WipeWrites a s c := by
  cases written with
  | running => exact .running
  | idled => rw [fewer.issuing]; exact .idled
  | item found inside => exact .item (fewer.items _ _ found) inside
  | itemsWhere found inside hit => exact .itemsWhere (fewer.items _ _ found) inside hit
  | attached found inside hangs => exact .attached (fewer.items _ _ found) inside hangs
  | hosted hosts written => exact .hosted hosts ((disarm_fewer fewer.scopes fewer.issuing fewer.instance_ fewer.items fewer.records).1 _ written)
  | held region written => exact .held region (fewer.withdrawn written)

/-! ## Steps that compose -/

/-- `op`, run from `t` in the middle of a withdrawal that began in `s`, touches no more than that withdrawal and leaves two alike states alike. -/
structure Step (ctx : Ctx) (a : Area) (s : State) (op : State → State) (t : State) : Prop where
  runs : Runs (Alike ctx a t) (fun u => .ok (op u, ())) (wipeCells a s) t
  keeps : ∀ u, Alike ctx a t u → (∀ c, (wipeCells a s).reads c → c.Agree t u) → Alike ctx a (op t) (op u)
  fewer : Fewer t (op t)

theorem step_id {a : Area} : Step ctx a s id t :=
  ⟨runs_answer wipe_covers (q := fun _ => ()) fun _ _ _ => rfl, fun _ held _ => held, .refl t⟩

theorem Step.next {a : Area} {op op' : State → State} (one : Step ctx a s op t) (at_ : Alike ctx a t t) (two : Step ctx a s op' (op t)) : Step ctx a s (fun u => op' (op u)) t where
  runs := (Runs.next (Then := Alike ctx a (op t)) (g := fun _ u => .ok (op' u, ())) wipe_covers one.runs at_ (fun _ _ ran => by cases ran; exact two.runs)
    fun u _ _ held agree ran => by cases ran; exact one.keeps u held agree).map id fun _ => rfl
  keeps u held agree := two.keeps _ (one.keeps u held agree) fun c read => runs_carries one.runs held agree (wipe_plain read) (agree c read)
  fewer := one.fewer.trans two.fewer

theorem Step.after {a : Area} {op : State → State} (one : Step ctx a s op t) (at_ : Alike ctx a t t) : Alike ctx a (op t) (op t) := one.keeps t at_ fun c _ => .refl c t

/-- A step that is `op` wherever the two states agree on what it reads. -/
theorem Step.congr {a : Area} {op op' : State → State} (one : Step ctx a s op t) (at_ : Alike ctx a t t)
    (same : ∀ u, Alike ctx a t u → (∀ c, (wipeCells a s).reads c → c.Agree t u) → op' u = op u) : Step ctx a s op' t := by
  have here := same t at_ fun c _ => .refl c t
  exact ⟨⟨one.runs.located.congr at_ fun u held agree => by rw [same u held agree], fun _ _ _ _ failed => by cases failed⟩,
    fun u held agree => by rw [here, same u held agree]; exact one.keeps u held agree, by rw [here]; exact one.fewer⟩

theorem step_fold {β : Type} {a : Area} {op : β → State → State} : ∀ (l : List β) {t : State}, Alike ctx a t t → Fewer s t →
    (∀ b ∈ l, ∀ t, Alike ctx a t t → Fewer s t → Step ctx a s (op b) t) → Step ctx a s (fun u => l.foldl (fun u b => op b u) u) t
  | [], _, _, _, _ => step_id
  | b :: rest, t, at_, fewer, each => by
    have one := each b (.head _) t at_ fewer
    exact one.next at_ (step_fold rest (one.after at_) (fewer.trans one.fewer) fun b inside => each b (.tail _ inside))

/-! ## The operations -/

/-- An operation that closes the open items whose keys `p` picks. -/
structure Picks (ctx : Ctx) (op : State → State) (p : ItemKey → Bool) (gone : State → List OpenItem) : Prop where
  closes : ∀ {u}, WellFormed ctx.program u → Closes op gone u
  mem : ∀ {u}, WellFormed ctx.program u → ∀ item, item ∈ gone u ↔ u.openItems[item.id]? = some item ∧ p item.id = true
  seen : ∀ {t u}, WellFormed ctx.program t → WellFormed ctx.program u → (∀ key, p key = true → u.openItems[key]? = t.openItems[key]?) → gone u = gone t

theorem Picks.step {a : Area} {op : State → State} {p : ItemKey → Bool} {gone : State → List OpenItem} (picks : Picks ctx op p gone) (within : ∀ key, p key = true → a.closes key)
    (at_ : Alike ctx a t t) (fewer : Fewer s t) (keeps : ∀ u, Alike ctx a t u → WellFormed ctx.program (op u)) : Step ctx a s op t := by
  have same : ∀ u, Alike ctx a t u → gone u = gone t := fun u held => picks.seen at_.formed held.formed fun key hit => held.items key (within key hit)
  have stored : ∀ u, Alike ctx a t u → ∀ key : ItemKey, (op u).openItems[key]? = (u.openItems[key]?).filter fun _ => !(gone t).any (·.id == key) := fun u held key => by
    obtain ⟨⟨_, _, _, _, made⟩, _⟩ := picks.closes held.formed
    rw [made, same u held]
    simp only [Std.ExtTreeMap.getElem?_filter']
  refine ⟨closes_runs wipe_covers at_ (fun u held => picks.closes held.formed) (fun u held _ => same u held) (.own .running (fun h => h)) ?_ fun item inside => ?_, fun u held _ => ?_, ?_⟩
  · have : WipeWrites a s (.idled t.issuing) := by rw [fewer.issuing]; exact .idled
    exact ⟨.own this (fun h => h), this⟩
  · obtain ⟨found, hit⟩ := (picks.mem at_.formed item).mp inside
    have stands := fewer.items _ _ found
    exact ⟨.item stands (within _ hit), fun p picked => .itemsWhere stands (within _ hit) picked, fun host hangs => .attached stands (within _ hit) hangs⟩
  · have slots : ∀ u, Alike ctx a t u → (op u).slots = u.slots := fun u held => by obtain ⟨⟨_, _, _, _, made⟩, _⟩ := picks.closes held.formed; rw [made]
    exact ⟨keeps u held, by rw [slots u held]; exact held.runless, fun key inside => by rw [stored u held, stored t at_, held.items key inside], fun x region id inside => by
      rw [slots u held, slots t at_]; exact held.held x region id inside⟩
  · have items := stored t at_
    obtain ⟨⟨_, _, _, _, made⟩, _⟩ := picks.closes at_.formed
    refine ⟨by rw [made], by rw [made], by rw [made], by rw [made], fun key item found => ?_, fun id o found => by rw [made] at found; exact found, fun id o found => by rw [made] at found; exact found⟩
    rw [items] at found
    exact (Option.filter_eq_some_iff.mp found).1

theorem closeItem_picks (id : ItemKey) : Picks ctx (·.closeItem id) (· == id) fun u => (u.openItems[id]?).toList where
  closes formed := closeItem_closes formed.distinct.items id
  mem formed item := by
    rw [Option.mem_toList]
    refine ⟨fun found => ?_, fun ⟨found, same⟩ => ?_⟩
    · have keyed := formed.distinct.items _ _ found
      exact ⟨by rw [keyed]; exact found, by rw [keyed]; exact beq_self_eq_true id⟩
    · rw [← eq_of_beq same]; exact found
  seen _ _ same := by rw [same id (beq_self_eq_true id)]

/-- The open items whose keys `p` picks, listed, where two states hold the same under those keys. -/
theorem picked_seen {p : ItemKey → Bool} (keyed : KeyedBy t.openItems) (keyed' : KeyedBy u.openItems) (same : ∀ key, p key = true → u.openItems[key]? = t.openItems[key]?) :
    (itemList u.openItems).filter (p ·.id) = (itemList t.openItems).filter (p ·.id) := by
  rw [itemList_filter, itemList_filter]
  refine congrArg itemList (Std.ExtTreeMap.ext_getElem? fun key => ?_)
  have by_key : ∀ {m : OpenItems}, KeyedBy m → (m.filter fun _ item => p item.id)[key]? = if p key = true then m[key]? else none := fun {m} keyed => by
    rw [Std.ExtTreeMap.getElem?_filter']
    cases found : m[key]? with
    | none => simp
    | some item => rw [Option.filter, keyed _ _ found]
  rw [by_key keyed, by_key keyed']
  split
  · exact same key ‹_›
  · rfl

theorem closeOwn_picks (id : OccurrenceId) : Picks ctx (·.closeOwnItems id) (·.occurrence == id) fun u => (itemList u.openItems).filter (·.id.occurrence == id) where
  closes formed := closeOwnItems_closes formed.distinct.items id
  mem formed item := by rw [List.mem_filter, mem_itemList_keyed formed.distinct.items]
  seen formed formed' same := picked_seen (p := fun key => key.occurrence == id) formed.distinct.items formed'.distinct.items same

/-- An open item lies within `x` where its key does. -/
theorem item_within (formed : WellFormed ctx.program u) (x : ScopeOccurrenceId) {item : OpenItem} (member : item ∈ itemList u.openItems) :
    (u.inside x).contains item.scope = atOrBelow x item.id.occurrence.scope := by
  obtain ⟨waited, present, named, _, lies⟩ := formed.owned.itemOccurrences _ member
  have stands := scopeMap_of_ids formed.distinct (formed.owned.occurrenceScopes _ present)
  rw [formed.rangeKeyed.itemScopes _ member, ← insideHas_inside, insideHas_def, atOrBelow_def, ← lies, Std.ExtTreeMap.contains_eq_isSome_getElem?,
    Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stands, Bool.and_true]

theorem withdrawInside_picks (x : ScopeOccurrenceId) : Picks ctx (·.withdrawInside x) (fun key => atOrBelow x key.occurrence.scope) (·.itemsInside x) := by
  have listed : ∀ {u}, WellFormed ctx.program u → u.itemsInside x = (itemList u.openItems).filter fun item => atOrBelow x item.id.occurrence.scope := fun formed => by
    rw [itemsInside_eq formed.rangeKeyed]
    exact List.filter_congr fun item member => item_within formed x member
  refine ⟨fun formed => withdrawInside_closes formed.rangeKeyed x, fun formed item => ?_, fun formed formed' same => ?_⟩
  · rw [listed formed, List.mem_filter, mem_itemList_keyed formed.distinct.items]
  · rw [listed formed, listed formed']
    exact picked_seen (p := fun key => atOrBelow x key.occurrence.scope) formed.distinct.items formed'.distinct.items same

theorem withdrawInside_wellFormed (formed : WellFormed ctx.program u) (x : ScopeOccurrenceId) : WellFormed ctx.program (u.withdrawInside x) := by
  rw [withdrawInside_eq_of formed.rangeKeyed]
  exact formed.narrow {
      scopeMap := rfl, scopeOrdinals := rfl, occurrenceMap := rfl, activations := rfl, occurrenceOrdinals := rfl, instances := instanceOf_congr rfl rfl,
      recorded := id, items := .filter _, tokens := .refl _, signals := .refl _, starts := fun _ => id, slots := .same rfl, issued := rfl, issuing := rfl, issueNext := rfl,
      attached := fun _ => by have a := withdrawInside_attached formed.rangeKeyed formed.attached x; rw [withdrawInside_eq_of formed.rangeKeyed] at a; exact a,
      elements := fun _ => by have a := withdrawInside_elements formed.rangeKeyed formed.elements x; rw [withdrawInside_eq_of formed.rangeKeyed] at a; exact a } rfl formed.startedOnce
    (by have b := withdrawInside_busy formed.busy formed.rangeKeyed x; rw [withdrawInside_eq_of formed.rangeKeyed] at b; exact b)
    (by have r := withdrawInside_reach formed.reach formed.rangeKeyed x; rw [withdrawInside_eq_of formed.rangeKeyed] at r; exact r)

theorem withdrawInside_step {a : Area} {x : ScopeOccurrenceId} (region : a.region x) (at_ : Alike ctx a t t) (fewer : Fewer s t) : Step ctx a s (·.withdrawInside x) t :=
  (withdrawInside_picks x).step (fun _ inside => .inr ⟨x, region, inside⟩) at_ fewer fun _ held => withdrawInside_wellFormed held.formed x

theorem closeOwn_step {a : Area} {id : OccurrenceId} (own : ∀ key : ItemKey, key.occurrence = id → a.own key) (at_ : Alike ctx a t t) (fewer : Fewer s t) : Step ctx a s (·.closeOwnItems id) t :=
  (closeOwn_picks id).step (fun key same => .inl (own key (eq_of_beq same))) at_ fewer fun _ held => closeOwnItems_wellFormed held.formed id

theorem closeItem_step {a : Area} {item : OpenItem} (own : a.closes item.id) (stands : t.openItems[item.id]? = some item) (at_ : Alike ctx a t t) (fewer : Fewer s t) : Step ctx a s (·.closeItem item.id) t :=
  (closeItem_picks item.id).step (fun key same => eq_of_beq same ▸ own) at_ fewer fun _ held => closeItem_formed ⟨held.formed, (held.items _ own).trans stands⟩

theorem disarm_step {a : Area} {host : OccurrenceId} (hosts : a.host host) (at_ : Alike ctx a t t) (fewer : Fewer s t) : Step ctx a s (·.disarm host) t := by
  have indexed : ∀ {u}, WellFormed ctx.program u → Indexed u := fun formed => ⟨formed.rangeKeyed, formed.attached⟩
  have less := disarm_fewer (gateway := host) fewer.scopes fewer.issuing fewer.instance_ fewer.items fewer.records
  have slots : ∀ u : State, (u.disarm host).slots = u.slots := fun u => by rw [disarm_def]
  refine ⟨⟨((disarm_local (indexed at_.formed)).weaken fun u held => indexed held.formed).widen (fun c read => .hosted hosts (less.2 c read)) (fun c written => .hosted hosts (less.1 c written))
    fun c written keyed => .inr (wipe_covers c written keyed), fun _ _ _ _ failed => by cases failed⟩, fun u held _ => ?_, ?_⟩
  · refine ⟨disarm_wellFormed held.formed host, by rw [slots]; exact held.runless, fun key inside => ?_, fun x region id inside => by rw [slots, slots]; exact held.held x region id inside⟩
    rw [K5bContests.disarm_stored held.formed.rangeKeyed held.formed.attached, K5bContests.disarm_stored at_.formed.rangeKeyed at_.formed.attached, held.items key inside]
  · refine ⟨by rw [disarm_def], by rw [disarm_def], by rw [disarm_def], by rw [disarm_def], fun key item found => ?_, fun id o found => ?_, fun id o found => by rw [slots] at found; exact found⟩
    · rw [K5bContests.disarm_stored at_.formed.rangeKeyed at_.formed.attached] at found
      exact (Option.filter_eq_some_iff.mp found).1
    · rcases disarm_record at_.formed.rangeKeyed at_.formed.attached host id with same | ⟨gone, _⟩
      · rw [same] at found; exact found
      · rw [gone] at found; cases found

theorem withdrawHeld_step {a : Area} {x : ScopeOccurrenceId} (region : a.region x) (at_ : Alike ctx a t t) (fewer : Fewer s t) : Step ctx a s (·.withdrawHeld x) t := by
  have enactable : ∀ {u}, Alike ctx a t u → Enactable ctx (some x) t u := fun held => ⟨held.formed, held.runless, fun y same => by cases same; exact held.held x region⟩
  have one := (dropping_runs (op := (·.withdrawHeld x)) (enactable at_) fun u held => ⟨_, _, _, withdrawHeld_eq_of held.formed.rangeKeyed.held x⟩).widen (G := wipeCells a s)
    (fun c read => read.elim (fun same => same ▸ .own .running (fun h => h)) fun ⟨y, same, written, keyed⟩ => by cases same; exact .own (.held region (fewer.withdrawn written)) keyed)
    (fun c written => written.elim (fun same => same ▸ .running) fun ⟨y, same, written⟩ => by cases same; exact .held region (fewer.withdrawn written)) wipe_covers
  have stored : ∀ {u}, WellFormed ctx.program u → ∀ id : OccurrenceId, (u.withdrawHeld x).slots.heldMap[id]? = if atOrBelow x id.scope = true then none else u.slots.heldMap[id]? := fun {u} formed id => by
    rw [withdrawHeld_eq_of formed.rangeKeyed.held]
    simp only [Std.ExtTreeMap.getElem?_filter']
    cases found : u.slots.heldMap[id]? with
    | none => simp
    | some entry => rw [Option.filter, held_within formed found]; cases atOrBelow x id.scope <;> rfl
  have rest : ∀ {u}, WellFormed ctx.program u → (u.withdrawHeld x).openItems = u.openItems ∧ (u.withdrawHeld x).slots.compensation = u.slots.compensation := fun formed => by
    rw [withdrawHeld_eq_of formed.rangeKeyed.held]; exact ⟨rfl, rfl⟩
  refine ⟨⟨fun u held agree => one.located u (enactable held) agree, fun u held agree => one.fails u (enactable held) agree⟩, fun u held _ => ?_, ?_⟩
  · refine ⟨withdrawHeld_wellFormed held.formed x, by rw [(rest held.formed).2]; exact held.runless, fun key inside => by rw [(rest held.formed).1, (rest at_.formed).1]; exact held.items key inside,
      fun y region' id inside => by rw [stored held.formed, stored at_.formed, held.held y region' id inside]⟩
  · have made := withdrawHeld_eq_of at_.formed.rangeKeyed.held x
    refine ⟨by rw [made], by rw [made], by rw [made], by rw [made], fun key item found => by rw [made] at found; exact found, fun id o found => by rw [made] at found; exact found, fun id entry found => ?_⟩
    rw [stored at_.formed] at found
    split at found
    · cases found
    · exact found

/-! ## An interrupted host -/

/-- What the area says of an interrupted host: it is one, with what waits for it and what it owns. -/
structure Hosted (a : Area) (s : State) (host : OccurrenceId) : Prop where
  marked : a.host host
  own : ∀ key : ItemKey, key.occurrence = host → a.own key
  region : ∀ x, x ∈ s.owners.getD host ∅ → a.region x
  owners : a.asks (.owners host)

/-- The index names just the scope occurrences an occurrence owns, so finding them reads no entry. -/
theorem owned_ids (formed : WellFormed ctx.program u) (host : OccurrenceId) : (u.ownedBy host).map (·.id) = (u.owners.getD host ∅).keys := by
  have kept : ∀ {f : ScopeOccurrenceId → Option ScopeOccurrenceId} (l : List ScopeOccurrenceId), (∀ x ∈ l, f x = some x) → l.filterMap f = l := fun {f} l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons x rest ih => exact fun each => by rw [List.filterMap_cons, each x (.head _), ih fun y inside => each y (.tail _ inside)]
  simp only [State.ownedBy, ownedIn, List.map_filterMap]
  refine kept _ fun x inside => ?_
  have owned := (formed.owners.members _ _).mp (Std.ExtTreeMap.mem_keys.mp inside)
  unfold ownerIn at owned
  obtain ⟨entry, found, named⟩ := Option.bind_eq_some_iff.mp owned
  simp [found, named, Option.filter, formed.distinct.scopesKeyed _ _ found]

theorem owned_same {a : Area} {host : OccurrenceId} (hosted : Hosted a s host) (at_ : Alike ctx a t t) (held : Alike ctx a t u) (agree : ∀ c, (wipeCells a s).reads c → c.Agree t u) :
    (u.ownedBy host).map (·.id) = (t.ownedBy host).map (·.id) := by
  have index := agree _ (.asks hosted.owners)
  simp only [Cell.Agree] at index
  rw [owned_ids held.formed, owned_ids at_.formed, Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getD_eq_getD_getElem?, index]

theorem owned_region {a : Area} {host : OccurrenceId} (hosted : Hosted a s host) (fewer : Fewer s t) (formed : WellFormed ctx.program t) {x : ScopeOccurrenceId} (listed : x ∈ (t.ownedBy host).map (·.id)) :
    a.region x := by
  rw [owned_ids formed, Std.ExtTreeMap.mem_keys, fewer.owners] at listed
  exact hosted.region x listed

theorem withdrawOccurrence_step {a : Area} {host : OccurrenceId} (hosted : Hosted a s host) (at_ : Alike ctx a t t) (fewer : Fewer s t) : Step ctx a s (·.withdrawOccurrence host) t := by
  have one := closeOwn_step hosted.own at_ fewer
  have two := one.next at_ (disarm_step hosted.marked (one.after at_) (fewer.trans one.fewer))
  have three := two.next at_ (step_fold (op := fun (x : ScopeOccurrenceId) (u : State) => u.withdrawInside x) ((t.ownedBy host).map (·.id)) (two.after at_) (fewer.trans two.fewer) fun x listed _ at_' fewer' =>
    withdrawInside_step (owned_region hosted fewer at_.formed listed) at_' fewer')
  exact three.congr at_ fun u held agree => by rw [withdrawOccurrence_def, ← owned_same hosted at_ held agree, List.foldl_map]

theorem withdrawHeldOf_step {a : Area} {host : OccurrenceId} (hosted : Hosted a s host) (at_ : Alike ctx a t t) (fewer : Fewer s t) : Step ctx a s (·.withdrawHeldOf host) t :=
  (step_fold (op := fun (x : ScopeOccurrenceId) (u : State) => u.withdrawHeld x) ((t.ownedBy host).map (·.id)) at_ fewer fun x listed _ at_' fewer' =>
    withdrawHeld_step (owned_region hosted fewer at_.formed listed) at_' fewer').congr at_ fun u held agree => by rw [withdrawHeldOf_def, ← owned_same hosted at_ held agree, List.foldl_map]

/-- **Withdrawing an interrupted host is local**, with all it owns. -/
theorem interrupted_step {a : Area} {host : OccurrenceId} (hosted : Hosted a s host) (at_ : Alike ctx a t t) (fewer : Fewer s t) :
    Step ctx a s (fun u => (u.withdrawOccurrence host).withdrawHeldOf host) t :=
  let one := withdrawOccurrence_step hosted at_ fewer
  one.next at_ (withdrawHeldOf_step hosted (one.after at_) (fewer.trans one.fewer))

/-! ## The scope occurrence an Event Sub-Process interrupts -/

/-- **Withdrawing inside an interrupted scope occurrence is local**, with the boundaries of the Sub-Process that owns it. -/
theorem cleared_step {a : Area} {x : ScopeOccurrenceId} (region : a.region x) (asks : a.asks (.scope x)) (hosts : ∀ host, hostAt s x = some host → a.host host) (at_ : Alike ctx a t t) (fewer : Fewer s t) :
    Step ctx a s (fun u => ((u.withdrawHost x).withdrawInside x).withdrawHeld x) t := by
  have entry_ : hostAt t x = hostAt s x := hostAt_seen (by simp only [Cell.Agree, fewer.scopes])
  have one : Step ctx a s (·.withdrawHost x) t := by
    cases host : hostAt s x with
    | none => exact step_id.congr at_ fun u held agree => by rw [withdrawHost_at, hostAt_seen (agree _ (.asks asks)), entry_, host]; rfl
    | some host' => exact (disarm_step (hosts _ host) at_ fewer).congr at_ fun u held agree => by rw [withdrawHost_at, hostAt_seen (agree _ (.asks asks)), entry_, host]
  have two := one.next at_ (withdrawInside_step region (one.after at_) (fewer.trans one.fewer))
  exact two.next at_ (withdrawHeld_step region (two.after at_) (fewer.trans two.fewer))

/-! ## What it does, told -/

/-- What a withdrawal asks of its unit: it ends each item it closes by its key, all that hangs on a host, and the work of each scope occurrence. -/
structure Wiping (ctx : Ctx) (v : UnitKey) (s : State) (effect : Effect) (a : Area) : Prop where
  own : ∀ (key : ItemKey) item, s.openItems[key]? = some item → a.own key → Ended (conditionReads ctx) ctx.program s effect item ∧ ∀ host, item.attachedTo = some host → a.host host
  hosts : ∀ host, a.host host → Parting ctx v s effect host
  regions : ∀ x, a.region x → Reaches ctx.program s effect x ∧ Ends (conditionReads ctx) s effect x
  asks : ∀ c, a.asks c → Read (conditionReads ctx) ctx.program v s effect c

theorem wipe_told (formed : WellFormed ctx.program s) (issuing : s.issuing = v) {effect : Effect} {a : Area} (does : Wiping ctx v s effect a) :
    Told (conditionReads ctx) ctx.program v s effect (wipeCells a s) := by
  have attached : ∀ {host}, a.host host → Wrote (conditionReads ctx) ctx.program v s effect (.attached host) ∧ Read (conditionReads ctx) ctx.program v s effect (.attached host) := fun hosts =>
    let told := disarm_told formed issuing (does.hosts _ hosts)
    ⟨told.writes _ .attached, told.reads _ (.own .attached fun h => h)⟩
  have removed : ∀ {x c}, a.region x → c ≠ .idled s.issuing → c ≠ .parkedBy s.issuing → Clears x s c → Wrote (conditionReads ctx) ctx.program v s effect c :=
    fun region idled parked clears => .removed (does.regions _ region).1 (does.regions _ region).2 idled parked clears
  have removing : ∀ {x c}, a.region x → ¬ c.Scan → c ≠ .idled s.issuing → c ≠ .parkedBy s.issuing → Clears x s c → Read (conditionReads ctx) ctx.program v s effect c :=
    fun region keyed idled parked clears => .removing (does.regions _ region).1 (does.regions _ region).2 keyed idled parked clears
  refine ⟨fun c written => ?_, fun c read => ?_⟩
  · cases written with
    | running => exact .own .running
    | idled => rw [issuing]; exact .own .idled
    | item found inside =>
      rcases inside with own | ⟨x, region, inside⟩
      · exact .gone (does.own _ _ found own).1 (by rw [formed.distinct.items _ _ found])
      · exact removed region (fun h => by cases h) (fun h => by cases h) (.item inside found)
    | itemsWhere found inside hit =>
      rcases inside with own | ⟨x, region, inside⟩
      · exact .closed (does.own _ _ found own).1 hit
      · exact removed region (fun h => by cases h) (fun h => by cases h) (.itemsWhere inside found hit)
    | attached found inside hangs =>
      rcases inside with own | ⟨x, region, inside⟩
      · exact (attached ((does.own _ _ found own).2 _ hangs)).1
      · exact removed region (fun h => by cases h) (fun h => by cases h) (.attached inside found hangs)
    | hosted hosts written => exact (disarm_told formed issuing (does.hosts _ hosts)).writes c written
    | held region written =>
      by_cases idled : c = .idled s.issuing
      · subst idled; rw [issuing]; exact .own .idled
      · exact removed region idled (fun same => by subst same; cases written) written.clears
  · cases read with
    | asks asked => exact does.asks c asked
    | hosted hosts read => exact (disarm_told formed issuing (does.hosts _ hosts)).reads c read
    | own written keyed =>
      cases written with
      | running => exact .own .running
      | idled => rw [issuing]; exact .own .idled
      | item found inside =>
        rcases inside with own | ⟨x, region, inside⟩
        · exact .gone (does.own _ _ found own).1 (by rw [formed.distinct.items _ _ found])
        · exact removing region keyed (fun h => by cases h) (fun h => by cases h) (.item inside found)
      | itemsWhere => exact absurd trivial keyed
      | attached found inside hangs =>
        rcases inside with own | ⟨x, region, inside⟩
        · exact (attached ((does.own _ _ found own).2 _ hangs)).2
        · exact removing region keyed (fun h => by cases h) (fun h => by cases h) (.attached inside found hangs)
      | hosted hosts written => exact (disarm_told formed issuing (does.hosts _ hosts)).reads c (.own written keyed)
      | held region written =>
        by_cases idled : c = .idled s.issuing
        · subst idled; rw [issuing]; exact .own .idled
        · exact removing region keyed idled (fun same => by subst same; cases written) written.clears

end K5bWipes

#print axioms K5bWipes.interrupted_step
#print axioms K5bWipes.cleared_step
#print axioms K5bWipes.wipe_told
