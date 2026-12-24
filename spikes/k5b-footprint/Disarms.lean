module

public import Enters
public import EqualClear
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.Removal
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.IL.Footprint
import all Kernel.Laws.IL.Reads

/-! Scratch (K5b Q3, second half): a completing occurrence ends what hangs on it (`Hooks.leave`). An earlier unit armed most of it, so the
unit tells it item by item: one it takes, or one it opened itself, and the index entry of the host as the one that ends them all. -/

@[expose] public section

namespace K5bDisarms

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bWrites K5bWaking K5bEnters
open Kernel.Laws.State hiding ordered HangsOn
open Kernel.Laws.Flow (WorkUnit Walked Acts Stops VisitFootprint Lifetime)
open Kernel.Feature.Subscriptions (conditionOf?)
open K5bAccuracy (Wired)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s : State} {v : UnitKey} {host : OccurrenceId}

/-! ## The step -/

/-- `item` stands and hangs on `host`. -/
def Hung (host : OccurrenceId) (s : State) (item : OpenItem) : Prop := s.openItems[item.id]? = some item ∧ item.attachedTo = some host

/-- What ending all that hangs on `host` writes. -/
inductive DisarmWrites (host : OccurrenceId) (s : State) : Cell → Prop where
  | idled : DisarmWrites host s (.idled s.issuing)
  | attached : DisarmWrites host s (.attached host)
  | item {item} : Hung host s item → DisarmWrites host s (.item item.id)
  | itemsWhere {item} {p : OpenItem → Bool} : Hung host s item → p item = true → DisarmWrites host s (.itemsWhere p)
  | record {item} : Hung host s item → DisarmWrites host s (.record item.id.occurrence)
  | itemOrdinal {item} : Hung host s item → DisarmWrites host s (.itemOrdinal item.id.occurrence)
  | ref {item occurrence} : Hung host s item → s.occurrenceMap[item.id.occurrence]? = some occurrence → DisarmWrites host s (.ref (key s occurrence))

/-- What it reads: those entries, and what names the reservations it withdraws. -/
inductive DisarmReads (host : OccurrenceId) (s : State) : Cell → Prop where
  | own {c} : DisarmWrites host s c → ¬ c.Scan → DisarmReads host s c
  | running : DisarmReads host s .running
  | chain {item occurrence x} : Hung host s item → s.occurrenceMap[item.id.occurrence]? = some occurrence → Above occurrence.scope x → DisarmReads host s (.scope x)
  | instanceId : DisarmReads host s .instanceId

theorem picks_congr {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: rest, same => by
    rw [List.filterMap_cons, List.filterMap_cons, same a (.head _), picks_congr fun b inside => same b (.tail _ inside)]

/-- What a state a host is disarmed in holds: its items keyed and indexed by the host they hang on. -/
def Indexed (s : State) : Prop := RangeKeyed s ∧ AttachedIndexed s

theorem mem_attachedItems (at_ : Indexed s) {item : OpenItem} : item ∈ s.attachedItems host ↔ Hung host s item := by
  rw [Laws.State.attachedItems_eq at_.2, List.mem_filter, mem_itemList, beq_iff_eq]
  exact and_congr_left fun _ => ⟨fun ⟨_, found⟩ => (at_.1.items _ _ found) ▸ found, fun found => ⟨_, found⟩⟩

theorem disarm_local (at_ : Indexed s) : LocalAt Indexed (fun u => .ok (u.disarm host, ())) ⟨DisarmReads host s, DisarmWrites host s⟩ s := by
  refine LocalAt.step (w := fun t : State => (t.disarm host, ())) (fun _ written keyed => .own written keyed) fun s' at' agree => ⟨rfl, fun c => ?_⟩
  have run := agree _ .running
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, -⟩ := run
  have index := agree _ (.own .attached (fun h => h))
  simp only [Cell.Agree] at index
  have items : s'.attachedItems host = s.attachedItems host := by
    unfold State.attachedItems itemsIn
    rw [Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getD_eq_getD_getElem?, index]
    refine picks_congr fun key inside => ?_
    have member : key ∈ (s.attached[host]?).getD ∅ := Std.ExtTreeMap.mem_keys.mp inside
    rw [← Std.ExtTreeMap.getD_eq_getD_getElem?] at member
    obtain ⟨item, found, named⟩ := Option.bind_eq_some_iff.mp ((at_.2.members host key).mp member)
    have keyed := at_.1.items _ _ found
    have := agree _ (.own (.item (item := item) ⟨by rw [keyed]; exact found, named⟩) (fun h => h))
    simp only [Cell.Agree, keyed] at this
    rw [this]
  have records : ∀ item ∈ s.attachedItems host, s'.occurrenceMap[item.id.occurrence]? = s.occurrenceMap[item.id.occurrence]? := fun item inside =>
    agree _ (.own (.record ((mem_attachedItems at_).mp inside)) (fun h => h))
  have drops : ((s'.attachedItems host).filterMap fun item => ((s'.occurrenceMap[item.id.occurrence]?).filter (!·.begun)).map fun _ => item.id.occurrence) =
      (s.attachedItems host).filterMap fun item => ((s.occurrenceMap[item.id.occurrence]?).filter (!·.begun)).map fun _ => item.id.occurrence := by
    rw [items]
    exact picks_congr fun item inside => by rw [records item inside]
  have dropped : ∀ id ∈ (s.attachedItems host).filterMap (fun item => ((s.occurrenceMap[item.id.occurrence]?).filter (!·.begun)).map fun _ => item.id.occurrence),
      ∃ item occurrence, Hung host s item ∧ item.id.occurrence = id ∧ s.occurrenceMap[id]? = some occurrence := fun id inside => by
    obtain ⟨item, among, made⟩ := List.mem_filterMap.mp inside
    obtain ⟨occurrence, stands, rfl⟩ := Option.map_eq_some_iff.mp made
    exact ⟨item, occurrence, (mem_attachedItems at_).mp among, rfl, (Option.filter_eq_some_iff.mp stands).1⟩
  dsimp only
  rw [disarm_def, disarm_def, drops, items, r1]
  generalize gone : (s.attachedItems host).filterMap (fun item => ((s.occurrenceMap[item.id.occurrence]?).filter (!·.begun)).map fun _ => item.id.occurrence) = ids at dropped ⊢
  have erased : ∀ {ν : Type} (m m' : TreeMap OccurrenceId ν compare) (id : OccurrenceId), (m'[id]? = m[id]? → (ids.foldl (·.erase ·) m')[id]? = (ids.foldl (·.erase ·) m)[id]?) ∧
      ((∀ a ∈ ids, ¬ a = id) → (ids.foldl (·.erase ·) m)[id]? = m[id]?) := fun m m' id =>
    fold_entry (touches := fun a => a = id) (fun m m' a same => by simp only [Std.ExtTreeMap.getElem?_erase, same]) (fun m a apart => by simp [Std.ExtTreeMap.getElem?_erase, apart]) ids m m'
  cases c
  case item key =>
    have entry_ := fold_entry (k := key) (f := fun (cut : OpenItems) (item : OpenItem) => cut.erase item.id) (touches := fun item => item.id = key)
      (fun m m' a same => by simp only [Std.ExtTreeMap.getElem?_erase, same]) (fun m a apart => by simp [Std.ExtTreeMap.getElem?_erase, apart]) (s.attachedItems host)
    by_cases hit : ∃ item ∈ s.attachedItems host, item.id = key
    · obtain ⟨item, inside, rfl⟩ := hit
      have w := DisarmWrites.item ((mem_attachedItems at_).mp inside)
      exact .inl ⟨w, fun _ => (entry_ s.openItems s'.openItems).1 (agree _ (.own w (fun h => h)))⟩
    · have apart : ∀ item ∈ s.attachedItems host, ¬ item.id = key := fun item inside same => hit ⟨item, inside, same⟩
      exact .inr ⟨(entry_ s.openItems s.openItems).2 apart, (entry_ s'.openItems s'.openItems).2 apart⟩
  case itemsWhere p =>
    have cut : ∀ (m : OpenItems) (key : ItemKey), ((s.attachedItems host).foldl (fun cut item => cut.erase item.id) m)[key]? = if ∃ item ∈ s.attachedItems host, item.id = key then none else m[key]? := by
      intro m key
      induction s.attachedItems host generalizing m with
      | nil => simp
      | cons first rest ih =>
        rw [List.foldl_cons, ih]
        by_cases here : first.id = key
        · subst here; simp
        · by_cases there : ∃ item ∈ rest, item.id = key <;> simp [there, here, Std.ExtTreeMap.getElem?_erase]
    simp only [Cell.Agree]
    by_cases hit : ∃ item ∈ s.attachedItems host, p item = true
    · obtain ⟨item, inside, picked⟩ := hit
      refine .inl ⟨.itemsWhere ((mem_attachedItems at_).mp inside) picked, fun scan => Std.ExtTreeMap.ext_getElem? fun key => ?_⟩
      have same := congrArg (fun m : OpenItems => m[key]?) (scan trivial)
      simp only [Std.ExtTreeMap.getElem?_filter, cut] at same ⊢
      split <;> simp_all
    · have kept : ∀ t : State, (∀ item ∈ s.attachedItems host, t.openItems[item.id]? = some item) →
          (((s.attachedItems host).foldl (fun cut item => cut.erase item.id) t.openItems).filter fun _ item => p item) = t.openItems.filter fun _ item => p item := fun t stand => by
        refine Std.ExtTreeMap.ext_getElem? fun key => ?_
        simp only [Std.ExtTreeMap.getElem?_filter, cut]
        split
        · rename_i there
          obtain ⟨item, inside, rfl⟩ := there
          have no : p item = false := by simpa using fun picked => hit ⟨item, inside, picked⟩
          simp [stand item inside, Option.filter, no]
        · rfl
      exact .inr ⟨kept s fun item inside => ((mem_attachedItems at_).mp inside).1, kept s' fun item inside => ((mem_attachedItems at').mp (items ▸ inside)).1⟩
  case attached other =>
    have entry_ := fold_entry (k := other) (f := fun (index : ItemIndex OccurrenceId) (item : OpenItem) => itemsDrop index item.id item.attachedTo)
      (touches := fun item => item.attachedTo = some other) (fun _ _ _ same => itemsDrop_congr same) (fun _ _ apart => itemsDrop_other apart) (s.attachedItems host)
    by_cases same : host = other
    · subst same; exact .inl ⟨.attached, fun _ => (entry_ s.attached s'.attached).1 index⟩
    · have apart : ∀ item ∈ s.attachedItems host, ¬ item.attachedTo = some other := fun item inside named =>
        same (Option.some.inj (((mem_attachedItems at_).mp inside).2.symm.trans named))
      exact .inr ⟨(entry_ s.attached s.attached).2 apart, (entry_ s'.attached s'.attached).2 apart⟩
  case record id =>
    by_cases hit : id ∈ ids
    · obtain ⟨item, _, hung, rfl, _⟩ := dropped id hit
      have w := DisarmWrites.record hung
      exact .inl ⟨w, fun _ => (erased _ _ _).1 (agree _ (.own w (fun h => h)))⟩
    · have apart : ∀ a ∈ ids, ¬ a = id := fun a inside same => hit (same ▸ inside)
      exact .inr ⟨(erased _ s.occurrenceMap _).2 apart, (erased _ s.occurrenceMap _).2 apart⟩
  case itemOrdinal id =>
    by_cases hit : id ∈ ids
    · obtain ⟨item, _, hung, rfl, _⟩ := dropped id hit
      have w := DisarmWrites.itemOrdinal hung
      exact .inl ⟨w, fun _ => (erased _ _ _).1 (agree _ (.own w (fun h => h)))⟩
    · have apart : ∀ a ∈ ids, ¬ a = id := fun a inside same => hit (same ▸ inside)
      exact .inr ⟨(erased _ s.itemOrdinals _).2 apart, (erased _ s.itemOrdinals _).2 apart⟩
  case ref ref =>
    have named : ∀ id ∈ ids, ∀ occurrence, s.occurrenceMap[id]? = some occurrence → key s' occurrence = key s occurrence := fun id inside occurrence stands => by
      obtain ⟨item, _, hung, rfl, _⟩ := dropped id inside
      have place := instanceOf_seen (s := s) (s' := s') (base := occurrence.scope) (fun c seen => by
        cases seen with | scope above => exact agree _ (.chain hung stands above)) (agree _ .instanceId)
      simp only [key, place]
    have erases : ids.foldl s'.refsErase s'.refs = ids.foldl s.refsErase s'.refs := foldl_same fun id inside b => by
      obtain ⟨item, occurrence, hung, rfl, stands⟩ := dropped id inside
      have alike := agree _ (.own (.record hung) (fun h => h))
      simp only [Cell.Agree] at alike
      simp only [State.refsErase, alike, stands, keyOf_eq, named _ inside _ stands]
    simp only [Cell.Agree]
    rw [erases]
    have entry_ := fold_entry (k := ref) (f := s.refsErase) (touches := fun id => ∃ occurrence, s.occurrenceMap[id]? = some occurrence ∧ key s occurrence = ref)
      (fun m m' id same => by
        unfold State.refsErase
        split
        · simp only [Std.ExtTreeMap.getElem?_erase, same]
        · exact same)
      (fun m id apart => by
        unfold State.refsErase
        split
        · rename_i occurrence stands
          have : ¬ key s occurrence = ref := fun same => apart ⟨_, stands, same⟩
          rw [keyOf_eq]; simp [Std.ExtTreeMap.getElem?_erase, this]
        · rfl) ids
    by_cases hit : ∃ id ∈ ids, ∃ occurrence, s.occurrenceMap[id]? = some occurrence ∧ key s occurrence = ref
    · obtain ⟨id, inside, occurrence, stands, rfl⟩ := hit
      obtain ⟨item, _, hung, rfl, _⟩ := dropped id inside
      have w := DisarmWrites.ref hung stands
      exact .inl ⟨w, fun _ => (entry_ s.refs s'.refs).1 (agree _ (.own w (fun h => h)))⟩
    · have apart : ∀ id ∈ ids, ¬ ∃ occurrence, s.occurrenceMap[id]? = some occurrence ∧ key s occurrence = ref := fun id inside there => hit ⟨id, inside, there⟩
      exact .inr ⟨(entry_ s.refs s.refs).2 apart, (entry_ s'.refs s'.refs).2 apart⟩
  case idled unit =>
    by_cases same : s.issuing = unit
    · subst same
      exact .inl ⟨.idled, fun _ => idleReport_members (agree _ (.own .idled (fun h => h))) fun _ => Iff.rfl⟩
    · exact .inr ⟨idleReport_other _ _ same, idleReport_other _ _ same⟩
  case running => exact .inr ⟨rfl, by simp [Cell.Agree, runningOf, r1]⟩
  all_goals exact .inr ⟨rfl, rfl⟩

/-! ## What it does, told -/

/-- `item` is one the unit opened itself. -/
structure Made (ctx : Ctx) (v : UnitKey) (s : State) (effect : Effect) (item : OpenItem) : Prop where
  keyed : Of v item.id.ordinal
  numbered : Of v item.id.occurrence.ordinal
  activated : ∀ occurrence, s.occurrenceMap[item.id.occurrence]? = some occurrence → Of v occurrence.activation
  addressed : Addressed HangsOn ctx.program item
  hangs : ∃ id, HangsOn ctx.program item id ∧ effect.opens (.subscriptions id)
  minds : ∀ name, conditionReads ctx item.element name → ∀ scope, effect.reads (scope, name)

/-- The unit ends all that hangs on `host`, which is its own or whose subscriptions it takes: each item there is one it takes or one it opened. -/
structure Parting (ctx : Ctx) (v : UnitKey) (s : State) (effect : Effect) (host : OccurrenceId) : Prop where
  hosted : Mine ctx.program v s effect host ∨ Unhosts (conditionReads ctx) ctx.program s effect host
  placed : ∃ place, effect.places place ∧ place.scope ∈ s.scopeMap ∧ place.scope = host.scope
  each : ∀ item, Hung host s item → Made ctx v s effect item ∨ ∃ occurrence, Takes (conditionReads ctx) ctx.program s effect item occurrence

/-- What hangs on a host is reserved in the host's scope occurrence. -/
theorem hung_scope (formed : WellFormed ctx.program s) {item : OpenItem} (hung : Hung host s item) {occurrence : Occurrence}
    (stands : s.occurrenceMap[item.id.occurrence]? = some occurrence) : occurrence.scope = host.scope := by
  have member := mem_itemList.mpr ⟨_, hung.1⟩
  obtain ⟨owner, inside, named, _, scope⟩ := formed.owned.attachments _ member _ hung.2
  obtain ⟨waited, inside', named', _, scope'⟩ := formed.owned.itemOccurrences _ member
  have here := formed.owned.occurrenceKeys _ inside
  have there := formed.owned.occurrenceKeys _ inside'
  have own := formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, stands⟩)
  rw [formed.distinct.occurrencesKeyed _ _ stands] at own
  rw [named] at here
  rw [named'] at there
  rw [← own, there, scope', ← scope, ← here]

theorem disarm_told (formed : WellFormed ctx.program s) (issuing : s.issuing = v) {effect : Effect} (parting : Parting ctx v s effect host) :
    Told (conditionReads ctx) ctx.program v s effect ⟨DisarmReads host s, DisarmWrites host s⟩ := by
  obtain ⟨place, places, stands, same⟩ := parting.placed
  refine ⟨fun c written => ?_, fun c read => ?_⟩
  · cases written with
    | idled => rw [issuing]; exact .own .idled
    | attached => exact parting.hosted.elim (·.wrote .attached) fun ends => .unhosted ends rfl
    | item hung => exact (parting.each _ hung).elim (fun made => .own (.item made.keyed)) fun ⟨_, takes⟩ => .taken takes (fun h => h) .item
    | itemsWhere hung hit =>
      exact (parting.each _ hung).elim (fun made => .opened (.inl made.numbered) made.addressed made.hangs made.minds hit) fun ⟨_, takes⟩ => .closed takes.ended hit
    | record hung => exact (parting.each _ hung).elim (fun made => .own (.record made.numbered)) fun ⟨_, takes⟩ => .taken takes (fun h => h) .record
    | itemOrdinal hung => exact (parting.each _ hung).elim (fun made => .own (.itemOrdinal made.numbered)) fun ⟨_, takes⟩ => .taken takes (fun h => h) .itemOrdinal
    | ref hung found =>
      refine (parting.each _ hung).elim (fun made => .own (.ref (made.activated _ found))) fun ⟨_, takes⟩ => ?_
      obtain rfl := Option.some.inj (found.symm.trans takes.record)
      exact .taken takes (fun h => h) .ref
  · cases read with
    | running => exact .own .running
    | instanceId => exact .instanceId
    | chain hung found above => exact .placed places stands (.scope (by rw [same, ← hung_scope formed hung found]; exact above))
    | own written keyed =>
      cases written with
      | idled => rw [issuing]; exact .own .idled
      | attached => exact parting.hosted.elim (·.read .attached) fun ends => .unhosting ends .attached
      | item hung => exact (parting.each _ hung).elim (fun made => .own (.item made.keyed)) fun ⟨_, takes⟩ => .held takes .item
      | itemsWhere => exact absurd trivial keyed
      | record hung => exact (parting.each _ hung).elim (fun made => .own (.record made.numbered)) fun ⟨_, takes⟩ => .held takes .record
      | itemOrdinal hung => exact (parting.each _ hung).elim (fun made => .own (.itemOrdinal made.numbered)) fun ⟨_, takes⟩ => .held takes .itemOrdinal
      | ref hung found =>
        refine (parting.each _ hung).elim (fun made => .own (.ref (made.activated _ found))) fun ⟨_, takes⟩ => ?_
        obtain rfl := Option.some.inj (found.symm.trans takes.record)
        exact .held takes .ref

/-! ## `leave` -/

/-- `item` is a boundary of `owner` an earlier unit armed on the standing occurrence `host`: nothing but it uses its reservation. -/
structure Armed (ctx : Ctx) (owner : Element) (host : OccurrenceId) (s : State) (item : OpenItem) : Prop where
  site : item.site = .boundary host
  declared : ∃ envelope boundary, owner.envelope? = some envelope ∧ boundary ∈ envelope.boundaries ∧ subscription? ctx item.element = some boundary.subscription
  record : ∃ occurrence, s.occurrenceMap[item.id.occurrence]? = some occurrence
  addressed : Addressed UsedAt ctx.program item
  alone : ∀ (key : ItemKey) other, s.openItems[key]? = some other → key.occurrence = item.id.occurrence → key = item.id
  bare : ∀ (key : ItemKey) other, s.openItems[key]? = some other → other.attachedTo ≠ some item.id.occurrence
  unowning : ∀ (x : ScopeOccurrenceId) (entry : ScopeOccurrence), s.scopeMap[x]? = some entry → entry.occurrence ≠ some item.id.occurrence

/-- The effect goes on with the occurrence `host` of `owner` and ends its boundaries, reading every name their conditions read. -/
structure Completes (ctx : Ctx) (owner : Element) (host : Occurrence) (effect : Effect) : Prop where
  acts : effect.acts host.id
  places : effect.places ⟨host.scope, host.element⟩
  ends : owner.envelope?.isSome = true → effect.ends (.subscriptions owner.header.id)
  reads : ∀ {subscription trigger}, Laws.Flow.Held ctx.program false owner subscription → subscription.trigger.condition? = some trigger →
    ∀ name, Laws.IL.Holds (expressionReads trigger.condition) name → ∀ scope, effect.reads (scope, name)

/-- What completing an occurrence of `owner` does to what hangs on it. -/
def completingEffect (ctx : Ctx) (owner : Element) (host : Occurrence) : Effect where
  opens _ := False
  uses _ := False
  ends thing := thing = .subscriptions owner.header.id ∧ owner.envelope?.isSome = true
  reads cell := ∃ subscription trigger, Laws.Flow.Held ctx.program false owner subscription ∧ subscription.trigger.condition? = some trigger ∧
    Laws.IL.Holds (expressionReads trigger.condition) cell.2
  writes _ := False
  removes _ := False
  places := (· = ⟨host.scope, host.element⟩)
  acts := (· = host.id)

theorem completing_completes {owner : Element} {host : Occurrence} : Completes ctx owner host (completingEffect ctx owner host) :=
  ⟨rfl, rfl, fun held => ⟨rfl, held⟩, fun held condition _ holds _ => ⟨_, _, held, condition, holds⟩⟩

/-- **Every unit that runs the element through is charged with ending its boundaries**, whether the walk completes it or runs through it. -/
theorem completing_sound (edge : ctx.program.options.conditionalRetrigger = .edge) {owner : Element} {host : Occurrence}
    {bounded : Laws.Flow.Region → (Place → Prop) → Prop} {unit : WorkUnit} (acts : Acts ctx.program unit owner) :
    Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (completingEffect ctx owner host) where
  reads cell held := by
    obtain ⟨subscription, trigger, held, condition, holds⟩ := held
    have names : Laws.IL.Holds (conditionNames ctx.program.options.conditionalRetrigger false trigger) cell.2 := by rw [edge]; exact holds
    rcases acts with ⟨chain, walked⟩ | ⟨⟨chain, walked⟩, runs⟩
    · exact ⟨_, ⟨_, _, walked, .inr ⟨_, .inl (.completes held condition), rfl⟩⟩, names⟩
    · exact ⟨_, ⟨_, _, walked, .inr ⟨_, .inl (.runsThrough runs held condition), rfl⟩⟩, names⟩
  writes _ written := written.elim
  opens _ opened := opened.elim
  uses _ used := used.elim
  ends _ ended := by obtain ⟨rfl, held⟩ := ended; exact ⟨_, rfl, held, acts⟩
  withdraws _ removed := removed.elim

/-- `item` is a job or a Timer an earlier unit stood on an occurrence, which goes with it: a Signal's scheduled delivery on the catch or its
gateway (`Feature.Subscriptions.scheduleDelivery`), a User Task's timeout (`Feature.Work.openTimers`). No use names it, and its element
waits for no condition. -/
structure Riding (ctx : Ctx) (s : State) (item : OpenItem) : Prop where
  timed : item.kind.view.job.isSome = true ∨ item.kind.view.timer.isSome = true
  unnamed : ∀ id, ¬ UsedAt ctx.program item id
  calm : conditionOf? ctx item.element = none
  record : ∃ occurrence, s.occurrenceMap[item.id.occurrence]? = some occurrence
  alone : ∀ (key : ItemKey) other, s.openItems[key]? = some other → key.occurrence = item.id.occurrence → key = item.id
  bare : ∀ (key : ItemKey) other, s.openItems[key]? = some other → other.attachedTo ≠ some item.id.occurrence
  unowning : ∀ (x : ScopeOccurrenceId) (entry : ScopeOccurrence), s.scopeMap[x]? = some entry → entry.occurrence ≠ some item.id.occurrence

/-- The unit that goes on with the occurrence ends it. -/
theorem Riding.spends {effect : Effect} {item : OpenItem} (riding : Riding ctx s item) (hangs : item.attachedTo = some host) (acts : effect.acts host) :
    Spends (conditionReads ctx) ctx.program effect item :=
  .hung hangs riding.timed riding.unnamed (fun _ ⟨_, condition, _⟩ => by rw [riding.calm] at condition; cases condition) acts

theorem Riding.taken {effect : Effect} {item : OpenItem} (riding : Riding ctx s item) (hung : Hung host s item) (acts : effect.acts host)
    (placed : ∃ place, effect.places place ∧ place.scope = item.id.occurrence.scope) : ∃ occurrence, Takes (conditionReads ctx) ctx.program s effect item occurrence := by
  obtain ⟨occurrence, record⟩ := riding.record
  refine ⟨occurrence, hung.1, record, fun detail signal => ?_, riding.spends hung.2 acts, riding.alone, riding.unowning, placed, fun key other found at_ => absurd at_ (riding.bare key other found)⟩
  rw [unsignalled riding.timed] at signal; cases signal

/-- An armed boundary ends with the occurrence it hangs on. -/
theorem Armed.taken {owner : Element} {host : Occurrence} {effect : Effect} (covers : Completes ctx owner host effect) (named : host.id.element = owner.header.id)
    (formed : WellFormed ctx.program s) (seat : host.id.scope = host.scope) {item : OpenItem} (hung : Hung host.id s item) (armed : Armed ctx owner host.id s item) :
    ∃ occurrence, Takes (conditionReads ctx) ctx.program s effect item occurrence := by
  obtain ⟨occurrence, record⟩ := armed.record
  obtain ⟨envelope, boundary, enveloped, among, declared⟩ := armed.declared
  have placed : item.id.occurrence.scope = host.scope := by
    have own := formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, record⟩)
    rw [formed.distinct.occurrencesKeyed _ _ record] at own
    rw [own, hung_scope formed hung record, seat]
  refine ⟨occurrence, hung.1, record, armed.addressed, ?_, armed.alone, armed.unowning, ⟨_, covers.places, placed.symm⟩, fun key other found at_ => absurd at_ (armed.bare key other found)⟩
  refine .ends (.boundary armed.site) (by rw [named]; exact covers.ends (by rw [enveloped]; rfl)) (by rw [hung.2]; exact covers.acts) fun name reads at_ => ?_
  obtain ⟨trigger, condition, holds⟩ := reads
  unfold conditionOf? at condition
  rw [declared] at condition
  exact covers.reads (.boundary enveloped among) condition name holds at_

/-- What an earlier unit left hanging on `host`: a boundary of its owner, or what rides on it. -/
def Hanging (ctx : Ctx) (owner : Element) (host : OccurrenceId) (s : State) (item : OpenItem) : Prop := Armed ctx owner host s item ∨ Riding ctx s item

theorem Hanging.taken {owner : Element} {host : Occurrence} {effect : Effect} (covers : Completes ctx owner host effect) (named : host.id.element = owner.header.id)
    (formed : WellFormed ctx.program s) (seat : host.id.scope = host.scope) {item : OpenItem} (hung : Hung host.id s item) (hanging : Hanging ctx owner host.id s item) :
    ∃ occurrence, Takes (conditionReads ctx) ctx.program s effect item occurrence := by
  rcases hanging with armed | riding
  · exact armed.taken covers named formed seat hung
  obtain ⟨occurrence, record⟩ := riding.record
  have own := formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, record⟩)
  rw [formed.distinct.occurrencesKeyed _ _ record] at own
  exact riding.taken hung covers.acts ⟨_, covers.places, by rw [own, hung_scope formed hung record, seat]⟩

/-- **The second half of Q3 for `leave`.** Whatever hangs on the completing occurrence is a boundary armed on it before, what rides on it, or one
the unit opened itself as it began the occurrence. -/
theorem leave_held (wired : Wired ctx) {occurrence : Occurrence} {owner : Element} (formed : WellFormed ctx.program s) (issuing : s.issuing = v)
    (stands : occurrence.scope ∈ s.scopeMap) (record : s.occurrenceMap[occurrence.id]? = some occurrence) (named : occurrence.id.element = owner.header.id)
    (closed : ∀ (key : ItemKey) item, s.openItems[key]? = some item → key.occurrence ≠ occurrence.id) :
    Runs Indexed (lift (Registry.hooks.leave ctx occurrence)) ⟨DisarmReads occurrence.id s, DisarmWrites occurrence.id s⟩ s ∧
      (∀ effect, Completes ctx owner occurrence effect → (Mine ctx.program v s effect occurrence.id ∧ ∀ item, Hung occurrence.id s item → Made ctx v s effect item) ∨
          (∀ item, Hung occurrence.id s item → Hanging ctx owner occurrence.id s item) →
        Told (conditionReads ctx) ctx.program v s effect ⟨DisarmReads occurrence.id s, DisarmWrites occurrence.id s⟩) ∧
      ∀ bounded unit, Acts ctx.program unit owner →
        Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (completingEffect ctx owner occurrence) := by
  have seat : occurrence.id.scope = occurrence.scope := formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, record⟩)
  refine ⟨?_, fun effect covers hangs => disarm_told formed issuing ?_, fun _ _ acts => completing_sound wired.edge acts⟩
  · have indexed : Indexed s := ⟨formed.rangeKeyed, formed.attached⟩
    refine Runs.map (f := fun u => .ok (u.disarm occurrence.id, ())) ⟨disarm_local indexed, fun _ _ _ _ failed => by cases failed⟩ id fun u => ?_
    rw [Laws.Registry.hooks_leave]; rfl
  · have place : ∃ place, effect.places place ∧ place.scope ∈ s.scopeMap ∧ place.scope = occurrence.id.scope := ⟨_, covers.places, stands, seat.symm⟩
    rcases hangs with ⟨mine, made⟩ | armed
    · exact ⟨.inl mine, place, fun item hung => .inl (made item hung)⟩
    · have taken := fun item hung => (armed item hung).taken covers named formed seat hung
      refine ⟨.inr ⟨⟨_, record⟩, ⟨_, covers.places, seat.symm⟩, fun key item found at_ => ?_, .inl ⟨covers.acts, fun key item found same => absurd same (closed key item found)⟩⟩,
        place, fun item hung => .inr (taken item hung)⟩
      have keyed := formed.distinct.items _ _ found
      exact (taken item ⟨by rw [keyed]; exact found, at_⟩).choose_spec.spends

end K5bDisarms
