module

public import Kernel.Laws.Step.Contract
public import Kernel.Laws.State.Writes

/-! # The frame of an opening inside a begin

What opening subscriptions and Timers inside a begin, and evaluating them in place, changes of the state (`ArmFrame`), in
the state's own vocabulary, so that every feature that opens an item for a begun occurrence proves it of its own opening
and gets the begin's frame (`BeginFrame`) from it. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.Step

/-- What an opening or a first evaluation inside a begin changes against the state `before` it began from:
it adds fresh unbegun reservations and items on them, hung only on occurrences begun before, rekinds items in place and
queues only firings; scope occurrences, feature slots, tokens, counters and what an evaluation reads (`ReadsKept`) stay. Transitive, so each item
opened proves it alone (`ArmFrame.trans`), and it gives the begin's frame (`ArmFrame.begin`). -/
structure ArmFrame (before after : State) : Prop where
  scopeMap : after.scopeMap = before.scopeMap
  scopeOrdinals : after.scopeOrdinals = before.scopeOrdinals
  instances : ∀ x, after.instanceOf x = before.instanceOf x
  slots : after.slots = before.slots
  tokens : Laws.State.allQueuedTokens after = Laws.State.allQueuedTokens before
  signals : ∀ signal ∈ Laws.State.allSignals after, signal ∈ Laws.State.allSignals before ∨ ∃ key fired, signal = .fire key fired
  kept : ∀ occurrence ∈ before.occurrences, occurrence ∈ after.occurrences
  added : ∀ occurrence ∈ after.occurrences, occurrence ∈ before.occurrences ∨
    (¬ Laws.State.OccurrenceIssued before occurrence.id ∧ occurrence.begun = false)
  items : ∀ item ∈ itemList after.openItems,
    (∃ old ∈ itemList before.openItems, old.id = item.id ∧ old.attachedTo = item.attachedTo) ∨
      (¬ Laws.State.OccurrenceIssued before item.id.occurrence ∧ ∀ host, item.attachedTo = some host →
        ∃ occurrence ∈ before.occurrences, occurrence.id = host ∧ occurrence.begun = true)
  issued : Laws.State.OccurrenceGrows before after
  grows : Laws.State.ScopeGrows before after
  reads : Laws.State.ReadsKept before after

theorem ArmFrame.refl (state : State) : ArmFrame state state :=
  ⟨rfl, rfl, fun _ => rfl, rfl, rfl, fun _ inside => .inl inside, fun _ inside => inside, fun _ inside => .inl inside,
    fun item inside => .inl ⟨item, inside, rfl, rfl⟩, .refl _, .refl _, .refl _⟩

theorem ArmFrame.trans {a b c : State} (first : ArmFrame a b) (second : ArmFrame b c) : ArmFrame a c := by
  have unissued : ∀ id, ¬ Laws.State.OccurrenceIssued b id → ¬ Laws.State.OccurrenceIssued a id :=
    fun id fresh issued => fresh (first.issued id issued)
  refine ⟨second.scopeMap.trans first.scopeMap, second.scopeOrdinals.trans first.scopeOrdinals,
    fun x => (second.instances x).trans (first.instances x), second.slots.trans first.slots,
    second.tokens.trans first.tokens, fun signal inside => ?_, fun _ inside => second.kept _ (first.kept _ inside),
    fun occurrence inside => ?_, fun item inside => ?_, first.issued.trans second.issued, first.grows.trans second.grows,
    first.reads.trans second.reads⟩
  · rcases second.signals signal inside with old | fire
    · exact first.signals signal old
    · exact .inr fire
  · rcases second.added occurrence inside with old | ⟨fresh, unbegun⟩
    · exact first.added occurrence old
    · exact .inr ⟨unissued _ fresh, unbegun⟩
  · rcases second.items item inside with ⟨old, present, named, hung⟩ | ⟨fresh, hosts⟩
    · rcases first.items old present with ⟨older, present, named', hung'⟩ | ⟨fresh, hosts⟩
      · exact .inl ⟨older, present, named'.trans named, hung'.trans hung⟩
      · exact .inr ⟨named ▸ fresh, fun host attached => hosts host (hung.trans attached)⟩
    · refine .inr ⟨unissued _ fresh, fun host attached => ?_⟩
      obtain ⟨occurrence, present, named, begun⟩ := hosts host attached
      rcases first.added occurrence present with old | ⟨_, unbegun⟩
      · exact ⟨occurrence, old, named, begun⟩
      · rw [begun] at unbegun
        cases unbegun

/-- An opening's frame is the begin's: its reservations are fresh and unbegun, so no settled occurrence or beginnable
reservation reads them, and it queues no begin and no completion. -/
theorem ArmFrame.begin {before after : State} (frame : ArmFrame before after) : BeginFrame before after := by
  have queued : ∀ request, Laws.State.Queued after request → Laws.State.Queued before request :=
    fun _ held => queued_unfired frame.signals frame.tokens held
  have scopes : after.scopes = before.scopes := Laws.State.scopes_congr frame.scopeMap
  refine ⟨scopes, frame.kept, fun occurrence inside issued => ?_, frame.slots, frame.grows, frame.issued,
    fun _ settled => settled.transport frame.issued (fun occurrence inside _ => ?_) queued,
    fun scope id ready free => ⟨beginnable_grow ready frame.issued frame.added frame.items scopes
      frame.instances, unclaimed_unfired frame.slots frame.signals frame.tokens free⟩,
    .of_scopes scopes frame.grows frame.instances frame.slots fun _ inside => (frame.signals _ inside).imp_right
      fun ⟨_, _, same⟩ => same ▸ ⟨fun _ _ _ _ _ => nofun, fun _ _ => nofun⟩⟩
  · rcases frame.added occurrence inside with old | ⟨fresh, _⟩
    · exact old
    · exact absurd issued fresh
  · rcases frame.added occurrence inside with old | ⟨fresh, _⟩
    · exact .inl old
    · exact .inr fresh

private theorem mem_itemList_insert_sub {m : OpenItems} {key : ItemKey} {new item : OpenItem}
    (member : item ∈ itemList (m.insert key new)) : item = new ∨ item ∈ itemList m := by
  obtain ⟨k, found⟩ := Laws.State.mem_itemList.mp member
  rw [Std.ExtTreeMap.getElem?_insert] at found
  split at found
  · exact .inl (Option.some.inj found).symm
  · exact .inr (Laws.State.mem_itemList.mpr ⟨k, found⟩)

/-- Queuing a firing keeps an arming's frame. -/
theorem ArmFrame.fire {before state : State} (frame : ArmFrame before state) (key : ItemKey) (fired : Fired) :
    ArmFrame before (state.signal (.fire key fired)) := by
  have grows := Laws.State.signal_grows state (.fire key fired)
  rw [Laws.State.signal_eq] at grows ⊢
  have occurrences := Laws.State.occurrences_congr (s := state)
    (t := { state with batchSignals := state.batchSignals ++ [.fire key fired] }) rfl
  refine frame.trans ⟨rfl, rfl, Laws.State.instanceOf_congr rfl rfl, rfl, rfl, fun signal inside => ?_, fun _ inside => occurrences ▸ inside,
    fun _ inside => .inl (occurrences ▸ inside), fun item inside => .inl ⟨item, inside, rfl, rfl⟩, ?_, grows, ⟨rfl, rfl, rfl, rfl⟩⟩
  rotate_left
  · exact .of_same rfl rfl rfl (.of_eq rfl)
  rcases List.mem_append.mp (show signal ∈ Laws.State.allSignals state ++ [.fire key fired] by
      simpa only [Laws.State.allSignals, List.append_assoc] using inside) with old | new
  · exact .inl old
  · exact .inr ⟨key, fired, List.mem_singleton.mp new⟩

/-- Rekinding an item in place keeps an arming's frame. -/
theorem ArmFrame.rekind (state : State) (id : ItemKey) (kind : OpenKind) : ArmFrame state (state.rekindItem id kind) := by
  rw [Laws.State.rekindItem_eq]
  have occurrences := Laws.State.occurrences_congr (s := state) (t := { state with
      openItems := state.openItems.modify id fun item => { item with kind }
      reachIn := reachUnmark (reachMark state.reachIn ((state.openItems[id]?).toList.flatMap fun item => OpenItem.elementReach { item with kind }))
        ((state.openItems[id]?).toList.flatMap OpenItem.elementReach)
      reporting := state.reachReported ((((state.openItems[id]?).toList.flatMap fun item => OpenItem.elementReach { item with kind }) ++
        (state.openItems[id]?).toList.flatMap OpenItem.elementReach).map (·.1)) }) rfl
  refine ⟨rfl, rfl, Laws.State.instanceOf_congr rfl rfl, rfl, by simp only [Laws.State.allQueuedTokens], fun _ inside => .inl ?_,
    fun _ inside => occurrences ▸ inside, fun _ inside => .inl (occurrences ▸ inside), fun item inside => ?_,
    .of_same rfl rfl rfl (.of_eq rfl), .of_same rfl rfl (.of_eq rfl), ⟨rfl, rfl, rfl, rfl⟩⟩
  · simpa only [Laws.State.allSignals] using inside
  obtain ⟨k, found⟩ := Laws.State.mem_itemList.mp inside
  dsimp only at found
  rw [Std.ExtTreeMap.getElem?_modify] at found
  split at found
  · obtain ⟨old, present, rfl⟩ := Option.map_eq_some_iff.mp found
    exact .inl ⟨old, Laws.State.mem_itemList.mpr ⟨_, present⟩, rfl, by simp [Laws.State.openItem_attachedTo_def]⟩
  · exact .inl ⟨item, Laws.State.mem_itemList.mpr ⟨k, found⟩, rfl, rfl⟩

/-- A subscription opened in a scope occurrence that stands, hung on nothing or on a begun occurrence, keeps an arming's
frame. -/
theorem openSubscription_armFrame {state : State} (fresh : Laws.State.IssuerFresh state) (kind : OpenKind)
    (element : ElementId) {scope : ScopeOccurrenceId} (stands : scope ∈ Laws.State.standingKeys state) (site : ItemSite)
    (hosted : ∀ host, site.host? = some host → ∃ occurrence ∈ state.occurrences, occurrence.id = host ∧
      occurrence.begun = true) :
    ArmFrame state (state.openSubscription kind element scope site).1 := by
  have grows := Laws.State.openSubscription_grows state kind element scope site fresh
  rw [Laws.State.openSubscription_eq state kind element scope site] at grows ⊢
  have reserves := Laws.State.reserve_reserves state element scope site.role
  generalize state.reserve element scope site.role = pair at reserves grows
  obtain ⟨t, reservation⟩ := pair
  dsimp only at reserves grows ⊢
  have unissued : ¬ Laws.State.OccurrenceIssued state reservation.id := reserves.fresh fresh (reserves.placed ▸ stands)
  rw [Laws.State.putItem_eq] at grows ⊢
  refine ⟨reserves.scopeMap, reserves.scopeOrdinals, fun x => by
      rw [← reserves.instances x]; refine Laws.State.instanceOf_congr ?_ ?_ x <;> rfl, reserves.slots, reserves.tokens, fun _ inside => .inl (reserves.signals ▸ inside),
    fun _ inside => reserves.mem_of inside, fun occurrence inside => ?_, fun item inside => ?_,
    (reserves.occurrenceGrows fresh).trans (.of_same rfl rfl rfl
      (Laws.State.TableGrows.insert_insert (reserves.issuer fresh) rfl)), grows,
    ⟨reserves.variables, reserves.scopeMap, reserves.ownersIndex, reserves.clock⟩⟩
  · rcases reserves.mem_occurrences inside with old | new
    · exact .inl old
    · rw [new]
      exact .inr ⟨unissued, reserves.unbegun⟩
  · rcases mem_itemList_insert_sub inside with new | old
    · rw [new]
      exact .inr ⟨unissued, fun host attached => hosted host (by rwa [Laws.State.openItem_attachedTo_def] at attached)⟩
    · exact .inl ⟨item, reserves.itemMap.1 ▸ old, rfl, rfl⟩

end Kernel.Laws.Step
