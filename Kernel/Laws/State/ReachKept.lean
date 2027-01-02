module

public import Kernel.Laws.State.BusyIndex
public import Kernel.Laws.State.Reach
public import Kernel.Laws.State.Resumes

/-! # Laws of the kernel state: the reach indexes kept

`State.reachIn` counts `State.reachEntries` (`ReachCounted`); the resume index beside it is
`Kernel.Laws.State.Resumes`'. Every writer of a field the index summarizes is an owner primitive of the State layer or of
`Kernel.Step` (`scripts/kernel-effects.lean`), so each law is kept once per primitive: each moves the index by the
positions it adds and removes (`ReachCounted.shift`, `ReachCounts.shift`), and a primitive that writes none of those
fields leaves the index and the positions alone (`ReachCounted.frame`). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel
open Kernel.Laws.State.Keyed

/-! ## The positions by family -/

theorem reachEntries_eq (s : State) : s.reachEntries = (allQueuedTokens s).flatMap Token.flowReach ++
    (itemList s.openItems).flatMap OpenItem.elementReach ++ s.scopes.flatMap ScopeOccurrence.elementReach ++
      s.slots.parked.flatMap Parked.reach ++ s.slots.held.flatMap Held.reach := by
  simp only [reachEntries_def, allTokens_eq]

/-- The positions as the sum of their families, each read off its map: tokens, open items, child scope occurrences,
parked arrivals and held occurrences. -/
theorem reachEntries_count (s : State) (x : ScopeOccurrenceId × ReachKey) : s.reachEntries.count x =
    ((allQueuedTokens s).flatMap Token.flowReach).count x + ((itemList s.openItems).flatMap OpenItem.elementReach).count x +
      ((scopeList s.scopeMap).flatMap ScopeOccurrence.elementReach).count x +
      ((parkedList s.slots.parkedMap).flatMap Parked.reach).count x +
      ((heldList s.slots.heldMap).flatMap Held.reach).count x := by
  rw [reachEntries_eq, scopes_eq, parked_eq, held_eq]; simp only [List.count_append]

/-- The positions read the tokens, the open items, the scope occurrences and the parked and held maps alone. -/
theorem reachEntries_congr {s t : State} (tokens : allQueuedTokens t = allQueuedTokens s) (items : t.openItems = s.openItems)
    (scopes : t.scopeMap = s.scopeMap) (parked : t.slots.parkedMap = s.slots.parkedMap)
    (held : t.slots.heldMap = s.slots.heldMap) : t.reachEntries = s.reachEntries := by
  rw [reachEntries_eq, reachEntries_eq, tokens, items, scopes_eq, scopes_eq, scopes, parked_eq, parked_eq, parked, held_eq,
    held_eq, held]

/-- A writer that keeps the index, the tokens, the items, the scope occurrences and the parked and held maps, whatever
else it changes, keeps it counted. -/
theorem ReachCounted.kept {s t : State} (counted : ReachCounted s) (index : t.reachIn = s.reachIn)
    (tokens : allQueuedTokens t = allQueuedTokens s) (items : t.openItems = s.openItems) (scopes : t.scopeMap = s.scopeMap)
    (parked : t.slots.parkedMap = s.slots.parkedMap) (held : t.slots.heldMap = s.slots.heldMap) : ReachCounted t :=
  counted.frame index (reachEntries_congr tokens items scopes parked held)

/-- A variable write keeps the index counted: no position reads a variable. -/
theorem SameButVariables.reach {s t : State} (same : SameButVariables s t) (counted : ReachCounted s) : ReachCounted t :=
  counted.kept same.reachIn same.tokens same.items same.scopeMap (by rw [same.slots]) (by rw [same.slots])

/-- A recount from the positions is counted (`State.renameState`, and the host's decode in TypeScript). -/
theorem ReachCounted.recount (t : State) : ReachCounted { t with reachIn := reachMark ∅ t.reachEntries } :=
  (ReachCounts.recount t.reachEntries).congr fun _ => by
    rw [reachEntries_congr (s := t) (t := { t with reachIn := reachMark ∅ t.reachEntries }) rfl rfl rfl rfl rfl]

theorem flatMap_toList_filterMap {α β γ : Type} (l : List α) (g : α → Option β) (f : β → List γ) :
    l.flatMap (fun a => (g a).toList.flatMap f) = (l.filterMap g).flatMap f := by
  induction l with
  | nil => rfl
  | cons a rest ih => cases h : g a <;> simp [h, ih]

/-! ## Preservation by each owner primitive -/

theorem emit_reach {s : State} (counted : ReachCounted s) (flows : List FlowId) (scope : ScopeOccurrenceId)
    (source : Option FlowSource) : ReachCounted (s.emit flows scope source) := by
  refine counted.shift ((flows.map (Token.flow · scope source)).flatMap Token.flowReach) [] (by rw [emit_eq]; simp only [Laws.State.reachUnmark_nil] <;> rfl) fun x => ?_
  rw [reachEntries_count, reachEntries_count, emit_eq]
  simp only [allQueuedTokens, List.flatMap_append, List.count_append, List.count_nil]
  omega

theorem deferBegins_reach {s : State} (counted : ReachCounted s) (requests : List BeginRequest) :
    ReachCounted (s.deferBegins requests) := by
  refine counted.shift [] [] (by rw [deferBegins_eq]; simp only [Laws.State.reachMark_nil, Laws.State.reachUnmark_nil] <;> rfl) fun x => ?_
  have none : ((requests.map Token.begin).reverse.flatMap Token.flowReach) = [] := by
    simp [List.flatMap_reverse, Laws.State.flowReach_begin]
  rw [reachEntries_count, reachEntries_count, deferBegins_eq]
  simp only [allQueuedTokens, List.flatMap_append, none, List.count_append, List.count_nil]
  omega

theorem closeItem_reach {s : State} (counted : ReachCounted s) (keyed : KeyedBy s.openItems) (id : ItemKey) :
    ReachCounted (s.closeItem id) := by
  refine counted.shift [] ((s.openItems[id]?).toList.flatMap OpenItem.elementReach) (by rw [closeItem_eq]; simp only [Laws.State.reachMark_nil] <;> rfl) fun x => ?_
  have := count_flatMap_erase (key := OpenItem.id) keyed id OpenItem.elementReach x
  rw [reachEntries_count, reachEntries_count, closeItem_eq]
  simp only [allQueuedTokens, itemList_toList, values, List.count_nil] at *
  omega

theorem closeOwnItems_reach {s : State} (counted : ReachCounted s) (keyed : KeyedBy s.openItems) (id : OccurrenceId) :
    ReachCounted (s.closeOwnItems id) := by
  refine counted.shift [] (((itemList s.openItems).filter (·.id.occurrence == id)).flatMap OpenItem.elementReach)
    (by rw [closeOwnItems_eq _ _ keyed]; simp only [Laws.State.reachMark_nil] <;> rfl) fun x => ?_
  have kept := values_filter_val s.openItems fun item => item.id.occurrence != id
  have := count_flatMap_filter (itemList s.openItems) (·.id.occurrence == id) OpenItem.elementReach x
  rw [reachEntries_count, reachEntries_count, closeOwnItems_eq _ _ keyed]
  simp only [allQueuedTokens, itemList_toList, values, List.count_nil] at *
  rw [kept]
  simp only [bne] at *
  omega

theorem putItem_reach {s : State} (counted : ReachCounted s) (keyed : KeyedBy s.openItems) (item : OpenItem) (occurrence : Occurrence) :
    ReachCounted (s.putItem item occurrence) := by
  refine counted.shift item.elementReach ((s.openItems[item.id]?).toList.flatMap OpenItem.elementReach) (by rw [putItem_eq]) fun x => ?_
  have := count_flatMap_insert (key := OpenItem.id) keyed (k := item.id) (new := item) rfl OpenItem.elementReach x
  rw [reachEntries_count, reachEntries_count, putItem_eq]
  simp only [allQueuedTokens, itemList_toList, values] at *
  omega

theorem parkedList_reach (m : ParkedMap) :
    (parkedList m).flatMap Parked.reach = m.toList.flatMap fun p => Parked.reach { occurrence := p.1, flow := p.2 } := by
  simp only [Laws.State.parkedList_def, List.flatMap_map]

/-- Parking moves the index by the arrival's position, less the one its key held before. -/
theorem park_reach {s : State} (counted : ReachCounted s) (waiting : Parked) : ReachCounted (s.park waiting) := by
  obtain ⟨occurrence, flow⟩ := waiting
  refine counted.shift (Parked.reach { occurrence, flow })
    ((s.slots.parkedMap[occurrence]?).toList.flatMap fun flow => Parked.reach { occurrence, flow }) (by rw [park_eq]) fun x => ?_
  have := count_flatMap_insert_pair s.slots.parkedMap occurrence flow (fun occurrence flow => Parked.reach { occurrence, flow }) x
  rw [reachEntries_count, reachEntries_count, park_eq]
  simp only [allQueuedTokens, parkedList_reach] at *
  omega

theorem unpark_reach {s : State} (counted : ReachCounted s) (consumed : List Parked) : ReachCounted (s.unpark consumed) := by
  refine counted.shift [] ((State.unparkedOf s.slots.parkedMap consumed).flatMap Parked.reach) (by rw [unpark_eq]; simp only [Laws.State.reachMark_nil] <;> rfl)
    fun x => ?_
  have hp := unparkedOf_perm s.slots.parkedMap consumed
  have hc := (List.Perm.flatMap_right Parked.reach hp).count_eq x
  rw [hc]
  have := count_flatMap_filter s.slots.parked (consumed.contains ·) Parked.reach x
  rw [reachEntries_count, reachEntries_count, unpark_eq]
  simp only [allQueuedTokens, parked_eq, parkedList_filter_consumed, List.count_nil] at *
  omega

/-- Holding an occurrence moves the index by its position, less the one its key held before. -/
theorem putHeld_reach {s : State} (counted : ReachCounted s) (occurrence : Occurrence) : ReachCounted (s.putHeld occurrence) := by
  refine counted.shift (Held.reach { occurrence := occurrence.id, scope := occurrence.scope })
    ((s.slots.heldMap[occurrence.id]?).toList.flatMap fun entry => Held.reach { occurrence := occurrence.id, scope := entry.scope })
    (by rw [putHeld_eq]) fun x => ?_
  have := count_flatMap_insert_pair s.slots.heldMap occurrence.id { scope := occurrence.scope }
    (fun occurrence entry => Held.reach { occurrence, scope := entry.scope }) x
  rw [reachEntries_count, reachEntries_count, putHeld_eq]
  simp only [allQueuedTokens, heldList_reach] at *
  omega

/-- Changing an open item's kind moves the index by the item's position under the new kind, less its old one: an `after`
job's key reads its kind (`OpenItem.reachKey`). -/
theorem rekindItem_reach {s : State} (counted : ReachCounted s) (keyed : KeyedBy s.openItems) (id : ItemKey) (kind : OpenKind) :
    ReachCounted (s.rekindItem id kind) := by
  cases found : s.openItems[id]? with
  | none =>
    have same : s.openItems.modify id (fun item => { item with kind }) = s.openItems := by
      refine Std.ExtTreeMap.ext_getElem? fun x => ?_
      rw [Std.ExtTreeMap.getElem?_modify]
      split
      · rename_i equal
        rw [← Std.LawfulEqCmp.eq_of_compare equal, found]; rfl
      · rfl
    refine counted.shift [] [] (by rw [rekindItem_eq]; simp only [found]; rfl) fun x => ?_
    rw [reachEntries_count, reachEntries_count, rekindItem_eq]
    simp only [allQueuedTokens, same, List.count_nil]
  | some item =>
    have named : ({ item with kind } : OpenItem).id = id := keyed id item found
    have inserted : s.openItems.modify id (fun item => { item with kind }) = s.openItems.insert id { item with kind } := by
      refine Std.ExtTreeMap.ext_getElem? fun x => ?_
      rw [Std.ExtTreeMap.getElem?_modify, Std.ExtTreeMap.getElem?_insert]
      split
      · rw [found]; rfl
      · rfl
    refine counted.shift (OpenItem.elementReach { item with kind }) item.elementReach
      (by rw [rekindItem_eq]; simp only [found, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]) fun x => ?_
    have := count_flatMap_insert (key := OpenItem.id) keyed (k := id) (new := { item with kind }) named OpenItem.elementReach x
    rw [reachEntries_count, reachEntries_count, rekindItem_eq]
    simp only [allQueuedTokens, itemList_toList, values, found, inserted, Option.toList_some, List.flatMap_cons,
      List.flatMap_nil, List.append_nil] at *
    omega

/-- `Kernel.Step`'s take of the queued token under `unit`, which moves the index by that token's position. -/
theorem take_reach {s : State} (counted : ReachCounted s) (unit : UnitKey) (busy : TreeMap ScopeOccurrenceId Nat compare)
    (reports : IdleReports) (index : TokenIndex) (reached : List ScopeOccurrenceId) :
    ReachCounted { s with queuedTokens := s.queuedTokens.erase unit, idled := reports, tokensIn := index, busyCount := busy, reporting := reached
                          reachIn := reachUnmark s.reachIn ((s.queuedTokens[unit]?).toList.flatMap Token.flowReach) } := by
  refine counted.shift [] ((s.queuedTokens[unit]?).toList.flatMap Token.flowReach) (by simp only [Laws.State.reachMark_nil] <;> rfl) fun x => ?_
  have := count_flatMap_erase_pair s.queuedTokens unit (fun _ => Token.flowReach) x
  rw [reachEntries_count, reachEntries_count]
  simp only [allQueuedTokens, List.flatMap_append, List.flatMap_map, List.count_append, List.count_nil] at *
  omega

theorem takeToken_reach {s : State} (counted : ReachCounted s) (unit : UnitKey) : ReachCounted (s.takeToken unit) := by
  rw [takeToken_eq]
  exact take_reach counted unit _ _ _ _

/-- The commit's empty queue (`Step.orderJournal`), which moves the index by every queued token's position. -/
theorem unqueueAll_reach {s t : State} (counted : ReachCounted s) (queue : t.queuedTokens = ∅)
    (batch : t.batchTokens = s.batchTokens) (items : t.openItems = s.openItems) (scopes : t.scopeMap = s.scopeMap)
    (slots : t.slots = { s.slots with parkedBy := t.slots.parkedBy, touchedBodies := t.slots.touchedBodies
                                      compensation := { s.slots.compensation with touchedRuns := t.slots.compensation.touchedRuns
                                                                                  touchedRetained := t.slots.compensation.touchedRetained } })
    (index : t.reachIn = reachUnmark s.reachIn ((s.allTokens.take s.queuedTokens.size).flatMap Token.flowReach)) :
    ReachCounted t := by
  have queued : s.allTokens.take s.queuedTokens.size = s.queuedTokens.toList.map (·.2) := by
    rw [allTokens_eq, allQueuedTokens]
    exact List.take_left' (by rw [List.length_map, Std.ExtTreeMap.length_toList])
  refine counted.shift [] ((s.queuedTokens.toList.map (·.2)).flatMap Token.flowReach) (by rw [index, queued]; simp only [Laws.State.reachMark_nil] <;> rfl) fun x => ?_
  rw [reachEntries_count, reachEntries_count]
  simp only [allQueuedTokens, List.flatMap_append, List.count_append, List.count_nil] at *
  rw [queue, batch, items, scopes, slots]
  simp
  omega

/-- Queueing a micro-step's batch moves its tokens into the queue, the index by each queued token one replaces. -/
theorem queueBatch_reach {s : State} (counted : ReachCounted s) (unit : UnitKey) (grouped : Nat → Option UnitKey) :
    ReachCounted (s.queueBatch unit grouped) := by
  have moved := (foldl_insert_perm unit.tokenUnit (fun _ _ same => (UnitKey.tokenUnit_inj.mp same).2) s.batchTokens.zipIdx
    s.queuedTokens (by rw [List.zipIdx_map_snd]; exact List.nodup_range' ..)).flatMap_right Token.flowReach
  rw [List.zipIdx_map_fst] at moved
  have inserted : (s.queueBatch unit grouped).queuedTokens = s.batchTokens.zipIdx.foldl
      (fun queued (token, index) => queued.insert (unit.tokenUnit index) token) s.queuedTokens := by
    rw [queueBatch_grouped_eq]
  have batch : (s.queueBatch unit grouped).batchTokens = [] := by rw [queueBatch_grouped_eq]
  have items : (s.queueBatch unit grouped).openItems = s.openItems := by rw [queueBatch_grouped_eq]
  have scopes : (s.queueBatch unit grouped).scopeMap = s.scopeMap := by rw [queueBatch_grouped_eq]
  have slots : (s.queueBatch unit grouped).slots = s.slots := by rw [queueBatch_grouped_eq]
  refine counted.shift [] ((s.batchTokens.zipIdx.filterMap fun (entry : Token × Nat) =>
    s.queuedTokens[unit.tokenUnit entry.2]?).flatMap Token.flowReach)
    (by rw [queueBatch_grouped_eq, ← flatMap_toList_filterMap]; simp only [Laws.State.reachMark_nil] <;> rfl) fun x => ?_
  rw [reachEntries_count, reachEntries_count, items, scopes, slots]
  have := (List.perm_iff_count.mp moved) x
  simp only [allQueuedTokens, inserted, batch, List.append_nil, List.flatMap_append, List.count_append, List.count_nil]
    at this ⊢
  omega

/-! ## Entering scope occurrences -/

/-- Entering a scope occurrence moves the index by its position in its parent, less the one of the entry it
replaces. -/
theorem enterScope_reach {frame : Bool} {s : State} (counted : ReachCounted s) (keyed : ScopesKeyed s.scopeMap) (element : ElementId)
    (parent : ScopeOccurrenceId) (locals : List (String × Value)) (occurrence : Option OccurrenceId) :
    ReachCounted (s.enterScope element parent locals occurrence frame).1 := by
  rw [enterScope_eq]
  refine counted.shift _ _ rfl fun x => ?_
  have := count_flatMap_insert (key := ScopeOccurrence.id) keyed (k := parent.child element (.fresh s.issuing s.issueNext))
    (new := { id := parent.child element (.fresh s.issuing s.issueNext), element := some element,
              position := .fresh s.issuing (s.issueNext + 1), occurrence, frame }) rfl ScopeOccurrence.elementReach x
  rw [reachEntries_count, reachEntries_count]
  simp only [allQueuedTokens, scopeList_toList, values] at *
  omega

/-- Entering a called instance moves the index as entering its root scope occurrence does: the called root's position
reads its parent and element alone. -/
theorem enterCalled_reach {s : State} (counted : ReachCounted s) (keyed : ScopesKeyed s.scopeMap) (program : Program)
    (call : Occurrence) (variables : List (String × Value)) (definition : DefinitionRef) (businessKey : Option String) :
    ReachCounted (s.enterCalled program call variables definition businessKey).1 := by
  rw [enterCalled_eq]
  refine counted.shift _ _ rfl fun x => ?_
  have := count_flatMap_insert (key := ScopeOccurrence.id) keyed (k := call.scope.child call.element (.fresh s.issuing s.issueNext))
    (new := { id := call.scope.child call.element (.fresh s.issuing s.issueNext), element := some call.element,
              position := .fresh s.issuing (s.issueNext + 1), occurrence := some call.id
              calledInstance := some ((s.instanceOf call.scope).calledBy (program.publicId call.element) call.activation) })
    rfl ScopeOccurrence.elementReach x
  rw [reachEntries_count, reachEntries_count]
  simp only [allQueuedTokens, scopeList_toList, values] at *
  simp only [Laws.State.scopeOccurrence_elementReach_def] at *
  omega

/-- A fresh instance holds no position: no token, item, parked or held entry, and its root has no parent. -/
theorem initial_reach (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    ReachCounted (State.initial instanceId variables businessKey) := by
  rw [initial_eq]
  refine ReachCounts.congr (by simpa only [Laws.State.reachMark_nil] using ReachCounts.recount []) fun x => ?_
  have root := ((toList_insert_perm_erase (m := (∅ : ScopeMap)) (unit := State.root)
    (value := { id := State.root, element := none, position := 0 })).map (·.2)).flatMap_right ScopeOccurrence.elementReach
  rw [reachEntries_count, scopeList_toList, root.count_eq]
  simp [allQueuedTokens, itemList_toList, parkedList_empty, heldList_empty, Laws.State.scopeOccurrence_elementReach_def,
    root_eq]

/-! ## Writers of no position -/

/-- Placing, beginning and starting occurrences and reserving write the occurrences, which hold no position. -/
theorem ReachCounted.occurrences {s t : State} (counted : ReachCounted s)
    (same : { t with occurrenceMap := s.occurrenceMap } = { s with occurrenceMap := s.occurrenceMap }) : ReachCounted t := by
  have field {α : Type} (f : State → α) (kept : ∀ u : State, f { u with occurrenceMap := s.occurrenceMap } = f u) : f t = f s := by
    rw [← kept t, same, kept s]
  exact counted.kept (field (·.reachIn) fun _ => rfl) (field allQueuedTokens fun _ => rfl) (field (·.openItems) fun _ => rfl)
    (field (·.scopeMap) fun _ => rfl) (field (·.slots.parkedMap) fun _ => rfl) (field (·.slots.heldMap) fun _ => rfl)

theorem withoutRecord_reach {s : State} (counted : ReachCounted s) (id : OccurrenceId) : ReachCounted (s.withoutRecord id) :=
  counted.kept (by rw [withoutRecord_eq]) (by rw [withoutRecord_eq]; rfl) (by rw [withoutRecord_eq]) (by rw [withoutRecord_eq])
    (by rw [withoutRecord_eq]) (by rw [withoutRecord_eq])

theorem beginOccurrence_reach {s : State} (counted : ReachCounted s) (request : BeginRequest) (role : ActivationRole)
    (sourceType : String) : ReachCounted (s.beginOccurrence request role sourceType).1 := by
  obtain ⟨base, _, rest⟩ := beginOccurrence_placed s request role sourceType
  obtain ⟨_, _, placed⟩ := rest
  have based : ReachCounted base := by
    rcases placed.1 with rfl | ⟨id, rfl⟩
    · exact counted
    · have reach := withoutRecord_reach counted id
      rw [withoutRecord_eq] at reach
      exact reach.kept rfl rfl rfl rfl rfl rfl
  rw [placed.2]
  exact based.kept rfl rfl rfl rfl rfl rfl

theorem startReserved_reach {s : State} (counted : ReachCounted s) (occurrence : Occurrence) (sourceType : String) :
    ReachCounted (s.startReserved occurrence sourceType).1 := by
  cases begun : occurrence.begun
  · obtain ⟨draft, made⟩ := startReserved_placed s occurrence sourceType begun
    rw [made]
    exact counted.kept rfl rfl rfl rfl rfl rfl
  · rw [startReserved_begun s sourceType begun]
    exact counted

/-- A reservation writes the occurrences alone of what the index reads. -/
theorem Reserves.reach {before after : State} {element : ElementId} {scope : ScopeOccurrenceId} {reserved : Occurrence}
    (counted : ReachCounted before) {counter : ActivationRole} {continuation : Continuation} {released : Option FlowSource} (reserves : Reserves before after element scope reserved counter continuation released) : ReachCounted after :=
  counted.kept reserves.reachIndex reserves.tokens reserves.itemMap.1 reserves.scopeMap (by rw [reserves.slots])
    (by rw [reserves.slots])

/-! ## The disarming and the withdrawal -/

/-- Disarming a host moves the index by its attached items' positions. -/
theorem disarm_reach {s : State} (counted : ReachCounted s) (ready : RangeKeyed s) (indexed : AttachedIndexed s)
    (host : OccurrenceId) : ReachCounted (s.disarm host) := by
  refine counted.shift [] (((itemList s.openItems).filter (·.attachedTo == some host)).flatMap OpenItem.elementReach)
    (by rw [disarm_eq ready indexed]; simp only [Laws.State.reachMark_nil] <;> rfl) fun x => ?_
  have kept := values_filter_val s.openItems fun item => item.attachedTo != some host
  have := count_flatMap_filter (itemList s.openItems) (·.attachedTo == some host) OpenItem.elementReach x
  rw [reachEntries_count, reachEntries_count, disarm_eq ready indexed]
  simp only [allQueuedTokens, itemList_toList, values, List.count_nil] at *
  rw [kept]
  simp only [bne] at *
  omega

/-- Withdrawing the items inside `scope` moves the index by their positions. -/
theorem withdrawInside_reach {s : State} (counted : ReachCounted s) (ready : RangeKeyed s) (scope : ScopeOccurrenceId) :
    ReachCounted (s.withdrawInside scope) := by
  refine counted.shift [] (((itemList s.openItems).filter fun item => (s.inside scope).contains item.scope).flatMap OpenItem.elementReach)
    (by rw [withdrawInside_eq_of ready]; simp only [Laws.State.reachMark_nil] <;> rfl) fun x => ?_
  have kept := values_filter_val s.openItems fun item => !(s.inside scope).contains item.scope
  have := count_flatMap_filter (itemList s.openItems) (fun item => (s.inside scope).contains item.scope) OpenItem.elementReach x
  rw [reachEntries_count, reachEntries_count, withdrawInside_eq_of ready]
  simp only [allQueuedTokens, itemList_toList, values, List.count_nil] at *
  rw [kept]
  omega

/-! ## Clearing and leaving a scope occurrence -/

/-- The keys a take reads off a coherent token index name distinct units: each scope occurrence's keys once, and no key
under two scope occurrences. -/
theorem tokensTake_nodup : ∀ (scopes : List ScopeOccurrenceId) (acc : TokenIndex × List UnitKey × List ScopeOccurrenceId),
    acc.2.1.Nodup → (∀ unit ∈ acc.2.1, ∀ scope, unit ∉ acc.1.getD scope ∅) →
    (∀ unit scope other, unit ∈ acc.1.getD scope ∅ → unit ∈ acc.1.getD other ∅ → scope = other) →
    (scopes.foldl tokensTakeOne acc).2.1.Nodup
  | [], _, nodup, _, _ => nodup
  | sc :: rest, acc, nodup, taken, apart => by
    simp only [List.foldl_cons]
    refine tokensTake_nodup rest _ ?_ ?_ ?_
    · simp only [Laws.State.tokensTakeOne_def]
      refine List.nodup_append.mpr ⟨Std.ExtTreeMap.nodup_keys, nodup, fun unit held unit' old same => ?_⟩
      subst same
      exact taken unit old sc (mem_keys_getD.mp held)
    · intro unit member scope
      simp only [Laws.State.tokensTakeOne_def, List.mem_append] at member ⊢
      rw [mem_getD_erase]
      rintro ⟨other, inside⟩
      rcases member with held | old
      · exact other (apart unit sc scope (mem_keys_getD.mp held) inside)
      · exact taken unit old scope inside
    · intro unit scope other inside inside'
      simp only [Laws.State.tokensTakeOne_def, mem_getD_erase] at inside inside'
      exact apart unit scope other inside.2 inside'.2

theorem TokensIndexedBy.taken_nodup {index : TokenIndex} {queued : TreeMap UnitKey Token compare}
    (indexed : TokensIndexedBy index queued) (scopes : List ScopeOccurrenceId) : (tokensTake index scopes).2.1.Nodup := by
  rw [Laws.State.tokensTake_def]
  exact tokensTake_nodup scopes _ List.nodup_nil (fun _ member => by cases member) fun unit scope other inside inside' => by
    obtain ⟨token, found, rfl⟩ := (indexed scope unit).mp inside
    obtain ⟨token', found', rfl⟩ := (indexed other unit).mp inside'
    rw [found] at found'; cases found'; rfl

/-- Erasing distinct keys from a map moves its entries' yields by the yields of the entries erased. -/
theorem count_flatMap_erase_keys {κ α β : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] [BEq α] [LawfulBEq α]
    (f : β → List α) (x : α) : ∀ (keys : List κ) (m : TreeMap κ β compare), keys.Nodup →
    ((keys.foldl (·.erase ·) m).toList.flatMap fun p => f p.2).count x +
      (keys.flatMap fun k => (m[k]?).toList.flatMap f).count x = (m.toList.flatMap fun p => f p.2).count x
  | [], _, _ => by simp
  | k :: rest, m, nodup => by
    obtain ⟨outside, nodup⟩ := List.nodup_cons.mp nodup
    have erased := count_flatMap_erase_pair m k (fun _ => f) x
    have later := count_flatMap_erase_keys f x rest (m.erase k) nodup
    have point : ∀ k' ∈ rest, ((m.erase k)[k']?).toList.flatMap f = (m[k']?).toList.flatMap f := fun k' member => by
      have apart : ¬ compare k k' = .eq := fun h => outside (Std.LawfulEqCmp.eq_of_compare h ▸ member)
      rw [Std.ExtTreeMap.getElem?_erase]; simp [apart]
    have same : (rest.flatMap fun k' => ((m.erase k)[k']?).toList.flatMap f) = rest.flatMap fun k' => (m[k']?).toList.flatMap f := by
      rw [List.flatMap_def, List.flatMap_def, List.map_congr_left point]
    rw [same] at later
    rw [List.foldl_cons, List.flatMap_cons, List.count_append]
    omega

/-- The queued tokens' positions a clearing takes, read off the token index, are those of the queued tokens inside. -/
theorem TokensIndexed.taken_reach {s : State} (indexed : TokensIndexed s) (inside : List ScopeOccurrenceId)
    (x : ScopeOccurrenceId × ReachKey) :
    ((tokensTake s.tokensIn inside).2.1.flatMap fun unit => (s.queuedTokens[unit]?).toList.flatMap Token.flowReach).count x =
      (((s.queuedTokens.toList.map (·.2)).filter (inside.contains ·.busyScope)).flatMap Token.flowReach).count x := by
  have erased := count_flatMap_erase_keys Token.flowReach x _ s.queuedTokens (TokensIndexedBy.taken_nodup indexed inside)
  have split := count_flatMap_filter (s.queuedTokens.toList.map (·.2)) (inside.contains ·.busyScope) Token.flowReach x
  rw [TokensIndexedBy.erase_taken indexed, Std.ExtTreeMap.toList_filter] at erased
  simp only [List.filter_map, List.flatMap_map, Function.comp_def] at split ⊢
  omega

section Clearing

variable {le : Issue → Issue → Bool}

/-- `State.clearedReach` as the filters its lookups and key-range reads replace: the running batch, the nested scope
occurrences, the parked arrivals and the held occurrences inside the subtree (`State.subtree`), under every position
order. -/
theorem clearedReach_eq {s : State} (keyed : HeldKeyed s.slots.heldMap) (le : Issue → Issue → Bool) (scope : ScopeOccurrenceId)
    (items : List OpenItem) (taken : List UnitKey) : s.clearedReach scope items taken =
      taken.flatMap (fun unit => (s.queuedTokens[unit]?).toList.flatMap Token.flowReach) ++
        (s.batchTokens.filter ((s.subtree le scope).contains ·.busyScope)).flatMap Token.flowReach ++
        items.flatMap OpenItem.elementReach ++
        ((s.scopesBelow scope).filter (((s.subtree le scope).filter (· != scope)).contains ·.id)).flatMap
          ScopeOccurrence.elementReach ++
        (s.slots.parked.filter ((s.subtree le scope).contains ·.occurrence.scope)).flatMap Parked.reach ++
        (s.slots.held.filter ((s.subtree le scope).contains ·.scope)).flatMap Held.reach := by
  simp only [Laws.State.clearedReach_def, insideHas_fun s le scope, contains_filter_ne, parkedWithin_subtree s le scope,
    heldWithin_subtree keyed le scope]

/-- Clearing the subtree of `scope` moves the index by every position inside it: its tokens, the items it does not
keep, its nested scope occurrences, and the parked and held entries there. -/
theorem clearInside_reach {s : State} (counted : ReachCounted s) (indexed : TokensIndexed s) (ready : RangeKeyed s)
    (scope : ScopeOccurrenceId) (keep : List OccurrenceId) : ReachCounted (s.clearInside le scope keep) := by
  obtain ⟨draft, made⟩ := clearInside_eq_of (le := le) ready scope keep
  have nested : (s.scopesBelow scope).filter (((s.subtree le scope).filter (· != scope)).contains ·.id) =
      s.scopes.filter (((s.subtree le scope).filter (· != scope)).contains ·.id) :=
    scopesBelow_filter ready.scopes scope fun entry selected => by
      obtain ⟨member, other⟩ := List.mem_filter.mp (List.contains_iff_mem.mp selected)
      rcases (mem_subtree s le scope entry.id).mp member with same | below
      · simp [same] at other
      · exact ((mem_nestedKeys s scope entry.id).mp below).2
  refine counted.shift [] _ (by rw [made]; simp only [Laws.State.reachMark_nil] <;> rfl) fun x => ?_
  have taken := indexed.taken_reach (s.subtree le scope) x
  have queued := count_flatMap_filter (s.queuedTokens.toList.map (·.2)) ((s.subtree le scope).contains ·.busyScope) Token.flowReach x
  have batch := count_flatMap_filter s.batchTokens ((s.subtree le scope).contains ·.busyScope) Token.flowReach x
  have items := count_flatMap_filter (itemList s.openItems)
    (fun item => (s.subtree le scope).contains item.scope && !keep.contains item.id.occurrence) OpenItem.elementReach x
  have scopes := count_flatMap_filter s.scopes (((s.subtree le scope).filter (· != scope)).contains ·.id) ScopeOccurrence.elementReach x
  have parked := count_flatMap_filter s.slots.parked ((s.subtree le scope).contains ·.occurrence.scope) Parked.reach x
  have held := count_flatMap_filter s.slots.held ((s.subtree le scope).contains ·.scope) Held.reach x
  have afterParked : parkedList (s.clearInside le scope keep).slots.parkedMap =
      (parkedList s.slots.parkedMap).filter (!(s.subtree le scope).contains ·.occurrence.scope) := by
    rw [made, parkedList_filter_outside]
  have afterHeld : heldList (s.clearInside le scope keep).slots.heldMap =
      (heldList s.slots.heldMap).filter (!(s.subtree le scope).contains ·.scope) := by
    rw [made, heldList_filter (p := fun x => !(s.subtree le scope).contains x)]
  rw [reachEntries_count, reachEntries_count, ← scopes_eq, ← scopes_eq, clearInside_queued indexed, clearInside_items ready,
    clearInside_scopes ready.scopes, afterParked, afterHeld]
  simp only [clearedReach_eq ready.held le, nested, allQueuedTokens, parked_eq, held_eq, List.filter_append,
    List.flatMap_append, List.count_append, List.count_nil, Bool.not_and, Bool.not_not] at *
  omega

/-- Leaving `scope` moves the index by what clearing it does, and by its own entry's position in its parent. -/
theorem leaveScope_reach {s : State} (counted : ReachCounted s) (indexed : TokensIndexed s) (ready : RangeKeyed s)
    (scope : ScopeOccurrenceId) : ReachCounted (s.leaveScope le scope) := by
  have cleared := clearInside_reach (le := le) counted indexed ready scope []
  have made := (leaveScope_eq (le := le) s scope).1
  have keyed := clearInside_keyed (le := le) ready.scopes scope []
  refine cleared.shift [] (((s.clearInside le scope).scopes.filter fun (entry : ScopeOccurrence) => entry.id == scope).flatMap
    ScopeOccurrence.elementReach) (by rw [made, scopes_eq, scopeList_eq, Keyed.values_filter_key (key := ScopeOccurrence.id) keyed]; simp only [Laws.State.reachMark_nil] <;> rfl)
    fun x => ?_
  have split := count_flatMap_filter (s.clearInside le scope).scopes (·.id == scope) ScopeOccurrence.elementReach x
  have tokens : allQueuedTokens (s.leaveScope le scope) = allQueuedTokens (s.clearInside le scope) := by rw [made]; rfl
  have items : (s.leaveScope le scope).openItems = (s.clearInside le scope).openItems := by rw [made]
  have slots : (s.leaveScope le scope).slots.parkedMap = (s.clearInside le scope).slots.parkedMap ∧
      (s.leaveScope le scope).slots.heldMap = (s.clearInside le scope).slots.heldMap := by rw [made]; exact ⟨rfl, rfl⟩
  rw [reachEntries_count, reachEntries_count, tokens, items, slots.1, slots.2, ← scopes_eq, ← scopes_eq,
    leaveScope_scopes ready.scopes]
  simp only [List.count_nil, bne] at *
  omega

/-- Leaving scope occurrences one after another keeps the index counted. -/
theorem leaveAll_reach : ∀ (scopes : List ScopeOccurrence) (t : State), ReachCounted t → TokensIndexed t →
    RangeKeyed t → ReachCounted (scopes.foldl (fun state entry => state.leaveScope le entry.id) t)
  | [], _, counted, _, _ => counted
  | entry :: rest, _, counted, indexed, ready =>
    leaveAll_reach rest _ (leaveScope_reach counted indexed ready entry.id) (leaveScope_tokensIn indexed entry.id)
      (leaveScope_rangeKeyed ready entry.id)

/-- Removing an occurrence leaves the index alone, then moves it by what leaving its scope occurrences does. -/
theorem removeOccurrence_reach {s : State} (counted : ReachCounted s) (indexed : TokensIndexed s) (ready : RangeKeyed s)
    (id : OccurrenceId) : ReachCounted (s.removeOccurrence le id) := by
  rw [removeOccurrence_def]
  exact leaveAll_reach _ _ (withoutRecord_reach counted id) (by rw [withoutRecord_eq]; exact indexed)
    (withoutRecord_rangeKeyed ready id)

/-- Clearing moves the resume index with the runs it drops (`Compensations.dropScopes`). -/
theorem clearInside_resumes {s : State} (counted : ResumesCounted s.slots.compensation) (scope : ScopeOccurrenceId)
    (keep : List OccurrenceId) : ResumesCounted (s.clearInside le scope keep).slots.compensation := by
  obtain ⟨_, made⟩ := clearInside_eq (le := le) s scope keep
  rw [made]
  exact dropScopes_resumes counted _

/-- Leaving a scope occurrence keeps the resume index its clearing keeps. -/
theorem leaveScope_resumes {s : State} (counted : ResumesCounted s.slots.compensation) (scope : ScopeOccurrenceId) :
    ResumesCounted (s.leaveScope le scope).slots.compensation := by
  rw [leaveScope_slots_eq, dropRetainedIn_eq]
  exact clearInside_resumes counted scope []

end Clearing

/-- The runs' resumes hold the positions `Compensations.resumes` counts. -/
theorem resumes_reach (runs : RunMap) :
    ((runList runs).filterMap (·.resume.bind Resume.suspended?)).flatMap Suspended.reach = resumeEntries runs := by
  rw [← flatMap_toList_filterMap, runList_eq, List.flatMap_map, resumeEntries]
  simp only [toRun_eq, Laws.State.runRecordReach_def]

end Kernel.Laws.State
