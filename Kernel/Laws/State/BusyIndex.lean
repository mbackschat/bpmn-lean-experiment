module

public import Kernel.Laws.State.Summarized
public import Kernel.Laws.State.Attached
public import Kernel.Laws.State.Called
public import Kernel.Laws.State.Count

/-! # Laws of the kernel state: the busy index

`State.busyCount` counts `State.busyScopes` (`BusyCounted`, DC21, DC29): each scope occurrence's entry is the number of
entries that keep it busy. Every writer of a field the index summarizes is an owner primitive of the State layer or of
`Kernel.Step` (`scripts/kernel-effects.lean`), so the law is kept once per primitive: each moves the index by the entries
it adds and removes (`BusyCounted.shift`), and a primitive that writes none of those fields leaves the index and the
busy list alone (`BusyCounted.frame`). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel
open Kernel.Laws.State.Keyed

/-! ## The index's two writers -/

theorem busyUnmark_getD (count : TreeMap ScopeOccurrenceId Nat compare) (scopes : List ScopeOccurrenceId)
    (x : ScopeOccurrenceId) : (busyUnmark count scopes).getD x 0 = count.getD x 0 - scopes.count x := by
  induction scopes generalizing count with
  | nil => simp [busyUnmark, countUnmark_nil]
  | cons y rest ih =>
    show (countUnmark count (y :: rest)).getD x 0 = _
    rw [countUnmark_cons]
    show (busyUnmark (if count.getD y 0 ≤ 1 then count.erase y else count.insert y (count.getD y 0 - 1)) rest).getD x 0 = _
    rw [ih, List.count_cons]
    by_cases same : y = x
    · subst same
      split
      · rw [Std.ExtTreeMap.getD_erase_self]; simp; omega
      · rw [Std.ExtTreeMap.getD_insert_self]; simp; omega
    · have apart : ¬ compare y x = .eq := fun h => same (compare_eq_iff_scope.mp h)
      split
      · rw [Std.ExtTreeMap.getD_erase]; simp [apart, same]
      · rw [Std.ExtTreeMap.getD_insert]; simp [apart, same]

/-- A writer that adds the busy entries `added` and removes `removed`, and moves the index by them, keeps it counted. -/
theorem BusyCounted.shift {s t : State} (counted : BusyCounted s) (added removed : List ScopeOccurrenceId)
    (index : t.busyCount = busyUnmark (busyMark s.busyCount added) removed)
    (moved : ∀ x, t.busyScopes.count x + removed.count x = s.busyScopes.count x + added.count x) : BusyCounted t := by
  intro x
  rw [index, busyUnmark_getD, busyMark_getD, counted x]
  have := moved x
  omega

/-- The busy list reads the tokens, the open items, the occurrences, the scope occurrences and the slots alone. -/
theorem busyScopes_congr {s t : State} (tokens : allQueuedTokens t = allQueuedTokens s) (items : t.openItems = s.openItems)
    (occurrences : t.occurrenceMap = s.occurrenceMap) (scopes : t.scopeMap = s.scopeMap) (slots : t.slots = s.slots) :
    t.busyScopes = s.busyScopes := by
  rw [busyScopes_eq, busyScopes_eq, tokens, items, occurrences_eq, occurrences_eq, occurrences, scopes_eq, scopes_eq,
    scopes, slots]

/-- A writer of none of the summarized fields, which leaves the index alone, keeps it counted. -/
theorem BusyCounted.frame {s t : State} (counted : BusyCounted s) (index : t.busyCount = s.busyCount)
    (busy : t.busyScopes = s.busyScopes) : BusyCounted t := by
  intro x; rw [index, busy]; exact counted x

/-- A writer that keeps the index, the tokens, the items, the occurrences, the scope occurrences and what the slots keep
alive, whatever else of the slots it changes, keeps it counted. -/
theorem BusyCounted.kept {s t : State} (counted : BusyCounted s) (index : t.busyCount = s.busyCount)
    (tokens : allQueuedTokens t = allQueuedTokens s) (items : t.openItems = s.openItems)
    (occurrences : t.occurrenceMap = s.occurrenceMap) (scopes : t.scopeMap = s.scopeMap)
    (kept : t.slots.keptAlive = s.slots.keptAlive) : BusyCounted t := by
  intro x
  have before := counted x
  rw [busyScopes_eq] at before
  rw [index, before, busyScopes_eq, tokens, items, occurrences_eq, occurrences_eq, occurrences, scopes_eq, scopes_eq,
    scopes, kept]

/-- A variable write keeps the index counted: the busy list reads no variable. -/
theorem SameButVariables.busy {s t : State} (same : SameButVariables s t) (counted : BusyCounted s) : BusyCounted t :=
  counted.frame same.busyCount (busyScopes_congr same.tokens same.items same.occurrenceMap same.scopeMap same.slots)

/-! ## Counting the busy list by family -/

/-- The busy list as the sum of its families: tokens, open items, begun occurrences, parents and slots. -/
theorem busyScopes_count (s : State) (x : ScopeOccurrenceId) : s.busyScopes.count x =
    ((allQueuedTokens s).map (·.busyScope)).count x + ((itemList s.openItems).flatMap OpenItem.busy).count x +
      (s.occurrences.flatMap Occurrence.busy).count x + (s.scopes.filterMap (·.parent)).count x +
      s.slots.keptAlive.count x := by
  have items : ∀ l : List OpenItem, (l.filter fun item => !item.passive).map (·.scope) = l.flatMap OpenItem.busy := by
    intro l; induction l with
    | nil => rfl
    | cons item rest ih => cases h : item.passive <;> simp [h, Laws.State.openItem_busy_def, ih]
  have occurrences : ∀ l : List Occurrence, (l.filter (·.begun)).map (·.scope) = l.flatMap Occurrence.busy := by
    intro l; induction l with
    | nil => rfl
    | cons occurrence rest ih => cases h : occurrence.begun <;> simp [h, Laws.State.occurrence_busy_def, ih]
  rw [busyScopes_eq, items, occurrences]
  simp only [List.count_append]

theorem count_map_filter {α : Type} (l : List α) (p : α → Bool) (f : α → ScopeOccurrenceId) (x : ScopeOccurrenceId) :
    ((l.filter p).map f).count x + ((l.filter fun a => !p a).map f).count x = (l.map f).count x := by
  induction l with
  | nil => rfl
  | cons a rest ih => cases h : p a <;> simp [h, List.count_cons] <;> omega

/-! ## Preservation by each owner primitive -/

theorem emit_busy {s : State} (counted : BusyCounted s) (flows : List FlowId) (scope : ScopeOccurrenceId)
    (source : Option FlowSource) : BusyCounted (s.emit flows scope source) := by
  refine counted.shift ((flows.map (Token.flow · scope source)).map (·.busyScope)) [] (by rw [emit_eq, busyUnmark_nil]) fun x => ?_
  rw [busyScopes_count, busyScopes_count, emit_eq]
  simp only [allQueuedTokens, occurrences_eq, scopes_eq, List.map_append, List.count_append, List.count_nil]
  omega

theorem deferBegins_busy {s : State} (counted : BusyCounted s) (requests : List BeginRequest) :
    BusyCounted (s.deferBegins requests) := by
  refine counted.shift (((requests.map Token.begin).reverse).map (·.busyScope)) [] (by rw [deferBegins_eq, busyUnmark_nil]) fun x => ?_
  rw [busyScopes_count, busyScopes_count, deferBegins_eq]
  simp only [allQueuedTokens, occurrences_eq, scopes_eq, List.map_append, List.count_append, List.count_nil]
  omega

theorem closeItem_busy {s : State} (counted : BusyCounted s) (keyed : KeyedBy s.openItems) (id : ItemKey) :
    BusyCounted (s.closeItem id) := by
  refine counted.shift [] ((s.openItems[id]?).toList.flatMap OpenItem.busy) (by rw [closeItem_eq, busyMark_nil]) fun x => ?_
  have := count_flatMap_erase (key := OpenItem.id) keyed id OpenItem.busy x
  rw [busyScopes_count, busyScopes_count, closeItem_eq]
  simp only [allQueuedTokens, occurrences_eq, scopes_eq, keptAlive_eq, itemList_toList, values, List.map_append,
    List.count_append, List.count_nil] at *
  omega

theorem closeOwnItems_busy {s : State} (counted : BusyCounted s) (keyed : KeyedBy s.openItems) (id : OccurrenceId) :
    BusyCounted (s.closeOwnItems id) := by
  refine counted.shift [] (((itemList s.openItems).filter (·.id.occurrence == id)).flatMap OpenItem.busy)
    (by rw [closeOwnItems_eq _ _ keyed, busyMark_nil]) fun x => ?_
  have kept := values_filter_val s.openItems fun item => item.id.occurrence != id
  have := count_flatMap_filter (itemList s.openItems) (·.id.occurrence == id) OpenItem.busy x
  rw [busyScopes_count, busyScopes_count, closeOwnItems_eq _ _ keyed]
  simp only [allQueuedTokens, occurrences_eq, scopes_eq, keptAlive_eq, itemList_toList, values, List.map_append,
    List.count_append, List.count_nil] at *
  rw [kept]
  simp only [bne] at *
  omega

theorem putItem_busy {s : State} (counted : BusyCounted s) (keyed : KeyedBy s.openItems) (item : OpenItem) (occurrence : Occurrence) :
    BusyCounted (s.putItem item occurrence) := by
  refine counted.shift item.busy ((s.openItems[item.id]?).toList.flatMap OpenItem.busy) (by rw [putItem_eq]) fun x => ?_
  have := count_flatMap_insert (key := OpenItem.id) keyed (k := item.id) (new := item) rfl OpenItem.busy x
  rw [busyScopes_count, busyScopes_count, putItem_eq]
  simp only [allQueuedTokens, occurrences_eq, scopes_eq, keptAlive_eq, itemList_toList, values, List.map_append,
    List.count_append] at *
  omega

/-- Inserting under an occurrence key moves the keys' scope occurrences by the new key's, less the one it replaces,
which is the same key's. -/
theorem count_scope_insert {β : Type} (m : TreeMap OccurrenceId β compare) (k : OccurrenceId) (v : β) (x : ScopeOccurrenceId) :
    ((m.insert k v).toList.map (·.1.scope)).count x + ((m[k]?).toList.map fun _ => k.scope).count x =
      (m.toList.map (·.1.scope)).count x + [k.scope].count x := by
  have inserted := ((toList_insert_perm_erase (m := m) (unit := k) (value := v)).map (·.1.scope)).count_eq x
  cases found : m[k]? with
  | none =>
    have same : m.erase k = m := Std.ExtTreeMap.ext_getElem? fun a => by
      rw [Std.ExtTreeMap.getElem?_erase]
      split
      · rename_i h; rw [← Std.LawfulEqCmp.eq_of_compare h, found]
      · rfl
    rw [same] at inserted
    simp only [List.map_cons, List.count_cons] at inserted
    simp only [Option.toList_none, List.map_nil, List.count_nil, List.count_singleton]
    omega
  | some old =>
    have erased := ((toList_erase_perm found).map (·.1.scope)).count_eq x
    simp only [List.map_cons, List.count_cons] at inserted erased
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.count_singleton]
    omega

/-- Parking moves the index by the arrival's scope occurrence, less the one its key held before, the same. -/
theorem park_busy {s : State} (counted : BusyCounted s) (waiting : Parked) : BusyCounted (s.park waiting) := by
  refine counted.shift [waiting.occurrence.scope] ((s.slots.parkedMap[waiting.occurrence]?).toList.map fun _ => waiting.occurrence.scope)
    (by rw [park_eq]) fun x => ?_
  have := count_scope_insert s.slots.parkedMap waiting.occurrence waiting.flow x
  rw [busyScopes_count, busyScopes_count, park_eq]
  simp only [allQueuedTokens, occurrences_eq, scopes_eq, keptAlive_eq, parkedList_scopes, itemList_toList,
    List.map_append, List.count_append] at *
  omega

theorem unpark_busy {s : State} (counted : BusyCounted s) (consumed : List Parked) : BusyCounted (s.unpark consumed) := by
  refine counted.shift [] ((State.unparkedOf s.slots.parkedMap consumed).map (·.occurrence.scope)) (by rw [unpark_eq, busyMark_nil])
    fun x => ?_
  have hp := unparkedOf_perm s.slots.parkedMap consumed
  have hc := (List.Perm.map (fun w : Parked => w.occurrence.scope) hp).count_eq x
  rw [hc]
  have := count_map_filter s.slots.parked (consumed.contains ·) (·.occurrence.scope) x
  rw [busyScopes_count, busyScopes_count, unpark_eq]
  simp only [allQueuedTokens, occurrences_eq, scopes_eq, keptAlive_eq, parked_eq, parkedList_filter_consumed,
    itemList_toList, List.map_append, List.count_append, List.count_nil] at *
  omega

/-- A recount from the busy list is counted (`State.renameState`, and the host's decode in TypeScript). -/
theorem BusyCounted.recount (t : State) : BusyCounted { t with busyCount := busyMark ∅ t.busyScopes } := by
  intro x
  rw [busyMark_getD, busyScopes_congr (s := t) (t := { t with busyCount := busyMark ∅ t.busyScopes }) rfl rfl rfl rfl rfl,
    Std.ExtTreeMap.getD_empty, Nat.zero_add]

theorem flatMap_busy_rekind (id : ItemKey) (kind : OpenKind) (l : List (ItemKey × OpenItem)) :
    (l.map fun p => (if p.2.id == id then { p.2 with kind } else p.2)).flatMap OpenItem.busy = (l.map (·.2)).flatMap OpenItem.busy := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.flatMap_cons, ih]
    congr 1
    split <;> simp only [Laws.State.openItem_busy_def, Laws.State.openItem_passive_def]

/-- Changing an open item's kind keeps its scope occurrence and passivity, so the busy list and the index. -/
theorem rekindItem_busy {s : State} (counted : BusyCounted s) (keyed : KeyedBy s.openItems) (id : ItemKey) (kind : OpenKind) :
    BusyCounted (s.rekindItem id kind) := by
  refine counted.shift [] [] (by rw [rekindItem_map keyed, busyMark_nil, busyUnmark_nil]) fun x => ?_
  have := congrArg (List.count x) (flatMap_busy_rekind id kind s.openItems.toList)
  rw [busyScopes_count, busyScopes_count, rekindItem_map keyed]
  simp only [allQueuedTokens, occurrences_eq, scopes_eq, keptAlive_eq, itemList_toList, List.map_append,
    List.count_append, List.count_nil] at *
  simp only [Std.ExtTreeMap.toList_map, List.map_map, Function.comp_def] at *
  omega

/-- `Kernel.Step`'s take of the queued token under `unit`, which moves the index by that token's busy scope. -/
theorem take_busy {s : State} (counted : BusyCounted s) (unit : UnitKey) (reports : IdleReports) (index : TokenIndex)
    (reach : ReachIndex) (reached : List ScopeOccurrenceId) :
    BusyCounted { s with queuedTokens := s.queuedTokens.erase unit, idled := reports, tokensIn := index, reachIn := reach, reporting := reached
                         busyCount := busyUnmark s.busyCount ((s.queuedTokens[unit]?).toList.map (·.busyScope)) } := by
  refine counted.shift [] ((s.queuedTokens[unit]?).toList.map (·.busyScope)) (by rw [busyMark_nil]) fun x => ?_
  rw [busyScopes_count, busyScopes_count]
  cases found : s.queuedTokens[unit]? with
  | none =>
    have same : s.queuedTokens.erase unit = s.queuedTokens := by
      apply Std.ExtTreeMap.ext_getElem?; intro a
      rw [Std.ExtTreeMap.getElem?_erase]
      split
      · rename_i h; rw [← Std.LawfulEqCmp.eq_of_compare h, found]
      · rfl
    simp only [allQueuedTokens, occurrences_eq, scopes_eq, keptAlive_eq, itemList_toList, List.map_append,
    List.count_append, List.count_nil] at *
    rw [same]; simp
  | some token =>
    have := ((values_erase_perm found).map (·.busyScope)).count_eq x
    simp only [allQueuedTokens, occurrences_eq, scopes_eq, keptAlive_eq, itemList_toList, List.map_append,
    List.count_append, List.count_nil] at *
    simp only [List.map_cons, List.count_cons, Option.toList_some, List.map_cons, List.map_nil, List.count_nil] at *
    omega

/-- The commit's empty queue (`Step.orderJournal`), which moves the index by every queued token's busy scope: the queued
part of `allTokens`, whose order the index never reads. -/
theorem unqueueAll_busy {s t : State} (counted : BusyCounted s) (queue : t.queuedTokens = ∅)
    (batch : t.batchTokens = s.batchTokens) (items : t.openItems = s.openItems) (occurrences : t.occurrenceMap = s.occurrenceMap)
    (scopes : t.scopeMap = s.scopeMap)
    (slots : t.slots = { s.slots with parkedBy := t.slots.parkedBy, touchedBodies := t.slots.touchedBodies
                                      compensation := { s.slots.compensation with touchedRuns := t.slots.compensation.touchedRuns
                                                                                  touchedRetained := t.slots.compensation.touchedRetained } })
    (index : t.busyCount = busyUnmark s.busyCount ((s.allTokens.take s.queuedTokens.size).map (·.busyScope))) :
    BusyCounted t := by
  have queued : s.allTokens.take s.queuedTokens.size = s.queuedTokens.toList.map (·.2) := by
    rw [allTokens_eq, allQueuedTokens]
    exact List.take_left' (by rw [List.length_map, Std.ExtTreeMap.length_toList])
  refine counted.shift [] (s.queuedTokens.toList.map (·.2.busyScope)) (by rw [index, queued, List.map_map, busyMark_nil]; rfl) fun x => ?_
  rw [busyScopes_count, busyScopes_count]
  simp only [allQueuedTokens, occurrences_eq, scopes_eq, keptAlive_eq, itemList_toList, List.map_append,
    List.count_append, List.count_nil] at *
  rw [queue, batch, items, occurrences, scopes, slots]
  simp [List.map_map, Function.comp_def]
  omega

/-- Placing a begun occurrence under its key (`State.beginOccurrence`, `State.startReserved`), which moves the index by
its busy entries, less those of the record it replaces. -/
theorem putOccurrence_busy {s : State} (counted : BusyCounted s) (keyed : OccurrencesKeyed s.occurrenceMap)
    (occurrence : Occurrence) :
    BusyCounted { s with occurrenceMap := s.occurrenceMap.insert occurrence.id occurrence, busyCount := s.busyPut occurrence } := by
  refine counted.shift occurrence.busy ((s.occurrenceMap[occurrence.id]?).toList.flatMap Occurrence.busy)
    (busyPut_def s occurrence) fun x => ?_
  have := count_flatMap_insert (key := Occurrence.id) keyed (k := occurrence.id) (new := occurrence) rfl Occurrence.busy x
  rw [busyScopes_count, busyScopes_count]
  simp only [allQueuedTokens, occurrences_eq, scopes_eq, keptAlive_eq, itemList_toList, List.map_append,
    List.count_append] at *
  simp only [occurrenceList_toList, values] at *
  omega

theorem filterMap_parent (l : List ScopeOccurrence) : l.filterMap (·.parent) = l.flatMap (·.parent.toList) := by
  induction l with
  | nil => rfl
  | cons entry rest ih => cases h : entry.parent <;> simp [h, ih]

/-- Entering a scope occurrence moves the index by its parent, less the parent of the entry it replaces. -/
theorem enterScope_busy {frame : Bool} {s : State} (counted : BusyCounted s) (keyed : ScopesKeyed s.scopeMap) (element : ElementId)
    (parent : ScopeOccurrenceId) (locals : List (String × Value)) (occurrence : Option OccurrenceId) :
    BusyCounted (s.enterScope element parent locals occurrence frame).1 := by
  rw [enterScope_eq]
  refine counted.shift _ _ rfl fun x => ?_
  have := count_flatMap_insert (key := ScopeOccurrence.id) keyed (k := parent.child element (.fresh s.issuing s.issueNext))
    (new := { id := parent.child element (.fresh s.issuing s.issueNext), element := some element,
              position := .fresh s.issuing (s.issueNext + 1), occurrence, frame }) rfl (·.parent.toList) x
  rw [busyScopes_count, busyScopes_count]
  simp only [allQueuedTokens, occurrences_eq, scopes_eq, keptAlive_eq, itemList_toList, List.map_append,
    List.count_append] at *
  simp only [scopeList_toList, values, filterMap_parent, ScopeOccurrence.parent] at *
  omega

/-! ## The held occurrences, the disarming, the withdrawal and the record removal -/

/-- Inserting under a key moves a map's values by the new one, less the one it replaces. -/
theorem count_snd_insert {κ β : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] (f : β → ScopeOccurrenceId)
    (m : TreeMap κ β compare) (k : κ) (v : β) (x : ScopeOccurrenceId) :
    ((m.insert k v).toList.map (f ·.2)).count x + ((m[k]?).map f).toList.count x =
      (m.toList.map (f ·.2)).count x + [f v].count x := by
  have inserted := ((toList_insert_perm_erase (m := m) (unit := k) (value := v)).map (f ·.2)).count_eq x
  cases found : m[k]? with
  | none =>
    have same : m.erase k = m := Std.ExtTreeMap.ext_getElem? fun a => by
      rw [Std.ExtTreeMap.getElem?_erase]
      split
      · rename_i h; rw [← Std.LawfulEqCmp.eq_of_compare h, found]
      · rfl
    rw [same] at inserted
    simp only [List.map_cons, List.count_cons] at inserted
    simp only [Option.map_none, Option.toList_none, List.count_nil, List.count_singleton]
    omega
  | some old =>
    have erased := ((toList_erase_perm found).map (f ·.2)).count_eq x
    simp only [List.map_cons, List.count_cons] at inserted erased
    simp only [Option.map_some, Option.toList_some, List.count_singleton]
    omega

/-- Holding an occurrence moves the index by its scope occurrence, less the one its key held before. -/
theorem putHeld_busy {s : State} (counted : BusyCounted s) (occurrence : Occurrence) : BusyCounted (s.putHeld occurrence) := by
  refine counted.shift [occurrence.scope] (((s.slots.heldMap[occurrence.id]?).map (·.scope)).toList) (by rw [putHeld_eq]) fun x => ?_
  have := count_snd_insert (·.scope) s.slots.heldMap occurrence.id { scope := occurrence.scope } x
  rw [busyScopes_count, busyScopes_count, putHeld_eq]
  simp only [allQueuedTokens, occurrences_eq, scopes_eq, keptAlive_eq, heldList_scopes, List.map_append,
    List.count_append] at *
  omega

/-- Disarming a host moves the index by its attached items' busy entries; the reservations it drops are unbegun. -/
theorem disarm_busy {s : State} (counted : BusyCounted s) (ready : RangeKeyed s) (indexed : AttachedIndexed s)
    (host : OccurrenceId) : BusyCounted (s.disarm host) := by
  refine counted.shift [] (((itemList s.openItems).filter (·.attachedTo == some host)).flatMap OpenItem.busy)
    (by rw [disarm_eq ready indexed, busyMark_nil]) fun x => ?_
  have kept := values_filter_val s.openItems fun item => item.attachedTo != some host
  have items := count_flatMap_filter (itemList s.openItems) (·.attachedTo == some host) OpenItem.busy x
  have occurrences := count_flatMap_filter_nil (values s.occurrenceMap) (fun occurrence =>
      occurrence.begun || !((itemList s.openItems).filter (·.attachedTo == some host)).any (·.id.occurrence == occurrence.id))
    Occurrence.busy (fun occurrence _ unkept => by
      simp only [Bool.or_eq_false_iff] at unkept
      simp [Laws.State.occurrence_busy_def, unkept.1]) x
  have occurrencesKept := values_filter_val s.occurrenceMap fun occurrence =>
      occurrence.begun || !((itemList s.openItems).filter (·.attachedTo == some host)).any (·.id.occurrence == occurrence.id)
  rw [busyScopes_count, busyScopes_count, disarm_eq ready indexed]
  simp only [allQueuedTokens, scopes_eq, keptAlive_eq, occurrenceList_toList, itemList_toList, values,
    List.map_append, List.count_append, List.count_nil] at *
  rw [kept, occurrencesKept, occurrences]
  simp only [bne] at *
  omega

/-- Withdrawing the items inside `scope` moves the index by their busy entries. -/
theorem withdrawInside_busy {s : State} (counted : BusyCounted s) (ready : RangeKeyed s) (scope : ScopeOccurrenceId) :
    BusyCounted (s.withdrawInside scope) := by
  refine counted.shift [] (((itemList s.openItems).filter fun item => (s.inside scope).contains item.scope).flatMap OpenItem.busy)
    (by rw [withdrawInside_eq_of ready, busyMark_nil]) fun x => ?_
  have kept := values_filter_val s.openItems fun item => !(s.inside scope).contains item.scope
  have items := count_flatMap_filter (itemList s.openItems) (fun item => (s.inside scope).contains item.scope) OpenItem.busy x
  rw [busyScopes_count, busyScopes_count, withdrawInside_eq_of ready]
  simp only [allQueuedTokens, occurrences_eq, scopes_eq, keptAlive_eq, itemList_toList, values, List.map_append,
    List.count_append, List.count_nil] at *
  rw [kept]
  omega

/-- Removing the record `id` moves the index by its busy entries. -/
theorem withoutRecord_busy {s : State} (counted : BusyCounted s) (keyed : OccurrencesKeyed s.occurrenceMap) (id : OccurrenceId) :
    BusyCounted (s.withoutRecord id) := by
  refine counted.shift [] ((s.occurrences.filter fun (other : Occurrence) => other.id == id).flatMap Occurrence.busy)
    (by rw [withoutRecord_eq_filter keyed, busyMark_nil]) fun x => ?_
  have kept := values_filter_val s.occurrenceMap fun occurrence => occurrence.id != id
  have occurrences := count_flatMap_filter s.occurrences (fun (other : Occurrence) => other.id == id) Occurrence.busy x
  rw [busyScopes_count, busyScopes_count, withoutRecord_eq_filter keyed]
  simp only [allQueuedTokens, scopes_eq, keptAlive_eq, occurrenceList_toList, values, List.map_append,
    List.count_append, List.count_nil] at *
  rw [kept]
  simp only [bne] at *
  omega

/-- The closure's take of the token queued under `unit` moves the index by that token's busy scope. -/
theorem takeToken_busy {s : State} (counted : BusyCounted s) (unit : UnitKey) : BusyCounted (s.takeToken unit) := by
  rw [takeToken_eq]
  exact take_busy counted unit _ _ _ _

/-- Queueing a micro-step's batch moves its tokens into the queue, the index by each queued token one replaces. -/
theorem queueBatch_busy {s : State} (counted : BusyCounted s) (unit : UnitKey) (grouped : Nat → Option UnitKey) :
    BusyCounted (s.queueBatch unit grouped) := by
  have moved := (foldl_insert_perm unit.tokenUnit (fun _ _ same => (UnitKey.tokenUnit_inj.mp same).2) s.batchTokens.zipIdx
    s.queuedTokens (by rw [List.zipIdx_map_snd]; exact List.nodup_range' ..)).map (·.busyScope)
  rw [List.zipIdx_map_fst] at moved
  have inserted : (s.queueBatch unit grouped).queuedTokens = s.batchTokens.zipIdx.foldl
      (fun queued (token, index) => queued.insert (unit.tokenUnit index) token) s.queuedTokens := by
    rw [queueBatch_grouped_eq]
  have batch : (s.queueBatch unit grouped).batchTokens = [] := by rw [queueBatch_grouped_eq]
  have items : (s.queueBatch unit grouped).openItems = s.openItems := by rw [queueBatch_grouped_eq]
  have occurrences : (s.queueBatch unit grouped).occurrenceMap = s.occurrenceMap := by rw [queueBatch_grouped_eq]
  have scopes : (s.queueBatch unit grouped).scopeMap = s.scopeMap := by rw [queueBatch_grouped_eq]
  have slots : (s.queueBatch unit grouped).slots = s.slots := by rw [queueBatch_grouped_eq]
  refine counted.shift [] ((s.batchTokens.zipIdx.filterMap fun (entry : Token × Nat) =>
    s.queuedTokens[unit.tokenUnit entry.2]?).map (·.busyScope)) (by rw [queueBatch_grouped_eq, List.map_filterMap, busyMark_nil]) fun x => ?_
  rw [busyScopes_count, busyScopes_count, occurrences_eq, occurrences_eq, scopes_eq, scopes_eq, items, occurrences, scopes,
    slots]
  have := (List.perm_iff_count.mp moved) x
  simp only [allQueuedTokens, inserted, batch, List.append_nil, List.map_append, List.count_append, List.count_nil] at this ⊢
  omega

/-! ## Beginning, calling and starting -/

/-- A begun occurrence moves the index by its busy entries, less those of the record it replaces and, in DC26, those of
the reservation's record it drops. -/
theorem beginOccurrence_busy {s : State} (counted : BusyCounted s) (keyed : OccurrencesKeyed s.occurrenceMap)
    (request : BeginRequest) (role : ActivationRole) (sourceType : String) :
    BusyCounted (s.beginOccurrence request role sourceType).1 := by
  obtain ⟨base, issued, placed⟩ := beginOccurrence_placed s request role sourceType
  obtain ⟨issueNext, draft, based, made⟩ := placed
  have based' : BusyCounted base ∧ OccurrencesKeyed base.occurrenceMap := by
    rcases based with rfl | ⟨id, rfl⟩
    · exact ⟨counted, keyed⟩
    · have busy := withoutRecord_busy counted keyed id
      rw [withoutRecord_eq] at busy
      exact ⟨busy.frame rfl (busyScopes_congr rfl rfl rfl rfl rfl), Keyed.keyedOn_erase keyed _⟩
  rw [made]
  exact (putOccurrence_busy based'.1 based'.2 _).frame rfl (busyScopes_congr rfl rfl rfl rfl rfl)

/-- Entering a called instance moves the index as entering its root scope occurrence does: the called root's record
differs only in the instance it calls, and the instance entry keeps nothing alive. -/
theorem enterCalled_busy {s : State} (counted : BusyCounted s) (keyed : ScopesKeyed s.scopeMap) (program : Program)
    (call : Occurrence) (variables : List (String × Value)) (definition : DefinitionRef) (businessKey : Option String) :
    BusyCounted (s.enterCalled program call variables definition businessKey).1 := by
  rw [enterCalled_eq]
  refine counted.shift _ _ rfl fun x => ?_
  have := count_flatMap_insert (key := ScopeOccurrence.id) keyed (k := call.scope.child call.element (.fresh s.issuing s.issueNext))
    (new := { id := call.scope.child call.element (.fresh s.issuing s.issueNext), element := some call.element,
              position := .fresh s.issuing (s.issueNext + 1), occurrence := some call.id
              calledInstance := some ((s.instanceOf call.scope).calledBy (program.publicId call.element) call.activation) })
    rfl (·.parent.toList) x
  rw [busyScopes_count, busyScopes_count]
  simp only [allQueuedTokens, occurrences_eq, scopes_eq, keptAlive_eq, itemList_toList, List.map_append,
    List.count_append] at *
  simp only [scopeList_toList, values, filterMap_parent, ScopeOccurrence.parent] at *
  omega

/-- A fresh instance counts nothing busy: no token, item or occurrence, and its root has no parent. -/
theorem initial_busy (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    BusyCounted (State.initial instanceId variables businessKey) := by
  rw [initial_eq]
  intro x
  have root := ((toList_insert_perm_erase (m := (∅ : ScopeMap)) (unit := State.root)
    (value := { id := State.root, element := none, position := 0 })).map (·.2)).filterMap (·.parent)
  rw [busyScopes_count, scopes_eq, scopeList_toList]; rw [root.count_eq]
  simp [allQueuedTokens, keptAlive_eq, itemList_toList, occurrenceList_toList, heldList_scopes,
    root_eq]

/-- A reservation adds an unbegun occurrence, which keeps nothing busy, under a key no occurrence holds, or nothing. -/
theorem Reserves.busy {before after : State} {element : ElementId} {scope : ScopeOccurrenceId} {reserved : Occurrence}
    (counted : BusyCounted before) (keyed : OccurrencesKeyed before.occurrenceMap)
    {counter : ActivationRole} {continuation : Continuation} {released : Option FlowSource} (reserves : Reserves before after element scope reserved counter continuation released) : BusyCounted after := by
  refine counted.shift [] [] (by rw [reserves.busyCount, busyMark_nil, busyUnmark_nil]) fun x => ?_
  have occurrences : ((values after.occurrenceMap).flatMap Occurrence.busy).count x =
      ((values before.occurrenceMap).flatMap Occurrence.busy).count x := by
    rw [reserves.occurrenceMap]
    by_cases held : reserved.id ∈ before.occurrenceMap
    · congr 3
      exact Std.ExtTreeMap.ext_getElem? fun y => by
        rw [Std.ExtTreeMap.getElem?_insertIfNew]; simp [held]
    · have same : before.occurrenceMap.insertIfNew reserved.id reserved = before.occurrenceMap.insert reserved.id reserved :=
        Std.ExtTreeMap.ext_getElem? fun y => by
          rw [Std.ExtTreeMap.getElem?_insertIfNew, Std.ExtTreeMap.getElem?_insert]; simp [held]
      have := count_flatMap_insert keyed (k := reserved.id) (new := reserved) rfl Occurrence.busy x
      rw [same]
      simp [Std.ExtTreeMap.getElem?_eq_none held, Laws.State.occurrence_busy_def, reserves.unbegun] at this
      omega
  rw [busyScopes_count, busyScopes_count, reserves.tokens, reserves.itemMap.1, scopes_eq, scopes_eq, reserves.scopeMap,
    reserves.slots, occurrences_eq, occurrences_eq, occurrenceList_toList, occurrenceList_toList]
  simp only [values] at occurrences
  simp only [List.count_nil]
  omega

/-- Starting a reservation where it stands moves the index by its now begun record's entry. -/
theorem startReserved_busy {s : State} (counted : BusyCounted s) (keyed : OccurrencesKeyed s.occurrenceMap)
    (occurrence : Occurrence) (sourceType : String) : BusyCounted (s.startReserved occurrence sourceType).1 := by
  cases begun : occurrence.begun
  · obtain ⟨draft, made⟩ := startReserved_placed s occurrence sourceType begun
    rw [made]
    exact (putOccurrence_busy counted keyed _).frame rfl (busyScopes_congr rfl rfl rfl rfl rfl)
  · rw [startReserved_begun s sourceType begun]
    exact counted

/-! ## Clearing and leaving a scope occurrence -/

section Clearing

variable {le : Issue → Issue → Bool}

/-- What clearing keeps of each family the busy list reads: the queued tokens, open items, occurrences, scope
occurrences and slot waits outside the subtree, and the items and occurrences `keep` names. -/
theorem clearInside_items {s : State} (ready : RangeKeyed s) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    itemList (s.clearInside le scope keep).openItems = (itemList s.openItems).filter fun item =>
      !(s.subtree le scope).contains item.scope || keep.contains item.id.occurrence := by
  obtain ⟨_, made⟩ := clearInside_eq_of (le := le) ready scope keep
  rw [made]; simp only [itemList_toList]; exact Keyed.values_filter_val _ _

theorem clearInside_keptAlive {s : State} (ready : RangeKeyed s) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    (s.clearInside le scope keep).slots.keptAlive = s.slots.keptAlive.filter (!(s.subtree le scope).contains ·) := by
  obtain ⟨_, made⟩ := clearInside_eq_of (le := le) ready scope keep
  rw [made]
  simp only [keptAlive_eq, heldList_filter (p := fun x => !(s.subtree le scope).contains x), parkedList_filter_outside,
    List.filter_append, List.filter_map]; rfl

/-- Clearing the subtree of `scope` moves the index by every busy entry inside it: its tokens, the items and
occurrences it does not keep, the parents of its nested scope occurrences, and the slots' waits there. -/
theorem clearInside_busy {s : State} (counted : BusyCounted s) (indexed : TokensIndexed s) (ready : RangeKeyed s)
    (scope : ScopeOccurrenceId) (keep : List OccurrenceId) : BusyCounted (s.clearInside le scope keep) := by
  refine counted.shift [] _ ((clearInside_busyCount (le := le) ready scope keep).trans (by rw [busyMark_nil])) fun x => ?_
  have taken := indexed.taken_count (s.subtree le scope) x
  have queued := count_map_filter (s.queuedTokens.toList.map (·.2)) ((s.subtree le scope).contains ·.busyScope) (·.busyScope) x
  have batch := count_map_filter s.batchTokens ((s.subtree le scope).contains ·.busyScope) (·.busyScope) x
  have items := count_flatMap_filter (itemList s.openItems)
    (fun item => (s.subtree le scope).contains item.scope && !keep.contains item.id.occurrence) OpenItem.busy x
  have occurrences := count_flatMap_filter s.occurrences
    (fun occurrence => (s.subtree le scope).contains occurrence.scope && !keep.contains occurrence.id) Occurrence.busy x
  have scopes := count_flatMap_filter s.scopes (((s.subtree le scope).filter (· != scope)).contains ·.id) (·.parent.toList) x
  have kept := count_map_filter s.slots.keptAlive (s.subtree le scope).contains id x
  rw [busyScopes_count, busyScopes_count, clearInside_queued indexed, clearInside_items ready, clearInside_occurrences ready,
    clearInside_scopes ready.scopes,
    clearInside_keptAlive ready]
  simp only [allQueuedTokens, List.filter_append, List.map_append, filterMap_parent, List.count_append, List.count_nil,
    List.map_id, Bool.not_and, Bool.not_not] at *
  omega

/-- Leaving `scope` moves the index by what clearing it does, and by its own entry's parent. -/
theorem leaveScope_busy {s : State} (counted : BusyCounted s) (indexed : TokensIndexed s) (ready : RangeKeyed s)
    (scope : ScopeOccurrenceId) : BusyCounted (s.leaveScope le scope) := by
  have cleared := clearInside_busy (le := le) counted indexed ready scope []
  have made := (leaveScope_eq (le := le) s scope).1
  have tokens : allQueuedTokens (s.leaveScope le scope) = allQueuedTokens (s.clearInside le scope) := by rw [made]; rfl
  have items : (s.leaveScope le scope).openItems = (s.clearInside le scope).openItems := by rw [made]
  have occurrences : (s.leaveScope le scope).occurrences = (s.clearInside le scope).occurrences := by rw [made]
  have kept : (s.leaveScope le scope).slots.keptAlive = (s.clearInside le scope).slots.keptAlive := by
    rw [made]; simp only [keptAlive_eq]
  refine cleared.shift [] (((s.clearInside le scope).scopes.filter fun (entry : ScopeOccurrence) => entry.id == scope).filterMap
    (·.parent)) ((leaveScope_busyCount ready.scopes scope).trans (by rw [busyMark_nil])) fun x => ?_
  have split := count_flatMap_filter (s.clearInside le scope).scopes (·.id == scope) (·.parent.toList) x
  rw [busyScopes_count, busyScopes_count, tokens, items, occurrences, kept, leaveScope_scopes ready.scopes]
  simp only [filterMap_parent, List.count_nil, bne] at *
  omega

/-- Leaving scope occurrences one after another keeps the index counted. -/
theorem leaveAll_busy : ∀ (scopes : List ScopeOccurrence) (t : State), BusyCounted t → TokensIndexed t →
    RangeKeyed t → BusyCounted (scopes.foldl (fun state entry => state.leaveScope le entry.id) t)
  | [], _, counted, _, _ => counted
  | entry :: rest, _, counted, indexed, ready =>
    leaveAll_busy rest _ (leaveScope_busy counted indexed ready entry.id) (leaveScope_tokensIn indexed entry.id)
      (leaveScope_rangeKeyed ready entry.id)

/-- Removing an occurrence moves the index by its record's busy entries, then by what leaving its scope occurrences
does. -/
theorem removeOccurrence_busy {s : State} (counted : BusyCounted s) (indexed : TokensIndexed s) (ready : RangeKeyed s)
    (id : OccurrenceId) : BusyCounted (s.removeOccurrence le id) := by
  rw [removeOccurrence_def]
  exact leaveAll_busy _ _ (withoutRecord_busy counted ready.occurrences id) (by rw [withoutRecord_eq]; exact indexed)
    (withoutRecord_rangeKeyed ready id)

end Clearing

/-! ## Compactness by each owner primitive

Each primitive moves the index by marks and unmarks alone (`BusyCompact.shift`), the same moves its count law names. -/

theorem SameButVariables.busyCompact {s t : State} (same : SameButVariables s t) (compact : BusyCompact s) : BusyCompact t :=
  compact.frame same.busyCount

theorem emit_busyCompact {s : State} (compact : BusyCompact s) (flows : List FlowId) (scope : ScopeOccurrenceId)
    (source : Option FlowSource) : BusyCompact (s.emit flows scope source) :=
  compact.shift ((flows.map (Token.flow · scope source)).map (·.busyScope)) [] (by rw [emit_eq, busyUnmark_nil])

theorem deferBegins_busyCompact {s : State} (compact : BusyCompact s) (requests : List BeginRequest) :
    BusyCompact (s.deferBegins requests) :=
  compact.shift (((requests.map Token.begin).reverse).map (·.busyScope)) [] (by rw [deferBegins_eq, busyUnmark_nil])

theorem closeItem_busyCompact {s : State} (compact : BusyCompact s) (id : ItemKey) : BusyCompact (s.closeItem id) :=
  compact.shift [] ((s.openItems[id]?).toList.flatMap OpenItem.busy) (by rw [closeItem_eq, busyMark_nil])

theorem closeOwnItems_busyCompact {s : State} (compact : BusyCompact s) (keyed : KeyedBy s.openItems) (id : OccurrenceId) :
    BusyCompact (s.closeOwnItems id) :=
  compact.shift [] (((itemList s.openItems).filter (·.id.occurrence == id)).flatMap OpenItem.busy)
    (by rw [closeOwnItems_eq _ _ keyed, busyMark_nil])

theorem putItem_busyCompact {s : State} (compact : BusyCompact s) (item : OpenItem) (occurrence : Occurrence) :
    BusyCompact (s.putItem item occurrence) :=
  compact.shift item.busy ((s.openItems[item.id]?).toList.flatMap OpenItem.busy) (by rw [putItem_eq])

theorem park_busyCompact {s : State} (compact : BusyCompact s) (waiting : Parked) : BusyCompact (s.park waiting) :=
  compact.shift [waiting.occurrence.scope] ((s.slots.parkedMap[waiting.occurrence]?).toList.map fun _ => waiting.occurrence.scope)
    (by rw [park_eq])

theorem unpark_busyCompact {s : State} (compact : BusyCompact s) (consumed : List Parked) : BusyCompact (s.unpark consumed) :=
  compact.shift [] ((State.unparkedOf s.slots.parkedMap consumed).map (·.occurrence.scope)) (by rw [unpark_eq, busyMark_nil])

theorem BusyCompact.recount (t : State) : BusyCompact { t with busyCount := busyMark ∅ t.busyScopes } :=
  countMark_noZero (fun _ => by simp) t.busyScopes

theorem take_busyCompact {s : State} (compact : BusyCompact s) (unit : UnitKey) (reports : IdleReports) (index : TokenIndex)
    (reach : ReachIndex) (reached : List ScopeOccurrenceId) :
    BusyCompact { s with queuedTokens := s.queuedTokens.erase unit, idled := reports, tokensIn := index, reachIn := reach, reporting := reached
                         busyCount := busyUnmark s.busyCount ((s.queuedTokens[unit]?).toList.map (·.busyScope)) } :=
  compact.shift [] ((s.queuedTokens[unit]?).toList.map (·.busyScope)) (by rw [busyMark_nil])

theorem unqueueAll_busyCompact {s t : State} (compact : BusyCompact s)
    (index : t.busyCount = busyUnmark s.busyCount ((s.allTokens.take s.queuedTokens.size).map (·.busyScope))) :
    BusyCompact t :=
  compact.shift [] _ (by rw [index, busyMark_nil])

theorem putOccurrence_busyCompact {s : State} (compact : BusyCompact s) (occurrence : Occurrence) :
    BusyCompact { s with occurrenceMap := s.occurrenceMap.insert occurrence.id occurrence, busyCount := s.busyPut occurrence } :=
  compact.shift occurrence.busy ((s.occurrenceMap[occurrence.id]?).toList.flatMap Occurrence.busy) (busyPut_def s occurrence)

theorem enterScope_busyCompact {frame : Bool} {s : State} (compact : BusyCompact s) (element : ElementId)
    (parent : ScopeOccurrenceId) (locals : List (String × Value)) (occurrence : Option OccurrenceId) :
    BusyCompact (s.enterScope element parent locals occurrence frame).1 := by
  rw [enterScope_eq]
  exact compact.shift _ _ rfl

theorem putHeld_busyCompact {s : State} (compact : BusyCompact s) (occurrence : Occurrence) : BusyCompact (s.putHeld occurrence) :=
  compact.shift [occurrence.scope] (((s.slots.heldMap[occurrence.id]?).map (·.scope)).toList) (by rw [putHeld_eq])

theorem disarm_busyCompact {s : State} (compact : BusyCompact s) (ready : RangeKeyed s) (indexed : AttachedIndexed s)
    (host : OccurrenceId) : BusyCompact (s.disarm host) :=
  compact.shift [] (((itemList s.openItems).filter (·.attachedTo == some host)).flatMap OpenItem.busy)
    (by rw [disarm_eq ready indexed, busyMark_nil])

theorem withdrawInside_busyCompact {s : State} (compact : BusyCompact s) (ready : RangeKeyed s) (scope : ScopeOccurrenceId) :
    BusyCompact (s.withdrawInside scope) :=
  compact.shift [] (((itemList s.openItems).filter fun item => (s.inside scope).contains item.scope).flatMap OpenItem.busy)
    (by rw [withdrawInside_eq_of ready, busyMark_nil])

theorem withoutRecord_busyCompact {s : State} (compact : BusyCompact s) (keyed : OccurrencesKeyed s.occurrenceMap) (id : OccurrenceId) :
    BusyCompact (s.withoutRecord id) :=
  compact.shift [] ((s.occurrences.filter fun (other : Occurrence) => other.id == id).flatMap Occurrence.busy)
    (by rw [withoutRecord_eq_filter keyed, busyMark_nil])

theorem takeToken_busyCompact {s : State} (compact : BusyCompact s) (unit : UnitKey) : BusyCompact (s.takeToken unit) := by
  rw [takeToken_eq]
  exact take_busyCompact compact unit _ _ _ _

theorem queueBatch_busyCompact {s : State} (compact : BusyCompact s) (unit : UnitKey) (grouped : Nat → Option UnitKey) :
    BusyCompact (s.queueBatch unit grouped) :=
  compact.shift [] ((s.batchTokens.zipIdx.filterMap fun (entry : Token × Nat) =>
    s.queuedTokens[unit.tokenUnit entry.2]?).map (·.busyScope)) (by rw [queueBatch_grouped_eq, List.map_filterMap, busyMark_nil])

theorem beginOccurrence_busyCompact {s : State} (compact : BusyCompact s) (keyed : OccurrencesKeyed s.occurrenceMap)
    (request : BeginRequest) (role : ActivationRole) (sourceType : String) :
    BusyCompact (s.beginOccurrence request role sourceType).1 := by
  obtain ⟨base, issued, placed⟩ := beginOccurrence_placed s request role sourceType
  obtain ⟨issueNext, draft, based, made⟩ := placed
  have based' : BusyCompact base := by
    rcases based with rfl | ⟨id, rfl⟩
    · exact compact
    · have busy := withoutRecord_busyCompact compact keyed id
      rw [withoutRecord_eq] at busy
      exact busy.frame rfl
  rw [made]
  exact (putOccurrence_busyCompact based' _).frame rfl

theorem enterCalled_busyCompact {s : State} (compact : BusyCompact s) (program : Program)
    (call : Occurrence) (variables : List (String × Value)) (definition : DefinitionRef) (businessKey : Option String) :
    BusyCompact (s.enterCalled program call variables definition businessKey).1 := by
  rw [enterCalled_eq]
  exact compact.shift _ _ rfl

theorem initial_busyCompact (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    BusyCompact (State.initial instanceId variables businessKey) := by
  rw [initial_eq]
  intro x
  simp

theorem Reserves.busyCompact {before after : State} {element : ElementId} {scope : ScopeOccurrenceId} {reserved : Occurrence}
    (compact : BusyCompact before) {counter : ActivationRole} {continuation : Continuation} {released : Option FlowSource}
    (reserves : Reserves before after element scope reserved counter continuation released) : BusyCompact after :=
  compact.shift [] [] (by rw [reserves.busyCount, busyMark_nil, busyUnmark_nil])

theorem startReserved_busyCompact {s : State} (compact : BusyCompact s) (occurrence : Occurrence) (sourceType : String) :
    BusyCompact (s.startReserved occurrence sourceType).1 := by
  cases begun : occurrence.begun
  · obtain ⟨draft, made⟩ := startReserved_placed s occurrence sourceType begun
    rw [made]
    exact (putOccurrence_busyCompact compact _).frame rfl
  · rw [startReserved_begun s sourceType begun]
    exact compact

section ClearingCompact

variable {le : Issue → Issue → Bool}

theorem clearInside_busyCompact {s : State} (compact : BusyCompact s) (ready : RangeKeyed s)
    (scope : ScopeOccurrenceId) (keep : List OccurrenceId) : BusyCompact (s.clearInside le scope keep) :=
  compact.shift [] _ ((clearInside_busyCount (le := le) ready scope keep).trans (by rw [busyMark_nil]))

theorem leaveScope_busyCompact {s : State} (compact : BusyCompact s) (ready : RangeKeyed s)
    (scope : ScopeOccurrenceId) : BusyCompact (s.leaveScope le scope) :=
  (clearInside_busyCompact (le := le) compact ready scope []).shift [] _
    ((leaveScope_busyCount ready.scopes scope).trans (by rw [busyMark_nil]))

theorem leaveAll_busyCompact : ∀ (scopes : List ScopeOccurrence) (t : State), BusyCompact t →
    RangeKeyed t → BusyCompact (scopes.foldl (fun state entry => state.leaveScope le entry.id) t)
  | [], _, compact, _ => compact
  | entry :: rest, _, compact, ready =>
    leaveAll_busyCompact rest _ (leaveScope_busyCompact compact ready entry.id) (leaveScope_rangeKeyed ready entry.id)

theorem removeOccurrence_busyCompact {s : State} (compact : BusyCompact s) (ready : RangeKeyed s)
    (id : OccurrenceId) : BusyCompact (s.removeOccurrence le id) := by
  rw [removeOccurrence_def]
  exact leaveAll_busyCompact _ _ (withoutRecord_busyCompact compact ready.occurrences id) (withoutRecord_rangeKeyed ready id)

end ClearingCompact

/-- `State.idle` reads the index as the content it summarizes (DC29): where the index counts the busy list, idleness is
the absence from it. -/
theorem idle_busyScopes {s : State} (counted : BusyCounted s) (scope : ScopeOccurrenceId) :
    s.idle scope = !s.busyScopes.contains scope := by
  rw [idle_def]
  rw [counted scope]
  cases member : s.busyScopes.contains scope <;> simp_all [List.count_eq_zero]

end Kernel.Laws.State
