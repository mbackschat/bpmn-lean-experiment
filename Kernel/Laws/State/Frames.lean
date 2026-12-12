module

public import Kernel.Laws.State.Invariant
public import Kernel.State.Removal

/-! # Laws of the kernel state: frames

What `WellFormed` keeps through a change of the fields it reads, stated over the fields alone: the phases of `Step` that
only drop or reorder entries (`Narrows`), a change of status and failure, and a change of the variable sets alone
(`SameButVariables`); `Kernel.Laws.State.Clear` adds the changes that remove entries along the scope tree. A frame states
what an operation does to the process instance of the scope occurrences that stand (`State.instanceOf`), since keys read
it and this module reads no body; `Kernel.Laws.State` proves it of each operation. It opens with how the commit's
renaming clause `RenameCovered` passes through such changes (`RenameCovered.shrink`). Nothing executable imports this
module.
-/

@[expose] public section

namespace Kernel.Laws.State

variable {program : Program}

open Kernel

/-! ## What the commit's renaming fixes, kept

How `RenameCovered` passes through a change: each clause reads one family under its key, the issue table, the standing
scope occurrences or the queued begins, so a change that keeps every entry it does not remove, grows the issue table and
removes no held occurrence's or record's scope occurrence keeps it (`RenameCovered.shrink`); a change that adds entries
proves the clause of each new one. -/

/-- An issued continuation stays issued while the histories grow. -/
theorem ContinuationIssued.grow {s t : State} (scopes : ScopeGrows s t) (occurrences : OccurrenceGrows s t) :
    ∀ {continuation : Continuation}, ContinuationIssued s continuation → ContinuationIssued t continuation :=
  fun issued => ⟨fun body same => occurrences _ (issued.body body same), fun run same => scopes.issued (issued.run run same)⟩

theorem BeginCovered.grow {s t : State} (scopes : ScopeGrows s t) (occurrences : OccurrenceGrows s t)
    {request : BeginRequest} (covered : BeginCovered s request) : BeginCovered t request :=
  ⟨covered.1.grow scopes occurrences, covered.2⟩

/-- **A change that removes entries keeps `RenameCovered`**: it keeps every scope occurrence, occurrence and item it does
not remove, adding only scope occurrences under fresh keys no standing one holds, grows the issue table and the
histories, keeps every held occurrence and record it does not remove with its scope occurrence standing, keeps the
marks, and queues only begins whose continuation `before` covers. -/
theorem RenameCovered.extend {before after : State} (covered : RenameCovered before)
    (scopes : ∀ entry ∈ after.scopes, entry ∈ before.scopes ∨ entry.id.fresh = true ∧ entry.id ∉ standingKeys before)
    (occurrences : ∀ occurrence ∈ after.occurrences, occurrence ∈ before.occurrences)
    (items : ∀ item ∈ itemList after.openItems, item ∈ itemList before.openItems)
    (table : TableGrows before after) (grows : ScopeGrows before after) (issued : OccurrenceGrows before after)
    (held : ∀ (k : OccurrenceId) v, after.slots.heldMap[k]? = some v → before.slots.heldMap[k]? = some v ∧ k.scope ∈ standingKeys after)
    (bodies : ∀ (k : OccurrenceId) (v : MultiInstanceRecord), after.slots.multiInstanceMap[k]? = some v →
      before.slots.multiInstanceMap[k]? = some v ∧ v.scope ∈ standingKeys after)
    (marks : ∀ k, before.slots.touchedBodies.contains k = true → after.slots.touchedBodies.contains k = true)
    (queued : ∀ request, Queued after request → BeginCovered before request)
    (runs : ∀ run ∈ after.slots.compensation.runs, run ∈ before.slots.compensation.runs ∧ run.scope ∈ standingKeys after)
    (counts : ∀ k, Counted before k → Counted after k)
    (kept : MarksKept before.slots.compensation after.slots.compensation)
    (order : before.nextOrder ≤ after.nextOrder := by exact Nat.le_refl _) :
    RenameCovered after where
  scopes entry member committed := by
    rcases scopes entry member with old | ⟨fresh, -⟩
    · exact covered.scopes entry old committed
    · rw [fresh] at committed; cases committed
  occurrences occurrence member := covered.occurrences occurrence (occurrences occurrence member)
  continuations occurrence member := (covered.continuations occurrence (occurrences occurrence member)).grow grows issued
  activations occurrence member unit index fresh :=
    let ⟨slot, tabled⟩ := covered.activations occurrence (occurrences occurrence member) unit index fresh
    ⟨slot, table _ _ tabled⟩
  itemPositions item member unit index fresh := table _ _ (covered.itemPositions item (items item member) unit index fresh)
  items item member := covered.items item (items item member)
  held k v found :=
    let ⟨was, standing⟩ := held k v found
    let ⟨same, _, heldIssued⟩ := covered.held k v was
    ⟨same, standing, issued _ heldIssued⟩
  bodies k v found := by
    obtain ⟨was, standing⟩ := bodies k v found
    obtain ⟨before', parent⟩ := covered.bodies k v was
    refine ⟨standing, fun entry member named => ?_⟩
    rcases scopes entry member with old | ⟨-, unstanding⟩
    · exact parent entry old named
    · exact absurd (named ▸ before') unstanding
  touched k v found committed unmarked := by
    obtain ⟨was, -⟩ := bodies k v found
    refine covered.touched k v was committed ?_
    cases mark : before.slots.touchedBodies.contains k
    · rfl
    · rw [marks k mark] at unmarked; cases unmarked
  begins request member := (queued request member).grow grows issued
  runsStanding run member := (runs run member).2
  resumesIssued run member := (covered.resumesIssued run (runs run member).1).grow grows
  runTriggers run member := counts _ (covered.runTriggers run (runs run member).1)
  records := covered.records.keep table grows issued (fun run member => (runs run member).1)
    (fun k record found => kept.retained k record found) order
  committed := covered.committed.keep (fun run member => (runs run member).1) kept

/-- `RenameCovered.extend` for a change that adds no scope occurrence. -/
theorem RenameCovered.shrink {before after : State} (covered : RenameCovered before)
    (scopes : ∀ entry ∈ after.scopes, entry ∈ before.scopes)
    (occurrences : ∀ occurrence ∈ after.occurrences, occurrence ∈ before.occurrences)
    (items : ∀ item ∈ itemList after.openItems, item ∈ itemList before.openItems)
    (table : TableGrows before after) (grows : ScopeGrows before after) (issued : OccurrenceGrows before after)
    (held : ∀ (k : OccurrenceId) v, after.slots.heldMap[k]? = some v → before.slots.heldMap[k]? = some v ∧ k.scope ∈ standingKeys after)
    (bodies : ∀ (k : OccurrenceId) (v : MultiInstanceRecord), after.slots.multiInstanceMap[k]? = some v →
      before.slots.multiInstanceMap[k]? = some v ∧ v.scope ∈ standingKeys after)
    (marks : ∀ k, before.slots.touchedBodies.contains k = true → after.slots.touchedBodies.contains k = true)
    (queued : ∀ request, Queued after request → BeginCovered before request)
    (runs : ∀ run ∈ after.slots.compensation.runs, run ∈ before.slots.compensation.runs ∧ run.scope ∈ standingKeys after)
    (counts : ∀ k, Counted before k → Counted after k)
    (kept : MarksKept before.slots.compensation after.slots.compensation)
    (order : before.nextOrder ≤ after.nextOrder := by exact Nat.le_refl _) :
    RenameCovered after :=
  covered.extend (fun entry member => .inl (scopes entry member)) occurrences items table grows issued held bodies marks queued
    runs counts kept order

/-- Replacing the open items, and the item indexes beside them, by ones that each keep an old item's identity, order
position and host keeps `RenameCovered`: no other clause reads the items. -/
theorem RenameCovered.reitem {s : State} (covered : RenameCovered s) {items : OpenItems}
    (kept : ∀ item ∈ itemList items, ∃ old ∈ itemList s.openItems, old.id = item.id ∧ old.position = item.position ∧
      old.attachedTo = item.attachedTo) (attached : ItemIndex OccurrenceId := s.attached)
    (elements : ItemIndex String := s.elements) (reachIn : ReachIndex := s.reachIn)
    (reporting : List ScopeOccurrenceId := s.reporting) :
    RenameCovered { s with openItems := items, attached, elements, reachIn, reporting } where
  scopes := covered.scopes
  occurrences := covered.occurrences
  continuations := covered.continuations
  activations := covered.activations
  itemPositions item member unit index fresh := by
    obtain ⟨old, inside, -, ⟨position, -⟩⟩ := kept item member
    exact covered.itemPositions old inside unit index (position ▸ fresh)
  items item member committed := by
    obtain ⟨old, inside, id, ⟨position, attached⟩⟩ := kept item member
    rw [← position, ← attached]
    exact covered.items old inside (id ▸ committed)
  held := covered.held
  bodies := covered.bodies
  touched := covered.touched
  begins := covered.begins
  runsStanding := covered.runsStanding
  resumesIssued := covered.resumesIssued
  runTriggers := covered.runTriggers
  records := covered.records.keep (.refl _) (.of_same rfl rfl (.refl _)) (.of_same rfl rfl rfl (.refl _)) (fun _ => id)
    fun _ _ => id
  committed := covered.committed

/-- An item added under a fresh key whose fresh order position is tabled keeps `RenameCovered`; `State.putItem` changes the item indexes beside the items. -/
theorem RenameCovered.putItem {s : State} (covered : RenameCovered s) (keyed : KeyedBy s.openItems) {item : OpenItem}
    (fresh : ∀ other ∈ itemList s.openItems, other.id ≠ item.id)
    (positioned : ∀ unit index, item.position = .fresh unit index → s.issued[Issue.fresh unit index]? = some .position)
    (committed : item.id.ordinal.isFresh = false → item.position.isFresh = false ∧
      ∀ host, item.attachedTo = some host → host.ordinal.isFresh = false)
    {t : State} (same : t = { s with
      openItems := s.openItems.insert item.id item
      busyCount := t.busyCount
      idled := t.idled
      attached := t.attached
      elements := t.elements
      reachIn := t.reachIn
      reporting := t.reporting }) :
    RenameCovered t := by
  rw [same]
  exact {
    scopes := covered.scopes, occurrences := covered.occurrences, continuations := covered.continuations
    activations := covered.activations
    itemPositions := fun found member unit index isFresh => by
      rcases (mem_itemList_insert_fresh keyed fresh).mp member with old | rfl
      · exact covered.itemPositions found old unit index isFresh
      · exact positioned unit index isFresh
    items := fun found member ordinal => by
      rcases (mem_itemList_insert_fresh keyed fresh).mp member with old | rfl
      · exact covered.items found old ordinal
      · exact committed ordinal
    held := covered.held, bodies := covered.bodies, touched := covered.touched, begins := covered.begins
    runsStanding := covered.runsStanding, resumesIssued := covered.resumesIssued, runTriggers := covered.runTriggers
    records := covered.records.keep (.refl _) (.of_same rfl rfl (.refl _)) (.of_same rfl rfl rfl (.refl _)) (fun _ => id)
      fun _ _ => id
    committed := covered.committed }

/-- What `RenameCovered` asks of the feature slots `slots` in the state `s`, the only clauses that read them. -/
structure SlotsCovered (s : State) (slots : FeatureSlots) : Prop where
  held : ∀ (k : OccurrenceId) v, slots.heldMap[k]? = some v → v = k.scope ∧ k.scope ∈ standingKeys s ∧
    OccurrenceIssued s k
  bodies : ∀ (k : OccurrenceId) v, slots.multiInstanceMap[k]? = some v → v.scope ∈ standingKeys s ∧
    ∀ entry ∈ s.scopes, entry.id = v.scope → entry.parent = some k.scope ∧ entry.occurrence = some k
  touched : ∀ (k : OccurrenceId) v, slots.multiInstanceMap[k]? = some v → k.ordinal.isFresh = false →
    slots.touchedBodies.contains k = false → v.scope.fresh = false ∧ ∀ x, x ∈ v.active → x.fresh = false
  runsStanding : ∀ run ∈ slots.compensation.runs, run.scope ∈ scopeIds s
  resumesIssued : ∀ run ∈ slots.compensation.runs, ResumeIssued s run.resume
  runTriggers : ∀ run ∈ slots.compensation.runs, Counted s (triggerKey run.trigger)
  records : RecordsTabled s slots.compensation
  committed : TouchedCommitted slots.compensation

theorem RenameCovered.slots {s : State} (covered : RenameCovered s) : SlotsCovered s s.slots :=
  ⟨covered.held, covered.bodies, covered.touched, covered.runsStanding, covered.resumesIssued, covered.runTriggers,
    covered.records, covered.committed⟩

/-- Slots that keep the held occurrences, the records, the marks and the compensation runs keep what `RenameCovered`
asks of them. -/
theorem SlotsCovered.same {s : State} {slots : FeatureSlots} (covered : SlotsCovered s s.slots)
    (held : slots.heldMap = s.slots.heldMap) (records : slots.multiInstanceMap = s.slots.multiInstanceMap)
    (marks : slots.touchedBodies = s.slots.touchedBodies)
    (compensation : slots.compensation = s.slots.compensation := by rfl) : SlotsCovered s slots :=
  ⟨held ▸ covered.held, records ▸ covered.bodies, by rw [records, marks]; exact covered.touched,
    compensation ▸ covered.runsStanding, compensation ▸ covered.resumesIssued, compensation ▸ covered.runTriggers,
    compensation ▸ covered.records, compensation ▸ covered.committed⟩

/-- Compensation runs each kept from the slots or placed in a standing scope occurrence with an issued resume keep what
`RenameCovered` asks of the runs: what a compensation primitive's caller proves of the runs it
stores (`Compensations.putRun`, `removeRun`, `unholdContext`, `dropScopes`). -/
theorem SlotsCovered.runs {s : State} {slots : FeatureSlots} (covered : SlotsCovered s s.slots)
    (held : slots.heldMap = s.slots.heldMap) (records : slots.multiInstanceMap = s.slots.multiInstanceMap)
    (marks : slots.touchedBodies = s.slots.touchedBodies)
    (runs : ∀ run ∈ slots.compensation.runs, run ∈ s.slots.compensation.runs ∨
      run.scope ∈ scopeIds s ∧ ResumeIssued s run.resume ∧ Counted s (triggerKey run.trigger))
    (tabled : RecordsTabled s slots.compensation) (committed : TouchedCommitted slots.compensation) : SlotsCovered s slots :=
  ⟨held ▸ covered.held, records ▸ covered.bodies, by rw [records, marks]; exact covered.touched,
    fun run member => (runs run member).elim (covered.runsStanding run) (·.1),
    fun run member => (runs run member).elim (covered.resumesIssued run) (·.2.1),
    fun run member => (runs run member).elim (covered.runTriggers run) (·.2.2), tabled, committed⟩

/-! ## Compensation records through the slot's primitives -/

/-- Retained records replaced by tabled ones keep the compensation tabled. -/
theorem RecordsTabled.retain {s : State} {c : Compensations} (tabled : RecordsTabled s c) {retained : Records Compensable}
    (records : ∀ (k : Issue) (record : Compensable), retained[k]? = some record → PositionTabled s k ∧ RecordTabled s record)
    (flag : Records Unit) {index : RetainedIndex} :
    RecordsTabled s { c with retained, touchedRetained := flag, retainedIn := index } :=
  ⟨records, tabled.pending, tabled.running, tabled.joins, tabled.readied, tabled.leaves⟩

/-- A run stored with tabled records, joins and readied marks and an issued leave keeps the compensation tabled. -/
theorem RecordsTabled.put {s : State} {c : Compensations} (tabled : RecordsTabled s c) {run : CompensationRun}
    (pending : ∀ (k : Issue) (record : Compensable), run.pending[k]? = some record → PositionTabled s k ∧ RecordTabled s record)
    (running : ∀ (context : ScopeOccurrenceId) (record : Compensable), run.running[context]? = some record →
      RecordTabled s record)
    (joins : ∀ (k : Issue), k ∈ run.joins → PositionTabled s k) (readied : ∀ (k : Issue), k ∈ run.readied → PositionTabled s k)
    (leave : LeaveIssued s run.leave) : RecordsTabled s (c.putRun run) := by
  refine ⟨fun k record member => tabled.retained k record (by rwa [putRun_retained] at member), fun other member => ?_,
    fun other member => ?_, fun other member => ?_, fun other member => ?_, fun other member => ?_⟩ <;>
    rw [putRun_runs] at member <;> rcases mem_put_or member with old | rfl
  · exact tabled.pending other old
  · exact pending
  · exact tabled.running other old
  · exact running
  · exact tabled.joins other old
  · exact joins
  · exact tabled.readied other old
  · exact readied
  · exact tabled.leaves other old
  · exact leave

/-- Taking a context off a run keeps the compensation tabled. -/
theorem RecordsTabled.unhold {s : State} {c : Compensations} (tabled : RecordsTabled s c) (key : RunKey)
    (context : ScopeOccurrenceId) : RecordsTabled s (c.unholdContext key context) := by
  have runs : ∀ run ∈ (c.unholdContext key context).runs, ∃ old ∈ c.runs, run.pending = old.pending ∧
      (∀ (held : ScopeOccurrenceId) (record : Compensable), run.running[held]? = some record →
        old.running[held]? = some record) ∧ run.leave = old.leave ∧ run.joins = old.joins ∧
      run.readied = old.readied := fun run member => by
    rw [runs_eq, unholdContext_runMap, runList_unhold] at member
    obtain ⟨old, inside, rfl⟩ := List.mem_map.mp member
    refine ⟨old, inside, ?_⟩
    split
    · refine ⟨rfl, fun held record found => ?_, rfl, rfl, rfl⟩
      rw [Std.ExtTreeMap.getElem?_erase] at found
      split at found
      · cases found
      · exact found
    · exact ⟨rfl, fun _ _ => id, rfl, rfl, rfl⟩
  refine ⟨fun k record member => tabled.retained k record (by rwa [unholdContext_retained] at member),
    fun run member => ?_, fun run member held record inside => ?_, fun run member => ?_, fun run member => ?_,
    fun run member => ?_⟩ <;>
    (obtain ⟨old, was, pending, beyond⟩ := runs run member
     obtain ⟨running, leave, joins, readied⟩ := beyond)
  · exact pending ▸ tabled.pending old was
  · exact tabled.running old was held record (running held record inside)
  · exact joins ▸ tabled.joins old was
  · exact readied ▸ tabled.readied old was
  · exact leave ▸ tabled.leaves old was

/-- A stored run is marked, so storing it keeps what the closure did not write committed. -/
theorem TouchedCommitted.put {c : Compensations} (committed : TouchedCommitted c) (run : CompensationRun) :
    TouchedCommitted (c.putRun run) := by
  refine ⟨fun other member unmarked => ?_, fun k record found unmarked => committed.2 k record
    (by rwa [putRun_retained] at found) (by rwa [putRun_touchedRetained] at unmarked)⟩
  rw [putRun_runs] at member
  rw [putRun_touchedRuns, Std.ExtTreeMap.contains_insert, Bool.or_eq_false_iff] at unmarked
  rcases mem_put_or member with old | rfl
  · exact committed.1 other old unmarked.2
  · simp at unmarked

/-- A run a context is taken off is marked, so taking it keeps what the closure did not write committed. -/
theorem TouchedCommitted.unhold {c : Compensations} (committed : TouchedCommitted c) (key : RunKey)
    (context : ScopeOccurrenceId) : TouchedCommitted (c.unholdContext key context) := by
  refine ⟨fun run member unmarked => ?_, fun k record found unmarked => committed.2 k record
    (by rwa [unholdContext_retained] at found) (by rwa [unholdContext_touchedRetained] at unmarked)⟩
  rw [runs_eq, unholdContext_runMap, runList_unhold] at member
  rw [unholdContext_touchedRuns, Std.ExtTreeMap.contains_insert, Bool.or_eq_false_iff] at unmarked
  obtain ⟨old, inside, rfl⟩ := List.mem_map.mp member
  by_cases same : (old.key == key) = true
  · simp only [same, ↓reduceIte] at unmarked
    simp only [beq_iff_eq] at same
    simp only [key_mk] at same unmarked
    simp [same] at unmarked
  · simp only [same] at unmarked ⊢
    exact committed.1 old inside unmarked.2

/-- A removed run keeps what the closure did not write committed. -/
theorem TouchedCommitted.remove {c : Compensations} (committed : TouchedCommitted c) (key : RunKey) :
    TouchedCommitted (c.removeRun key) :=
  committed.keep (fun run member => by rw [runs_eq, removeRun_runMap, mem_runList_erase] at member; exact member.1)
    ⟨fun k record found => by rwa [removeRun_retained] at found,
      fun k marked _ => by rw [removeRun_touchedRetained]; exact marked,
      fun _ held => by rw [removeRun_touchedRuns]; exact held⟩

/-- The retained records without the ones keyed `taken`, and their marks, keep what the closure did not write
committed. -/
theorem TouchedCommitted.without {c : Compensations} (committed : TouchedCommitted c) (taken : List Issue)
    {index : RetainedIndex} :
    TouchedCommitted { c with
      retained := c.retained.without taken
      touchedRetained := c.touchedRetained.without taken
      retainedIn := index } :=
  ⟨committed.1, fun k record found unmarked => by
    simp only [without_getElem?] at found
    simp only [without_contains] at unmarked
    split at found
    · cases found
    · rename_i absent
      exact committed.2 k record found (by simpa [absent] using unmarked)⟩

/-- A run put and its records taken out of the retained ones, as `State.startRun` writes them, keep what the closure did
not write committed. -/
theorem TouchedCommitted.startRun {c : Compensations} (committed : TouchedCommitted c) (run : CompensationRun)
    {index : RetainedIndex} :
    TouchedCommitted { c.putRun run with
      retained := c.retained.without run.pending.keys
      touchedRetained := c.touchedRetained.without run.pending.keys
      retainedIn := index } := by
  have taken := (committed.put run).without run.pending.keys (index := index)
  rwa [putRun_retained, putRun_touchedRetained] at taken

/-- Retained records taken out and added ones put under their completions, the added marked, as `State.retain` writes
them, keep what the closure did not write committed. -/
theorem TouchedCommitted.retain {c : Compensations} (committed : TouchedCommitted c) (taken : List Issue)
    (added : List Compensable) {index : RetainedIndex} :
    TouchedCommitted { c with
      retained := (c.retained.without taken).adding (·.completion) id added
      retainedIn := index
      touchedRetained := (c.touchedRetained.without taken).adding (·.completion) (fun _ => ()) added } := by
  have base := committed.without taken (index := c.retainedIn)
  refine ⟨committed.1, fun k record found unmarked => ?_⟩
  by_cases absent : ∀ entry ∈ added, entry.completion ≠ k
  · rw [adding_getElem?_of_absent _ _ _ _ absent] at found
    refine base.2 k record found ?_
    rw [Std.ExtTreeMap.contains_eq_isSome_getElem?,
      ← adding_getElem?_of_absent _ (·.completion) (fun _ => ()) added absent, ← Std.ExtTreeMap.contains_eq_isSome_getElem?]
    exact unmarked
  · simp only [Classical.not_forall, Classical.not_not, exists_prop] at absent
    obtain ⟨entry, member, rfl⟩ := absent
    simp only at unmarked
    rw [adding_contains_of_mem _ _ _ member] at unmarked
    cases unmarked

/-- Holding an occurrence that stands under an issued key in its scope occurrence keeps what `RenameCovered` asks of
the slots. -/
theorem SlotsCovered.hold {s : State} {slots : FeatureSlots} (covered : SlotsCovered s slots) {k : OccurrenceId}
    (standing : k.scope ∈ standingKeys s) (issued : OccurrenceIssued s k) :
    SlotsCovered s { slots with heldMap := slots.heldMap.insert k k.scope } := by
  refine ⟨fun key v found => ?_, covered.bodies, covered.touched, covered.runsStanding, covered.resumesIssued,
    covered.runTriggers, covered.records, covered.committed⟩
  rw [Std.ExtTreeMap.getElem?_insert] at found
  split at found
  · rename_i same
    have same : k = key := Std.LawfulEqCmp.compare_eq_iff_eq.mp same
    subst same
    cases found
    exact ⟨rfl, standing, issued⟩
  · exact covered.held key v found

/-- Setting a marked record whose scope occurrence stands below its body's, owned by it, keeps what `RenameCovered`
asks of the slots (`Feature.MultiInstance.setRun`). -/
theorem SlotsCovered.record {s : State} {slots : FeatureSlots} (covered : SlotsCovered s slots) {k : OccurrenceId}
    {record : MultiInstanceRecord} (standing : record.scope ∈ standingKeys s)
    (parent : ∀ entry ∈ s.scopes, entry.id = record.scope → entry.parent = some k.scope ∧ entry.occurrence = some k) :
    SlotsCovered s { slots with multiInstanceMap := slots.multiInstanceMap.insert k record
                                touchedBodies := slots.touchedBodies.insert k () } := by
  refine ⟨covered.held, fun key v found => ?_, fun key v found committed unmarked => ?_, covered.runsStanding,
    covered.resumesIssued, covered.runTriggers, covered.records, covered.committed⟩
  · rw [Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · rename_i same
      have same : k = key := Std.LawfulEqCmp.compare_eq_iff_eq.mp same
      subst same
      cases found
      exact ⟨standing, parent⟩
    · exact covered.bodies key v found
  · rw [Std.ExtTreeMap.getElem?_insert] at found
    simp only [Std.ExtTreeMap.contains_insert] at unmarked
    split at found
    · rename_i same
      simp [same] at unmarked
    · simp only [Bool.or_eq_false_iff] at unmarked
      exact covered.touched key v found committed unmarked.2

/-! ## Keys, counters and claims -/

/-- An occurrence whose scope occurrence keeps its process instance keeps its key. -/
theorem key_congr {before after : State} {occurrence : Occurrence}
    (same : after.instanceOf occurrence.scope = before.instanceOf occurrence.scope) : key after occurrence = key before occurrence := by
  simp only [key, same]

theorem Counted.congr {before after : State} (same : after.activations = before.activations) (table : TableGrows before after)
    {k : OccurrenceKey} (counted : Counted before k) : Counted after k := by
  unfold Counted at counted ⊢
  split at counted
  · simpa only [State.counts, same, List.mem_map, Prod.exists, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some] using counted
  · exact table _ _ counted

/-- The claims stay single through a change that adds no item, occurrence, queued begin or completion, issues
nothing back and keeps the process instance of what stands. -/
theorem ReservationsClaimed.shrink {before after : State} (claimed : ReservationsClaimed before)
    (items : ∀ item ∈ itemList after.openItems, item ∈ itemList before.openItems)
    (occurrences : ∀ occurrence ∈ after.occurrences, occurrence ∈ before.occurrences)
    (housed : ∀ occurrence ∈ after.occurrences, occurrence.scope ∈ scopeIds after)
    (scopes : ∀ x ∈ scopeIds after, x ∈ scopeIds before)
    (instances : ∀ x ∈ scopeIds after, after.instanceOf x = before.instanceOf x)
    (issued : OccurrenceGrows before after) (grows : ScopeGrows before after)
    (signals : Fewer (allSignals after) (allSignals before)) (tokens : Fewer (allQueuedTokens after) (allQueuedTokens before)) :
    ReservationsClaimed after where
  attached item member attached reserved other inside same :=
    have ⟨found, held, rest⟩ := reserved
    claimed.attached item (items item member) attached ⟨found, occurrences found held, rest⟩ other (items other inside) same
  named request queued := by
    obtain ⟨nodup, beginnable⟩ := claimed.named request (queued.shrink signals.subset tokens.subset)
    refine ⟨nodup, fun id named => ?_⟩
    obtain ⟨⟨below, facts⟩, fits⟩ := beginnable id named
    refine ⟨⟨issued _ below, fun occurrence member same => ?_⟩,
      fun found inside same staged => fits found (occurrences found inside) same staged⟩
    obtain ⟨unbegun, free, instance_, unjob⟩ := facts occurrence (occurrences occurrence member) same
    refine ⟨unbegun, fun item inside => free item (items item inside), fun present => ?_, unjob⟩
    rw [instances _ present, instances _ (housed occurrence member)]
    exact instance_ (scopes _ present)
  signalsApart := apart_fewer signals claimed.signalsApart
  tokensApart := apart_fewer tokens claimed.tokensApart
  queuesApart first second signal token :=
    claimed.queuesApart first second (signals.subset signal) (tokens.subset token)
  uncompleted request id leave writes rule queued named completed :=
    claimed.uncompleted request id leave writes rule (queued.shrink signals.subset tokens.subset) named (signals.subset completed)
  scopesIssued request queued := grows.issued (claimed.scopesIssued request (queued.shrink signals.subset tokens.subset))
  innerPlaced request queued id named occurrence member :=
    claimed.innerPlaced request (queued.shrink signals.subset tokens.subset) id named occurrence (occurrences occurrence member)

/-- `after`'s slots hold no join wait, Multi-Instance body or compensation run `before`'s do not. -/
structure SlotsWithin (before after : State) : Prop where
  parked : ∀ waiting ∈ after.slots.parked, waiting ∈ before.slots.parked
  bodies : ∀ run ∈ after.slots.multiInstances, run ∈ before.slots.multiInstances
  runs : ∀ run ∈ after.slots.compensation.runs, run ∈ before.slots.compensation.runs
  indexed : ParkedIndexed before → ParkedIndexed after
  held : ∀ (k : OccurrenceId) v, after.slots.heldMap[k]? = some v → before.slots.heldMap[k]? = some v

theorem SlotsWithin.same {before after : State} (same : after.slots = before.slots) : SlotsWithin before after :=
  ⟨fun _ member => same ▸ member, fun _ member => same ▸ member, fun _ member => same ▸ member, fun indexed => by
    rw [ParkedIndexed, same]; exact indexed, fun _ _ found => same ▸ found⟩

/-- A record a narrower slot set keeps was there before. -/
theorem SlotsWithin.records {before after : State} (slots : SlotsWithin before after) {k : OccurrenceId}
    {v : MultiInstanceRecord} (found : after.slots.multiInstanceMap[k]? = some v) : before.slots.multiInstanceMap[k]? = some v := by
  have member := slots.bodies _ (show v.toRun k ∈ multiInstanceList after.slots.multiInstanceMap from
    mem_multiInstanceList.mpr (by simpa only [run_occurrence, record_run] using found))
  simpa only [run_occurrence, record_run] using mem_multiInstanceList.mp member

/-- **`RenameCovered` through narrower slots** over the same scope occurrences, as `RenameCovered.shrink`. -/
theorem RenameCovered.within {before after : State} (covered : RenameCovered before) (slots : SlotsWithin before after)
    (scopes : after.scopes = before.scopes)
    (occurrences : ∀ occurrence ∈ after.occurrences, occurrence ∈ before.occurrences)
    (items : ∀ item ∈ itemList after.openItems, item ∈ itemList before.openItems)
    (table : TableGrows before after) (grows : ScopeGrows before after) (issued : OccurrenceGrows before after)
    (queued : ∀ request, Queued after request → Queued before request)
    (counts : ∀ k, Counted before k → Counted after k)
    (marks : ∀ k, before.slots.touchedBodies.contains k = true → after.slots.touchedBodies.contains k = true := by
      exact fun _ => id)
    (kept : MarksKept before.slots.compensation after.slots.compensation := by exact .same _)
    (order : before.nextOrder ≤ after.nextOrder := by exact Nat.le_refl _) : RenameCovered after :=
  covered.shrink (fun _ member => scopes ▸ member) occurrences items table grows issued
    (fun k v found => let was := slots.held k v found
      ⟨was, by rw [standingKeys, scopes]; exact (covered.held k v was).2.1⟩)
    (fun k v found => let was := slots.records found
      ⟨was, by rw [standingKeys, scopes]; exact (covered.bodies k v was).1⟩)
    marks (fun request member => covered.begins request (queued request member))
    (fun run member => let was := slots.runs run member
      ⟨was, by rw [standingKeys, scopes]; exact covered.runsStanding run was⟩) counts kept order

/-- A begun occurrence stays settled through a change that issues nothing back, adds no unbegun occurrence it issued
before and queues no begin. -/
theorem Settled.transport {before after : State} {id : OccurrenceId} (settled : Settled before id)
    (issued : OccurrenceGrows before after)
    (occurrences : ∀ occurrence ∈ after.occurrences, occurrence.begun = false →
      occurrence ∈ before.occurrences ∨ ¬ OccurrenceIssued before occurrence.id)
    (queued : ∀ request, Queued after request → Queued before request) : Settled after id := by
  obtain ⟨below, begun, unnamed⟩ := settled
  refine ⟨issued _ below, fun occurrence member same => ?_, fun request named =>
    unnamed request (queued request named)⟩
  cases flag : occurrence.begun
  · rcases occurrences occurrence member flag with old | fresh
    · simpa only [Bool.false_eq_true, flag] using begun occurrence old same
    · exact absurd (same ▸ below) fresh
  · rfl

/-- A run stays placed through a change that issues nothing back and adds only scope occurrences it issues. -/
theorem Placed.transport {before after : State} {run : MultiInstanceRun} (placed : Placed before run)
    (grows : ScopeGrows before after)
    (scopes : ∀ entry ∈ after.scopes, entry ∈ before.scopes ∨ ¬ ScopeIssued before entry.id) : Placed after run :=
  fun scope active => by
    obtain ⟨below, parent⟩ := placed scope active
    refine ⟨grows.issued below, fun entry member named => ?_⟩
    rcases scopes entry member with old | fresh
    · exact parent entry old named
    · rw [named] at fresh
      exact absurd below fresh

/-- A compensation run stays placed through a change that issues nothing back and adds only scope occurrences it
issues. -/
theorem RunPlaced.transport {before after : State} {run : CompensationRun} (placed : RunPlaced before run)
    (grows : ScopeGrows before after)
    (scopes : ∀ entry ∈ after.scopes, entry ∈ before.scopes ∨ ¬ ScopeIssued before entry.id) : RunPlaced after run :=
  ⟨placed.1, fun context running => by
    obtain ⟨below, parent⟩ := placed.2 context running
    refine ⟨grows.issued below, fun entry member named => ?_⟩
    rcases scopes entry member with old | fresh
    · exact parent entry old named
    · rw [named] at fresh
      exact absurd below fresh⟩

/-- The slots stay settled through such a change that adds no slot entry, queues no compensation and adds only scope
occurrences it issues. -/
theorem SlotsSettled.transport {before after : State} (settled : SlotsSettled before) (slots : SlotsWithin before after)
    (issued : OccurrenceGrows before after) (grows : ScopeGrows before after)
    (occurrences : ∀ occurrence ∈ after.occurrences, occurrence.begun = false →
      occurrence ∈ before.occurrences ∨ ¬ OccurrenceIssued before occurrence.id)
    (queued : ∀ request, Queued after request → Queued before request)
    (signals : ∀ signal ∈ allSignals after, signal ∈ allSignals before)
    (scopes : ∀ entry ∈ after.scopes, entry ∈ before.scopes ∨ ¬ ScopeIssued before entry.id) : SlotsSettled after where
  parked waiting member := (settled.parked waiting (slots.parked waiting member)).transport issued occurrences queued
  bodies run member := (settled.bodies run (slots.bodies run member)).transport issued occurrences queued
  resumed run member occurrence leave resume :=
    (settled.resumed run (slots.runs run member) occurrence leave resume).transport issued occurrences queued
  queued scope activity trigger leave occurrence resume member :=
    (settled.queued scope activity trigger leave occurrence resume (signals _ member)).transport issued occurrences queued
  placed run member := (settled.placed run (slots.bodies run member)).transport grows scopes
  coherent run member := settled.coherent run (slots.bodies run member)
  runsPlaced run member := (settled.runsPlaced run (slots.runs run member)).transport grows scopes
  grouped scope activity trigger leave context member :=
    settled.grouped scope activity trigger leave context (signals _ member)
  raised raised origin host member named :=
    (settled.raised raised origin host (signals _ member) named).transport issued occurrences queued

/-! ## Process instances

`State.instanceOf` reads a scope occurrence's process instance up its parent chain: the nearest called root's, else the
instance's own. `InstanceIn s x name chain` states that reading over the fields, with the chain of scope occurrences
it visits, so a frame that keeps the chain of a standing scope occurrence keeps its process instance
(`Laws.State.instanceOf_eq` evaluates it). -/

theorem Within.trans {s : State} {a b c : ScopeOccurrenceId} (first : Within s a b) (second : Within s b c) :
    Within s a c := by
  induction first with
  | refl => exact second
  | parent child parent _ member link _ ih => exact .parent child parent c member link (ih second)

inductive InstanceIn (s : State) : ScopeOccurrenceId → InstanceName → List ScopeOccurrence → Prop where
  | called (entry : ScopeOccurrence) (name : InstanceName) : entry ∈ s.scopes → entry.calledInstance = some name →
      InstanceIn s entry.id name [entry]
  | up (entry : ScopeOccurrence) (parent : ScopeOccurrenceId) (name : InstanceName) (chain : List ScopeOccurrence) :
      entry ∈ s.scopes → entry.calledInstance = none → entry.parent = some parent → InstanceIn s parent name chain →
      InstanceIn s entry.id name (entry :: chain)
  | root (entry : ScopeOccurrence) : entry ∈ s.scopes → entry.calledInstance = none → entry.parent = none →
      InstanceIn s entry.id (.named s.instanceId) [entry]

theorem InstanceIn.mem {s : State} {x : ScopeOccurrenceId} {name : InstanceName} {chain : List ScopeOccurrence}
    (reading : InstanceIn s x name chain) : ∀ entry ∈ chain, entry ∈ s.scopes := by
  induction reading with
  | called entry _ member _ => simpa only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] using member
  | up entry _ _ _ member _ _ _ ih =>
    intro other inside
    rcases List.mem_cons.mp inside with rfl | later
    · exact member
    · exact ih other later
  | root entry member _ _ => simpa only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] using member

/-- A state holding the chain, of the same instance, reads the same process instance. -/
theorem InstanceIn.transport {s t : State} {x : ScopeOccurrenceId} {name : InstanceName} {chain : List ScopeOccurrence}
    (reading : InstanceIn s x name chain) (held : ∀ entry ∈ chain, entry ∈ t.scopes) (same : t.instanceId = s.instanceId) :
    InstanceIn t x name chain := by
  induction reading with
  | called entry name _ called => exact .called entry name (held entry (by simp only [List.mem_cons, List.not_mem_nil, or_false])) called
  | up entry parent name chain _ uncalled link _ ih =>
    exact .up entry parent name chain (held entry (by simp only [List.mem_cons, true_or])) uncalled link (ih fun other inside => held other (by simp only [List.mem_cons, inside, or_true]))
  | root entry _ uncalled parentless => exact same ▸ .root entry (held entry (by simp only [List.mem_cons, List.not_mem_nil, or_false])) uncalled parentless

/-- Every scope occurrence of a well-formed state reads a process instance, up a chain of distinct scope occurrences it
lies within. -/
theorem instanceIn_exists {s : State} (formed : WellFormed program s) {x : ScopeOccurrenceId} (present : x ∈ scopeIds s) :
    ∃ name chain, InstanceIn s x name chain ∧ (chain.map (·.id)).Nodup ∧ ∀ entry ∈ chain, Within s x entry.id := by
  obtain ⟨entry, member, named⟩ := List.mem_map.mp present
  have reach := named ▸ formed.rooted.2.2 entry member
  clear named member entry present
  generalize rooted : State.root = root at reach
  induction reach with
  | refl =>
    subst rooted
    obtain ⟨entry, member, named⟩ := List.mem_map.mp formed.rooted.1
    have parentless := (formed.rooted.2.1 entry member).mpr named
    rw [← named]
    cases called : entry.calledInstance with
    | none => exact ⟨_, _, InstanceIn.root entry member called parentless, by simp only [List.map_cons, List.map_nil, List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self], by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact .refl _⟩
    | some name => exact ⟨_, _, InstanceIn.called entry name member called, by simp only [List.map_cons, List.map_nil, List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self], by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact .refl _⟩
  | parent child parent _ member link _ ih =>
    obtain ⟨name, chain, reading, rest⟩ := ih rooted
    obtain ⟨nodup, within⟩ := rest
    cases called : child.calledInstance with
    | some name => exact ⟨_, _, InstanceIn.called child name member called, by simp only [List.map_cons, List.map_nil, List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self], by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact .refl _⟩
    | none =>
      refine ⟨name, child :: chain, .up child parent name chain member called link reading, ?_, ?_⟩
      · refine List.nodup_cons.mpr ⟨fun inside => ?_, nodup⟩
        obtain ⟨other, otherInside, same⟩ := List.mem_map.mp inside
        have := within other otherInside
        simp only at same
        rw [same] at this
        exact parent_not_within formed member link this
      · intro other inside
        rcases List.mem_cons.mp inside with rfl | later
        · exact .refl _
        · exact .parent child parent _ member link (within other later)

/-- `Startable` reads what `Beginnable` does but the continuations. -/
theorem Startable.congr {before after : State} {scope : ScopeOccurrenceId} {id : OccurrenceId}
    (beginnable : Startable before scope id) (issued : OccurrenceGrows before after) (occurrences : after.occurrences = before.occurrences)
    (items : itemList after.openItems = itemList before.openItems) (scopes : after.scopes = before.scopes)
    (instances : ∀ x, after.instanceOf x = before.instanceOf x) : Startable after scope id := by
  obtain ⟨below, facts⟩ := beginnable
  refine ⟨issued _ below, fun occurrence member same => ?_⟩
  obtain ⟨unbegun, free, instance_, unjob⟩ := facts occurrence (occurrences ▸ member) same
  refine ⟨unbegun, items ▸ free, fun present => ?_, unjob⟩
  rw [instances, instances]
  exact instance_ (by simpa only [scopeIds, List.mem_map, scopes] using present)

/-- `Beginnable` reads the issued keys, the occurrences, the items, the scope occurrences and their process instances. -/
theorem Beginnable.congr {before after : State} {scope : ScopeOccurrenceId} {id : OccurrenceId}
    (beginnable : Beginnable before scope id) (issued : OccurrenceGrows before after) (occurrences : after.occurrences = before.occurrences)
    (items : itemList after.openItems = itemList before.openItems) (scopes : after.scopes = before.scopes)
    (instances : ∀ x, after.instanceOf x = before.instanceOf x) : Beginnable after scope id :=
  ⟨Startable.congr beginnable.1 issued occurrences items scopes instances, fun occurrence member same =>
    beginnable.2 occurrence (occurrences ▸ member) same⟩

/-! ## What an open item waits on -/

/-- An occurrence stays unbegun through a change that begins none of its identity: every begun occurrence of the
identity after it was one before. -/
theorem Unbegun.transport {before after : State} {id : OccurrenceId} (unbegun : Unbegun before id)
    (begun : ∀ occurrence ∈ after.occurrences, occurrence.id = id → occurrence.begun = true →
      occurrence ∈ before.occurrences) : Unbegun after id := fun occurrence member named =>
  Bool.eq_false_iff.mpr fun flag => by simp only [unbegun occurrence (begun occurrence member named flag) named, Bool.false_eq_true] at flag

/-- What an attached item waits on stays unbegun through a change that adds no open item and begins none of what an
open item waits on. -/
theorem AttachedReserved.transport {before after : State} (reserved : AttachedReserved before)
    (items : ∀ item ∈ itemList after.openItems, item ∈ itemList before.openItems)
    (begun : ∀ item ∈ itemList after.openItems, ∀ occurrence ∈ after.occurrences, occurrence.id = item.id.occurrence →
      occurrence.begun = true → occurrence ∈ before.occurrences) : AttachedReserved after :=
  fun item member attached => (reserved item (items item member) attached).transport (begun item member)

/-- `Typed` holds through a change that adds no open item or queued signal and begins none of what an open item
waits on. -/
theorem Typed.transport {program : Program} {before after : State} (typed : Typed program before)
    (items : ∀ item ∈ itemList after.openItems, item ∈ itemList before.openItems)
    (begun : ∀ item ∈ itemList after.openItems, ∀ occurrence ∈ after.occurrences, occurrence.id = item.id.occurrence →
      occurrence.begun = true → occurrence ∈ before.occurrences)
    (signals : ∀ signal ∈ allSignals after, signal ∈ allSignals before) : Typed program after := fun item member started =>
  have ⟨unbegun, alone, uncompleted, waits⟩ := typed item (items item member) started
  ⟨unbegun.transport (begun item member), fun other inside same => alone other (items other inside) same,
    fun leave writes rule queued => uncompleted leave writes rule (signals _ queued), waits⟩

theorem AttachedReserved.shrink {before after : State} (reserved : AttachedReserved before)
    (items : ∀ item ∈ itemList after.openItems, item ∈ itemList before.openItems)
    (begun : ∀ occurrence ∈ after.occurrences, occurrence.begun = true → occurrence ∈ before.occurrences) :
    AttachedReserved after := reserved.transport items fun _ _ occurrence member _ flag => begun occurrence member flag

theorem Typed.shrink {program : Program} {before after : State} (typed : Typed program before)
    (items : ∀ item ∈ itemList after.openItems, item ∈ itemList before.openItems)
    (begun : ∀ occurrence ∈ after.occurrences, occurrence.begun = true → occurrence ∈ before.occurrences)
    (signals : ∀ signal ∈ allSignals after, signal ∈ allSignals before) :
    Typed program after := typed.transport items (fun _ _ occurrence member _ flag => begun occurrence member flag) signals

/-- What an open item of a well-formed state waits on was issued. -/
theorem WellFormed.waited {s : State} (formed : WellFormed program s) :
    ∀ item ∈ itemList s.openItems, OccurrenceIssued s item.id.occurrence :=
  fun item member =>
    have ⟨occurrence, present, named, _⟩ := formed.owned.itemOccurrences item member
    named ▸ formed.issued.occurrences occurrence present

/-- What waits for work stays on a begun occurrence through a change that adds no open item and whose unbegun
occurrences were unbegun before or are issued since. -/
theorem Worked.transport {before after : State} (worked : Worked before)
    (items : ∀ item ∈ itemList after.openItems, item ∈ itemList before.openItems)
    (waited : ∀ item ∈ itemList before.openItems, OccurrenceIssued before item.id.occurrence)
    (occurrences : ∀ occurrence ∈ after.occurrences, occurrence.begun = false →
      occurrence ∈ before.occurrences ∨ ¬ OccurrenceIssued before occurrence.id) : Worked after :=
  fun item member working occurrence present named => by
    cases flag : occurrence.begun
    · rcases occurrences occurrence present flag with old | fresh
      · simpa only [Bool.false_eq_true, flag] using worked item (items item member) working occurrence old named
      · exact absurd (named ▸ waited item (items item member)) fresh
    · rfl

theorem Worked.shrink {before after : State} (worked : Worked before)
    (items : ∀ item ∈ itemList after.openItems, item ∈ itemList before.openItems)
    (occurrences : ∀ occurrence ∈ after.occurrences, occurrence.begun = false → occurrence ∈ before.occurrences) :
    Worked after := fun item member working occurrence present named => by
  cases flag : occurrence.begun
  · simpa only [Bool.false_eq_true, flag] using worked item (items item member) working occurrence (occurrences occurrence present flag) named
  · rfl

/-- Where every item stands holds through a change that adds no open item and keeps, unchanged, each occurrence an
open item waits on. -/
theorem ItemsSited.transport {program : Program} {before after : State} (sited : ItemsSited program before)
    (items : ∀ item ∈ itemList after.openItems, item ∈ itemList before.openItems)
    (kept : ∀ item ∈ itemList after.openItems, ∀ occurrence ∈ after.occurrences, occurrence.id = item.id.occurrence →
      occurrence ∈ before.occurrences) : ItemsSited program after := fun item member =>
  have ⟨placed, anchored, timed, fits⟩ := sited item (items item member)
  ⟨placed, fun job found occurrence present named => anchored job found occurrence (kept item member occurrence present named) named,
    timed, fits⟩

theorem ItemsSited.shrink {program : Program} {before after : State} (sited : ItemsSited program before)
    (items : ∀ item ∈ itemList after.openItems, item ∈ itemList before.openItems)
    (kept : ∀ occurrence ∈ after.occurrences, occurrence ∈ before.occurrences) : ItemsSited program after :=
  sited.transport items fun _ _ occurrence present _ => kept occurrence present

/-- An Event's occurrences keep their role through a change each of whose occurrences, an Event's, numbers under the
element role, or carries the element and role of one before. -/
theorem EventRoles.transport {program : Program} {before after : State} (roles : EventRoles program before)
    (occurrences : ∀ occurrence ∈ after.occurrences,
      (((program.element? occurrence.element).bind (·.event?)).isSome = true →
        occurrence.role = .element ∨ occurrence.role = .job) ∨
      ∃ old ∈ before.occurrences, old.element = occurrence.element ∧ old.role = occurrence.role) :
    EventRoles program after := fun occurrence member event => by
  rcases occurrences occurrence member with role | ⟨old, held, element, role⟩
  · exact role event
  · rw [← role]
    exact roles old held (element ▸ event)

theorem EventRoles.shrink {program : Program} {before after : State} (roles : EventRoles program before)
    (occurrences : ∀ occurrence ∈ after.occurrences, occurrence ∈ before.occurrences) : EventRoles program after :=
  roles.transport fun occurrence member => .inr ⟨occurrence, occurrences occurrence member, rfl, rfl⟩

/-- A body keeps its element's Multi-Instance envelope through a change each of whose bodies is of an element with
one, or carries the element and role of an occurrence before. -/
theorem BodyRoles.transport {program : Program} {before after : State} (bodies : BodyRoles program before)
    (occurrences : ∀ occurrence ∈ after.occurrences, occurrence.role ≠ .element →
      ((occurrence.role = .multiInstanceBody →
        (((program.element? occurrence.element).bind (·.envelope?)).bind (·.multiInstance)).isSome = true) ∧
      (occurrence.role = .job → ((program.element? occurrence.element).bind (·.start?)).isSome = false)) ∨
      ∃ old ∈ before.occurrences, old.element = occurrence.element ∧ old.role = occurrence.role) :
    BodyRoles program after := fun occurrence member => by
  by_cases own : occurrence.role = .element
  · exact ⟨fun body => absurd (own.symm.trans body) nofun, fun job => absurd (own.symm.trans job) nofun⟩
  rcases occurrences occurrence member own with fits | ⟨old, held, element, role⟩
  · exact fits
  · rw [← element, ← role]
    exact bodies old held

theorem BodyRoles.shrink {program : Program} {before after : State} (bodies : BodyRoles program before)
    (occurrences : ∀ occurrence ∈ after.occurrences, occurrence ∈ before.occurrences) : BodyRoles program after :=
  bodies.transport fun occurrence member _ => .inr ⟨occurrence, occurrences occurrence member, rfl, rfl⟩

/-- An item keeps waiting for an occurrence of the element role through a change each of whose items waits for what
an item waited for before, and each of whose occurrences an item waits for carries the identity and role of one
before. -/
theorem ItemRoles.transport {before after : State} (roles : ItemRoles before)
    (items : ∀ item ∈ itemList after.openItems, ∃ old ∈ itemList before.openItems, old.id.occurrence = item.id.occurrence)
    (occurrences : ∀ item ∈ itemList after.openItems, ∀ occurrence ∈ after.occurrences, occurrence.id = item.id.occurrence →
      ∃ old ∈ before.occurrences, old.id = occurrence.id ∧ old.role = occurrence.role) : ItemRoles after :=
  fun item member occurrence present named => by
    obtain ⟨old, held, same, role⟩ := occurrences item member occurrence present named
    obtain ⟨waiting, open_, waits⟩ := items item member
    rw [← role]
    exact roles waiting open_ old held (same.trans (named.trans waits.symm))

theorem ItemRoles.shrink {before after : State} (roles : ItemRoles before)
    (items : ∀ item ∈ itemList after.openItems, item ∈ itemList before.openItems)
    (occurrences : ∀ occurrence ∈ after.occurrences, occurrence ∈ before.occurrences) : ItemRoles after :=
  roles.transport (fun item member => ⟨item, items item member, rfl⟩)
    fun _ _ occurrence present _ => ⟨occurrence, occurrences occurrence present, rfl, rfl⟩

/-- The queued raises stay sound through a change that queues no raise, issues nothing back and adds no unbegun
occurrence. -/
theorem RaisesSound.transport {program : Program} {before after : State} (raises : RaisesSound program before)
    (signals : ∀ raised origin, Signal.raise raised origin ∈ allSignals after →
      Signal.raise raised origin ∈ allSignals before)
    (grows : ScopeGrows before after) (issued : OccurrenceGrows before after)
    (occurrences : ∀ occurrence ∈ after.occurrences, occurrence.begun = false → occurrence ∈ before.occurrences) :
    RaisesSound program after := fun raised origin queued event => by
  obtain ⟨below, thrower, begun⟩ := raises raised origin (signals raised origin queued) event
  refine ⟨grows.issued below, issued _ thrower, fun occurrence member named => ?_⟩
  cases flag : occurrence.begun
  · simpa only [Bool.false_eq_true, flag] using begun occurrence (occurrences occurrence member flag) named
  · rfl

/-- `RaisesSound` reads the queue, the scope occurrences, the counters and the occurrences. -/
theorem RaisesSound.same {program : Program} {s t : State} (raises : RaisesSound program s)
    (signals : allSignals t = allSignals s) (ordinals : t.scopeOrdinals = s.scopeOrdinals) (scopes : t.scopes = s.scopes)
    (counters : t.occurrenceOrdinals = s.occurrenceOrdinals) (occurrences : t.occurrences = s.occurrences)
    (table : t.issued = s.issued) : RaisesSound program t :=
  raises.transport (fun _ _ queued => signals ▸ queued)
    (.of_same (congrArg (List.map ScopeOccurrence.id) scopes) ordinals (.of_eq table))
    (.of_same (congrArg (List.map ScopeOccurrence.id) scopes) ordinals counters (.of_eq table))
    fun _ member _ => occurrences ▸ member

/-! ## Replacing the slots -/

/-- `t` agrees with `s` on every field `WellFormed` reads but the slots and the busy index, which `SlotsSettled` and
`BusyCounted` cover (`slots_wellFormed`); the token index is one of them, since no slot writer moves a token. Each holds by
`rfl` where a writer leaves the field alone. -/
structure SlotsOnly (s t : State) : Prop where
  instanceId : t.instanceId = s.instanceId := by rfl
  status : t.status = s.status := by rfl
  scopeMap : t.scopeMap = s.scopeMap := by rfl
  occurrenceMap : t.occurrenceMap = s.occurrenceMap := by rfl
  batchTokens : t.batchTokens = s.batchTokens := by rfl
  queuedTokens : t.queuedTokens = s.queuedTokens := by rfl
  variables : t.variables = s.variables := by rfl
  openItems : t.openItems = s.openItems := by rfl
  itemOrdinals : t.itemOrdinals = s.itemOrdinals := by rfl
  scopeOrdinals : t.scopeOrdinals = s.scopeOrdinals := by rfl
  occurrenceOrdinals : t.occurrenceOrdinals = s.occurrenceOrdinals := by rfl
  issuing : t.issuing = s.issuing := by rfl
  issueNext : t.issueNext = s.issueNext := by rfl
  issued : t.issued = s.issued := by rfl
  activations : t.activations = s.activations := by rfl
  batchSignals : t.batchSignals = s.batchSignals := by rfl
  queuedSignals : t.queuedSignals = s.queuedSignals := by rfl
  failure : t.failure = s.failure := by rfl
  transitions : t.transitions = s.transitions := by rfl
  offerRounds : t.offerRounds = s.offerRounds := by rfl
  outboxes : t.outboxes = s.outboxes := by rfl
  draft : t.draft = s.draft := by rfl
  tokensIn : t.tokensIn = s.tokensIn := by rfl
  owners : t.owners = s.owners := by rfl
  attached : t.attached = s.attached := by rfl
  elements : t.elements = s.elements := by rfl
  calledIn : t.calledIn = s.calledIn := by rfl
  refs : t.refs = s.refs := by rfl

/-- `t` with the fields `SlotsOnly` names taken from `s`. -/
abbrev SlotsOnly.onto (s t : State) : State :=
  { t with instanceId := s.instanceId, status := s.status, scopeMap := s.scopeMap, occurrenceMap := s.occurrenceMap
           batchTokens := s.batchTokens, queuedTokens := s.queuedTokens, variables := s.variables, openItems := s.openItems
           itemOrdinals := s.itemOrdinals, scopeOrdinals := s.scopeOrdinals, occurrenceOrdinals := s.occurrenceOrdinals
           issuing := s.issuing, issueNext := s.issueNext, issued := s.issued, activations := s.activations
           batchSignals := s.batchSignals, queuedSignals := s.queuedSignals, failure := s.failure
           transitions := s.transitions, offerRounds := s.offerRounds, outboxes := s.outboxes, draft := s.draft
           tokensIn := s.tokensIn, owners := s.owners
           attached := s.attached, elements := s.elements, calledIn := s.calledIn, refs := s.refs }

theorem SlotsOnly.eq {s t : State} (same : SlotsOnly s t) : t = SlotsOnly.onto s t := by
  unfold SlotsOnly.onto
  rw [← same.instanceId, ← same.status, ← same.scopeMap, ← same.occurrenceMap, ← same.batchTokens,
    ← same.queuedTokens, ← same.variables, ← same.openItems, ← same.itemOrdinals, ← same.scopeOrdinals,
    ← same.occurrenceOrdinals, ← same.issuing, ← same.issueNext, ← same.issued, ← same.activations,
    ← same.batchSignals, ← same.queuedSignals, ← same.failure, ← same.transitions, ← same.offerRounds, ← same.outboxes, ← same.draft, ← same.tokensIn,
    ← same.owners, ← same.attached, ← same.elements, ← same.calledIn, ← same.refs]

/-! ## Narrowing -/

/-- `after` holds what `before` holds, with no more open items, tokens, queued signals or start facts of the input in
progress, and no new identifier: the phases that only drop or reorder entries, and, with their variable sets changed
(`WellFormed.reshape`), the variable writes. -/
structure Narrows (before after : State) : Prop where
  /-- The scope map itself is kept, so its keying is; `Narrows.scopes` reads the list view. -/
  scopeMap : after.scopeMap = before.scopeMap
  scopeOrdinals : after.scopeOrdinals = before.scopeOrdinals
  /-- The occurrence map itself is kept, so its keying is; `Narrows.occurrences` reads the list view. -/
  occurrenceMap : after.occurrenceMap = before.occurrenceMap
  activations : after.activations = before.activations
  occurrenceOrdinals : after.occurrenceOrdinals = before.occurrenceOrdinals
  instances : ∀ scope, after.instanceOf scope = before.instanceOf scope
  recorded : FailureRecorded before → FailureRecorded after
  items : ItemsNarrow after.openItems before.openItems after.itemOrdinals before.itemOrdinals
  tokens : Fewer (allQueuedTokens after) (allQueuedTokens before)
  signals : Fewer (allSignals after) (allSignals before)
  starts : ∀ fact ∈ starts after, fact ∈ starts before
  slots : SlotsWithin before after
  /-- The closure's Multi-Instance marks stay (`RenameCovered.touched`); a change that leaves them alone proves it by
  default. -/
  marks : ∀ k, before.slots.touchedBodies.contains k = true → after.slots.touchedBodies.contains k = true := by
    exact fun _ => id
  /-- The closure's compensation marks stay (`RenameCovered.committed`), as the Multi-Instance marks do. -/
  compensationMarks : MarksKept before.slots.compensation after.slots.compensation := by exact .same _
  issued : after.issued = before.issued
  issuing : after.issuing = before.issuing
  issueNext : after.issueNext = before.issueNext
  /-- The position counter, which bounds the committed compensation positions (`PositionTabled`), is kept. -/
  nextOrder : after.nextOrder = before.nextOrder := by exact rfl
  /-- The units that ran keep their transitions (`IssuerFresh.ran`); a change that leaves the transitions alone proves
  it by default. -/
  ran : ∀ unit, before.transitions.contains unit = true → after.transitions.contains unit = true := by exact fun _ => id
  /-- The offer index stays counted (`RoundsCounted`); a change that leaves it and the transitions alone proves it by
  default. -/
  rounds : RoundsCounted before → RoundsCounted after := by exact id
  /-- The queues' keys stay their units' (`QueuesKeyed`); a change that leaves the queues and the transitions alone proves
  it by default. -/
  queues : QueuesKeyed before → QueuesKeyed after := by exact id
  /-- The running-context index stays coherent (`HoldersIndexed`); a change that leaves the compensation slot alone
  proves it by default. -/
  holders : HoldersIndexed before.slots.compensation → HoldersIndexed after.slots.compensation := by exact id
  /-- The resume index stays counted (`ResumesCounted`), by default as the running-context index does. -/
  resumes : ResumesCounted before.slots.compensation → ResumesCounted after.slots.compensation := by exact id
  /-- The trigger index stays counted (`TriggersCounted`), by default as the running-context index does. -/
  triggers : TriggersCounted before.slots.compensation → TriggersCounted after.slots.compensation := by exact id
  /-- The retained-record index stays coherent (`RetainedIndexed`), by default as the running-context index does. -/
  retainedIn : RetainedIndexed before.slots.compensation → RetainedIndexed after.slots.compensation := by exact id
  /-- The called-instance index is kept with the scope map (`CalledIndexed`); a change that leaves it alone proves it
  by default. -/
  calledIn : after.calledIn = before.calledIn := by rfl
  /-- The reference index is kept with the occurrence map (`RefsIndexed`); a change that leaves it alone proves it by
  default. -/
  refs : after.refs = before.refs := by rfl
  /-- The token index stays coherent (`TokensIndexed`); a change that leaves the queue and the index alone proves it by
  default. -/
  tokensIn : TokensIndexedBy before.tokensIn before.queuedTokens → TokensIndexedBy after.tokensIn after.queuedTokens := by
    exact id
  /-- The owner index is kept with the scope map (`OwnersIndexed`); a change that leaves it alone proves it by default. -/
  owners : after.owners = before.owners := by rfl
  /-- The attachment index stays coherent (`AttachedIndexed`); a change that leaves the open items and the index alone
  proves it by default. -/
  attached : ItemsIndexedBy before.attached before.openItems (·.attachedTo) →
    ItemsIndexedBy after.attached after.openItems (·.attachedTo) := by exact id
  /-- The element index stays coherent (`ElementsIndexed`), by default as the attachment index does. -/
  elements : ItemsIndexedBy before.elements before.openItems (·.byElement) →
    ItemsIndexedBy after.elements after.openItems (·.byElement) := by exact id

theorem Narrows.scopes {before after : State} (narrows : Narrows before after) : after.scopes = before.scopes := by
  rw [scopes_eq, scopes_eq, narrows.scopeMap]

theorem Narrows.occurrences {before after : State} (narrows : Narrows before after) :
    after.occurrences = before.occurrences :=
  occurrences_congr narrows.occurrenceMap

/-- A state that narrows a well-formed one is well-formed when it starts no occurrence key twice, its variable sets
belong to scope occurrences that stand, and its busy index counts it: narrowing may drop tokens and items, which the
writer that dropped them unmarks (`Kernel.Laws.State.BusyIndex`, `Kernel.Laws.State.ReachKept`). -/
theorem WellFormed.reshape {before after : State} (formed : WellFormed program before) (narrows : Narrows before after)
    (once : StartedOnce after) (located : ∀ x ∈ after.variables, x ∈ scopeIds after) (busy : BusyCounted after)
    (reach : ReachCounted after) : WellFormed program after := by
  have keys : ∀ occurrence, key after occurrence = key before occurrence := fun _ => key_congr (narrows.instances _)
  have items : itemList after.openItems ⊆ itemList before.openItems := by exact narrows.items.subset
  have grows : ScopeGrows before after :=
    .of_same (congrArg (List.map ScopeOccurrence.id) narrows.scopes) narrows.scopeOrdinals (.of_eq narrows.issued)
  have issued : OccurrenceGrows before after :=
    .of_same (congrArg (List.map ScopeOccurrence.id) narrows.scopes) narrows.scopeOrdinals narrows.occurrenceOrdinals
      (.of_eq narrows.issued)
  have counts : ∀ k, Counted before k → Counted after k := fun _ counted =>
    counted.congr narrows.activations (fun _ _ held => narrows.issued ▸ held)
  have settled := formed.settled.transport narrows.slots issued grows
    (fun _ member _ => .inl (narrows.occurrences ▸ member))
    (fun _ queued => queued.shrink narrows.signals.subset narrows.tokens.subset)
    (fun _ member => narrows.signals.subset member) (fun _ member => .inl (narrows.scopes ▸ member))
  have queue : QueueSound after := {
    arm := fun host element scope queued => by
      obtain ⟨host', scope', begun⟩ := formed.queue.arm host element scope (narrows.signals.subset queued)
      exact ⟨issued _ host', grows.issued scope', narrows.occurrences ▸ begun⟩
    armScope := fun scope queued => grows.issued (formed.queue.armScope scope (narrows.signals.subset queued))
    armGateway := fun occurrence gateway scope queued => by
      obtain ⟨occurrence', scope', begun⟩ := formed.queue.armGateway occurrence gateway scope (narrows.signals.subset queued)
      exact ⟨issued _ occurrence', grows.issued scope', narrows.occurrences ▸ begun⟩
    ends := fun status failure queued => formed.queue.ends status failure (narrows.signals.subset queued)
    completes := fun id leave writes rule queued =>
      let ⟨named, unstaged⟩ := formed.queue.completes id leave writes rule (narrows.signals.subset queued)
      ⟨issued _ named, fun occurrence member => unstaged occurrence (narrows.occurrences ▸ member)⟩
    compensates := fun scope activity trigger leave resume queued =>
      (formed.queue.compensates scope activity trigger leave resume (narrows.signals.subset queued)).keep grows counts
        issued
    cancels := fun raised origin queued =>
      (formed.queue.cancels raised origin (narrows.signals.subset queued)).keep grows counts fun x _ stands =>
        ⟨by rw [scopeIds, ← narrows.scopes]; exact stands, narrows.instances x⟩
    fires := fun id fired queued =>
      let ⟨sound, untimed⟩ := formed.queue.fires id fired (narrows.signals.subset queued)
      ⟨sound.keep (fun _ _ held => narrows.issued ▸ held) fun _ member _ => .inl (items member), untimed⟩ }
  have rooted : Rooted after := by
    obtain ⟨present, parentless, reach⟩ := formed.rooted
    refine ⟨by simpa only [scopeIds, narrows.scopes, List.mem_map] using present, by simpa only [narrows.scopes, ScopeOccurrence.parent_eq] using parentless, ?_⟩
    intro scope member
    exact Within.congr narrows.scopes (reach scope (narrows.scopes ▸ member))
  have raises : RaisesSound program after := formed.raises.transport (fun _ _ queued => narrows.signals.subset queued)
    grows issued fun _ member _ => narrows.occurrences ▸ member
  have issuer : IssuerFresh after := formed.issuer.grow narrows.issued narrows.issuing narrows.issueNext narrows.ran
  have positions := formed.issued.positionsKept (fun _ member => narrows.scopes ▸ member) (.of_eq narrows.issued)
  have occurrencePositions :=
    formed.issued.occurrencePositionsKept (fun _ member => narrows.occurrences ▸ member) (.of_eq narrows.issued)
  have distinct : Distinct after := ⟨narrows.occurrenceMap ▸ formed.distinct.occurrencesKeyed,
    narrows.items.keyed formed.distinct.items, narrows.scopeMap ▸ formed.distinct.scopesKeyed,
    by rw [narrows.occurrences, funext keys]; exact formed.distinct.keys⟩
  have issuedAfter : IssuedBelow after :=
    ⟨fun occurrence member => issued _ (formed.issued.occurrences occurrence (narrows.occurrences ▸ member)),
      fun item member =>
        let ⟨owner, below, tabled⟩ := formed.issued.items item (items member)
        ⟨owner, fun present n committed => Nat.lt_of_lt_of_le (below (narrows.occurrences ▸ present) n committed)
          (narrows.items.ordinals _), fun unit index fresh => narrows.issued ▸ tabled unit index fresh⟩,
      fun scope member => grows.issued (formed.issued.scopes scope (narrows.scopes ▸ member)), positions,
      occurrencePositions, formed.issued.namesKept (fun _ member => narrows.scopes ▸ member) (.of_eq narrows.issued),
      formed.issued.slotsKept narrows.issued⟩
  have owned : Owned after := {
    occurrenceScopes := by simpa only [narrows.occurrences, scopeIds, narrows.scopes, List.mem_map] using formed.owned.occurrenceScopes
    itemScopes := fun item member => by
      simpa only [scopeIds, narrows.scopes, List.mem_map] using formed.owned.itemScopes item (items member)
    itemOccurrences := fun item member => by simpa only [narrows.occurrences] using formed.owned.itemOccurrences item (items member)
    attachments := fun item member => by simpa only [narrows.occurrences] using formed.owned.attachments item (items member)
    scopeOwners := by simpa only [narrows.scopes, narrows.occurrences] using formed.owned.scopeOwners
    variableScopes := located
    tokenScopes := fun token member => by
      simpa only [scopeIds, narrows.scopes, List.mem_map] using formed.owned.tokenScopes token (narrows.tokens.subset member)
    occurrenceKeys := by simpa only [narrows.occurrences] using formed.owned.occurrenceKeys
    occurrenceElements := by simpa only [narrows.occurrences] using formed.owned.occurrenceElements
    parkedScopes := fun waiting member => by
      simpa only [scopeIds, narrows.scopes, List.mem_map] using formed.owned.parkedScopes waiting (narrows.slots.parked waiting member) }
  refine {
  issued := issuedAfter
  issuer := issuer
  busy := busy
  tokensIn := narrows.tokensIn formed.tokensIn
  owners := by rw [OwnersIndexed, narrows.owners, narrows.scopeMap]; exact formed.owners
  attached := narrows.attached formed.attached
  elements := narrows.elements formed.elements
  holders := narrows.holders formed.holders
  retainedIn := narrows.retainedIn formed.retainedIn
  resumes := narrows.resumes formed.resumes
  reach := reach
  called := formed.called.frame narrows.calledIn narrows.scopeMap
  refs := formed.refs.frame narrows.refs narrows.occurrenceMap fun o _ => keys o
  triggers := narrows.triggers formed.triggers
  parkedTargets := formed.parkedTargets.sub narrows.slots.parked
  parkedArrived := formed.parkedArrived.sub narrows.slots.parked fun _ member => narrows.occurrences ▸ member
  parkedIndexed := narrows.slots.indexed formed.parkedIndexed
  rounds := narrows.rounds formed.rounds
  queues := narrows.queues formed.queues
  covered := ?covered
  distinct := distinct
  startedOnce := once
  activations := ?activations
  reservations := ?reservations
  owned := owned
  rooted := rooted
  failure := narrows.recorded formed.failure
  queue := queue
  counted := fun fact started => (formed.counted fact (narrows.starts fact started)).congr narrows.activations (fun _ _ held => narrows.issued ▸ held)
  occurrencesCounted := ?occurrencesCounted
  ownedBelow := by simpa only [OwnedBelow, narrows.scopes, narrows.occurrences, ScopeOccurrence.parent_eq] using formed.ownedBelow
  claimed := ?claimed
  settled := settled
  attachedReserved := formed.attachedReserved.shrink (fun _ member => items member) fun _ member _ => narrows.occurrences ▸ member
  typed := formed.typed.shrink (fun _ member => items member) (fun _ member _ => narrows.occurrences ▸ member)
    fun _ member => narrows.signals.subset member
  worked := formed.worked.shrink (fun _ member => items member) fun _ member _ => narrows.occurrences ▸ member
  roles := formed.roles.shrink fun _ member => narrows.occurrences ▸ member
  raises := raises
  bodyRoles := formed.bodyRoles.shrink fun _ member => narrows.occurrences ▸ member
  itemRoles := formed.itemRoles.shrink (fun _ member => items member) fun _ member => narrows.occurrences ▸ member
  sited := formed.sited.shrink (fun _ member => items member) fun _ member => narrows.occurrences ▸ member
  stagedItems := formed.stagedItems.shrink (fun _ member => narrows.occurrences ▸ member) items }
  case covered =>
    exact formed.covered.within narrows.slots narrows.scopes (fun _ member => narrows.occurrences ▸ member) items
      (.of_eq narrows.issued) grows issued (fun _ queued => queued.shrink narrows.signals.subset narrows.tokens.subset)
      counts narrows.marks narrows.compensationMarks (Nat.le_of_eq narrows.nextOrder.symm)
  case activations =>
    exact ⟨by simpa only [State.counts, narrows.activations, List.mem_map, Prod.exists, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, forall_exists_index, and_imp] using formed.activations.positive,
      by simpa only [State.counts, narrows.activations, List.mem_map, Prod.exists, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, forall_exists_index, and_imp] using formed.activations.resolved⟩
  case reservations =>
    intro occurrence member unbegun fact started
    rw [keys]
    exact formed.reservations occurrence (narrows.occurrences ▸ member) unbegun fact (narrows.starts fact started)
  case occurrencesCounted =>
    intro occurrence member
    rw [keys]
    exact (formed.occurrencesCounted occurrence (narrows.occurrences ▸ member)).congr narrows.activations (fun _ _ held => narrows.issued ▸ held)
  case claimed =>
    exact formed.claimed.shrink (fun _ member => items member) (fun _ member => narrows.occurrences ▸ member)
      (by simpa only [narrows.occurrences, scopeIds, narrows.scopes, List.mem_map] using formed.owned.occurrenceScopes)
      (by simp only [scopeIds, narrows.scopes, List.mem_map, imp_self, implies_true]) (fun x _ => narrows.instances x) issued grows
      narrows.signals narrows.tokens

/-- A state that narrows a well-formed one with the same variable sets is well-formed when it starts no occurrence key
twice. -/
theorem WellFormed.narrow {before after : State} (formed : WellFormed program before) (narrows : Narrows before after)
    (variables : after.variables = before.variables) (once : StartedOnce after) (busy : BusyCounted after)
    (reach : ReachCounted after) : WellFormed program after :=
  formed.reshape narrows once (by simpa only [variables, scopeIds, narrows.scopes, List.mem_map] using formed.owned.variableScopes) busy reach

/-- Start facts that are a permutation of a well-formed state's, with nothing else but the journal and the draft
changed, keep it well-formed. -/
theorem WellFormed.permuted {before after : State} (formed : WellFormed program before) (narrows : Narrows before after)
    (variables : after.variables = before.variables) (perm : (starts after).Perm (starts before)) (busy : BusyCounted after)
    (reach : ReachCounted after) : WellFormed program after :=
  formed.narrow narrows variables ((perm.map _).nodup_iff.mpr formed.startedOnce) busy reach

/-- A well-formed state with its status and failure changed together stays well-formed; changing them keeps every
process instance (`Laws.State`). -/
theorem WellFormed.withStatus {s : State} (formed : WellFormed program s) {status : InstanceStatus}
    {failure : Option InstanceFailure} (instances : ∀ scope, { s with status, failure }.instanceOf scope = s.instanceOf scope)
    (recorded : failure.isSome = true ↔ status = .failed) (busy : BusyCounted { s with status, failure })
    (reach : ReachCounted { s with status, failure }) : WellFormed program { s with status, failure } :=
  formed.narrow {
      scopeMap := rfl, scopeOrdinals := rfl, occurrenceMap := rfl, activations := rfl, occurrenceOrdinals := rfl,
      instances := instances,
      recorded := fun _ => recorded, items := .refl _, tokens := .refl _, signals := .refl _, starts := fun _ => id,
      slots := .same rfl, issued := rfl, issuing := rfl, issueNext := rfl } rfl
    formed.startedOnce busy reach

/-- What `WellFormed` reads besides the variable sets: `setVariable` and `removeVariable` keep all of it. -/
structure SameButVariables (before after : State) : Prop where
  scopeMap : after.scopeMap = before.scopeMap
  scopeOrdinals : after.scopeOrdinals = before.scopeOrdinals
  occurrenceMap : after.occurrenceMap = before.occurrenceMap
  items : after.openItems = before.openItems
  ordinals : after.itemOrdinals = before.itemOrdinals
  tokens : allQueuedTokens after = allQueuedTokens before
  activations : after.activations = before.activations
  occurrenceOrdinals : after.occurrenceOrdinals = before.occurrenceOrdinals
  journal : after.journal = before.journal
  transitions : after.transitions = before.transitions
  draft : after.draft = before.draft
  status : after.status = before.status
  failure : after.failure = before.failure
  signals : allSignals after = allSignals before
  queues : QueuesKept before after
  instances : ∀ scope, after.instanceOf scope = before.instanceOf scope
  instanceId : after.instanceId = before.instanceId
  slots : after.slots = before.slots
  issued : after.issued = before.issued
  issuing : after.issuing = before.issuing
  issueNext : after.issueNext = before.issueNext
  nextOrder : after.nextOrder = before.nextOrder := by rfl
  busyCount : after.busyCount = before.busyCount
  idled : after.idled = before.idled := by rfl
  queued : after.queuedTokens = before.queuedTokens := by rfl
  index : after.tokensIn = before.tokensIn := by rfl
  owners : after.owners = before.owners := by rfl
  attached : after.attached = before.attached := by rfl
  elements : after.elements = before.elements := by rfl
  reachIn : after.reachIn = before.reachIn := by rfl
  reporting : after.reporting = before.reporting := by rfl
  calledIn : after.calledIn = before.calledIn := by rfl
  refs : after.refs = before.refs := by rfl
  offerRounds : after.offerRounds = before.offerRounds := by rfl
  outboxes : after.outboxes = before.outboxes := by rfl

theorem SameButVariables.scopes {before after : State} (same : SameButVariables before after) : after.scopes = before.scopes := by
  rw [scopes_eq, scopes_eq, same.scopeMap]

theorem SameButVariables.occurrences {before after : State} (same : SameButVariables before after) :
    after.occurrences = before.occurrences :=
  occurrences_congr same.occurrenceMap

/-- A state that differs from a well-formed one only in its variable sets is well-formed when every set belongs to a
present scope occurrence. -/
theorem WellFormed.ofVariables {before after : State} (formed : WellFormed program before) (same : SameButVariables before after)
    (located : ∀ x ∈ after.variables, x ∈ scopeIds after) (busy : BusyCounted after) (reach : ReachCounted after) :
    WellFormed program after :=
  formed.reshape {
      scopeMap := same.scopeMap, scopeOrdinals := same.scopeOrdinals, occurrenceMap := same.occurrenceMap, activations := same.activations,
      occurrenceOrdinals := same.occurrenceOrdinals, instances := same.instances,
      recorded := by simp only [FailureRecorded, same.failure, same.status, imp_self],
      items := by rw [same.items, same.ordinals]; exact .refl _, tokens := by rw [same.tokens]; exact .refl _,
      signals := by rw [same.signals]; exact .refl _,
      starts := by simp only [starts, same.transitions, same.draft, List.mem_append, List.mem_flatMap, List.mem_map, Prod.exists, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, exists_eq_right, imp_self, implies_true],
      slots := .same same.slots, marks := fun _ mark => same.slots ▸ mark,
      compensationMarks := by rw [same.slots]; exact .same _, issued := same.issued, issuing := same.issuing,
      issueNext := same.issueNext, nextOrder := same.nextOrder,
      ran := fun _ held => same.transitions ▸ held, rounds := fun held => held.frame same.offerRounds same.transitions,
      holders := fun held => same.slots ▸ held, retainedIn := fun held => same.slots ▸ held,
      resumes := fun held => same.slots ▸ held, triggers := fun held => same.slots ▸ held, calledIn := same.calledIn, refs := same.refs,
      tokensIn := fun held => by rw [same.queued, same.index]; exact held, owners := same.owners,
      attached := fun held => by rw [same.attached, same.items]; exact held,
      elements := fun held => by rw [same.elements, same.items]; exact held
      queues := fun keyed => keyed.ofKept same.queues same.outboxes same.transitions }
    (by simpa only [StartedOnce, starts, same.transitions, same.draft, List.map_append] using formed.startedOnce) located busy reach

/-! ## Where a queued trigger comes from

What a step's hooks are handed about the trigger a queued compensation or Cancel raise names, stated over the fields
alone so that `Kernel.Laws.Step.HookContract`, the features' records and the frames of the proof lanes read one
vocabulary: the occurrence a throw raises or compensates from was begun from a state that kept the invariant
(`BegunFrom`, `RaisesFrom`), a raise or compensation `Step` runs was taken off the head of a queue that kept it
(`Popped`), and a caught Cancel's compensation takes the trigger of the raise it was taken off (`RollsBack`), through
search steps that move no trigger (`Steady`). -/

/-- `signal` queues no compensation and no Cancel raise, so it carries no trigger. -/
def Untriggered (signal : Signal) : Prop :=
  (∀ scope activity trigger leave resume, signal ≠ .compensate scope activity trigger leave resume) ∧
    ∀ event origin, signal = .raise event origin → event.isCancel = false

/-- What a raise's search steps keep of what it reads: the occurrences, the scope occurrences, their process instances,
the activation counters and the queued begins, with no identity issued back, no compensation run added and only
signals queued that carry no trigger (`Untriggered`). -/
structure Steady (before after : State) : Prop where
  occurrences : after.occurrences = before.occurrences
  scopes : after.scopes = before.scopes
  issued : OccurrenceGrows before after
  ordinals : after.scopeOrdinals = before.scopeOrdinals
  queued : ∀ request, Queued after request → Queued before request
  instances : ∀ scope, after.instanceOf scope = before.instanceOf scope
  activations : after.activations = before.activations
  runs : ∀ run ∈ after.slots.compensation.runs, run ∈ before.slots.compensation.runs
  signals : ∃ more, allSignals after = allSignals before ++ more ∧ ∀ signal ∈ more, Untriggered signal
  table : TableGrows before after

theorem Steady.refl (state : State) : Steady state state :=
  ⟨rfl, rfl, .refl _, rfl, fun _ => id, fun _ => rfl, rfl, fun _ => id, ⟨[], by simp only [List.append_nil], by simp only [List.not_mem_nil, false_implies, implies_true]⟩, .refl _⟩

theorem Steady.trans {first second third : State} (one : Steady first second) (two : Steady second third) :
    Steady first third := by
  obtain ⟨more, appended, quiet⟩ := one.signals
  obtain ⟨further, appendedTwo, quietTwo⟩ := two.signals
  refine ⟨two.occurrences.trans one.occurrences, two.scopes.trans one.scopes, one.issued.trans two.issued,
    two.ordinals.trans one.ordinals,
    fun request queued => one.queued request (two.queued request queued), fun scope => (two.instances scope).trans
      (one.instances scope), two.activations.trans one.activations, fun run inside => one.runs run (two.runs run inside),
    ⟨more ++ further, by rw [appendedTwo, appended, List.append_assoc], fun signal inside => ?_⟩, one.table.trans two.table⟩
  rcases List.mem_append.mp inside with early | late
  · exact quiet signal early
  · exact quietTwo signal late

/-- A `Steady` step keeps every scope-key history: it keeps the scope occurrences and their counters. -/
theorem Steady.grows {before after : State} (steady : Steady before after) : ScopeGrows before after :=
  .of_same (congrArg (List.map (·.id)) steady.scopes) steady.ordinals steady.table

/-- What `Step.begin` establishes of the request it begins from `before`, for the throw its occurrence of the element
role makes (`Step.roleOf`, `Laws.Step.HookContract.arriveThrow`): the request's scope occurrence stands and the
reservation it names, if any, is beginnable there, so the begun occurrence is that unbegun reservation or a fresh issue
under the element's own counter. -/
structure BeginsThrow (before : State) (request : BeginRequest) (occurrence : Occurrence) : Prop where
  scope : request.scope ∈ scopeIds before
  reserved : ∀ id, request.reserved = some id → Startable before request.scope id
  role : occurrence.role = .element

/-- `occurrence` is the one a begin from a state that kept `inv` began, in `state`, for a throw (`BeginsThrow`). -/
def BegunFrom (inv : State → Prop) (state : State) (occurrence : Occurrence) : Prop :=
  ∃ before request role sourceType, inv before ∧ BeginsThrow before request occurrence ∧
    before.beginOccurrence request role sourceType = (state, occurrence)

/-- `state` is where a throw raises from: the state a begin of `occurrence` from a state that kept `inv` left, or that
state with the occurrence's completion queued. -/
def RaisesFrom (inv : State → Prop) (occurrence : Occurrence) (state : State) : Prop :=
  ∃ base, BegunFrom inv base occurrence ∧ (state = base ∨ ∃ leave, state = base.signal (.complete occurrence.id leave [] .outward))

/-- `state` is what taking `signal`, queued under `unit`, off a queue that kept `inv` left. -/
def Popped (inv : State → Prop) (signal : Signal) (state : State) : Prop :=
  ∃ queue unit, inv queue ∧ queue.queuedSignals[unit]? = some signal ∧
    state = { queue with queuedSignals := queue.queuedSignals.erase unit }

/-- `trigger` is the thrower of a Cancel raise taken off a queue that kept `inv` (`Popped`), whose search reached
`state`, or `state` with a host disarmed, by `Steady` steps: the trigger a caught Cancel's compensation takes
(`Feature.Propagation.leaveOccurrence`). The raise's scope occurrence stood when it was taken off, since a search from
a scope occurrence that is gone fails (`Feature.Propagation.searchScopes`, #121). -/
def RollsBack (inv : State → Prop) (trigger : OccurrenceName) (state : State) : Prop :=
  ∃ base raised origin searched, Popped inv (.raise raised origin) base ∧ origin.scope ∈ scopeIds base ∧
    raised.isCancel = true ∧
    Steady base searched ∧ (state = searched ∨ ∃ host, state = searched.disarm host) ∧
    trigger = { processInstanceId := searched.instanceOf origin.scope, element := origin.element,
                activation := origin.activation, role := .element }

section Weaken

variable {inv weaker : State → Prop} (weakens : ∀ t, inv t → weaker t)
include weakens

theorem BegunFrom.imp {state : State} {occurrence : Occurrence} (begun : BegunFrom inv state occurrence) :
    BegunFrom weaker state occurrence := by
  obtain ⟨before, request, rest⟩ := begun
  obtain ⟨role, sourceType, holds, made⟩ := rest
  exact ⟨before, request, role, sourceType, weakens _ holds, made⟩

theorem RaisesFrom.imp {occurrence : Occurrence} {state : State} (raises : RaisesFrom inv occurrence state) :
    RaisesFrom weaker occurrence state := by
  obtain ⟨base, begun, at_⟩ := raises
  exact ⟨base, begun.imp weakens, at_⟩

theorem Popped.imp {signal : Signal} {state : State} (popped : Popped inv signal state) : Popped weaker signal state := by
  obtain ⟨queue, unit, holds, rest₁⟩ := popped
  obtain ⟨found, same⟩ := rest₁
  exact ⟨queue, unit, weakens _ holds, found, same⟩

theorem RollsBack.imp {trigger : OccurrenceName} {state : State} (rolls : RollsBack inv trigger state) :
    RollsBack weaker trigger state := by
  obtain ⟨base, raised, origin, rest⟩ := rolls
  obtain ⟨searched, popped, rest⟩ := rest
  exact ⟨base, raised, origin, searched, popped.imp weakens, rest⟩

end Weaken

end Kernel.Laws.State
