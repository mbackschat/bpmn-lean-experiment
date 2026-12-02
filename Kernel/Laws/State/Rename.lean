module

public import Kernel.State.Rename
public import Kernel.Laws.State.History
public import Kernel.Laws.State.Occurrence
public import Kernel.Laws.State.Iterations
public import Kernel.Laws.State.ItemIndex
import all Kernel.State.Rename

/-! # Laws of the state: renaming at commit (DC12)

What `Kernel.State.Rename` computes, read from its bodies: a layered key renames segment by segment (`renameScope_eq`),
the renaming that fixes every issue fixes every identity (`renameScope_id`, `renameSlots_id`), and the renamed state's
fields as equations (`renameState_scopes` and its siblings), for the commit's laws, which see no body of this module.
Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

/-- A segment renamed. -/
def renameSegment (r : Issue → Issue) (segment : ScopeSegment) : ScopeSegment := { segment with ordinal := r segment.ordinal }

/-- `r` keeps every committed issue. -/
def Fixes (r : Issue → Issue) : Prop := ∀ n, r (.committed n) = .committed n

theorem renameSegment_committed {r : Issue → Issue} (fixes : Fixes r) {segment : ScopeSegment}
    (committed : segment.ordinal.isFresh = false) : renameSegment r segment = segment := by
  obtain ⟨element, ordinal⟩ := segment
  cases ordinal with
  | committed n => simp only [renameSegment, fixes n]
  | fresh => simp only [isFresh_fresh, Bool.true_eq_false] at committed

theorem map_committed {r : Issue → Issue} (fixes : Fixes r) {segments : List ScopeSegment}
    (committed : ∀ segment ∈ segments, segment.ordinal.isFresh = false) : segments.map (renameSegment r) = segments := by
  conv => rhs; rw [← List.map_id segments]
  exact List.map_congr_left fun segment member => renameSegment_committed fixes (committed segment member)

theorem renameScope_go {r : Issue → Issue} (fixes : Fixes r) :
    ∀ (segments : List ScopeSegment) (scope : ScopeOccurrenceId) (same : scope.segments = segments), Layered segments →
      renameWalk r segments scope same = ScopeOccurrenceId.ofSegments (segments.map (renameSegment r))
  | [], scope, same, _ => by
    simp only [renameWalk, List.map_nil]
    exact ScopeOccurrenceId.ext (by rw [same, ScopeOccurrenceId.ofSegments_segments])
  | segment :: rest, scope, same, ⟨top, below⟩ => by
    unfold renameWalk
    split
    · rename_i n committed
      have fixed := map_committed fixes (segments := segment :: rest)
        (fun c member => by
          rcases List.mem_cons.mp member with rfl | above
          · rw [committed]; simp only [isFresh_committed]
          · exact top (by rw [committed]; simp only [isFresh_committed]) c above)
      rw [fixed]
      exact ScopeOccurrenceId.ext (by rw [same, ScopeOccurrenceId.ofSegments_segments])
    · rename_i unit index fresh
      rw [renameScope_go fixes rest _ rfl below]
      exact ScopeOccurrenceId.ext (by simp only [ScopeOccurrenceId.ofSegments_segments, List.map_cons, renameSegment])

/-- **The renaming of a layered key** renames every segment. -/
theorem renameScope_eq {r : Issue → Issue} (fixes : Fixes r) {scope : ScopeOccurrenceId} (layered : Layered scope.segments) :
    renameScope r scope = .ofSegments (scope.segments.map (renameSegment r)) :=
  renameScope_go fixes _ scope rfl layered

/-- The renaming's equations, for the modules that state its clauses without its bodies. -/
theorem renameId_eq (r : Issue → Issue) (id : OccurrenceId) :
    renameId r id = { id with scope := renameScope r id.scope, ordinal := r id.ordinal } := by
  unfold renameId; rfl

theorem renameItemKey_eq (r : Issue → Issue) (key : ItemKey) :
    renameItemKey r key = { key with occurrence := renameId r key.occurrence, ordinal := r key.ordinal } := by
  unfold renameItemKey; rfl

/-- A scope occurrence record renamed by a commit. -/
abbrev renamedScope (r : Issue → Issue) (scope : ScopeOccurrence) : ScopeOccurrence :=
  { scope with id := renameScope r scope.id, position := r scope.position, occurrence := scope.occurrence.map (renameId r)
               calledInstance := scope.calledInstance.map (·.rename r) }

/-- The renamed scope map re-keys every record under its renamed key (`Keyed.refold`). -/
theorem renameState_scopes (r p : Issue → Issue) (c : Continuation → Continuation) (s : State) :
    (renameState r p c s).scopeMap = Keyed.refold ScopeOccurrence.id (renamedScope r) s.scopeMap := by
  unfold renameState; rfl

/-- Every scope occurrence of the renamed state is one of `s`, renamed. -/
theorem renameState_scope_of {r p : Issue → Issue} {c : Continuation → Continuation} {s : State} {entry : ScopeOccurrence}
    (member : entry ∈ (renameState r p c s).scopes) : ∃ old ∈ s.scopes, entry = renamedScope r old := by
  rw [scopes_eq, renameState_scopes, scopeList_eq] at member
  rw [scopes_eq, scopeList_eq]
  exact Keyed.mem_refold_of member

/-- The standing keys of the renamed state are `s`'s, renamed, whatever the renaming: a renamed key is inserted and
never removed, only its record replaced. -/
theorem renameState_keys {r p : Issue → Issue} {c : Continuation → Continuation} {s : State} {x : ScopeOccurrenceId} :
    x ∈ standingKeys (renameState r p c s) ↔ x ∈ (standingKeys s).map (renameScope r) := by
  unfold standingKeys
  rw [scopes_eq, scopes_eq, renameState_scopes, scopeList_eq, scopeList_eq, Keyed.keys_refold, List.map_map]
  rfl

/-- A renaming that maps no two standing keys onto one keeps every scope occurrence of `s`, renamed. -/
theorem renameState_scope_mem {r p : Issue → Issue} {c : Continuation → Continuation} {s : State}
    (distinct : (standingKeys s).Nodup)
    (apart : ∀ x ∈ standingKeys s, ∀ y ∈ standingKeys s, renameScope r x = renameScope r y → x = y) {old : ScopeOccurrence}
    (member : old ∈ s.scopes) : renamedScope r old ∈ (renameState r p c s).scopes := by
  have values : ∀ {scope : ScopeOccurrence}, scope ∈ Keyed.values s.scopeMap → scope ∈ s.scopes := fun inside => by
    rw [scopes_eq, scopeList_eq]; exact inside
  rw [scopes_eq, renameState_scopes, scopeList_eq]
  rw [scopes_eq, scopeList_eq] at member
  refine Keyed.mem_refold (fun a aIn b bIn same => ?_) member
  exact nodup_map_eq distinct (values aIn) (values bIn)
    (apart _ (List.mem_map_of_mem (values aIn)) _ (List.mem_map_of_mem (values bIn)) same)

theorem renameState_scopesKeyed (r p : Issue → Issue) (c : Continuation → Continuation) (s : State) :
    ScopesKeyed (renameState r p c s).scopeMap := by
  rw [renameState_scopes]; exact Keyed.keyedOn_refold _ _

/-- An occurrence record renamed by a commit, its continuation through `c`. -/
abbrev renamedOccurrence (r p : Issue → Issue) (c : Continuation → Continuation) (occurrence : Occurrence) : Occurrence :=
  { occurrence with id := renameId r occurrence.id, scope := renameScope r occurrence.scope, position := p occurrence.position
                    continuation := c occurrence.continuation, activation := r occurrence.activation }

/-- The renamed occurrence map re-keys every record under its renamed key (`Keyed.refold`). -/
theorem renameState_occurrences (r p : Issue → Issue) (c : Continuation → Continuation) (s : State) :
    (renameState r p c s).occurrenceMap = Keyed.refold Occurrence.id (renamedOccurrence r p c) s.occurrenceMap := by
  unfold renameState; rfl

/-- Every occurrence of the renamed state is one of `s`, renamed. -/
theorem renameState_occurrence_of {r p : Issue → Issue} {c : Continuation → Continuation} {s : State} {entry : Occurrence}
    (member : entry ∈ (renameState r p c s).occurrences) : ∃ old ∈ s.occurrences, entry = renamedOccurrence r p c old := by
  rw [occurrences_eq, renameState_occurrences, occurrenceList_eq] at member
  rw [occurrences_eq, occurrenceList_eq]
  exact Keyed.mem_refold_of member

/-- A renaming that maps no two occurrence keys onto one keeps every occurrence of `s`, renamed. -/
theorem renameState_occurrence_mem {r p : Issue → Issue} {c : Continuation → Continuation} {s : State}
    (apart : ∀ a ∈ s.occurrences, ∀ b ∈ s.occurrences, renameId r a.id = renameId r b.id → a = b) {old : Occurrence}
    (member : old ∈ s.occurrences) : renamedOccurrence r p c old ∈ (renameState r p c s).occurrences := by
  rw [occurrences_eq, renameState_occurrences, occurrenceList_eq]
  rw [occurrences_eq, occurrenceList_eq] at member apart
  exact Keyed.mem_refold apart member

/-- The renamed occurrences sit under their own keys. -/
theorem renameState_occurrencesKeyed (r p : Issue → Issue) (c : Continuation → Continuation) (s : State) :
    OccurrencesKeyed (renameState r p c s).occurrenceMap := by
  rw [renameState_occurrences]; exact Keyed.keyedOn_refold _ _

theorem renameState_variables (r p : Issue → Issue) (c : Continuation → Continuation) (s : State) :
    (renameState r p c s).variables =
      s.variables.foldl (fun renamed scope entries => renamed.insert (renameScope r scope) entries) ∅ := by
  unfold renameState; rfl

theorem insertAll_getElem? {β : Type} (f : ScopeOccurrenceId → ScopeOccurrenceId) {y : ScopeOccurrenceId} {v : β} :
    ∀ (entries : List (ScopeOccurrenceId × β)) (acc : TreeMap ScopeOccurrenceId β compare),
      (entries.foldl (fun renamed entry => renamed.insert (f entry.1) entry.2) acc)[y]? = some v →
        acc[y]? = some v ∨ ∃ entry ∈ entries, f entry.1 = y ∧ entry.2 = v
  | [], _, found => .inl found
  | entry :: entries, acc, found => by
    rcases insertAll_getElem? f entries _ found with here | ⟨other, member, renamed, value⟩
    · rw [Std.ExtTreeMap.getElem?_insert] at here
      split at here
      · next same => exact .inr ⟨entry, List.mem_cons_self, Std.LawfulEqCmp.compare_eq_iff_eq.mp same, Option.some.inj here⟩
      · exact .inl here
    · exact .inr ⟨other, List.mem_cons_of_mem _ member, renamed, value⟩

/-- A key-renamed map's entry is an original entry under a key renamed to it: renaming keys moves values, never
makes one. -/
theorem renameKeys_getElem? {β : Type} {f : ScopeOccurrenceId → ScopeOccurrenceId} {m : TreeMap ScopeOccurrenceId β compare}
    {y : ScopeOccurrenceId} {v : β} (found : (m.foldl (fun (renamed : TreeMap ScopeOccurrenceId β compare) x v => renamed.insert (f x) v) ∅)[y]? = some v) :
    ∃ x, f x = y ∧ m[x]? = some v := by
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList] at found
  rcases insertAll_getElem? f _ _ found with empty | ⟨⟨x, w⟩, member, renamed, rfl⟩
  · simp only [Std.ExtTreeMap.not_mem_empty, not_false_eq_true, getElem?_neg, reduceCtorEq] at empty
  · exact ⟨x, renamed, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp member⟩

/-- A key of a key-renamed map is an original key renamed. -/
theorem renameKeys_mem {β : Type} {f : ScopeOccurrenceId → ScopeOccurrenceId} {m : TreeMap ScopeOccurrenceId β compare}
    {y : ScopeOccurrenceId} (member : y ∈ m.foldl (fun (renamed : TreeMap ScopeOccurrenceId β compare) x v => renamed.insert (f x) v) ∅) : ∃ x ∈ m, f x = y := by
  obtain ⟨v, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp member)
  obtain ⟨x, renamed, was⟩ := renameKeys_getElem? found
  exact ⟨x, Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by simp only [was, Option.isSome_some]), renamed⟩

theorem renameState_openItems (r p : Issue → Issue) (c : Continuation → Continuation) (s : State) : (renameState r p c s).openItems = s.openItems.foldl
    (fun renamed _ item =>
      let item := { item with id := renameItemKey r item.id, position := r item.position, scope := renameScope r item.scope
                              attachedTo := item.attachedTo.map (renameId r) }
      renamed.insert item.id item) ∅ := by
  unfold renameState; rfl

theorem renameState_slots (r p : Issue → Issue) (c : Continuation → Continuation) (s : State) : (renameState r p c s).slots =
    { renameSlots r s.slots with
      parkedIndex := if s.slots.parkedMap.isEmpty then s.slots.parkedIndex
        else renameParkedIndex r s.slots.parkedMap s.slots.parkedIndex (touchedArrivals s.slots.parkedMap s.issued) } := by
  unfold renameState; rfl

theorem renameState_journal (r p : Issue → Issue) (c : Continuation → Continuation) (s : State) :
    (renameState r p c s).journal = s.journal.map (renameTransition r) := by
  unfold renameState; rfl

@[simp] theorem renameTransition_ended (r : Issue → Issue) (transition : Transition) :
    (renameTransition r transition).ended = transition.ended.map fun (key, terminal) => (renameKey r key, terminal) := by
  unfold renameTransition; rfl

/-- The renaming as an equation: every field but the identities it renames is kept. -/
theorem renameState_eq (r p : Issue → Issue) (c : Continuation → Continuation) (s : State) : renameState r p c s = { s with
    scopeMap := Keyed.refold ScopeOccurrence.id (renamedScope r) s.scopeMap
    occurrenceMap := Keyed.refold Occurrence.id (renamedOccurrence r p c) s.occurrenceMap
    variables := s.variables.foldl (fun renamed scope entries => renamed.insert (renameScope r scope) entries) ∅
    openItems := s.openItems.foldl (fun renamed _ item =>
      let item := { item with id := renameItemKey r item.id, position := r item.position, scope := renameScope r item.scope
                              attachedTo := item.attachedTo.map (renameId r) }
      renamed.insert item.id item) ∅
    slots := { renameSlots r s.slots with
      parkedIndex := if s.slots.parkedMap.isEmpty then s.slots.parkedIndex
        else renameParkedIndex r s.slots.parkedMap s.slots.parkedIndex (touchedArrivals s.slots.parkedMap s.issued) }
    offerSeed := s.offerSeed.map (renameScope r)
    journal := s.journal.map (renameTransition r)
    intents := s.intents.map fun intent => { intent with origin := renameName r intent.origin }
    failure := s.failure.map (renameFailure r)
    busyCount := (renameState r p c s).busyCount, owners := (renameState r p c s).owners
    attached := (renameState r p c s).attached, elements := (renameState r p c s).elements
    reachIn := (renameState r p c s).reachIn, calledIn := (renameState r p c s).calledIn
    idled := (renameState r p c s).idled } := by
  unfold renameState; rfl

@[simp] theorem renameState_scopeOrdinals (r p : Issue → Issue) (c : Continuation → Continuation) (s : State) :
    (renameState r p c s).scopeOrdinals = s.scopeOrdinals := by
  unfold renameState; rfl

@[simp] theorem renameState_occurrenceOrdinals (r p : Issue → Issue) (c : Continuation → Continuation) (s : State) :
    (renameState r p c s).occurrenceOrdinals = s.occurrenceOrdinals := by
  unfold renameState; rfl

@[simp] theorem renameState_itemOrdinals (r p : Issue → Issue) (c : Continuation → Continuation) (s : State) :
    (renameState r p c s).itemOrdinals = s.itemOrdinals := by
  unfold renameState; rfl

@[simp] theorem renameState_activations (r p : Issue → Issue) (c : Continuation → Continuation) (s : State) :
    (renameState r p c s).activations = s.activations := by
  unfold renameState; rfl

/-- The renaming keeps every field but the identities it renames. -/
theorem renameState_frame (r p : Issue → Issue) (c : Continuation → Continuation) (s : State) : renameState r p c s = { s with
    scopeMap := (renameState r p c s).scopeMap, occurrenceMap := (renameState r p c s).occurrenceMap
    variables := (renameState r p c s).variables, openItems := (renameState r p c s).openItems
    slots := (renameState r p c s).slots, offerSeed := (renameState r p c s).offerSeed, journal := (renameState r p c s).journal
    intents := (renameState r p c s).intents, failure := (renameState r p c s).failure
    busyCount := (renameState r p c s).busyCount, owners := (renameState r p c s).owners
    attached := (renameState r p c s).attached, elements := (renameState r p c s).elements
    reachIn := (renameState r p c s).reachIn, calledIn := (renameState r p c s).calledIn
    idled := (renameState r p c s).idled } := by
  unfold renameState; rfl

/-- The renaming recounts the busy index from the busy list of the state it renames into, and rebuilds the owner index
from its scope occurrences and the attachment and element indexes from its open items. -/
theorem renameState_recounted (r p : Issue → Issue) (c : Continuation → Continuation) (s : State) :
    ∃ renamed : State, renameState r p c s =
      { renamed with busyCount := busyMark ∅ renamed.busyScopes, owners := ownersOf renamed.scopeMap
                     attached := itemsOf (·.attachedTo) renamed.openItems, elements := itemsOf (·.byElement) renamed.openItems
                     reachIn := reachMark ∅ renamed.reachEntries
                     calledIn := countMark ∅ (renamed.scopes.filterMap (·.calledInstance))
                     idled := idleSeed (busyMark ∅ renamed.busyScopes) (renamed.scopes.map (·.id)) } := by
  unfold renameState; exact ⟨_, rfl⟩

/-- The renaming leaves the owner index indexing the renamed scope occurrences, whatever the state it renames. -/
theorem renameState_owners (r p : Issue → Issue) (c : Continuation → Continuation) (s : State) :
    OwnersIndexedBy (renameState r p c s).owners (renameState r p c s).scopeMap := by
  obtain ⟨renamed, made⟩ := renameState_recounted r p c s
  rw [made]
  exact ownersOf_indexed renamed.scopeMap

/-- The renaming leaves the attachment index indexing the renamed open items, whatever the state it renames. -/
theorem renameState_attached (r p : Issue → Issue) (c : Continuation → Continuation) (s : State) :
    ItemsIndexedBy (renameState r p c s).attached (renameState r p c s).openItems (·.attachedTo) := by
  obtain ⟨renamed, made⟩ := renameState_recounted r p c s
  rw [made]
  exact itemsOf_indexed _ renamed.openItems

/-- The renaming leaves the element index indexing the renamed open items, whatever the state it renames. -/
theorem renameState_elements (r p : Issue → Issue) (c : Continuation → Continuation) (s : State) :
    ItemsIndexedBy (renameState r p c s).elements (renameState r p c s).openItems (·.byElement) := by
  obtain ⟨renamed, made⟩ := renameState_recounted r p c s
  rw [made]
  exact itemsOf_indexed _ renamed.openItems

/-- **The rebuild restores the index**: a state's owner index rebuilt from its scope occurrences, as the host's decode
rebuilds it (`restoreIndexes`), is the index the state held wherever that index indexed them. -/
theorem ownersOf_restores {s : State} (indexed : OwnersIndexedBy s.owners s.scopeMap) : ownersOf s.scopeMap = s.owners :=
  (ownersOf_indexed s.scopeMap).unique indexed

theorem renameWalk_id {r : Issue → Issue} (same : ∀ issue, r issue = issue) :
    ∀ (segments : List ScopeSegment) (scope : ScopeOccurrenceId) (h : scope.segments = segments),
      renameWalk r segments scope h = scope
  | [], _, _ => by simp only [renameWalk]
  | segment :: rest, scope, h => by
    unfold renameWalk
    split
    · rfl
    · rw [renameWalk_id same rest _ rfl, same]
      exact ScopeOccurrenceId.ext (by simp only [h])

theorem renameScope_id {r : Issue → Issue} (same : ∀ issue, r issue = issue) (scope : ScopeOccurrenceId) :
    renameScope r scope = scope :=
  renameWalk_id same _ scope rfl

theorem renameId_id {r : Issue → Issue} (same : ∀ issue, r issue = issue) (id : OccurrenceId) : renameId r id = id := by
  simp only [renameId, renameScope_id same, same]

theorem renameItemKey_id {r : Issue → Issue} (same : ∀ issue, r issue = issue) (key : ItemKey) :
    renameItemKey r key = key := by
  simp only [renameItemKey, renameId_id same, same]

section Identity

variable {r : Issue → Issue} (same : ∀ issue, r issue = issue)
include same

/-- The renaming that fixes every issue fixes the slots but for the running-context and resume indexes, which it builds
afresh from the runs (`holdersOf`, `resumesOf`). -/
theorem renameSlots_id (slots : FeatureSlots) : renameSlots r slots =
    { slots with
      compensation := { slots.compensation with holders := holdersOf slots.compensation.runMap
                                                resumes := resumesOf slots.compensation.runMap
                                                triggers := runTriggersOf slots.compensation.runMap } } := by
  have ids : renameId r = id := funext (renameId_id same)
  have scopes : renameScope r = id := funext (renameScope_id same)
  have keys : renameKey r = id := funext fun key => by simp only [renameKey, rename_id same, same, id_eq]
  have names : renameName r = id := funext fun name => by simp only [renameName, rename_id same, same, id_eq]
  have compensable : renameCompensable r = id := funext fun record => by
    simp only [renameCompensable, renameScope_id same, keys, id_eq, List.map_id_fun']
  have resume : renameResume r = id := funext fun resume => by
    cases resume <;> simp [renameResume, renameScope_id same, renameId_id same]
  have iteration : renameIteration r = id := funext fun iteration => by
    cases iteration <;> simp [renameIteration, renameScope_id same]
  cases slots with | mk parked parkedIndex parkedBy heldMap multiInstanceMap compensation instances =>
  cases compensation with | mk retained runMap holders resumes triggers =>
  have mapId : ∀ m : TreeMap Nat Iteration compare, m.map (fun _ => (id : Iteration → Iteration)) = m :=
    fun _ => Std.ExtTreeMap.map_id
  simp only [renameSlots, ids, id_eq, Keyed.rebuild_self, renameScope_id same, iteration, mapId, activeRenamed_id,
      compensable, List.map_id_fun, names, List.map_id_fun', Option.map_id, resume, FeatureSlots.mk.injEq,
      Compensations.mk.injEq, true_and, and_true]
  have runs := Keyed.rebuild_self runMap
  exact ⟨Keyed.rebuild_self _, runs, by rw [runs]; exact ⟨rfl, rfl, rfl⟩⟩

end Identity

/-! ## The renaming's equations for the commit's clause laws

`Kernel.Laws.Step.Compacted` and the Proofs relations' clause modules read the renamed slots, transitions and their
parts without the bodies of `Kernel.State.Rename`, which only this module opens. -/

theorem renameKey_eq (r : Issue → Issue) (key : OccurrenceKey) :
    renameKey r key = { key with processInstanceId := key.processInstanceId.rename r, activation := r key.activation } := by
  unfold renameKey; rfl

theorem renameName_eq (r : Issue → Issue) (name : OccurrenceName) :
    renameName r name = { name with processInstanceId := name.processInstanceId.rename r, activation := r name.activation } := by
  unfold renameName; rfl

theorem renameCompensable_eq (r : Issue → Issue) (record : Compensable) :
    renameCompensable r record =
      { record with
        scope := renameScope r record.scope, occurrence := renameKey r record.occurrence
        children := record.children.map fun child => { child with occurrence := renameKey r child.occurrence } } := by
  unfold renameCompensable; rfl

@[simp] theorem renameResume_complete (r : Issue → Issue) (occurrence : OccurrenceId) (leave : Leave) :
    renameResume r (.complete occurrence leave) = .complete (renameId r occurrence) leave := by
  simp only [renameResume]

@[simp] theorem renameResume_occur (r : Issue → Issue) (element : ElementId) (scope : ScopeOccurrenceId) (leave : Leave) :
    renameResume r (.occur element scope leave) = .occur element (renameScope r scope) leave := by
  simp only [renameResume]

@[simp] theorem renameResume_group (r : Issue → Issue) (context : ScopeOccurrenceId) :
    renameResume r (.group context) = .group (renameScope r context) := by
  simp only [renameResume]

@[simp] theorem renameIteration_active (r : Issue → Issue) (scope : ScopeOccurrenceId) :
    renameIteration r (.active scope) = .active (renameScope r scope) := by
  simp only [renameIteration]

@[simp] theorem renameIteration_waiting (r : Issue → Issue) : renameIteration r .waiting = .waiting := by
  simp only [renameIteration]

@[simp] theorem renameIteration_completed (r : Issue → Issue) (output : Option Value) :
    renameIteration r (.completed output) = .completed output := by
  simp only [renameIteration]

@[simp] theorem renameCause_idle (r : Issue → Issue) (scope : ScopeOccurrenceId) :
    renameCause r (.idle scope) = .idle (renameScope r scope) := by
  simp only [renameCause]

@[simp] theorem renameCause_input (r : Issue → Issue) (tag : InputTag) : renameCause r (.input tag) = .input tag := by
  simp only [renameCause]

@[simp] theorem renameCause_signal (r : Issue → Issue) (name : String) : renameCause r (.signal name) = .signal name := by
  simp only [renameCause]

@[simp] theorem renameCause_arrive (r : Issue → Issue) (flow : FlowId) : renameCause r (.arrive flow) = .arrive flow := by
  simp only [renameCause]

theorem renameTransition_eq (r : Issue → Issue) (transition : Transition) :
    renameTransition r transition = { transition with
      cause := renameCause r transition.cause, owner := renameScope r transition.owner
      started := transition.started.map fun fact =>
        { fact with owner := renameScope r fact.owner, occurrence := renameKey r fact.occurrence }
      ended := transition.ended.map fun (key, terminal) => (renameKey r key, terminal)
      ready := transition.ready.map (renameKey r) } := by
  unfold renameTransition; rfl

theorem renameSlots_eq (r : Issue → Issue) (slots : FeatureSlots) : renameSlots r slots =
    { parkedMap := slots.parkedMap.foldl (fun renamed occurrence flow => renamed.insert (renameId r occurrence) flow) ∅
      parkedIndex := slots.parkedIndex
      parkedBy := slots.parkedBy
      heldMap := slots.heldMap.foldl (fun renamed occurrence scope => renamed.insert (renameId r occurrence) (renameScope r scope)) ∅
      multiInstanceMap := slots.multiInstanceMap.foldl (fun renamed occurrence record => renamed.insert (renameId r occurrence)
        { record with scope := renameScope r record.scope, iterations := record.iterations.map fun _ => renameIteration r
                      active := record.active.foldl (fun renamed scope items => activeMerge renamed (renameScope r scope) items) ∅ }) ∅
      compensation := {
        retained := slots.compensation.retained.map (renameCompensable r)
        runMap := slots.compensation.runMap.foldl (fun renamed key record => renamed.insert
          { scope := renameScope r key.scope, trigger := renameName r key.trigger }
          { record with pending := record.pending.map (renameCompensable r)
                        running := record.running.map fun (context, record) => (renameScope r context, renameCompensable r record)
                        leave := record.leave.map (renameId r), resume := record.resume.map (renameResume r) }) ∅
        holders := holdersOf (slots.compensation.runMap.foldl (fun renamed key record => renamed.insert
          { scope := renameScope r key.scope, trigger := renameName r key.trigger }
          { record with pending := record.pending.map (renameCompensable r)
                        running := record.running.map fun (context, record) => (renameScope r context, renameCompensable r record)
                        leave := record.leave.map (renameId r), resume := record.resume.map (renameResume r) }) ∅)
        resumes := resumesOf (slots.compensation.runMap.foldl (fun renamed key record => renamed.insert
          { scope := renameScope r key.scope, trigger := renameName r key.trigger }
          { record with pending := record.pending.map (renameCompensable r)
                        running := record.running.map fun (context, record) => (renameScope r context, renameCompensable r record)
                        leave := record.leave.map (renameId r), resume := record.resume.map (renameResume r) }) ∅)
        triggers := runTriggersOf (slots.compensation.runMap.foldl (fun renamed key record => renamed.insert
          { scope := renameScope r key.scope, trigger := renameName r key.trigger }
          { record with pending := record.pending.map (renameCompensable r)
                        running := record.running.map fun (context, record) => (renameScope r context, renameCompensable r record)
                        leave := record.leave.map (renameId r), resume := record.resume.map (renameResume r) }) ∅) }
      instances := slots.instances.map fun data => { data with root := renameScope r data.root } } := by
  unfold renameSlots; rfl

/-- A parked arrival renamed by a commit. -/
abbrev renamedParked (r : Issue → Issue) (waiting : Parked) : Parked :=
  { occurrence := renameId r waiting.occurrence, flow := waiting.flow }

/-- Every parked arrival of the renamed slots is one of `slots`, renamed. -/
theorem renameSlots_parked_of {r : Issue → Issue} {slots : FeatureSlots} {waiting : Parked}
    (member : waiting ∈ (renameSlots r slots).parked) : ∃ old ∈ slots.parked, waiting = renamedParked r old := by
  rw [parked_eq, renameSlots_eq, mem_parkedList] at member
  obtain ⟨k, v, found, renamed⟩ := Keyed.rekey_getElem? (g := fun flow => flow) member
  exact ⟨{ occurrence := k, flow := v }, mem_parkedList.mpr found, by cases waiting; simp_all only [Parked.mk.injEq,
      and_self]⟩

/-- A held occurrence renamed by a commit. -/
abbrev renamedHeld (r : Issue → Issue) (held : Held) : Held :=
  { occurrence := renameId r held.occurrence, scope := renameScope r held.scope }

/-- Every held occurrence of the renamed slots is one of `slots`, renamed. -/
theorem renameSlots_held_of {r : Issue → Issue} {slots : FeatureSlots} {entry : Held}
    (member : entry ∈ (renameSlots r slots).held) : ∃ old ∈ slots.held, entry = renamedHeld r old := by
  rw [held_eq, renameSlots_eq, mem_heldList] at member
  obtain ⟨k, v, found, renamed⟩ := Keyed.rekey_getElem? member
  exact ⟨{ occurrence := k, scope := v }, mem_heldList.mpr found, by cases entry; simp_all only [Held.mk.injEq, and_self]⟩

/-- A running Multi-Instance body renamed by a commit. -/
abbrev renamedBody (r : Issue → Issue) (run : MultiInstanceRun) : MultiInstanceRun :=
  { run with scope := renameScope r run.scope, occurrence := renameId r run.occurrence,
             iterations := run.iterations.map fun _ => renameIteration r
             active := run.active.foldl (fun renamed scope items => activeMerge renamed (renameScope r scope) items) ∅ }

/-- A renamed body lists its instances renamed. -/
@[simp] theorem renamedBody_instances (r : Issue → Issue) (run : MultiInstanceRun) :
    (renamedBody r run).instances = run.instances.map (renameIteration r) :=
  instances_map _ (renameIteration_waiting r) rfl

/-- A renamed slot is active only where the slot was, in its scope occurrence renamed. -/
theorem renameIteration_activeOf {r : Issue → Issue} {iteration : Iteration} {scope : ScopeOccurrenceId}
    (same : renameIteration r iteration = .active scope) : ∃ old, iteration = .active old ∧ scope = renameScope r old := by
  cases iteration <;> simp_all

/-- An active slot of a renamed body is an active slot of the body, renamed. -/
theorem renamed_slot {r : Issue → Issue} {run : MultiInstanceRun} {index : Nat} {scope : ScopeOccurrenceId}
    (active : (renamedBody r run).instances[index]? = some (.active scope)) :
    ∃ old, run.instances[index]? = some (.active old) ∧ scope = renameScope r old := by
  rw [renamedBody_instances, List.getElem?_map] at active
  obtain ⟨iteration, held, same⟩ := Option.map_eq_some_iff.mp active
  obtain ⟨old, rfl, rfl⟩ := renameIteration_activeOf same
  exact ⟨old, held, rfl⟩

/-- An active slot's scope occurrence of a renamed body is one of the body's active slots', renamed. -/
theorem renamed_active {r : Issue → Issue} {run : MultiInstanceRun} {scope : ScopeOccurrenceId}
    (active : Iteration.active scope ∈ (renamedBody r run).instances) :
    ∃ old, Iteration.active old ∈ run.instances ∧ scope = renameScope r old := by
  rw [renamedBody_instances] at active
  obtain ⟨iteration, held, same⟩ := List.mem_map.mp active
  obtain ⟨old, rfl, rfl⟩ := renameIteration_activeOf same
  exact ⟨old, held, rfl⟩

/-- Every running body of the renamed slots is one of `slots`, renamed. -/
theorem renameSlots_bodies_of {r : Issue → Issue} {slots : FeatureSlots} {run : MultiInstanceRun}
    (member : run ∈ (renameSlots r slots).multiInstances) :
    ∃ old, old ∈ slots.multiInstances ∧ renamedBody r old = run := by
  rw [multiInstances_eq, renameSlots_eq, mem_multiInstanceList] at member
  obtain ⟨k, v, found, renamed⟩ := Keyed.rekey_getElem? member
  refine ⟨v.toRun k, mem_multiInstanceList.mpr (by simpa only [run_occurrence, record_run] using found), ?_⟩
  rw [← run_record run, ← renamed.1, ← renamed.2]
  simp only [run_eq]

/-- A compensation run renamed by a commit. -/
abbrev renamedRun (r : Issue → Issue) (run : CompensationRun) : CompensationRun :=
  { run with scope := renameScope r run.scope, trigger := renameName r run.trigger, pending := run.pending.map (renameCompensable r)
             running := run.running.map fun (context, record) => (renameScope r context, renameCompensable r record)
             leave := run.leave.map (renameId r), resume := run.resume.map (renameResume r) }

/-- Every compensation run of the renamed slots is one of `slots`, renamed. -/
theorem renameSlots_runs_of {r : Issue → Issue} {slots : FeatureSlots} {run : CompensationRun}
    (member : run ∈ (renameSlots r slots).compensation.runs) :
    ∃ old ∈ slots.compensation.runs, renamedRun r old = run := by
  rw [runs_eq, renameSlots_eq, mem_runList] at member
  obtain ⟨k, v, found, renamed⟩ := Keyed.rekey_getElem? member
  refine ⟨v.toRun k, mem_runList.mpr (by simpa only [key_toRun, toRecord_toRun] using found), ?_⟩
  rw [← toRun_toRecord run, ← renamed.1, ← renamed.2]
  simp only [toRun_eq]

/-- The renamed runs are `slots`' runs renamed, up to order, when the renaming keeps their keys apart. -/
theorem renameSlots_runs_perm {r : Issue → Issue} {slots : FeatureSlots}
    (apart : ∀ a ∈ slots.compensation.runs, ∀ b ∈ slots.compensation.runs, renameScope r a.scope = renameScope r b.scope →
      renameName r a.trigger = renameName r b.trigger → a.scope = b.scope ∧ a.trigger = b.trigger) :
    (renameSlots r slots).compensation.runs.Perm (slots.compensation.runs.map (renamedRun r)) := by
  have keysApart : ∀ a ∈ slots.compensation.runs, ∀ b ∈ slots.compensation.runs,
      renamedRun r a = renamedRun r b → a = b := fun a aIn b bIn same => by
    obtain ⟨scopes, triggers⟩ := apart a aIn b bIn (by simpa only using congrArg CompensationRun.scope same)
      (by simpa only using congrArg CompensationRun.trigger same)
    have keyed : a.key = b.key := key_eq_iff.mpr ⟨scopes, triggers⟩
    rw [runs_eq] at aIn bIn
    rw [← toRun_toRecord a, ← toRun_toRecord b, ← keyed, Option.some.inj ((mem_runList.mp aIn).symm.trans
      (keyed ▸ mem_runList.mp bIn))]
  refine (List.perm_ext_iff_of_nodup (runList_nodup' _) ?_).mpr fun run => ⟨fun member => ?_, fun member => ?_⟩
  · rw [List.Nodup, List.pairwise_map]
    exact (runList_nodup' _).imp_of_mem fun aIn bIn ne same => ne (keysApart _ aIn _ bIn same)
  · obtain ⟨old, inside, rfl⟩ := renameSlots_runs_of member
    exact List.mem_map_of_mem inside
  · obtain ⟨old, inside, rfl⟩ := List.mem_map.mp member
    have found := mem_runList.mp inside
    rw [renameSlots_eq, mem_runList]
    have rekeyed := Keyed.rekey_getElem?_of
      (f := fun key : RunKey => { scope := renameScope r key.scope, trigger := renameName r key.trigger })
      (g := fun record : RunRecord => { record with pending := record.pending.map (renameCompensable r)
                                                    running := record.running.map fun (context, record) =>
                                                      (renameScope r context, renameCompensable r record)
                                                    leave := record.leave.map (renameId r)
                                                    resume := record.resume.map (renameResume r) })
      (fun a b a' b' aFound bFound same => ?_) found
    · simpa only [key_mk, toRecord_mk] using rekeyed
    · have aIn : a'.toRun a ∈ slots.compensation.runs := mem_runList.mpr (by simpa only [key_toRun, toRecord_toRun] using aFound)
      have bIn : b'.toRun b ∈ slots.compensation.runs := mem_runList.mpr (by simpa only [key_toRun, toRecord_toRun] using bFound)
      have keys := apart _ aIn _ bIn (by simpa only [scope_toRun] using congrArg RunKey.scope same) (by simpa only [trigger_toRun] using congrArg RunKey.trigger same)
      simp only [scope_toRun, trigger_toRun] at keys
      cases a; cases b
      simp only [RunKey.mk.injEq]
      exact keys

theorem renameId_keep {r : Issue → Issue} (fixes : Fixes r) {id : OccurrenceId} (scope : renameScope r id.scope = id.scope)
    {m : Nat} (ordinal : id.ordinal = .committed m) : renameId r id = id := by
  obtain ⟨scope', element, ordinal'⟩ := id
  simp only at scope ordinal
  subst ordinal
  rw [renameId_eq]
  simp only [scope, fixes m]

/-! ## The parking order index across the commit -/

/-- A fresh occurrence issue's key, from its claim, is among the closure's fresh occurrence keys. -/
theorem mem_freshOccurrences {issued : TreeMap Issue ClaimSlot compare} {unit : UnitKey} {index : Nat}
    {slot : ScopeSlot} (found : issued[Issue.fresh unit index]? = some (.occurrence slot)) :
    { scope := slot.parent, element := slot.element, ordinal := .fresh unit index } ∈ freshOccurrences issued := by
  unfold freshOccurrences
  exact List.mem_filterMap.mpr ⟨(_, _), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found, rfl⟩

/-- A parked arrival of fresh issue, its issue tabled under its own scope occurrence and element, is touched. -/
theorem mem_touchedArrivals {parked : ParkedMap} {issued : TreeMap Issue ClaimSlot compare} {o : OccurrenceId}
    {f : FlowId} {unit : UnitKey} {index : Nat} (found : parked[o]? = some f) (fresh : o.ordinal = .fresh unit index)
    (tabled : issued[Issue.fresh unit index]? = some (.occurrence { parent := o.scope, element := o.element })) :
    o ∈ touchedArrivals parked issued := by
  unfold touchedArrivals
  split
  · refine List.mem_filterMap.mpr ⟨(o, f), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found, ?_⟩
    simp only [fresh, isFresh_fresh, ↓reduceIte]
  · have issuedKey := mem_freshOccurrences tabled
    rw [← fresh] at issuedKey
    exact issuedKey

/-- The erasing pass of `renameParkedIndex` keeps exactly the places of no touched arrival `parked` holds. -/
theorem renameParkedIndex_erased (parked : ParkedMap) (p : ParkedPlace) :
    ∀ (touched : List OccurrenceId) (index : ParkedIndex),
      ((touched.foldl (fun index id => (parked[id]?).elim index fun flow =>
          index.erase (Parked.placeAt 0 { occurrence := id, flow })) index)[p]?).isSome = true ↔
        (index[p]?).isSome = true ∧ ∀ id ∈ touched, ∀ flow, parked[id]? = some flow →
          p ≠ Parked.placeAt 0 { occurrence := id, flow }
  | [], index => by simp only [List.foldl_nil, Std.ExtTreeMap.isSome_getElem?_eq_contains,
      Std.ExtTreeMap.contains_iff_mem, List.not_mem_nil, ne_eq, false_implies, implies_true, and_true]
  | id :: rest, index => by
    rw [List.foldl_cons, renameParkedIndex_erased parked p rest]
    cases found : parked[id]? with
    | none => simp only [Option.elim_none, Std.ExtTreeMap.isSome_getElem?_eq_contains, Std.ExtTreeMap.contains_iff_mem,
        ne_eq, List.mem_cons, forall_eq_or_imp, found, reduceCtorEq, false_implies, implies_true, true_and]
    | some f =>
      simp only [Option.elim, Std.ExtTreeMap.getElem?_erase, List.mem_cons, forall_eq_or_imp, found, Option.some.injEq,
        forall_eq']
      by_cases same : Parked.placeAt 0 { occurrence := id, flow := f } = p
      · subst same; simp only [Std.ReflCmp.compare_self, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, ne_eq,
          false_and, Std.ExtTreeMap.isSome_getElem?_eq_contains, Std.ExtTreeMap.contains_iff_mem, not_true_eq_false,
          and_false]
      · have ne : compare (Parked.placeAt 0 { occurrence := id, flow := f }) p ≠ .eq :=
          fun eq => same (Std.LawfulEqCmp.eq_of_compare eq)
        simp only [ne, ite_false]
        exact ⟨fun ⟨i, all⟩ => ⟨i, fun eq => same eq.symm, all⟩, fun ⟨i, _, all⟩ => ⟨i, all⟩⟩

/-- The inserting pass of `renameParkedIndex` adds exactly the renamed places of the touched arrivals `parked` holds. -/
theorem renameParkedIndex_inserted (r : Issue → Issue) (parked : ParkedMap) (p : ParkedPlace) :
    ∀ (touched : List OccurrenceId) (index : ParkedIndex),
      ((touched.foldl (fun index id => (parked[id]?).elim index fun flow =>
          index.insert (Parked.placeAt 0 { occurrence := renameId r id, flow }) ()) index)[p]?).isSome = true ↔
        (index[p]?).isSome = true ∨ ∃ id ∈ touched, ∃ flow, parked[id]? = some flow ∧
          p = Parked.placeAt 0 { occurrence := renameId r id, flow }
  | [], index => by simp only [List.foldl_nil, Std.ExtTreeMap.isSome_getElem?_eq_contains,
      Std.ExtTreeMap.contains_iff_mem, List.not_mem_nil, false_and, exists_const, or_false]
  | id :: rest, index => by
    rw [List.foldl_cons, renameParkedIndex_inserted r parked p rest]
    cases found : parked[id]? with
    | none =>
      simp only [found, Option.elim, List.mem_cons, exists_eq_or_imp, reduceCtorEq, false_and, exists_false, false_or]
    | some f =>
      simp only [Option.elim, Std.ExtTreeMap.getElem?_insert, List.mem_cons, exists_eq_or_imp, found, Option.some.injEq,
        exists_eq_left']
      by_cases same : Parked.placeAt 0 { occurrence := renameId r id, flow := f } = p
      · subst same; simp only [Std.ReflCmp.compare_self, ↓reduceIte, Option.isSome_some, true_or,
          Std.ExtTreeMap.isSome_getElem?_eq_contains, Std.ExtTreeMap.contains_iff_mem, or_true]
      · have ne : compare (Parked.placeAt 0 { occurrence := renameId r id, flow := f }) p ≠ .eq :=
          fun eq => same (Std.LawfulEqCmp.eq_of_compare eq)
        simp only [ne, ite_false]
        constructor
        · intro h
          rcases h with i | later
          · exact .inl i
          · exact .inr (.inr later)
        · intro h
          rcases h with i | e | later
          · exact .inl i
          · exact absurd e.symm same
          · exact .inr later

/-- **The touched renaming of the parking order index covers the renamed arrivals**: an index covering `m` renamed at
`touched` covers `m` renamed by `r`, where `r` moves no untouched arrival and keeps the arrivals' keys apart. Each
untouched place stays, its arrival's key kept; each touched arrival's place moves to its renamed key's. -/
theorem renameParkedIndex_covers {r : Issue → Issue} {m : ParkedMap} {index : ParkedIndex} {touched : List OccurrenceId}
    (covers : Covers index m) (kept : ∀ o f, m[o]? = some f → o ∉ touched → renameId r o = o)
    (apart : ∀ a b fa fb, m[a]? = some fa → m[b]? = some fb → renameId r a = renameId r b → a = b) :
    Covers (renameParkedIndex r m index touched)
      (m.foldl (fun renamed occurrence flow => renamed.insert (renameId r occurrence) flow) ∅) := by
  have moved : ∀ {o : OccurrenceId} {f : FlowId}, m[o]? = some f →
      (m.foldl (fun (renamed : ParkedMap) occurrence flow => renamed.insert (renameId r occurrence) flow) ∅)[renameId r o]? =
        some f :=
    fun found => Keyed.rekey_getElem?_of (g := fun flow => flow) apart found
  have placed : ∀ {o : OccurrenceId} {f : FlowId} {w : Parked}, Parked.placeAt 0 w = Parked.placeAt 0 { occurrence := o, flow := f } →
      w.occurrence = o ∧ w.flow = f := fun same =>
    ⟨congrArg ParkedPlace.occurrence same, congrArg ParkedPlace.flow same⟩
  intro p
  unfold renameParkedIndex
  rw [renameParkedIndex_inserted, renameParkedIndex_erased]
  constructor
  · rintro (⟨inside, untouched⟩ | ⟨id, _, f, ⟨found, rfl⟩⟩)
    · obtain ⟨w, wIn, rfl⟩ := (covers p).mp inside
      have wf := mem_parkedList.mp wIn
      have notTouched : w.occurrence ∉ touched := fun t => untouched _ t _ wf rfl
      refine ⟨w, mem_parkedList.mpr ?_, rfl⟩
      have := moved wf
      rwa [kept _ _ wf notTouched] at this
    · exact ⟨{ occurrence := renameId r id, flow := f }, mem_parkedList.mpr (moved found), rfl⟩
  · rintro ⟨w, wIn, rfl⟩
    obtain ⟨o, f, found, ⟨named, flowed⟩⟩ := Keyed.rekey_getElem? (g := fun flow => flow) (mem_parkedList.mp wIn)
    have wIs : w = { occurrence := renameId r o, flow := f } := by cases w; simp_all only [Option.some.injEq]
    by_cases t : o ∈ touched
    · exact .inr ⟨o, t, f, found, by rw [wIs]⟩
    · have same := kept o f found t
      refine .inl ⟨(covers _).mpr ⟨{ occurrence := o, flow := f }, mem_parkedList.mpr found, by rw [wIs, same]⟩, ?_⟩
      intro id idIn f' _ eq
      obtain ⟨occ, _⟩ := placed eq
      rw [wIs] at occ
      simp only [same] at occ
      exact t (occ ▸ idIn)

/-- A renamed resume holds the occurrence its old one holds suspended, in its scope occurrence renamed. -/
theorem suspended_renamed (r : Issue → Issue) (resume : Resume) :
    (renameResume r resume).suspended? = resume.suspended?.map fun waiting => { waiting with scope := renameScope r waiting.scope } := by
  cases resume <;> simp [renameResume, Resume.suspended?, renameId_eq]

end Kernel.Laws.State
