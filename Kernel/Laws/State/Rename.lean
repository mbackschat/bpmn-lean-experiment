module

public import Kernel.State.Rename
public import Kernel.Laws.State.History
public import Kernel.Laws.State.Occurrence
public import Kernel.Laws.State.Iterations
public import Kernel.Laws.State.ItemIndex
public import Kernel.Laws.State.Touched
public import Kernel.Laws.State.Retained
import all Kernel.State.Rename
import Kernel.Laws.State.Busy
import Kernel.Laws.State.Parked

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
  unfold renameState; split <;> rfl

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
                    continuation := c occurrence.continuation, activation := r occurrence.activation
                    released := occurrence.released.map fun source => { source with activation := r source.activation } }

/-- The renamed occurrence map re-keys every record under its renamed key (`Keyed.refold`). -/
theorem renameState_occurrences (r p : Issue → Issue) (c : Continuation → Continuation) (s : State) :
    (renameState r p c s).occurrenceMap = Keyed.refold Occurrence.id (renamedOccurrence r p c) s.occurrenceMap := by
  unfold renameState; split <;> rfl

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
  unfold renameState; split <;> rfl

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
                              site := item.site.mapHost (renameId r) }
      renamed.insert item.id item) ∅ := by
  unfold renameState; split <;> rfl

theorem renameState_slots (r p : Issue → Issue) (c : Continuation → Continuation) (s : State) : (renameState r p c s).slots =
    { renameSlots r s.slots with
      parkedIndex := if s.slots.parkedMap.isEmpty then s.slots.parkedIndex
        else renameParkedIndex r s.slots.parkedMap s.slots.parkedIndex (touchedArrivals s.slots.parkedMap s.issued)
      instances := renameInstances r (touchedScopes s.issued) s.slots.instances } := by
  unfold renameState; split <;> rfl

theorem renameState_transients (r p : Issue → Issue) (c : Continuation → Continuation) (s : State) :
    (renameState r p c s).transients = s.transients := by
  unfold renameState; split <;> rfl

theorem renameState_journal (r p : Issue → Issue) (c : Continuation → Continuation) (s : State) :
    (renameState r p c s).journal = s.journal.map (renameTransition r) := by
  unfold renameState; split <;> rfl

@[simp] theorem renameTransition_ended (r : Issue → Issue) (transition : Transition) :
    (renameTransition r transition).ended = transition.ended.map fun (key, terminal) => (renameKey r key, terminal) := by
  unfold renameTransition; rfl

/-- The renaming as an equation: every field but the identities it renames is kept. -/
theorem renameState_eq (r p : Issue → Issue) (c : Continuation → Continuation) (s : State) : renameState r p c s = { s with
    scopeMap := Keyed.refold ScopeOccurrence.id (renamedScope r) s.scopeMap
    occurrenceMap := Keyed.refold Occurrence.id (renamedOccurrence r p c) s.occurrenceMap
    variables := s.variables.foldl (fun renamed scope entries => renamed.insert (renameScope r scope) entries) ∅
    interrupted := s.interrupted.foldl (fun renamed scope mark => renamed.insert (renameScope r scope) mark) ∅
    endRaised := s.endRaised.foldl (fun renamed id mark => renamed.insert (renameId r id) mark) ∅
    openItems := s.openItems.foldl (fun renamed _ item =>
      let item := { item with id := renameItemKey r item.id, position := r item.position, scope := renameScope r item.scope
                              site := item.site.mapHost (renameId r) }
      renamed.insert item.id item) ∅
    slots := { renameSlots r s.slots with
      parkedIndex := if s.slots.parkedMap.isEmpty then s.slots.parkedIndex
        else renameParkedIndex r s.slots.parkedMap s.slots.parkedIndex (touchedArrivals s.slots.parkedMap s.issued)
      instances := renameInstances r (touchedScopes s.issued) s.slots.instances }
    offerSeed := s.offerSeed.map (renameScope r)
    journal := s.journal.map (renameTransition r)
    intents := s.intents.map fun intent => { intent with origin := renameName r intent.origin }
    failure := s.failure.map (renameFailure r), handledError := s.handledError.map (renameFailure r)
    busyCount := (renameState r p c s).busyCount, owners := (renameState r p c s).owners
    attached := (renameState r p c s).attached, elements := (renameState r p c s).elements
    reachIn := (renameState r p c s).reachIn, calledIn := (renameState r p c s).calledIn
    idled := (renameState r p c s).idled, refs := (renameState r p c s).refs } := by
  unfold renameState; split <;> rfl

@[simp] theorem renameState_scopeOrdinals (r p : Issue → Issue) (c : Continuation → Continuation) (s : State) :
    (renameState r p c s).scopeOrdinals = s.scopeOrdinals := by
  unfold renameState; split <;> rfl

@[simp] theorem renameState_occurrenceOrdinals (r p : Issue → Issue) (c : Continuation → Continuation) (s : State) :
    (renameState r p c s).occurrenceOrdinals = s.occurrenceOrdinals := by
  unfold renameState; split <;> rfl

@[simp] theorem renameState_itemOrdinals (r p : Issue → Issue) (c : Continuation → Continuation) (s : State) :
    (renameState r p c s).itemOrdinals = s.itemOrdinals := by
  unfold renameState; split <;> rfl

@[simp] theorem renameState_activations (r p : Issue → Issue) (c : Continuation → Continuation) (s : State) :
    (renameState r p c s).activations = s.activations := by
  unfold renameState; split <;> rfl

/-- The renaming keeps every field but the identities it renames. -/
theorem renameState_frame (r p : Issue → Issue) (c : Continuation → Continuation) (s : State) : renameState r p c s = { s with
    scopeMap := (renameState r p c s).scopeMap, occurrenceMap := (renameState r p c s).occurrenceMap
    variables := (renameState r p c s).variables, openItems := (renameState r p c s).openItems
    interrupted := (renameState r p c s).interrupted, endRaised := (renameState r p c s).endRaised
    slots := (renameState r p c s).slots, offerSeed := (renameState r p c s).offerSeed, journal := (renameState r p c s).journal
    intents := (renameState r p c s).intents, failure := (renameState r p c s).failure
    handledError := (renameState r p c s).handledError
    busyCount := (renameState r p c s).busyCount, owners := (renameState r p c s).owners
    attached := (renameState r p c s).attached, elements := (renameState r p c s).elements
    reachIn := (renameState r p c s).reachIn, calledIn := (renameState r p c s).calledIn
    idled := (renameState r p c s).idled, refs := (renameState r p c s).refs } := by
  unfold renameState; split <;> rfl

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

/-- A key renames to one entered for the same element, which a job's place reads (`Laws.State.jobPlace`). -/
theorem renameScope_entered (r : Issue → Issue) (scope : ScopeOccurrenceId) :
    (renameScope r scope).segments.head?.map (·.element) = scope.segments.head?.map (·.element) := by
  have walked : ∀ (segments : List ScopeSegment) (h : scope.segments = segments),
      (renameWalk r segments scope h).segments.head?.map (·.element) = scope.segments.head?.map (·.element) := by
    intro segments h
    cases segments with
    | nil => simp only [renameWalk]
    | cons segment rest =>
      unfold renameWalk
      split
      · rfl
      · rw [h]; rfl
  exact walked _ rfl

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

/-- The renaming that fixes every issue fixes the slots but for the closure's Multi-Instance marks, which it empties,
and the compensation, which it moves through the slot's primitives (`renameSlots_runMap`). -/
theorem renameSlots_id (slots : FeatureSlots) : renameSlots r slots =
    { slots with touchedBodies := ∅, compensation := (renameSlots r slots).compensation } := by
  have ids : renameId r = id := funext (renameId_id same)
  have iteration : renameIteration r = id := funext fun iteration => by
    cases iteration <;> simp [renameIteration, renameScope_id same]
  have mapId : ∀ m : TreeMap Nat Iteration compare, m.map (fun _ => (id : Iteration → Iteration)) = m :=
    fun _ => Std.ExtTreeMap.map_id
  simp only [renameSlots, ids, id_eq, Keyed.rebuild_self, renameScope_id same, iteration, mapId, activeRenamed_id,
      FeatureSlots.mk.injEq, true_and]
  exact ⟨Keyed.rebuild_self _, Keyed.rebuild_self _, by simp⟩

/-- The renaming that fixes every issue fixes keyed records, whatever it does to each record. -/
theorem renameRecords_id {α : Type} (records : Records α) : renameRecords r id records = records := by
  unfold renameRecords
  simp only [same, id_eq]
  exact Keyed.rebuild_self _

/-- The renaming that fixes every issue fixes every compensation record. -/
theorem renameCompensable_id : renameCompensable r = id := funext fun record => by
  have keys : renameKey r = id := funext fun key => by simp only [renameKey, rename_id same, same, id_eq]
  have child : renameChild r = id := funext fun child => by
    have ids : r = id := funext same
    subst ids
    cases child
    simp [renameChild, keys]
  simp only [renameCompensable, renameScope_id same, keys, child, same, id_eq, renameRecords_id same]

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

theorem renameRecords_eq {α : Type} (r : Issue → Issue) (f : α → α) (records : Records α) :
    renameRecords r f records = records.foldl (fun renamed completion value => renamed.insert (r completion) (f value)) ∅ := by
  unfold renameRecords; rfl

/-- Every renamed record sits under an old completion renamed, its value mapped. -/
theorem renameRecords_of {α : Type} {r : Issue → Issue} {f : α → α} {records : Records α} {k : Issue} {value : α}
    (found : (renameRecords r f records)[k]? = some value) :
    ∃ old kept, records[old]? = some kept ∧ r old = k ∧ f kept = value := by
  unfold renameRecords at found
  exact Keyed.rekey_getElem? found

/-- Every key of renamed records is an old key renamed. -/
theorem renameRecords_mem {α : Type} {r : Issue → Issue} {f : α → α} {records : Records α} {k : Issue}
    (member : k ∈ renameRecords r f records) : ∃ old, old ∈ records ∧ r old = k := by
  obtain ⟨value, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.isSome_getElem?_iff_mem.mpr member)
  obtain ⟨old, kept, was, more⟩ := renameRecords_of found
  obtain ⟨named, -⟩ := more
  exact ⟨old, Std.ExtTreeMap.isSome_getElem?_iff_mem.mp (by rw [was]; rfl), named⟩

/-- Records whose every key and value the renaming fixes stay as they are. -/
theorem renameRecords_fixed {α : Type} {r : Issue → Issue} {f : α → α} {records : Records α}
    (fixes : ∀ k v, records[k]? = some v → r k = k ∧ f v = v) : renameRecords r f records = records := by
  unfold renameRecords
  rw [← Keyed.moveAll_def (fun k v => (r k, f v))]
  exact Keyed.moveAll_self fun k v found => by rw [(fixes k v found).1, (fixes k v found).2]

theorem renameChild_eq (r : Issue → Issue) (child : CompensableChild) :
    renameChild r child =
      { child with occurrence := renameKey r child.occurrence, completion := r child.completion, group := child.group.map r } := by
  unfold renameChild; rfl

theorem renameCompensable_eq (r : Issue → Issue) (record : Compensable) :
    renameCompensable r record =
      { record with
        scope := renameScope r record.scope, occurrence := renameKey r record.occurrence
        completion := r record.completion, children := renameRecords r (renameChild r) record.children } := by
  unfold renameCompensable; rfl

@[simp] theorem renameResume_complete (r : Issue → Issue) (occurrence : OccurrenceId) (leave : Leave) :
    renameResume r (.complete occurrence leave) = .complete (renameId r occurrence) leave := by
  simp only [renameResume]

@[simp] theorem renameResume_occur (r : Issue → Issue) (element : ElementId) (scope : ScopeOccurrenceId) (leave : Leave) :
    renameResume r (.occur element scope leave) = .occur element (renameScope r scope) leave := by
  simp only [renameResume]

/-- A re-raise's recorded catch is renamed with the scope occurrences, so it names the catcher's renamed key. -/
@[simp] theorem renameResume_raise (r : Issue → Issue) (code : String) (message : Option String) (decided : DecidedCatch) :
    renameResume r (.raise code message decided) =
      .raise code message { decided with scope := renameScope r decided.scope } := by
  simp only [renameResume]

/-- A resume renamed to re-raise re-raised the same Error toward the same element, its catcher's scope occurrence
renamed. -/
theorem renameResume_raises {r : Issue → Issue} {resume : Resume} {code : String} {message : Option String}
    {decided : DecidedCatch} :
    renameResume r resume = .raise code message decided ↔
      ∃ old, resume = .raise code message old ∧ old.element = decided.element ∧ renameScope r old.scope = decided.scope := by
  constructor
  · intro same
    cases resume with
    | complete => rw [renameResume_complete] at same; cases same
    | occur => rw [renameResume_occur] at same; cases same
    | raise code' message' old =>
      rw [renameResume_raise] at same
      obtain ⟨rfl, rfl, rfl⟩ := Resume.raise.inj same
      exact ⟨old, rfl, rfl, rfl⟩
  · rintro ⟨old, rfl, element, scope⟩
    rw [renameResume_raise]
    cases decided
    cases element; cases scope; rfl

/-- A resume renamed to complete an occurrence completed one, renamed. -/
theorem renameResume_completes {r : Issue → Issue} {resume : Resume} {occurrence : OccurrenceId} {leave : Leave} :
    renameResume r resume = .complete occurrence leave ↔ ∃ old, resume = .complete old leave ∧ renameId r old = occurrence := by
  constructor
  · intro same
    cases resume with
    | complete old left =>
      rw [renameResume_complete] at same
      obtain ⟨rfl, rfl⟩ := Resume.complete.inj same
      exact ⟨old, rfl, rfl⟩
    | occur => rw [renameResume_occur] at same; cases same
    | raise => rw [renameResume_raise] at same; cases same
  · rintro ⟨old, rfl, rfl⟩
    exact renameResume_complete r old leave

/-- A resume renamed to begin a fresh occurrence began one of the same element, in the scope occurrence renamed. -/
theorem renameResume_occurs {r : Issue → Issue} {resume : Resume} {element : ElementId} {scope : ScopeOccurrenceId} {leave : Leave} :
    renameResume r resume = .occur element scope leave ↔ ∃ old, resume = .occur element old leave ∧ renameScope r old = scope := by
  constructor
  · intro same
    cases resume with
    | complete => rw [renameResume_complete] at same; cases same
    | occur named old left =>
      rw [renameResume_occur] at same
      obtain ⟨rfl, rfl, rfl⟩ := Resume.occur.inj same
      exact ⟨old, rfl, rfl⟩
    | raise => rw [renameResume_raise] at same; cases same
  · rintro ⟨old, rfl, rfl⟩
    exact renameResume_occur r element old leave

/-- A renaming that fixes the occurrence or the scope occurrence a resume names fixes the resume. -/
theorem renameResume_fixed {r : Issue → Issue} {resume : Resume}
    (completes : ∀ occurrence leave, resume = .complete occurrence leave → renameId r occurrence = occurrence)
    (occurs : ∀ element scope leave, resume = .occur element scope leave → renameScope r scope = scope)
    (raises : ∀ code message decided, resume = .raise code message decided → renameScope r decided.scope = decided.scope) :
    renameResume r resume = resume := by
  cases resume with
  | complete occurrence leave => rw [renameResume_complete, completes occurrence leave rfl]
  | occur element scope leave => rw [renameResume_occur, occurs element scope leave rfl]
  | raise code message decided => rw [renameResume_raise, raises code message decided rfl]

@[simp] theorem renameRunEnd_resume (r : Issue → Issue) (waiting : Option Resume) :
    renameRunEnd r (.resume waiting) = .resume (waiting.map (renameResume r)) := by
  simp only [renameRunEnd]

@[simp] theorem renameRunEnd_group (r : Issue → Issue) : renameRunEnd r .group = .group := by simp only [renameRunEnd]

/-- A renamed run's end holds the resume its old one holds, renamed. -/
@[simp] theorem resume?_renameRunEnd (r : Issue → Issue) (onEnd : RunEnd) :
    (renameRunEnd r onEnd).resume? = onEnd.resume?.map (renameResume r) := by
  cases onEnd <;> simp only [renameRunEnd_resume, renameRunEnd_group, RunEnd.resume?, Option.map_none]

@[simp] theorem renameIteration_active (r : Issue → Issue) (scope : ScopeOccurrenceId) :
    renameIteration r (.active scope) = .active (renameScope r scope) := by
  simp only [renameIteration]

@[simp] theorem renameIteration_waiting (r : Issue → Issue) : renameIteration r .waiting = .waiting := by
  simp only [renameIteration]

@[simp] theorem renameIteration_completed (r : Issue → Issue) (output : Option Value) :
    renameIteration r (.completed output) = .completed output := by
  simp only [renameIteration]

@[simp] theorem renameIteration_terminated (r : Issue → Issue) : renameIteration r .terminated = .terminated := by
  simp only [renameIteration]

/-- A renaming leaves the slot of an instance that ended as it is. -/
theorem renameIteration_ended (r : Issue → Issue) (how : InstanceEnd) : renameIteration r how.slot = how.slot := by
  cases how
  · exact renameIteration_completed r _
  · exact renameIteration_terminated r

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
        { fact with parent := fact.parent.map (renameKey r), occurrence := renameKey r fact.occurrence }
      ended := transition.ended.map fun (key, terminal) => (renameKey r key, terminal)
      ready := transition.ready.map (renameKey r)
      activated := transition.activated.map (renameKey r)
      instances := transition.instances.map fun fact =>
        { fact with processInstanceId := fact.processInstanceId.rename r, caller := fact.caller.map (renameKey r) }
      writes := transition.writes.map (·.map (renameKey r) (renameScope r) (·.rename r))
      dropped := transition.dropped.map (·.map (renameKey r))
      opened := transition.opened.map (·.map (renameKey r))
      decisions := transition.decisions.map (·.map (renameKey r)) } := by
  unfold renameTransition; rfl

theorem renameSlots_eq (r : Issue → Issue) (slots : FeatureSlots) : renameSlots r slots =
    { parkedMap := slots.parkedMap.foldl (fun renamed occurrence flow => renamed.insert (renameId r occurrence) flow) ∅
      parkedIndex := slots.parkedIndex
      parkedBy := slots.parkedBy
      heldMap := slots.heldMap.foldl (fun renamed occurrence entry =>
      renamed.insert (renameId r occurrence) { entry with scope := renameScope r entry.scope }) ∅
      multiInstanceMap := slots.multiInstanceMap.foldl (fun renamed occurrence record => renamed.insert (renameId r occurrence)
        { record with scope := renameScope r record.scope, iterations := record.iterations.map fun _ => renameIteration r
                      active := record.active.foldl (fun renamed scope items => activeMerge renamed (renameScope r scope) items) ∅ }) ∅
      compensation := { slots.compensation.moveRuns (touchedRunsOf slots.compensation)
          ((touchedRunsOf slots.compensation).map (renameRun r)) with
        retained := renameRetained r slots.compensation
        retainedIn := retainedReindex slots.compensation.retainedIn slots.compensation.retained (renameRetained r slots.compensation)
          ((touchedRetainedOf slots.compensation).map (·.1) ++ (touchedRetainedOf slots.compensation).map (r ·.1))
        touchedRuns := ∅, touchedRetained := ∅ }
      instances := slots.instances
      touchedBodies := ∅ } := by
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
  obtain ⟨w, found, same⟩ := Option.map_eq_some_iff.mp member
  obtain ⟨k, v, found, renamed⟩ := Keyed.rekey_getElem? found
  refine ⟨{ occurrence := k, scope := v.scope }, mem_heldList.mpr (by rw [found]; rfl), ?_⟩
  obtain ⟨occurrence, scope⟩ := entry
  obtain ⟨named, rfl⟩ := renamed
  simp only at named same
  simp only [renamedHeld, Held.mk.injEq]
  exact ⟨named.symm, same.symm⟩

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

/-- A slot that runs nowhere names no scope occurrence, so a renaming leaves it as it is. -/
theorem renameIteration_idle {r : Issue → Issue} {iteration : Iteration} (idle : iteration.runningIn? = none) :
    renameIteration r iteration = iteration := by
  cases iteration <;> simp_all [runningIn?_active]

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
  refine ⟨v.asRun k, mem_multiInstanceList.mpr (by simpa only [run_occurrence, record_run] using found), ?_⟩
  rw [← run_record run, ← renamed.1, ← renamed.2]
  simp only [run_eq]

/-- A compensation run renamed by a commit. -/
abbrev renamedRun (r : Issue → Issue) (run : CompensationRun) : CompensationRun :=
  { run with scope := renameScope r run.scope, trigger := renameName r run.trigger, pending := renameRecords r (renameCompensable r) run.pending
             running := run.running.foldl (fun renamed context record =>
               renamed.insert (renameScope r context) (renameCompensable r record)) ∅
             leave := run.leave.map (renameId r), onEnd := renameRunEnd r run.onEnd
             joins := renameRecords r id run.joins, readied := renameRecords r id run.readied }

/-- A renamed run holds its old resume renamed. -/
theorem renamedRun_resume (r : Issue → Issue) (run : CompensationRun) :
    (renamedRun r run).resume = run.resume.map (renameResume r) := resume?_renameRunEnd r run.onEnd

/-- A renamed run's handler context is an old one renamed, holding the old record renamed. -/
theorem renamedRun_running {r : Issue → Issue} {run : CompensationRun} {context : ScopeOccurrenceId} {record : Compensable}
    (held : (renamedRun r run).running[context]? = some record) :
    ∃ old kept, run.running[old]? = some kept ∧ renameScope r old = context ∧ renameCompensable r kept = record :=
  Keyed.rekey_getElem? held

theorem renamedRun_running_keys {r : Issue → Issue} {run : CompensationRun} {context : ScopeOccurrenceId}
    (active : context ∈ (renamedRun r run).running.keys) : ∃ old ∈ run.running.keys, renameScope r old = context := by
  obtain ⟨record, held⟩ := Option.isSome_iff_exists.mp
    (Std.ExtTreeMap.contains_eq_isSome_getElem?.symm.trans (Std.ExtTreeMap.mem_keys.mp active))
  obtain ⟨old, kept, found, more⟩ := renamedRun_running held
  obtain ⟨named, _⟩ := more
  exact ⟨old, Std.ExtTreeMap.mem_keys.mpr (Std.ExtTreeMap.contains_eq_isSome_getElem?.trans (by rw [found]; rfl)), named⟩

/-- A renamed run's pending record is an old one renamed, under its renamed completion. -/
theorem renamedRun_pending {r : Issue → Issue} {run : CompensationRun} {k : Issue} {record : Compensable}
    (held : (renamedRun r run).pending[k]? = some record) :
    ∃ old kept, run.pending[old]? = some kept ∧ r old = k ∧ renameCompensable r kept = record := by
  exact renameRecords_of held

theorem renameRun_eq (r : Issue → Issue) : renameRun r = renamedRun r := by
  funext run; unfold renameRun; rfl

/-- The renaming that fixes every issue fixes every compensation run. -/
theorem renamedRun_id {r : Issue → Issue} (same : ∀ issue, r issue = issue) (run : CompensationRun) :
    renamedRun r run = run := by
  have ids : renameId r = id := funext (renameId_id same)
  have names : renameName r = id := funext fun name => by rw [renameName_eq, rename_id same, same]; rfl
  have resumes : renameResume r = id := funext fun resume => by
    cases resume <;> simp only [renameResume_complete, renameResume_occur, renameResume_raise, renameId_id same,
      renameScope_id same, id_eq]
  have ends : renameRunEnd r = id := funext fun onEnd => by
    cases onEnd <;> simp only [renameRunEnd_resume, renameRunEnd_group, resumes, Option.map_id_fun, id_eq]
  simp only [renamedRun, renameScope_id same, names, ids, ends, renameCompensable_id same, id_eq, Option.map_id_fun,
    renameRecords_id same, Keyed.rebuild_self]

/-- A compensation run's key and record moved by `r`, as the commit moves the run (`renamedRun`). -/
abbrev runMove (r : Issue → Issue) (key : RunKey) (record : RunRecord) : RunKey × RunRecord :=
  ({ scope := renameScope r key.scope, trigger := renameName r key.trigger },
    { record with pending := renameRecords r (renameCompensable r) record.pending
                  running := record.running.foldl (fun renamed context record =>
                    renamed.insert (renameScope r context) (renameCompensable r record)) ∅
                  leave := record.leave.map (renameId r), onEnd := renameRunEnd r record.onEnd
                  joins := renameRecords r id record.joins, readied := renameRecords r id record.readied })

theorem runMove_toRun (r : Issue → Issue) (key : RunKey) (record : RunRecord) :
    runMove r key record = ((renamedRun r (record.toRun key)).key, (renamedRun r (record.toRun key)).toRecord) := by
  simp only [runMove, renamedRun, key_mk, toRecord_mk, toRun_eq]

/-- Removing runs reads the run map alone. -/
theorem removeRuns_runMap : ∀ (runs : List CompensationRun) (compensation : Compensations),
    (runs.foldl (fun kept run => kept.removeRun run.key) compensation).runMap =
      runs.foldl (fun kept run => kept.erase run.key) compensation.runMap
  | [], _ => rfl
  | _ :: runs, _ => by rw [List.foldl_cons, List.foldl_cons, removeRuns_runMap runs _, removeRun_runMap]

/-- Putting runs reads the run map alone. -/
theorem putRuns_runMap : ∀ (runs : List CompensationRun) (compensation : Compensations),
    (runs.foldl Compensations.putRun compensation).runMap = runs.foldl (fun kept run => kept.put run) compensation.runMap
  | [], _ => rfl
  | run :: runs, compensation => by
    rw [List.foldl_cons, putRuns_runMap runs, putRun_runMap, List.foldl_cons]

/-- **The runs a commit moves are its found entries moved** (`moveFound`). -/
theorem moveRuns_runMap (r : Issue → Issue) (found : List (RunKey × RunRecord)) (compensation : Compensations) :
    (compensation.moveRuns (found.map fun (key, record) => record.toRun key)
      ((found.map fun (key, record) => record.toRun key).map (renamedRun r))).runMap =
      moveFound found (found.map fun e => runMove r e.1 e.2) compensation.runMap := by
  have erased : ∀ (m : RunMap) (e : RunKey × RunRecord), m.erase (e.2.toRun e.1).key = m.erase e.1 := fun _ _ => by
    rw [key_toRun]
  have put : ∀ (m : RunMap) (e : RunKey × RunRecord), m.put (renamedRun r (e.2.toRun e.1)) =
      m.insert (runMove r e.1 e.2).1 (runMove r e.1 e.2).2 := fun _ _ => by
    rw [RunMap.put_eq, key_mk, toRecord_mk, toRun_eq]
  simp only [Laws.State.moveRuns_def]
  rw [Keyed.moveFound_def]
  rw [putRuns_runMap, removeRuns_runMap]
  simp only [List.foldl_map, List.map_map, Function.comp_def, put, erased]

/-- What every run primitive keeps, moving runs keeps. -/
theorem moveRuns_keeps (P : Compensations → Prop) (put : ∀ c run, P c → P (c.putRun run))
    (remove : ∀ c key, P c → P (c.removeRun key)) (found moved : List CompensationRun) {compensation : Compensations}
    (holds : P compensation) : P (compensation.moveRuns found moved) := by
  simp only [Laws.State.moveRuns_def]
  have removed : ∀ (runs : List CompensationRun) c, P c → P (runs.foldl (fun kept run => kept.removeRun run.key) c) :=
    fun runs => by
      induction runs with
      | nil => exact fun _ => id
      | cons _ _ step => exact fun c held => step _ (remove c _ held)
  have put' : ∀ (runs : List CompensationRun) c, P c → P (runs.foldl Compensations.putRun c) := fun runs => by
    induction runs with
    | nil => exact fun _ => id
    | cons _ _ step => exact fun c held => step _ (put c _ held)
  exact put' _ _ (removed _ _ holds)

/-- The closure's marks cover the run map for `r`: `r` fixes every run it did not mark and keeps the runs' keys apart. -/
abbrev RunsCover (r : Issue → Issue) (compensation : Compensations) : Prop :=
  Keyed.TouchedCovers (runMove r) compensation.touchedRuns.contains compensation.touchedRuns.keys compensation.runMap

/-- **Moving the marked runs is moving every run** where the marks cover the run map. -/
theorem renameSlots_runMap {r : Issue → Issue} {slots : FeatureSlots} (covers : RunsCover r slots.compensation) :
    (renameSlots r slots).compensation.runMap = moveAll (runMove r) slots.compensation.runMap := by
  show (slots.compensation.moveRuns (touchedRunsOf slots.compensation)
    ((touchedRunsOf slots.compensation).map (renameRun r))).runMap = _
  unfold touchedRunsOf
  rw [renameRun_eq, moveRuns_runMap]
  exact (covers.movedAt (bound := slots.compensation.touchedRuns.size)).moveFound_eq rfl

/-- What every run primitive keeps, the renamed slots' compensation keeps. -/
theorem renameSlots_keeps (P : Compensations → Prop) (put : ∀ c run, P c → P (c.putRun run))
    (remove : ∀ c key, P c → P (c.removeRun key)) (reads : ∀ c c', c'.runMap = c.runMap → c'.holders = c.holders →
      c'.resumes = c.resumes → c'.triggers = c.triggers → P c → P c') (r : Issue → Issue) {slots : FeatureSlots}
    (holds : P slots.compensation) : P (renameSlots r slots).compensation := by
  rw [renameSlots_eq]
  exact reads (slots.compensation.moveRuns _ _) _ rfl rfl rfl rfl (moveRuns_keeps P put remove _ _ holds)

/-- The commit's renaming keeps the registry compact: it moves the runs through `removeRun` and `putRun` and the
retained records' index by `retainedReindex`. -/
theorem renameSlots_registry {r : Issue → Issue} {slots : FeatureSlots} (at_ : RegistryCompact slots.compensation) :
    RegistryCompact (renameSlots r slots).compensation := by
  have moved := moveRuns_keeps RegistryCompact (fun _ run held => held.putRun run) (fun _ key held => held.removeRun key)
    (touchedRunsOf slots.compensation) ((touchedRunsOf slots.compensation).map (renameRun r)) at_
  rw [renameSlots_eq]
  exact ⟨moved.holders, moved.resumes, moved.triggers, at_.retainedIn.retainedReindex _ _ _⟩

/-- A retained record's completion and record moved by `r`, as the commit moves the records the closure wrote. -/
abbrev retainedMove (r : Issue → Issue) (completion : Issue) (record : Compensable) : Issue × Compensable :=
  (r completion, renameCompensable r record)

/-- **The commit's renaming moves the compensation as it would move every run and record**: the marks cover the run map
(`RunsCover`) and the retained records (`Compensations.touchedRetained`). -/
structure CompensationMoved (r : Issue → Issue) (compensation : Compensations) : Prop where
  covers : RunsCover r compensation
  retained : Keyed.TouchedCovers (retainedMove r) compensation.touchedRetained.contains compensation.touchedRetained.keys
    compensation.retained

/-- **Moving the marked records is moving every record** where the marks cover the retained records. -/
theorem renameSlots_retained {r : Issue → Issue} {slots : FeatureSlots} (moved : CompensationMoved r slots.compensation) :
    (renameSlots r slots).compensation.retained = moveAll (retainedMove r) slots.compensation.retained := by
  rw [renameSlots_eq]
  dsimp only
  unfold renameRetained touchedRetainedOf
  exact (moved.retained.movedAt (bound := slots.compensation.touchedRetained.size)).moveFound_eq rfl

/-- Renaming keeps the retained-record index coherent: the records move only at the keys it names
(`Keyed.moveFound_getElem?_outside`), where it moves the index. -/
theorem renameSlots_retainedIn {r : Issue → Issue} {slots : FeatureSlots} (indexed : RetainedIndexed slots.compensation) :
    RetainedIndexed (renameSlots r slots).compensation := by
  rw [renameSlots_eq]
  refine retainedReindex_indexed indexed fun key outside => ?_
  simp only [List.mem_append, not_or] at outside
  unfold renameRetained
  refine Keyed.moveFound_getElem?_outside _ _ _ outside.1 ?_
  rw [List.map_map]
  exact outside.2

/-- Every compensation run of the renamed slots is one of `slots`, renamed. -/
theorem renameSlots_runs_of {r : Issue → Issue} {slots : FeatureSlots} {run : CompensationRun}
    (covers : RunsCover r slots.compensation) (member : run ∈ (renameSlots r slots).compensation.runs) :
    ∃ old ∈ slots.compensation.runs, renamedRun r old = run := by
  rw [runs_eq, renameSlots_runMap covers, mem_runList] at member
  obtain ⟨k, v, found, renamed⟩ := Keyed.rekey_getElem? (by rw [Keyed.moveAll_def] at member; exact member)
  refine ⟨v.toRun k, mem_runList.mpr (by simpa only [key_toRun, toRecord_toRun] using found), ?_⟩
  rw [← toRun_toRecord run, ← renamed.1, ← renamed.2]
  simp only [toRun_eq]

/-- The renamed runs are `slots`' runs renamed, up to order, when the renaming keeps their keys apart. -/
theorem renameSlots_runs_perm {r : Issue → Issue} {slots : FeatureSlots} (covers : RunsCover r slots.compensation)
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
  · obtain ⟨old, inside, rfl⟩ := renameSlots_runs_of covers member
    exact List.mem_map_of_mem inside
  · obtain ⟨old, inside, rfl⟩ := List.mem_map.mp member
    have found := mem_runList.mp inside
    rw [renameSlots_runMap covers, mem_runList]
    have rekeyed := Keyed.rekey_getElem?_of
      (f := fun key : RunKey => { scope := renameScope r key.scope, trigger := renameName r key.trigger })
      (g := fun record : RunRecord => { record with pending := renameRecords r (renameCompensable r) record.pending
                                                    running := record.running.foldl (fun renamed context record =>
                                                      renamed.insert (renameScope r context) (renameCompensable r record)) ∅
                                                    leave := record.leave.map (renameId r)
                                                    onEnd := renameRunEnd r record.onEnd
                                                    joins := renameRecords r id record.joins
                                                    readied := renameRecords r id record.readied })
      (fun a b a' b' aFound bFound same => ?_) found
    · simpa only [key_mk, toRecord_mk, Keyed.moveAll_def, runMove] using rekeyed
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
    ⟨by simpa only [Laws.State.ofArrival_occurrence] using congrArg ParkedPlace.occurrence same,
      by simpa only [Laws.State.ofArrival_flow] using congrArg ParkedPlace.flow same⟩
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
  cases resume <;> simp [renameResume, Laws.State.suspended?_complete, Laws.State.suspended?_occur,
    Laws.State.suspended?_raise, renameId_eq]

/-! ## The commit's renaming at its touched entries -/

section Touched

open Kernel.Laws.State.Keyed

/-- Entries of the issue table with distinct keys map to distinct keys wherever the map reads the issue back. -/
theorem issued_filterMap_nodup {α : Type} {issued : TreeMap Issue ClaimSlot compare} {f : Issue × ClaimSlot → Option α}
    (reads : ∀ a b x, f a = some x → f b = some x → a.1 = b.1) : (issued.toList.filterMap f).Nodup := by
  show List.Pairwise (· ≠ ·) _
  refine List.Pairwise.filterMap _ (fun a a' apart x inA x' inA' same => apart ?_) Std.ExtTreeMap.distinct_keys_toList
  subst same
  exact Std.LawfulEqCmp.compare_eq_iff_eq.mpr (reads a a' x (Option.mem_def.mp inA) (Option.mem_def.mp inA'))

theorem touchedScopes_nodup (issued : TreeMap Issue ClaimSlot compare) : (touchedScopes issued).Nodup := by
  unfold touchedScopes
  refine issued_filterMap_nodup fun a b x fa fb => ?_
  obtain ⟨issue, slot⟩ := a
  obtain ⟨issue', slot'⟩ := b
  cases issue <;> cases slot <;> simp at fa
  cases issue' <;> cases slot' <;> simp at fb
  subst fa
  have := congrArg (fun x : ScopeOccurrenceId => x.segments.head?.map (·.ordinal)) fb
  simpa using this.symm

theorem freshOccurrences_nodup (issued : TreeMap Issue ClaimSlot compare) : (freshOccurrences issued).Nodup := by
  unfold freshOccurrences
  refine issued_filterMap_nodup fun a b x fa fb => ?_
  obtain ⟨issue, slot⟩ := a
  obtain ⟨issue', slot'⟩ := b
  cases issue <;> cases slot <;> simp at fa
  cases issue' <;> cases slot' <;> simp at fb
  subst fa
  have := congrArg OccurrenceId.ordinal fb
  simpa using this.symm

theorem touchedItems_nodup (issued : TreeMap Issue ClaimSlot compare) : (touchedItems issued).Nodup := by
  unfold touchedItems
  show List.Pairwise (· ≠ ·) _
  rw [List.pairwise_flatMap]
  refine ⟨fun entry _ => ?_, ?_⟩
  · obtain ⟨issue, slot⟩ := entry
    cases issue <;> cases slot <;> simp
  · refine Std.ExtTreeMap.distinct_keys_toList.imp fun {a b} apart => ?_
    obtain ⟨issue, slot⟩ := a
    obtain ⟨issue', slot'⟩ := b
    intro key inA key' inB same
    subst same
    cases issue <;> cases slot <;> simp at inA
    cases issue' <;> cases slot' <;> simp at inB
    apply apart
    apply Std.LawfulEqCmp.compare_eq_iff_eq.mpr
    rcases inA with rfl | rfl <;> rcases inB with h | h <;> simp only [ItemKey.mk.injEq] at h <;> exact h.2.2

/-- A fresh scope occurrence key, its issue tabled under its parent and element, is touched. -/
theorem mem_touchedScopes {issued : TreeMap Issue ClaimSlot compare} {x : ScopeOccurrenceId} {segment : ScopeSegment}
    {rest : List ScopeSegment} (hx : x.segments = segment :: rest) {unit : UnitKey} {index : Nat}
    (fresh : segment.ordinal = .fresh unit index)
    (tabled : issued[Issue.fresh unit index]? = some (.scope { parent := .ofSegments rest, element := segment.element })) :
    x ∈ touchedScopes issued := by
  unfold touchedScopes
  refine List.mem_filterMap.mpr ⟨(_, _), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr tabled, ?_⟩
  simp only [Option.some.injEq]
  apply ScopeOccurrenceId.ext
  rw [hx, ScopeOccurrenceId.child_segments, ScopeOccurrenceId.ofSegments_segments, ← fresh]

/-- A fresh item key, its issue tabled under its occurrence, is touched. -/
theorem mem_touchedItems {issued : TreeMap Issue ClaimSlot compare} {key : ItemKey} {unit : UnitKey} {index : Nat}
    (fresh : key.ordinal = .fresh unit index) (tabled : issued[Issue.fresh unit index]? = some (.item key.occurrence)) :
    key ∈ touchedItems issued := by
  unfold touchedItems
  refine List.mem_flatMap.mpr ⟨(_, _), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr tabled, ?_⟩
  obtain ⟨occurrence, role, ordinal⟩ := key
  simp only at fresh
  subst fresh
  cases role <;> simp

theorem touchedArrivals_nodup (parked : ParkedMap) (issued : TreeMap Issue ClaimSlot compare) :
    (touchedArrivals parked issued).Nodup := by
  unfold touchedArrivals
  split
  · show List.Pairwise (· ≠ ·) _
    refine List.Pairwise.filterMap _ (fun a a' apart x inA x' inA' same => apart ?_) Std.ExtTreeMap.distinct_keys_toList
    subst same
    apply Std.LawfulEqCmp.compare_eq_iff_eq.mpr
    split at inA <;> split at inA' <;> simp_all
  · exact freshOccurrences_nodup issued

/-- A Multi-Instance record renamed whole, as `State.renameSlots` renames every record. -/
abbrev renamedRecord (r : Issue → Issue) (record : MultiInstanceRecord) : MultiInstanceRecord :=
  { record with scope := renameScope r record.scope, iterations := record.iterations.map fun _ => renameIteration r
                active := record.active.foldl (fun renamed scope items => activeMerge renamed (renameScope r scope) items) ∅ }

/-- The Multi-Instance bodies the commit may move, from the closure's marks and issues (`State.touchedBodiesOf`). -/
abbrev bodyKeys (s : State) : List OccurrenceId :=
  s.slots.touchedBodies.keys ++ (freshOccurrences s.issued).filter (!s.slots.touchedBodies.contains ·)

/-- The commit's touched keys cover every family it moves (`State.renameTouched`): each family's move fixes every entry
whose key does not move, the keys list every moving one, and the move keeps the entries' keys apart; the parked arrivals
the commit finds are where it moves them; and every Multi-Instance record renamed at the standing scope occurrences that
move is the record renamed whole. -/
structure RenameCovers (r p : Issue → Issue) (c : Continuation → Continuation) (s : State) : Prop where
  scopes : TouchedCovers (fun _ v => ((renameScopeOccurrence r v).id, renameScopeOccurrence r v)) ScopeOccurrenceId.fresh
    (touchedScopes s.issued) s.scopeMap
  variables : TouchedCovers (fun k v => (renameScope r k, v)) ScopeOccurrenceId.fresh (touchedScopes s.issued) s.variables
  occurrences : TouchedCovers (fun _ v => ((renameOccurrence r p c v).id, renameOccurrence r p c v))
    (fun id => id.ordinal.isFresh) (freshOccurrences s.issued) s.occurrenceMap
  items : TouchedCovers (fun _ v => ((renameOpenItem r v).id, renameOpenItem r v)) (fun key => key.ordinal.isFresh)
    (touchedItems s.issued) s.openItems
  parked : MovedAt (fun k f => (renameId r k, f)) (touchedFoundOf s).parked s.slots.parkedMap
  held : TouchedCovers (fun k v => (renameId r k, { v with scope := renameScope r v.scope })) (fun id => id.ordinal.isFresh)
    (freshOccurrences s.issued) s.slots.heldMap
  bodies : TouchedCovers (fun k v => (renameId r k, renamedRecord r v))
    (fun body => body.ordinal.isFresh || s.slots.touchedBodies.contains body) (bodyKeys s) s.slots.multiInstanceMap
  records : ∀ (k : OccurrenceId) v, s.slots.multiInstanceMap[k]? = some v →
    renameRecordAt r (touchedScopes s.issued) v = renamedRecord r v

/-- The entries the commit finds, moved: each family's by its move. -/
theorem TouchedFound.renameFound_eq (r p : Issue → Issue) (c : Continuation → Continuation) (found : TouchedFound) :
    found.renameFound r p c = { found with
      scopes := found.scopes.map fun e => ((renameScopeOccurrence r e.2).id, renameScopeOccurrence r e.2)
      occurrences := found.occurrences.map fun e => ((renameOccurrence r p c e.2).id, renameOccurrence r p c e.2)
      items := found.items.map fun e => ((renameOpenItem r e.2).id, renameOpenItem r e.2)
      parked := found.parked.map fun e => (renameId r e.1, e.2)
      held := found.held.map fun e => (renameId r e.1, { e.2 with scope := renameScope r e.2.scope }) } := by
  unfold TouchedFound.renameFound; rfl

theorem renameInstances_eq (r : Issue → Issue) (scopes : List ScopeOccurrenceId)
    (instances : TreeMap ScopeOccurrenceId InstanceData compare) :
    renameInstances r scopes instances =
      moveFound (touchedFound ScopeOccurrenceId.fresh scopes.length (fun _ => scopes) instances)
        ((touchedFound ScopeOccurrenceId.fresh scopes.length (fun _ => scopes) instances).map fun e =>
          (renameScope r e.1, e.2)) instances := by
  unfold renameInstances; rfl

theorem renameRecordAt_eq (r : Issue → Issue) (scopes : List ScopeOccurrenceId) (record : MultiInstanceRecord) :
    renameRecordAt r scopes record =
      { record with
        scope := renameScope r record.scope
        iterations := (touchedFound ScopeOccurrenceId.fresh scopes.length (fun _ => scopes) record.active).foldl
          (fun iterations entry => entry.2.foldl (fun iterations item _ => iterations.modify item (renameIteration r))
            iterations) record.iterations
        active := (touchedFound ScopeOccurrenceId.fresh scopes.length (fun _ => scopes) record.active).foldl
          (fun active entry => activeMerge active (renameScope r entry.1) entry.2)
          ((touchedFound ScopeOccurrenceId.fresh scopes.length (fun _ => scopes) record.active).foldl
            (fun active entry => active.erase entry.1) record.active) } := by
  unfold renameRecordAt; rfl

/-- The commit finds the parked arrivals under its touched arrivals, none while nothing is parked. -/
theorem touchedFoundOf_parked (s : State) :
    (touchedFoundOf s).parked = foundEntries (touchedFoundOf s).arrivals s.slots.parkedMap ∧
      (touchedFoundOf s).arrivals = if s.slots.parkedMap.isEmpty then [] else touchedArrivals s.slots.parkedMap s.issued := by
  unfold touchedFoundOf; exact ⟨rfl, rfl⟩

theorem touchedFoundOf_scopes (s : State) : (touchedFoundOf s).scopes =
    touchedFound ScopeOccurrenceId.fresh (issueCounts s.issued).scopes (fun _ => touchedScopes s.issued) s.scopeMap := by
  unfold touchedFoundOf; rfl

theorem touchedFoundOf_occurrences (s : State) : (touchedFoundOf s).occurrences =
    touchedFound (·.ordinal.isFresh) (issueCounts s.issued).occurrences (fun _ => freshOccurrences s.issued)
      s.occurrenceMap := by
  unfold touchedFoundOf; rfl

/-- An empty issue table touches no scope occurrence. -/
theorem touchedScopes_empty {issued : TreeMap Issue ClaimSlot compare} (empty : issued.isEmpty = true) :
    touchedScopes issued = [] := by
  unfold touchedScopes
  rw [Std.ExtTreeMap.isEmpty_iff.mp empty]; simp

/-- Every touched scope occurrence key is fresh: its head is the claim's fresh issue. -/
theorem fresh_of_mem_touchedScopes {issued : TreeMap Issue ClaimSlot compare} {x : ScopeOccurrenceId}
    (member : x ∈ touchedScopes issued) : x.fresh = true := by
  unfold touchedScopes at member
  obtain ⟨⟨issue, slot⟩, -, named⟩ := List.mem_filterMap.mp member
  cases issue with
  | committed n => cases slot <;> simp at named
  | fresh unit index =>
    cases slot with
    | scope slot =>
      simp only [Option.some.injEq] at named
      rw [← named, ← ScopeOccurrenceId.ofSegments_eta (slot.parent.child _ _), ScopeOccurrenceId.child_segments, fresh_cons]
      exact isFresh_fresh unit index
    | _ => simp at named

/-- The entries found, as the indexes count them. -/
theorem TouchedFound.countedEntries_eq (found : TouchedFound) : found.countedEntries =
    { scopes := found.scopes.map (·.2), occurrences := found.occurrences.map (·.2), items := found.items.map (·.2)
      parked := found.parked.map fun e => { occurrence := e.1, flow := e.2 }
      held := found.held.map fun e => { occurrence := e.1, scope := e.2.scope } } := by
  unfold TouchedFound.countedEntries; rfl

theorem TouchedEntries.touchedBusy_eq (entries : TouchedEntries) : entries.touchedBusy =
    entries.items.flatMap OpenItem.busy ++ entries.occurrences.flatMap Occurrence.busy ++
      entries.scopes.filterMap (·.parent) ++ entries.parked.map (·.occurrence.scope) ++ entries.held.map (·.scope) := by
  unfold TouchedEntries.touchedBusy; rfl

theorem TouchedEntries.touchedReach_eq (entries : TouchedEntries) : entries.touchedReach =
    entries.items.flatMap OpenItem.elementReach ++ entries.scopes.flatMap ScopeOccurrence.elementReach ++
      entries.parked.flatMap Parked.reach ++ entries.held.flatMap Held.reach := by
  unfold TouchedEntries.touchedReach; rfl

/-- Where the closure issued less than the state holds, the renaming moves the indexes at the touched entries
(`State.renameIndexes`). -/
theorem renameState_touched (r p : Issue → Issue) (c : Continuation → Continuation) {s : State} (touched : bulkRename s = false) :
    renameState r p c s = renameIndexes r (touchedFoundOf s).countedEntries
      ((touchedFoundOf s).renameFound r p c).countedEntries s (renamedContent r p c s) := by
  unfold renameState; rw [touched]; rfl

/-- The renaming's indexes, each shifted at the entries the commit finds (`State.renameIndexes`). -/
theorem renameState_indexes (r p : Issue → Issue) (c : Continuation → Continuation) {s : State} (touched : bulkRename s = false) :
    (renameState r p c s).busyCount = busyUnmark (busyMark s.busyCount ((touchedFoundOf s).renameFound r p c).countedEntries.touchedBusy)
      (touchedFoundOf s).countedEntries.touchedBusy ∧
    (renameState r p c s).reachIn = reachUnmark (reachMark s.reachIn ((touchedFoundOf s).renameFound r p c).countedEntries.touchedReach)
      (touchedFoundOf s).countedEntries.touchedReach ∧
    (renameState r p c s).calledIn = countUnmark (countMark s.calledIn
      (((touchedFoundOf s).renameFound r p c).countedEntries.scopes.filterMap (·.calledInstance)))
      ((touchedFoundOf s).countedEntries.scopes.filterMap (·.calledInstance)) ∧
    (renameState r p c s).owners = ((touchedFoundOf s).renameFound r p c).countedEntries.scopes.foldl
      (fun index scope => ownersPut index scope.id scope.occurrence)
      ((touchedFoundOf s).countedEntries.scopes.foldl (fun index scope => ownersDrop index scope.id scope.occurrence) s.owners) ∧
    (renameState r p c s).attached = ((touchedFoundOf s).renameFound r p c).countedEntries.items.foldl
      (fun index item => itemsPut index item.id item.attachedTo)
      ((touchedFoundOf s).countedEntries.items.foldl (fun index item => itemsDrop index item.id item.attachedTo) s.attached) ∧
    (renameState r p c s).elements = ((touchedFoundOf s).renameFound r p c).countedEntries.items.foldl
      (fun index item => itemsPut index item.id item.byElement)
      ((touchedFoundOf s).countedEntries.items.foldl (fun index item => itemsDrop index item.id item.byElement) s.elements) ∧
    (renameState r p c s).idled = renameIdled r ((touchedFoundOf s).countedEntries.scopes.map (·.id)) s.idled ∧
    (renameState r p c s).refs = ((touchedFoundOf s).renameFound r p c).countedEntries.occurrences.foldl
      (fun refs occurrence => refs.insert ((renamedContent r p c s).keyOf occurrence) occurrence.id)
      ((touchedFoundOf s).countedEntries.occurrences.foldl (fun refs occurrence => refs.erase (s.keyOf occurrence)) s.refs) := by
  rw [renameState_touched r p c touched]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The renaming's content holds the renamed state's scope occurrences and instance identifier, which its keys read. -/
theorem renamedContent_keys (r p : Issue → Issue) (c : Continuation → Continuation) (s : State) :
    (renameState r p c s).scopeMap = (renamedContent r p c s).scopeMap ∧
      (renameState r p c s).instanceId = (renamedContent r p c s).instanceId := by
  unfold renameState; split <;> exact ⟨rfl, rfl⟩

/-- Where the closure issued at least as much as the state holds, the renaming recounts the busy index from the busy list
of the state it renames into, and rebuilds every other index from its entries (`State.recountIndexes`). -/
theorem renameState_recounted (r p : Issue → Issue) (c : Continuation → Continuation) {s : State} (bulk : bulkRename s = true) :
    ∃ renamed : State, renameState r p c s =
      { renamed with busyCount := busyMark ∅ renamed.busyScopes, owners := ownersOf renamed.scopeMap
                     attached := itemsOf (·.attachedTo) renamed.openItems, elements := itemsOf (·.byElement) renamed.openItems
                     reachIn := reachMark ∅ renamed.reachEntries
                     calledIn := countMark ∅ (renamed.scopes.filterMap (·.calledInstance))
                     idled := idleSeed (busyMark ∅ renamed.busyScopes) ((renamed.scopes.filter (!·.frame)).map (·.id))
                     refs := renamed.refsOf } := by
  refine ⟨renamedContent r p c s, ?_⟩
  show renameState r p c s = recountIndexes (renamedContent r p c s)
  unfold renameState
  dsimp only
  rw [bulk]
  rfl

/-- The renaming's families, each moved whole (`State.moveAll`). -/
theorem renameState_maps (r p : Issue → Issue) (c : Continuation → Continuation) (s : State) :
    (renameState r p c s).scopeMap = moveAll (fun _ v => ((renameScopeOccurrence r v).id, renameScopeOccurrence r v)) s.scopeMap ∧
    (renameState r p c s).occurrenceMap =
      moveAll (fun _ v => ((renameOccurrence r p c v).id, renameOccurrence r p c v)) s.occurrenceMap ∧
    (renameState r p c s).openItems = moveAll (fun _ v => ((renameOpenItem r v).id, renameOpenItem r v)) s.openItems ∧
    (renameState r p c s).slots.parkedMap = moveAll (fun k f => (renameId r k, f)) s.slots.parkedMap ∧
    (renameState r p c s).slots.heldMap = moveAll (fun k v => (renameId r k, { v with scope := renameScope r v.scope })) s.slots.heldMap ∧
    (renameState r p c s).batchTokens = s.batchTokens ∧ (renameState r p c s).queuedTokens = s.queuedTokens := by
  simp only [Keyed.moveAll_def]
  unfold renameState
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem renameIdled_eq (r : Issue → Issue) (scopes : List ScopeOccurrenceId) (idled : IdleReports) :
    renameIdled r scopes idled = match idled[UnitKey.ofRoot .seed]? with
      | none => idled
      | some seeded => idled.insert (.ofRoot .seed)
          ((scopes.filter seeded.contains).foldl (fun kept scope => kept.insert (renameScope r scope) ())
            ((scopes.filter seeded.contains).foldl (fun kept scope => kept.erase scope) seeded)) := by
  unfold renameIdled; rfl

/-- An open item renamed keeps the scope occurrence busy it kept, renamed. -/
theorem renameOpenItem_busy (r : Issue → Issue) (item : OpenItem) :
    OpenItem.busy (renameOpenItem r item) = (OpenItem.busy item).map (renameScope r) := by
  unfold renameOpenItem
  simp only [Laws.State.openItem_busy_def, Laws.State.mapHost_passive,
    Laws.State.openItem_passive_def]
  cases item.site.passive <;> rfl

/-- An occurrence renamed keeps the scope occurrence busy it kept, renamed. -/
theorem renameOccurrence_busy (r p : Issue → Issue) (c : Continuation → Continuation) (occurrence : Occurrence) :
    Occurrence.busy (renameOccurrence r p c occurrence) = (Occurrence.busy occurrence).map (renameScope r) := by
  unfold renameOccurrence; simp only [Laws.State.occurrence_busy_def]
  cases occurrence.begun <;> rfl

theorem renameScopeOccurrence_eq (r : Issue → Issue) (scope : ScopeOccurrence) :
    renameScopeOccurrence r scope = renamedScope r scope := by
  unfold renameScopeOccurrence; rfl

theorem renameOccurrence_eq (r p : Issue → Issue) (c : Continuation → Continuation) (occurrence : Occurrence) :
    renameOccurrence r p c occurrence = renamedOccurrence r p c occurrence := by
  unfold renameOccurrence; rfl

theorem renameOpenItem_eq (r : Issue → Issue) (item : OpenItem) :
    renameOpenItem r item = { item with id := renameItemKey r item.id, position := r item.position
                                        scope := renameScope r item.scope, site := item.site.mapHost (renameId r) } := by
  unfold renameOpenItem; rfl

theorem renameScopeOccurrence_id (r : Issue → Issue) (scope : ScopeOccurrence) :
    (renameScopeOccurrence r scope).id = renameScope r scope.id := by
  unfold renameScopeOccurrence; rfl

theorem renameScopeOccurrence_frame (r : Issue → Issue) (scope : ScopeOccurrence) :
    (renameScopeOccurrence r scope).frame = scope.frame := by
  rw [renameScopeOccurrence_eq]

theorem renameId_scope (r : Issue → Issue) (id : OccurrenceId) : (renameId r id).scope = renameScope r id.scope := by
  unfold renameId; rfl

theorem renameId_element (r : Issue → Issue) (id : OccurrenceId) : (renameId r id).element = id.element := by
  unfold renameId; rfl

/-- The covering keys move each family at the entries the commit finds. -/
theorem RenameCovers.moved {r p : Issue → Issue} {c : Continuation → Continuation} {s : State}
    (covers : RenameCovers r p c s) :
    MovedAt (fun _ v => ((renameScopeOccurrence r v).id, renameScopeOccurrence r v)) (touchedFoundOf s).scopes s.scopeMap ∧
    MovedAt (fun _ v => ((renameOccurrence r p c v).id, renameOccurrence r p c v)) (touchedFoundOf s).occurrences
      s.occurrenceMap ∧
    MovedAt (fun _ v => ((renameOpenItem r v).id, renameOpenItem r v)) (touchedFoundOf s).items s.openItems ∧
    MovedAt (fun k f => (renameId r k, f)) (touchedFoundOf s).parked s.slots.parkedMap ∧
    MovedAt (fun k v => (renameId r k, { v with scope := renameScope r v.scope })) (touchedFoundOf s).held s.slots.heldMap :=
  ⟨covers.scopes.movedAt, covers.occurrences.movedAt, covers.items.movedAt, covers.parked, covers.held.movedAt⟩

/-- The commit's renaming at its touched entries keeps the whole renaming's every field but the families it moves. -/
theorem renameTouched_frame (r p : Issue → Issue) (c : Continuation → Continuation) (s : State) :
    renameTouched r p c s = { renameState r p c s with
      scopeMap := (renameTouched r p c s).scopeMap, occurrenceMap := (renameTouched r p c s).occurrenceMap
      variables := (renameTouched r p c s).variables, openItems := (renameTouched r p c s).openItems
      interrupted := (renameTouched r p c s).interrupted
      slots := (renameTouched r p c s).slots, refs := (renameTouched r p c s).refs } := by
  cases bulk : bulkRename s
  · rw [renameState_touched r p c bulk]; unfold renameTouched; rw [bulk]; rfl
  · unfold renameTouched; rw [bulk]; rfl

/-- **The commit's renaming at its touched entries is the renaming of the whole state** (`State.renameTouched`,
`State.renameState`) wherever the touched keys cover every family it moves. -/
theorem renameTouched_eq {r p : Issue → Issue} {c : Continuation → Continuation} {s : State} (covers : RenameCovers r p c s) :
    renameTouched r p c s = renameState r p c s := by
  cases bulk : bulkRename s
  case true => unfold renameTouched; rw [bulk]; rfl
  have bodies := covers.bodies.congr (move' := fun k v => (renameId r k, renameRecordAt r (touchedScopes s.issued) v))
    fun k v found => by rw [covers.records k v found]
  have records := moveAll_congr (m := s.slots.multiInstanceMap)
    (move := fun k v => (renameId r k, renameRecordAt r (touchedScopes s.issued) v))
    (move' := fun k v => (renameId r k, renamedRecord r v)) fun k v found => by rw [covers.records k v found]
  have scopes : moveFound (touchedFoundOf s).scopes (TouchedFound.renameFound r p c (touchedFoundOf s)).scopes s.scopeMap =
      moveAll (fun _ v => ((renameScopeOccurrence r v).id, renameScopeOccurrence r v)) s.scopeMap :=
    covers.scopes.movedAt.moveFound_eq (by unfold TouchedFound.renameFound; rfl)
  have variables : moveFound
      (touchedFound ScopeOccurrenceId.fresh (touchedFoundOf s).counts.scopes (fun _ => touchedScopes s.issued) s.variables)
      ((touchedFound ScopeOccurrenceId.fresh (touchedFoundOf s).counts.scopes (fun _ => touchedScopes s.issued)
        s.variables).map fun (scope, entries) => (renameScope r scope, entries)) s.variables =
      moveAll (fun k v => (renameScope r k, v)) s.variables :=
    covers.variables.movedAt.moveFound_eq rfl
  have occurrences : moveFound (touchedFoundOf s).occurrences (TouchedFound.renameFound r p c (touchedFoundOf s)).occurrences
      s.occurrenceMap = moveAll (fun _ v => ((renameOccurrence r p c v).id, renameOccurrence r p c v)) s.occurrenceMap :=
    covers.occurrences.movedAt.moveFound_eq (by unfold TouchedFound.renameFound; rfl)
  have items : moveFound (touchedFoundOf s).items (TouchedFound.renameFound r p c (touchedFoundOf s)).items s.openItems =
      moveAll (fun _ v => ((renameOpenItem r v).id, renameOpenItem r v)) s.openItems :=
    covers.items.movedAt.moveFound_eq (by unfold TouchedFound.renameFound; rfl)
  have parked : moveFound (touchedFoundOf s).parked (TouchedFound.renameFound r p c (touchedFoundOf s)).parked
      s.slots.parkedMap = moveAll (fun k f => (renameId r k, f)) s.slots.parkedMap :=
    covers.parked.moveFound_eq (by unfold TouchedFound.renameFound; rfl)
  have held : moveFound (touchedFoundOf s).held (TouchedFound.renameFound r p c (touchedFoundOf s)).held s.slots.heldMap =
      moveAll (fun k v => (renameId r k, { v with scope := renameScope r v.scope })) s.slots.heldMap :=
    covers.held.movedAt.moveFound_eq (by unfold TouchedFound.renameFound; rfl)
  have multi : moveFound (touchedBodiesOf s.issued (touchedFoundOf s).counts.occurrences s.slots)
      ((touchedBodiesOf s.issued (touchedFoundOf s).counts.occurrences s.slots).map fun (body, record) =>
        (renameId r body, renameRecordAt r (touchedScopes s.issued) record)) s.slots.multiInstanceMap =
      moveAll (fun k v => (renameId r k, renamedRecord r v)) s.slots.multiInstanceMap := by
    rw [← records]; exact bodies.movedAt.moveFound_eq rfl
  have arrivals : (if s.slots.parkedMap.isEmpty then s.slots.parkedIndex
      else renameParkedIndex r s.slots.parkedMap s.slots.parkedIndex (touchedFoundOf s).arrivals) =
      if s.slots.parkedMap.isEmpty then s.slots.parkedIndex
      else renameParkedIndex r s.slots.parkedMap s.slots.parkedIndex (touchedArrivals s.slots.parkedMap s.issued) := by
    unfold touchedFoundOf
    split <;> simp_all
  unfold renameTouched renameState renamedContent renameSlotsAt
  simp only [bulk, Bool.false_eq_true, ↓reduceIte]
  rw [scopes, variables, occurrences, items, parked, held, multi, arrivals]
  simp only [Keyed.moveAll_def]
  rfl

end Touched

end Kernel.Laws.State
