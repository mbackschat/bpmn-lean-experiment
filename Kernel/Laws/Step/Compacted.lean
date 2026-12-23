module

public import Kernel.Laws.Step.Compact
public import Kernel.Laws.Step.Activations
public import Kernel.Laws.State.Frames
public import Kernel.Laws.Step.Prune

/-! # Laws of the step function: `WellFormed` across compaction at commit (DC12)

Each clause of `Laws.State.WellFormed` and of `Laws.State.IssuerFresh` across `Step.orderJournal`, which orders the journal and compacts the closure's issues onto the counters of the state it started from, from the clause laws of `Kernel.Laws.Step.Compact`; `Kernel.Proofs.Step` fills `Phases.runOrder` from it. Nothing executable imports this module.

A clause theorem takes the settled state's clauses it reads and the commit's premises: the closure's counters
(`CountersFrom`), its empty batches, which leave the committed state's queue views empty, so the clauses over queued
work hold of nothing, and DC26's key agreement (an occurrence's key leads with the scope occurrence it stands in), which
makes every pair of keys the clauses compare have one whose scope occurrence stands, so the renaming keeps them apart
(`renameId_apart`).
-/

@[expose] public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step Kernel.Laws.State

/-- `entry` is the settled scope occurrence `old` under the commit's renaming `r`. -/
structure ScopeRenamed (r : Issue → Issue) (old entry : ScopeOccurrence) : Prop where
  id : entry.id = renameScope r old.id
  element : entry.element = old.element
  occurrence : entry.occurrence = old.occurrence.map (renameId r)
  calledInstance : entry.calledInstance = old.calledInstance.map (·.rename r)
  frame : entry.frame = old.frame

/-- `occurrence` is the settled occurrence `old` under the commit's renaming `r`. -/
structure OccurrenceRenamed (r : Issue → Issue) (old occurrence : Occurrence) : Prop where
  id : occurrence.id = renameId r old.id
  scope : occurrence.scope = renameScope r old.scope
  element : occurrence.element = old.element
  begun : occurrence.begun = old.begun
  role : occurrence.role = old.role
  activation : occurrence.activation = r old.activation

/-- What a commit keeps of the settled state `s` in `t`: every field it neither renames nor advances. -/
structure CommitKept (s t : State) : Prop where
  status : t.status = s.status
  failure : t.failure.isSome = s.failure.isSome
  instanceId : t.instanceId = s.instanceId
  batchSignals : t.batchSignals = s.batchSignals
  batchTokens : t.batchTokens = s.batchTokens
  draft : t.draft = s.draft
  queuedSignals : t.queuedSignals = s.queuedSignals
  queuedTokens : t.queuedTokens = s.queuedTokens

/-- The ordered state's clauses a commit's clause theorems read (`ordered_facts`). -/
structure OrderedFacts (start u : State) : Prop where
  counted : CountersFrom start u
  issued : IssuedBelow u
  owned : Owned u
  rooted : Rooted u
  quietSignals : allSignals u = []
  quietTokens : allQueuedTokens u = []

section Compacted

variable {schedule : BranchSchedule} {start : State} {log : RunLog} {s t : State}

/-! ## What a commit keeps and renames -/

/-- A commit keeps every field it neither renames nor advances. -/
theorem compact_kept (ran : compactSpec schedule start log s = .ok t) : CommitKept s t := by
  rcases compact_cases ran with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have same := advance_frame (commitRenaming schedule start log s) (assign schedule start log s).2
    (renameState (commitRenaming schedule start log s) (commitPositioning schedule start log s) (commitRekey schedule start log s) s)
  unfold compacted
  rw [same, renameState_eq]
  exact ⟨rfl, Option.isSome_map, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A variable set a commit leaves is one of the settled state's, under its key renamed. -/
theorem compact_variables (ran : compactSpec schedule start log s = .ok t) {y : ScopeOccurrenceId} {entries : Variables}
    (found : t.variables[y]? = some entries) :
    ∃ x, renameScope (commitRenaming schedule start log s) x = y ∧ s.variables[x]? = some entries := by
  rcases compact_cases ran with ⟨empty, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨y, renameScope_id (commitRenaming_empty (schedule := schedule) (start := start) (log := log) empty) y, found⟩
  have frame := advance_frame (commitRenaming schedule start log s) (assign schedule start log s).2
    (renameState (commitRenaming schedule start log s) (commitPositioning schedule start log s) (commitRekey schedule start log s) s)
  unfold compacted at found
  rw [frame, renameState_eq] at found
  exact renameKeys_getElem? found

/-- A variable key a commit leaves is a settled state's key, renamed. -/
theorem compact_variables_mem (ran : compactSpec schedule start log s = .ok t) {y : ScopeOccurrenceId} (member : y ∈ t.variables) :
    ∃ x ∈ s.variables, renameScope (commitRenaming schedule start log s) x = y := by
  obtain ⟨entries, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp member)
  obtain ⟨x, renamed, was⟩ := compact_variables ran found
  exact ⟨x, Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by simp [was]), renamed⟩

/-- A commit leaves the issue table empty. -/
theorem compact_issued (ran : compactSpec schedule start log s = .ok t) : t.issued = ∅ := by
  rcases compact_cases ran with ⟨empty, rfl⟩ | ⟨_, rfl⟩
  · exact Std.ExtTreeMap.isEmpty_iff.mp empty
  · rfl

/-- A commit keeps the queue views. -/
theorem compact_queues (ran : compactSpec schedule start log s = .ok t) :
    allSignals t = allSignals s ∧ allQueuedTokens t = allQueuedTokens s := by
  have kept := compact_kept ran
  simp only [allSignals, allQueuedTokens, kept.batchSignals, kept.batchTokens, kept.queuedSignals, kept.queuedTokens,
    and_self]

/-- A commit keeps the occurrence keys the start facts of the closure record. -/
theorem compact_starts (ran : compactSpec schedule start log s = .ok t) :
    (starts t).map (·.occurrence) = (starts s).map (·.occurrence) := by
  simp only [starts, (compact_frame ran).2.2.1, (compact_kept ran).draft]

/-! ## The settled state's tree and history -/

/-- A standing scope occurrence's parent stands, in a rooted state. -/
theorem rooted_parents (rooted : Rooted s) : ∀ segment rest, ScopeOccurrenceId.ofSegments (segment :: rest) ∈ standingKeys s →
    ScopeOccurrenceId.ofSegments rest ∈ standingKeys s := by
  intro segment rest standing
  obtain ⟨entry, member, named⟩ := List.mem_map.mp standing
  have link : entry.parent = some (.ofSegments rest) := by
    rw [ScopeOccurrence.parent_eq, named, ScopeOccurrenceId.parent?_cons]
  suffices up : ∀ {x outer : ScopeOccurrenceId}, Within s x outer → outer = State.root → x = entry.id →
      ScopeOccurrenceId.ofSegments rest ∈ standingKeys s from up (rooted.2.2 entry member) rfl rfl
  intro x outer within root same
  cases within with
  | refl =>
    have orphan := (rooted.2.1 entry member).mpr (same.symm.trans root)
    rw [link] at orphan
    cases orphan
  | parent child parent _ _ childLink above =>
    have parentIs : parent = .ofSegments rest := by
      rw [ScopeOccurrence.parent_eq, same, named, ScopeOccurrenceId.parent?_cons] at childLink
      exact (Option.some.inj childLink).symm
    cases above with
    | refl => rw [← parentIs, root]; exact rooted.1
    | parent other _ _ otherIn _ _ => rw [← parentIs]; exact List.mem_map_of_mem (f := ScopeOccurrence.id) otherIn

/-- A state whose root stands and whose scope occurrences were issued has an issue history. -/
theorem historic_of (issued : IssuedBelow s) (rooted : Rooted s) : Historic s := by
  obtain ⟨scope, member, -⟩ := List.mem_map.mp rooted.1
  exact (issued.scopes scope member).historic

/-! ## The renaming keeps keys apart -/

/-- **The renaming keeps an issued occurrence key apart from one whose scope occurrence stands**: their scope
occurrence keys rename apart (`rename_inj` needs one to stand), so both stand, and `renameId_inj` applies. -/
theorem renameId_apart {H : ScopeOccurrenceId → Prop} (history : ScopeHistory s H) (counted : CountersFrom start s)
    (parents : ∀ segment rest, ScopeOccurrenceId.ofSegments (segment :: rest) ∈ standingKeys s →
      ScopeOccurrenceId.ofSegments rest ∈ standingKeys s)
    {x y : OccurrenceId} (held : H x.scope) (xi : OrdinalIssued s x) (yi : OrdinalIssued s y)
    (ys : y.scope ∈ standingKeys s)
    (same : renameId (commitRenaming schedule start log s) x = renameId (commitRenaming schedule start log s) y) : x = y := by
  have scopes : x.scope = y.scope := by
    have := rename_inj (schedule := schedule) (start := start) (log := log) history counted parents x.scope.segments y.scope
      (by rw [ScopeOccurrenceId.ofSegments_eta]; exact held) ys
      (by rw [ScopeOccurrenceId.ofSegments_eta]; rw [renameId_eq, renameId_eq] at same
          simpa using congrArg OccurrenceId.scope same)
    rwa [ScopeOccurrenceId.ofSegments_eta] at this
  exact renameId_inj history counted parents xi yi (by rw [scopes]; exact ys) ys same

/-- Two issued occurrence keys, one of a standing occurrence, that a commit renames alike are one: under DC26's key
agreement the standing occurrence's key leads with a standing scope occurrence. -/
theorem renamed_apart (counted : CountersFrom start s) (issued : IssuedBelow s) (owned : Owned s) (rooted : Rooted s)
    (keys : ∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope) {x : OccurrenceId}
    (xi : OccurrenceIssued s x) {occurrence : Occurrence} (member : occurrence ∈ s.occurrences)
    (same : renameId (commitRenaming schedule start log s) x = renameId (commitRenaming schedule start log s) occurrence.id) :
    x = occurrence.id := by
  obtain ⟨⟨H, history, held⟩, ordinal⟩ := xi
  exact renameId_apart history counted (rooted_parents rooted) held ordinal (issued.occurrences occurrence member).2
    (by rw [keys occurrence member]; exact owned.occurrenceScopes occurrence member) same

/-! ## The open items a commit leaves -/

/-- An item renamed by a commit. -/
abbrev renamedItem (r : Issue → Issue) (item : OpenItem) : OpenItem :=
  { item with id := renameItemKey r item.id, position := r item.position, scope := renameScope r item.scope
              site := item.site.mapHost (renameId r) }

/-- A commit keeps where an item stands as a position: renaming moves an attached item's host occurrence, never its
element. -/
theorem renamedItem_positionElement (r : Issue → Issue) (item : OpenItem) :
    (renamedItem r item).positionElement = item.positionElement := by
  simp only [Laws.State.openItem_positionElement_def, Laws.State.mapHost_host?,
    Laws.State.openItem_attachedTo_def]
  cases item.site.host? <;> simp [renameId_element]

/-- A commit keeps an item's position key: it keeps the flow an `after` job stands on and the position element. -/
theorem renamedItem_reachKey (r : Issue → Issue) (item : OpenItem) : (renamedItem r item).reachKey = item.reachKey := by
  simp only [Laws.State.openItem_reachKey_def, Laws.State.openItem_committedFlow_def, renamedItem_positionElement]

/-- An item a commit leaves is an item of the settled state, renamed. -/
theorem compact_item (ran : compactSpec schedule start log s = .ok t) {item : OpenItem} (member : item ∈ itemList t.openItems) :
    ∃ old ∈ itemList s.openItems, item = renamedItem (commitRenaming schedule start log s) old := by
  rcases compact_cases ran with ⟨empty, rfl⟩ | ⟨_, rfl⟩
  · have same := commitRenaming_empty (schedule := schedule) (start := start) (log := log) empty
    refine ⟨item, member, ?_⟩
    simp [renamedItem, renameItemKey_id same, renameScope_id same, same,
      Laws.State.mapHost_fixed (f := renameId _) fun host _ => renameId_id same host]
  change item ∈ itemList (advanceCounters _ _ _).openItems at member
  rw [(advance_raised _ _ _).items, mem_itemList] at member
  obtain ⟨k, held⟩ := member
  rw [renameState_openItems, Std.ExtTreeMap.foldl_eq_foldl_toList] at held
  rcases foldl_from (g := fun (x : ItemKey × OpenItem) => renamedItem (commitRenaming schedule start log s) x.2)
      (fun m x k v found => by
        simp only [Std.ExtTreeMap.getElem?_insert] at found
        split at found
        · exact .inr (Option.some.inj found).symm
        · exact .inl found) _ _ k item held with empty | ⟨x, entry, same⟩
  · simp at empty
  · exact ⟨x.2, mem_itemList.mpr ⟨x.1, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp entry⟩, same⟩

/-- A commit leaves its items keyed by their keys. -/
theorem compact_keyed (ran : compactSpec schedule start log s = .ok t) (keyed : KeyedBy s.openItems) : KeyedBy t.openItems := by
  rcases compact_cases ran with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact keyed
  change KeyedBy (advanceCounters _ _ _).openItems
  rw [(advance_raised _ _ _).items, renameState_openItems, Std.ExtTreeMap.foldl_eq_foldl_toList]
  exact foldl_keeps KeyedBy _ _ _ (fun m x _ held => keyedBy_insert held _) keyedBy_empty

/-! ## The clauses that read no renamed identity -/

/-- **`IssuerFresh` across the commit** (`issuer`): the commit empties the issue table. -/
theorem compact_issuerFresh (ran : compactSpec schedule start log s = .ok t) : IssuerFresh t :=
  ⟨fun _ _ held => by simp [compact_issued ran] at held, fun _ _ held => by simp [compact_issued ran] at held,
    fun _ _ _ held => by simp [compact_issued ran] at held⟩

/-- **Advancing keeps the activation counters keyed and positive.** -/
theorem advance_keyed {start : State} {log : RunLog} {s : State} (r : Issue → Issue) (renamed : State)
    (keyed : ActivationsKeyed renamed)
    (resolves : ∀ slot m, (assign schedule start log s).2[ClaimSlot.activation slot]? = some m →
      (slot.processInstance.rename r).unresolved = false) :
    ActivationsKeyed (advanceCounters r (assign schedule start log s).2 renamed) := by
  refine ActivationsKeyed.iff.mpr (advance_activations
    (P := fun counts => ∀ (slot : ActivationSlot) n, counts[slot]? = some n → 0 < n ∧ slot.processInstance.unresolved = false)
    r (assign schedule start log s).2 renamed (ActivationsKeyed.iff.mp keyed)
    fun counts slot ordinal count member low held => ?_)
  have found := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp member
  have two := assign_activation_next found
  intro other n inside
  rw [Std.ExtTreeMap.getElem?_insert] at inside
  split at inside
  · rename_i same
    cases inside
    rw [← Std.LawfulEqOrd.eq_of_compare same]
    exact ⟨by omega, resolves _ _ found⟩
  · exact held other n inside

/-- **`ActivationsKeyed` across the commit** (`activations`). -/
theorem compact_activations (ran : compactSpec schedule start log s = .ok t) (keyed : ActivationsKeyed s)
    (issued : IssuedBelow s) : ActivationsKeyed t := by
  rcases compact_cases ran with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact keyed
  have k := advance_keyed (schedule := schedule) (start := start) (log := log) (s := s) (commitRenaming schedule start log s)
    (renameState (commitRenaming schedule start log s) (commitPositioning schedule start log s) (commitRekey schedule start log s) s)
    (by rw [renameState_eq]; exact ⟨keyed.1, keyed.2⟩) fun slot m found => by
      obtain ⟨issue, tabled, held, rfl⟩ := assign_activationSlot issued.slots found
      have resolved : (tabled.processInstance.rename (commitRenaming schedule start log s)).unresolved = false :=
        (issued.slots issue tabled held).rename_resolved (fun n => commitRenaming_committed start log s n)
          fun activation claimed tabled => by
            obtain ⟨n, renamed⟩ := renamed_issue (schedule := schedule) (start := start) (log := log) (s := s)
              (issue := activation) fun unit index same => ⟨_, same ▸ tabled⟩
            rw [renamed]; exact isFresh_committed n
      simpa [rename_resolved _ resolved] using resolved
  exact ⟨k.1, k.2⟩

/-- **`FailureRecorded` across the commit** (`failure`). -/
theorem compact_failure (ran : compactSpec schedule start log s = .ok t) (recorded : FailureRecorded s) : FailureRecorded t := by
  rw [FailureRecorded, (compact_kept ran).status, (compact_kept ran).failure]; exact recorded

/-- **`StartedOnce` across the commit** (`startedOnce`). -/
theorem compact_startedOnce (ran : compactSpec schedule start log s = .ok t) (once : StartedOnce s) : StartedOnce t := by
  rw [StartedOnce, compact_starts ran]; exact once

/-- **`StartsCounted` across the commit** (`counted`). -/
theorem compact_startsCounted (ran : compactSpec schedule start log s = .ok t) (none : starts s = []) : StartsCounted t := by
  intro fact started
  have named : fact.occurrence ∈ (starts s).map (·.occurrence) := by
    rw [← compact_starts ran]; exact List.mem_map_of_mem (f := StartedFact.occurrence) started
  rw [none] at named; cases named

/-! ## The clauses over queued work: an empty queue -/

/-- With nothing queued, nothing is: every clause over the queue views holds of nothing. -/
theorem quiet_queued {u : State} (quiet : allSignals u = [] ∧ allQueuedTokens u = []) {request : BeginRequest} :
    ¬ Queued u request := by
  rintro (signal | token)
  · rw [quiet.1] at signal; cases signal
  · rw [quiet.2] at token; cases token

/-- **`QueueSound` across the commit** (`queue`): the committed state queues nothing. -/
theorem quiet_queueSound {u : State} (quiet : allSignals u = []) : QueueSound u where
  ends _ _ queued := by rw [quiet] at queued; cases queued
  completes _ _ _ _ queued := by rw [quiet] at queued; cases queued
  compensates _ _ _ _ _ queued := by rw [quiet] at queued; cases queued
  cancels _ _ queued := by rw [quiet] at queued; cases queued
  fires _ _ queued := by rw [quiet] at queued; cases queued

/-- **`RaisesSound` across the commit** (`raises`). -/
theorem quiet_raisesSound {program : Program} {u : State} (quiet : allSignals u = []) : RaisesSound program u :=
  fun _ _ queued => by rw [quiet] at queued; cases queued

/-- The commit keeps an empty queue. -/
theorem compact_quiet (ran : compactSpec schedule start log s = .ok t) (quiet : allSignals s = [] ∧ allQueuedTokens s = []) :
    allSignals t = [] ∧ allQueuedTokens t = [] := by
  rw [(compact_queues ran).1, (compact_queues ran).2]; exact quiet

/-! ## Ownership across the commit -/

/-- The commit renames no two occurrences of the settled state alike: their keys rename apart (`renamed_apart`) and the
keyed map holds one record per key. -/
theorem occurrences_apart (counted : CountersFrom start s) (issued : IssuedBelow s) (owned : Owned s) (rooted : Rooted s)
    (keys : ∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope) (keyed : OccurrencesKeyed s.occurrenceMap) :
    OccurrencesApart schedule start log s := fun a am _ bm same =>
  keyed.eq_of_id am bm (renamed_apart counted issued owned rooted keys (issued.occurrences a am) bm same)

/-! ## Records across the commit -/

/-- The root's key has no segment, in a rooted state: the root is parentless. -/
theorem rooted_root (rooted : Rooted s) : State.root.segments = [] := by
  obtain ⟨entry, member, named⟩ := List.mem_map.mp rooted.1
  have orphan : entry.id.parent? = none := (rooted.2.1 entry member).mpr named
  rw [named] at orphan
  cases segments : State.root.segments with
  | nil => rfl
  | cons segment rest => rw [ScopeOccurrenceId.parent?_cons_eq segments] at orphan; cases orphan

/-- The root's key renames to itself. -/
theorem renameScope_root (rooted : Rooted s) {r : Issue → Issue} (fixes : Fixes r) :
    renameScope r State.root = State.root := by
  have segments := rooted_root rooted
  rw [renameScope_eq fixes (by rw [segments]; trivial), segments, List.map_nil, ← segments, ScopeOccurrenceId.ofSegments_eta]

/-- A renamed layered key's parent is its parent renamed. -/
theorem renamed_parent {r : Issue → Issue} (fixes : Fixes r) {x : ScopeOccurrenceId} (layered : Layered x.segments) :
    (renameScope r x).parent? = x.parent?.map (renameScope r) := by
  rw [renameScope_eq fixes layered]
  conv => rhs; rw [← ScopeOccurrenceId.ofSegments_eta x]
  cases segments : x.segments with
  | nil => simp
  | cons segment rest =>
    rw [segments] at layered
    simp [renameScope_eq fixes (by rw [ScopeOccurrenceId.ofSegments_segments]; exact layered.tail)]

/-- A history key renamed is the root exactly when it is. -/
theorem renamed_root (rooted : Rooted s) {r : Issue → Issue} (fixes : Fixes r) {x : ScopeOccurrenceId}
    (layered : Layered x.segments) : renameScope r x = State.root ↔ x = State.root := by
  have root := rooted_root rooted
  rw [renameScope_eq fixes layered]
  constructor
  · intro same
    have empty := congrArg ScopeOccurrenceId.segments same
    rw [ScopeOccurrenceId.ofSegments_segments, root, List.map_eq_nil_iff] at empty
    rw [← ScopeOccurrenceId.ofSegments_eta x, empty, ← root, ScopeOccurrenceId.ofSegments_eta]
  · rintro rfl
    rw [root, List.map_nil, ← root, ScopeOccurrenceId.ofSegments_eta]

/-- A scope occurrence a commit leaves is one of the settled state, renamed. -/
theorem compact_scope_of (ran : compactSpec schedule start log s = .ok t) {entry : ScopeOccurrence} (member : entry ∈ t.scopes) :
    ∃ old ∈ s.scopes, ScopeRenamed (commitRenaming schedule start log s) old entry := by
  obtain ⟨old, inside, rfl⟩ := compact_scopeRecord_of ran member
  exact ⟨old, inside, { id := rfl, element := rfl, occurrence := rfl, calledInstance := rfl, frame := rfl }⟩

/-- The key of a scope occurrence of the settled state stands, renamed, after the commit; its record does too when the
renaming keeps standing keys apart (`compact_scopeRecord_mem`). -/
theorem compact_scope_mem (ran : compactSpec schedule start log s = .ok t) {old : ScopeOccurrence} (member : old ∈ s.scopes) :
    ∃ entry ∈ t.scopes, entry.id = renameScope (commitRenaming schedule start log s) old.id := by
  have standing : renameScope (commitRenaming schedule start log s) old.id ∈ standingKeys t :=
    (compact_scopes ran).mpr (List.mem_map_of_mem (List.mem_map_of_mem member))
  obtain ⟨entry, inside, same⟩ := List.mem_map.mp standing
  exact ⟨entry, inside, same⟩

/-- An occurrence a commit leaves is one of the settled state, renamed. -/
theorem compact_occurrence_of (ran : compactSpec schedule start log s = .ok t) {occurrence : Occurrence}
    (member : occurrence ∈ t.occurrences) : ∃ old ∈ s.occurrences, OccurrenceRenamed (commitRenaming schedule start log s) old occurrence := by
  obtain ⟨old, inside, rfl⟩ := compact_occurrenceRecord_of ran member
  exact ⟨old, inside, { id := rfl, scope := rfl, element := rfl, begun := rfl, role := rfl, activation := rfl }⟩

/-- An occurrence of the settled state stands, renamed, after a commit that renames no two of them alike
(`occurrences_apart`). -/
theorem compact_occurrence_mem (ran : compactSpec schedule start log s = .ok t) (apart : OccurrencesApart schedule start log s)
    {old : Occurrence} (member : old ∈ s.occurrences) :
    ∃ occurrence ∈ t.occurrences, OccurrenceRenamed (commitRenaming schedule start log s) old occurrence :=
  ⟨_, compact_occurrenceRecord_mem ran apart member,
    { id := rfl, scope := rfl, element := rfl, begun := rfl, role := rfl, activation := rfl }⟩

/-- An occurrence a commit leaves is one of the settled state, renamed with its continuation. -/
theorem compact_occurrence_eq (ran : compactSpec schedule start log s = .ok t) {occurrence : Occurrence}
    (member : occurrence ∈ t.occurrences) :
    ∃ old ∈ s.occurrences, occurrence =
      { old with id := renameId (commitRenaming schedule start log s) old.id
                 scope := renameScope (commitRenaming schedule start log s) old.scope
                 activation := commitRenaming schedule start log s old.activation
                 position := commitPositioning schedule start log s old.position
                 continuation := old.continuation.rekey (renameId (commitRenaming schedule start log s))
                   (renameScope (commitRenaming schedule start log s))
                 released := old.released.map fun source =>
                   { source with activation := commitRenaming schedule start log s source.activation } } := by
  obtain ⟨old, inside, rfl⟩ := compact_occurrenceRecord_of ran member
  exact ⟨old, inside, rfl⟩

/-- Every arrival a commit leaves parked is one of the settled state's, renamed. -/
theorem compact_parked_of (ran : compactSpec schedule start log s = .ok t) {waiting : Parked} (member : waiting ∈ t.slots.parked) :
    ∃ old ∈ s.slots.parked, waiting = renamedParked (commitRenaming schedule start log s) old := by
  rw [compact_slots ran] at member
  exact renameSlots_parked_of member

/-- The commit's renaming keeps every parked arrival at its join on its flow's target: it renames the issue, never the
element. -/
theorem compact_parkedTargets {program : Program} (ran : compactSpec schedule start log s = .ok t)
    (targets : ParkedTargets program s.slots.parkedMap) : ParkedTargets program t.slots.parkedMap := fun waiting member => by
  obtain ⟨old, inside, rfl⟩ := compact_parked_of ran member
  obtain ⟨target, join⟩ := targets old inside
  exact ⟨by simpa [renamedParked, renameId_eq] using target, by simpa [renamedParked, renameId_eq] using join⟩

/-- The commit keeps every parked arrival's record arriving by its flow: it renames a record with the arrival, and no
other record onto the arrival's issued key (`renamed_apart`). -/
theorem compact_parkedArrived (ran : compactSpec schedule start log s = .ok t) (counted : CountersFrom start s)
    (issued : IssuedBelow s) (owned : Owned s) (rooted : Rooted s)
    (keys : ∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope) (settled : SlotsSettled s)
    (arrived : ParkedArrived s) : ParkedArrived t := by
  intro waiting member occurrence present named
  obtain ⟨old, inside, rfl⟩ := compact_parked_of ran member
  obtain ⟨original, originalIn, rfl⟩ := compact_occurrence_eq ran present
  have same := renamed_apart counted issued owned rooted keys (settled.parked old inside).1 originalIn
    (by simpa [renamedParked] using named.symm)
  simpa [renamedParked] using arrived old inside original originalIn same.symm

/-- The running bodies a commit leaves: the settled state's, renamed. -/
theorem compact_bodies (ran : compactSpec schedule start log s = .ok t) {run : MultiInstanceRun}
    (member : run ∈ t.slots.multiInstances) :
    ∃ old, old ∈ s.slots.multiInstances ∧ renamedBody (commitRenaming schedule start log s) old = run := by
  rw [compact_slots ran] at member
  exact renameSlots_bodies_of member

/-- The compensation records a commit leaves retained: the settled state's, renamed. -/
theorem compact_retained (ran : compactSpec schedule start log s = .ok t)
    (moved : CompensationMoved (commitRenaming schedule start log s) s.slots.compensation) :
    t.slots.compensation.retained = moveAll (retainedMove (commitRenaming schedule start log s)) s.slots.compensation.retained := by
  rcases compact_compensation ran with ⟨same, rfl⟩ | moves
  · rw [Keyed.moveAll_self fun k record _ => by rw [retainedMove, renameCompensable_id same, same]; rfl]
  · rw [moves, renameSlots_retained moved]

/-- A commit keeps every compensation position tabled, renamed: a committed one stays below the position counter, which
only rises, and a fresh one takes an ordinal below the counter the commit advances past it. -/
theorem compact_positionTabled (ran : compactSpec schedule start log s = .ok t) {k : Issue} (tabled : PositionTabled s k) :
    PositionTabled t (commitRenaming schedule start log s k) := by
  rcases compact_cases ran with ⟨empty, rfl⟩ | ⟨_, rfl⟩
  · rwa [commitRenaming_empty empty]
  have raised := advance_raised (commitRenaming schedule start log s) (assign schedule start log s).2
    (renameState (commitRenaming schedule start log s) (commitPositioning schedule start log s)
      (commitRekey schedule start log s) s)
  have renamedOrder : (renameState (commitRenaming schedule start log s) (commitPositioning schedule start log s)
      (commitRekey schedule start log s) s).nextOrder = s.nextOrder := by rw [renameState_eq]
  cases k with
  | committed n =>
    rw [commitRenaming_committed]
    exact Nat.lt_of_lt_of_le tabled (renamedOrder ▸ raised.nextOrder)
  | fresh unit index =>
    obtain ⟨n, m, found, more⟩ := assign_took (schedule := schedule) (start := start) (log := log)
      (show s.issued[Issue.fresh unit index]? = some .position from tabled) (fun _ held => nomatch held)
    obtain ⟨next, -, below⟩ := more
    have renamed : commitRenaming schedule start log s (.fresh unit index) = .committed n := by
      simp [commitRenaming, renameBy_fresh, found]
    rw [renamed]
    exact Nat.lt_of_lt_of_le below (advance_position next)

/-- Every record a commit leaves retained is a settled one renamed. -/
theorem compact_retained_of (ran : compactSpec schedule start log s = .ok t)
    (moved : CompensationMoved (commitRenaming schedule start log s) s.slots.compensation) {k : Issue} {record : Compensable}
    (found : t.slots.compensation.retained[k]? = some record) :
    ∃ (old : Issue) (kept : Compensable), s.slots.compensation.retained[old]? = some kept ∧
      commitRenaming schedule start log s old = k ∧ renameCompensable (commitRenaming schedule start log s) kept = record := by
  rw [compact_retained ran moved] at found
  obtain ⟨⟨old, kept⟩, was, named⟩ := Keyed.moveAll_getElem?_of found
  simp only [retainedMove, Prod.mk.injEq] at named
  exact ⟨old, kept, was, named.1, named.2⟩

/-- Every compensation run a commit leaves is one of the settled state's, renamed. -/
theorem compact_runs_of (ran : compactSpec schedule start log s = .ok t)
    (moved : CompensationMoved (commitRenaming schedule start log s) s.slots.compensation) {run : CompensationRun}
    (member : run ∈ t.slots.compensation.runs) :
    ∃ old ∈ s.slots.compensation.runs, renamedRun (commitRenaming schedule start log s) old = run := by
  rcases compact_compensation ran with ⟨same, rfl⟩ | moves
  · exact ⟨run, member, renamedRun_id same run⟩
  · rw [moves] at member
    exact renameSlots_runs_of moved.covers member

/-- The compensation runs a commit leaves are the settled state's renamed, up to order, when the renaming keeps their
keys apart. -/
theorem compact_runs_perm (ran : compactSpec schedule start log s = .ok t)
    (moved : CompensationMoved (commitRenaming schedule start log s) s.slots.compensation)
    (apart : ∀ a ∈ s.slots.compensation.runs, ∀ b ∈ s.slots.compensation.runs,
      renameScope (commitRenaming schedule start log s) a.scope = renameScope (commitRenaming schedule start log s) b.scope →
        renameName (commitRenaming schedule start log s) a.trigger = renameName (commitRenaming schedule start log s) b.trigger →
        a.scope = b.scope ∧ a.trigger = b.trigger) :
    t.slots.compensation.runs.Perm (s.slots.compensation.runs.map (renamedRun (commitRenaming schedule start log s))) := by
  rcases compact_compensation ran with ⟨same, rfl⟩ | moves
  · rw [funext (renamedRun_id same), List.map_id']
  · rw [moves]
    exact renameSlots_runs_perm moved.covers apart

/-- A scope occurrence key issued before the commit is issued after it, renamed. -/
theorem compact_scopeIssued (ran : compactSpec schedule start log s = .ok t) (counted : CountersFrom start s) (rooted : Rooted s)
    {x : ScopeOccurrenceId} (issued : ScopeIssued s x) : ScopeIssued t (renameScope (commitRenaming schedule start log s) x) := by
  obtain ⟨H, history, held⟩ := issued
  exact ⟨_, compact_history ran counted history (rooted_parents rooted), x, held, rfl⟩

/-- A scope occurrence key issued before the commit and a standing one that rename alike are one. -/
theorem renameScope_apart (counted : CountersFrom start s) (rooted : Rooted s) {x y : ScopeOccurrenceId}
    (issued : ScopeIssued s x) (standing : y ∈ standingKeys s)
    (same : renameScope (commitRenaming schedule start log s) x = renameScope (commitRenaming schedule start log s) y) : x = y := by
  obtain ⟨H, history, held⟩ := issued
  have := rename_inj (schedule := schedule) (start := start) (log := log) history counted (rooted_parents rooted) x.segments y
    (by rw [ScopeOccurrenceId.ofSegments_eta]; exact held) standing (by rw [ScopeOccurrenceId.ofSegments_eta]; exact same)
  rwa [ScopeOccurrenceId.ofSegments_eta] at this

/-- Two scope occurrence keys issued before the commit, each a child of one standing key, that rename alike are one,
whether or not either stands: the parent keeps its counters (`rename_sibling`). -/
theorem renameScope_siblings (counted : CountersFrom start s) {x y parent : ScopeOccurrenceId}
    (xIssued : ScopeIssued s x) (yIssued : ScopeIssued s y) {c c' : ScopeSegment}
    (xChild : x.segments = c :: parent.segments) (yChild : y.segments = c' :: parent.segments)
    (standing : parent ∈ standingKeys s)
    (same : renameScope (commitRenaming schedule start log s) x = renameScope (commitRenaming schedule start log s) y) : x = y := by
  obtain ⟨Hx, xHistory, xHeld⟩ := xIssued
  obtain ⟨Hy, yHistory, yHeld⟩ := yIssued
  have history : ScopeHistory s (fun z => Hx z ∨ Hy z) :=
    { standing := fun scope inside => .inl (xHistory.standing scope inside)
      closed := fun segment rest held => held.imp (xHistory.closed segment rest) (yHistory.closed segment rest)
      below := fun segment rest n held committed stands => held.elim (xHistory.below segment rest n · committed stands)
        (yHistory.below segment rest n · committed stands)
      tabled := fun segment rest unit index held fresh => held.elim (xHistory.tabled segment rest unit index · fresh)
        (yHistory.tabled segment rest unit index · fresh)
      layered := fun z held => held.elim (xHistory.layered z) (yHistory.layered z) }
  have xs : (fun z => Hx z ∨ Hy z) (.ofSegments (c :: parent.segments)) := by
    rw [← xChild, ScopeOccurrenceId.ofSegments_eta]; exact .inl xHeld
  have ys : (fun z => Hx z ∨ Hy z) (.ofSegments (c' :: parent.segments)) := by
    rw [← yChild, ScopeOccurrenceId.ofSegments_eta]; exact .inr yHeld
  rw [renameScope_eq (renameBy_fixes _) (xHistory.layered x xHeld), renameScope_eq (renameBy_fixes _) (yHistory.layered y yHeld),
    xChild, yChild, ScopeOccurrenceId.ofSegments_inj, List.map_cons, List.map_cons, List.cons.injEq] at same
  have elements : c'.element = c.element := by have := congrArg ScopeSegment.element same.1; simpa [renameSegment] using this.symm
  have ordinals : commitRenaming schedule start log s c'.ordinal = commitRenaming schedule start log s c.ordinal := by
    have := congrArg ScopeSegment.ordinal same.1; simpa [renameSegment] using this.symm
  have parentStands : ScopeOccurrenceId.ofSegments parent.segments ∈ standingKeys s := by
    rw [ScopeOccurrenceId.ofSegments_eta]; exact standing
  have heads := rename_sibling history counted xs ys parentStands elements ordinals
  rw [← ScopeOccurrenceId.ofSegments_eta x, ← ScopeOccurrenceId.ofSegments_eta y, xChild, yChild, heads]

/-- The commit renames no two standing keys alike. -/
theorem standing_apart (counted : CountersFrom start s) (rooted : Rooted s) (issued : IssuedBelow s) :
    ∀ x ∈ standingKeys s, ∀ y ∈ standingKeys s,
      renameScope (commitRenaming schedule start log s) x = renameScope (commitRenaming schedule start log s) y → x = y :=
  fun x standing _ other same => by
    obtain ⟨scope, inside, rfl⟩ := List.mem_map.mp standing
    exact renameScope_apart counted rooted (issued.scopes scope inside) other same

/-- An issued scope occurrence key is layered. -/
theorem ScopeIssued.layered {x : ScopeOccurrenceId} (issued : ScopeIssued s x) : Layered x.segments :=
  let ⟨_, history, held⟩ := issued
  history.layered x held

/-- The key of an item's occurrence was issued. -/
theorem item_issued (issued : IssuedBelow s) (owned : Owned s) {item : OpenItem} (member : item ∈ itemList s.openItems) :
    OccurrenceIssued s item.id.occurrence := by
  obtain ⟨occurrence, present, same, -⟩ := owned.itemOccurrences item member
  exact same ▸ issued.occurrences occurrence present

theorem renamedItem_occurrence (r : Issue → Issue) (item : OpenItem) :
    (renamedItem r item).id.occurrence = renameId r item.id.occurrence := by
  simp [renameItemKey_eq]

/-- What no standing occurrence of the settled state with an issued key has begun, none after the commit has. -/
theorem renamed_unbegun (ran : compactSpec schedule start log s = .ok t) (counted : CountersFrom start s) (issued : IssuedBelow s)
    (owned : Owned s) (rooted : Rooted s) (keys : ∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope)
    {x : OccurrenceId} (xi : OccurrenceIssued s x) (unbegun : Unbegun s x) :
    Unbegun t (renameId (commitRenaming schedule start log s) x) := by
  intro occurrence member same
  obtain ⟨old, inside, mapped⟩ := compact_occurrence_of ran member
  have id := mapped.id
  have begun := mapped.begun
  rw [id] at same
  rw [begun]
  exact unbegun old inside (renamed_apart counted issued owned rooted keys xi inside same.symm).symm

/-- What every standing occurrence of the settled state with an issued key has begun, every one after the commit has. -/
theorem renamed_begun (ran : compactSpec schedule start log s = .ok t) (counted : CountersFrom start s) (issued : IssuedBelow s)
    (owned : Owned s) (rooted : Rooted s) (keys : ∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope)
    {x : OccurrenceId} (xi : OccurrenceIssued s x) (begun : ∀ occurrence ∈ s.occurrences, occurrence.id = x → occurrence.begun = true) :
    ∀ occurrence ∈ t.occurrences, occurrence.id = renameId (commitRenaming schedule start log s) x → occurrence.begun = true := by
  intro occurrence member same
  obtain ⟨old, inside, mapped⟩ := compact_occurrence_of ran member
  have id := mapped.id
  have kept := mapped.begun
  rw [id] at same
  rw [kept]
  exact begun old inside (renamed_apart counted issued owned rooted keys xi inside same.symm).symm

/-- Two items of the settled state whose occurrences' keys rename alike wait for one occurrence. -/
theorem items_apart (counted : CountersFrom start s) (issued : IssuedBelow s) (owned : Owned s) (rooted : Rooted s)
    (keys : ∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope) {a b : OpenItem}
    (am : a ∈ itemList s.openItems) (bm : b ∈ itemList s.openItems)
    (same : renameId (commitRenaming schedule start log s) a.id.occurrence = renameId (commitRenaming schedule start log s) b.id.occurrence) :
    a.id.occurrence = b.id.occurrence := by
  obtain ⟨occurrence, present, id, -⟩ := owned.itemOccurrences b bm
  rw [← id] at same ⊢
  exact renamed_apart counted issued owned rooted keys (item_issued issued owned am) present same

/-! ## The membership clauses across the commit -/

/-- **`Owned` across the commit** (`owned`, seven fields): every reference is renamed with what it refers to. -/
theorem compact_owned (ran : compactSpec schedule start log s = .ok t) (apart : OccurrencesApart schedule start log s) (owned : Owned s)
    (quiet : allQueuedTokens t = []) : Owned t where
  occurrenceScopes occurrence member := by
    obtain ⟨old, inside, mapped⟩ := compact_occurrence_of ran member
    have scope := mapped.scope
    change _ ∈ standingKeys t
    rw [compact_scopes ran, scope]
    exact List.mem_map_of_mem (owned.occurrenceScopes old inside)
  itemScopes item member := by
    obtain ⟨old, inside, rfl⟩ := compact_item ran member
    change _ ∈ standingKeys t
    rw [compact_scopes ran]
    exact List.mem_map_of_mem (owned.itemScopes old inside)
  itemOccurrences item member := by
    obtain ⟨old, inside, rfl⟩ := compact_item ran member
    obtain ⟨occurrence, present, links⟩ := owned.itemOccurrences old inside
    obtain ⟨renamed, kept, mapped⟩ := compact_occurrence_mem ran apart present
    exact ⟨renamed, kept, by rw [mapped.id, links.1, renamedItem_occurrence], by rw [mapped.element, links.2.1],
      by rw [mapped.scope, links.2.2]⟩
  attachments item member host attached := by
    obtain ⟨old, inside, rfl⟩ := compact_item ran member
    obtain ⟨original, was, rfl⟩ := Option.map_eq_some_iff.mp
      (by simpa [renamedItem, Laws.State.openItem_attachedTo_def] using attached)
    obtain ⟨occurrence, present, links⟩ := owned.attachments old inside original
      (by rw [Laws.State.openItem_attachedTo_def]; exact was)
    obtain ⟨renamed, kept, mapped⟩ := compact_occurrence_mem ran apart present
    exact ⟨renamed, kept, by rw [mapped.id, links.1], by rw [mapped.begun, links.2.1], by rw [mapped.scope, links.2.2]⟩
  scopeOwners scope member owner link := by
    obtain ⟨old, inside, mapped⟩ := compact_scope_of ran member
    have occurrence := mapped.occurrence
    rw [occurrence] at link
    obtain ⟨original, was, rfl⟩ := Option.map_eq_some_iff.mp link
    obtain ⟨present, inside', id, begun⟩ := owned.scopeOwners old inside original was
    obtain ⟨renamed, kept, mapped⟩ := compact_occurrence_mem ran apart inside'
    have id' := mapped.id
    have begun' := mapped.begun
    exact ⟨renamed, kept, by rw [id', id], by rw [begun', begun]⟩
  variableScopes scope member := by
    obtain ⟨old, inside, rfl⟩ := compact_variables_mem ran member
    change _ ∈ standingKeys t
    rw [compact_scopes ran]
    exact List.mem_map_of_mem (owned.variableScopes old inside)
  tokenScopes token member := by rw [quiet] at member; cases member
  occurrenceKeys occurrence member := by
    obtain ⟨old, inside, mapped⟩ := compact_occurrence_of ran member
    have id := mapped.id
    have scope := mapped.scope
    rw [id, scope, renameId_eq, owned.occurrenceKeys old inside]
  occurrenceElements occurrence member := by
    obtain ⟨old, inside, mapped⟩ := compact_occurrence_of ran member
    rw [mapped.id, mapped.element, renameId_eq, owned.occurrenceElements old inside]
  parkedScopes waiting member := by
    obtain ⟨old, inside, rfl⟩ := compact_parked_of ran member
    change _ ∈ standingKeys t
    rw [compact_scopes ran, renamedParked, renameId_eq]
    exact List.mem_map_of_mem (owned.parkedScopes old inside)

/-- **`Rooted` across the commit** (`rooted`, three fields): the root keeps its key, and every parent link is renamed. -/
theorem compact_rooted (ran : compactSpec schedule start log s = .ok t) (issued : IssuedBelow s) (rooted : Rooted s) : Rooted t := by
  obtain ⟨H, history⟩ := historic_of issued rooted
  have fixes : Fixes (commitRenaming schedule start log s) := renameBy_fixes _
  have layered : ∀ x ∈ standingKeys s, Layered x.segments := fun x standing =>
    history.layered x (history.standing_key standing)
  refine ⟨?_, fun entry member => ?_, fun entry member => ?_⟩
  · change State.root ∈ standingKeys t
    rw [compact_scopes ran, ← renameScope_root rooted fixes]
    exact List.mem_map_of_mem rooted.1
  · obtain ⟨old, inside, mapped⟩ := compact_scope_of ran member
    have id := mapped.id
    have oldLayered := layered old.id (List.mem_map_of_mem inside)
    change entry.id.parent? = none ↔ _
    rw [id, renamed_parent fixes oldLayered, Option.map_eq_none_iff, renamed_root rooted fixes oldLayered]
    exact rooted.2.1 old inside
  · obtain ⟨old, inside, mapped⟩ := compact_scope_of ran member
    have id := mapped.id
    rw [id]
    suffices up : ∀ {x outer : ScopeOccurrenceId}, Within s x outer → outer = State.root →
        Within t (renameScope (commitRenaming schedule start log s) x) State.root from up (rooted.2.2 old inside) rfl
    intro x outer within root
    induction within with
    | refl scope => subst root; rw [renameScope_root rooted fixes]; exact .refl _
    | parent child parent _ childIn link _ ih =>
      obtain ⟨renamed, renamedIn, renamedId⟩ := compact_scope_mem ran childIn
      have renamedLink : renamed.parent = some (renameScope (commitRenaming schedule start log s) parent) := by
        change renamed.id.parent? = _
        rw [renamedId, renamed_parent fixes (layered child.id (List.mem_map_of_mem childIn)),
          show child.id.parent? = some parent from link]
        rfl
      rw [← renamedId]
      exact .parent renamed _ _ renamedIn renamedLink (ih root)

/-- **`OwnedBelow` across the commit** (`ownedBelow`): a scope occurrence's owner is renamed with it. -/
theorem compact_ownedBelow (ran : compactSpec schedule start log s = .ok t) (counted : CountersFrom start s) (issued : IssuedBelow s)
    (owned : Owned s) (rooted : Rooted s) (keys : ∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope)
    (below : OwnedBelow s) : OwnedBelow t := by
  obtain ⟨H, history⟩ := historic_of issued rooted
  intro scope member occurrence present link
  obtain ⟨old, inside, mapped⟩ := compact_scope_of ran member
  have id := mapped.id
  have owner := mapped.occurrence
  obtain ⟨original, originalIn, mapped⟩ := compact_occurrence_of ran present
  have originalId := mapped.id
  have originalScope := mapped.scope
  rw [owner, originalId] at link
  obtain ⟨a, was, same⟩ := Option.map_eq_some_iff.mp link
  obtain ⟨holder, holderIn, holderId, -⟩ := owned.scopeOwners old inside a was
  have apart := renamed_apart counted issued owned rooted keys (holderId ▸ issued.occurrences holder holderIn) originalIn same
  have parent := below old inside original originalIn (by rw [was, apart])
  change scope.id.parent? = _
  rw [id, renamed_parent (renameBy_fixes _) (history.layered _ (history.standing_key (List.mem_map_of_mem inside))),
    originalScope, show old.id.parent? = some original.scope from parent]
  rfl

/-- **`AttachedReserved` across the commit** (`attachedReserved`). -/
theorem compact_attachedReserved (ran : compactSpec schedule start log s = .ok t) (counted : CountersFrom start s)
    (issued : IssuedBelow s) (owned : Owned s) (rooted : Rooted s)
    (keys : ∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope) (reserved : AttachedReserved s) :
    AttachedReserved t := by
  intro item member attached
  obtain ⟨old, inside, rfl⟩ := compact_item ran member
  rw [renamedItem_occurrence]
  exact renamed_unbegun ran counted issued owned rooted keys (item_issued issued owned inside)
    (reserved old inside (by simpa [renamedItem, Laws.State.openItem_attachedTo_def] using attached))

/-- **`Typed` across the commit** (`typed`). -/
theorem compact_typed {program : Program} (ran : compactSpec schedule start log s = .ok t) (counted : CountersFrom start s)
    (issued : IssuedBelow s) (owned : Owned s) (rooted : Rooted s)
    (keys : ∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope) (quiet : allSignals t = [])
    (typed : Typed program s) : Typed program t := by
  intro item member started
  obtain ⟨old, inside, rfl⟩ := compact_item ran member
  obtain ⟨unbegun, alone, -, awaits⟩ := typed old inside started
  refine ⟨?_, fun other otherIn same => ?_, fun _ _ _ queued => (by rw [quiet] at queued; cases queued), awaits⟩
  · rw [renamedItem_occurrence]
    exact renamed_unbegun ran counted issued owned rooted keys (item_issued issued owned inside) unbegun
  · obtain ⟨old', inside', rfl⟩ := compact_item ran otherIn
    rw [renamedItem_occurrence, renamedItem_occurrence] at same
    rw [alone old' inside' (items_apart counted issued owned rooted keys inside' inside same)]

/-- **`Worked` across the commit** (`worked`). -/
theorem compact_worked (ran : compactSpec schedule start log s = .ok t) (counted : CountersFrom start s) (issued : IssuedBelow s)
    (owned : Owned s) (rooted : Rooted s) (keys : ∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope)
    (worked : Worked s) : Worked t := by
  intro item member waits occurrence present same
  obtain ⟨old, inside, rfl⟩ := compact_item ran member
  rw [renamedItem_occurrence] at same
  refine renamed_begun ran counted issued owned rooted keys (item_issued issued owned inside) (worked old inside ?_)
    occurrence present same
  rcases waits with unwaiting | ⟨waited, signal⟩
  · exact .inl unwaiting
  · exact .inr ⟨by simpa [renamedItem] using waited, by simpa [renamedItem] using signal⟩

/-- A commit keeps where a job stands (`Laws.State.jobPlace`): the anchor's counter, whether it continues into a body and
the element its scope occurrence was entered for. -/
theorem renamedOccurrence_jobPlace (r position : Issue → Issue) (occurrences : OccurrenceId → OccurrenceId)
    (scopes : ScopeOccurrenceId → ScopeOccurrenceId) (occurrence : Occurrence) :
    Laws.State.jobPlace (renamedOccurrence r position (·.rekey occurrences scopes) occurrence) =
      Laws.State.jobPlace occurrence := by
  simp only [Laws.State.jobPlace, Laws.State.placeFor, Laws.State.enteredFor, Continuation.body?_rekey, Option.isSome_map,
    Laws.State.renameScope_entered]

/-- **`ItemsSited` across the commit** (`sited`): an item keeps its kind and element, and its anchor its role,
whether it has begun and where its job stands. -/
theorem compact_sited {program : Program} (ran : compactSpec schedule start log s = .ok t) (counted : CountersFrom start s)
    (issued : IssuedBelow s) (owned : Owned s) (rooted : Rooted s)
    (keys : ∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope) (sited : ItemsSited program s) :
    ItemsSited program t := by
  intro item member
  obtain ⟨old, inside, rfl⟩ := compact_item ran member
  obtain ⟨placed, anchored, timed, fits⟩ := sited old inside
  refine ⟨by simpa [renamedItem] using placed, fun job found occurrence present same => ?_,
    fun timer => by simpa [renamedItem] using (timed (by simpa [renamedItem] using timer)).mapHost _,
    by simpa [renamedItem, Laws.State.SiteFits.mapHost (Laws.State.renameId_element _)] using fits⟩
  obtain ⟨original, originalIn, rfl⟩ := compact_occurrenceRecord_of ran present
  rw [renamedItem_occurrence] at same
  obtain ⟨unbegun, numbered, stands⟩ := anchored job (by simpa [renamedItem] using found) original
    originalIn (renamed_apart counted issued owned rooted keys (item_issued issued owned inside) originalIn same.symm).symm
  refine ⟨unbegun, numbered.trans (by simp [Laws.State.mapHost_role]), ?_⟩
  rw [renamedOccurrence_jobPlace]
  exact stands

/-- **`StagedItems` across the commit** (`stagedItems`): renaming keeps an occurrence's begun flag and the body its
continuation names, and renames no two items' anchors alike. -/
theorem compact_stagedItems (ran : compactSpec schedule start log s = .ok t) (counted : CountersFrom start s)
    (issued : IssuedBelow s) (owned : Owned s) (rooted : Rooted s)
    (keys : ∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope) (staged : StagedItems s) :
    StagedItems t := by
  intro occurrence present holds item member named
  obtain ⟨original, originalIn, rfl⟩ := compact_occurrenceRecord_of ran present
  obtain ⟨old, inside, rfl⟩ := compact_item ran member
  have holdsOld : StagedInstance original := by
    obtain ⟨unbegun, role, body, continues⟩ := holds
    obtain ⟨earlier, was, -⟩ := Continuation.rekey_eq_multiInstance continues
    exact ⟨unbegun, role, earlier, was⟩
  rw [renamedItem_occurrence] at named
  have anchored := renamed_apart counted issued owned rooted keys (item_issued issued owned inside) originalIn named
  obtain ⟨site, single⟩ := staged original originalIn holdsOld old inside anchored
  refine ⟨by simp [site], fun other otherIn same => ?_⟩
  obtain ⟨older, olderIn, rfl⟩ := compact_item ran otherIn
  rw [renamedItem_occurrence] at same
  rw [single older olderIn
    (renamed_apart counted issued owned rooted keys (item_issued issued owned olderIn) originalIn same)]

/-- **`ItemRoles` across the commit** (`itemRoles`). -/
theorem compact_itemRoles' (ran : compactSpec schedule start log s = .ok t) (counted : CountersFrom start s) (issued : IssuedBelow s)
    (owned : Owned s) (rooted : Rooted s) (keys : ∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope)
    (roles : ItemRoles s) : ItemRoles t := by
  intro item member occurrence present same
  obtain ⟨old, inside, rfl⟩ := compact_item ran member
  obtain ⟨original, originalIn, mapped⟩ := compact_occurrence_of ran present
  have originalId := mapped.id
  have role := mapped.role
  rw [renamedItem_occurrence, originalId] at same
  rw [role]
  simp only [Laws.State.mapHost_role]
  exact roles old inside original originalIn
    (renamed_apart counted issued owned rooted keys (item_issued issued owned inside) originalIn same.symm).symm

/-- **`EventRoles` across the commit** (`roles`). -/
theorem compact_eventRoles {program : Program} (ran : compactSpec schedule start log s = .ok t) (roles : EventRoles program s) :
    EventRoles program t := by
  intro occurrence member event
  obtain ⟨original, originalIn, mapped⟩ := compact_occurrence_of ran member
  have element := mapped.element
  have role := mapped.role
  rw [role]
  exact roles original originalIn (by rw [← element]; exact event)

/-- **`BodyRoles` across the commit** (`bodyRoles`). -/
theorem compact_bodyRoles {program : Program} (ran : compactSpec schedule start log s = .ok t) (bodies : BodyRoles program s) :
    BodyRoles program t := by
  intro occurrence member
  obtain ⟨original, originalIn, mapped⟩ := compact_occurrence_of ran member
  have element := mapped.element
  have role := mapped.role
  rw [element, role]
  exact bodies original originalIn

/-- **`ReservationsClaimed` across the commit** (`claimed`, eight fields): an attached item's reservation is renamed with
it, and nothing is queued. -/
theorem compact_claimed (ran : compactSpec schedule start log s = .ok t) (counted : CountersFrom start s) (issued : IssuedBelow s)
    (owned : Owned s) (rooted : Rooted s) (keys : ∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope)
    (quiet : allSignals t = [] ∧ allQueuedTokens t = []) (claimed : ReservationsClaimed s) : ReservationsClaimed t where
  attached item member some reservation other otherIn same := by
    obtain ⟨old, inside, rfl⟩ := compact_item ran member
    obtain ⟨old', inside', rfl⟩ := compact_item ran otherIn
    rw [renamedItem_occurrence, renamedItem_occurrence] at same
    obtain ⟨occurrence, present, id, unbegun⟩ := reservation
    obtain ⟨original, originalIn, mapped⟩ := compact_occurrence_of ran present
    have originalId := mapped.id
    have begun := mapped.begun
    rw [renamedItem_occurrence, originalId] at id
    have apart := renamed_apart counted issued owned rooted keys (item_issued issued owned inside) originalIn id.symm
    rw [claimed.attached old inside (by simpa [renamedItem, Laws.State.openItem_attachedTo_def] using some)
      ⟨original, originalIn, apart.symm, by rw [← begun]; exact unbegun⟩ old' inside'
      (items_apart counted issued owned rooted keys inside' inside same)]
  named _ queued := absurd queued (quiet_queued quiet)
  signalsApart _ _ pair := by rw [quiet.1] at pair; simp [Precedes] at pair
  tokensApart _ _ pair := by rw [quiet.2] at pair; simp [Precedes] at pair
  queuesApart _ _ signal := by rw [quiet.1] at signal; cases signal
  uncompleted _ _ _ _ _ queued := absurd queued (quiet_queued quiet)
  scopesIssued _ queued := absurd queued (quiet_queued quiet)
  innerPlaced _ queued := absurd queued (quiet_queued quiet)

/-- An issued key whose scope occurrences all lie below `parent` keeps that parent across the commit, both renamed. -/
theorem compact_parented (ran : compactSpec schedule start log s = .ok t) (counted : CountersFrom start s) (rooted : Rooted s)
    {x parent : ScopeOccurrenceId} (xi : ScopeIssued s x) (below : ∀ entry ∈ s.scopes, entry.id = x → entry.parent = some parent) :
    ScopeIssued t (renameScope (commitRenaming schedule start log s) x) ∧
      ∀ entry ∈ t.scopes, entry.id = renameScope (commitRenaming schedule start log s) x →
        entry.parent = some (renameScope (commitRenaming schedule start log s) parent) := by
  refine ⟨compact_scopeIssued ran counted rooted xi, fun entry member same => ?_⟩
  obtain ⟨old, inside, mapped⟩ := compact_scope_of ran member
  have id := mapped.id
  rw [id] at same
  have apart := renameScope_apart counted rooted xi (List.mem_map_of_mem inside) same.symm
  subst apart
  change entry.id.parent? = _
  rw [id, renamed_parent (renameBy_fixes _) (ScopeIssued.layered xi), show old.id.parent? = some parent from below old inside rfl]
  rfl

/-- A scope occurrence of the settled state entered for `element`, calling no instance, for no occurrence and as no frame,
is so after the commit, under its renamed key. -/
theorem compact_entered (ran : compactSpec schedule start log s = .ok t) (counted : CountersFrom start s)
    (rooted : Rooted s) {x : ScopeOccurrenceId} {element : ElementId} (xi : ScopeIssued s x)
    (below : ∀ entry ∈ s.scopes, entry.id = x → entry.element = some element ∧ entry.calledInstance = none ∧
      entry.occurrence = none ∧ entry.frame = false) :
    ∀ entry ∈ t.scopes, entry.id = renameScope (commitRenaming schedule start log s) x →
      entry.element = some element ∧ entry.calledInstance = none ∧ entry.occurrence = none ∧ entry.frame = false := by
  intro entry member same
  obtain ⟨old, inside, mapped⟩ := compact_scope_of ran member
  rw [mapped.id] at same
  have apart := renameScope_apart counted rooted xi (List.mem_map_of_mem inside) same.symm
  subst apart
  obtain ⟨entered, uncalled, unowned, unframed⟩ := below old inside rfl
  rw [mapped.element, mapped.calledInstance, mapped.occurrence, mapped.frame, entered, uncalled, unowned, unframed]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **`SlotsSettled` across the commit** (`settled`, nine fields): what a slot completes is renamed with it, its
instances and handler contexts are renamed with their parents, and nothing is queued. -/
theorem compact_slotsSettled (ran : compactSpec schedule start log s = .ok t) (counted : CountersFrom start s)
    (issued : IssuedBelow s) (owned : Owned s) (rooted : Rooted s)
    (keys : ∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope)
    (quiet : allSignals t = [] ∧ allQueuedTokens t = []) (settled : SlotsSettled s)
    (moved : CompensationMoved (commitRenaming schedule start log s) s.slots.compensation) : SlotsSettled t := by
  have renamedSettled : ∀ {x : OccurrenceId}, Settled s x → Settled t (renameId (commitRenaming schedule start log s) x) := fun ⟨xi, begun, _⟩ =>
    ⟨compact_occurrenceIssued ran counted (rooted_parents rooted) xi,
      renamed_begun ran counted issued owned rooted keys xi begun, fun _ queued => absurd queued (quiet_queued quiet)⟩
  have placedBelow : ∀ {x parent : ScopeOccurrenceId}, ScopeIssued s x →
      (∀ entry ∈ s.scopes, entry.id = x → entry.parent = some parent) →
      ScopeIssued t (renameScope (commitRenaming schedule start log s) x) ∧
        ∀ entry ∈ t.scopes, entry.id = renameScope (commitRenaming schedule start log s) x → entry.parent = some (renameScope (commitRenaming schedule start log s) parent) :=
    fun xi below => compact_parented ran counted rooted xi below
  refine {
    parked := fun waiting member => by
      obtain ⟨old, inside, rfl⟩ := compact_parked_of ran member
      exact renamedSettled (settled.parked old inside)
    bodies := fun run member => by
      obtain ⟨old, inside, rfl⟩ := compact_bodies ran member
      exact renamedSettled (settled.bodies old inside)
    resumed := fun run member occurrence leave resume => by
      obtain ⟨old, inside, rfl⟩ := compact_runs_of ran moved member
      obtain ⟨original, was, same⟩ := Option.map_eq_some_iff.mp ((renamedRun_resume _ _).symm.trans resume)
      obtain ⟨a, rfl, rfl⟩ := renameResume_completes.mp same
      exact renamedSettled (settled.resumed old inside a leave was)
    queued := fun _ _ _ _ _ _ queued => by rw [quiet.1] at queued; cases queued
    placed := fun run member scope active => by
      obtain ⟨old, inside, rfl⟩ := compact_bodies ran member
      rw [renamedBody_instances] at active
      obtain ⟨iteration, was, same⟩ := List.mem_map.mp active
      obtain ⟨original, rfl, rfl⟩ := renameIteration_activeOf same
      obtain ⟨xi, below⟩ := settled.placed old inside original was
      obtain ⟨issuedAfter, parented⟩ := placedBelow xi fun entry member named => (below entry member named).1
      have entered := compact_entered ran counted rooted xi fun entry member named => (below entry member named).2
      exact ⟨issuedAfter, fun entry member named => ⟨parented entry member named, entered entry member named⟩⟩
    coherent := fun run member => by
      obtain ⟨old, inside, rfl⟩ := compact_bodies ran member
      have coherent := settled.coherent old inside
      exact rename_coherent coherent _ _ (renameIteration_waiting _) (renameIteration_active _)
        (renameIteration_ended _) rfl rfl rfl rfl rfl fun x i listed => by
          have member : Iteration.active x ∈ old.instances := List.mem_iff_getElem?.mpr ⟨i, by
            rw [coherent.getElem?]; exact (coherent.running x i).mpr listed⟩
          obtain ⟨xi, _⟩ := settled.placed old inside x member
          rw [renamed_parent (renameBy_fixes _) (ScopeIssued.layered xi), coherent.under x i listed]
          rfl
        fun _ held => held
    runsPlaced := ?runsPlaced
    raised := fun _ _ _ queued => by rw [quiet.1] at queued; cases queued
    apart := ?apart }
  case apart =>
    intro body member run runIn context running stands active
    obtain ⟨oldBody, bodyIn, rfl⟩ := compact_bodies ran member
    obtain ⟨oldRun, oldRunIn, rfl⟩ := compact_runs_of ran moved runIn
    obtain ⟨c, cIn, rfl⟩ := renamedRun_running_keys running
    obtain ⟨x, xActive, same⟩ := renamed_active active
    obtain ⟨entry, entryIn, named⟩ := List.mem_map.mp stands
    obtain ⟨old, oldIn, renamed⟩ := compact_scope_of ran entryIn
    have oldStands : old.id ∈ standingKeys s := List.mem_map_of_mem oldIn
    have cIsOld : c = old.id := renameScope_apart counted rooted (settled.runsPlaced oldRun oldRunIn c cIn).1
      oldStands (named.symm.trans renamed.id)
    have xIsC : x = c := renameScope_apart counted rooted (settled.placed oldBody bodyIn x xActive).1
      (cIsOld ▸ oldStands) same.symm
    exact settled.apart oldBody bodyIn oldRun oldRunIn c cIn (cIsOld ▸ oldStands) (xIsC ▸ xActive)
  case runsPlaced =>
    intro run member
    obtain ⟨old, inside, rfl⟩ := compact_runs_of ran moved member
    intro context active
    obtain ⟨held, was, rfl⟩ := renamedRun_running_keys active
    obtain ⟨xi, below⟩ := settled.runsPlaced old inside held was
    exact placedBelow xi below

/-! ## What the relations' clauses share -/

/-- A scope occurrence a commit leaves is one of the settled state, renamed. -/
theorem compact_scope_eq (ran : compactSpec schedule start log s = .ok t) {entry : ScopeOccurrence} (member : entry ∈ t.scopes) :
    ∃ old ∈ s.scopes, entry =
      { old with id := renameScope (commitRenaming schedule start log s) old.id
                 position := commitRenaming schedule start log s old.position
                 occurrence := old.occurrence.map (renameId (commitRenaming schedule start log s))
                 calledInstance := old.calledInstance.map (·.rename (commitRenaming schedule start log s)) } := by
  exact compact_scopeRecord_of ran member

/-- The start facts a commit journals: the ordered transitions', each fact's occurrence key kept. -/
theorem compact_journalStarts (ran : compactSpec schedule start log s = .ok t) :
    (t.journal.flatMap (·.started)).map (·.occurrence) =
      (s.journal.flatMap (·.started)).map (renameKey (commitRenaming schedule start log s) ·.occurrence) := by
  rcases compact_cases ran with ⟨empty, same⟩ | ⟨_, same⟩
  · subst same
    have keys : ∀ key, renameKey (commitRenaming schedule start log t) key = key := fun key => by
      simp [renameKey_eq, commitRenaming_empty (schedule := schedule) (start := start) (log := log) empty, rename_id (commitRenaming_empty (schedule := schedule) (start := start) (log := log) empty)]
    simp [keys]
  have journal : t.journal = s.journal.map (renameTransition (commitRenaming schedule start log s)) := by
    have frame := advance_frame (commitRenaming schedule start log s) (assign schedule start log s).2
      (renameState (commitRenaming schedule start log s) (commitPositioning schedule start log s) (commitRekey schedule start log s) s)
    rw [same]
    unfold compacted
    rw [frame, renameState_eq]
  simp only [journal, List.flatMap_map, renameTransition_eq, List.map_flatMap, List.map_map, Function.comp_def]

/-- A history key of a state whose issue table is empty is committed throughout: a fresh segment would be in the table. -/
theorem committed_segments {u : State} {H : ScopeOccurrenceId → Prop} (history : ScopeHistory u H) (empty : u.issued = ∅) :
    ∀ segments : List ScopeSegment, H (.ofSegments segments) → ∀ c ∈ segments, c.ordinal.isFresh = false
  | [], _, c, member => nomatch member
  | segment :: rest, held, c, member => by
    rcases List.mem_cons.mp member with same | later
    · rw [same]
      cases fresh : segment.ordinal with
      | committed => simp
      | fresh unit index =>
        have tabled := history.tabled segment rest unit index held fresh
        rw [empty] at tabled
        simp at tabled
    · exact committed_segments history empty rest (history.closed segment rest held) c later

/-- A commit's renaming fixes every scope occurrence key a state with an empty issue table issued. -/
theorem scope_fixed {u : State} (empty : u.issued = ∅) {x : ScopeOccurrenceId} (issued : ScopeIssued u x)
    {r : Issue → Issue} (fixes : Fixes r) : renameScope r x = x := by
  obtain ⟨H, history, held⟩ := issued
  have all := committed_segments history empty x.segments (by rw [ScopeOccurrenceId.ofSegments_eta]; exact held)
  rw [renameScope_eq fixes (history.layered x held), map_committed fixes all, ScopeOccurrenceId.ofSegments_eta]

/-- A commit's renaming fixes every occurrence key a state with an empty issue table issued. -/
theorem id_fixed {u : State} (empty : u.issued = ∅) {x : OccurrenceId} (issued : OccurrenceIssued u x)
    {r : Issue → Issue} (fixes : Fixes r) : renameId r x = x := by
  obtain ⟨scope, ordinal⟩ := issued
  cases hx : x.ordinal with
  | committed n => exact renameId_keep fixes (scope_fixed empty scope fixes) hx
  | fresh unit index =>
    have tabled := ordinal.2.2 unit index hx
    rw [empty] at tabled
    simp at tabled

end Compacted

/-- The ordered state's clauses a commit's clause theorems read, from the settled state's: it differs from the settled
one in its journal, its emptied queues and its emptied transitions, and with the batches empty it queues nothing. -/
theorem ordered_facts {program : Program} {start state : State} (log : RunLog) (formed : WellFormed program state)
    (counted : CountersFrom start state)
    (batches : state.batchSignals = [] ∧ state.batchTokens = [] ∧ state.batchIntents = []) :
    OrderedFacts start (ordered log state) := by
  have quiet : allSignals (ordered log state) = [] ∧ allQueuedTokens (ordered log state) = [] := by
    simp [allSignals, allQueuedTokens, batches.1, batches.2.1]
  refine ⟨⟨counted.1, counted.2, counted.3, counted.4,
      fun slot => Nat.le_trans (by rw [Laws.State.activationCount_def]; exact pruneLeft_activationCount state slot)
        (counted.5 slot)⟩, ⟨formed.issued.1, formed.issued.2, formed.issued.3, formed.issued.4, formed.issued.5,
      formed.issued.namesKept (fun _ member => member) (.of_eq rfl), formed.issued.slotsKept rfl⟩,
    { formed.owned with tokenScopes := fun _ member => by rw [quiet.2] at member; cases member
                        variableScopes := fun _ member =>
                          formed.owned.variableScopes _ (Laws.State.mem_durableVariables.mp member) },
    ⟨formed.rooted.1, formed.rooted.2.1,
      fun entry member => Within.congr (s := state) (t := ordered log state) rfl (formed.rooted.2.2 entry member)⟩,
    quiet.1, quiet.2⟩

end Kernel.Laws.Step
