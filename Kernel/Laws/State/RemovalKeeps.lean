module

public import Kernel.Laws.State.Opens
public import Kernel.Laws.State.RemovalCommutes

/-! # Laws of the kernel state: what removing an occurrence keeps

That `State.removeOccurrence` and `State.cancelOccurrence` keep `WellFormed` under the conditions their callers
establish, composed from what `Kernel.Laws.State` shows each step does to the fields and the frames of
`Kernel.Laws.State.Clear`; it reads no body. `State.removeOccurrence` removes the record first and then leaves the
scope occurrences the occurrence owns, a state in between that owns scope occurrences by a missing occurrence; the proof
leaves them first and removes the record last, which ends in the same state since the record lies outside each of them.
Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

variable {le : Issue → Issue → Bool}

variable {program : Program}

open Kernel

/-! ## Leaving a scope occurrence -/

/-- Leaving a scope occurrence keeps the counters of the scope occurrences that remain, so every history grows. -/
theorem leaveScope_grows {s : State} (keyed : ScopesKeyed s.scopeMap) (scope : ScopeOccurrenceId) :
    ScopeGrows s (s.leaveScope le scope) := by
  have shape := (leaveScope_eq (le := le) s scope).1
  refine (clearInside_grows keyed scope []).trans (.shrink
    (fun _ member => by rw [standingKeys, leaveScope_scopes keyed] at member; exact (List.filter_sublist.map _).subset member)
    (fun _ standing _ => ?_) (.of_eq (by rw [leaveScope_issued, clearInside_issued])))
  rw [standingKeys, leaveScope_scopes keyed] at standing
  rw [shape]
  obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp standing
  exact getD_filter_keep fun _ => (List.mem_filter.mp inside).2

/-- Leaving a scope occurrence keeps the occurrence counters of the scope occurrences that remain, so every occurrence
key issued stays issued. -/
theorem leaveScope_occurrenceGrows {s : State} (keyed : ScopesKeyed s.scopeMap) (scope : ScopeOccurrenceId) :
    OccurrenceGrows s (s.leaveScope le scope) := by
  have shape := (leaveScope_eq (le := le) s scope).1
  have cleared : OccurrenceGrows s (s.clearInside le scope) :=
    .of_scopes (clearInside_grows keyed scope []) (fun _ member _ => ((clearInside_shrinks s scope []).1.map _).subset member)
      (fun x member element => Nat.le_of_eq (clearInside_counters keyed scope [] x member element).symm)
      (.of_eq (clearInside_issued s scope []))
  have table : TableGrows (s.clearInside le scope) (s.leaveScope le scope) :=
    .of_eq (by rw [leaveScope_issued, clearInside_issued])
  have grows : ScopeGrows (s.clearInside le scope) (s.leaveScope le scope) := .shrink
    (fun _ member => by rw [standingKeys, leaveScope_scopes keyed] at member; exact (List.filter_sublist.map _).subset member)
    (fun _ standing _ => by
      rw [standingKeys, leaveScope_scopes keyed] at standing
      rw [shape]
      obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp standing
      exact getD_filter_keep fun _ => (List.mem_filter.mp inside).2) table
  refine cleared.trans (.of_scopes grows (fun _ member _ => by
    rw [standingKeys, leaveScope_scopes keyed] at member; exact (List.filter_sublist.map _).subset member)
    (fun _ standing _ => ?_) table)
  rw [standingKeys, leaveScope_scopes keyed] at standing
  rw [shape]
  obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp standing
  exact Nat.le_of_eq (getD_filter_keep fun _ => (List.mem_filter.mp inside).2).symm

/-- Leaving a present scope occurrence of a well-formed state. -/
theorem leaveScope_left {s : State} (formed : WellFormed program s) {scope : ScopeOccurrenceId} (present : scope ∈ scopeIds s) :
    Left s (s.leaveScope le scope) scope := by
  have cleared := clearInside_cleared (le := le) formed present []
  have shape := (leaveScope_eq (le := le) s scope).1
  have scopes : ∀ entry, entry ∈ (s.leaveScope le scope).scopes ↔ entry ∈ s.scopes ∧ ¬ Within s entry.id scope := by
    intro entry
    rw [leaveScope_scopes formed.distinct.scopesKeyed]
    simp only [List.mem_filter, cleared.scopes entry, bne_iff_ne, ne_eq, StrictlyWithin]
    by_cases same : entry.id = scope
    · simp only [same, Within.refl, not_true_eq_false, and_false, not_false_eq_true, and_true]
    · simp only [same, not_false_eq_true, and_true]
  have fewer : ScopesSub (s.leaveScope le scope).scopeMap s.scopeMap := by
    rw [shape]
    exact cleared.scopesSub.trans (ScopesSub.erase _ _)
  refine {
      scopes := scopes, occurrences := fun occurrence => ?_, items := fun item => ?_, tokens := fun token => ?_,
      variables := fun x entries => ?_, scopesSub := fewer,
      occurrencesSub := by rw [shape]; exact cleared.occurrencesSub,
      occurrencesSublist := by rw [shape]; exact cleared.occurrencesSublist,
      openItemsSub := by rw [shape]; exact cleared.openItemsSub, ordinals := by rw [shape]; exact cleared.ordinals,
      tokensSublist := by rw [shape]; exact cleared.tokensSublist,
      instances := fun x member => ?_,
      instanceSlots := fun x member => by
        obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp member
        obtain ⟨old, outside⟩ := (scopes entry).mp inside
        have other : scope ≠ entry.id := fun same => outside (same ▸ .refl _)
        rw [leaveScope_slots_eq]
        simp only [Std.ExtTreeMap.getElem?_erase, Std.LawfulEqCmp.compare_eq_iff_eq, other, ↓reduceIte]
        exact cleared.instanceSlots _ (List.mem_map.mpr ⟨entry, (cleared.scopes entry).mpr ⟨old, fun strict => outside strict.1⟩, rfl⟩),
      instanceKeys := fun k v found => by
        rw [leaveScope_slots_eq] at found
        simp only [Std.ExtTreeMap.getElem?_erase, Std.LawfulEqCmp.compare_eq_iff_eq] at found
        split at found
        · cases found
        · rename_i other
          obtain ⟨was, notStrict⟩ := cleared.instanceKeys k v found
          exact ⟨was, fun within => notStrict ⟨within, fun same => other same.symm⟩⟩,
      activations := by rw [shape]; exact cleared.activations,
      issued := by rw [shape]; exact cleared.issued, issuing := by rw [shape]; exact cleared.issuing,
      issueNext := by rw [shape]; exact cleared.issueNext,
      nextOrder := by rw [shape]; exact cleared.nextOrder,
      offerRounds := by rw [shape]; exact cleared.offerRounds, outboxes := by rw [shape]; exact cleared.outboxes,
      occurrenceGrows := leaveScope_occurrenceGrows formed.distinct.scopesKeyed scope,
      scopeGrows := leaveScope_grows formed.distinct.scopesKeyed scope,
      signals := by rw [shape]; exact cleared.signals, queues := by
        rw [shape]
        exact ⟨cleared.queues.signals, cleared.queues.tokens, cleared.queues.queuedSignals, cleared.queues.queuedTokens⟩,
      status := by rw [shape]; exact cleared.status, failure := by rw [shape]; exact cleared.failure,
      journal := by rw [shape]; exact cleared.journal, transitions := by rw [shape]; exact cleared.transitions, started := by rw [shape]; exact cleared.started, slots := ?_,
      parkedOutside := fun waiting member =>
        cleared.parkedOutside waiting ((leaveScope_slots s scope).1 ▸ member),
      marks := fun k mark => by rw [leaveScope_slots_eq, dropRetainedIn_eq]; exact cleared.marks k mark,
      compensationMarks := by
        rw [leaveScope_slots_eq]
        exact cleared.compensationMarks.dropRetainedIn _,
      heldOutside := fun k v found => cleared.heldOutside k v (by rw [leaveScope_slots_eq, dropRetainedIn_eq] at found; exact found),
      recordsOutside := fun k v found => cleared.recordsOutside k v (by rw [leaveScope_slots_eq, dropRetainedIn_eq] at found; exact found),
      runsOutside := fun run member => cleared.runsOutside run ((leaveScope_slots s scope).2.2 ▸ member) }
  rotate_right
  · obtain ⟨parked, bodies, runs⟩ := leaveScope_slots s scope
    exact ⟨fun _ member => cleared.slots.parked _ (parked ▸ member),
      fun _ member => cleared.slots.bodies _ (bodies ▸ member), fun _ member => cleared.slots.runs _ (runs ▸ member),
      fun indexed => by
        have kept := cleared.slots.indexed indexed
        unfold ParkedIndexed at kept ⊢
        rw [leaveScope_slots_eq, dropRetainedIn_eq]
        exact kept,
      fun k v found => cleared.slots.held k v (by rw [leaveScope_slots_eq, dropRetainedIn_eq] at found; exact found)⟩
  · rw [shape]
    simpa only [ScopeOccurrence.parent_eq, List.not_mem_nil, or_false] using cleared.occurrences occurrence
  · rw [shape]
    simpa only [List.not_mem_nil, or_false] using cleared.items item
  · rw [shape]
    exact cleared.tokens token
  · rw [shape]
    simp only [Std.ExtTreeMap.getElem?_erase, Std.LawfulEqCmp.compare_eq_iff_eq]
    by_cases same : x = scope
    · subst same; simp only [↓reduceIte, reduceCtorEq, Within.refl, not_true_eq_false, and_false]
    · rw [ite_eq_right (Ne.symm same), cleared.variables x entries]; simp only [StrictlyWithin, ne_eq, same,
        not_false_eq_true, and_true]
  · obtain ⟨entry, inside, named⟩ := List.mem_map.mp member
    obtain ⟨old, outside⟩ := (scopes entry).mp inside
    refine named ▸ instanceOf_kept formed (fewer.keyed formed.distinct.scopesKeyed)
      (fun entry member orphan => (formed.rooted.2.1 entry ((scopes entry).mp member).1).mp orphan) (leaveScope_eq s scope).2
      (List.mem_map.mpr ⟨entry, old, rfl⟩) fun above upper within => (scopes above).mpr ⟨upper, fun inner => ?_⟩
    exact outside (within.trans inner)

/-- Leaving a present scope occurrence keeps the process instance of every occurrence that lies outside it. -/
theorem leaveScope_instanceOf {s : State} (formed : WellFormed program s) {scope : ScopeOccurrenceId}
    (present : scope ∈ scopeIds s) {record : Occurrence} (member : record ∈ s.occurrences)
    (outside : ¬ Within s record.scope scope) :
    (s.leaveScope le scope).instanceOf record.scope = s.instanceOf record.scope := by
  have left := leaveScope_left (le := le) formed present
  obtain ⟨entry, inside, named⟩ := List.mem_map.mp (formed.owned.occurrenceScopes record member)
  exact left.instances _ (List.mem_map.mpr ⟨entry, (left.scopes entry).mpr ⟨inside, named ▸ outside⟩, named⟩)

/-- The record under `record`'s identity in a well-formed state is `record`. -/
theorem record_found {s : State} (formed : WellFormed program s) {record found : Occurrence} (member : record ∈ s.occurrences)
    (at_ : s.occurrenceMap[record.id]? = some found) : found = record :=
  Option.some.inj (at_.symm.trans ((mem_occurrenceList_keyed formed.distinct.occurrencesKeyed).mp member))

/-- A scope occurrence with a depth stands. -/
theorem Depth.present {s : State} (formed : WellFormed program s) {scope : ScopeOccurrenceId} {n : Nat} (depth : Depth s scope n) :
    scope ∈ scopeIds s := by
  cases depth with
  | root => exact formed.rooted.1
  | child child _ _ member => exact List.mem_map.mpr ⟨child, member, rfl⟩

/-- Leaving a scope occurrence that has a parent keeps a state well-formed and its parent standing. -/
theorem leaveChild_wellFormed {s : State} (formed : WellFormed program s) {child : ScopeOccurrence} (member : child ∈ s.scopes)
    {parent : ScopeOccurrenceId} (link : child.parent = some parent) :
    WellFormed program (s.leaveScope le child.id) ∧ parent ∈ scopeIds (s.leaveScope le child.id) ∧
      Left s (s.leaveScope le child.id) child.id := by
  have present : child.id ∈ scopeIds s := List.mem_map.mpr ⟨child, member, rfl⟩
  have notRoot : child.id ≠ State.root := fun same => by
    have := (formed.rooted.2.1 child member).mpr same
    simp only [this, reduceCtorEq] at link
  have left := leaveScope_left (le := le) formed present
  obtain ⟨n, depth⟩ := (formed.rooted.2.2 child member).depth
  obtain ⟨_, _, parentDepth⟩ := Depth.parent formed member link depth
  obtain ⟨entry, inside, named⟩ := List.mem_map.mp (parentDepth.present formed)
  refine ⟨left.wellFormed formed present notRoot (leaveScope_busy formed.busy formed.tokensIn formed.rangeKeyed child.id) (leaveScope_busyCompact formed.busyCompact formed.rangeKeyed child.id) (leaveScope_indexes formed.indexes child.id) (leaveScope_indexed formed.holders child.id) (leaveScope_registry formed.registryCompact child.id) (leaveScope_retainedIn formed.retainedIn child.id)
        (leaveScope_tokensIn formed.tokensIn child.id) (leaveScope_owners formed.rangeKeyed formed.owners child.id)
        (leaveScope_attached formed.rangeKeyed formed.attached child.id)
        (leaveScope_elements formed.rangeKeyed formed.elements child.id) (leaveScope_resumes formed.resumes child.id)
        (leaveScope_reach formed.reach formed.tokensIn formed.rangeKeyed child.id)
        (leaveScope_called formed.called formed.rangeKeyed child.id)
        (leaveScope_refs formed.refs formed.distinct.apart le child.id) (leaveScope_triggers formed.triggers child.id),
    List.mem_map.mpr ⟨entry, (left.scopes entry).mpr
    ⟨inside, fun within => parent_not_within formed member link (named ▸ within)⟩, named⟩, left⟩

/-- Two scope occurrences below one parent lie outside each other. -/
theorem sibling_outside {s : State} (formed : WellFormed program s) {first second : ScopeOccurrence}
    {parent : ScopeOccurrenceId} (one : first ∈ s.scopes) (two : second ∈ s.scopes) (firstLink : first.parent = some parent)
    (secondLink : second.parent = some parent) (other : second.id ≠ first.id) : ¬ Within s second.id first.id := by
  intro within
  generalize named : second.id = x at within
  cases within with
  | refl => exact other named
  | parent child above _ member link inner =>
    obtain rfl := scope_unique formed.distinct two member named
    rw [secondLink] at link
    cases link
    exact parent_not_within formed one firstLink inner

/-! ## Removing an occurrence record -/

/-- Removing a record on which no item waits or hangs and which owns no scope occurrence keeps a state well-formed. -/
theorem withoutRecord_wellFormed {s : State} (formed : WellFormed program s) {id : OccurrenceId}
    (free : ∀ item ∈ itemList s.openItems, item.id.occurrence ≠ id ∧ item.attachedTo ≠ some id)
    (unowned : ∀ entry ∈ s.scopes, entry.occurrence ≠ some id) : WellFormed program (State.withoutRecord s id) := by
  have kept : ∀ occurrence ∈ s.occurrences, occurrence.id ≠ id → occurrence ∈ (State.withoutRecord s id).occurrences :=
    fun occurrence member other => by
      rw [withoutRecord_eq]; exact (mem_occurrenceList_erase formed.distinct.occurrencesKeyed).mpr ⟨member, other⟩
  have ordinals : ∀ occurrence ∈ (State.withoutRecord s id).occurrences,
      (State.withoutRecord s id).itemOrdinals.getD occurrence.id 0 = s.itemOrdinals.getD occurrence.id 0 :=
    fun occurrence member => by
      rw [withoutRecord_eq] at member ⊢
      exact getD_erase_ne ((mem_occurrenceList_erase formed.distinct.occurrencesKeyed).mp member).2
  have busy := withoutRecord_busy formed.busy formed.distinct.occurrencesKeyed id
  have busyCompact := withoutRecord_busyCompact formed.busyCompact formed.distinct.occurrencesKeyed id
  have reach := withoutRecord_reach formed.reach id
  have refs := withoutRecord_refs formed.refs formed.distinct.apart id
  rw [withoutRecord_eq] at kept ordinals busy busyCompact reach refs ⊢
  refine Prunes.wellFormed formed {
      scopeMap := rfl, scopeOrdinals := rfl, instances := instanceOf_congr rfl rfl,
      occurrencesSub := Keyed.Sub.erase _ _, occurrences := by
        simpa only [withoutRecord_eq, occurrences_eq] using withoutRecord_occurrences_sublist s id, items := ItemsSub.refl _, ordinals := ordinals, tokens := rfl, signals := rfl, variables := rfl,
      activations := rfl, occurrenceGrows := .refl _, journal := rfl, transitions := rfl, started := rfl, status := rfl, failure := rfl,
      slots := rfl, issued := rfl, issuing := rfl, issueNext := rfl, waited := fun item member occurrence inside link => ?_,
      owners := fun entry member occurrence inside owned => ?_ } busy busyCompact formed.attached formed.elements reach refs
  · refine kept occurrence inside fun same => ?_
    rcases link with waits | hangs
    · exact (free item (items_same member rfl)).1 (waits ▸ same)
    · exact (free item (items_same member rfl)).2 (same ▸ hangs)
  · exact kept occurrence inside fun same => unowned entry member (same ▸ owned)

/-- Leaving the scope occurrences an occurrence `record` owns, siblings below its scope occurrence, keeps a state
well-formed, keeps the record and its scope occurrence, leaves no scope occurrence it owns, and commutes with removing
its record. -/
private theorem leaveOwned {id : OccurrenceId} {record : Occurrence} :
    ∀ (owned : List ScopeOccurrence) (t : State), WellFormed program t → record ∈ t.occurrences →
      (∀ occurrence ∈ t.occurrences, occurrence.id = id → occurrence = record) → owned.Nodup →
      (∀ entry ∈ owned, entry ∈ t.scopes ∧ entry.parent = some record.scope) →
      (∀ entry ∈ t.scopes, entry.occurrence = some id → entry ∈ owned) →
      Realign (owned.foldl (fun state entry => state.leaveScope le entry.id) (State.withoutRecord t id))
        (State.withoutRecord (owned.foldl (fun state entry => state.leaveScope le entry.id) t) id) ∧
      WellFormed program (owned.foldl (fun state entry => state.leaveScope le entry.id) t) ∧
      record.scope ∈ scopeIds (owned.foldl (fun state entry => state.leaveScope le entry.id) t) ∧
      ItemsSub (owned.foldl (fun state entry => state.leaveScope le entry.id) t).openItems t.openItems ∧
      ∀ entry ∈ (owned.foldl (fun state entry => state.leaveScope le entry.id) t).scopes, entry.occurrence ≠ some id := by
  intro owned
  induction owned with
  | nil =>
    intro t formed member _ _ _ unowned
    exact ⟨.refl _, formed, formed.owned.occurrenceScopes record member, .refl _,
      fun entry inside owns => by simpa only [List.not_mem_nil] using unowned entry inside owns⟩
  | cons first rest ih =>
    intro t formed member only nodup placed unowned
    obtain ⟨firstMember, firstLink⟩ := placed first (List.mem_cons_self ..)
    have present : first.id ∈ scopeIds t := List.mem_map.mpr ⟨first, firstMember, rfl⟩
    have notRoot : first.id ≠ State.root := fun same => by
      simp only [(formed.rooted.2.1 first firstMember).mpr same, reduceCtorEq] at firstLink
    have left := leaveScope_left (le := le) formed present
    have outside : ¬ Within t record.scope first.id := parent_not_within formed firstMember firstLink
    have apart : ∀ occurrence ∈ t.occurrences, occurrence.id = id → occurrence.scope ∉ t.subtree le first.id :=
      fun occurrence inside same within => by
        rw [only occurrence inside same] at within
        exact outside ((subtree_iff formed present _).mp within)
    have restPlaced : ∀ entry ∈ rest, entry ∈ (t.leaveScope le first.id).scopes ∧ entry.parent = some record.scope :=
      fun entry inside => by
        obtain ⟨entryMember, entryLink⟩ := placed entry (List.mem_cons_of_mem _ inside)
        have other : entry.id ≠ first.id := fun same =>
          (List.nodup_cons.mp nodup).1 (scope_unique formed.distinct entryMember firstMember same ▸ inside)
        exact ⟨(left.scopes entry).mpr ⟨entryMember, sibling_outside formed firstMember entryMember firstLink entryLink
          other⟩, entryLink⟩
    have restUnowned : ∀ entry ∈ (t.leaveScope le first.id).scopes, entry.occurrence = some id → entry ∈ rest :=
      fun entry inside owns => by
        obtain ⟨old, away⟩ := (left.scopes entry).mp inside
        rcases List.mem_cons.mp (unowned entry old owns) with rfl | later
        · exact absurd (.refl _) away
        · exact later
    obtain ⟨commutes, kept, stands, rest⟩ := ih (t.leaveScope le first.id)
      (left.wellFormed formed present notRoot (leaveScope_busy formed.busy formed.tokensIn formed.rangeKeyed first.id) (leaveScope_busyCompact formed.busyCompact formed.rangeKeyed first.id) (leaveScope_indexes formed.indexes first.id) (leaveScope_indexed formed.holders first.id) (leaveScope_registry formed.registryCompact first.id) (leaveScope_retainedIn formed.retainedIn first.id)
        (leaveScope_tokensIn formed.tokensIn first.id) (leaveScope_owners formed.rangeKeyed formed.owners first.id)
        (leaveScope_attached formed.rangeKeyed formed.attached first.id)
        (leaveScope_elements formed.rangeKeyed formed.elements first.id) (leaveScope_resumes formed.resumes first.id)
        (leaveScope_reach formed.reach formed.tokensIn formed.rangeKeyed first.id)
        (leaveScope_called formed.called formed.rangeKeyed first.id)
        (leaveScope_refs formed.refs formed.distinct.apart le first.id) (leaveScope_triggers formed.triggers first.id))
      ((left.occurrences record).mpr ⟨member, outside⟩)
      (fun occurrence inside same => only occurrence (left.occurrencesSublist.subset inside) same)
      (List.nodup_cons.mp nodup).2 restPlaced restUnowned
    obtain ⟨fewer, none⟩ := rest
    simp only [List.foldl_cons]
    have named : ∀ found, t.occurrenceMap[id]? = some found →
        (t.leaveScope le first.id).instanceOf found.scope = t.instanceOf found.scope := fun found at_ => by
      have inside : found ∈ t.occurrences := mem_occurrenceList.mpr ⟨id, at_⟩
      rw [only found inside (formed.distinct.occurrencesKeyed id found at_)]
      exact leaveScope_instanceOf formed present member outside
    exact ⟨(leaveAll_realign rest (leaveScope_withoutRecord t id first.id apart named formed.rangeKeyed)).trans commutes, kept, stands,
      left.openItemsSub.trans fewer, none⟩

/-- The reach reports are no part of well-formedness: any reports keep a state well-formed, so `Step.settle` emptying
them does (`Laws.Step.ClosurePhases.unreport`). -/
theorem reports_wellFormed {s : State} (formed : WellFormed program s) (reports : List ScopeOccurrenceId) :
    WellFormed program { s with reporting := reports } :=
  formed.narrow {
      scopeMap := rfl, scopeOrdinals := rfl, occurrenceMap := rfl, activations := rfl, occurrenceOrdinals := rfl,
      instances := fun _ => by apply instanceOf_congr <;> rfl, recorded := id, items := .refl _, tokens := .refl _,
      signals := .refl _, starts := fun _ => id, slots := .same rfl, issued := rfl, issuing := rfl, issueNext := rfl } rfl formed.startedOnce (formed.busy.frame rfl (busyScopes_congr rfl rfl rfl rfl rfl)) formed.busyCompact (formed.reach.kept rfl rfl rfl rfl rfl rfl)

/-- Removing an occurrence on which no item waits or hangs keeps a state well-formed and leaves its scope occurrence
standing. -/
theorem removeOccurrence_wellFormed {s : State} (formed : WellFormed program s) {record : Occurrence}
    (member : record ∈ s.occurrences)
    (free : ∀ item ∈ itemList s.openItems, item.id.occurrence ≠ record.id ∧ item.attachedTo ≠ some record.id) :
    WellFormed program (s.removeOccurrence le record.id) ∧ record.scope ∈ scopeIds (s.removeOccurrence le record.id) := by
  -- the owned scope occurrences in the order `le` leaves them (`State.removeOccurrence`, DC25)
  let owning := (s.scopes.filter (·.occurrence == some record.id)).mergeSort fun a b => le a.position b.position
  have owned : ∀ entry ∈ owning, entry ∈ s.scopes ∧ entry.parent = some record.scope := fun entry inside => by
    obtain ⟨entryMember, owns⟩ := List.mem_filter.mp (List.mem_mergeSort.mp inside)
    exact ⟨entryMember, formed.ownedBelow entry entryMember record member (by simpa only [beq_iff_eq] using owns)⟩
  have scopesNodup : s.scopes.Nodup := by
    have nodup : (s.scopes.map (·.id)).Nodup := formed.distinct.scopes
    exact List.Pairwise.of_map (R := (· ≠ ·)) (S := (· ≠ ·)) (·.id) (fun _ _ apart same => apart (congrArg _ same)) nodup
  obtain ⟨commutes, kept, stands, rest⟩ := leaveOwned (record := record) (id := record.id) owning s formed member
    (fun occurrence inside same => nodup_map_eq formed.distinct.occurrences inside member same)
    ((List.mergeSort_perm _ _).nodup_iff.mpr (scopesNodup.sublist List.filter_sublist)) owned
    (fun entry inside owns => List.mem_mergeSort.mpr (List.mem_filter.mpr ⟨inside, by simpa only [beq_iff_eq] using owns⟩))
  obtain ⟨fewer, none⟩ := rest
  obtain ⟨reports, _, realigned⟩ := commutes.symm
  rw [removeOccurrence_eq formed.owners, realigned]
  exact ⟨reports_wellFormed (withoutRecord_wellFormed kept (fun item inside => free item (fewer.items inside)) none) reports,
    by rw [withoutRecord_eq]; exact stands⟩

/-- Removing the occurrence `id` of a well-formed state keeps a property that leaving a scope occurrence `id` owns keeps
from a well-formed state, that reordering the reach reports keeps, and that dropping the record of `id` keeps once `id`
owns no scope occurrence: `State.removeOccurrence` drops the record and then leaves the scope occurrences it owns, which
ends where leaving them first and dropping the record last ends, since the record lies outside each of them
(`leaveScope_withoutRecord`); with no record, nothing owns one. -/
theorem removeOccurrence_kept {P : State → Prop} {s : State} {id : OccurrenceId} (formed : WellFormed program s)
    (leave : ∀ t entry, WellFormed program t → entry ∈ t.scopes → entry.occurrence = some id → P t →
      P (t.leaveScope le entry.id))
    (realign : ∀ u v, Realign u v → P u → P v)
    (without : ∀ t, OccurrencesKeyed t.occurrenceMap → (∀ entry ∈ t.scopes, entry.occurrence ≠ some id) → P t →
      P (State.withoutRecord t id))
    (kept : P s) : P (s.removeOccurrence le id) := by
  by_cases absent : id ∉ occurrenceIds s
  · have unowned : ∀ entry ∈ s.scopes, entry.occurrence ≠ some id := fun entry inside owns => by
      obtain ⟨owner, present, named, _⟩ := formed.owned.scopeOwners entry inside id owns
      exact absent (List.mem_map.mpr ⟨owner, present, named⟩)
    rw [removeOccurrence_eq formed.owners,
      List.filter_eq_nil_iff.mpr fun entry inside owns => unowned entry inside (by simpa using owns), List.mergeSort_nil]
    exact without s formed.distinct.occurrencesKeyed unowned kept
  obtain ⟨record, member, rfl⟩ := List.mem_map.mp (Classical.not_not.mp absent)
  have leaves : ∀ (owned : List ScopeOccurrence) (t : State), WellFormed program t → record ∈ t.occurrences →
      owned.Nodup → (∀ entry ∈ owned, entry ∈ t.scopes ∧ entry.parent = some record.scope ∧
        entry.occurrence = some record.id) → (∀ entry ∈ t.scopes, entry.occurrence = some record.id → entry ∈ owned) →
      P t → Realign (owned.foldl (fun state entry => state.leaveScope le entry.id) (State.withoutRecord t record.id))
        (State.withoutRecord (owned.foldl (fun state entry => state.leaveScope le entry.id) t) record.id) ∧
        P (owned.foldl (fun state entry => state.leaveScope le entry.id) t) ∧
        ∀ entry ∈ (owned.foldl (fun state entry => state.leaveScope le entry.id) t).scopes,
          entry.occurrence ≠ some record.id := by
    intro owned
    induction owned with
    | nil =>
      intro t _ _ _ _ unowned kept
      exact ⟨.refl _, kept, fun entry inside owns => by simpa using unowned entry inside owns⟩
    | cons first rest ih =>
      intro t formed member nodup placed unowned kept
      obtain ⟨firstMember, firstLink, firstOwned⟩ := placed first (List.mem_cons_self ..)
      have present : first.id ∈ scopeIds t := List.mem_map.mpr ⟨first, firstMember, rfl⟩
      have notRoot : first.id ≠ State.root := fun same => by
        simp [(formed.rooted.2.1 first firstMember).mpr same] at firstLink
      have left := leaveScope_left (le := le) formed present
      have outside : ¬ Within t record.scope first.id := parent_not_within formed firstMember firstLink
      have apart : ∀ occurrence ∈ t.occurrences, occurrence.id = record.id → occurrence.scope ∉ t.subtree le first.id :=
        fun occurrence inside same within => by
          rw [nodup_map_eq formed.distinct.occurrences inside member same] at within
          exact outside ((subtree_iff formed present _).mp within)
      have restPlaced : ∀ entry ∈ rest, entry ∈ (t.leaveScope le first.id).scopes ∧ entry.parent = some record.scope ∧
          entry.occurrence = some record.id := fun entry inside => by
        obtain ⟨entryMember, entryLink, entryOwned⟩ := placed entry (List.mem_cons_of_mem _ inside)
        have other : entry.id ≠ first.id := fun same =>
          (List.nodup_cons.mp nodup).1 (scope_unique formed.distinct entryMember firstMember same ▸ inside)
        exact ⟨(left.scopes entry).mpr ⟨entryMember,
          sibling_outside formed firstMember entryMember firstLink entryLink other⟩, entryLink, entryOwned⟩
      have restUnowned : ∀ entry ∈ (t.leaveScope le first.id).scopes, entry.occurrence = some record.id → entry ∈ rest :=
        fun entry inside owns => by
          obtain ⟨old, away⟩ := (left.scopes entry).mp inside
          rcases List.mem_cons.mp (unowned entry old owns) with rfl | later
          · exact absurd (.refl _) away
          · exact later
      obtain ⟨commutes, kept, none⟩ := ih (t.leaveScope le first.id)
        (left.wellFormed formed present notRoot (leaveScope_busy formed.busy formed.tokensIn formed.rangeKeyed first.id) (leaveScope_busyCompact formed.busyCompact formed.rangeKeyed first.id)
        (leaveScope_indexes formed.indexes first.id) (leaveScope_indexed formed.holders first.id) (leaveScope_registry formed.registryCompact first.id) (leaveScope_retainedIn formed.retainedIn first.id) (leaveScope_tokensIn formed.tokensIn first.id)
        (leaveScope_owners formed.rangeKeyed formed.owners first.id)
        (leaveScope_attached formed.rangeKeyed formed.attached first.id)
        (leaveScope_elements formed.rangeKeyed formed.elements first.id) (leaveScope_resumes formed.resumes first.id)
        (leaveScope_reach formed.reach formed.tokensIn formed.rangeKeyed first.id)
        (leaveScope_called formed.called formed.rangeKeyed first.id)
        (leaveScope_refs formed.refs formed.distinct.apart le first.id) (leaveScope_triggers formed.triggers first.id))
        ((left.occurrences record).mpr ⟨member, outside⟩) (List.nodup_cons.mp nodup).2 restPlaced restUnowned
        (leave t first formed firstMember firstOwned kept)
      simp only [List.foldl_cons]
      exact ⟨(leaveAll_realign rest (leaveScope_withoutRecord t record.id first.id apart
        (fun found at_ => by
          rw [record_found formed member at_]; exact leaveScope_instanceOf formed present member outside)
          formed.rangeKeyed)).trans commutes, kept, none⟩
  have scopesNodup : s.scopes.Nodup :=
    List.Pairwise.of_map (R := (· ≠ ·)) (S := (· ≠ ·)) (·.id) (fun _ _ apart same => apart (congrArg _ same))
      formed.distinct.scopes
  obtain ⟨commutes, kept, none⟩ := leaves
    ((s.scopes.filter (·.occurrence == some record.id)).mergeSort fun a b => le a.position b.position) s formed member
    ((List.mergeSort_perm _ _).nodup_iff.mpr (scopesNodup.sublist List.filter_sublist)) (fun entry inside => by
      obtain ⟨entryMember, owns⟩ := List.mem_filter.mp (List.mem_mergeSort.mp inside)
      have owned : entry.occurrence = some record.id := by simpa using owns
      exact ⟨entryMember, formed.ownedBelow entry entryMember record member owned, owned⟩)
    (fun entry inside owns => List.mem_mergeSort.mpr (List.mem_filter.mpr ⟨inside, by simpa using owns⟩)) kept
  rw [removeOccurrence_eq formed.owners]
  exact realign _ _ commutes.symm (without _ (leaveAll_occurrencesKeyed _ s formed.distinct.occurrencesKeyed) none kept)

/-! ## Cancelling an occurrence -/

/-- `State.disarm` keeps a state well-formed: an item attached to the host holds its reservation alone, and a
reservation hosts no item and owns no scope occurrence, so what stays refers only to occurrences that stay. -/
theorem disarm_wellFormed {s : State} (formed : WellFormed program s) (host : OccurrenceId) : WellFormed program (s.disarm host) := by
  have busy := disarm_busy formed.busy formed.rangeKeyed formed.attached host
  have busyCompact := disarm_busyCompact formed.busyCompact formed.rangeKeyed formed.attached host
  have reach := disarm_reach formed.reach formed.rangeKeyed formed.attached host
  have attached := disarm_attached formed.rangeKeyed formed.attached host
  have elements := disarm_elements formed.rangeKeyed formed.attached formed.elements host
  have refs := disarm_refs formed.refs formed.distinct.apart host
  rw [disarm_eq formed.rangeKeyed formed.attached] at busy busyCompact reach attached elements refs ⊢
  refine Prunes.wellFormed formed {
      scopeMap := rfl, scopeOrdinals := rfl, instances := instanceOf_congr rfl rfl,
      occurrencesSub := OccurrencesSub.filter _ _, occurrences := occurrenceList_filter_val_sublist _ _, items := ItemsSub.filter _ _, ordinals := fun occurrence member => getD_filter_keep fun _ => ?_, tokens := rfl,
      signals := rfl, variables := rfl, activations := rfl, occurrenceGrows := .refl _, journal := rfl, transitions := rfl, started := rfl,
      status := rfl, failure := rfl, slots := rfl, issued := rfl, issuing := rfl, issueNext := rfl, waited := fun item member occurrence inside link => ?_,
      owners := fun entry _ occurrence inside owned => ?_ } busy busyCompact attached elements reach refs
  · obtain ⟨present, kept⟩ := mem_occurrenceList_filter_val.mp member
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, Bool.and_eq_true, beq_iff_eq]
    rintro other held ⟨⟨same, unbegun⟩, attached⟩
    rw [nodup_map_eq formed.distinct.occurrences held present same] at unbegun attached
    simp only [unbegun, List.any_filter, Bool.false_or, Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false,
        Bool.and_eq_true, beq_iff_eq, not_and] at kept
    simp only [List.any_filter, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at attached
    obtain ⟨item, inside, hung, named⟩ := attached
    exact kept item inside hung named
  · obtain ⟨old, unattached⟩ := mem_itemList_filter_val.mp (member)
    replace old := old
    refine mem_occurrenceList_filter_val.mpr ⟨inside, ?_⟩
    cases begunFlag : occurrence.begun
    · rcases link with waits | hangs
      · rw [Bool.false_or, Bool.not_eq_true', List.any_eq_false]
        intro reserving held same
        obtain ⟨heldOld, attached⟩ := List.mem_filter.mp held
        have named : occurrence.id = reserving.id.occurrence := by simp only [beq_iff_eq] at same; simp only [same]
        have equal := formed.claimed.attached reserving heldOld (by simp only [beq_iff_eq] at attached; simp only [attached,
            Option.isSome_some])
          ⟨occurrence, inside, named, begunFlag⟩ item old (by rw [← waits, named])
        subst equal
        simp only [beq_iff_eq, bne_iff_ne, ne_eq] at attached unattached
        exact unattached attached
      · obtain ⟨found, held, named, rest⟩ := formed.owned.attachments item old _ hangs
        rw [nodup_map_eq formed.distinct.occurrences held inside named] at rest
        simp only [rest.1, Bool.true_eq_false] at begunFlag
    · simp only [List.any_filter, Bool.true_or]
  · obtain ⟨found, held, named, begunFlag⟩ := formed.owned.scopeOwners entry (by simpa only using ‹entry ∈ _›) _ owned
    rw [nodup_map_eq formed.distinct.occurrences held inside named] at begunFlag
    exact mem_occurrenceList_filter_val.mpr ⟨inside, by simp only [begunFlag, List.any_filter, Bool.true_or]⟩

/-- Withdrawing the items inside scope occurrences keeps a state well-formed and its occurrences. -/
theorem withdrawAll : ∀ (scopes : List ScopeOccurrence) (t : State), WellFormed program t →
    WellFormed program (scopes.foldl (fun state entry => state.withdrawInside entry.id) t) ∧
      ItemsSub (scopes.foldl (fun state entry => state.withdrawInside entry.id) t).openItems t.openItems ∧
      (scopes.foldl (fun state entry => state.withdrawInside entry.id) t).occurrences = t.occurrences
  | [], _, formed => ⟨formed, ItemsSub.refl _, rfl⟩
  | first :: rest, t, formed => by
    simp only [List.foldl_cons]
    have step : WellFormed program (t.withdrawInside first.id) := by
      rw [withdrawInside_eq]
      exact formed.narrow {
          scopeMap := rfl, scopeOrdinals := rfl, occurrenceMap := rfl, activations := rfl, occurrenceOrdinals := rfl,
          instances := instanceOf_congr rfl rfl, recorded := id, items := .filter _, tokens := .refl _,
          signals := .refl _, starts := fun _ => id, slots := .same rfl, issued := rfl, issuing := rfl, issueNext := rfl,
          attached := fun _ => by
            have a := withdrawInside_attached formed.rangeKeyed formed.attached first.id
            rw [withdrawInside_eq] at a; exact a,
          elements := fun _ => by
            have a := withdrawInside_elements formed.rangeKeyed formed.elements first.id
            rw [withdrawInside_eq] at a; exact a } rfl formed.startedOnce
        (by have b := withdrawInside_busy formed.busy formed.rangeKeyed first.id; rw [withdrawInside_eq] at b; exact b) (by have c := withdrawInside_busyCompact formed.busyCompact formed.rangeKeyed first.id; rw [withdrawInside_eq] at c; exact c)
        (by have r := withdrawInside_reach formed.reach formed.rangeKeyed first.id; rw [withdrawInside_eq] at r; exact r)
    obtain ⟨kept, fewer, same⟩ := withdrawAll rest _ step
    refine ⟨kept, ItemsSub.trans ?_ fewer, same.trans ?_⟩
    · rw [withdrawInside_eq]
      exact ItemsSub.filter _ _
    · rw [withdrawInside_eq]

/-- Journalling end and cancelled facts keeps a state well-formed. -/
theorem draftEnds_wellFormed {s : State} (formed : WellFormed program s) (ended : List (OccurrenceKey × Terminal))
    (cancelled : List Occurrence) : WellFormed program { s with draft := { s.draft with ended, cancelled } } :=
  formed.narrow {
      scopeMap := rfl, scopeOrdinals := rfl, occurrenceMap := rfl, activations := rfl, occurrenceOrdinals := rfl, instances := instanceOf_congr rfl rfl,
      recorded := id, items := .refl _, tokens := .refl _, signals := .refl _, starts := fun _ => id,
      slots := .same rfl, issued := rfl, issuing := rfl, issueNext := rfl }
    rfl formed.startedOnce (formed.busy.frame rfl (busyScopes_congr rfl rfl rfl rfl rfl)) formed.busyCompact (formed.reach.kept rfl rfl rfl rfl rfl rfl)

/-- Marking an occurrence whose end listeners raised keeps a state well-formed: no invariant reads `State.endRaised`. -/
theorem markEndRaised_wellFormed {s : State} (formed : WellFormed program s) (occurrence : OccurrenceId) :
    WellFormed program (s.markEndRaised occurrence) := by
  rw [markEndRaised_eq]
  exact formed.narrow {
      scopeMap := rfl, scopeOrdinals := rfl, occurrenceMap := rfl, activations := rfl, occurrenceOrdinals := rfl, instances := instanceOf_congr rfl rfl,
      recorded := id, items := .refl _, tokens := .refl _, signals := .refl _, starts := fun _ => id,
      slots := .same rfl, issued := rfl, issuing := rfl, issueNext := rfl }
    rfl formed.startedOnce (formed.busy.frame rfl (busyScopes_congr rfl rfl rfl rfl rfl)) formed.busyCompact (formed.reach.kept rfl rfl rfl rfl rfl rfl)

/-- Rewriting the removed frames keeps a state well-formed: no invariant reads `Draft.frames`. -/
theorem rewriteFrames_wellFormed {s : State} (formed : WellFormed program s) (chain : List RemovedFrame) :
    WellFormed program (s.rewriteFrames chain) := by
  rw [rewriteFrames_eq]
  exact formed.narrow {
      scopeMap := rfl, scopeOrdinals := rfl, occurrenceMap := rfl, activations := rfl, occurrenceOrdinals := rfl, instances := instanceOf_congr rfl rfl,
      recorded := id, items := .refl _, tokens := .refl _, signals := .refl _, starts := fun _ => id,
      slots := .same rfl, issued := rfl, issuing := rfl, issueNext := rfl }
    rfl formed.startedOnce (formed.busy.frame rfl (busyScopes_congr rfl rfl rfl rfl rfl)) formed.busyCompact (formed.reach.kept rfl rfl rfl rfl rfl rfl)

/-- Cancelling an occurrence keeps a state well-formed: its items and the subscriptions on it are withdrawn first, so
its record goes with nothing left waiting for it or hanging on it. -/
theorem cancel_wellFormed {s : State} (formed : WellFormed program s) (id : OccurrenceId) : WellFormed program (s.cancelOccurrence le id) := by
  cases found : s.occurrence? id with
  | none =>
    rw [cancelOccurrence_absent found]
    exact formed
  | some occurrence =>
    obtain ⟨member, named⟩ := occurrence?_some found
    obtain ⟨ended, cancelled, cancels⟩ := cancelOccurrence_some found
    subst named
    have closed := closeOwnItems_wellFormed formed occurrence.id
    obtain ⟨withdrawn, fewer, same⟩ := withdrawAll _ _ (disarm_wellFormed closed occurrence.id)
    rw [← withdrawOccurrence_eq formed.owners] at withdrawn fewer same
    have stays : occurrence ∈ (s.withdrawOccurrence occurrence.id).occurrences := by
      rw [same, disarm_eq closed.rangeKeyed closed.attached]
      refine mem_occurrenceList_filter_val.mpr ⟨by rw [closeOwnItems_def]; exact member, ?_⟩
      cases begunFlag : occurrence.begun
      · rw [Bool.false_or, Bool.not_eq_true', List.any_eq_false]
        intro reserving held _
        obtain ⟨heldOld, attached⟩ := List.mem_filter.mp held
        obtain ⟨host, hosted, hostNamed, rest⟩ := closed.owned.attachments reserving heldOld _ (by simpa only [beq_iff_eq] using attached)
        rw [closeOwnItems_def] at hosted
        rw [nodup_map_eq formed.distinct.occurrences hosted member hostNamed] at rest
        simp only [rest.1, Bool.true_eq_false] at begunFlag
      · simp only [List.any_filter, Bool.true_or]
    have free : ∀ item ∈ itemList (s.withdrawOccurrence occurrence.id).openItems,
        item.id.occurrence ≠ occurrence.id ∧ item.attachedTo ≠ some occurrence.id := fun item inside => by
      have disarmed := fewer.items inside
      rw [disarm_eq closed.rangeKeyed closed.attached] at disarmed
      obtain ⟨closedItem, unattached⟩ := mem_itemList_filter_val.mp (disarmed)
      rw [closeOwnItems_eq _ _ formed.distinct.items] at closedItem
      obtain ⟨_, own⟩ := mem_itemList_filter_val.mp closedItem
      exact ⟨by simpa only [ne_eq, bne_iff_ne] using own, by simpa only [ne_eq, bne_iff_ne] using unattached⟩
    rw [cancels]
    exact draftEnds_wellFormed (removeOccurrence_wellFormed withdrawn stays free).1 ended cancelled

/-! ## What removal shrinks -/

private theorem leaveScope_shrinks (s : State) (scope : ScopeOccurrenceId) :
    (s.leaveScope le scope).scopes.Sublist s.scopes ∧ (s.leaveScope le scope).nextOrder = s.nextOrder := by
  obtain ⟨fewer, same⟩ := clearInside_shrinks s scope []
  exact ⟨(leaveScope_scopes_sublist s scope).trans fewer, by rw [(leaveScope_eq s scope).1]; exact same⟩

private theorem leaveAll_shrinks : ∀ (scopes : List ScopeOccurrence) (t : State), ScopesKeyed t.scopeMap →
    (scopes.foldl (fun t entry => t.leaveScope le entry.id) t).scopes.Sublist t.scopes ∧
      (scopes.foldl (fun t entry => t.leaveScope le entry.id) t).nextOrder = t.nextOrder ∧
      ScopeGrows t (scopes.foldl (fun t entry => t.leaveScope le entry.id) t)
  | [], _, _ => ⟨.refl _, rfl, .refl _⟩
  | entry :: rest, t, keyed => by
    obtain ⟨fewer, same, grows⟩ := leaveAll_shrinks rest (t.leaveScope le entry.id) (leaveScope_keyed keyed entry.id)
    obtain ⟨fewer', same'⟩ := leaveScope_shrinks t entry.id
    exact ⟨fewer.trans fewer', same.trans same', (leaveScope_grows keyed entry.id).trans grows⟩

private theorem removeOccurrence_shrinks {s : State} (keyed : ScopesKeyed s.scopeMap) (id : OccurrenceId) :
    (s.removeOccurrence le id).scopes.Sublist s.scopes ∧ (s.removeOccurrence le id).nextOrder = s.nextOrder ∧
      ScopeGrows s (s.removeOccurrence le id) := by
  rw [removeOccurrence_def]
  obtain ⟨fewer, same, grows⟩ := leaveAll_shrinks (le := le)
    ((s.ownedBy id).mergeSort fun a b => le a.position b.position) (State.withoutRecord s id)
    (by rw [withoutRecord_scopeMap]; exact keyed)
  have scopes : (State.withoutRecord s id).scopes = s.scopes := by rw [withoutRecord_eq]
  have completion : (State.withoutRecord s id).nextOrder = s.nextOrder := by rw [withoutRecord_eq]
  rw [scopes] at fewer
  exact ⟨fewer, same.trans completion, (ScopeGrows.of_same (t := State.withoutRecord s id)
    (by rw [withoutRecord_eq]) (by rw [withoutRecord_eq]) (by rw [withoutRecord_eq]; exact .refl _)).trans grows⟩

private theorem withdrawAll_shrinks : ∀ (scopes : List ScopeOccurrence) (t : State),
    (scopes.foldl (fun t entry => t.withdrawInside entry.id) t).scopes = t.scopes ∧
      (scopes.foldl (fun t entry => t.withdrawInside entry.id) t).nextOrder = t.nextOrder ∧
      (scopes.foldl (fun t entry => t.withdrawInside entry.id) t).scopeOrdinals = t.scopeOrdinals ∧
      (scopes.foldl (fun t entry => t.withdrawInside entry.id) t).issued = t.issued
  | [], _ => ⟨rfl, rfl, rfl, rfl⟩
  | entry :: rest, t => by
    obtain ⟨scopes, position, ordinals, table⟩ := withdrawAll_shrinks rest (t.withdrawInside entry.id)
    exact ⟨scopes.trans (by simp only [State.scopes, withdrawInside_eq]), position.trans (by simp only [withdrawInside_eq]),
      ordinals.trans (by simp only [withdrawInside_eq]), table.trans (by simp only [withdrawInside_eq])⟩

/-- What withdrawing items keeps of `before` in `after`: every open item of `after` was one of `before`, and the scope
occurrences, the occurrences, the instance, the counters, the issue table, the queues, the slots, the transitions and
the draft stay. -/
structure ItemsWithdrawn (before after : State) : Prop where
  items : ∀ item ∈ itemList after.openItems, item ∈ itemList before.openItems
  scopeMap : after.scopeMap = before.scopeMap
  occurrenceMap : after.occurrenceMap = before.occurrenceMap
  instanceId : after.instanceId = before.instanceId
  activations : after.activations = before.activations
  scopeOrdinals : after.scopeOrdinals = before.scopeOrdinals
  occurrenceOrdinals : after.occurrenceOrdinals = before.occurrenceOrdinals
  issued : after.issued = before.issued
  batchSignals : after.batchSignals = before.batchSignals
  queuedSignals : after.queuedSignals = before.queuedSignals
  batchTokens : after.batchTokens = before.batchTokens
  queuedTokens : after.queuedTokens = before.queuedTokens
  slots : after.slots = before.slots
  transitions : after.transitions = before.transitions
  offerRounds : after.offerRounds = before.offerRounds := by rfl
  draft : after.draft = before.draft
  writes : after.writes = before.writes

theorem ItemsWithdrawn.trans {a b c : State} (first : ItemsWithdrawn a b) (second : ItemsWithdrawn b c) :
    ItemsWithdrawn a c where
  items item inside := first.items item (second.items item inside)
  scopeMap := second.scopeMap.trans first.scopeMap
  occurrenceMap := second.occurrenceMap.trans first.occurrenceMap
  instanceId := second.instanceId.trans first.instanceId
  activations := second.activations.trans first.activations
  scopeOrdinals := second.scopeOrdinals.trans first.scopeOrdinals
  occurrenceOrdinals := second.occurrenceOrdinals.trans first.occurrenceOrdinals
  issued := second.issued.trans first.issued
  batchSignals := second.batchSignals.trans first.batchSignals
  queuedSignals := second.queuedSignals.trans first.queuedSignals
  batchTokens := second.batchTokens.trans first.batchTokens
  queuedTokens := second.queuedTokens.trans first.queuedTokens
  slots := second.slots.trans first.slots
  transitions := second.transitions.trans first.transitions
  offerRounds := second.offerRounds.trans first.offerRounds
  draft := second.draft.trans first.draft
  writes := second.writes.trans first.writes

theorem ItemsWithdrawn.refl (t : State) : ItemsWithdrawn t t :=
  ⟨fun _ inside => inside, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ItemsWithdrawn.scopes {before after : State} (kept : ItemsWithdrawn before after) : after.scopes = before.scopes :=
  scopes_congr kept.scopeMap

theorem ItemsWithdrawn.occurrences {before after : State} (kept : ItemsWithdrawn before after) :
    after.occurrences = before.occurrences :=
  occurrences_congr kept.occurrenceMap

theorem ItemsWithdrawn.allSignals {before after : State} (kept : ItemsWithdrawn before after) :
    allSignals after = allSignals before := by
  rw [Kernel.Laws.State.allSignals, Kernel.Laws.State.allSignals, kept.batchSignals, kept.queuedSignals]

theorem ItemsWithdrawn.allQueuedTokens {before after : State} (kept : ItemsWithdrawn before after) :
    allQueuedTokens after = allQueuedTokens before := by
  rw [Kernel.Laws.State.allQueuedTokens, Kernel.Laws.State.allQueuedTokens, kept.batchTokens, kept.queuedTokens]

theorem withdrawInside_withdrawn (t : State) (scope : ScopeOccurrenceId) : ItemsWithdrawn t (t.withdrawInside scope) := by
  rw [withdrawInside_eq]
  refine ⟨fun _ inside => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨k, found⟩ := mem_itemList.mp inside
  exact mem_itemList.mpr ⟨k, ItemsSub.filter _ _ k _ found⟩

/-- Withdrawing the items inside scope occurrences keeps what `ItemsWithdrawn` names. -/
theorem withdrawAll_kept : ∀ (scopes : List ScopeOccurrence) (t : State),
    ItemsWithdrawn t (scopes.foldl (fun t entry => t.withdrawInside entry.id) t)
  | [], t => .refl t
  | entry :: rest, t => (withdrawInside_withdrawn t entry.id).trans (withdrawAll_kept rest (t.withdrawInside entry.id))

/-- Withdrawing an occurrence's items keeps the scope occurrences and the slots, and drops occurrences only. -/
theorem withdrawOccurrence_kept (s : State) (id : OccurrenceId) :
    (∀ o ∈ (s.withdrawOccurrence id).occurrences, o ∈ s.occurrences) ∧ (s.withdrawOccurrence id).scopes = s.scopes ∧
      (s.withdrawOccurrence id).slots = s.slots := by
  have kept := withdrawAll_kept (s.ownedBy id) ((s.closeOwnItems id).disarm id)
  have within := fun o (inside : o ∈ ((s.closeOwnItems id).disarm id).occurrences) =>
    (disarm_occurrences _ id).subset inside
  rw [withdrawOccurrence_def, kept.occurrences, kept.scopes, kept.slots, disarm_def,
    closeOwnItems_def]
  rw [disarm_def, closeOwnItems_def] at within
  exact ⟨within, rfl, rfl⟩

/-- The removal operations drop scope occurrences, take no position and keep every scope occurrence key issued. -/
theorem removal_shrinks {s : State} (keyed : ScopesKeyed s.scopeMap) :
    (∀ scope keep, (s.clearInside le scope keep).scopes.Sublist s.scopes ∧
      (s.clearInside le scope keep).nextOrder = s.nextOrder ∧ ScopeGrows s (s.clearInside le scope keep)) ∧
    (∀ scope, (s.leaveScope le scope).scopes.Sublist s.scopes ∧ (s.leaveScope le scope).nextOrder = s.nextOrder ∧
      ScopeGrows s (s.leaveScope le scope)) ∧
    (∀ id, (s.removeOccurrence le id).scopes.Sublist s.scopes ∧ (s.removeOccurrence le id).nextOrder = s.nextOrder ∧
      ScopeGrows s (s.removeOccurrence le id)) ∧
    ∀ id, (s.cancelOccurrence le id).scopes.Sublist s.scopes ∧ (s.cancelOccurrence le id).nextOrder = s.nextOrder ∧
      ScopeGrows s (s.cancelOccurrence le id) := by
  refine ⟨fun scope keep => ⟨(clearInside_shrinks s scope keep).1, (clearInside_shrinks s scope keep).2,
      clearInside_grows keyed scope keep⟩,
    fun scope => ⟨(leaveScope_shrinks s scope).1, (leaveScope_shrinks s scope).2, leaveScope_grows keyed scope⟩,
    removeOccurrence_shrinks keyed, fun id => ?_⟩
  cases found : s.occurrence? id with
  | none => rw [cancelOccurrence_absent found]; exact ⟨.refl _, rfl, .refl _⟩
  | some occurrence =>
    obtain ⟨_, _, cancels⟩ := cancelOccurrence_some found
    obtain ⟨fewer, same, grows⟩ := removeOccurrence_shrinks (s := s.withdrawOccurrence id) (by
      rw [withdrawOccurrence_def, (withdrawAll_kept _ _).scopeMap, disarm_def, closeOwnItems_def]; exact keyed) id
    obtain ⟨scopes, position, ordinals, table⟩ := withdrawAll_shrinks (s.ownedBy id) ((s.closeOwnItems id).disarm id)
    rw [← withdrawOccurrence_def, disarm_def, closeOwnItems_def] at scopes position ordinals table
    rw [cancels]
    exact ⟨fewer.trans (scopes ▸ .refl _), same.trans position,
      (ScopeGrows.of_same (congrArg (List.map ScopeOccurrence.id) scopes) ordinals (.of_eq table)).trans grows⟩

end Kernel.Laws.State
