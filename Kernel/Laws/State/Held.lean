module

public import Kernel.Laws.State.Bodied
public import Kernel.Laws.State.Triggers

/-! # A held occurrence is begun (K5a's held-record creation law)

`HeldBegun`: every occurrence standing under the key of a held entry (`FeatureSlots.held`) is begun. So a reservation,
whose record is unbegun, is never held, and a begin takes a key no held entry has (`begin_unheld`): a reservation's by
this form, a fresh one because every held key was issued (`WellFormed`'s `RenameCovered.held`). That is the absence fact
under which the one writer of a held entry, `State.hold` in an arrival hook, adds exactly one entry
(`Laws.State.putHeld_size`). It is stated apart from `WellFormed`, whose clause on held entries places them by key and
issue only, never by whether the record is begun.

One law per writer family of the state operations; a held entry's writer runs only in a hook, where the hook contract
of `Laws.Step.Held` asks for it, and the commit's renaming is `Laws.Step.Held`'s.
-/

@[expose] public section

namespace Kernel.Laws.State

variable {program : Program} {le : Issue → Issue → Bool}

/-- **The held-record creation law's invariant**: an occurrence standing under a held entry's key is begun. -/
def HeldBegun (s : State) : Prop :=
  ∀ entry ∈ s.slots.held, ∀ occurrence ∈ s.occurrences, occurrence.id = entry.occurrence → occurrence.begun = true

/-- **The absence fact of a begin**: `State.beginOccurrence` of a request whose reservation, if any, stands unbegun, in a
scope occurrence that stands, begins an occurrence no held entry names: a reservation is unbegun, so unheld under
`HeldBegun`, and a fresh key was never issued, while every held key was. -/
theorem begin_unheld {s : State} (formed : WellFormed program s) (held : HeldBegun s) {request : BeginRequest}
    (role : ActivationRole) (sourceType : String) (stands : request.scope ∈ standingKeys s)
    (unbegun : ∀ id, request.reserved = some id → ∀ occurrence ∈ s.occurrences, occurrence.id = id →
      occurrence.begun = false) :
    (s.beginOccurrence request role sourceType).1.slots.heldMap[(s.beginOccurrence request role sourceType).2.id]? =
      none := by
  have begins := beginOccurrence_begins (state := s) request (fun _ => formed.distinct.occurrencesKeyed) role sourceType
  rw [begins.slots]
  cases found : s.slots.heldMap[(s.beginOccurrence request role sourceType).2.id]? with
  | none => rfl
  | some entry =>
    exfalso
    have issued := (formed.covered.held _ entry found).2.2
    rcases begins.source with ⟨reserved, facts⟩ | ⟨_, rekeyed⟩ | fresh
    · have entry : ({ occurrence := (s.beginOccurrence request role sourceType).2.id, scope := entry.scope } : Held) ∈
          s.slots.held := mem_heldList.mpr (by rw [found]; rfl)
      have begun := held _ entry reserved facts.member facts.id.symm
      rw [unbegun reserved.id facts.named reserved facts.member rfl] at begun
      cases begun
    · exact rekeyed.fresh formed.issuer stands issued
    · exact fresh.fresh formed.issuer stands issued

/-! ## The frame -/

/-- A change that keeps a subset of the held entries keeps the form while each occurrence it leaves is begun, or stood
before under its identity no more begun, or is held under no entry it keeps. -/
theorem HeldBegun.frame {s t : State} (held : HeldBegun s)
    (entries : ∀ entry ∈ t.slots.held, entry ∈ s.slots.held)
    (occurrences : ∀ occurrence ∈ t.occurrences, occurrence.begun = true ∨
      (∃ old ∈ s.occurrences, old.id = occurrence.id ∧ old.begun = occurrence.begun) ∨
        ∀ entry ∈ t.slots.held, entry.occurrence ≠ occurrence.id) : HeldBegun t := by
  intro entry member occurrence present named
  rcases occurrences occurrence present with begun | ⟨old, was, same, begun⟩ | unheld
  · exact begun
  · rw [← begun]
    exact held entry (entries entry member) old was (same.trans named)
  · exact absurd named (unheld entry member).symm

/-- A change that keeps a subset of the held entries and of the occurrences keeps the form. -/
theorem HeldBegun.sub {s t : State} (held : HeldBegun s) (entries : ∀ entry ∈ t.slots.held, entry ∈ s.slots.held)
    (occurrences : ∀ occurrence ∈ t.occurrences, occurrence ∈ s.occurrences) : HeldBegun t :=
  held.frame entries fun occurrence present => .inr (.inl ⟨occurrence, occurrences occurrence present, rfl, rfl⟩)

/-- A change of neither the slots nor the occurrences keeps the form. -/
theorem HeldBegun.same {s t : State} (held : HeldBegun s) (slots : t.slots = s.slots)
    (occurrences : t.occurrenceMap = s.occurrenceMap) : HeldBegun t :=
  held.sub (fun _ member => slots ▸ member) fun _ present => by
    rw [occurrences_congr occurrences] at present; exact present

/-- A held entry of a narrower slot set was held before. -/
theorem SlotsWithin.heldEntries {s t : State} (slots : SlotsWithin s t) : ∀ entry ∈ t.slots.held, entry ∈ s.slots.held :=
  fun _ member => by
    obtain ⟨v, found, same⟩ := Option.map_eq_some_iff.mp (mem_heldList.mp member)
    exact mem_heldList.mpr (by rw [slots.held _ _ found]; exact congrArg some same)

/-! ## Clearing, leaving and removing -/

/-- **Removal by range** (`State.clearInside`) drops held entries and occurrences only. -/
theorem clearInside_heldBegun {s : State} (formed : WellFormed program s) {scope : ScopeOccurrenceId}
    (present : scope ∈ scopeIds s) (keep : List OccurrenceId) (held : HeldBegun s) :
    HeldBegun (s.clearInside le scope keep) :=
  have cleared := clearInside_cleared (le := le) formed present keep
  held.sub cleared.slots.heldEntries fun occurrence inside => ((cleared.occurrences occurrence).mp inside).1

/-- Leaving a scope occurrence (`State.leaveScope`), as clearing it. -/
theorem leaveScope_heldBegun {s : State} (formed : WellFormed program s) {scope : ScopeOccurrenceId}
    (present : scope ∈ scopeIds s) (held : HeldBegun s) : HeldBegun (s.leaveScope le scope) :=
  have left := leaveScope_left (le := le) formed present
  held.sub left.slots.heldEntries fun occurrence inside => ((left.occurrences occurrence).mp inside).1

/-- An instance end (`Step.endInstance`): the instance root cleared, its status and failure recorded. -/
theorem clearRoot_heldBegun {s : State} (formed : WellFormed program s) (held : HeldBegun s)
    (status : InstanceStatus) (failure : Option InstanceFailure) :
    HeldBegun { s.clearInside le State.root with status, failure } :=
  (clearInside_heldBegun formed formed.rooted.1 [] held).same rfl rfl

/-- **Removing an occurrence** (`State.removeOccurrence`): leaving the scope occurrences it owns, then dropping its
record. -/
theorem removeOccurrence_heldBegun {s : State} (formed : WellFormed program s) (held : HeldBegun s)
    (id : OccurrenceId) : HeldBegun (s.removeOccurrence le id) :=
  removeOccurrence_kept (le := le) (P := HeldBegun) formed
    (fun t entry formed member _ kept => leaveScope_heldBegun formed (List.mem_map.mpr ⟨entry, member, rfl⟩) kept)
    (fun _ _ aligned kept => by
      obtain ⟨_, _, made⟩ := aligned
      subst made
      exact kept.same rfl rfl)
    (fun t _ _ kept => kept.sub (fun _ member => by rw [withoutRecord_eq] at member; exact member)
      fun _ inside => (withoutRecord_occurrences_sublist t id).subset inside)
    held

/-- **Cancelling an occurrence** (`State.cancelOccurrence`): its items withdrawn, then its record removed and its end
journalled. -/
theorem cancelOccurrence_heldBegun {s : State} (formed : WellFormed program s) (held : HeldBegun s)
    (id : OccurrenceId) : HeldBegun (s.cancelOccurrence le id) := by
  cases found : s.occurrence? id with
  | none => rw [cancelOccurrence_absent found]; exact held
  | some occurrence =>
    obtain ⟨ended, cancelled, cancels⟩ := cancelOccurrence_some (le := le) found
    rw [cancels]
    have closed := closeOwnItems_wellFormed formed id
    have withdrawn := (withdrawAll (((s.closeOwnItems id).disarm id).scopes.filter (·.occurrence == some id)) _
      (disarm_wellFormed closed id)).1
    rw [← withdrawOccurrence_eq formed.owners] at withdrawn
    obtain ⟨within, -, slots⟩ := withdrawOccurrence_kept s id
    exact (removeOccurrence_heldBegun withdrawn (held.sub (fun _ member => slots ▸ member) within) id).same rfl rfl

/-! ## Records put -/

/-- **Beginning a request** (`State.beginOccurrence`): the begun occurrence is begun, the others stood before. -/
theorem begin_heldBegun {s : State} (keyed : OccurrencesKeyed s.occurrenceMap) (held : HeldBegun s)
    (request : BeginRequest) (role : ActivationRole) (sourceType : String) :
    HeldBegun (s.beginOccurrence request role sourceType).1 := by
  have begins := beginOccurrence_begins (state := s) request (fun _ => keyed) role sourceType
  refine held.frame (fun _ member => begins.slots ▸ member) fun occurrence present => ?_
  rw [occurrences_eq, begins.occurrenceMap] at present
  rcases mem_occurrenceList_insert_sub present with old | begun
  · exact .inr (.inl ⟨occurrence, (mem_occurrenceList_filter_val.mp old).1, rfl, rfl⟩)
  · exact .inl (begun ▸ begins.isBegun)

/-- **A reservation** (`State.reserve`) in a scope occurrence that stands: its key was never issued, while every held
key was. -/
theorem reserve_heldBegun {s : State} (formed : WellFormed program s) (held : HeldBegun s) (element : ElementId)
    {scope : ScopeOccurrenceId} (stands : scope ∈ standingKeys s) : HeldBegun (s.reserve element scope).1 := by
  have reserves := reserve_reserves s element scope
  have slots := reserve_slots s element scope
  refine held.frame (fun _ member => slots ▸ member) fun occurrence present => ?_
  rcases reserves.mem_occurrences present with old | made
  · exact .inr (.inl ⟨occurrence, old, rfl, rfl⟩)
  · refine .inr (.inr fun entry member same => ?_)
    apply reserves.fresh formed.issuer (by rw [reserves.placed]; exact stands)
    rw [made] at same
    rw [← same]
    obtain ⟨v, found, _⟩ := Option.map_eq_some_iff.mp (mem_heldList.mp (slots ▸ member))
    exact (formed.covered.held _ _ found).2.2

/-- **Starting a reservation** (`State.startReserved`) puts it, begun, under its identity. -/
theorem startReserved_heldBegun {s : State} (held : HeldBegun s) {occurrence : Occurrence}
    (sourceType : String) : HeldBegun (s.startReserved occurrence sourceType).1 := by
  cases unbegun : occurrence.begun
  · have starts := startReserved_starts s sourceType unbegun
    refine held.frame (fun _ inside => starts.slots ▸ inside) fun o present => ?_
    rcases starts.mem_occurrences present with old | made
    · exact .inr (.inl ⟨o, old, rfl, rfl⟩)
    · exact .inl (by rw [made])
  · rw [startReserved_begun s sourceType unbegun]; exact held

/-- Closing an occurrence's own items (`State.closeOwnItems`) touches neither the records nor the slots. -/
theorem closeOwnItems_heldBegun {s : State} (held : HeldBegun s) (id : OccurrenceId) :
    HeldBegun (s.closeOwnItems id) := by
  rw [closeOwnItems_def]; exact held.same rfl rfl

/-- Journalling an end (`State.recordEnd`) touches neither the records nor the slots. -/
theorem recordEnd_heldBegun {s : State} (held : HeldBegun s) (key : OccurrenceKey) (terminal : Terminal) :
    HeldBegun (s.recordEnd key terminal) := by
  rw [recordEnd_eq]; exact held.same rfl rfl

/-- A start's fresh instance holds no occurrence. -/
theorem initial_heldBegun (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    HeldBegun (State.initial instanceId variables businessKey) := by
  intro entry member
  simp [initial_eq, held_eq, mem_heldList] at member

/-! ## Withdrawing held entries -/

/-- The held entries inside `scope`, read by key range, are the filter of all of them, for keyed held entries. -/
theorem heldInside_eq {s : State} (keyed : HeldKeyed s.slots.heldMap) (scope : ScopeOccurrenceId) :
    s.heldInside scope = (heldList s.slots.heldMap).filter fun held => (s.inside scope).contains held.scope := by
  rw [heldInside_def, heldWithin_eq, insideHas_inside, List.filter_filter]
  refine List.filter_congr fun held listed => ?_
  cases member : (s.inside scope).contains held.scope
  · simp
  · obtain ⟨v, found, same⟩ := Option.map_eq_some_iff.mp (mem_heldList.mp listed)
    have keyedAt : held.scope = held.occurrence.scope := by rw [← same, keyed _ _ found]
    rw [keyedAt] at member
    simp [inside_atOrBelow (List.contains_iff_mem.mp member)]

/-- Cutting the keys of the entries a filter selects is the complementary filter. -/
theorem heldCutBy_eq (m : HeldMap) (q : Held → Bool) :
    (m.filter fun k _ => !((heldList m).filter q).any (·.occurrence == k)) =
      m.filter fun k v => !q { occurrence := k, scope := v.scope } := by
  refine Range.filter_congr_entries _ fun k v found => ?_
  have any : ((heldList m).filter q).any (·.occurrence == k) = q { occurrence := k, scope := v.scope } := by
    rw [Bool.eq_iff_iff, List.any_eq_true]
    constructor
    · rintro ⟨⟨o, sc⟩, listed, same⟩
      obtain ⟨present, selected⟩ := List.mem_filter.mp listed
      have at_ := mem_heldList.mp present
      obtain rfl : o = k := beq_iff_eq.mp same
      rw [found] at at_
      cases Option.some.inj at_
      exact selected
    · intro selected
      exact ⟨{ occurrence := k, scope := v.scope }, List.mem_filter.mpr ⟨mem_heldList.mpr (by rw [found]; rfl), selected⟩,
        by simp⟩
  rw [any]

/-- The list view of the held entries a filter keeps, in key order. -/
theorem heldList_filterNot (m : HeldMap) (q : Held → Bool) :
    heldList (m.filter fun k v => !q { occurrence := k, scope := v.scope }) = (heldList m).filter fun h => !q h := by
  simp only [heldList_toList, Std.ExtTreeMap.toList_filter, List.filter_map]; rfl

/-- The held entry of one occurrence, read by one lookup, is the filter of all of them by that occurrence. -/
theorem heldOf_eq (m : HeldMap) (id : OccurrenceId) :
    (m[id]?).toList.map (fun entry => ({ occurrence := id, scope := entry.scope } : Held)) =
      (heldList m).filter (·.occurrence == id) := by
  have pairwise : ((m.toList.filter fun p => p.1 == id)).Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) :=
    Std.ExtTreeMap.distinct_keys_toList.sublist List.filter_sublist
  have keys : ∀ p ∈ m.toList.filter (fun p => p.1 == id), p.1 = id ∧ m[id]? = some p.2 := fun p member => by
    obtain ⟨inside, named⟩ := List.mem_filter.mp member
    obtain rfl : p.1 = id := beq_iff_eq.mp named
    exact ⟨rfl, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp inside⟩
  have filtered : (heldList m).filter (·.occurrence == id) =
      (m.toList.filter fun p => p.1 == id).map fun p => ({ occurrence := p.1, scope := p.2.scope } : Held) := by
    simp only [heldList_toList, List.filter_map]; rfl
  rw [filtered]
  cases found : m[id]? with
  | none =>
    cases listed : m.toList.filter (fun p => p.1 == id) with
    | nil => rfl
    | cons p _ =>
      have := (keys p (by rw [listed]; exact List.mem_cons_self ..)).2
      rw [found] at this; cases this
  | some v =>
    have present : (id, v) ∈ m.toList.filter (fun p => p.1 == id) :=
      List.mem_filter.mpr ⟨Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found, by simp⟩
    suffices single : m.toList.filter (fun p => p.1 == id) = [(id, v)] by rw [single]; rfl
    cases listed : m.toList.filter (fun p => p.1 == id) with
    | nil => rw [listed] at present; cases present
    | cons p rest =>
      rw [listed] at pairwise present
      have pk := keys p (by rw [listed]; exact List.mem_cons_self ..)
      cases rest with
      | cons r _ =>
        have rk := keys r (by rw [listed]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
        exact absurd (by rw [pk.1, rk.1]; exact Std.ReflCmp.compare_self) (List.rel_of_pairwise_cons pairwise
          (List.mem_cons_self ..))
      | nil =>
        obtain ⟨k, w⟩ := p
        obtain rfl : k = id := pk.1
        rw [found] at pk
        cases Option.some.inj pk.2
        rfl

/-- Dropping the held entries a filter selects: the filter's complement stays, and the indexes unmark what goes. -/
theorem dropHeld_filter_eq (s : State) (q : Held → Bool) :
    s.dropHeld ((heldList s.slots.heldMap).filter q) = { s with
      slots := { s.slots with heldMap := s.slots.heldMap.filter fun k v => !q { occurrence := k, scope := v.scope } }
      busyCount := busyUnmark s.busyCount (((heldList s.slots.heldMap).filter q).map (·.scope))
      reachIn := reachUnmark s.reachIn (((heldList s.slots.heldMap).filter q).flatMap Held.reach)
      reporting := s.reachReported ((((heldList s.slots.heldMap).filter q).flatMap Held.reach).map (·.1))
      idled := idleReport s.idled s.issuing (((heldList s.slots.heldMap).filter q).map (·.scope)) } := by
  rw [dropHeld_eq, heldCutBy_eq]

/-- Dropping filtered held entries keeps the busy index counted. -/
theorem dropFiltered_busyCompact {s : State} (compact : BusyCompact s) (q : Held → Bool) :
    BusyCompact (s.dropHeld ((heldList s.slots.heldMap).filter q)) := by
  rw [dropHeld_filter_eq]
  exact compact.shift [] (((heldList s.slots.heldMap).filter q).map (·.scope)) (by rw [busyMark_nil])

theorem dropFiltered_busy {s : State} (counted : BusyCounted s) (q : Held → Bool) :
    BusyCounted (s.dropHeld ((heldList s.slots.heldMap).filter q)) := by
  rw [dropHeld_filter_eq]
  refine counted.shift [] (((heldList s.slots.heldMap).filter q).map (·.scope)) (by rw [busyMark_nil]) fun x => ?_
  have := count_map_filter (heldList s.slots.heldMap) q (·.scope) x
  rw [busyScopes_count, busyScopes_count]
  simp only [allQueuedTokens, occurrences_eq, scopes_eq, keptAlive_eq, heldList_filterNot, List.map_append,
    List.count_append, List.count_nil] at *
  omega

/-- Dropping filtered held entries keeps the reach index counted. -/
theorem dropFiltered_reach {s : State} (counted : ReachCounted s) (q : Held → Bool) :
    ReachCounted (s.dropHeld ((heldList s.slots.heldMap).filter q)) := by
  rw [dropHeld_filter_eq]
  refine counted.shift [] (((heldList s.slots.heldMap).filter q).flatMap Held.reach)
    (by simp only [Laws.State.reachMark_nil] <;> rfl) fun x => ?_
  have := count_flatMap_filter (heldList s.slots.heldMap) q Held.reach x
  rw [reachEntries_count, reachEntries_count]
  simp only [allQueuedTokens, heldList_filterNot, List.count_nil] at *
  omega

/-- Dropping filtered held entries narrows the slots: only held entries go. -/
theorem dropFiltered_slots (s : State) (q : Held → Bool) :
    SlotsWithin s (s.dropHeld ((heldList s.slots.heldMap).filter q)) := by
  rw [dropHeld_filter_eq]
  refine ⟨fun _ member => member, fun _ member => member, fun _ member => member, fun indexed => indexed, fun k v found => ?_⟩
  simp only [Std.ExtTreeMap.getElem?_filter'] at found
  cases was : s.slots.heldMap[k]? with
  | none => rw [was] at found; cases found
  | some w => rw [was] at found; rw [← (Option.filter_eq_some_iff.mp found).1]

/-- Dropping filtered held entries keeps a state well-formed. -/
theorem dropFiltered_wellFormed {s : State} (formed : WellFormed program s) (q : Held → Bool) :
    WellFormed program (s.dropHeld ((heldList s.slots.heldMap).filter q)) := by
  have slots := dropFiltered_slots s q
  have busy := dropFiltered_busy formed.busy q
  have busyCompact := dropFiltered_busyCompact formed.busyCompact q
  have reach := dropFiltered_reach formed.reach q
  rw [dropHeld_filter_eq] at slots busy busyCompact reach ⊢
  exact formed.narrow {
      scopeMap := rfl, scopeOrdinals := rfl, occurrenceMap := rfl, activations := rfl, occurrenceOrdinals := rfl,
      instances := instanceOf_congr rfl rfl,
      recorded := id, items := .refl _, tokens := .refl _, signals := .refl _, starts := fun _ => id,
      slots := slots, issued := rfl, issuing := rfl, issueNext := rfl } rfl formed.startedOnce busy busyCompact reach

/-- Dropping held entries is `Steady`: it changes no occurrence, scope occurrence, queue, run or table. -/
theorem dropHeld_steady (s : State) (gone : List Held) : Steady s (s.dropHeld gone) := by
  rw [dropHeld_eq]
  exact ⟨rfl, rfl, .refl _, rfl, fun _ => id, instanceOf_congr rfl rfl, rfl, fun _ => id,
    ⟨[], by rw [List.append_nil]; rfl, by simp only [List.not_mem_nil, false_implies, implies_true]⟩, .refl _⟩

/-- `takeHeld` drops the held entries filtered by the occurrence. -/
theorem takeHeld_eq_drop (s : State) (id : OccurrenceId) :
    s.takeHeld id = s.dropHeld ((heldList s.slots.heldMap).filter (·.occurrence == id)) := by
  rw [takeHeld_def, heldOf_eq]

theorem takeHeld_wellFormed {s : State} (formed : WellFormed program s) (id : OccurrenceId) :
    WellFormed program (s.takeHeld id) := by
  rw [takeHeld_eq_drop]; exact dropFiltered_wellFormed formed _

theorem takeHeld_steady (s : State) (id : OccurrenceId) : Steady s (s.takeHeld id) := by
  rw [takeHeld_def]; exact dropHeld_steady s _

/-- Taking a held entry off keeps every held entry's occurrence begun. -/
theorem takeHeld_heldBegun {s : State} (held : HeldBegun s) (id : OccurrenceId) : HeldBegun (s.takeHeld id) := by
  rw [takeHeld_eq_drop]
  exact held.sub (dropFiltered_slots s _).heldEntries fun occurrence present => by
    rwa [(dropHeld_steady s _).occurrences] at present

/-- The held entries read by scope occurrence are the scope map's entries in key order. -/
theorem heldList_scopeMap (m : HeldMap) :
    heldList m = (m.map fun _ v => v.scope).toList.map fun e => { occurrence := e.1, scope := e.2 } := by
  rw [heldList_toList, Std.ExtTreeMap.toList_map, List.map_map]; rfl

/-- Rewriting a held entry's start values keeps the held entries' list view (`State.holdWrites`, R-24). -/
theorem holdWrites_held (s : State) (id : OccurrenceId) (writes : List (String × Value)) :
    (s.holdWrites id writes).slots.held = s.slots.held := by
  rw [holdWrites_eq, held_eq, held_eq, heldList_scopeMap, heldList_scopeMap]
  congr 2
  refine Std.ExtTreeMap.ext_getElem? fun k => ?_
  simp only [Std.ExtTreeMap.getElem?_map, Std.ExtTreeMap.getElem?_modify]
  split
  · rename_i same
    cases Std.LawfulEqCmp.eq_of_compare same
    rw [Option.map_map]; rfl
  · rfl

/-- Rewriting a held entry's start values keeps every held entry's occurrence begun. -/
theorem holdWrites_heldBegun {s : State} (held : HeldBegun s) (id : OccurrenceId) (writes : List (String × Value)) :
    HeldBegun (s.holdWrites id writes) := by
  intro entry member
  rw [holdWrites_held] at member
  rw [holdWrites_eq]
  exact held entry member

/-- Rewriting a held entry's start values keeps every running record keyed by a body occurrence. -/
theorem holdWrites_runsBodied {s : State} (bodied : RunsBodied s) (id : OccurrenceId) (writes : List (String × Value)) :
    RunsBodied (s.holdWrites id writes) := by
  rw [holdWrites_eq]; exact bodied.sub (fun _ member => member) fun _ present => present

/-- Taking a held entry off keeps every running record keyed by a body occurrence. -/
theorem takeHeld_runsBodied {s : State} (bodied : RunsBodied s) (id : OccurrenceId) : RunsBodied (s.takeHeld id) := by
  rw [takeHeld_def, dropHeld_eq]; exact bodied.sub (fun _ member => member) fun _ present => present

/-- `takeHeld` leaves no held entry under its occurrence. -/
theorem takeHeld_unheld (s : State) (id : OccurrenceId) : (s.takeHeld id).slots.heldMap[id]? = none := by
  rw [takeHeld_eq_drop, dropHeld_filter_eq]
  simp only [Std.ExtTreeMap.getElem?_filter']
  cases s.slots.heldMap[id]? <;> simp

/-- Cutting the keys of the entries a scope filter selects is the complementary filter. -/
theorem heldCut_eq (m : HeldMap) (q : ScopeOccurrenceId → Bool) :
    (m.filter fun k _ => !((heldList m).filter fun h => q h.scope).any (·.occurrence == k)) = m.filter fun _ v => !q v.scope := by
  refine Range.filter_congr_entries _ fun k v found => ?_
  have any : ((heldList m).filter fun h => q h.scope).any (·.occurrence == k) = q v.scope := by
    rw [Bool.eq_iff_iff, List.any_eq_true]
    constructor
    · rintro ⟨h, listed, same⟩
      obtain ⟨present, selected⟩ := List.mem_filter.mp listed
      have at_ := mem_heldList.mp present
      rw [beq_iff_eq.mp same, found] at at_
      have sameScope : v.scope = h.scope := Option.some.inj at_
      rw [sameScope]
      exact selected
    · intro selected
      exact ⟨{ occurrence := k, scope := v.scope }, List.mem_filter.mpr ⟨mem_heldList.mpr (by rw [found]; rfl), selected⟩,
        by simp⟩
  rw [any]

/-- `withdrawHeld` read as the filters it replaces, for keyed held entries. -/
theorem withdrawHeld_eq_of {s : State} (keyed : HeldKeyed s.slots.heldMap) (scope : ScopeOccurrenceId) :
    s.withdrawHeld scope = { s with
      slots := { s.slots with heldMap := s.slots.heldMap.filter fun _ v => !(s.inside scope).contains v.scope }
      busyCount := busyUnmark s.busyCount
        (((heldList s.slots.heldMap).filter fun held => (s.inside scope).contains held.scope).map (·.scope))
      reachIn := reachUnmark s.reachIn
        (((heldList s.slots.heldMap).filter fun held => (s.inside scope).contains held.scope).flatMap Held.reach)
      reporting := s.reachReported
        ((((heldList s.slots.heldMap).filter fun held => (s.inside scope).contains held.scope).flatMap Held.reach).map (·.1))
      idled := idleReport s.idled s.issuing
        (((heldList s.slots.heldMap).filter fun held => (s.inside scope).contains held.scope).map (·.scope)) } := by
  rw [withdrawHeld_eq, heldInside_eq keyed, heldCut_eq]

/-- Withdrawing held entries keeps the busy index counted. -/
theorem withdrawHeld_busy {s : State} (counted : BusyCounted s) (keyed : HeldKeyed s.slots.heldMap)
    (scope : ScopeOccurrenceId) : BusyCounted (s.withdrawHeld scope) := by
  rw [withdrawHeld_def, heldInside_eq keyed]; exact dropFiltered_busy counted _

theorem withdrawHeld_busyCompact {s : State} (compact : BusyCompact s) (keyed : HeldKeyed s.slots.heldMap)
    (scope : ScopeOccurrenceId) : BusyCompact (s.withdrawHeld scope) := by
  rw [withdrawHeld_def, heldInside_eq keyed]; exact dropFiltered_busyCompact compact _

/-- Withdrawing held entries keeps the reach index counted. -/
theorem withdrawHeld_reach {s : State} (counted : ReachCounted s) (keyed : HeldKeyed s.slots.heldMap)
    (scope : ScopeOccurrenceId) : ReachCounted (s.withdrawHeld scope) := by
  rw [withdrawHeld_def, heldInside_eq keyed]; exact dropFiltered_reach counted _

/-- Withdrawing held entries narrows the slots: only held entries go. -/
theorem withdrawHeld_slots {s : State} (keyed : HeldKeyed s.slots.heldMap) (scope : ScopeOccurrenceId) :
    SlotsWithin s (s.withdrawHeld scope) := by
  rw [withdrawHeld_def, heldInside_eq keyed]; exact dropFiltered_slots s _

/-- Withdrawing held entries keeps a state well-formed. -/
theorem withdrawHeld_wellFormed {s : State} (formed : WellFormed program s) (scope : ScopeOccurrenceId) :
    WellFormed program (s.withdrawHeld scope) := by
  rw [withdrawHeld_def, heldInside_eq formed.rangeKeyed.held]; exact dropFiltered_wellFormed formed _

/-- Withdrawing held entries is `Steady`: it changes no occurrence, scope occurrence, queue, run or table. -/
theorem withdrawHeld_steady (s : State) (scope : ScopeOccurrenceId) : Steady s (s.withdrawHeld scope) := by
  rw [withdrawHeld_def]; exact dropHeld_steady s _

theorem withdrawHeld_allSignals (s : State) (scope : ScopeOccurrenceId) :
    allSignals (s.withdrawHeld scope) = allSignals s := by
  rw [withdrawHeld_eq]; rfl

theorem withdrawHeld_instances (s : State) (scope : ScopeOccurrenceId) :
    (s.withdrawHeld scope).slots.instances = s.slots.instances := by
  rw [withdrawHeld_eq]

theorem withdrawHeld_journal (s : State) (scope : ScopeOccurrenceId) :
    (s.withdrawHeld scope).journal = s.journal ∧ (s.withdrawHeld scope).draft = s.draft ∧
      (s.withdrawHeld scope).transitions = s.transitions := by
  rw [withdrawHeld_eq]; exact ⟨rfl, rfl, rfl⟩

/-- Any property `withdrawHeld` keeps, `withdrawHeldOf` keeps. -/
theorem withdrawHeldOf_induction (motive : State → Prop) (step : ∀ t scope, motive t → motive (t.withdrawHeld scope))
    (s : State) (id : OccurrenceId) (holds : motive s) : motive (s.withdrawHeldOf id) := by
  rw [withdrawHeldOf_def]
  generalize s.ownedBy id = scopes
  induction scopes generalizing s with
  | nil => exact holds
  | cons scope rest ih => exact ih _ (step _ _ holds)

theorem withdrawHeldOf_steady (s : State) (id : OccurrenceId) : Steady s (s.withdrawHeldOf id) :=
  withdrawHeldOf_induction (Steady s) (fun t scope steady => steady.trans (withdrawHeld_steady t scope)) s id (.refl s)

theorem withdrawHeldOf_instances (s : State) (id : OccurrenceId) :
    (s.withdrawHeldOf id).slots.instances = s.slots.instances :=
  withdrawHeldOf_induction (fun t => t.slots.instances = s.slots.instances)
    (fun t scope same => (withdrawHeld_instances t scope).trans same) s id rfl

theorem withdrawHeldOf_allSignals (s : State) (id : OccurrenceId) :
    allSignals (s.withdrawHeldOf id) = allSignals s :=
  withdrawHeldOf_induction (fun t => allSignals t = allSignals s)
    (fun t scope same => (withdrawHeld_allSignals t scope).trans same) s id rfl

end Kernel.Laws.State
