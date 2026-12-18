module

public import Kernel.Laws.State.Removal

/-! # Laws of the kernel state: what entering, clearing and leaving give

The consequences of the entering, clearing and leaving equations (`enterScope_eq`,
`clearInside_eq`, `leaveScope_eq`, `leaveScope_slots_eq`) that the laws above read, stated over those equations without
opening `Kernel.State`'s bodies, so `Kernel.Laws.State` keeps only what needs them. Every module that read
`Kernel.Laws.State` reads it through this one. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

variable {le : Issue → Issue → Bool}

open Kernel

/-- A scope occurrence with a child is busy (`State.busyScopes`). -/
theorem busyScopes_parent (state : State) (child : ScopeOccurrence) (member : child ∈ state.scopes)
    (parent : ScopeOccurrenceId) (linked : child.parent = some parent) : parent ∈ state.busyScopes := by
  rw [busyScopes_eq]
  simp only [List.mem_append]
  exact .inl (.inr (List.mem_filterMap.mpr ⟨child, member, linked⟩))

/-! ## Clearing and leaving -/

/-- Clearing a scope occurrence keeps the instance identity. -/
theorem clearInside_instanceId (s : State) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    (s.clearInside le scope keep).instanceId = s.instanceId := by
  obtain ⟨_, made⟩ := clearInside_eq s scope keep
  rw [made]

/-- Clearing a scope occurrence queues and drops no signal, whatever it clears. -/
theorem clearInside_signals (s : State) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    (s.clearInside le scope keep).batchSignals = s.batchSignals := by
  obtain ⟨_, made⟩ := clearInside_eq s scope keep
  rw [made]

theorem allSignals_clearInside (s : State) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    allSignals (s.clearInside le scope keep) = allSignals s := by
  obtain ⟨_, made⟩ := clearInside_eq s scope keep
  rw [made]
  rfl

/-- Clearing a scope occurrence only drops tokens, whatever it clears. -/
theorem clearInside_tokens (s : State) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    (s.clearInside le scope keep).batchTokens.Sublist s.batchTokens := by
  obtain ⟨_, made⟩ := clearInside_eq s scope keep
  rw [made]
  exact List.filter_sublist

theorem allQueuedTokens_clearInside (s : State) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    (allQueuedTokens (s.clearInside le scope keep)).Sublist (allQueuedTokens s) := by
  obtain ⟨_, made⟩ := clearInside_eq s scope keep
  rw [made]
  simp only [allQueuedTokens, Range.foldl_erase_eq_filter, Std.ExtTreeMap.toList_filter]
  exact ((List.filter_sublist).map _).append List.filter_sublist

/-- Clearing drops scope occurrences and takes no position, whatever it clears. -/
theorem clearInside_shrinks (s : State) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    (s.clearInside le scope keep).scopes.Sublist s.scopes ∧ (s.clearInside le scope keep).nextOrder = s.nextOrder := by
  obtain ⟨_, made⟩ := clearInside_eq s scope keep
  rw [made]
  refine ⟨?_, rfl⟩
  simp only [scopeList_toList, Std.ExtTreeMap.toList_filter]
  exact List.filter_sublist.map _

/-- Clearing a scope occurrence drops the compensation records retained strictly inside it and the runs inside it, its
own included, and keeps the others in order, the indexes moved with the runs it drops (`Compensations.dropScopes`). -/
theorem clearInside_compensation (s : State) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    (s.clearInside le scope keep).slots.compensation =
      { retained := (s.slots.compensation.dropRetainedIn ((s.subtree le scope).filter (· != scope))).retained
        runMap := s.slots.compensation.runMap.filter fun key _ => !(s.subtree le scope).contains key.scope
        holders := (s.slots.compensation.dropScopes (s.subtree le scope)).holders
        resumes := (s.slots.compensation.dropScopes (s.subtree le scope)).resumes
        triggers := (s.slots.compensation.dropScopes (s.subtree le scope)).triggers
        touchedRuns := s.slots.compensation.touchedRuns, touchedRetained := s.slots.compensation.touchedRetained
        retainedIn := (s.slots.compensation.dropRetainedIn ((s.subtree le scope).filter (· != scope))).retainedIn } := by
  obtain ⟨_, made⟩ := clearInside_eq s scope keep
  rw [made, dropScopes_eq]

/-- The list view of `clearInside_compensation`'s runs: the runs outside the scope occurrence, in order. -/
theorem clearInside_runs (s : State) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    (s.clearInside le scope keep).slots.compensation.runs =
      s.slots.compensation.runs.filter (!(s.subtree le scope).contains ·.scope) := by
  rw [clearInside_compensation]
  simp only [runs_mk, runList_filter, key_scope]

theorem clearInside_retained {s : State} (indexed : RetainedIndexed s.slots.compensation) (scope : ScopeOccurrenceId)
    (keep : List OccurrenceId) :
    (s.clearInside le scope keep).slots.compensation.retained =
      s.slots.compensation.retained.filter fun _ record =>
        !((s.subtree le scope).filter (· != scope)).contains record.scope := by
  rw [clearInside_compensation]
  exact dropRetainedIn_retained indexed _

/-- Leaving a scope occurrence keeps the slots its clearing leaves but the retained compensation records. -/
theorem leaveScope_slots (s : State) (scope : ScopeOccurrenceId) :
    (s.leaveScope le scope).slots.parked = (s.clearInside le scope).slots.parked ∧
      (s.leaveScope le scope).slots.multiInstances = (s.clearInside le scope).slots.multiInstances ∧
      (s.leaveScope le scope).slots.compensation.runs = (s.clearInside le scope).slots.compensation.runs := by
  rw [leaveScope_slots_eq, dropRetainedIn_eq]
  exact ⟨rfl, rfl, rfl⟩

/-- Leaving a scope occurrence keeps only instance entries the state had, and none rooted at it, so a completed called
instance leaves no entry behind (DC24, #169). -/
theorem leaveScope_instances (s : State) (scope : ScopeOccurrenceId) :
    (∀ (root : ScopeOccurrenceId) (data : InstanceData), (s.leaveScope le scope).slots.instances[root]? = some data →
      s.slots.instances[root]? = some data) ∧
      (s.leaveScope le scope).slots.instances.contains scope = false := by
  obtain ⟨_, made⟩ := clearInside_eq s scope []
  rw [leaveScope_slots_eq, made]
  refine ⟨fun root data found => getElem?_of_filter (p := fun root _ =>
    !((s.subtree le scope).filter (· != scope)).contains root) ?_, by simp⟩
  rw [Std.ExtTreeMap.getElem?_erase] at found
  split at found
  · cases found
  · exact found

/-- Leaving a scope occurrence keeps a sublist of the occurrences. -/
theorem leaveScope_occurrences (s : State) (scope : ScopeOccurrenceId) :
    (s.leaveScope le scope).occurrences.Sublist s.occurrences := by
  rw [(leaveScope_eq s scope).1]
  obtain ⟨_, made⟩ := clearInside_eq s scope []
  rw [made, occurrences_eq]
  exact occurrenceList_filter_sublist _ _

theorem leaveScope_signals (s : State) (scope : ScopeOccurrenceId) : (s.leaveScope le scope).batchSignals = s.batchSignals := by
  rw [(leaveScope_eq s scope).1]
  exact clearInside_signals s scope []

theorem allSignals_leaveScope (s : State) (scope : ScopeOccurrenceId) :
    allSignals (s.leaveScope le scope) = allSignals s := by
  rw [(leaveScope_eq s scope).1]
  exact allSignals_clearInside s scope []

/-- Leaving a scope occurrence removes the records retained in it and below it, read off the retained-record index
(`Compensations.dropRetainedIn`), so the filter by scope occurrence wherever the index indexes the records. -/
theorem leaveScope_retained {s : State} (indexed : RetainedIndexed s.slots.compensation) (scope : ScopeOccurrenceId) :
    (s.leaveScope le scope).slots.compensation.retained =
      (s.slots.compensation.retained.filter fun _ record =>
        !((s.subtree le scope).filter (· != scope)).contains record.scope).filter (fun _ record => record.scope != scope) := by
  have cleared := clearInside_retainedIn (le := le) indexed scope []
  rw [leaveScope_slots_eq, dropRetainedIn_retained cleared, clearInside_retained indexed]
  congr 1; funext _ record; by_cases h : record.scope = scope
  · simp [h]
  · simp [h]

/-- Leaving a scope occurrence removes it and the scope occurrences below it and the runs in its subtree, and keeps the
counters: what a compensation run's release changes, read under the scope occurrences' keyed invariant alone; the
records it drops are `leaveScope_retained`'s. -/
theorem leaveScope_compensation {s : State} (keyed : ScopesKeyed s.scopeMap) (scope : ScopeOccurrenceId) :
    (s.leaveScope le scope).slots.compensation.runs = s.slots.compensation.runs.filter (!(s.subtree le scope).contains ·.scope) ∧
    (s.leaveScope le scope).scopes = (s.scopes.filter fun entry =>
      !((s.subtree le scope).filter (· != scope)).contains entry.id).filter (·.id != scope) ∧
    (s.leaveScope le scope).activations = s.activations ∧ (s.leaveScope le scope).nextOrder = s.nextOrder := by
  have rest : (s.leaveScope le scope).slots.compensation.runs = s.slots.compensation.runs.filter (!(s.subtree le scope).contains ·.scope) ∧
      (s.leaveScope le scope).activations = s.activations ∧ (s.leaveScope le scope).nextOrder = s.nextOrder := by
    obtain ⟨_, made⟩ := clearInside_eq s scope []
    rw [leaveScope_slots_eq, dropRetainedIn_eq, (leaveScope_eq s scope).1, made, dropScopes_eq]
    refine ⟨?_, rfl, rfl⟩
    show runList (s.slots.compensation.runMap.filter fun key _ => !(s.subtree le scope).contains key.scope) = _
    simp only [runList_filter, key_scope]
  exact ⟨rest.1, by rw [leaveScope_scopes keyed, clearInside_scopes keyed], rest.2⟩

/-! ## The elements a scope occurrence declares -/

/-- The elements a scope occurrence declares (`State.childrenOf`) are a called process's children or the children of
an element of the program. -/
theorem childrenOf_mem {s : State} {program : Program} {scope : ScopeOccurrenceId} {child : Element}
    (member : child ∈ s.childrenOf program scope) :
    (∃ process ∈ program.processes, child ∈ program.processChildren process) ∨ ∃ parent, child ∈ program.children parent := by
  rw [childrenOf_eq] at member
  split at member
  · rename_i _ definition _ _
    cases found : program.processes.find? (·.definition == definition) with
    | none => simp only [found, Option.map_none, Option.getD_none, List.not_mem_nil] at member
    | some process =>
      rw [found] at member
      exact .inl ⟨process, List.mem_of_find?_eq_some found, member⟩
  · exact .inr ⟨_, member⟩

/-- The elements a scope occurrence declares (`State.childrenOf`): for a called root whose first instance entry binds a
definition, the top level of the first process of that definition, else the children of its first entry's element. -/
theorem childrenOf_cases {s : State} {program : Program} {scope : ScopeOccurrenceId} {child : Element}
    (member : child ∈ s.childrenOf program scope) :
    (∃ entry, s.scopeOf? scope = some entry ∧ entry.calledInstance.isSome ∧
      ∃ bound, s.slots.instances[scope]? = some bound ∧ ∃ definition, bound.definition = some definition ∧
        ∃ process, program.processes.find? (·.definition == definition) = some process ∧
          child ∈ program.processChildren process) ∨
      (∀ entry, s.scopeOf? scope = some entry → entry.calledInstance.isSome →
        ∀ bound, s.slots.instances[scope]? = some bound → bound.definition = none) ∧
      child ∈ program.children ((s.scopeOf? scope).bind (·.element)) := by
  rw [childrenOf_eq] at member
  split at member
  · rename_i _ definition called defined
    obtain ⟨entry, found, named⟩ := Option.bind_eq_some_iff.mp called
    obtain ⟨bound, boundFound, binds⟩ := Option.bind_eq_some_iff.mp defined
    cases processOf : program.processes.find? (·.definition == definition) with
    | none => simp only [processOf, Option.map_none, Option.getD_none, List.not_mem_nil] at member
    | some process =>
      rw [processOf] at member
      exact .inl ⟨entry, found, by simp only [named, Option.isSome_some], bound, boundFound, definition, binds, process, processOf, member⟩
  · rename_i unbound
    refine .inr ⟨fun entry found called bound boundFound => ?_, member⟩
    obtain ⟨name, named⟩ := Option.isSome_iff_exists.mp called
    cases defined : bound.definition with
    | none => rfl
    | some definition => exact (unbound name definition (by simp only [found, Option.bind_some, named]) (by simp only [boundFound,
        Option.bind_some, defined])).elim

/-! ## Removing a record -/

/-- Removing a record keeps a sublist of the occurrences, whatever the state. -/
theorem withoutRecord_occurrences_sublist (s : State) (id : OccurrenceId) :
    (s.withoutRecord id).occurrences.Sublist s.occurrences := by
  rw [withoutRecord_eq, occurrences_eq, occurrences_eq, occurrenceList_eq, occurrenceList_eq]
  exact Keyed.values_erase_sublist _ _

@[simp] theorem withoutRecord_instanceId (s : State) (id : OccurrenceId) : (s.withoutRecord id).instanceId = s.instanceId := by
  rw [withoutRecord_eq]

/-- Removing an occurrence leaves the token index coherent: neither the record's removal nor the leaving moves a token
the index does not take with it. -/
theorem removeOccurrence_tokensIn {s : State} (indexed : TokensIndexed s) (id : OccurrenceId) :
    TokensIndexed (s.removeOccurrence le id) := by
  rw [removeOccurrence_def]
  exact leaveAll_tokensIn _ _ (by rw [withoutRecord_eq]; exact indexed)

/-- A staged instance (R-01) adds only its reservation, continuing into its body, and queues nothing. -/
theorem openInstanceJob_moves (s : State) (dueMs : Nat) (priority : Option Int) (element : ElementId) (scope : ScopeOccurrenceId)
    (body : OccurrenceId) :
    (∀ o ∈ (s.openInstanceJob dueMs priority element scope body).1.occurrences, o ∈ s.occurrences ∨ o.continuation = .multiInstance body) ∧
      allSignals (s.openInstanceJob dueMs priority element scope body).1 = allSignals s ∧
      allQueuedTokens (s.openInstanceJob dueMs priority element scope body).1 = allQueuedTokens s := by
  rw [openInstanceJob_eq s dueMs priority element scope body, putItem_eq]
  have reserves := reserve_reserves s element scope .element (.multiInstance body)
  refine ⟨fun o present => ?_, reserves.signals, reserves.tokens⟩
  rcases reserves.mem_occurrences present with old | rfl
  · exact .inl old
  · exact .inr reserves.continued

/-- Staging an instance (R-01) keeps the issuer and numbers from it: every occurrence it adds is the reservation of
`element` in `scope` under the element role, unbegun, continuing into `body`, under a key no occurrence of a standing
scope occurrence held, its activation the issuer's at an index from the state's next one below the next one it leaves. -/
theorem openInstanceJob_staged {s : State} (fresh : IssuerFresh s) (keyed : ActivationsKeyed s) (dueMs : Nat) (priority : Option Int)
    (element : ElementId) (scope : ScopeOccurrenceId) (body : OccurrenceId) :
    (s.openInstanceJob dueMs priority element scope body).1.issuing = s.issuing ∧
      s.issueNext ≤ (s.openInstanceJob dueMs priority element scope body).1.issueNext ∧
      OccurrenceGrows s (s.openInstanceJob dueMs priority element scope body).1 ∧
      ∀ o ∈ (s.openInstanceJob dueMs priority element scope body).1.occurrences, o ∈ s.occurrences ∨
        o.element = element ∧ o.scope = scope ∧ o.role = .element ∧ o.begun = false ∧
          o.continuation = .multiInstance body ∧ o.id.scope = scope ∧ (scope ∈ standingKeys s → ¬ OccurrenceIssued s o.id) ∧
          ∃ k, s.issueNext ≤ k ∧ k < (s.openInstanceJob dueMs priority element scope body).1.issueNext ∧
            o.activation = .fresh s.issuing k := by
  have reserves := reserve_reserves s element scope .element (.multiInstance body)
  obtain ⟨k, above, at_⟩ := (reserves.activated keyed).pending
  have below : k < (s.reserve element scope .element (.multiInstance body)).1.issueNext := by
    have tabled := (reserves.activated keyed).tabled
    rw [at_, ← reserves.issuing] at tabled
    exact (reserves.issuer fresh).below k _ tabled
  rw [openInstanceJob_eq s dueMs priority element scope body, putItem_eq]
  refine ⟨reserves.issuing, Nat.le_trans above (Nat.le_trans (Nat.le_of_lt below) (Nat.le_add_right _ 2)),
    OccurrenceGrows.of_same (by simp only [standingKeys, State.scopes]; rw [reserves.scopeMap]) reserves.scopeOrdinals
      reserves.occurrenceOrdinals ((reserves.table fresh).trans (TableGrows.insert_insert (reserves.issuer fresh) rfl)),
    fun o present => ?_⟩
  rcases reserves.mem_occurrences present with old | rfl
  · exact .inl old
  · exact .inr ⟨reserves.kind, reserves.placed, reserves.role, reserves.unbegun, reserves.continued, reserves.keyed,
      fun stands => reserves.fresh fresh (by rw [reserves.placed]; exact stands), k, above,
      Nat.lt_of_lt_of_le below (Nat.le_add_right _ 2), at_⟩

/-- Staging an instance (R-01) keeps every occurrence. -/
theorem openInstanceJob_mem_of (s : State) (dueMs : Nat) (priority : Option Int) (element : ElementId) (scope : ScopeOccurrenceId)
    (body : OccurrenceId) {o : Occurrence} (member : o ∈ s.occurrences) :
    o ∈ (s.openInstanceJob dueMs priority element scope body).1.occurrences := by
  rw [openInstanceJob_eq s dueMs priority element scope body, putItem_eq]
  exact (reserve_reserves s element scope .element (.multiInstance body)).mem_of member

/-- A staged instance (R-01) keeps the variables, the keyed queues and the running batch's signals. -/
theorem openInstanceJob_kept (s : State) (dueMs : Nat) (priority : Option Int) (element : ElementId) (scope : ScopeOccurrenceId)
    (body : OccurrenceId) :
    (s.openInstanceJob dueMs priority element scope body).1.variables = s.variables ∧
      (s.openInstanceJob dueMs priority element scope body).1.queuedSignals = s.queuedSignals ∧
      (s.openInstanceJob dueMs priority element scope body).1.queuedTokens = s.queuedTokens ∧
      (s.openInstanceJob dueMs priority element scope body).1.batchSignals = s.batchSignals := by
  rw [openInstanceJob_eq s dueMs priority element scope body, putItem_eq]
  have reserves := reserve_reserves s element scope .element (.multiInstance body)
  exact ⟨reserves.variables, reserves.queuedSignals, reserves.queued, reserves.batchSignals⟩

/-- Staging an instance (R-01) keeps the running batch's tokens. -/
theorem openInstanceJob_batchTokens (s : State) (dueMs : Nat) (priority : Option Int) (element : ElementId) (scope : ScopeOccurrenceId)
    (body : OccurrenceId) : (s.openInstanceJob dueMs priority element scope body).1.batchTokens = s.batchTokens := by
  have tokens := (openInstanceJob_moves s dueMs priority element scope body).2.2
  have keyed := (openInstanceJob_kept s dueMs priority element scope body).2.2.1
  unfold allQueuedTokens at tokens
  rw [keyed] at tokens
  exact List.append_cancel_left tokens

/-- A staged instance (R-01) keeps the scope occurrences and the feature slots, and under a fresh issuer issues no
fewer scope keys. -/
theorem openInstanceJob_frame (s : State) (dueMs : Nat) (priority : Option Int) (element : ElementId) (scope : ScopeOccurrenceId)
    (body : OccurrenceId) :
    (s.openInstanceJob dueMs priority element scope body).1.scopes = s.scopes ∧
      (s.openInstanceJob dueMs priority element scope body).1.slots = s.slots ∧
      (IssuerFresh s → ScopeGrows s (s.openInstanceJob dueMs priority element scope body).1) := by
  rw [openInstanceJob_eq s dueMs priority element scope body, putItem_eq]
  have reserves := reserve_reserves s element scope .element (.multiInstance body)
  refine ⟨by simp only [State.scopes]; exact congrArg _ reserves.scopeMap, reserves.slots, fun fresh => ?_⟩
  exact ScopeGrows.of_same (by simp only [standingKeys, State.scopes]; rw [reserves.scopeMap]) reserves.scopeOrdinals
    ((reserves.table fresh).trans (TableGrows.insert_insert (reserves.issuer fresh) rfl))

/-- An instance's `asyncAfter` job (R-04) adds only its anchor, continuing into its body, and queues nothing. -/
theorem openInstanceAfterJob_moves (s : State) (dueMs : Nat) (priority : Option Int) (element : ElementId) (scope : ScopeOccurrenceId)
    (body : OccurrenceId) :
    (∀ o ∈ (s.openInstanceAfterJob dueMs priority element scope body).1.occurrences,
        o ∈ s.occurrences ∨ o.continuation = .multiInstance body) ∧
      allSignals (s.openInstanceAfterJob dueMs priority element scope body).1 = allSignals s ∧
      allQueuedTokens (s.openInstanceAfterJob dueMs priority element scope body).1 = allQueuedTokens s := by
  rw [openInstanceAfterJob_eq s dueMs priority element scope body, putItem_eq]
  have reserves := reserve_reserves s element scope .job (.multiInstance body)
  refine ⟨fun o present => ?_, reserves.signals, reserves.tokens⟩
  rcases reserves.mem_occurrences present with old | rfl
  · exact .inl old
  · exact .inr reserves.continued

/-- An instance's `asyncAfter` job (R-04) keeps every occurrence. -/
theorem openInstanceAfterJob_mem_of (s : State) (dueMs : Nat) (priority : Option Int) (element : ElementId) (scope : ScopeOccurrenceId)
    (body : OccurrenceId) {o : Occurrence} (member : o ∈ s.occurrences) :
    o ∈ (s.openInstanceAfterJob dueMs priority element scope body).1.occurrences := by
  rw [openInstanceAfterJob_eq s dueMs priority element scope body, putItem_eq]
  exact (reserve_reserves s element scope .job (.multiInstance body)).mem_of member

/-- An instance's `asyncAfter` job (R-04) keeps the variables, the keyed queues and the running batch's signals. -/
theorem openInstanceAfterJob_kept (s : State) (dueMs : Nat) (priority : Option Int) (element : ElementId) (scope : ScopeOccurrenceId)
    (body : OccurrenceId) :
    (s.openInstanceAfterJob dueMs priority element scope body).1.variables = s.variables ∧
      (s.openInstanceAfterJob dueMs priority element scope body).1.queuedSignals = s.queuedSignals ∧
      (s.openInstanceAfterJob dueMs priority element scope body).1.queuedTokens = s.queuedTokens ∧
      (s.openInstanceAfterJob dueMs priority element scope body).1.batchSignals = s.batchSignals := by
  rw [openInstanceAfterJob_eq s dueMs priority element scope body, putItem_eq]
  have reserves := reserve_reserves s element scope .job (.multiInstance body)
  exact ⟨reserves.variables, reserves.queuedSignals, reserves.queued, reserves.batchSignals⟩

/-- An instance's `asyncAfter` job (R-04) keeps the scope occurrences and the feature slots, and under a fresh issuer
issues no fewer scope keys. -/
theorem openInstanceAfterJob_frame (s : State) (dueMs : Nat) (priority : Option Int) (element : ElementId) (scope : ScopeOccurrenceId)
    (body : OccurrenceId) :
    (s.openInstanceAfterJob dueMs priority element scope body).1.scopes = s.scopes ∧
      (s.openInstanceAfterJob dueMs priority element scope body).1.slots = s.slots ∧
      (IssuerFresh s → ScopeGrows s (s.openInstanceAfterJob dueMs priority element scope body).1) := by
  rw [openInstanceAfterJob_eq s dueMs priority element scope body, putItem_eq]
  have reserves := reserve_reserves s element scope .job (.multiInstance body)
  refine ⟨by simp only [State.scopes]; exact congrArg _ reserves.scopeMap, reserves.slots, fun fresh => ?_⟩
  exact ScopeGrows.of_same (by simp only [standingKeys, State.scopes]; rw [reserves.scopeMap]) reserves.scopeOrdinals
    ((reserves.table fresh).trans (TableGrows.insert_insert (reserves.issuer fresh) rfl))

end Kernel.Laws.State
