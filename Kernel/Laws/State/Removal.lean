module

public import Kernel.Laws.State
public import Kernel.Laws.State.TokenIndex
public import Kernel.Laws.State.RangeScopes
import all Kernel.State.Removal

/-! # Laws of the kernel state: removal

The lemmas about `Kernel.State.Removal`'s operations, the one module that sees their bodies: what clearing, leaving,
withdrawing and cancelling do to the fields the invariant reads (`clearInside_cleared`, `clearInside_ends`), their
equations (`closeOwnItems_def`, `disarm_def`, `withdrawHost_def`, `clearInside_eq`, `leaveScope_eq`, `removeOccurrence_eq`,
`withdrawOccurrence_eq`, `rewriteFrames_eq`), and the cancelled
facts they journal (`removal_cancels_with_ends`). `Kernel.State`'s own operations are read through
`Kernel.Laws.State`'s equations; what the removals keep of the issuer and the counters is
`Kernel.Laws.State.RemovalIssuer`'s, and what their key-range reads read, `Kernel.Laws.State.Subtree`'s. Nothing
executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

variable {le : Issue → Issue → Bool}

variable {program : Program}

open Kernel

/-- `State.disarm` as it reads the host's items off the attachment index and cuts them, and the reservations they hold,
by key, whatever the state; `disarm_eq` reads it as the filters it replaces. -/
theorem attachedItems_def (state : State) (host : OccurrenceId) :
    state.attachedItems host = itemsIn state.attached state.openItems (·.attachedTo) host := by
  unfold State.attachedItems; rfl

theorem clearedReach_def (state : State) (scope : ScopeOccurrenceId) (items : List OpenItem) (taken : List UnitKey) :
    state.clearedReach scope items taken =
      taken.flatMap (fun unit => (state.queuedTokens[unit]?).toList.flatMap Token.flowReach) ++
        (state.batchTokens.filter (state.insideHas scope ·.busyScope)).flatMap Token.flowReach ++ items.flatMap OpenItem.elementReach ++
        ((state.scopesBelow scope).filter fun entry => entry.id != scope && state.insideHas scope entry.id).flatMap
          ScopeOccurrence.elementReach ++
        ((state.parkedWithin scope).filter (state.insideHas scope ·.occurrence.scope)).flatMap Parked.reach ++
        ((state.heldWithin scope).filter (state.insideHas scope ·.scope)).flatMap Held.reach := by
  unfold State.clearedReach; rfl

theorem calledBelow_def (state : State) (scope : ScopeOccurrenceId) :
    state.calledBelow scope = (state.scopesBelow scope).filterMap (·.calledInstance) := by
  unfold State.calledBelow; rfl

/-- `State.withdrawHost`: nothing at a called instance's root, else the disarming of the occurrence owning `scope`, if
any. -/
theorem withdrawHost_def (state : State) (scope : ScopeOccurrenceId) :
    state.withdrawHost scope = if state.calledRoot scope then state
      else match (state.scopeOf? scope).bind (·.occurrence) with
        | some host => state.disarm host
        | none => state := by
  unfold State.withdrawHost; rfl

/-- `State.withdrawHost` is the state or one host's disarming. -/
theorem withdrawHost_cases (state : State) (scope : ScopeOccurrenceId) :
    state.withdrawHost scope = state ∨ ∃ host, state.withdrawHost scope = state.disarm host := by
  rw [withdrawHost_def]
  split
  · exact .inl rfl
  · split
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl

theorem failExit_eq (state : State) (le : Issue → Issue → Bool) (level : ScopeOccurrenceId) (owner : Occurrence)
    (code : String) (message : Option String) (decided : DecidedCatch) :
    state.failExit le level owner code message decided =
      let cleared := (state.disarm owner.id).clearInside le level
      let inst := cleared.instanceOf owner.scope
      let issued := cleared.activate inst owner.element .errorExit
      issued.1.signal (.compensate level none
        { processInstanceId := inst, element := owner.element, activation := issued.2, role := .errorExit } none
        (some (.raise code message decided))) := by
  unfold State.failExit; rfl

/-- `State.activate` issues one activation of the slot of `inst`, `element` and `role`, the counters kept. -/
theorem Activated.of_activate (s : State) (inst : InstanceName) (element : ElementId) (role : ActivationRole) :
    Activated s (s.activate inst element role).1 inst element role (s.activate inst element role).2 where
  activations := by rw [activate_eq, issue_eq]
  tabled := by rw [activate_eq, issue_eq]; exact Std.ExtTreeMap.getElem?_insert_self
  pending := ⟨s.issueNext, Nat.le_refl _, by rw [activate_eq, issue_eq]⟩
  untabled := fun fresh => by
    rw [activate_eq, issue_eq]
    cases held : s.issued[Issue.fresh s.issuing s.issueNext]? with
    | none => rfl
    | some slot => exact absurd (fresh.below _ slot held) (Nat.lt_irrefl _)
  grows := fun fresh => TableGrows.insert (issue := .fresh s.issuing s.issueNext)
    (by
      cases held : s.issued[Issue.fresh s.issuing s.issueNext]? with
      | none => rfl
      | some slot => exact absurd (fresh.below _ slot held) (Nat.lt_irrefl _))
    (by rw [activate_eq, issue_eq])

theorem disarm_def (s : State) (host : OccurrenceId) : s.disarm host = { s with
    openItems := (s.attachedItems host).foldl (fun cut item => cut.erase item.id) s.openItems
    attached := (s.attachedItems host).foldl (fun index item => itemsDrop index item.id item.attachedTo) s.attached
    elements := (s.attachedItems host).foldl (fun index item => itemsDrop index item.id item.byElement) s.elements
    occurrenceMap := ((s.attachedItems host).filterMap fun item =>
      ((s.occurrenceMap[item.id.occurrence]?).filter (!·.begun)).map fun _ => item.id.occurrence).foldl (·.erase ·)
        s.occurrenceMap
    itemOrdinals := ((s.attachedItems host).filterMap fun item =>
      ((s.occurrenceMap[item.id.occurrence]?).filter (!·.begun)).map fun _ => item.id.occurrence).foldl (·.erase ·)
        s.itemOrdinals
    busyCount := busyUnmark s.busyCount ((s.attachedItems host).flatMap OpenItem.busy)
    reachIn := reachUnmark s.reachIn ((s.attachedItems host).flatMap OpenItem.elementReach), reporting := s.reachReported (((s.attachedItems host).flatMap OpenItem.elementReach).map (·.1)) ((s.attachedItems host).filterMap fun item => ((s.occurrenceMap[item.id.occurrence]?).filter (!·.begun)).map fun _ => item.id.occurrence)
    idled := idleReport s.idled s.issuing ((s.attachedItems host).flatMap OpenItem.busy)
    refs := ((s.attachedItems host).filterMap fun item =>
      ((s.occurrenceMap[item.id.occurrence]?).filter (!·.begun)).map fun _ => item.id.occurrence).foldl s.refsErase s.refs } := by
  simp only [State.disarm]

/-- `State.closeOwnItems` as it reads and cuts the items of the occurrence: one key range (DC21), whatever the state;
`closeOwnItems_eq` reads it as the filter it replaces. -/
theorem closeOwnItems_def (state : State) (id : OccurrenceId) : state.closeOwnItems id = { state with
      openItems := eraseRange state.openItems ⟨id, .wait, default⟩ (·.occurrence == id)
      attached := (rangeValues state.openItems ⟨id, .wait, default⟩ (·.occurrence == id)).foldl
        (fun index item => itemsDrop index item.id item.attachedTo) state.attached
      elements := (rangeValues state.openItems ⟨id, .wait, default⟩ (·.occurrence == id)).foldl
        (fun index item => itemsDrop index item.id item.byElement) state.elements
      busyCount := busyUnmark state.busyCount
        ((rangeValues state.openItems ⟨id, .wait, default⟩ (·.occurrence == id)).flatMap OpenItem.busy)
      reachIn := reachUnmark state.reachIn
        ((rangeValues state.openItems ⟨id, .wait, default⟩ (·.occurrence == id)).flatMap OpenItem.elementReach), reporting := state.reachReported (((rangeValues state.openItems ⟨id, .wait, default⟩ (·.occurrence == id)).flatMap OpenItem.elementReach).map (·.1))
      idled := idleReport state.idled state.issuing
        ((rangeValues state.openItems ⟨id, .wait, default⟩ (·.occurrence == id)).flatMap OpenItem.busy) } := by
  simp only [State.closeOwnItems]

/-! ### Cancellation facts -/

private theorem recordCancelled_cancels (state : State) (marks : TreeMap OccurrenceId Unit compare) (occurrences : List Occurrence) :
    CancelsWithEnds state (State.recordCancelled state marks occurrences) := by
  refine ⟨occurrences.filter (·.begun), (occurrences.filter (·.begun)).map state.keyOf,
    ⟨(occurrences.filter (·.begun)).filter fun occurrence => !marks.contains occurrence.id, List.filter_sublist,
      by simp [State.recordCancelled]⟩, ?_, by simp, ?_⟩
  · simp [State.recordCancelled, List.map_map, Function.comp_def]
  · intro occurrence member
    simpa using (List.mem_filter.mp member).2

private theorem clearInside_cancels (state : State) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    CancelsWithEnds state (state.clearInside le scope keep) := by
  obtain ⟨begun, keys, facts⟩ := recordCancelled_cancels state state.endRaised (state.clearedOccurrences le scope keep)
  obtain ⟨cancelled, ended, length, flagged⟩ := facts
  exact ⟨begun, keys, by simpa [State.clearInside] using cancelled, by simpa [State.clearInside] using ended, length,
    flagged⟩

private theorem removeOccurrence_cancels (state : State) (id : OccurrenceId) :
    CancelsWithEnds state (state.removeOccurrence le id) := by
  have fold : ∀ (scopes : List ScopeOccurrence) (current : State), CancelsWithEnds state current →
      CancelsWithEnds state (scopes.foldl (fun state scope => state.leaveScope le scope.id) current) := by
    intro scopes
    induction scopes with
    | nil => intro current reached; exact reached
    | cons scope rest ih =>
      intro current reached
      refine ih _ (reached.trans ?_)
      obtain ⟨begun, keys, facts⟩ := clearInside_cancels current scope.id []
      obtain ⟨cancelled, ended, length, flagged⟩ := facts
      exact ⟨begun, keys, by simpa [State.leaveScope] using cancelled, by simpa [State.leaveScope] using ended, length,
        flagged⟩
  exact fold _ _ (.ofDraft rfl)

private theorem withdrawOccurrence_draft (state : State) (id : OccurrenceId) :
    (state.withdrawOccurrence id).draft = state.draft := by
  have fold : ∀ (scopes : List ScopeOccurrence) (current : State), current.draft = state.draft →
      (scopes.foldl (fun state scope => state.withdrawInside scope.id) current).draft = state.draft := by
    intro scopes
    induction scopes with
    | nil => intro current same; exact same
    | cons scope rest ih => intro current same; exact ih _ (by simpa [State.withdrawInside] using same)
  exact fold _ _ (by simp [closeOwnItems_def, disarm_def])

/-- Clearing a scope occurrence and cancelling an occurrence journal their cancelled facts with their end facts
(`CancelsWithEnds`): `State.Removal`'s one cancelled-fact writer pairs every cancelled fact with its end, so P3's notice
is given exactly when the end is journalled. -/
theorem removal_cancels_with_ends (state : State) :
    (∀ scope keep, CancelsWithEnds state (state.clearInside le scope keep)) ∧
      ∀ id, CancelsWithEnds state (state.cancelOccurrence le id) := by
  refine ⟨clearInside_cancels state, fun id => ?_⟩
  unfold State.cancelOccurrence
  split
  · exact .ofDraft rfl
  · rename_i occurrence _
    exact ((CancelsWithEnds.ofDraft (withdrawOccurrence_draft state id)).trans
      (removeOccurrence_cancels _ id)).trans (recordCancelled_cancels _ _ [occurrence])

/-- A queued cancellation of an occurrence that is gone changes nothing. -/
theorem cancelOccurrence_absent {state : State} {id : OccurrenceId} (absent : state.occurrence? id = none) :
    state.cancelOccurrence le id = state := by
  simp [State.cancelOccurrence, absent]

/-- A scope occurrence keeps its process instance through a change that keeps the instance identifier and the scope
occurrences it lies within, into a state whose scope identifiers are distinct and whose parentless scope occurrences
are the root. -/
theorem instanceOf_kept {s t : State} (formed : WellFormed program s) (keyed : ScopesKeyed t.scopeMap)
    (parentless : ∀ entry ∈ t.scopes, entry.parent = none → entry.id = State.root) (same : t.instanceId = s.instanceId)
    {x : ScopeOccurrenceId} (present : x ∈ scopeIds s) (above : ∀ entry ∈ s.scopes, Within s x entry.id → entry ∈ t.scopes) :
    t.instanceOf x = s.instanceOf x := by
  obtain ⟨name, chain, reading, rest⟩ := instanceIn_exists formed present
  obtain ⟨distinct, within⟩ := rest
  have parentlessBefore : ∀ entry ∈ s.scopes, entry.parent = none → entry.id = State.root := fun entry member orphan =>
    (formed.rooted.2.1 entry member).mp orphan
  rw [instanceOf_eq formed.distinct.scopesKeyed parentlessBefore reading distinct,
    instanceOf_eq keyed parentless (reading.transport (fun entry inside => above entry (reading.mem entry inside)
      (within entry inside)) same) distinct]

/-- A cancellation's listeners' writes into the removed frames change the draft's frames alone. -/
theorem rewriteFrames_eq (state : State) (chain : List RemovedFrame) :
    state.rewriteFrames chain = { state with draft := { state.draft with frames := state.draft.frames.map (fun frame =>
      (chain.find? (·.entry.id == frame.entry.id)).getD frame) } } := by
  simp only [State.rewriteFrames]

/-- **The counters of a parent cut as one key range** (`State.eraseCounters`) are the filter by parent they replace,
whatever the map: the slots of one parent are an interval of the key order (`RangeScopes.slot_interval`). -/
theorem eraseCounters_eq (counters : TreeMap ScopeSlot Nat compare) (parent : ScopeOccurrenceId) :
    State.eraseCounters counters parent = counters.filter fun slot _ => slot.parent != parent := by
  rw [State.eraseCounters, Range.eraseRange_eq_filter _ (RangeScopes.slot_interval parent _)]
  rfl

/-- Cutting the counters of each parent of a list is the filter by the list. -/
theorem foldl_eraseCounters (parents : List ScopeOccurrenceId) (counters : TreeMap ScopeSlot Nat compare) :
    parents.foldl State.eraseCounters counters = counters.filter fun slot _ => !parents.contains slot.parent := by
  induction parents generalizing counters with
  | nil => exact (Keyed.filter_eq_self fun _ _ _ => rfl).symm
  | cons parent rest ih =>
    rw [List.foldl_cons, ih, eraseCounters_eq]
    refine Std.ExtTreeMap.ext_getElem? fun slot => ?_
    simp only [Std.ExtTreeMap.getElem?_filter']
    cases counters[slot]? <;> by_cases named : slot.parent = parent <;> by_cases later : slot.parent ∈ rest <;>
      simp [Option.filter, named, later]

/-- `State.clearInside` drops what lies inside the scope occurrence, its own record kept, and journals the cancellations
in `draft`, as it reads and cuts them: by key range (`State.clearedOccurrences`, `State.clearedItems`,
`State.occurrencesWithin`, `State.scopesBelow`), `gone` the busy marks it releases, which both `busyCount` and `idled`
read. The one equation of the clearing whatever the state; `clearInside_eq_of` reads it as the filters it replaces. -/
theorem clearInside_eq (s : State) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    let gone := (tokensTake s.tokensIn (s.subtree le scope)).2.2 ++
      (s.batchTokens.filter ((s.subtree le scope).contains ·.busyScope)).map (·.busyScope) ++
      (s.clearedItems scope keep).flatMap OpenItem.busy ++
      ((s.occurrencesWithin scope).filter fun occurrence =>
        (s.subtree le scope).contains occurrence.scope && !keep.contains occurrence.id).flatMap Occurrence.busy ++
      ((s.scopesBelow scope).filter (((s.subtree le scope).filter (· != scope)).contains ·.id)).filterMap (·.parent) ++
      ((s.parkedWithin scope).map (·.occurrence.scope) ++ (s.heldWithin scope).map (·.scope)).filter
        (s.subtree le scope).contains
    ∃ draft, s.clearInside le scope keep =
    { s with
      batchTokens := s.batchTokens.filter (!(s.subtree le scope).contains ·.busyScope)
      queuedTokens := (tokensTake s.tokensIn (s.subtree le scope)).2.1.foldl (·.erase ·) s.queuedTokens
      tokensIn := (tokensTake s.tokensIn (s.subtree le scope)).1
      openItems := s.openItems.filter fun key _ => !(s.clearedItems scope keep).any (·.id == key)
      attached := (s.clearedItems scope keep).foldl (fun index item => itemsDrop index item.id item.attachedTo) s.attached
      elements := (s.clearedItems scope keep).foldl (fun index item => itemsDrop index item.id item.byElement) s.elements
      itemOrdinals := s.itemOrdinals.filter fun id _ => !(s.clearedOccurrences le scope keep).any (·.id == id)
      occurrenceMap := s.occurrenceMap.filter fun key _ => !(s.clearedOccurrences le scope keep).any (·.id == key)
      refs := (s.clearedOccurrences le scope keep).foldl (fun refs occurrence => s.refsErase refs occurrence.id) s.refs
      scopeMap := s.scopeMap.filter fun key _ => !State.below scope.segments key.segments
      owners := (s.scopesBelow scope).foldl (fun index entry => ownersDrop index entry.id entry.occurrence) s.owners
      scopeOrdinals := s.scopeOrdinals.filter fun slot _ => !((s.subtree le scope).filter (· != scope)).contains slot.parent
      occurrenceOrdinals := s.occurrenceOrdinals.filter fun slot _ => !((s.subtree le scope).filter (· != scope)).contains slot.parent
      variables := s.variables.filter fun x _ => !((s.subtree le scope).filter (· != scope)).contains x
      interrupted := s.interrupted.filter fun x _ => !((s.subtree le scope).filter (· != scope)).contains x
      endRaised := s.endRaised.filter fun id _ => !(s.clearedOccurrences le scope keep).any (·.id == id)
      slots := {
        parkedMap := s.slots.parkedMap.filter fun occurrence _ => !(s.subtree le scope).contains occurrence.scope
        parkedIndex := s.slots.parkedIndex.filter fun place _ => !(s.subtree le scope).contains place.scope
        parkedBy := parkedReport s.slots.parkedBy s.issuing ((s.parkedWithin scope).filter ((s.subtree le scope).contains ·.occurrence.scope))
        heldMap := s.slots.heldMap.filter fun occurrence _ => !(s.subtree le scope).contains occurrence.scope
        multiInstanceMap := clearRuns (fun body => (s.scopeOf? body).bind (·.occurrence)) s.slots.multiInstanceMap
          (s.subtree le scope)
        touchedBodies := s.slots.touchedBodies
        compensation := { s.slots.compensation.dropScopes (s.subtree le scope) with
          retained := (s.slots.compensation.dropRetainedIn ((s.subtree le scope).filter (· != scope))).retained
          retainedIn := (s.slots.compensation.dropRetainedIn ((s.subtree le scope).filter (· != scope))).retainedIn }
        instances := s.slots.instances.filter fun root _ => !((s.subtree le scope).filter (· != scope)).contains root }
      draft
      calledIn := countUnmark s.calledIn (s.calledBelow scope)
      leftInstances := leftRecord s.leftInstances (s.calledBelow scope)
      busyCount := busyUnmark s.busyCount gone
      reachIn := reachUnmark s.reachIn (s.clearedReach scope (s.clearedItems scope keep)
        (tokensTake s.tokensIn (s.subtree le scope)).2.1)
      reporting := s.reachReported ((s.clearedReach scope (s.clearedItems scope keep) (tokensTake s.tokensIn (s.subtree le scope)).2.1).map (·.1) ++ s.slots.compensation.dropReach (s.subtree le scope)) ((s.clearedOccurrences le scope keep).map (·.id))
      idled := idleReport s.idled s.issuing gone } :=
  ⟨_, by
    simp only [State.clearInside, State.recordCancelled, featureSlotsClear_eq, insideHas_fun s le scope,
      contains_filter_ne, reachReported_def,
      Range.eraseRange_eq_filter _ (RangeScopes.below_interval scope), foldl_eraseCounters, Range.foldl_erase_eq_filter,
      Range.foldl_erase_map_eq_filter]
    rw [dropScopes_eq]⟩

/-- **`State.clearInside` drops what lies inside the scope occurrence** (`State.subtree`), its own record kept, and journals
the cancellations in `draft`, its key-range reads and cuts read as the filters they replace (`RangeKeyed`). -/
theorem clearInside_eq_of {s : State} (ready : RangeKeyed s) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    let gone := (tokensTake s.tokensIn (s.subtree le scope)).2.2 ++
      (s.batchTokens.filter ((s.subtree le scope).contains ·.busyScope)).map (·.busyScope) ++
      ((itemList s.openItems).filter fun item =>
        (s.subtree le scope).contains item.scope && !keep.contains item.id.occurrence).flatMap OpenItem.busy ++
      (s.occurrences.filter fun occurrence =>
        (s.subtree le scope).contains occurrence.scope && !keep.contains occurrence.id).flatMap Occurrence.busy ++
      (s.scopes.filter (((s.subtree le scope).filter (· != scope)).contains ·.id)).filterMap (·.parent) ++
      s.slots.keptAlive.filter (s.subtree le scope).contains
    ∃ draft, s.clearInside le scope keep =
    { s with
      batchTokens := s.batchTokens.filter (!(s.subtree le scope).contains ·.busyScope)
      queuedTokens := (tokensTake s.tokensIn (s.subtree le scope)).2.1.foldl (·.erase ·) s.queuedTokens
      tokensIn := (tokensTake s.tokensIn (s.subtree le scope)).1
      openItems := s.openItems.filter fun _ item => !(s.subtree le scope).contains item.scope || keep.contains item.id.occurrence
      attached := ((itemList s.openItems).filter fun item =>
        (s.subtree le scope).contains item.scope && !keep.contains item.id.occurrence).foldl
          (fun index item => itemsDrop index item.id item.attachedTo) s.attached
      elements := ((itemList s.openItems).filter fun item =>
        (s.subtree le scope).contains item.scope && !keep.contains item.id.occurrence).foldl
          (fun index item => itemsDrop index item.id item.byElement) s.elements
      itemOrdinals := s.itemOrdinals.filter fun id _ => !((s.subtree le scope).reverse.flatMap fun current =>
        (s.occurrences.filter fun occurrence => occurrence.scope == current && !keep.contains occurrence.id).mergeSort
          fun a b => le a.position b.position).any (·.id == id)
      occurrenceMap := s.occurrenceMap.filter fun _ occurrence => !(s.subtree le scope).contains occurrence.scope || keep.contains occurrence.id
      refs := (s.clearInside le scope keep).refs
      scopeMap := s.scopeMap.filter fun key _ => !State.below scope.segments key.segments
      owners := (s.scopesBelow scope).foldl (fun index entry => ownersDrop index entry.id entry.occurrence) s.owners
      scopeOrdinals := s.scopeOrdinals.filter fun slot _ => !((s.subtree le scope).filter (· != scope)).contains slot.parent
      occurrenceOrdinals := s.occurrenceOrdinals.filter fun slot _ => !((s.subtree le scope).filter (· != scope)).contains slot.parent
      variables := s.variables.filter fun x _ => !((s.subtree le scope).filter (· != scope)).contains x
      interrupted := s.interrupted.filter fun x _ => !((s.subtree le scope).filter (· != scope)).contains x
      endRaised := s.endRaised.filter fun id _ => !(s.clearedOccurrences le scope keep).any (·.id == id)
      slots := { s.slots with
        parkedMap := s.slots.parkedMap.filter fun occurrence _ => !(s.subtree le scope).contains occurrence.scope
        parkedIndex := s.slots.parkedIndex.filter fun place _ => !(s.subtree le scope).contains place.scope
        parkedBy := parkedReport s.slots.parkedBy s.issuing ((s.parkedWithin scope).filter ((s.subtree le scope).contains ·.occurrence.scope))
        heldMap := s.slots.heldMap.filter fun _ held => !(s.subtree le scope).contains held.scope
        multiInstanceMap := clearRuns (fun body => (s.scopeOf? body).bind (·.occurrence)) s.slots.multiInstanceMap (s.subtree le scope)
        compensation := { s.slots.compensation.dropScopes (s.subtree le scope) with
          retained := (s.slots.compensation.dropRetainedIn ((s.subtree le scope).filter (· != scope))).retained
          retainedIn := (s.slots.compensation.dropRetainedIn ((s.subtree le scope).filter (· != scope))).retainedIn }
        instances := s.slots.instances.filter fun root _ => !((s.subtree le scope).filter (· != scope)).contains root }
      draft
      calledIn := countUnmark s.calledIn (s.calledBelow scope)
      leftInstances := leftRecord s.leftInstances (s.calledBelow scope)
      busyCount := busyUnmark s.busyCount gone
      reachIn := reachUnmark s.reachIn (s.clearedReach scope ((itemList s.openItems).filter fun item =>
        (s.subtree le scope).contains item.scope && !keep.contains item.id.occurrence) (tokensTake s.tokensIn (s.subtree le scope)).2.1)
      reporting := s.reachReported ((s.clearedReach scope ((itemList s.openItems).filter fun item => (s.subtree le scope).contains item.scope && !keep.contains item.id.occurrence) (tokensTake s.tokensIn (s.subtree le scope)).2.1).map (·.1) ++ s.slots.compensation.dropReach (s.subtree le scope)) ((s.clearedOccurrences le scope keep).map (·.id))
      idled := idleReport s.idled s.issuing gone } := by
  obtain ⟨draft, made⟩ := clearInside_eq (le := le) s scope keep
  refine ⟨draft, ?_⟩
  rw [made, cleared_gone_eq ready, clearedItems_eq ready, clearedItems_cut_eq ready, clearedOccurrences_eq ready,
    clearedOccurrences_cut_eq ready, keptAlive_subtree ready.held le scope,
    heldFilter_eq ready.held fun held => !(s.subtree le scope).contains held]

/-- Clearing keeps a state `RangeKeyed`: it only cuts. -/
theorem clearInside_rangeKeyed {s : State} (ready : RangeKeyed s) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    RangeKeyed (s.clearInside le scope keep) := by
  obtain ⟨_, made⟩ := clearInside_eq (le := le) s scope keep
  rw [made]
  exact ready.sub (ScopesSub.filter _ _) (OccurrencesSub.filter _ _) (ItemsSub.filter _ _) fun k v found => by rw [Std.ExtTreeMap.getElem?_filter'] at found; exact (Option.filter_eq_some_iff.mp found).1

/-- The scope occurrences a clearing keeps, by key: those whose keys lie outside the key range strictly below the cleared
one, whatever the state (`clearInside_eq`). -/
theorem clearInside_scopeMap_keys (s : State) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    (s.clearInside le scope keep).scopeMap = s.scopeMap.filter fun key _ => !State.below scope.segments key.segments := by
  obtain ⟨_, made⟩ := clearInside_eq (le := le) s scope keep
  rw [made]

theorem clearInside_scopes_keys (s : State) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    (s.clearInside le scope keep).scopes = scopeList (s.scopeMap.filter fun key _ => !State.below scope.segments key.segments) := by
  rw [scopes_eq, clearInside_scopeMap_keys]

/-- **The scope occurrences a clearing cuts by key range** (`eraseRange`, DC21) are those its subtree nests: under the
keyed invariant (`Distinct.scopesKeyed`, which `WellFormed` carries at every body operation of a closure, as
`Proofs.FrameAlongside.clearInside` and `leaveScope` receive it), a key lies strictly below the cleared scope
occurrence exactly when the scope occurrence it holds is nested in the subtree (`RangeScopes.nested_contains`). -/
theorem clearInside_scopeMap {s : State} (keyed : ScopesKeyed s.scopeMap) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    (s.clearInside le scope keep).scopeMap =
      s.scopeMap.filter fun _ entry => !((s.subtree le scope).filter (· != scope)).contains entry.id := by
  rw [clearInside_scopeMap_keys]
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  rw [Std.ExtTreeMap.getElem?_filter', Std.ExtTreeMap.getElem?_filter']
  cases found : s.scopeMap[k]? with
  | none => rfl
  | some entry => simp only [Option.filter, RangeScopes.nested_contains s le scope k entry keyed found]

/-- Clearing keeps the scope occurrences outside the subtree below `scope`: the first clause of `Cleared`. -/
theorem clearInside_mem_scopes {s : State} (keyed : ScopesKeyed s.scopeMap) (scope : ScopeOccurrenceId) (keep : List OccurrenceId)
    (entry : ScopeOccurrence) : entry ∈ (s.clearInside le scope keep).scopes ↔
      entry ∈ s.scopes ∧ (!((s.subtree le scope).filter (· != scope)).contains entry.id) = true := by
  rw [scopes_eq, scopes_eq, clearInside_scopeMap keyed]
  exact mem_scopeList_filter_val

/-- Clearing inside a scope occurrence keeps the counters of the scope occurrences that remain, so every history grows. -/
theorem clearInside_grows {s : State} (keyed : ScopesKeyed s.scopeMap) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    ScopeGrows s (s.clearInside le scope keep) := by
  refine .shrink (fun _ member => ?_) (fun parent standing _ => ?_)
    (.of_eq (by simp [State.clearInside, State.recordCancelled]))
  · obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp member
    exact List.mem_map.mpr ⟨entry, ((clearInside_mem_scopes keyed scope keep entry).mp inside).1, rfl⟩
  obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp standing
  have kept := ((clearInside_mem_scopes keyed scope keep entry).mp inside).2
  simp only [State.clearInside, State.recordCancelled, foldl_eraseCounters]
  exact getD_filter_keep fun _ => kept

/-- Clearing keeps the occurrence counters of the scope occurrences that stay. -/
theorem clearInside_counters {s : State} (keyed : ScopesKeyed s.scopeMap) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    ∀ x ∈ scopeIds (s.clearInside le scope keep), ∀ element,
      occurrenceCount (s.clearInside le scope keep) x element = occurrenceCount s x element := by
  intro x standing element
  obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp standing
  have kept := ((clearInside_mem_scopes keyed scope keep entry).mp inside).2
  simp only [occurrenceCount, State.clearInside, State.recordCancelled, foldl_eraseCounters]
  exact getD_filter_keep fun _ => kept

/-- `State.clearInside` drops the tokens inside the scope occurrence from both token queues and keeps the signals. -/
theorem clearInside_queues (s : State) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    QueuesKept s (s.clearInside le scope keep) :=
  ⟨by simp [State.clearInside, State.recordCancelled], by simp [State.clearInside, State.recordCancelled],
    fun _ _ found => by simpa [State.clearInside, State.recordCancelled] using found,
    fun _ _ found => by
      simp only [State.clearInside, State.recordCancelled, Range.foldl_erase_getElem?] at found
      split at found
      · cases found
      · exact found⟩

/-- A well-formed state's runs are each keyed by the occurrence that owns its body's scope occurrence
(`RenameCovered.bodies`), so a clearing and `Step.scopeRole` read a body scope occurrence's run by its owner
(`clearRuns_eq`, `instanceRunning_eq`). -/
theorem WellFormed.bodiesOwned {s : State} (formed : WellFormed program s) :
    BodiesOwned (fun body => (s.scopeOf? body).bind (·.occurrence)) s.slots.multiInstanceMap := fun k v found => by
  obtain ⟨standing, link⟩ := formed.covered.bodies k v found
  obtain ⟨entry, member, named⟩ := List.mem_map.mp standing
  show (s.scopeOf? v.scope).bind (·.occurrence) = some k
  rw [← named, scopeOf?_of_mem formed.distinct.scopesKeyed member]
  exact (link entry member named).2

/-- `State.clearInside` keeps the instance slot of every scope occurrence that stands after it and adds none: those
strictly within `scope` go with their scope occurrences. -/
theorem clearInside_instanceSlots {s : State} (formed : WellFormed program s) {scope : ScopeOccurrenceId}
    (present : scope ∈ scopeIds s) (keep : List OccurrenceId) :
    (∀ x ∈ scopeIds (s.clearInside le scope keep),
      (s.clearInside le scope keep).slots.instances[x]? = s.slots.instances[x]?) ∧
    ∀ k v, (s.clearInside le scope keep).slots.instances[k]? = some v →
      s.slots.instances[k]? = some v ∧ ¬ StrictlyWithin s k scope := by
  have mem := subtree_iff (le := le) formed present
  refine ⟨fun x member => ?_, fun k v found => ?_⟩
  · obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp member
    have outside : ¬ StrictlyWithin s entry.id scope := by
      rw [clearInside_mem_scopes formed.distinct.scopesKeyed] at inside; simp [mem] at inside
      exact fun strict => strict.2 (inside.2 strict.1)
    simp only [State.clearInside, State.recordCancelled, featureSlotsClear_eq, Std.ExtTreeMap.getElem?_filter']
    by_cases nested : Within s entry.id scope
    · have same : entry.id = scope := Classical.byContradiction fun other => outside ⟨nested, other⟩
      simp [same]
      cases s.slots.instances[scope]? <;> rfl
    · simp [mem, nested]
      cases s.slots.instances[entry.id]? <;> rfl
  · simp only [State.clearInside, State.recordCancelled, featureSlotsClear_eq, Std.ExtTreeMap.getElem?_filter',
      Option.filter_eq_some_iff] at found
    refine ⟨found.1, fun strict => ?_⟩
    have inside : k ∈ (s.subtree le scope).filter (· != scope) :=
      List.mem_filter.mpr ⟨(mem k).mpr strict.1, bne_iff_ne.mpr strict.2⟩
    simp [inside] at found

/-- `State.clearInside` of a present scope occurrence of a well-formed state is `Cleared`. -/
theorem clearInside_cleared {s : State} (formed : WellFormed program s) {scope : ScopeOccurrenceId} (present : scope ∈ scopeIds s)
    (keep : List OccurrenceId) : Cleared s (s.clearInside le scope keep) scope keep := by
  have mem := subtree_iff (le := le) formed present
  obtain ⟨_, made⟩ := clearInside_eq_of formed.rangeKeyed (le := le) scope keep
  have cutList : (s.clearInside le scope keep).occurrences = occurrenceList (s.occurrenceMap.filter fun _ occurrence =>
      !(s.subtree le scope).contains occurrence.scope || keep.contains occurrence.id) := by rw [occurrences_eq, made]
  have cutOccurrences : (s.clearInside le scope keep).occurrenceMap = s.occurrenceMap.filter fun _ occurrence =>
      !(s.subtree le scope).contains occurrence.scope || keep.contains occurrence.id := by rw [made]
  have cutItems : (s.clearInside le scope keep).openItems = s.openItems.filter fun _ item =>
      !(s.subtree le scope).contains item.scope || keep.contains item.id.occurrence := by rw [made]
  have cutOrdinals : (s.clearInside le scope keep).itemOrdinals = s.itemOrdinals.filter fun id _ =>
      !((s.subtree le scope).reverse.flatMap fun current =>
        (s.occurrences.filter fun occurrence => occurrence.scope == current && !keep.contains occurrence.id).mergeSort
          fun a b => le a.position b.position).any (·.id == id) := by rw [made]
  have scopes : ∀ entry, entry ∈ (s.clearInside le scope keep).scopes ↔ entry ∈ s.scopes ∧ ¬ StrictlyWithin s entry.id scope := by
    intro entry
    rw [clearInside_mem_scopes formed.distinct.scopesKeyed]; simp [mem, StrictlyWithin]
  have fewer : ScopesSub (s.clearInside le scope keep).scopeMap s.scopeMap := by
    rw [clearInside_scopeMap formed.distinct.scopesKeyed]; exact ScopesSub.filter _ _
  have ordinals : ∀ occurrence ∈ (s.clearInside le scope keep).occurrences,
      (s.clearInside le scope keep).itemOrdinals.getD occurrence.id 0 = s.itemOrdinals.getD occurrence.id 0 := by
    intro occurrence member
    rw [occurrences_eq, cutOccurrences] at member
    rw [cutOrdinals]
    simp only [occurrences_eq, occurrenceList_filter_val] at member ⊢
    obtain ⟨old, stays⟩ := List.mem_filter.mp member
    refine getD_filter_keep fun _ => ?_
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, beq_iff_eq]
    intro removed inRemoved same
    simp only [List.mem_flatMap, List.mem_reverse, List.mem_mergeSort, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
      Bool.not_eq_eq_eq_not, Bool.not_true] at inRemoved
    obtain ⟨current, inside, held, rest⟩ := inRemoved
    obtain ⟨sameScope, kept⟩ := rest
    have := nodup_map_eq formed.distinct.occurrences held old same
    subst this
    simp [sameScope ▸ inside] at stays
    simp [stays] at kept
  refine {
      scopes := scopes, occurrences := fun occurrence => ?_, items := fun item => ?_, tokens := fun token => ?_,
      variables := fun x entries => by
        simp [State.clearInside, State.recordCancelled, Range.foldl_erase_eq_filter, -Std.ExtTreeMap.getElem?_filter,
          Std.ExtTreeMap.getElem?_filter', Option.filter_eq_some_iff, mem, StrictlyWithin], scopesSub := fewer,
      occurrencesSub := by rw [cutOccurrences]; exact OccurrencesSub.filter _ _,
      occurrencesSublist := by
        simp only [occurrences_eq, cutOccurrences]; exact occurrenceList_filter_val_sublist _ _,
      scopeGrows := clearInside_grows formed.distinct.scopesKeyed scope keep,
      openItemsSub := by rw [cutItems]; exact ItemsSub.filter _ _, ordinals := ordinals, tokensSublist := ?_,
      instances := fun x member => ?_,
      instanceSlots := (clearInside_instanceSlots formed present keep).1,
      instanceKeys := (clearInside_instanceSlots formed present keep).2,
      activations := rfl, counters := clearInside_counters formed.distinct.scopesKeyed scope keep,
      signals := rfl, queues := clearInside_queues s scope keep, status := rfl, failure := rfl, journal := rfl,
      transitions := rfl, started := rfl,
      slots := ⟨fun _ member => ?_, fun _ member => ?_, fun _ member => ?_, fun indexed => clear_indexed indexed _ _ _,
        fun k v found => by
          simp [State.clearInside, State.recordCancelled, featureSlotsClear_eq, clearRuns_eq _ formed.bodiesOwned, -Std.ExtTreeMap.getElem?_filter,
            Std.ExtTreeMap.getElem?_filter', Option.filter_eq_some_iff] at found
          exact found.1⟩,
      marks := fun k mark => by simpa [State.clearInside, State.recordCancelled, featureSlotsClear_eq] using mark,
      compensationMarks := by
        simp only [State.clearInside, State.recordCancelled, featureSlotsClear_eq, dropRetainedIn_retained formed.retainedIn]
        exact ⟨fun _ _ found => getElem?_of_filter found, fun _ mark _ => mark, fun _ mark => mark⟩,
      parkedOutside := fun waiting member within => by
        simp only [State.clearInside, State.recordCancelled, featureSlotsClear_eq, clearRuns_eq _ formed.bodiesOwned, parked_eq, parkedList_filter_outside,
          List.mem_filter] at member
        simp at member
        exact member.2 ((mem waiting.occurrence.scope).mpr within),
      heldOutside := fun k v found within => by
        simp [State.clearInside, State.recordCancelled, featureSlotsClear_eq, clearRuns_eq _ formed.bodiesOwned, -Std.ExtTreeMap.getElem?_filter,
          Std.ExtTreeMap.getElem?_filter', Option.filter_eq_some_iff] at found
        exact found.2 ((formed.rangeKeyed.held k v found.1) ▸ (mem v.scope).mpr within),
      recordsOutside := fun k v found within => by
        simp [State.clearInside, State.recordCancelled, featureSlotsClear_eq, clearRuns_eq _ formed.bodiesOwned, -Std.ExtTreeMap.getElem?_filter,
          Std.ExtTreeMap.getElem?_filter', Option.filter_eq_some_iff] at found
        exact found.2 ((mem v.scope).mpr within),
      runsOutside := fun run member within => by
        simp only [State.clearInside, State.recordCancelled, featureSlotsClear_eq, clearRuns_eq _ formed.bodiesOwned, Compensations.runs] at member
        have kept := (mem_filter_scope (p := fun x => !(s.subtree le scope).contains x)).mp member
        have inside := (mem run.scope).mpr within
        simp [inside] at kept,
      bodies := by
        simp [State.clearInside, State.recordCancelled, featureSlotsClear_eq, clearRuns_eq _ formed.bodiesOwned, mem_subtree_inside, multiInstances_eq,
          multiInstanceList_filter_map, record_scope],
      issued := rfl, issuing := rfl, issueNext := rfl }
  rotate_left 3
  · simp only [allQueuedTokens, State.clearInside, State.recordCancelled, Range.foldl_erase_eq_filter,
      Std.ExtTreeMap.toList_filter]
    exact (List.filter_sublist.map _).append List.filter_sublist
  · obtain ⟨entry, inside, named⟩ := List.mem_map.mp member
    obtain ⟨old, outside⟩ := (scopes entry).mp inside
    refine named ▸ instanceOf_kept formed (fewer.keyed formed.distinct.scopesKeyed)
      (fun entry member orphan => (formed.rooted.2.1 entry ((scopes entry).mp member).1).mp orphan) rfl
      (List.mem_map.mpr ⟨entry, old, rfl⟩) fun above upper within => (scopes above).mpr ⟨upper, fun ⟨inner, other⟩ => ?_⟩
    have entryInside : Within s entry.id scope := within.trans inner
    refine outside ⟨entryInside, fun same => other ?_⟩
    rw [same] at within
    exact Within.antisymm formed (List.mem_map.mpr ⟨above, upper, rfl⟩) inner within
  iterate 3
    · simp only [State.clearInside, State.recordCancelled, featureSlotsClear_eq, clearRuns_eq _ formed.bodiesOwned, multiInstances_eq,
        multiInstanceList_filter_map, record_scope, runs_eq, runList_filter, parked_eq, parkedList_filter_outside] at member
      exact (List.mem_filter.mp member).1
  all_goals simp [↓cutList, ↓cutItems, State.clearInside, State.recordCancelled, insideHas_fun s le scope, mem,
    mem_itemList_filter formed.distinct.items,
    allQueuedTokens, formed.tokensIn.erase_taken, Std.ExtTreeMap.toList_filter, or_and_right, occurrences_eq,
    occurrenceList_filter_val]

/-- Clearing a present scope occurrence of a well-formed state journals each begun occurrence it removes once, under
its key: those within the scope occurrence that it does not keep. -/
theorem clearInside_ends {s : State} (formed : WellFormed program s) {scope : ScopeOccurrenceId}
    (present : scope ∈ scopeIds s) (keep : List OccurrenceId) :
    ∃ gone : List Occurrence,
      (s.clearInside le scope keep).draft.ended = s.draft.ended ++ gone.map (fun o => (key s o, Terminal.cancelled)) ∧
      (gone.map (·.id)).Nodup ∧
      ∀ o, o ∈ gone ↔ o ∈ s.occurrences ∧ o.begun = true ∧ Within s o.scope scope ∧ o.id ∉ keep := by
  have tree : (s.subtree le scope).Nodup := subtree_nodup s le scope
  have mem := subtree_iff (le := le) formed present
  let removed := (s.subtree le scope).reverse.flatMap fun current =>
    (s.occurrences.filter fun occurrence => occurrence.scope == current && !keep.contains occurrence.id).mergeSort
      fun a b => le a.position b.position
  refine ⟨removed.filter (·.begun), ?_, ?_, fun o => ?_⟩
  · simp [State.clearInside, State.recordCancelled, clearedOccurrences_eq formed.rangeKeyed, removed, keyOf_eq]
  · refine (List.Sublist.map _ List.filter_sublist).nodup ?_
    rw [List.map_flatMap]
    refine List.pairwise_flatMap.mpr ⟨fun current _ => ((List.mergeSort_perm _ _).map _).nodup_iff.mpr
      (formed.distinct.occurrences.sublist (List.filter_sublist.map _)), ?_⟩
    refine (List.pairwise_reverse.mpr (tree.imp Ne.symm)).imp_of_mem fun inFirst inSecond apart => ?_
    intro id one _ two equal
    subst equal
    obtain ⟨first, firstIn, rfl⟩ := List.mem_map.mp one
    obtain ⟨second, secondIn, same⟩ := List.mem_map.mp two
    obtain ⟨firstMember, firstAt⟩ := List.mem_filter.mp (List.mem_mergeSort.mp firstIn)
    obtain ⟨secondMember, secondAt⟩ := List.mem_filter.mp (List.mem_mergeSort.mp secondIn)
    obtain rfl := nodup_map_eq formed.distinct.occurrences secondMember firstMember same
    simp only [Bool.and_eq_true, beq_iff_eq] at firstAt secondAt
    exact apart (firstAt.1.symm.trans secondAt.1)
  · simp only [List.mem_filter, removed, List.mem_flatMap, List.mem_reverse, List.mem_mergeSort, Bool.and_eq_true, beq_iff_eq,
      Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, mem]
    constructor
    · rintro ⟨⟨_, inside, member, rfl, outside⟩, begun⟩
      exact ⟨member, begun, inside, outside⟩
    · rintro ⟨member, begun, inside, outside⟩
      exact ⟨⟨_, inside, member, rfl, outside⟩, begun⟩

/-- Clearing keeps the scope occurrences keyed: it cuts keys and writes none. -/
theorem clearInside_keyed {s : State} (keyed : ScopesKeyed s.scopeMap) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    ScopesKeyed (s.clearInside le scope keep).scopeMap := by
  rw [clearInside_scopeMap_keys]
  exact Keyed.keyedOn_filter keyed _

/-- Clearing keeps the token index coherent: it takes the scope occurrences it clears off the index and their keys off
the queue. -/
theorem clearInside_tokensIn {s : State} (indexed : TokensIndexed s) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    TokensIndexed (s.clearInside le scope keep) := by
  obtain ⟨_, made⟩ := clearInside_eq (le := le) s scope keep
  rw [made]
  exact indexed.cleared _

/-- What clearing keeps of the queued tokens, the queue's part read off the token index: those outside the subtree. -/
theorem clearInside_queued {s : State} (indexed : TokensIndexed s) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    allQueuedTokens (s.clearInside le scope keep) = (allQueuedTokens s).filter (!(s.subtree le scope).contains ·.busyScope) := by
  obtain ⟨_, made⟩ := clearInside_eq (le := le) s scope keep
  rw [made]
  simp only [allQueuedTokens, indexed.erase_taken, Std.ExtTreeMap.toList_filter, List.filter_append, List.filter_map]
  rfl

/-- Leaving a scope occurrence keeps the slots its clearing leaves but the compensation records it retains and its
instance entry. -/
theorem leaveScope_slots_eq (s : State) (scope : ScopeOccurrenceId) :
    (s.leaveScope le scope).slots = { (s.clearInside le scope).slots with
      compensation := (s.clearInside le scope).slots.compensation.dropRetainedIn [scope]
      instances := (s.clearInside le scope).slots.instances.erase scope } := by
  simp only [State.leaveScope]

/-- Clearing keeps only Multi-Instance records it had (`clearRuns_sub`). -/
theorem clearInside_records {s : State} (scope : ScopeOccurrenceId) (keep : List OccurrenceId) {k : OccurrenceId}
    {v : MultiInstanceRecord} (found : (s.clearInside le scope keep).slots.multiInstanceMap[k]? = some v) :
    s.slots.multiInstanceMap[k]? = some v := by
  obtain ⟨_, made⟩ := clearInside_eq (le := le) s scope keep
  rw [made] at found
  exact clearRuns_sub _ found

/-- Leaving a scope occurrence keeps only Multi-Instance records it had. -/
theorem leaveScope_records {s : State} (scope : ScopeOccurrenceId) {k : OccurrenceId} {v : MultiInstanceRecord}
    (found : (s.leaveScope le scope).slots.multiInstanceMap[k]? = some v) : s.slots.multiInstanceMap[k]? = some v := by
  rw [leaveScope_slots_eq, dropRetainedIn_eq] at found
  exact clearInside_records scope [] found

/-- Clearing moves the running-context index with the runs it drops (`FeatureSlots.clear`), so a coherent index stays
coherent. -/
theorem clearInside_indexed {s : State} (indexed : HoldersIndexed s.slots.compensation) (scope : ScopeOccurrenceId)
    (keep : List OccurrenceId) : HoldersIndexed (s.clearInside le scope keep).slots.compensation := by
  obtain ⟨_, made⟩ := clearInside_eq s scope keep
  rw [made]
  exact dropScopes_indexed indexed _

/-- Leaving a scope occurrence keeps the index its clearing keeps. -/
theorem leaveScope_indexed {s : State} (indexed : HoldersIndexed s.slots.compensation) (scope : ScopeOccurrenceId) :
    HoldersIndexed (s.leaveScope le scope).slots.compensation := by
  rw [leaveScope_slots_eq, dropRetainedIn_eq]
  exact clearInside_indexed indexed scope []

/-- Clearing keeps the retained-record index coherent: it erases the records of the scope occurrences it removes by
the index's keys (`dropRetainedIn_indexed`). -/
theorem clearInside_retainedIn {s : State} (indexed : RetainedIndexed s.slots.compensation) (scope : ScopeOccurrenceId)
    (keep : List OccurrenceId) : RetainedIndexed (s.clearInside le scope keep).slots.compensation := by
  obtain ⟨_, made⟩ := clearInside_eq s scope keep
  rw [made]
  have dropped := dropRetainedIn_indexed indexed ((s.subtree le scope).filter (· != scope))
  exact dropped

/-- Leaving a scope occurrence keeps the retained-record index coherent. -/
theorem leaveScope_retainedIn {s : State} (indexed : RetainedIndexed s.slots.compensation) (scope : ScopeOccurrenceId) :
    RetainedIndexed (s.leaveScope le scope).slots.compensation := by
  rw [leaveScope_slots_eq]
  exact dropRetainedIn_indexed (clearInside_retainedIn indexed scope []) [scope]

theorem clearInside_registry {s : State} (at_ : RegistryCompact s.slots.compensation) (scope : ScopeOccurrenceId)
    (keep : List OccurrenceId) : RegistryCompact (s.clearInside le scope keep).slots.compensation := by
  obtain ⟨_, made⟩ := clearInside_eq s scope keep
  rw [made]
  have dropped := at_.dropScopes (s.subtree le scope)
  have retained := (at_.dropRetainedIn ((s.subtree le scope).filter (· != scope))).retainedIn
  exact ⟨dropped.holders, dropped.resumes, dropped.triggers, retained⟩

theorem clearInside_indexes {s : State} (at_ : IndexesCompact s) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    IndexesCompact (s.clearInside le scope keep) := by
  obtain ⟨_, made⟩ := clearInside_eq s scope keep
  rw [made]
  exact ⟨at_.tokensIn.tokensTake _, countUnmark_noZero at_.calledIn _, at_.offerRounds⟩

theorem leaveScope_registry {s : State} (at_ : RegistryCompact s.slots.compensation) (scope : ScopeOccurrenceId) :
    RegistryCompact (s.leaveScope le scope).slots.compensation := by
  rw [leaveScope_slots_eq]
  exact (clearInside_registry at_ scope []).dropRetainedIn [scope]

/-- `State.leaveScope` clears the scope occurrence, then removes it and its variable set, and keeps the instance. -/
theorem leaveScope_eq (s : State) (scope : ScopeOccurrenceId) :
    s.leaveScope le scope = { s.clearInside le scope with
      scopeMap := (s.clearInside le scope).scopeMap.erase scope
      owners := ownersDrop (s.clearInside le scope).owners scope (ownerIn (s.clearInside le scope).scopeMap scope)
      scopeOrdinals := (s.clearInside le scope).scopeOrdinals.filter fun slot _ => slot.parent != scope
      occurrenceOrdinals := (s.clearInside le scope).occurrenceOrdinals.filter fun slot _ => slot.parent != scope
      variables := (s.clearInside le scope).variables.erase scope
      interrupted := (s.clearInside le scope).interrupted.erase scope
      draft := { (s.clearInside le scope).draft with
        frames := (s.clearInside le scope).draft.frames ++ (s.clearInside le scope).framesOf [scope] }
      slots := { (s.clearInside le scope).slots with
        compensation := (s.clearInside le scope).slots.compensation.dropRetainedIn [scope]
        instances := (s.clearInside le scope).slots.instances.erase scope }
      busyCount := busyUnmark (s.clearInside le scope).busyCount
        (((s.clearInside le scope).scopeMap[scope]?).toList.filterMap (·.parent))
      reachIn := reachUnmark (s.clearInside le scope).reachIn
        (((s.clearInside le scope).scopeMap[scope]?).toList.flatMap ScopeOccurrence.elementReach), reporting := (s.clearInside le scope).reachReported ((((s.clearInside le scope).scopeMap[scope]?).toList.flatMap ScopeOccurrence.elementReach).map (·.1))
      idled := idleReport (s.clearInside le scope).idled (s.clearInside le scope).issuing
        (((s.clearInside le scope).scopeMap[scope]?).toList.filterMap (·.parent))
      calledIn := countUnmark (s.clearInside le scope).calledIn ((s.clearInside le scope).calledAt scope)
      leftInstances := leftRecord (s.clearInside le scope).leftInstances ((s.clearInside le scope).calledAt scope) } ∧
    (s.leaveScope le scope).instanceId = s.instanceId := by
  simp [State.leaveScope, State.clearInside, State.recordCancelled, eraseCounters_eq, ownerIn]

theorem leaveScope_indexes {s : State} (at_ : IndexesCompact s) (scope : ScopeOccurrenceId) :
    IndexesCompact (s.leaveScope le scope) := by
  have cleared := clearInside_indexes (le := le) at_ scope []
  rw [(leaveScope_eq s scope).1]
  exact ⟨cleared.tokensIn, countUnmark_noZero cleared.calledIn _, cleared.offerRounds⟩

/-- Leaving keeps the scope occurrences keyed. -/
theorem leaveScope_keyed {s : State} (keyed : ScopesKeyed s.scopeMap) (scope : ScopeOccurrenceId) :
    ScopesKeyed (s.leaveScope le scope).scopeMap := by
  rw [(leaveScope_eq s scope).1]
  exact Keyed.keyedOn_erase (clearInside_keyed keyed scope []) _

/-- Leaving keeps a state `RangeKeyed`: it only cuts. -/
theorem leaveScope_rangeKeyed {s : State} (ready : RangeKeyed s) (scope : ScopeOccurrenceId) :
    RangeKeyed (s.leaveScope le scope) := by
  have cleared := clearInside_rangeKeyed (le := le) ready scope []
  rw [(leaveScope_eq s scope).1]
  exact cleared.sub (ScopesSub.erase _ _) (fun _ _ h => h) (ItemsSub.refl _) fun _ _ h => h

theorem leaveScope_tokensIn {s : State} (indexed : TokensIndexed s) (scope : ScopeOccurrenceId) :
    TokensIndexed (s.leaveScope le scope) := by
  rw [(leaveScope_eq s scope).1]
  exact clearInside_tokensIn indexed scope []

theorem leaveAll_tokensIn : ∀ (scopes : List ScopeOccurrence) (t : State), TokensIndexed t →
    TokensIndexed (scopes.foldl (fun state entry => state.leaveScope le entry.id) t)
  | [], _, indexed => indexed
  | entry :: rest, _, indexed => leaveAll_tokensIn rest _ (leaveScope_tokensIn indexed entry.id)

/-- Leaving keeps a sublist of the cleared list view, whatever the state. -/
theorem leaveScope_scopes_sublist (s : State) (scope : ScopeOccurrenceId) :
    (s.leaveScope le scope).scopes.Sublist (s.clearInside le scope).scopes := by
  rw [(leaveScope_eq s scope).1, scopes_eq, scopes_eq, scopeList_eq, scopeList_eq]
  exact Keyed.values_erase_sublist _ _

/-- **Leaving cuts its own scope occurrence by key** (`erase`), which under the keyed invariant filters the cleared list
view: a filter that reads only the value keeps the key order. -/
theorem leaveScope_scopes {s : State} (keyed : ScopesKeyed s.scopeMap) (scope : ScopeOccurrenceId) :
    (s.leaveScope le scope).scopes = (s.clearInside le scope).scopes.filter (·.id != scope) := by
  rw [(leaveScope_eq s scope).1, scopes_eq, scopes_eq, Keyed.erase_eq_filter_val (clearInside_keyed keyed scope []),
    scopeList_filter_val]

theorem clearInside_occurrences {s : State} (ready : RangeKeyed s) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    (s.clearInside le scope keep).occurrences = s.occurrences.filter fun occurrence =>
      !(s.subtree le scope).contains occurrence.scope || keep.contains occurrence.id := by
  obtain ⟨_, made⟩ := clearInside_eq_of (le := le) ready scope keep
  rw [made]; simp only [occurrenceList_toList]; exact Keyed.values_filter_val _ _

theorem clearInside_scopes {s : State} (keyed : ScopesKeyed s.scopeMap) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    (s.clearInside le scope keep).scopes = s.scopes.filter (!((s.subtree le scope).filter (· != scope)).contains ·.id) := by
  rw [scopes_eq, clearInside_scopeMap keyed]; simp only [scopeList_toList]; exact Keyed.values_filter_val _ _

/-- Clearing unmarks, from the index, the busy entries inside the subtree that it does not keep, its queued tokens read
off the token index (`tokensTake`). -/
theorem clearInside_busyCount {s : State} (ready : RangeKeyed s) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    (s.clearInside le scope keep).busyCount = busyUnmark s.busyCount
      ((tokensTake s.tokensIn (s.subtree le scope)).2.2 ++
        (s.batchTokens.filter ((s.subtree le scope).contains ·.busyScope)).map (·.busyScope) ++
        ((itemList s.openItems).filter fun item =>
          (s.subtree le scope).contains item.scope && !keep.contains item.id.occurrence).flatMap OpenItem.busy ++
        (s.occurrences.filter fun occurrence =>
          (s.subtree le scope).contains occurrence.scope && !keep.contains occurrence.id).flatMap Occurrence.busy ++
        (s.scopes.filter (((s.subtree le scope).filter (· != scope)).contains ·.id)).filterMap (·.parent) ++
        s.slots.keptAlive.filter (s.subtree le scope).contains) := by
  obtain ⟨_, made⟩ := clearInside_eq_of (le := le) ready scope keep
  rw [made]

/-- Leaving unmarks what clearing does, then its own entry's parent. -/
theorem leaveScope_busyCount {s : State} (keyed : ScopesKeyed s.scopeMap) (scope : ScopeOccurrenceId) :
    (s.leaveScope le scope).busyCount = busyUnmark (s.clearInside le scope).busyCount
      (((s.clearInside le scope).scopes.filter fun (entry : ScopeOccurrence) => entry.id == scope).filterMap (·.parent)) := by
  rw [(leaveScope_eq (le := le) s scope).1, scopes_eq, scopeList_eq,
    Keyed.values_filter_key (key := ScopeOccurrence.id) (clearInside_keyed keyed scope [])]

/-- Clearing reports what it unmarks (`State.idled`). -/
theorem clearInside_idled {s : State} (ready : RangeKeyed s) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    (s.clearInside le scope keep).idled = idleReport s.idled s.issuing
      ((tokensTake s.tokensIn (s.subtree le scope)).2.2 ++
        (s.batchTokens.filter ((s.subtree le scope).contains ·.busyScope)).map (·.busyScope) ++
        ((itemList s.openItems).filter fun item =>
          (s.subtree le scope).contains item.scope && !keep.contains item.id.occurrence).flatMap OpenItem.busy ++
        (s.occurrences.filter fun occurrence =>
          (s.subtree le scope).contains occurrence.scope && !keep.contains occurrence.id).flatMap Occurrence.busy ++
        (s.scopes.filter (((s.subtree le scope).filter (· != scope)).contains ·.id)).filterMap (·.parent) ++
        s.slots.keptAlive.filter (s.subtree le scope).contains) := by
  obtain ⟨_, made⟩ := clearInside_eq_of (le := le) ready scope keep
  rw [made]

theorem clearInside_issuing (s : State) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    (s.clearInside le scope keep).issuing = s.issuing := by
  obtain ⟨_, made⟩ := clearInside_eq (le := le) s scope keep
  rw [made]

/-- Leaving reports what clearing does, then its own entry's parent. -/
theorem leaveScope_idled {s : State} (keyed : ScopesKeyed s.scopeMap) (scope : ScopeOccurrenceId) :
    (s.leaveScope le scope).idled = idleReport (s.clearInside le scope).idled s.issuing
      (((s.clearInside le scope).scopes.filter fun (entry : ScopeOccurrence) => entry.id == scope).filterMap (·.parent)) := by
  rw [(leaveScope_eq (le := le) s scope).1, clearInside_issuing, scopes_eq, scopeList_eq,
    Keyed.values_filter_key (key := ScopeOccurrence.id) (clearInside_keyed keyed scope [])]

theorem leaveScope_issuing (s : State) (scope : ScopeOccurrenceId) :
    (s.leaveScope le scope).issuing = s.issuing := by
  rw [(leaveScope_eq (le := le) s scope).1, clearInside_issuing]

theorem leaveScope_occurrences_eq (s : State) (scope : ScopeOccurrenceId) :
    (s.leaveScope le scope).occurrences = (s.clearInside le scope).occurrences := by
  rw [(leaveScope_eq (le := le) s scope).1]

/-- Clearing a scope occurrence keeps the issue table: a removal retracts no issue (DC12). -/
theorem clearInside_issued (s : State) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    (s.clearInside le scope keep).issued = s.issued := by
  simp [State.clearInside, State.recordCancelled]

/-- Leaving a scope occurrence keeps the issue table. -/
theorem leaveScope_issued (s : State) (scope : ScopeOccurrenceId) : (s.leaveScope le scope).issued = s.issued := by
  rw [(leaveScope_eq s scope).1]
  exact clearInside_issued (le := le) s scope []

/-- Clearing a scope occurrence reads the reach reports only to add to them. -/
theorem clearInside_reports (u : State) (scope : ScopeOccurrenceId) (keep : List OccurrenceId)
    (reports : List ScopeOccurrenceId) :
    ({ u with reporting := reports }).clearInside le scope keep =
      { u.clearInside le scope keep with reporting := ({ u with reporting := reports }).clearInside le scope keep |>.reporting } := by
  have tree : ({ u with reporting := reports } : State).subtree = u.subtree :=
    funext fun le => funext fun scope => subtree_congr (s := u) (t := { u with reporting := reports }) rfl le scope
  have inside : ({ u with reporting := reports } : State).insideHas = u.insideHas :=
    funext fun scope => funext fun x => by simp only [insideHas_def]
  have keyed : key { u with reporting := reports } = key u := funext fun _ => key_congr (by apply instanceOf_congr <;> rfl)
  have scopes : ({ u with reporting := reports } : State).scopeOf? = u.scopeOf? := funext (scopeOf?_congr rfl)
  have erase : ({ u with reporting := reports } : State).refsErase = u.refsErase := refsErase_congr rfl rfl rfl
  simp only [scopes, erase, State.clearInside, State.recordCancelled, State.framesOf, tree, inside, keyed, occurrencesWithin_def, parkedWithin_def, heldWithin_def,
    itemsWithin_def, scopesBelow_def, clearedOccurrences_def, clearedItems_def, occurrencesAt_def, State.clearedReach, keyOf_eq, State.calledBelow]

/-- Leaving a scope occurrence reads the reach reports only to add to them. -/
theorem leaveScope_reports (u : State) (scope : ScopeOccurrenceId) (reports : List ScopeOccurrenceId) :
    ({ u with reporting := reports }).leaveScope le scope =
      { u.leaveScope le scope with reporting := ({ u with reporting := reports }).leaveScope le scope |>.reporting } := by
  have tree : ({ u with reporting := reports } : State).subtree = u.subtree :=
    funext fun le => funext fun scope => subtree_congr (s := u) (t := { u with reporting := reports }) rfl le scope
  have inside : ({ u with reporting := reports } : State).insideHas = u.insideHas :=
    funext fun scope => funext fun x => by simp only [insideHas_def]
  have keyed : key { u with reporting := reports } = key u := funext fun _ => key_congr (by apply instanceOf_congr <;> rfl)
  have scopes : ({ u with reporting := reports } : State).scopeOf? = u.scopeOf? := funext (scopeOf?_congr rfl)
  have erase : ({ u with reporting := reports } : State).refsErase = u.refsErase := refsErase_congr rfl rfl rfl
  simp only [erase, State.leaveScope, State.clearInside, State.recordCancelled, State.framesOf, scopeOf?_def, tree, inside, keyed, occurrencesWithin_def,
    parkedWithin_def, heldWithin_def, itemsWithin_def, scopesBelow_def, clearedOccurrences_def, clearedItems_def, occurrencesAt_def,
    State.clearedReach, keyOf_eq, calledAt_def, State.calledBelow]

/-- Leaving a scope occurrence from reports in another order leaves its reports in another order. -/
theorem leaveScope_reporting_perm (u : State) (scope : ScopeOccurrenceId) {reports : List ScopeOccurrenceId}
    (perm : u.reporting.Perm reports) :
    (u.leaveScope le scope).reporting.Perm (({ u with reporting := reports }).leaveScope le scope).reporting := by
  have tree : ({ u with reporting := reports } : State).subtree = u.subtree :=
    funext fun le => funext fun scope => subtree_congr (s := u) (t := { u with reporting := reports }) rfl le scope
  have inside : ({ u with reporting := reports } : State).insideHas = u.insideHas :=
    funext fun scope => funext fun x => by simp only [insideHas_def]
  have keyed : key { u with reporting := reports } = key u := funext fun _ => key_congr (by apply instanceOf_congr <;> rfl)
  have scopes : ({ u with reporting := reports } : State).scopeOf? = u.scopeOf? := funext (scopeOf?_congr rfl)
  have erase : ({ u with reporting := reports } : State).refsErase = u.refsErase := refsErase_congr rfl rfl rfl
  simp only [erase, State.leaveScope, State.clearInside, State.recordCancelled, State.framesOf, scopeOf?_def, tree, inside, keyed, occurrencesWithin_def,
    parkedWithin_def, heldWithin_def, itemsWithin_def, scopesBelow_def, clearedOccurrences_def, clearedItems_def, occurrencesAt_def,
    State.clearedReach, keyOf_eq, calledAt_def, State.calledBelow, reachReported_def]
  split <;> split <;> (try simp only [List.perm_append_left_iff]) <;> exact perm

theorem withoutRecord_reporting (s : State) (id : OccurrenceId) : (s.withoutRecord id).reporting = id.scope :: s.reporting := by
  simp only [State.withoutRecord]

theorem withoutRecord_eq (s : State) (id : OccurrenceId) : s.withoutRecord id =
    { s with
      occurrenceMap := s.occurrenceMap.erase id, reporting := id.scope :: s.reporting, refs := s.refsErase s.refs id
      itemOrdinals := s.itemOrdinals.erase id, endRaised := s.endRaised.erase id
      busyCount := busyUnmark s.busyCount ((s.occurrenceMap[id]?).toList.flatMap Occurrence.busy)
      idled := idleReport s.idled s.issuing ((s.occurrenceMap[id]?).toList.flatMap Occurrence.busy) } := by
  simp only [State.withoutRecord]

/-- **Removing a record cuts it by key** (`erase`), which under the occurrences' keyed invariant is the filter by
identifier it replaces. -/
theorem withoutRecord_eq_filter {s : State} (keyed : OccurrencesKeyed s.occurrenceMap) (id : OccurrenceId) :
    s.withoutRecord id = { s with
      occurrenceMap := s.occurrenceMap.filter fun _ occurrence => occurrence.id != id, reporting := id.scope :: s.reporting
      refs := s.refsErase s.refs id, itemOrdinals := s.itemOrdinals.erase id, endRaised := s.endRaised.erase id
      busyCount := busyUnmark s.busyCount ((occurrenceList s.occurrenceMap |>.filter fun (other : Occurrence) => other.id == id).flatMap Occurrence.busy)
      idled := idleReport s.idled s.issuing
        ((occurrenceList s.occurrenceMap |>.filter fun (other : Occurrence) => other.id == id).flatMap Occurrence.busy) } := by
  rw [withoutRecord_eq, Keyed.erase_eq_filter_val keyed, occurrenceList_eq,
    Keyed.values_filter_key (key := Occurrence.id) keyed]

/-- Removing a record filters the list view by identifier under the keyed invariant. -/
theorem withoutRecord_occurrences {s : State} (keyed : OccurrencesKeyed s.occurrenceMap) (id : OccurrenceId) :
    (s.withoutRecord id).occurrences = s.occurrences.filter (·.id != id) := by
  rw [withoutRecord_eq, occurrences_eq, occurrences_eq, Keyed.erase_eq_filter_val keyed, occurrenceList_filter_val]

/-- Leaving a scope occurrence keeps the occurrences keyed. -/
theorem leaveScope_occurrencesKeyed {s : State} (keyed : OccurrencesKeyed s.occurrenceMap) (scope : ScopeOccurrenceId) :
    OccurrencesKeyed (s.leaveScope le scope).occurrenceMap := by
  obtain ⟨_, made⟩ := clearInside_eq (le := le) s scope []
  rw [(leaveScope_eq s scope).1, made]
  exact occurrencesKeyed_filter keyed _

theorem leaveAll_occurrencesKeyed : ∀ (scopes : List ScopeOccurrence) (t : State), OccurrencesKeyed t.occurrenceMap →
    OccurrencesKeyed (scopes.foldl (fun state entry => state.leaveScope le entry.id) t).occurrenceMap
  | [], _, keyed => keyed
  | entry :: rest, _, keyed => leaveAll_occurrencesKeyed rest _ (leaveScope_occurrencesKeyed keyed entry.id)

/-- Removing a record keeps the scope occurrences and the instance identifier. -/
@[simp] theorem withoutRecord_scopes (s : State) (id : OccurrenceId) : (s.withoutRecord id).scopes = s.scopes := by
  rw [withoutRecord_eq]

@[simp] theorem withoutRecord_scopeMap (s : State) (id : OccurrenceId) : (s.withoutRecord id).scopeMap = s.scopeMap := by
  rw [withoutRecord_eq]

/-- Removing a record keeps a state `RangeKeyed`: it only cuts. -/
theorem withoutRecord_rangeKeyed {s : State} (ready : RangeKeyed s) (id : OccurrenceId) : RangeKeyed (s.withoutRecord id) := by
  rw [withoutRecord_eq]
  exact ready.sub (fun _ _ h => h) (Keyed.Sub.erase _ _) (ItemsSub.refl _) fun _ _ h => h

/-- `State.removeOccurrence` leaves the scope occurrences the owner index lists for the occurrence after removing its
record, whatever the state. -/
theorem removeOccurrence_def (s : State) (id : OccurrenceId) :
    s.removeOccurrence le id =
      ((s.ownedBy id).mergeSort fun a b => le a.position b.position).foldl
        (fun t entry => t.leaveScope le entry.id) (State.withoutRecord s id) := by
  simp [State.removeOccurrence, withoutRecord_eq, ownedBy_def]

/-- `State.removeOccurrence` leaves the scope occurrences the occurrence owns after removing its record, wherever the
owner index indexes them (`ownedBy_eq`). -/
theorem removeOccurrence_eq {s : State} (indexed : OwnersIndexed s) (id : OccurrenceId) :
    s.removeOccurrence le id =
      ((s.scopes.filter (·.occurrence == some id)).mergeSort fun a b => le a.position b.position).foldl
        (fun t entry => t.leaveScope le entry.id) (State.withoutRecord s id) := by
  rw [removeOccurrence_def, ownedBy_eq indexed]

theorem clearInside_reporting (s : State) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    (s.clearInside le scope keep).reporting = s.reachReported
      ((s.clearedReach scope (s.clearedItems scope keep) (tokensTake s.tokensIn (s.subtree le scope)).2.1).map (·.1) ++
        s.slots.compensation.dropReach (s.subtree le scope)) ((s.clearedOccurrences le scope keep).map (·.id)) := by
  simp only [State.clearInside, State.recordCancelled, reachReported_def]

theorem leaveScope_reporting (s : State) (scope : ScopeOccurrenceId) :
    (s.leaveScope le scope).reporting = (s.clearInside le scope).reachReported
      ((((s.clearInside le scope).scopeMap[scope]?).toList.flatMap ScopeOccurrence.elementReach).map (·.1)) := by
  simp only [State.leaveScope]

/-- Leaving a scope occurrence keeps every arrival parked outside it. -/
theorem leaveScope_parked_contains (s : State) {scope : ScopeOccurrenceId} {id : OccurrenceId}
    (outside : id.scope ∉ s.subtree le scope) :
    (s.leaveScope le scope).slots.parkedMap.contains id = s.slots.parkedMap.contains id := by
  rw [leaveScope_slots_eq, dropRetainedIn_eq]
  simp only [State.clearInside, State.recordCancelled, featureSlotsClear_eq, Std.ExtTreeMap.contains_eq_isSome_getElem?,
    Std.ExtTreeMap.getElem?_filter']
  cases s.slots.parkedMap[id]? <;> simp [outside]

/-- Clearing a scope occurrence takes the arrivals parked inside it. -/
theorem clearInside_parkedMap (s : State) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    (s.clearInside le scope keep).slots.parkedMap = s.slots.parkedMap.filter fun occurrence _ =>
      !(s.subtree le scope).contains occurrence.scope := by
  simp only [State.clearInside, State.recordCancelled, featureSlotsClear_eq]

/-- Removing a record no occurrence inside a scope occurrence holds leaves the occurrences clearing it removes. -/
theorem withoutRecord_clearedOccurrences (s : State) (id : OccurrenceId) (scope : ScopeOccurrenceId)
    (apart : ∀ occurrence ∈ s.occurrences, occurrence.id = id → occurrence.scope ∉ s.subtree le scope) (ready : RangeKeyed s) :
    (State.withoutRecord s id).clearedOccurrences le scope [] = s.clearedOccurrences le scope [] := by
  have tree : (State.withoutRecord s id).subtree le scope = s.subtree le scope :=
    subtree_congr (s := s) (t := State.withoutRecord s id) (by rw [withoutRecord_eq]) le scope
  have recorded : (State.withoutRecord s id).occurrences = s.occurrences.filter (·.id != id) :=
    withoutRecord_occurrences ready.occurrences id
  have sameAt : ∀ current ∈ (s.subtree le scope).reverse,
      ((s.occurrences.filter (·.id != id)).filter fun occurrence =>
        occurrence.scope == current && !([] : List OccurrenceId).contains occurrence.id) =
      s.occurrences.filter fun occurrence => occurrence.scope == current && !([] : List OccurrenceId).contains occurrence.id := by
    intro current inside
    rw [List.filter_filter]
    refine List.filter_congr fun occurrence member => ?_
    by_cases named : occurrence.id = id
    · have outside := apart occurrence member named
      have : occurrence.scope ≠ current := fun equal => outside (equal ▸ List.mem_reverse.mp inside)
      simp [this]
    · simp [named]
  have sorted : ∀ current ∈ (s.subtree le scope).reverse,
      (((s.occurrences.filter (·.id != id)).filter fun occurrence =>
        occurrence.scope == current && !([] : List OccurrenceId).contains occurrence.id).mergeSort fun a b => le a.position b.position) =
      (s.occurrences.filter fun occurrence => occurrence.scope == current && !([] : List OccurrenceId).contains occurrence.id).mergeSort
        fun a b => le a.position b.position :=
    fun current inside => by rw [sameAt current inside]
  have removed := congrArg List.flatten (List.map_congr_left sorted)
  simp only [← List.flatMap_def] at removed
  rw [clearedOccurrences_eq (withoutRecord_rangeKeyed ready id), clearedOccurrences_eq ready, tree, recorded]
  exact removed

/-- Marks read through a removal of `id` are the marks for occurrences other than `id`. -/
private theorem filter_contains_erase {l : List Occurrence} {m : Std.ExtTreeMap OccurrenceId Unit compare}
    {id : OccurrenceId} (apart : ∀ o ∈ l, o.id ≠ id) :
    l.filter (fun o => !(m.erase id).contains o.id) = l.filter (fun o => !m.contains o.id) :=
  List.filter_congr fun o member => by
    simp [Std.ExtTreeMap.contains_erase, Ne.symm (apart o member)]

/-- Leaving a scope occurrence that holds no record `id` commutes with removing the record on every field but the
counted indexes, the reference index and the reach reports, which `leaveScope_withoutRecord` compares. -/
theorem leaveScope_withoutRecord_stripped (s : State) (id : OccurrenceId) (scope : ScopeOccurrenceId)
    (apart : ∀ occurrence ∈ s.occurrences, occurrence.id = id → occurrence.scope ∉ s.subtree le scope) (ready : RangeKeyed s) :
    { (State.withoutRecord s id).leaveScope le scope with busyCount := ∅, idled := ∅, reporting := [], refs := ∅ } =
      { State.withoutRecord (s.leaveScope le scope) id with busyCount := ∅, idled := ∅, reporting := [], refs := ∅ } := by
  have tree : (State.withoutRecord s id).subtree le scope = s.subtree le scope :=
    subtree_congr (s := s) (t := State.withoutRecord s id) (by rw [withoutRecord_eq]) le scope
  have keyOf : (State.withoutRecord s id).keyOf = s.keyOf := funext fun occurrence => by
    rw [keyOf_eq, keyOf_eq]
    exact key_congr (instanceOf_congr (s := s) (t := State.withoutRecord s id) (by rw [withoutRecord_eq])
      (by rw [withoutRecord_eq]) _)
  have cleared := withoutRecord_clearedOccurrences (le := le) s id scope apart ready
  have items := clearedItems_congr (s := s) (t := State.withoutRecord s id) (by rw [withoutRecord_eq])
    (by rw [withoutRecord_eq]) scope []
  have scopes : (State.withoutRecord s id).scopeOf? = s.scopeOf? := funext (scopeOf?_congr (by rw [withoutRecord_eq]))
  have marks := filter_contains_erase (m := s.endRaised) (l := (s.clearedOccurrences le scope []).filter (·.begun))
    fun o member same => apart o ((mem_clearedOccurrences_iff ready scope [] o).mp (List.mem_filter.mp member).1).1 same
      ((mem_clearedOccurrences_iff ready scope [] o).mp (List.mem_filter.mp member).1).2.1
  simp only [State.leaveScope, State.clearInside, State.clearedReach, State.recordCancelled, State.framesOf, scopeOf?_def, tree, keyOf, cleared, items,
    foldl_eraseCounters, eraseCounters_eq, Range.foldl_erase_eq_filter, Range.foldl_erase_map_eq_filter, calledAt_def,
    State.calledBelow, insideHas_def, parkedWithin_def, heldWithin_def]
  simp only [withoutRecord_eq, filter_erase_comm, scopesBelow_def, marks]

/-- `State.withdrawInside` closes the items inside the scope occurrence as it reads and cuts them: by key range
(`State.itemsInside`). -/
theorem withdrawInside_eq (s : State) (scope : ScopeOccurrenceId) :
    s.withdrawInside scope = { s with
      openItems := s.openItems.filter fun key _ => !(s.itemsInside scope).any (·.id == key)
      attached := (s.itemsInside scope).foldl (fun index item => itemsDrop index item.id item.attachedTo) s.attached
      elements := (s.itemsInside scope).foldl (fun index item => itemsDrop index item.id item.byElement) s.elements
      busyCount := busyUnmark s.busyCount ((s.itemsInside scope).flatMap OpenItem.busy)
      reachIn := reachUnmark s.reachIn ((s.itemsInside scope).flatMap OpenItem.elementReach), reporting := s.reachReported (((s.itemsInside scope).flatMap OpenItem.elementReach).map (·.1))
      idled := idleReport s.idled s.issuing ((s.itemsInside scope).flatMap OpenItem.busy) } := by
  simp only [State.withdrawInside, Range.foldl_erase_map_eq_filter]

/-- `State.withdrawOccurrence` withdraws inside the scope occurrences the owner index lists for the occurrence, whatever
the state. -/
theorem withdrawOccurrence_def (s : State) (id : OccurrenceId) :
    s.withdrawOccurrence id = (s.ownedBy id).foldl (fun t entry => t.withdrawInside entry.id) ((s.closeOwnItems id).disarm id) := by
  simp only [State.withdrawOccurrence, disarm_def, closeOwnItems_def, ownedBy_def]

/-- `State.withdrawOccurrence` withdraws inside the scope occurrences the occurrence owns, wherever the owner index
indexes them (`ownedBy_eq`). -/
theorem withdrawOccurrence_eq {s : State} (indexed : OwnersIndexed s) (id : OccurrenceId) :
    s.withdrawOccurrence id = (((s.closeOwnItems id).disarm id).scopes.filter (·.occurrence == some id)).foldl
      (fun t entry => t.withdrawInside entry.id) ((s.closeOwnItems id).disarm id) := by
  rw [withdrawOccurrence_def, ownedBy_eq indexed, disarm_def, closeOwnItems_def]

/-- `State.cancelOccurrence` of a standing occurrence withdraws its items, removes it and journals its end. -/
theorem cancelOccurrence_some {s : State} {id : OccurrenceId} {occurrence : Occurrence} (found : s.occurrence? id = some occurrence) :
    ∃ ended cancelled, s.cancelOccurrence le id = { (s.withdrawOccurrence id).removeOccurrence le id with
      draft := { ((s.withdrawOccurrence id).removeOccurrence le id).draft with ended, cancelled } } := by
  simp only [State.cancelOccurrence, found, State.recordCancelled]
  exact ⟨_, _, rfl⟩

/-- Cancelling a standing occurrence journals, after what removing it journals, its own end if it was begun. -/
theorem cancelOccurrence_ended {s : State} {id : OccurrenceId} {occurrence : Occurrence} (found : s.occurrence? id = some occurrence) :
    (s.cancelOccurrence le id).draft.ended = ((s.withdrawOccurrence id).removeOccurrence le id).draft.ended ++
      ([occurrence].filter (·.begun)).map fun o => (key ((s.withdrawOccurrence id).removeOccurrence le id) o, .cancelled) := by
  simp [State.cancelOccurrence, found, State.recordCancelled, keyOf_eq]

/-! ## The reference index across the removals (DC21, DC29)

Each removal erases the reference index through the records it removes (`RefsBy.eraseAll`); the law states the index's
coherence under the key of the state the removal started from, which its caller reads under the written state's key
wherever that state keeps the standing occurrences' process instances (`RefsBy.congr`). -/

/-- `State.refsErase` over a list of records, the occurrence map erased at their identities. -/
theorem refsErase_foldl (s : State) (refs : RefIndex) (l : List Occurrence) :
    l.foldl (fun refs occurrence => s.refsErase refs occurrence.id) refs =
      (l.map (·.id)).foldl (eraseBy (key s) s.occurrenceMap) refs := by
  rw [List.foldl_map]
  simp only [refsErase_eq, keyOf_eq_key]

theorem withoutRecord_refs {s : State} (indexed : RefsIndexed s) (apart : KeysApart (key s) s.occurrenceMap)
    (id : OccurrenceId) : RefsBy (key s) (s.withoutRecord id).refs (s.withoutRecord id).occurrenceMap := by
  rw [withoutRecord_eq]
  show RefsBy (key s) (s.refsErase s.refs id) (s.occurrenceMap.erase id)
  rw [refsErase_eq, keyOf_eq_key]
  exact indexed.eraseBy apart (fun _ _ at_ => at_) id

theorem disarm_refs {s : State} (indexed : RefsIndexed s) (apart : KeysApart (key s) s.occurrenceMap)
    (host : OccurrenceId) : RefsBy (key s) (s.disarm host).refs (s.disarm host).occurrenceMap := by
  rw [disarm_def]
  generalize (s.attachedItems host).filterMap _ = dropped
  have erase : s.refsErase = eraseBy (key s) s.occurrenceMap := funext fun refs => funext fun id => by
    rw [refsErase_eq, keyOf_eq_key]
  rw [erase]
  exact RefsBy.eraseAll apart dropped s.refs s.occurrenceMap indexed fun _ _ at_ => at_

theorem clearInside_refs {s : State} (indexed : RefsIndexed s) (apart : KeysApart (key s) s.occurrenceMap)
    (le : Issue → Issue → Bool) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    RefsBy (key s) (s.clearInside le scope keep).refs (s.clearInside le scope keep).occurrenceMap := by
  obtain ⟨_, cleared⟩ := clearInside_eq (le := le) s scope keep
  rw [cleared]
  generalize s.clearedOccurrences le scope keep = removed
  have map : (s.occurrenceMap.filter fun key _ => !removed.any (·.id == key)) =
      (removed.map (·.id)).foldl (·.erase ·) s.occurrenceMap := by
    rw [← Range.foldl_erase_map_eq_filter, List.foldl_map]
  rw [refsErase_foldl, map]
  exact RefsBy.eraseAll apart _ s.refs s.occurrenceMap indexed fun _ _ at_ => at_

theorem leaveScope_refs {s : State} (indexed : RefsIndexed s) (apart : KeysApart (key s) s.occurrenceMap)
    (le : Issue → Issue → Bool) (scope : ScopeOccurrenceId) :
    RefsBy (key s) (s.leaveScope le scope).refs (s.leaveScope le scope).occurrenceMap := by
  rw [(leaveScope_eq (le := le) s scope).1]
  exact clearInside_refs indexed apart le scope []

/-! ## Withdrawing held entries -/

theorem heldInside_def (s : State) (scope : ScopeOccurrenceId) :
    s.heldInside scope = (s.heldWithin scope).filter fun held => s.insideHas scope held.scope := by
  simp only [State.heldInside]

/-- `dropHeld` as the filter of the held entries it cuts. -/
theorem dropHeld_eq (s : State) (gone : List Held) :
    s.dropHeld gone = { s with
      slots := { s.slots with heldMap := s.slots.heldMap.filter fun k _ => !gone.any (·.occurrence == k) }
      busyCount := busyUnmark s.busyCount (gone.map (·.scope))
      reachIn := reachUnmark s.reachIn (gone.flatMap Held.reach)
      reporting := s.reachReported ((gone.flatMap Held.reach).map (·.1))
      idled := idleReport s.idled s.issuing (gone.map (·.scope)) } := by
  simp only [State.dropHeld, Range.foldl_erase_map_eq_filter]

theorem takeHeld_def (s : State) (id : OccurrenceId) :
    s.takeHeld id = s.dropHeld ((s.slots.heldMap[id]?).toList.map fun entry => { occurrence := id, scope := entry.scope }) := by
  simp only [State.takeHeld]

theorem withdrawHeld_def (s : State) (scope : ScopeOccurrenceId) : s.withdrawHeld scope = s.dropHeld (s.heldInside scope) := by
  simp only [State.withdrawHeld]

theorem withdrawHeld_eq (s : State) (scope : ScopeOccurrenceId) :
    s.withdrawHeld scope = { s with
      slots := { s.slots with heldMap := s.slots.heldMap.filter fun k _ => !(s.heldInside scope).any (·.occurrence == k) }
      busyCount := busyUnmark s.busyCount ((s.heldInside scope).map (·.scope))
      reachIn := reachUnmark s.reachIn ((s.heldInside scope).flatMap Held.reach)
      reporting := s.reachReported (((s.heldInside scope).flatMap Held.reach).map (·.1))
      idled := idleReport s.idled s.issuing ((s.heldInside scope).map (·.scope)) } := by
  simp only [State.withdrawHeld, dropHeld_eq]

/-- `withdrawHeldOf` is `withdrawHeld` over the scope occurrences the occurrence owns. -/
theorem withdrawHeldOf_def (s : State) (id : OccurrenceId) :
    s.withdrawHeldOf id = (s.ownedBy id).foldl (fun state scope => state.withdrawHeld scope.id) s := by
  simp only [State.withdrawHeldOf]

end Kernel.Laws.State
