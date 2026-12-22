module

public import Kernel.Laws.State.Frames

/-! # Laws of the kernel state: clearing, pruning and leaving

What `WellFormed` keeps through the changes that remove entries along the scope tree, stated over the fields alone, as
`Kernel.Laws.State.Frames` states the others: the clearing of a scope occurrence (`Cleared`), which `Kernel.Laws.State`
shows `State.clearInside` makes, the pruning of occurrences and items (`Prunes`) and the leaving of a scope occurrence
(`Left`). It reads no body. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

variable {program : Program}

open Kernel

/-! ## Clearing a scope occurrence -/

/-- What `before.clearInside le scope keep` leaves of `before`, read through the scope tree: the scope occurrences
and variable sets not strictly within `scope`, the occurrences, open items and tokens not within it but those of the
kept occurrences, and everything else as it was but the draft's end and cancelled facts; what stands keeps its process
instance. P3's cancellation lane and the phases that clear (`Step.endInstance`, `State.leaveScope`) build on it. -/
structure Cleared (before after : State) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) : Prop where
  scopes : ∀ entry, entry ∈ after.scopes ↔ entry ∈ before.scopes ∧ ¬ StrictlyWithin before entry.id scope
  occurrences : ∀ occurrence, occurrence ∈ after.occurrences ↔
    occurrence ∈ before.occurrences ∧ (¬ Within before occurrence.scope scope ∨ occurrence.id ∈ keep)
  items : ∀ item, item ∈ itemList after.openItems ↔
    item ∈ itemList before.openItems ∧ (¬ Within before item.scope scope ∨ item.id.occurrence ∈ keep)
  tokens : ∀ token, token ∈ allQueuedTokens after ↔ token ∈ allQueuedTokens before ∧ ¬ Within before token.busyScope scope
  variables : ∀ x entries, after.variables[x]? = some entries ↔
    before.variables[x]? = some entries ∧ ¬ StrictlyWithin before x scope
  scopesSub : ScopesSub after.scopeMap before.scopeMap
  occurrencesSub : OccurrencesSub after.occurrenceMap before.occurrenceMap
  occurrencesSublist : after.occurrences.Sublist before.occurrences
  openItemsSub : ItemsSub after.openItems before.openItems
  ordinals : ∀ occurrence ∈ after.occurrences,
    after.itemOrdinals.getD occurrence.id 0 = before.itemOrdinals.getD occurrence.id 0
  tokensSublist : (allQueuedTokens after).Sublist (allQueuedTokens before)
  instances : ∀ x ∈ scopeIds after, after.instanceOf x = before.instanceOf x
  /-- The instance slots of what stands stay, so what each declares does (`StartsPlaced`). -/
  instanceSlots : ∀ x ∈ scopeIds after, after.slots.instances[x]? = before.slots.instances[x]?
  /-- No instance slot is added, and none stays strictly within `scope` (`InstancesStand`). -/
  instanceKeys : ∀ k v, after.slots.instances[k]? = some v → before.slots.instances[k]? = some v ∧ ¬ StrictlyWithin before k scope
  activations : after.activations = before.activations
  /-- The occurrence counters of what stands stay: nothing is issued. -/
  counters : ∀ x ∈ scopeIds after, ∀ element, occurrenceCount after x element = occurrenceCount before x element
  /-- Only the counters of the scope occurrences removed go. -/
  scopeGrows : ScopeGrows before after
  signals : allSignals after = allSignals before
  queues : QueuesKept before after
  status : after.status = before.status
  failure : after.failure = before.failure
  journal : after.journal = before.journal
  transitions : after.transitions = before.transitions
  offerRounds : after.offerRounds = before.offerRounds := by rfl
  outboxes : after.outboxes = before.outboxes := by rfl
  started : after.draft.started = before.draft.started
  slots : SlotsWithin before after
  /-- No arrival stays parked within `scope`. -/
  parkedOutside : ∀ waiting ∈ after.slots.parked, ¬ Within before waiting.occurrence.scope scope
  /-- The closure's Multi-Instance marks stay. -/
  marks : ∀ k, before.slots.touchedBodies.contains k = true → after.slots.touchedBodies.contains k = true
  /-- The closure's compensation marks stay, and no retained record is added. -/
  compensationMarks : MarksKept before.slots.compensation after.slots.compensation
  /-- No occurrence stays held, and no Multi-Instance record stays, within `scope`. -/
  heldOutside : ∀ (k : OccurrenceId) v, after.slots.heldMap[k]? = some v → ¬ Within before v.scope scope
  recordsOutside : ∀ (k : OccurrenceId) (v : MultiInstanceRecord), after.slots.multiInstanceMap[k]? = some v →
    ¬ Within before v.scope scope
  /-- No compensation run stays within `scope` (`Compensations.dropScopes`). -/
  runsOutside : ∀ run ∈ after.slots.compensation.runs, ¬ Within before run.scope scope
  /-- The Multi-Instance bodies that stay are those whose scope occurrence does not lie within `scope`. -/
  bodies : after.slots.multiInstances = before.slots.multiInstances.filter (!(before.inside scope).contains ·.scope)
  issued : after.issued = before.issued
  /-- The position counter, which bounds the committed compensation positions (`PositionTabled`). -/
  nextOrder : after.nextOrder = before.nextOrder := by exact rfl
  issuing : after.issuing = before.issuing
  issueNext : after.issueNext = before.issueNext

theorem Cleared.scopesSubset {before after : State} {scope : ScopeOccurrenceId} {keep : List OccurrenceId}
    (cleared : Cleared before after scope keep) : after.scopes ⊆ before.scopes := by
  rw [scopes_eq, scopes_eq]; exact cleared.scopesSub.subset

/-- A clearing keeps every occurrence key issued: what stands stood, and its counters stay. -/
theorem Cleared.occurrenceGrows {before after : State} {scope : ScopeOccurrenceId} {keep : List OccurrenceId}
    (cleared : Cleared before after scope keep) : OccurrenceGrows before after :=
  .of_scopes (table := .of_eq cleared.issued) cleared.scopeGrows (fun x standing _ => by
      obtain ⟨entry, inside, named⟩ := List.mem_map.mp standing
      exact List.mem_map.mpr ⟨entry, cleared.scopesSubset inside, named⟩)
    fun x standing element => Nat.le_of_eq (cleared.counters x standing element).symm

/-- A scope occurrence that lies within `State.root` and not strictly within a cleared `scope` still does after the
clearing: nothing on its way up lies strictly within `scope`, or it would itself. -/
private theorem Cleared.reaches {before after : State} {scope : ScopeOccurrenceId} {keep : List OccurrenceId}
    (formed : WellFormed program before) (cleared : Cleared before after scope keep) {x : ScopeOccurrenceId}
    (within : Within before x State.root) : ¬ StrictlyWithin before x scope → Within after x State.root := by
  generalize rooted : State.root = root at within
  induction within with
  | refl => intro _; subst rooted; exact .refl _
  | parent child parent _ member link _ ih =>
    intro outside
    refine .parent child parent _ ((cleared.scopes child).mpr ⟨member, outside⟩) link (ih rooted fun ⟨inside, other⟩ => ?_)
    have childInside : Within before child.id scope := .parent child parent scope member link inside
    have same : child.id = scope := Classical.byContradiction fun distinct => outside ⟨childInside, distinct⟩
    exact parent_not_within formed member link (same ▸ inside)

/-- A cleared well-formed state is well-formed when every occurrence the clearing keeps lies in no scope occurrence
strictly within the cleared one, every open item the clearing leaves hangs on an occurrence it leaves, and its busy
index counts it. -/
theorem Cleared.wellFormed {before after : State} {scope : ScopeOccurrenceId} {keep : List OccurrenceId} (formed : WellFormed program before)
    (cleared : Cleared before after scope keep) (present : scope ∈ scopeIds before)
    (kept : ∀ occurrence ∈ before.occurrences, occurrence.id ∈ keep → ¬ StrictlyWithin before occurrence.scope scope)
    (attached : ∀ item ∈ itemList before.openItems, (¬ Within before item.scope scope ∨ item.id.occurrence ∈ keep) → ∀ host,
      item.attachedTo = some host → ∀ occurrence ∈ before.occurrences, occurrence.id = host →
        ¬ Within before occurrence.scope scope ∨ host ∈ keep) (busy : BusyCounted after) (busyCompact : BusyCompact after) (indexes : IndexesCompact after)
    (holders : HoldersIndexed after.slots.compensation) (registry : RegistryCompact after.slots.compensation) (retainedIn : RetainedIndexed after.slots.compensation) (tokensIn : TokensIndexed after) (owners : OwnersIndexed after)
    (attachedIndex : AttachedIndexed after) (elementsIndex : ElementsIndexed after)
    (resumes : ResumesCounted after.slots.compensation) (reach : ReachCounted after) (called : CalledIndexed after)
    (refs : RefsBy (key before) after.refs after.occurrenceMap)
    (triggers : TriggersCounted after.slots.compensation) : WellFormed program after := by
  have sameStarts : starts after = starts before := by simp only [starts, cleared.transitions, cleared.started]
  -- A scope occurrence of `before` that is no strict descendant of `scope` stands after the clearing.
  have stays : ∀ id, id ∈ scopeIds before → ¬ StrictlyWithin before id scope → id ∈ scopeIds after := fun id member outside => by
    obtain ⟨entry, inside, named⟩ := List.mem_map.mp member
    exact List.mem_map.mpr ⟨entry, (cleared.scopes entry).mpr ⟨inside, named ▸ outside⟩, named⟩
  have notStrict : ∀ id, ¬ Within before id scope → ¬ StrictlyWithin before id scope := fun _ outside strict =>
    outside strict.1
  -- An occurrence of `before` that the clearing leaves lies in a scope occurrence that stands.
  have occurrenceStays : ∀ occurrence ∈ before.occurrences, (¬ Within before occurrence.scope scope ∨ occurrence.id ∈ keep) →
      occurrence.scope ∈ scopeIds after := fun occurrence member left => by
    refine stays _ (formed.owned.occurrenceScopes occurrence member) ?_
    rcases left with outside | keeps
    · exact notStrict _ outside
    · exact kept occurrence member keeps
  have housed : ∀ occurrence ∈ after.occurrences, occurrence.scope ∈ scopeIds after := fun occurrence member => by
    obtain ⟨old, left⟩ := (cleared.occurrences occurrence).mp member
    exact occurrenceStays occurrence old left
  have keys : ∀ occurrence ∈ after.occurrences, key after occurrence = key before occurrence := fun occurrence member =>
    key_congr (cleared.instances _ (housed occurrence member))
  have counts : ∀ k, Counted before k → Counted after k := fun _ counted =>
    counted.congr cleared.activations (fun _ _ held => cleared.issued ▸ held)
  have covered : RenameCovered after := formed.covered.shrink (order := Nat.le_of_eq cleared.nextOrder.symm)
    (fun _ member => cleared.scopesSubset member)
    (fun _ member => cleared.occurrencesSublist.subset member) (fun item member => ((cleared.items item).mp member).1)
    (.of_eq cleared.issued) cleared.scopeGrows cleared.occurrenceGrows
    (fun k v found => by
      have was := cleared.slots.held k v found
      obtain ⟨same, standing, -⟩ := formed.covered.held k v was
      exact ⟨was, stays _ standing (notStrict _ (same ▸ cleared.heldOutside k v found))⟩)
    (fun k v found => by
      have was := cleared.slots.records found
      exact ⟨was, stays _ (formed.covered.bodies k v was).1 (notStrict _ (cleared.recordsOutside k v found))⟩)
    cleared.marks (fun request queued => formed.covered.begins request (queued.shrink
      (fun _ member => cleared.signals ▸ member) (fun _ member => cleared.tokensSublist.subset member)))
    (fun run member => let was := cleared.slots.runs run member
      ⟨was, stays _ (formed.covered.runsStanding run was) (notStrict _ (cleared.runsOutside run member))⟩) counts
    cleared.compensationMarks
  constructor
  · exact ⟨fun occurrence member => cleared.occurrenceGrows _ (formed.issued.occurrences occurrence
        (cleared.occurrencesSublist.subset member)),
      issuedItems_transport cleared.openItemsSub (fun _ member => cleared.occurrencesSublist.subset member) cleared.ordinals
        (.of_eq cleared.issued) formed.issued.items,
      fun entry member => cleared.scopeGrows.issued (formed.issued.scopes entry (cleared.scopesSubset member)),
      formed.issued.positionsKept (fun _ member => cleared.scopesSubset member) (.of_eq cleared.issued),
      formed.issued.occurrencePositionsKept (fun _ member => cleared.occurrencesSublist.subset member)
        (.of_eq cleared.issued), formed.issued.namesKept (fun _ member => cleared.scopesSubset member) (.of_eq cleared.issued),
        formed.issued.slotsKept cleared.issued⟩
  · refine ⟨cleared.occurrencesSub.keyed formed.distinct.occurrencesKeyed,
      cleared.openItemsSub.keyed formed.distinct.items,
      cleared.scopesSub.keyed formed.distinct.scopesKeyed, ?_⟩
    rw [List.map_congr_left keys]
    exact formed.distinct.keys.sublist (cleared.occurrencesSublist.map _)
  · have once := formed.startedOnce
    unfold StartedOnce at once ⊢
    rw [sameStarts]
    exact once
  · exact formed.activations.congr cleared.activations
  · intro occurrence member unbegun fact started
    rw [keys occurrence member]
    exact formed.reservations occurrence (cleared.occurrencesSublist.subset member) unbegun fact
      (show fact ∈ starts before from sameStarts ▸ started)
  · constructor
    · exact housed
    · intro item member
      obtain ⟨old, left⟩ := (cleared.items item).mp member
      obtain ⟨occurrence, inside, facts⟩ := formed.owned.itemOccurrences item old
      obtain ⟨named, _, placed⟩ := facts
      rw [← placed]
      refine occurrenceStays occurrence inside ?_
      rcases left with outside | keeps
      · exact .inl (placed ▸ outside)
      · exact .inr (named ▸ keeps)
    · intro item member
      obtain ⟨old, left⟩ := (cleared.items item).mp member
      obtain ⟨occurrence, inside, facts⟩ := formed.owned.itemOccurrences item old
      obtain ⟨named, element, placed⟩ := facts
      refine ⟨occurrence, (cleared.occurrences occurrence).mpr ⟨inside, ?_⟩, named, element, placed⟩
      rcases left with outside | keeps
      · exact .inl (placed ▸ outside)
      · exact .inr (named ▸ keeps)
    · intro item member host link
      obtain ⟨old, left⟩ := (cleared.items item).mp member
      obtain ⟨occurrence, inside, named, facts⟩ := formed.owned.attachments item old host link
      exact ⟨occurrence, (cleared.occurrences occurrence).mpr
        ⟨inside, named ▸ attached item old left host link occurrence inside named⟩, named, facts⟩
    · intro entry member owner owned
      obtain ⟨old, outside⟩ := (cleared.scopes entry).mp member
      obtain ⟨occurrence, inside, named, begun⟩ := formed.owned.scopeOwners entry old owner owned
      refine ⟨occurrence, (cleared.occurrences occurrence).mpr ⟨inside, ?_⟩, named, begun⟩
      by_cases keeps : occurrence.id ∈ keep
      · exact .inr keeps
      · refine .inl fun within => ?_
        have link := formed.ownedBelow entry old occurrence inside (named ▸ owned)
        have entryInside : Within before entry.id scope := .parent entry occurrence.scope scope old link within
        have same : entry.id = scope := Classical.byContradiction fun distinct => outside ⟨entryInside, distinct⟩
        exact parent_not_within formed old link (same ▸ within)
    · intro x member
      obtain ⟨entries, held⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp member)
      obtain ⟨old, outside⟩ := (cleared.variables x entries).mp held
      exact stays _ (formed.owned.variableScopes x (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by simp only [old,
          Option.isSome_some]))) outside
    · intro token member
      obtain ⟨old, outside⟩ := (cleared.tokens token).mp member
      exact stays _ (formed.owned.tokenScopes token old) (notStrict _ outside)
    · exact fun occurrence member => formed.owned.occurrenceKeys occurrence (cleared.occurrencesSublist.subset member)
    · exact fun occurrence member => formed.owned.occurrenceElements occurrence (cleared.occurrencesSublist.subset member)
    · exact fun waiting member => stays _ (formed.owned.parkedScopes waiting (cleared.slots.parked waiting member))
        (notStrict _ (cleared.parkedOutside waiting member))
  · obtain ⟨rootPresent, parentless, reach⟩ := formed.rooted
    obtain ⟨scopeEntry, scopeInside, scopeNamed⟩ := List.mem_map.mp present
    refine ⟨stays _ rootPresent fun ⟨inside, distinct⟩ => distinct (Within.antisymm formed rootPresent inside
      (scopeNamed ▸ reach scopeEntry scopeInside)), fun entry member => parentless entry
      (cleared.scopesSubset member), fun entry member => ?_⟩
    obtain ⟨old, outside⟩ := (cleared.scopes entry).mp member
    exact cleared.reaches formed (reach entry old) outside
  · simpa only [FailureRecorded, cleared.failure, cleared.status] using formed.failure
  · have queue := formed.queue
    refine ⟨by simpa only [cleared.signals] using queue.ends,
      fun id leave writes rule queued =>
        let ⟨named, unstaged⟩ := queue.completes id leave writes rule (cleared.signals ▸ queued)
        ⟨cleared.occurrenceGrows _ named, fun occurrence member => unstaged occurrence (cleared.occurrencesSublist.subset member)⟩, fun scope activity trigger leave resume queued =>
        (queue.compensates scope activity trigger leave resume (cleared.signals ▸ queued)).keep cleared.scopeGrows counts
          cleared.occurrenceGrows,
      fun raised origin queued => (queue.cancels raised origin (cleared.signals ▸ queued)).keep cleared.scopeGrows counts
        fun x _ stands =>
          ⟨let ⟨entry, inside, named⟩ := List.mem_map.mp stands; List.mem_map.mpr ⟨entry, cleared.scopesSubset inside, named⟩,
            cleared.instances x stands⟩,
      fun id fired queued => (queue.fires id fired (cleared.signals ▸ queued)).imp_left fun sound => sound.keep (fun _ _ held => cleared.issued ▸ held)
        fun _ member _ => .inl ((cleared.items _).mp member).1⟩
  · intro fact started
    exact (formed.counted fact (show fact ∈ starts before from sameStarts ▸ started)).congr cleared.activations (fun _ _ held => cleared.issued ▸ held)
  · intro occurrence member
    rw [keys occurrence member]
    exact (formed.occurrencesCounted occurrence (cleared.occurrencesSublist.subset member)).congr cleared.activations (fun _ _ held => cleared.issued ▸ held)
  · intro entry member occurrence inside owned
    exact formed.ownedBelow entry (cleared.scopesSubset member) occurrence
      (cleared.occurrencesSublist.subset inside) owned
  · exact formed.claimed.shrink (fun _ member => cleared.openItemsSub.items member)
      (fun _ member => cleared.occurrencesSublist.subset member) housed
      (fun x member => by
        obtain ⟨entry, inside, named⟩ := List.mem_map.mp member
        exact List.mem_map.mpr ⟨entry, cleared.scopesSubset inside, named⟩)
      cleared.instances (cleared.occurrenceGrows) cleared.scopeGrows (by rw [cleared.signals]; exact .refl _)
      (.of_sublist cleared.tokensSublist)
  · exact formed.settled.transport cleared.slots (cleared.occurrenceGrows) cleared.scopeGrows
      (fun _ member _ => .inl (cleared.occurrencesSublist.subset member))
      (fun _ queued => queued.shrink (fun _ member => cleared.signals ▸ member) (fun _ member => cleared.tokensSublist.subset member))
      (fun _ member => cleared.signals ▸ member) (fun _ member => .inl (cleared.scopesSubset member))
  · exact formed.attachedReserved.shrink (fun _ member => cleared.openItemsSub.items member)
      fun _ member _ => cleared.occurrencesSublist.subset member
  · exact formed.typed.shrink (fun _ member => cleared.openItemsSub.items member)
      (fun _ member _ => cleared.occurrencesSublist.subset member) fun _ member => cleared.signals ▸ member
  · exact formed.worked.shrink (fun _ member => cleared.openItemsSub.items member)
      fun _ member _ => cleared.occurrencesSublist.subset member
  · exact formed.roles.shrink fun _ member => cleared.occurrencesSublist.subset member
  · exact formed.raises.transport (fun _ _ queued => cleared.signals ▸ queued) cleared.scopeGrows cleared.occurrenceGrows
      fun _ member _ => cleared.occurrencesSublist.subset member
  · exact formed.bodyRoles.shrink fun _ member => cleared.occurrencesSublist.subset member
  · exact formed.itemRoles.shrink (fun _ member => cleared.openItemsSub.items member)
      fun _ member => cleared.occurrencesSublist.subset member
  · exact formed.issuer.same cleared.issued cleared.issuing cleared.issueNext cleared.transitions
  · exact busy
  · exact busyCompact
  · exact indexes
  · exact tokensIn
  · exact owners
  · exact attachedIndex
  · exact elementsIndex
  · exact holders
  · exact registry
  · exact retainedIn
  · exact resumes
  · exact reach
  · exact called
  · exact refs.congr (fun _ => rfl) fun id o at_ => keys o (mem_occurrenceList.mpr ⟨id, at_⟩)
  · exact triggers
  · exact formed.parkedTargets.sub cleared.slots.parked
  · exact formed.parkedArrived.sub cleared.slots.parked fun _ member => cleared.occurrencesSublist.subset member
  · exact cleared.slots.indexed formed.parkedIndexed
  · exact formed.rounds.frame cleared.offerRounds cleared.transitions
  · exact formed.queues.ofKept cleared.queues cleared.outboxes cleared.transitions
  · exact covered
  · exact formed.sited.shrink (fun _ member => cleared.openItemsSub.items member)
      fun _ member => cleared.occurrencesSublist.subset member
  · exact fun request queued => (formed.innerStarted request (queued.shrink (fun _ member => cleared.signals ▸ member)
      (fun _ member => cleared.tokensSublist.subset member))).mono fun _ member _ => cleared.occurrencesSublist.subset member
  · exact formed.stagedItems.shrink (fun _ member => cleared.occurrencesSublist.subset member)
      fun _ member => cleared.openItemsSub.items member
  · intro item member site
    obtain ⟨old, left⟩ := (cleared.items item).mp member
    obtain ⟨occurrence, inside, facts⟩ := formed.owned.itemOccurrences item old
    obtain ⟨named, _, placed⟩ := facts
    have standing : item.scope ∈ scopeIds after := by
      rw [← placed]
      refine occurrenceStays occurrence inside ?_
      rcases left with outside | keeps
      · exact .inl (placed ▸ outside)
      · exact .inr (named ▸ keeps)
    rw [declaredAt_at (scopeEntry_sub cleared.scopesSub (cleared.scopesSub.keyed formed.distinct.scopesKeyed) standing)
      (cleared.instanceSlots _ standing)]
    exact formed.startsPlaced item old site
  · intro k v found
    obtain ⟨was, outside⟩ := cleared.instanceKeys k v found
    exact stays k (formed.instancesStand k v was) outside
  · exact formed.exits.shrink cleared.scopeGrows (fun _ member => cleared.scopesSubset member)
      (fun _ member => cleared.signals ▸ member) cleared.slots.runs
  · exact formed.resumesEvent.shrink (fun _ member => cleared.signals ▸ member) cleared.slots.runs

/-! ## Pruning occurrences and items -/

/-- `after` holds `before` with some occurrences and open items removed and nothing else `WellFormed` reads changed,
and every item that stays waits for and hangs on occurrences that stay, as every scope occurrence's owner stays:
`State.disarm`, and the removal of an occurrence record nothing refers to. -/
structure Prunes (before after : State) : Prop where
  scopeMap : after.scopeMap = before.scopeMap
  scopeOrdinals : after.scopeOrdinals = before.scopeOrdinals
  instances : ∀ x, after.instanceOf x = before.instanceOf x
  occurrencesSub : OccurrencesSub after.occurrenceMap before.occurrenceMap
  occurrences : after.occurrences.Sublist before.occurrences
  items : ItemsSub after.openItems before.openItems
  ordinals : ∀ occurrence ∈ after.occurrences,
    after.itemOrdinals.getD occurrence.id 0 = before.itemOrdinals.getD occurrence.id 0
  tokens : allQueuedTokens after = allQueuedTokens before
  signals : allSignals after = allSignals before
  variables : after.variables = before.variables
  activations : after.activations = before.activations
  occurrenceGrows : OccurrenceGrows before after
  journal : after.journal = before.journal
  transitions : after.transitions = before.transitions
  offerRounds : after.offerRounds = before.offerRounds := by rfl
  queuedSignals : after.queuedSignals = before.queuedSignals := by rfl
  outboxes : after.outboxes = before.outboxes := by rfl
  started : after.draft.started = before.draft.started
  status : after.status = before.status
  failure : after.failure = before.failure
  slots : after.slots = before.slots
  waited : ∀ item ∈ itemList after.openItems, ∀ occurrence ∈ before.occurrences,
    (occurrence.id = item.id.occurrence ∨ item.attachedTo = some occurrence.id) → occurrence ∈ after.occurrences
  owners : ∀ entry ∈ after.scopes, ∀ occurrence ∈ before.occurrences, entry.occurrence = some occurrence.id →
    occurrence ∈ after.occurrences
  issued : after.issued = before.issued
  /-- The position counter, which bounds the committed compensation positions (`PositionTabled`). -/
  nextOrder : after.nextOrder = before.nextOrder := by exact rfl
  issuing : after.issuing = before.issuing
  issueNext : after.issueNext = before.issueNext
  queued : after.queuedTokens = before.queuedTokens := by rfl
  index : after.tokensIn = before.tokensIn := by rfl
  ownersIndex : after.owners = before.owners := by rfl
  calledIn : after.calledIn = before.calledIn := by rfl

theorem Prunes.scopes {before after : State} (prunes : Prunes before after) : after.scopes = before.scopes := by
  rw [scopes_eq, scopes_eq, prunes.scopeMap]

theorem Prunes.wellFormed {before after : State} (formed : WellFormed program before) (prunes : Prunes before after)
    (busy : BusyCounted after) (busyCompact : BusyCompact after) (attached : AttachedIndexed after) (elements : ElementsIndexed after)
    (reach : ReachCounted after) (refs : RefsBy (key before) after.refs after.occurrenceMap) : WellFormed program after := by
  have keys : ∀ occurrence, key after occurrence = key before occurrence := fun _ => key_congr (prunes.instances _)
  have grows : ScopeGrows before after :=
    .of_same (congrArg (List.map ScopeOccurrence.id) prunes.scopes) prunes.scopeOrdinals (.of_eq prunes.issued)
  have sameStarts : starts after = starts before := by simp only [starts, prunes.transitions, prunes.started]
  have kept := prunes.occurrences.subset
  have items : itemList after.openItems ⊆ itemList before.openItems := by exact prunes.items.subset
  have housed : ∀ occurrence ∈ after.occurrences, occurrence.scope ∈ scopeIds after := fun occurrence member => by
    simpa only [scopeIds, prunes.scopes, List.mem_map] using formed.owned.occurrenceScopes occurrence (kept member)
  have counts : ∀ k, Counted before k → Counted after k := fun _ counted =>
    counted.congr prunes.activations (fun _ _ held => prunes.issued ▸ held)
  refine ⟨?issued, ?distinct, ?startedOnce, ?activations, ?reservations, ?owned, ?rooted,
    ?failure, ?queue, ?counted, ?occurrencesCounted, ?ownedBelow, ?claimed, ?settled, ?attachedReserved, ?typed,
    ?worked, ?roles, ?raises, ?bodyRoles, ?itemRoles, ?issuer, ?busy, ?busyCompact, ?indexes, ?tokensIn, ?owners, ?attached, ?elements, ?holders, ?registryCompact,
    ?retainedIn, ?resumes, ?reach, ?called, ?refs, ?triggers, ?parkedTargets, ?parkedArrived, ?parkedIndexed, ?rounds, ?queues, ?covered, ?sited, ?innerStarted, ?stagedItems, ?startsPlaced, ?instancesStand, ?exits, ?resumesEvent⟩
  case queues =>
    exact formed.queues.kept (fun _ inside => prunes.queued ▸ inside) (fun _ inside => prunes.queuedSignals ▸ inside)
      (fun _ inside => prunes.outboxes ▸ inside) fun _ held => prunes.transitions ▸ held
  case covered =>
    exact formed.covered.within (order := Nat.le_of_eq prunes.nextOrder.symm) (SlotsWithin.same prunes.slots)
      prunes.scopes (fun _ member => kept member) items
      (.of_eq prunes.issued) grows prunes.occurrenceGrows
      (fun _ queued => queued.shrink (fun _ member => prunes.signals ▸ member) (fun _ member => prunes.tokens ▸ member))
      counts (fun _ mark => prunes.slots ▸ mark) (by rw [prunes.slots]; exact .same _)
  case issued =>
    exact ⟨fun occurrence member => prunes.occurrenceGrows _ (formed.issued.occurrences occurrence (kept member)),
      issuedItems_transport prunes.items (fun _ member => prunes.occurrences.subset member) prunes.ordinals
        (.of_eq prunes.issued) formed.issued.items,
      fun scope member => grows.issued (formed.issued.scopes scope (prunes.scopes ▸ member)),
      formed.issued.positionsKept (fun _ member => prunes.scopes ▸ member) (.of_eq prunes.issued),
      formed.issued.occurrencePositionsKept (fun _ member => kept member) (.of_eq prunes.issued),
      formed.issued.namesKept (fun _ member => prunes.scopes ▸ member) (.of_eq prunes.issued),
      formed.issued.slotsKept prunes.issued⟩
  case distinct =>
    refine ⟨prunes.occurrencesSub.keyed formed.distinct.occurrencesKeyed,
      prunes.items.keyed formed.distinct.items, prunes.scopeMap ▸ formed.distinct.scopesKeyed,
      ?_⟩
    rw [funext keys]
    exact formed.distinct.keys.sublist (prunes.occurrences.map _)
  case startedOnce => simpa only [StartedOnce, sameStarts] using formed.startedOnce
  case activations => exact formed.activations.congr prunes.activations
  case reservations =>
    intro occurrence member unbegun fact started
    rw [keys]
    exact formed.reservations occurrence (kept member) unbegun fact (sameStarts ▸ started)
  case owned =>
    refine ⟨housed, fun item member => ?_, fun item member => ?_, fun item member host attached => ?_,
      fun entry member owner owned => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [scopeIds, prunes.scopes, List.mem_map] using formed.owned.itemScopes item (items member)
    · obtain ⟨occurrence, inside, named, rest⟩ := formed.owned.itemOccurrences item (items member)
      exact ⟨occurrence, prunes.waited item member occurrence inside (.inl named), named, rest⟩
    · obtain ⟨occurrence, inside, named, rest⟩ := formed.owned.attachments item (items member) host attached
      exact ⟨occurrence, prunes.waited item member occurrence inside (.inr (named ▸ attached)), named, rest⟩
    · obtain ⟨occurrence, inside, named, begunFlag⟩ :=
        formed.owned.scopeOwners entry (prunes.scopes ▸ member) owner owned
      exact ⟨occurrence, prunes.owners entry member occurrence inside (named ▸ owned), named, begunFlag⟩
    · simpa only [prunes.variables, scopeIds, prunes.scopes, List.mem_map] using formed.owned.variableScopes
    · simpa only [prunes.tokens, scopeIds, prunes.scopes, List.mem_map] using formed.owned.tokenScopes
    · exact fun occurrence member => formed.owned.occurrenceKeys occurrence (prunes.occurrences.subset member)
    · exact fun occurrence member => formed.owned.occurrenceElements occurrence (prunes.occurrences.subset member)
    · simpa only [prunes.slots, scopeIds, prunes.scopes, List.mem_map] using formed.owned.parkedScopes
  case rooted =>
    obtain ⟨present, parentless, reach⟩ := formed.rooted
    refine ⟨by simpa only [scopeIds, prunes.scopes, List.mem_map] using present, by simpa only [prunes.scopes,
        ScopeOccurrence.parent_eq] using parentless, ?_⟩
    intro x member
    exact Within.congr prunes.scopes (reach x (prunes.scopes ▸ member))
  case failure => simpa only [FailureRecorded, prunes.failure, prunes.status] using formed.failure
  case queue =>
    have queue := formed.queue
    refine ⟨by simpa only [prunes.signals] using queue.ends,
      fun id leave writes rule queued =>
        let ⟨named, unstaged⟩ := queue.completes id leave writes rule (prunes.signals ▸ queued)
        ⟨prunes.occurrenceGrows _ named, fun occurrence member => unstaged occurrence (kept member)⟩, fun scope activity trigger leave resume queued =>
        (queue.compensates scope activity trigger leave resume (prunes.signals ▸ queued)).keep grows counts
          prunes.occurrenceGrows,
      fun raised origin queued => (queue.cancels raised origin (prunes.signals ▸ queued)).keep grows counts
        fun x _ stands => ⟨by simpa only [scopeIds, prunes.scopes] using stands, prunes.instances x⟩,
      fun id fired queued => (queue.fires id fired (prunes.signals ▸ queued)).imp_left fun sound => sound.keep (fun _ _ held => prunes.issued ▸ held)
        fun _ member _ => .inl (prunes.items.subset member)⟩
  case counted =>
    exact fun fact started => (formed.counted fact (sameStarts ▸ started)).congr prunes.activations (fun _ _ held => prunes.issued ▸ held)
  case occurrencesCounted =>
    intro occurrence member
    rw [keys]
    exact (formed.occurrencesCounted occurrence (kept member)).congr prunes.activations (fun _ _ held => prunes.issued ▸ held)
  case ownedBelow =>
    exact fun entry member occurrence inside owned =>
      formed.ownedBelow entry (prunes.scopes ▸ member) occurrence (kept inside) owned
  case claimed =>
    exact formed.claimed.shrink (fun _ member => items member) (fun _ member => kept member) housed
      (by simp only [scopeIds, prunes.scopes, List.mem_map, imp_self, implies_true]) (fun x _ => prunes.instances x) (prunes.occurrenceGrows) grows
      (by rw [prunes.signals]; exact .refl _) (by rw [prunes.tokens]; exact .refl _)
  case settled =>
    exact formed.settled.transport (.same prunes.slots) (prunes.occurrenceGrows) grows
      (fun _ member _ => .inl (kept member))
      (fun _ queued => queued.shrink (fun _ member => prunes.signals ▸ member) (fun _ member => prunes.tokens ▸ member))
      (fun _ member => prunes.signals ▸ member) (fun _ member => .inl (prunes.scopes ▸ member))
  case attachedReserved => exact formed.attachedReserved.shrink (fun _ member => items member) fun _ member _ => kept member
  case typed =>
    exact formed.typed.shrink (fun _ member => items member) (fun _ member _ => kept member) fun _ member => prunes.signals ▸ member
  case worked => exact formed.worked.shrink (fun _ member => items member) fun _ member _ => kept member
  case roles => exact formed.roles.shrink fun _ member => kept member
  case bodyRoles => exact formed.bodyRoles.shrink fun _ member => kept member
  case itemRoles => exact formed.itemRoles.shrink (fun _ member => items member) fun _ member => kept member
  case sited => exact formed.sited.shrink (fun _ member => items member) fun _ member => kept member
  case innerStarted => exact fun request queued => (formed.innerStarted request (queued.shrink
    (fun _ member => prunes.signals ▸ member) (fun _ member => prunes.tokens ▸ member))).mono fun _ member _ => kept member
  case stagedItems => exact formed.stagedItems.shrink (fun _ member => kept member) fun _ member => items member
  case startsPlaced => exact formed.startsPlaced.congr prunes.scopeMap (by rw [prunes.slots]) items
  case instancesStand => exact formed.instancesStand.congr prunes.scopeMap (by rw [prunes.slots])
  case exits =>
    exact formed.exits.shrink grows (fun _ member => prunes.scopes ▸ member) (fun _ member => prunes.signals ▸ member)
      fun _ member => prunes.slots ▸ member
  case resumesEvent =>
    exact formed.resumesEvent.shrink (fun _ member => prunes.signals ▸ member) fun _ member => prunes.slots ▸ member
  case issuer => exact formed.issuer.same prunes.issued prunes.issuing prunes.issueNext prunes.transitions
  case holders => exact prunes.slots ▸ formed.holders
  case registryCompact => exact prunes.slots ▸ formed.registryCompact
  case retainedIn => exact prunes.slots ▸ formed.retainedIn
  case resumes => exact prunes.slots ▸ formed.resumes
  case called => exact formed.called.frame prunes.calledIn prunes.scopeMap
  case refs => exact refs.congr (fun _ => rfl) fun _ o _ => keys o
  case triggers => exact prunes.slots ▸ formed.triggers
  case parkedTargets => exact prunes.slots ▸ formed.parkedTargets
  case parkedArrived =>
    exact formed.parkedArrived.sub (fun _ member => prunes.slots ▸ member) fun _ member => prunes.occurrences.subset member
  case parkedIndexed => exact (SlotsWithin.same prunes.slots).indexed formed.parkedIndexed
  case rounds => exact formed.rounds.frame prunes.offerRounds prunes.transitions
  case indexes => exact formed.indexes.frame prunes.index prunes.calledIn prunes.offerRounds
  case busy => exact busy
  case busyCompact => exact busyCompact
  case reach => exact reach
  case tokensIn => exact by rw [TokensIndexed, prunes.queued, prunes.index]; exact formed.tokensIn
  case owners => exact by rw [OwnersIndexed, prunes.ownersIndex, prunes.scopeMap]; exact formed.owners
  case attached => exact attached
  case elements => exact elements
  case raises =>
    exact formed.raises.transport (fun _ _ queued => prunes.signals ▸ queued) grows prunes.occurrenceGrows fun _ member _ => kept member

/-! ## Leaving a scope occurrence -/

/-- What `before.leaveScope le scope` leaves of `before`, read through the scope tree: what does not lie within
`scope`, which goes with everything inside it, and everything else as it was but the draft's end and cancelled facts;
what stands keeps its process instance. `State.removeOccurrence` leaves the scope occurrences the removed occurrence
owns. -/
structure Left (before after : State) (scope : ScopeOccurrenceId) : Prop where
  scopes : ∀ entry, entry ∈ after.scopes ↔ entry ∈ before.scopes ∧ ¬ Within before entry.id scope
  occurrences : ∀ occurrence, occurrence ∈ after.occurrences ↔
    occurrence ∈ before.occurrences ∧ ¬ Within before occurrence.scope scope
  items : ∀ item, item ∈ itemList after.openItems ↔ item ∈ itemList before.openItems ∧ ¬ Within before item.scope scope
  tokens : ∀ token, token ∈ allQueuedTokens after ↔ token ∈ allQueuedTokens before ∧ ¬ Within before token.busyScope scope
  variables : ∀ x entries, after.variables[x]? = some entries ↔
    before.variables[x]? = some entries ∧ ¬ Within before x scope
  scopesSub : ScopesSub after.scopeMap before.scopeMap
  occurrencesSub : OccurrencesSub after.occurrenceMap before.occurrenceMap
  occurrencesSublist : after.occurrences.Sublist before.occurrences
  openItemsSub : ItemsSub after.openItems before.openItems
  ordinals : ∀ occurrence ∈ after.occurrences,
    after.itemOrdinals.getD occurrence.id 0 = before.itemOrdinals.getD occurrence.id 0
  tokensSublist : (allQueuedTokens after).Sublist (allQueuedTokens before)
  instances : ∀ x ∈ scopeIds after, after.instanceOf x = before.instanceOf x
  /-- The instance slots of what stands stay, so what each declares does (`StartsPlaced`). -/
  instanceSlots : ∀ x ∈ scopeIds after, after.slots.instances[x]? = before.slots.instances[x]?
  /-- No instance slot is added, and none stays within `scope` (`InstancesStand`). -/
  instanceKeys : ∀ k v, after.slots.instances[k]? = some v → before.slots.instances[k]? = some v ∧ ¬ Within before k scope
  activations : after.activations = before.activations
  occurrenceGrows : OccurrenceGrows before after
  /-- Only the counters of the scope occurrences removed go. -/
  scopeGrows : ScopeGrows before after
  signals : allSignals after = allSignals before
  queues : QueuesKept before after
  status : after.status = before.status
  failure : after.failure = before.failure
  journal : after.journal = before.journal
  transitions : after.transitions = before.transitions
  offerRounds : after.offerRounds = before.offerRounds := by rfl
  outboxes : after.outboxes = before.outboxes := by rfl
  started : after.draft.started = before.draft.started
  slots : SlotsWithin before after
  /-- No arrival stays parked within `scope`. -/
  parkedOutside : ∀ waiting ∈ after.slots.parked, ¬ Within before waiting.occurrence.scope scope
  /-- The closure's Multi-Instance marks stay. -/
  marks : ∀ k, before.slots.touchedBodies.contains k = true → after.slots.touchedBodies.contains k = true
  /-- The closure's compensation marks stay, and no retained record is added. -/
  compensationMarks : MarksKept before.slots.compensation after.slots.compensation
  /-- No occurrence stays held, and no Multi-Instance record stays, within `scope`. -/
  heldOutside : ∀ (k : OccurrenceId) v, after.slots.heldMap[k]? = some v → ¬ Within before v.scope scope
  recordsOutside : ∀ (k : OccurrenceId) (v : MultiInstanceRecord), after.slots.multiInstanceMap[k]? = some v →
    ¬ Within before v.scope scope
  /-- No compensation run stays within `scope` (`Compensations.dropScopes`). -/
  runsOutside : ∀ run ∈ after.slots.compensation.runs, ¬ Within before run.scope scope
  issued : after.issued = before.issued
  /-- The position counter, which bounds the committed compensation positions (`PositionTabled`). -/
  nextOrder : after.nextOrder = before.nextOrder := by exact rfl
  issuing : after.issuing = before.issuing
  issueNext : after.issueNext = before.issueNext

theorem Left.scopesSubset {before after : State} {scope : ScopeOccurrenceId} (left : Left before after scope) :
    after.scopes ⊆ before.scopes := by
  rw [scopes_eq, scopes_eq]; exact left.scopesSub.subset

/-- A scope occurrence that lies within `State.root` and not within a left `scope` still does after leaving it:
nothing on its way up lies within `scope`, or it would itself. -/
private theorem Left.reaches {before after : State} {scope : ScopeOccurrenceId} (left : Left before after scope)
    {x : ScopeOccurrenceId} (within : Within before x State.root) : ¬ Within before x scope → Within after x State.root := by
  generalize rooted : State.root = root at within
  induction within with
  | refl => intro _; subst rooted; exact .refl _
  | parent child parent _ member link _ ih =>
    intro outside
    exact .parent child parent _ ((left.scopes child).mpr ⟨member, outside⟩) link
      (ih rooted fun inside => outside (.parent child parent scope member link inside))

/-- Leaving a present scope occurrence other than the root keeps a state well-formed: whatever stands outside it waits
for, hangs on and is owned by occurrences outside it, since an item hangs on an occurrence of its own scope occurrence
and a scope occurrence lies directly below its owner's. -/
theorem Left.wellFormed {before after : State} {scope : ScopeOccurrenceId} (formed : WellFormed program before)
    (left : Left before after scope) (present : scope ∈ scopeIds before) (notRoot : scope ≠ State.root)
    (busy : BusyCounted after) (busyCompact : BusyCompact after) (indexes : IndexesCompact after) (holders : HoldersIndexed after.slots.compensation) (registry : RegistryCompact after.slots.compensation)
    (retainedIn : RetainedIndexed after.slots.compensation) (tokensIn : TokensIndexed after)
    (owners : OwnersIndexed after) (attached : AttachedIndexed after) (elements : ElementsIndexed after)
    (resumes : ResumesCounted after.slots.compensation) (reach : ReachCounted after) (called : CalledIndexed after)
    (refs : RefsBy (key before) after.refs after.occurrenceMap)
    (triggers : TriggersCounted after.slots.compensation) : WellFormed program after := by
  have sameStarts : starts after = starts before := by simp only [starts, left.transitions, left.started]
  have grows := left.scopeGrows
  have stays : ∀ id, id ∈ scopeIds before → ¬ Within before id scope → id ∈ scopeIds after := fun id member outside => by
    obtain ⟨entry, inside, named⟩ := List.mem_map.mp member
    exact List.mem_map.mpr ⟨entry, (left.scopes entry).mpr ⟨inside, named ▸ outside⟩, named⟩
  have housed : ∀ occurrence ∈ after.occurrences, occurrence.scope ∈ scopeIds after := fun occurrence member => by
    obtain ⟨old, outside⟩ := (left.occurrences occurrence).mp member
    exact stays _ (formed.owned.occurrenceScopes occurrence old) outside
  have keys : ∀ occurrence ∈ after.occurrences, key after occurrence = key before occurrence := fun occurrence member =>
    key_congr (left.instances _ (housed occurrence member))
  have kept := left.occurrencesSublist.subset
  have counts : ∀ k, Counted before k → Counted after k := fun _ counted =>
    counted.congr left.activations (fun _ _ held => left.issued ▸ held)
  refine ⟨?issued, ?distinct, ?startedOnce, ?activations, ?reservations, ?owned, ?rooted,
    ?failure, ?queue, ?counted, ?occurrencesCounted, ?ownedBelow, ?claimed, ?settled, ?attachedReserved, ?typed,
    ?worked, ?roles, ?raises, ?bodyRoles, ?itemRoles, ?issuer, ?busy, ?busyCompact, ?indexes, ?tokensIn, ?owners, ?attached, ?elements, ?holders, ?registryCompact,
    ?retainedIn, ?resumes, ?reach, ?called, ?refs, ?triggers, ?parkedTargets, ?parkedArrived, ?parkedIndexed, ?rounds, ?queues, ?covered, ?sited, ?innerStarted, ?stagedItems, ?startsPlaced, ?instancesStand, ?exits, ?resumesEvent⟩
  case queues => exact formed.queues.ofKept left.queues left.outboxes left.transitions
  case covered =>
    exact formed.covered.shrink (order := Nat.le_of_eq left.nextOrder.symm) (fun _ member => left.scopesSubset member) (fun _ member => kept member)
      (fun item member => ((left.items item).mp member).1) (.of_eq left.issued) grows left.occurrenceGrows
      (fun k v found => by
        have was := left.slots.held k v found
        obtain ⟨same, standing, -⟩ := formed.covered.held k v was
        exact ⟨was, stays _ standing (same ▸ left.heldOutside k v found)⟩)
      (fun k v found => by
        have was := left.slots.records found
        exact ⟨was, stays _ (formed.covered.bodies k v was).1 (left.recordsOutside k v found)⟩)
      left.marks (fun request queued => formed.covered.begins request (queued.shrink
        (fun _ member => left.signals ▸ member) (fun _ member => left.tokensSublist.subset member)))
      (fun run member => let was := left.slots.runs run member
        ⟨was, stays _ (formed.covered.runsStanding run was) (left.runsOutside run member)⟩) counts left.compensationMarks
  case issued =>
    exact ⟨fun occurrence member => left.occurrenceGrows _ (formed.issued.occurrences occurrence (kept member)),
      issuedItems_transport left.openItemsSub (fun _ member => left.occurrencesSublist.subset member) left.ordinals
        (.of_eq left.issued) formed.issued.items,
      fun entry member => grows.issued (formed.issued.scopes entry (left.scopesSubset member)),
      formed.issued.positionsKept (fun _ member => left.scopesSubset member) (.of_eq left.issued),
      formed.issued.occurrencePositionsKept (fun _ member => kept member) (.of_eq left.issued),
      formed.issued.namesKept (fun _ member => left.scopesSubset member) (.of_eq left.issued),
      formed.issued.slotsKept left.issued⟩
  case distinct =>
    refine ⟨left.occurrencesSub.keyed formed.distinct.occurrencesKeyed,
      left.openItemsSub.keyed formed.distinct.items,
      left.scopesSub.keyed formed.distinct.scopesKeyed, ?_⟩
    rw [List.map_congr_left keys]
    exact formed.distinct.keys.sublist (left.occurrencesSublist.map _)
  case startedOnce => simpa only [StartedOnce, sameStarts] using formed.startedOnce
  case activations => exact formed.activations.congr left.activations
  case reservations =>
    intro occurrence member unbegun fact started
    rw [keys occurrence member]
    exact formed.reservations occurrence (kept member) unbegun fact (sameStarts ▸ started)
  case owned =>
    refine ⟨housed, fun item member => ?_, fun item member => ?_, fun item member host attached => ?_,
      fun entry member owner owned => ?_, fun variables member => ?_, fun token member => ?_,
      fun occurrence member => formed.owned.occurrenceKeys occurrence (left.occurrencesSublist.subset member),
      fun occurrence member => formed.owned.occurrenceElements occurrence (left.occurrencesSublist.subset member),
      fun waiting member => stays _ (formed.owned.parkedScopes waiting (left.slots.parked waiting member))
        (left.parkedOutside waiting member)⟩
    · obtain ⟨old, outside⟩ := (left.items item).mp member
      exact stays _ (formed.owned.itemScopes item old) outside
    · obtain ⟨old, outside⟩ := (left.items item).mp member
      obtain ⟨occurrence, inside, named, rest⟩ := formed.owned.itemOccurrences item old
      exact ⟨occurrence, (left.occurrences occurrence).mpr ⟨inside, rest.2 ▸ outside⟩, named, rest⟩
    · obtain ⟨old, outside⟩ := (left.items item).mp member
      obtain ⟨occurrence, inside, named, rest⟩ := formed.owned.attachments item old host attached
      exact ⟨occurrence, (left.occurrences occurrence).mpr ⟨inside, rest.2 ▸ outside⟩, named, rest⟩
    · obtain ⟨old, outside⟩ := (left.scopes entry).mp member
      obtain ⟨occurrence, inside, named, begunFlag⟩ := formed.owned.scopeOwners entry old owner owned
      refine ⟨occurrence, (left.occurrences occurrence).mpr ⟨inside, fun within => outside ?_⟩, named, begunFlag⟩
      exact .parent entry occurrence.scope scope old (formed.ownedBelow entry old occurrence inside (named ▸ owned)) within
    · obtain ⟨entries, held⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp member)
      obtain ⟨old, outside⟩ := (left.variables variables entries).mp held
      exact stays _ (formed.owned.variableScopes variables (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by simp only [old,
          Option.isSome_some])))
        outside
    · obtain ⟨old, outside⟩ := (left.tokens token).mp member
      exact stays _ (formed.owned.tokenScopes token old) outside
  case rooted =>
    obtain ⟨rootPresent, parentless, reach⟩ := formed.rooted
    obtain ⟨scopeEntry, scopeInside, scopeNamed⟩ := List.mem_map.mp present
    refine ⟨stays _ rootPresent fun inside => notRoot (Within.antisymm formed rootPresent inside
      (scopeNamed ▸ reach scopeEntry scopeInside)).symm, fun entry member => parentless entry
      (left.scopesSubset member), fun entry member => ?_⟩
    obtain ⟨old, outside⟩ := (left.scopes entry).mp member
    exact left.reaches (reach entry old) outside
  case failure => simpa only [FailureRecorded, left.failure, left.status] using formed.failure
  case queue =>
    have queue := formed.queue
    refine ⟨by simpa only [left.signals] using queue.ends,
      fun id leave writes rule queued =>
        let ⟨named, unstaged⟩ := queue.completes id leave writes rule (left.signals ▸ queued)
        ⟨left.occurrenceGrows _ named, fun occurrence member => unstaged occurrence (kept member)⟩, fun scope activity trigger leave resume queued =>
        (queue.compensates scope activity trigger leave resume (left.signals ▸ queued)).keep grows counts
          left.occurrenceGrows,
      fun raised origin queued => (queue.cancels raised origin (left.signals ▸ queued)).keep grows counts
        fun x _ stands =>
          ⟨let ⟨entry, inside, named⟩ := List.mem_map.mp stands; List.mem_map.mpr ⟨entry, left.scopesSubset inside, named⟩,
            left.instances x stands⟩,
      fun id fired queued => (queue.fires id fired (left.signals ▸ queued)).imp_left fun sound => sound.keep (fun _ _ held => left.issued ▸ held)
        fun _ member _ => .inl ((left.items _).mp member).1⟩
  case counted =>
    exact fun fact started => (formed.counted fact (sameStarts ▸ started)).congr left.activations (fun _ _ held => left.issued ▸ held)
  case occurrencesCounted =>
    intro occurrence member
    rw [keys occurrence member]
    exact (formed.occurrencesCounted occurrence (kept member)).congr left.activations (fun _ _ held => left.issued ▸ held)
  case ownedBelow =>
    exact fun entry member occurrence inside owned =>
      formed.ownedBelow entry (left.scopesSubset member) occurrence (kept inside) owned
  case claimed =>
    exact formed.claimed.shrink (fun _ member => left.openItemsSub.items member) (fun _ member => kept member)
      housed (fun x member => by
        obtain ⟨entry, inside, named⟩ := List.mem_map.mp member
        exact List.mem_map.mpr ⟨entry, left.scopesSubset inside, named⟩)
      left.instances (left.occurrenceGrows) grows (by rw [left.signals]; exact .refl _) (.of_sublist left.tokensSublist)
  case settled =>
    exact formed.settled.transport left.slots (left.occurrenceGrows) grows (fun _ member _ => .inl (kept member))
      (fun _ queued => queued.shrink (fun _ member => left.signals ▸ member) (fun _ member => left.tokensSublist.subset member))
      (fun _ member => left.signals ▸ member) (fun _ member => .inl (left.scopesSubset member))
  case attachedReserved =>
    exact formed.attachedReserved.shrink (fun _ member => left.openItemsSub.items member) fun _ member _ => kept member
  case typed =>
    exact formed.typed.shrink (fun _ member => left.openItemsSub.items member) (fun _ member _ => kept member)
      fun _ member => left.signals ▸ member
  case worked => exact formed.worked.shrink (fun _ member => left.openItemsSub.items member) fun _ member _ => kept member
  case roles => exact formed.roles.shrink fun _ member => kept member
  case bodyRoles => exact formed.bodyRoles.shrink fun _ member => kept member
  case itemRoles =>
    exact formed.itemRoles.shrink (fun _ member => left.openItemsSub.items member) fun _ member => kept member
  case sited => exact formed.sited.shrink (fun _ member => left.openItemsSub.items member) fun _ member => kept member
  case innerStarted => exact fun request queued => (formed.innerStarted request (queued.shrink
    (fun _ member => left.signals ▸ member) (fun _ member => left.tokensSublist.subset member))).mono fun _ member _ => kept member
  case stagedItems => exact formed.stagedItems.shrink (fun _ member => kept member) fun _ member => left.openItemsSub.items member
  case startsPlaced =>
    intro item member site
    obtain ⟨old, outside⟩ := (left.items item).mp member
    have standing := stays _ (formed.owned.itemScopes item old) outside
    rw [declaredAt_at (scopeEntry_sub left.scopesSub (left.scopesSub.keyed formed.distinct.scopesKeyed) standing)
      (left.instanceSlots _ standing)]
    exact formed.startsPlaced item old site
  case instancesStand =>
    intro k v found
    obtain ⟨was, outside⟩ := left.instanceKeys k v found
    exact stays k (formed.instancesStand k v was) outside
  case exits =>
    exact formed.exits.shrink grows (fun _ member => left.scopesSubset member) (fun _ member => left.signals ▸ member)
      left.slots.runs
  case resumesEvent => exact formed.resumesEvent.shrink (fun _ member => left.signals ▸ member) left.slots.runs
  case raises =>
    exact formed.raises.transport (fun _ _ queued => left.signals ▸ queued) grows left.occurrenceGrows fun _ member _ => kept member
  case issuer => exact formed.issuer.same left.issued left.issuing left.issueNext left.transitions
  case holders => exact holders
  case registryCompact => exact registry
  case retainedIn => exact retainedIn
  case resumes => exact resumes
  case called => exact called
  case refs => exact refs.congr (fun _ => rfl) fun id o at_ => keys o (mem_occurrenceList.mpr ⟨id, at_⟩)
  case triggers => exact triggers
  case parkedTargets => exact formed.parkedTargets.sub left.slots.parked
  case parkedArrived => exact formed.parkedArrived.sub left.slots.parked fun _ member => left.occurrencesSublist.subset member
  case parkedIndexed => exact left.slots.indexed formed.parkedIndexed
  case rounds => exact formed.rounds.frame left.offerRounds left.transitions
  case indexes => exact indexes
  case busy => exact busy
  case busyCompact => exact busyCompact
  case reach => exact reach
  case tokensIn => exact tokensIn
  case owners => exact owners
  case attached => exact attached
  case elements => exact elements

end Kernel.Laws.State
