module

public import Kernel.Laws.State.Opens
public import Kernel.Laws.State.Called

/-! # Laws of the kernel state: entering a scope occurrence and queuing bare begins

That `State.enterScope` keeps `WellFormed` when it enters below a scope occurrence that stands, owned, if at all, by a
begun occurrence running there, composed from `Kernel.Laws.State.enterScope_eq`; it reads no body. The new scope
occurrence takes a key no history holds (`Laws.State.entered_unissued`), so nothing standing or queued names it, and
every history grows into one that does (`ScopeGrows.enter`); what stood keeps its process
instance, since its parent chain is unchanged (`Laws.State.instanceOf_kept`). A bare begin, which names no
reservation, queued as a signal or deferred onto the work stack in a scope occurrence that stands, claims nothing, so
it keeps the claims single and what has settled settled. A Compensation Event Sub-Process's job, which stands in the
context a handler's entry made in place of its bare begin (R-07), keeps the same. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

variable {program : Program}

open Kernel

/-- A containment holds in a state that keeps every scope occurrence. -/
theorem Within.grow {s t : State} (scopes : ∀ entry ∈ s.scopes, entry ∈ t.scopes) {inner outer : ScopeOccurrenceId}
    (within : Within s inner outer) : Within t inner outer := by
  induction within with
  | refl scope => exact .refl scope
  | parent child parent outer member link _ ih => exact .parent child parent outer (scopes child member) link ih

/-- What entering the scope occurrence `entry` makes of `before`, apart from the key it takes: `entry` joins the scope
occurrences with its variable set, holding `locals`; the slots hold nothing new and nothing else changes but the
instances a called root records (`State.enterScope`, `State.enterCalled`). -/
structure ScopeAppended (before after : State) (entry : ScopeOccurrence) (locals : List (String × Value)) : Prop where
  occurrenceOrdinals : after.occurrenceOrdinals = before.occurrenceOrdinals
  scopeMap : after.scopeMap = before.scopeMap.insert entry.id entry
  variables : after.variables = before.variables.insert entry.id (Variables.ofBindings locals)
  occurrenceMap : after.occurrenceMap = before.occurrenceMap
  itemMap : after.openItems = before.openItems ∧ after.itemOrdinals = before.itemOrdinals
  tokens : allQueuedTokens after = allQueuedTokens before
  signals : allSignals after = allSignals before
  activations : after.activations = before.activations
  journal : after.journal = before.journal
  transitions : after.transitions = before.transitions
  offerRounds : after.offerRounds = before.offerRounds := by rfl
  /-- Entering moves no queue key and no outbox (`QueuesKeyed`). -/
  queues : QueuesKeyed before → QueuesKeyed after := by exact id
  /-- Entering journals no start or end; a called root's instance fact is the draft's only change
  (`State.enterCalled`). -/
  started : after.draft.started = before.draft.started
  ended : after.draft.ended = before.draft.ended
  status : after.status = before.status
  failure : after.failure = before.failure
  instanceId : after.instanceId = before.instanceId
  slots : SlotsWithin before after
  /-- The closure's Multi-Instance marks stay. -/
  marks : ∀ k, before.slots.touchedBodies.contains k = true → after.slots.touchedBodies.contains k = true := by
    exact fun _ => id
  /-- The closure's compensation marks stay. -/
  compensationMarks : MarksKept before.slots.compensation after.slots.compensation := by exact .same _
  attachedIndex : after.attached = before.attached := by rfl
  elementsIndex : after.elements = before.elements := by rfl
  refsIndex : after.refs = before.refs := by rfl

/-- The occurrences stay: the occurrence map does (`occurrenceMap`). -/
theorem ScopeAppended.occurrences {before after : State} {entry : ScopeOccurrence} {locals : List (String × Value)}
    (appended : ScopeAppended before after entry locals) : after.occurrences = before.occurrences :=
  occurrences_congr appended.occurrenceMap

/-- The scope occurrences after an entry under a key none holds: the old ones and the entry. -/
theorem ScopeAppended.mem_scopes {before after : State} {entry : ScopeOccurrence} {locals : List (String × Value)}
    (appended : ScopeAppended before after entry locals) (keyed : ScopesKeyed before.scopeMap)
    (fresh : ∀ old ∈ before.scopes, old.id ≠ entry.id) {found : ScopeOccurrence} :
    found ∈ after.scopes ↔ found ∈ before.scopes ∨ found = entry := by
  rw [scopes_eq after, appended.scopeMap]
  exact mem_scopeList_insert_fresh keyed fresh

/-- What entering the scope occurrence `entry` makes of `before`: `ScopeAppended`, under a key never issued, every
history growing into one that holds it, the issue table growing and the issuer staying fresh (DC12). -/
structure Enters (before after : State) (entry : ScopeOccurrence) (locals : List (String × Value)) : Prop
    extends ScopeAppended before after entry locals where
  unissued : ¬ ScopeIssued before entry.id
  /-- The entry's key is a fresh issue, which the commit renames. -/
  freshId : entry.id.fresh = true
  scopeGrows : ScopeGrows before after
  entered : Historic before → ScopeIssued after entry.id
  table : TableGrows before after
  issuer : IssuerFresh before → IssuerFresh after
  positionTabled : ∀ unit index, entry.position = .fresh unit index → after.issued[Issue.fresh unit index]? = some .position
  /-- Entering issues no activation. -/
  slotsFrom : ∀ (issue : Issue) (slot : ActivationSlot), after.issued[issue]? = some (.activation slot) → before.issued[issue]? = some (.activation slot)
  /-- Entering takes no order position: the scope occurrence's position is a fresh issue. -/
  nextOrder : after.nextOrder = before.nextOrder := by exact rfl
  /-- What stood keeps its instance slot; only a called root's own slot is written. -/
  instanceSlots : ∀ x ∈ scopeIds before, after.slots.instances[x]? = before.slots.instances[x]?
  /-- Every instance slot is one that stood or the entry's own. -/
  instanceKeys : ∀ k v, after.slots.instances[k]? = some v → before.slots.instances[k]? = some v ∨ k = entry.id

/-- The item list stays: the item map does (`itemMap`). -/
theorem Enters.items {before after : State} {entry : ScopeOccurrence} {locals : List (String × Value)}
    (frame : Enters before after entry locals) : itemList after.openItems = itemList before.openItems :=
  items_congr frame.itemMap.1

/-- Entering a scope occurrence below one that stands, owned, if at all, by a begun occurrence running there, keeps a
state well-formed. -/
theorem Enters.wellFormed {s after : State} {entry : ScopeOccurrence} {locals : List (String × Value)}
    (formed : WellFormed program s) (enters : Enters s after entry locals) (busy : BusyCounted after) (busyCompact : BusyCompact after) (indexes : IndexesCompact after)
    (reach : ReachCounted after) (indexed : TokensIndexed after) (owners : OwnersIndexed after)
    (holders : HoldersIndexed after.slots.compensation) (registry : RegistryCompact after.slots.compensation) (retainedIn : RetainedIndexed after.slots.compensation)
    (resumes : ResumesCounted after.slots.compensation) (called : CalledIndexed after) (triggers : TriggersCounted after.slots.compensation) {parent : ScopeOccurrenceId}
    (stands : parent ∈ scopeIds s) (entryParent : entry.parent = some parent)
    (ownerBegun : ∀ id, entry.occurrence = some id → ∃ occurrence ∈ s.occurrences, occurrence.id = id ∧
      occurrence.begun = true ∧ occurrence.scope = parent)
    (entryNamed : ∀ name, entry.calledInstance = some name → NameTabled after name) :
    WellFormed program after := by
  have fresh : ∀ found ∈ s.scopes, found.id ≠ entry.id := fun found inside same =>
    enters.unissued (same ▸ formed.issued.scopes found inside)
  have keyedAfter : ScopesKeyed after.scopeMap := by
    rw [enters.scopeMap]; exact scopesKeyed_insert formed.distinct.scopesKeyed entry
  have memAfter : ∀ found, found ∈ after.scopes ↔ found ∈ s.scopes ∨ found = entry := fun _ =>
    enters.mem_scopes formed.distinct.scopesKeyed fresh
  have members : ∀ found ∈ after.scopes, found ∈ s.scopes ∨ found = entry := fun found inside => (memAfter found).mp inside
  have grows : ∀ found ∈ s.scopes, found ∈ after.scopes := fun found inside => (memAfter found).mpr (.inl inside)
  have idsMem : ∀ x, x ∈ scopeIds after ↔ x ∈ scopeIds s ∨ x = entry.id := fun x => by
    simp only [scopeIds, List.mem_map, memAfter]
    constructor
    · rintro ⟨found, old | rfl, rfl⟩; exact .inl ⟨found, old, rfl⟩; exact .inr rfl
    · rintro (⟨found, old, rfl⟩ | rfl); exact ⟨found, .inl old, rfl⟩; exact ⟨entry, .inr rfl, rfl⟩
  have nodup : (scopeIds after).Nodup := by rw [scopeIds, scopes_eq]; exact scopeList_nodup keyedAfter
  have rootBelow : ScopeIssued s State.root := by
    obtain ⟨found, inside, named⟩ := List.mem_map.mp formed.rooted.1
    exact named ▸ formed.issued.scopes found inside
  have notRoot : entry.id ≠ State.root := fun same => enters.unissued (same ▸ rootBelow)
  have below : ∀ x ∈ scopeIds s, ScopeIssued s x := fun x member => by
    obtain ⟨found, inside, named⟩ := List.mem_map.mp member
    exact named ▸ formed.issued.scopes found inside
  have idsGrow : ∀ x ∈ scopeIds s, x ∈ scopeIds after := fun x member => (idsMem x).mpr (.inl member)
  have occurrenceGrows : OccurrenceGrows s after := .enter enters.scopeGrows (fun x standing => by
      change x ∈ scopeIds after at standing
      rcases (idsMem x).mp standing with old | new
      · exact .inl old
      · rw [new]; exact .inr enters.unissued) enters.occurrenceOrdinals enters.table
  have hOcc := enters.occurrences
  have hItems := enters.items
  have hTokens := enters.tokens
  have hSignals := enters.signals
  have hVars := enters.variables
  have startsEq : starts after = starts s := by simp [starts, enters.transitions, enters.started]
  have countedEq : ∀ k, Counted s k → Counted after k := fun _ => Counted.congr enters.activations enters.table
  have queuedEq : ∀ request, Queued after request ↔ Queued s request := by simp [Queued, hSignals, hTokens]
  have parentless : ∀ found ∈ after.scopes, found.parent = none → found.id = State.root := fun found inside orphan => by
    rcases members found inside with old | rfl
    · exact (formed.rooted.2.1 found old).mp orphan
    · simp [entryParent] at orphan
  have instances : ∀ x ∈ scopeIds s, after.instanceOf x = s.instanceOf x := fun x present =>
    instanceOf_kept formed keyedAfter parentless enters.instanceId present fun found inside _ => grows found inside
  have keys : ∀ occurrence ∈ s.occurrences, key after occurrence = key s occurrence := fun occurrence member =>
    key_congr (instances _ (formed.owned.occurrenceScopes occurrence member))
  have parentWithin : Within s parent State.root := by
    obtain ⟨found, inside, named⟩ := List.mem_map.mp stands
    exact named ▸ formed.rooted.2.2 found inside
  have issued : IssuedBelow after := ⟨fun occurrence member => by
      rw [hOcc] at member
      exact occurrenceGrows _ (formed.issued.occurrences occurrence member),
    fun item member => by
      rw [hItems] at member
      obtain ⟨committed, below, tabled⟩ := formed.issued.items item member
      exact ⟨committed, fun present => by rw [enters.itemMap.2]; exact below (hOcc ▸ present),
        fun unit index fresh => enters.table _ _ (tabled unit index fresh)⟩,
    fun found member => by
      rcases members found member with old | rfl
      · exact enters.scopeGrows.issued (formed.issued.scopes found old)
      · exact enters.entered rootBelow.historic,
    fun found member unit index pending => by
      rcases members found member with old | rfl
      · exact enters.table _ _ (formed.issued.positions found old unit index pending)
      · exact enters.positionTabled unit index pending,
    fun found member unit index pending =>
      let ⟨slot, held⟩ := formed.issued.occurrencePositions found (hOcc ▸ member) unit index pending
      ⟨slot, enters.table _ _ held⟩,
    fun found member name called => by
      rcases members found member with old | rfl
      · exact (formed.issued.names found old name called).grow enters.table
      · exact entryNamed name called,
    formed.issued.slotsGrow enters.table fun issue slot held => .inl (enters.slotsFrom issue slot held)⟩
  have distinct : Distinct after := ⟨enters.occurrenceMap ▸ formed.distinct.occurrencesKeyed,
    enters.itemMap.1 ▸ formed.distinct.items, keyedAfter, by
      rw [hOcc, List.map_congr_left keys]
      exact formed.distinct.keys⟩
  have owned : Owned after := ⟨fun occurrence member => by
      rw [hOcc] at member
      exact idsGrow _ (formed.owned.occurrenceScopes occurrence member),
    fun item member => by
      rw [hItems] at member
      exact idsGrow _ (formed.owned.itemScopes item member),
    fun item member => by
      rw [hOcc]
      rw [hItems] at member
      exact formed.owned.itemOccurrences item member,
    fun item member host attached => by
      rw [hOcc]
      rw [hItems] at member
      exact formed.owned.attachments item member host attached,
    fun found member id link => by
      rw [hOcc]
      rcases members found member with old | rfl
      · exact formed.owned.scopeOwners found old id link
      · obtain ⟨occurrence, inside, named, begun⟩ := ownerBegun id link
        exact ⟨occurrence, inside, named, begun.1⟩,
    fun x member => by
      rw [hVars, Std.ExtTreeMap.mem_insert, Std.LawfulEqCmp.compare_eq_iff_eq] at member
      rcases member with rfl | old
      · exact (idsMem _).mpr (.inr rfl)
      · exact idsGrow _ (formed.owned.variableScopes x old),
    fun token member => by
      rw [hTokens] at member
      exact idsGrow _ (formed.owned.tokenScopes token member),
    fun occurrence member => by
      rw [hOcc] at member
      exact formed.owned.occurrenceKeys occurrence member,
    fun occurrence member => by
      rw [hOcc] at member
      exact formed.owned.occurrenceElements occurrence member,
    fun waiting member => idsGrow _ (formed.owned.parkedScopes waiting (enters.slots.parked waiting member))⟩
  have rooted : Rooted after := ⟨idsGrow _ formed.rooted.1, fun found member => by
      rcases members found member with old | rfl
      · exact formed.rooted.2.1 found old
      · exact ⟨fun orphan => by simp [entryParent] at orphan, fun same => absurd same notRoot⟩,
    fun found member => by
      rcases members found member with old | rfl
      · exact (formed.rooted.2.2 found old).grow grows
      · exact .parent _ parent _ ((memAfter _).mpr (.inr rfl)) entryParent
          (parentWithin.grow grows)⟩
  have queue : QueueSound after := ⟨fun status failure member => by
      rw [hSignals] at member
      exact formed.queue.ends status failure member,
    fun id leave writes rule member => by
      rw [hSignals] at member
      exact (formed.queue.completes id leave writes rule member).imp (occurrenceGrows _) fun unstaged occurrence present =>
        unstaged occurrence (hOcc ▸ present),
    fun scope activity trigger leave resume member => by
      rw [hSignals] at member
      exact (formed.queue.compensates scope activity trigger leave resume member).keep enters.scopeGrows countedEq
        occurrenceGrows,
    fun raised origin member => by
      rw [hSignals] at member
      refine (formed.queue.cancels raised origin member).keep enters.scopeGrows countedEq fun x issued stands => ?_
      rcases (idsMem x).mp stands with old | rfl
      · exact ⟨old, instances x old⟩
      · exact absurd issued enters.unissued,
    fun id fired member => by
      rw [hSignals] at member
      exact (formed.queue.fires id fired member).imp_left fun sound =>
        sound.keep enters.table fun _ inside _ => .inl (enters.items ▸ inside)⟩
  have ownedBelow : OwnedBelow after := fun found member occurrence present link => by
    rw [hOcc] at present
    rcases members found member with old | rfl
    · exact formed.ownedBelow found old occurrence present link
    · obtain ⟨owner, inside, named, begun⟩ := ownerBegun occurrence.id link
      have same : owner = occurrence := nodup_map_eq formed.distinct.occurrences inside present named
      rw [entryParent, ← same, begun.2]
  have claimed : ReservationsClaimed after := ⟨fun item member attached reserved other inside same => by
      rw [hItems] at member inside
      rw [hOcc] at reserved
      exact formed.claimed.attached item member attached reserved other inside same,
    fun request queued => by
      obtain ⟨distinctNames, beginnable⟩ := formed.claimed.named request ((queuedEq request).mp queued)
      refine ⟨distinctNames, fun id named => ?_⟩
      obtain ⟨⟨idBelow, facts⟩, fits⟩ := beginnable id named
      refine ⟨⟨occurrenceGrows _ idBelow, fun occurrence member same => ?_⟩, fun occurrence member same => by
        rw [hOcc] at member
        exact fits occurrence member same⟩
      rw [hOcc] at member
      obtain ⟨unbegun, free, instance_, unjob⟩ := facts occurrence member same
      refine ⟨unbegun, by rw [hItems]; exact free, fun present => ?_, unjob⟩
      rcases (idsMem _).mp present with old | new
      · rw [instances _ old, instances _ (formed.owned.occurrenceScopes occurrence member)]
        exact instance_ old
      · have issuedScope := formed.claimed.scopesIssued request ((queuedEq request).mp queued)
        rw [new] at issuedScope
        exact absurd issuedScope enters.unissued,
    fun first second pair => by
      rw [hSignals] at pair
      exact formed.claimed.signalsApart first second pair,
    fun first second pair => by
      rw [hTokens] at pair
      exact formed.claimed.tokensApart first second pair,
    fun first second signal token => by
      rw [hSignals] at signal
      rw [hTokens] at token
      exact formed.claimed.queuesApart first second signal token,
    fun request id leave writes rule queued named => by
      rw [hSignals]
      exact formed.claimed.uncompleted request id leave writes rule ((queuedEq request).mp queued) named,
    fun request queued => enters.scopeGrows.issued (formed.claimed.scopesIssued request ((queuedEq request).mp queued)),
    fun request queued id named occurrence member => by
      rw [hOcc] at member
      exact formed.claimed.innerPlaced request ((queuedEq request).mp queued) id named occurrence member⟩
  exact ⟨issued, distinct, by simpa [StartedOnce, startsEq] using formed.startedOnce,
    formed.activations.congr enters.activations,
    fun occurrence member unbegun fact started => by
      rw [hOcc] at member
      rw [startsEq] at started
      rw [keys occurrence member]
      exact formed.reservations occurrence member unbegun fact started,
    owned, rooted, by
      unfold FailureRecorded
      rw [enters.failure, enters.status]
      exact formed.failure,
    queue, fun fact member => countedEq _ (formed.counted fact (startsEq ▸ member)),
    fun occurrence member => by
      rw [hOcc] at member
      rw [keys occurrence member]
      exact countedEq _ (formed.occurrencesCounted occurrence member),
    ownedBelow, claimed,
    formed.settled.transport enters.slots occurrenceGrows enters.scopeGrows
      (fun occurrence member _ => .inl (hOcc ▸ member))
      (fun request queued => (queuedEq request).mp queued) (fun signal member => hSignals ▸ member)
      fun found member => (members found member).imp (fun old => old) fun same => by rw [same]; exact enters.unissued,
    formed.attachedReserved.shrink (fun _ member => enters.items ▸ member) fun _ member _ => hOcc ▸ member,
    formed.typed.shrink (fun _ member => enters.items ▸ member) (fun _ member _ => hOcc ▸ member)
      fun _ member => hSignals ▸ member,
    formed.worked.shrink (fun _ member => enters.items ▸ member) (fun _ member _ => hOcc ▸ member),
    formed.roles.shrink fun _ member => hOcc ▸ member,
    formed.raises.transport (fun _ _ queued => hSignals ▸ queued) enters.scopeGrows occurrenceGrows
      fun _ member _ => hOcc ▸ member,
    formed.bodyRoles.shrink fun _ member => hOcc ▸ member,
    formed.itemRoles.shrink (fun _ member => enters.items ▸ member) fun _ member => hOcc ▸ member,
    enters.issuer formed.issuer, busy, busyCompact, indexes, indexed, owners,
    by rw [AttachedIndexed, enters.attachedIndex, enters.itemMap.1]; exact formed.attached,
    by rw [ElementsIndexed, enters.elementsIndex, enters.itemMap.1]; exact formed.elements, holders, registry, retainedIn, resumes, reach, called,
    formed.refs.frame enters.refsIndex enters.occurrenceMap keys, triggers, formed.parkedTargets.sub enters.slots.parked,
    formed.parkedArrived.sub enters.slots.parked (fun _ member => hOcc ▸ member), enters.slots.indexed formed.parkedIndexed,
    formed.rounds.frame enters.offerRounds enters.transitions, enters.queues formed.queues,
    formed.covered.extend (runs := fun run member => let was := enters.slots.runs run member
        ⟨was, idsGrow _ (formed.covered.runsStanding run was)⟩)
      (fun found inside => (members found inside).imp id fun same => by
        rw [same]; exact ⟨enters.freshId, fun standing => enters.unissued (below _ standing)⟩)
      (fun _ member => hOcc ▸ member) (fun _ member => enters.items ▸ member) enters.table enters.scopeGrows occurrenceGrows
      (fun k v found => let was := enters.slots.held k v found; ⟨was, idsGrow _ (formed.covered.held k v was).2.1⟩)
      (fun k v found => let was := enters.slots.records found; ⟨was, idsGrow _ (formed.covered.bodies k v was).1⟩)
      enters.marks (fun request queued => formed.covered.begins request ((queuedEq request).mp queued)) countedEq
      enters.compensationMarks (Nat.le_of_eq enters.nextOrder.symm),
    formed.sited.shrink (fun _ member => enters.items ▸ member) fun _ member => hOcc ▸ member,
    fun request queued => (formed.innerStarted request ((queuedEq request).mp queued)).mono fun _ member _ => hOcc ▸ member,
    formed.stagedItems.shrink (fun _ member => hOcc ▸ member) fun _ member => enters.items ▸ member,
    fun item member site => by
      have old := enters.items ▸ member
      have standing := formed.owned.itemScopes item old
      have apart : entry.id ≠ item.scope := fun same => enters.unissued (by
        obtain ⟨found, inside, named⟩ := List.mem_map.mp standing
        exact same ▸ named ▸ formed.issued.scopes found inside)
      rw [declaredAt_at (by rw [enters.scopeMap, Std.ExtTreeMap.getElem?_insert]; simp [apart])
        (enters.instanceSlots _ standing)]
      exact formed.startsPlaced item old site,
    fun k v found => (enters.instanceKeys k v found).elim (fun was => (idsMem k).mpr (.inl (formed.instancesStand k v was)))
      fun same => (idsMem k).mpr (.inr same),
    formed.exits.transport enters.scopeGrows
      (fun found inside => (members found inside).imp id fun same => by rw [same]; exact enters.unissued)
      (fun run member => .inl (enters.slots.runs run member)) fun _ member => .inl (hSignals ▸ member),
    formed.resumesEvent.shrink (fun _ member => hSignals ▸ member) enters.slots.runs⟩

/-- A state whose scope map is another's with one entry inserted under its own key stands on the old keys and that key. -/
theorem keys_insert {s t : State} {k : ScopeOccurrenceId} {new : ScopeOccurrence} (map : t.scopeMap = s.scopeMap.insert k new)
    (named : new.id = k) : ∀ x ∈ standingKeys t, x ∈ standingKeys s ∨ x = k := by
  intro x member
  obtain ⟨scope, inside, rfl⟩ := List.mem_map.mp member
  rw [scopes_eq, map] at inside
  rcases mem_scopeList_insert_sub inside with rfl | old
  · exact .inr named
  · exact .inl (List.mem_map.mpr ⟨scope, (scopes_eq s) ▸ old, rfl⟩)

theorem keys_insert_self {s t : State} {k : ScopeOccurrenceId} {new : ScopeOccurrence} (map : t.scopeMap = s.scopeMap.insert k new)
    (named : new.id = k) : k ∈ standingKeys t :=
  List.mem_map.mpr ⟨new, by rw [scopes_eq, map]; exact mem_scopeList.mpr ⟨k, Std.ExtTreeMap.getElem?_insert_self⟩, named⟩

/-- Entering a scope occurrence issues a scope and a position, no activation. -/
theorem entered_slots {m : Std.ExtTreeMap Issue ClaimSlot compare} {k k' issue : Issue} {scope : ScopeSlot}
    {slot : ActivationSlot} (held : ((m.insert k (.scope scope)).insert k' .position)[issue]? = some (.activation slot)) :
    m[issue]? = some (.activation slot) := by
  rcases activation_of_insert held with held | bad
  · rcases activation_of_insert held with held | bad
    · exact held
    · cases bad
  · cases bad

/-- Entering a scope occurrence under a fresh issuer grows the issue table by the issuer's next issue (DC12). -/
theorem enterScope_table {frame : Bool} {s : State} (fresh : IssuerFresh s) (element : ElementId) (parent : ScopeOccurrenceId)
    (locals : List (String × Value)) (owner : Option OccurrenceId) : TableGrows s (s.enterScope element parent locals owner frame).1 :=
  .insert_insert (first := .scope { parent, element }) (second := .position) fresh (by simp [enterScope_eq])

/-- Entering a scope occurrence below one that stands, owned, if at all, by a begun occurrence running there, keeps a
state well-formed. -/
theorem enterScope_wellFormed {frame : Bool} {s : State} (formed : WellFormed program s) (element : ElementId) {parent : ScopeOccurrenceId}
    (stands : parent ∈ scopeIds s) (locals : List (String × Value)) {owner : Option OccurrenceId}
    (ownerBegun : ∀ id, owner = some id → ∃ occurrence ∈ s.occurrences, occurrence.id = id ∧ occurrence.begun = true ∧
      occurrence.scope = parent) :
    WellFormed program (s.enterScope element parent locals owner frame).1 := by
  have ⟨grows, entered⟩ := ScopeGrows.enter (element := element) (t := (s.enterScope element parent locals owner frame).1)
    stands formed.issuer.next (keys_insert (by rw [enterScope_eq]) rfl) (by simp [enterScope_eq])
    (enterScope_table formed.issuer element parent locals owner)
    (by rw [enterScope_eq]; exact getElem?_insert_insert_first _ _ _ _ _)
  have table := enterScope_table (frame := frame) formed.issuer element parent locals owner
  have busy := enterScope_busy (frame := frame) formed.busy formed.distinct.scopesKeyed element parent locals owner
  have busyCompact := enterScope_busyCompact (frame := frame) formed.busyCompact element parent locals owner
  have reach := enterScope_reach (frame := frame) formed.reach formed.distinct.scopesKeyed element parent locals owner
  have owners := enterScope_owners (frame := frame) formed.owners element parent locals owner
  have called := enterScope_called (frame := frame) formed.called formed.distinct.scopesKeyed element parent locals owner
  rw [enterScope_eq] at grows entered table busy busyCompact reach owners called ⊢
  exact Enters.wellFormed (entry := { id := parent.child element (.fresh s.issuing s.issueNext), element := some element, position := .fresh s.issuing (s.issueNext + 1), occurrence := owner, frame }) formed {
      unissued := entered_unissued parent element formed.issuer.next, freshId := by simp, scopeGrows := grows, entered, table,
      issuer := fun fresh => fresh.issue_issue rfl rfl rfl rfl, occurrenceOrdinals := rfl, scopeMap := rfl,
      positionTabled := fun _ _ fresh => by obtain ⟨rfl, rfl⟩ := Issue.fresh.inj fresh; simp,
      slotsFrom := fun _ _ held => entered_slots held,
      variables := rfl, occurrenceMap := rfl, itemMap := ⟨rfl, rfl⟩, tokens := rfl, signals := rfl, activations := rfl, journal := rfl, transitions := rfl, started := rfl, ended := rfl, status := rfl, failure := rfl,
      instanceId := rfl, slots := .same rfl, instanceSlots := fun _ _ => rfl,
      instanceKeys := fun _ _ found => .inl found } busy busyCompact ⟨formed.indexes.tokensIn, (by first | exact countUnmark_noZero formed.indexes.calledIn _ | exact countMark_noZero (countUnmark_noZero formed.indexes.calledIn _) _), formed.indexes.offerRounds⟩ reach formed.tokensIn owners formed.holders formed.registryCompact
      formed.retainedIn formed.resumes
    called formed.triggers stands (ScopeOccurrenceId.parent?_child _ _ _) ownerBegun fun _ none => nomatch none

/-- A well-formed state has an issue history: its root's key was issued. -/
theorem WellFormed.historic {s : State} (formed : WellFormed program s) : Historic s := by
  obtain ⟨entry, member, _⟩ := List.mem_map.mp formed.rooted.1
  exact (formed.issued.scopes entry member).historic

/-- Entering below a scope occurrence that stands takes a key no history of the state held, and every history grows
into one that holds it. -/
theorem enterScope_fresh {frame : Bool} {s : State} (historic : Historic s) (fresh : IssuerFresh s) (element : ElementId)
    {parent : ScopeOccurrenceId} (stands : parent ∈ scopeIds s) (locals : List (String × Value))
    (owner : Option OccurrenceId) :
    ScopeFresh s (s.enterScope element parent locals owner frame).1 (s.enterScope element parent locals owner frame).2 := by
  have ⟨grows, entered⟩ := ScopeGrows.enter (element := element) (t := (s.enterScope element parent locals owner frame).1)
    stands fresh.next (keys_insert (by rw [enterScope_eq]) rfl) (by simp [enterScope_eq])
    (enterScope_table fresh element parent locals owner) (by rw [enterScope_eq]; exact getElem?_insert_insert_first _ _ _ _ _)
  rw [enterScope_eq] at grows entered ⊢
  exact ⟨entered_unissued parent element fresh.next, entered historic, grows⟩

/-- No scope occurrence holds the key of the running unit's next issue: its key was issued, and the table holds no
such issue (DC12). -/
theorem scopes_fresh {s : State} (formed : WellFormed program s) {parent : ScopeOccurrenceId} {element : ElementId} :
    ∀ entry ∈ s.scopes, entry.id ≠ parent.child element (.fresh s.issuing s.issueNext) :=
  fun entry inside same =>
    entered_unissued parent element formed.issuer.next (same ▸ formed.issued.scopes entry inside)

/-- **Multiplicity of an entered scope occurrence** (K0.14): entering one under the running unit's next issue adds one
scope occurrence and one variable set: no scope occurrence holds that key (`scopes_fresh`), so no variable set does
(`Owned.variableScopes`). -/
theorem enterScope_size {frame : Bool} {s : State} (formed : WellFormed program s) (element : ElementId) (parent : ScopeOccurrenceId)
    (locals : List (String × Value)) (occurrence : Option OccurrenceId) :
    (s.enterScope element parent locals occurrence frame).1.scopeMap.size = s.scopeMap.size + 1 ∧
      (s.enterScope element parent locals occurrence frame).1.variables.size = s.variables.size + 1 := by
  have fresh := scopes_fresh formed (parent := parent) (element := element)
  have absent : s.scopeMap[parent.child element (.fresh s.issuing s.issueNext)]? = none := by
    cases found : s.scopeMap[parent.child element (.fresh s.issuing s.issueNext)]? with
    | none => rfl
    | some entry => exact absurd (formed.distinct.scopesKeyed _ entry found) (fresh entry (mem_scopeList.mpr ⟨_, found⟩))
  have unset : s.variables[parent.child element (.fresh s.issuing s.issueNext)]? = none := by
    cases found : s.variables[parent.child element (.fresh s.issuing s.issueNext)]? with
    | none => rfl
    | some _ =>
      obtain ⟨entry, inside, named⟩ := List.mem_map.mp
        (formed.owned.variableScopes _ (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)))
      exact absurd named (fresh entry inside)
  rw [enterScope_eq]
  exact ⟨Keyed.size_insert_fresh absent, Keyed.size_insert_fresh unset⟩

/-- A Call entering its called root below its own scope occurrence, which stands, takes a key no history of the state
held, and every history grows into one that holds it. -/
theorem enterCalled_fresh {s : State} (formed : WellFormed program s) (called : Program) {call : Occurrence}
    (stands : call.scope ∈ scopeIds s) (variables : List (String × Value)) (definition : DefinitionRef) (businessKey : Option String) :
    ScopeFresh s (s.enterCalled called call variables definition businessKey).1 (s.enterCalled called call variables definition businessKey).2 := by
  have ⟨grows, entered⟩ := ScopeGrows.enter (element := call.element)
    (t := (s.enterCalled called call variables definition businessKey).1) stands formed.issuer.next
    (keys_insert (by rw [enterCalled_eq _ _ _ _ _]) rfl)
    (by simp [enterCalled_eq _ _ _ _ _])
    (.insert_insert (first := .scope { parent := call.scope, element := call.element }) (second := .position) formed.issuer
      (by simp [enterCalled_eq _ _ _ _ _]))
    (by rw [enterCalled_eq _ _ _ _ _]; exact getElem?_insert_insert_first _ _ _ _ _)
  rw [enterCalled_eq _ _ _ _ _] at grows entered ⊢
  exact ⟨entered_unissued call.scope call.element formed.issuer.next, entered formed.historic, grows⟩

/-- A Call entering its called root below its own scope occurrence, which stands, issues no fewer occurrence keys. -/
theorem enterCalled_occurrenceGrows {s : State} (formed : WellFormed program s) (called : Program) {call : Occurrence}
    (stands : call.scope ∈ scopeIds s) (variables : List (String × Value)) (definition : DefinitionRef) (businessKey : Option String) :
    OccurrenceGrows s (s.enterCalled called call variables definition businessKey).1 := by
  obtain ⟨unissued, _, grows⟩ := enterCalled_fresh formed called stands variables definition businessKey
  refine .enter grows (fun x standing => ?_) (by rw [enterCalled_eq _ _ _ _ _])
    (.insert_insert (first := .scope { parent := call.scope, element := call.element }) (second := .position) formed.issuer
      (by rw [enterCalled_eq _ _ _ _ _]))
  rw [enterCalled_eq _ _ _ _ _] at standing unissued
  rcases keys_insert (s := s) (k := call.scope.child call.element (.fresh s.issuing s.issueNext)) rfl rfl x standing with old | new
  · exact .inl old
  · exact .inr (new ▸ unissued)

/-- A pending activation a counted key carries is in the issue table as an activation of the key's instance. -/
theorem Counted.tabled {s : State} {k : OccurrenceKey} (counted : Counted s k) :
    k.activation.isFresh = true → ∃ slot : ActivationSlot, s.issued[k.activation]? = some (.activation slot) ∧
      slot.processInstance = k.processInstanceId := by
  unfold Counted at counted
  split at counted
  · rename_i activation; simp [activation]
  · rename_i activation; intro _; rw [activation]; exact ⟨_, counted, rfl⟩

/-- A begun Call entering its called root below its own scope occurrence keeps a state well-formed: the root's recorded
instance names no occurrence, item or queued begin, since all were issued before it. -/
theorem enterCalled_wellFormed {s : State} (formed : WellFormed program s) (called : Program) {call : Occurrence}
    (member : call ∈ s.occurrences) (begun : call.begun = true) (variables : List (String × Value))
    (definition : DefinitionRef) (businessKey : Option String) : WellFormed program (s.enterCalled called call variables definition businessKey).1 := by
  have stands := formed.owned.occurrenceScopes call member
  have ⟨grows, entered⟩ := ScopeGrows.enter (element := call.element)
    (t := (s.enterCalled called call variables definition businessKey).1) stands formed.issuer.next
    (keys_insert (by rw [enterCalled_eq _ _ _ _ _]) rfl)
    (by simp [enterCalled_eq _ _ _ _ _])
    (.insert_insert (first := .scope { parent := call.scope, element := call.element }) (second := .position) formed.issuer
      (by simp [enterCalled_eq _ _ _ _ _]))
    (by rw [enterCalled_eq _ _ _ _ _]; exact getElem?_insert_insert_first _ _ _ _ _)
  have busy := enterCalled_busy formed.busy formed.distinct.scopesKeyed called call variables definition businessKey
  have busyCompact := enterCalled_busyCompact formed.busyCompact called call variables definition businessKey
  have reach := enterCalled_reach formed.reach formed.distinct.scopesKeyed called call variables definition businessKey
  have owners := enterCalled_owners formed.owners called call variables definition businessKey
  have indexed := enterCalled_called formed.called formed.distinct.scopesKeyed called call variables definition businessKey
  rw [enterCalled_eq _ _ _ _ _] at grows entered busy busyCompact reach owners indexed ⊢
  exact Enters.wellFormed (entry := { id := call.scope.child call.element (.fresh s.issuing s.issueNext), element := some call.element, position := .fresh s.issuing (s.issueNext + 1), occurrence := some call.id, calledInstance := some ((s.instanceOf call.scope).calledBy (called.publicId call.element) call.activation) }) formed {
      unissued := entered_unissued call.scope call.element formed.issuer.next, freshId := by simp, scopeGrows := grows,
      entered,
      table := .insert_insert formed.issuer rfl, issuer := fun fresh => fresh.issue_issue rfl rfl rfl rfl,
      positionTabled := fun _ _ fresh => by obtain ⟨rfl, rfl⟩ := Issue.fresh.inj fresh; simp,
      slotsFrom := fun _ _ held => entered_slots held, occurrenceOrdinals := rfl,
      scopeMap := rfl,
      variables := rfl, occurrenceMap := rfl, itemMap := ⟨rfl, rfl⟩, tokens := rfl, signals := rfl, activations := rfl, journal := rfl, transitions := rfl, started := rfl, ended := rfl, status := rfl, failure := rfl,
      instanceId := rfl, slots := ⟨fun _ inside => inside, fun _ inside => inside, fun _ inside => inside, fun indexed => indexed,
        fun _ _ found => found⟩,
      instanceSlots := fun x standing => by
        obtain ⟨found, inside, rfl⟩ := List.mem_map.mp standing
        simp only [Std.ExtTreeMap.getElem?_insert]
        have apart : call.scope.child call.element (.fresh s.issuing s.issueNext) ≠ found.id := fun same =>
          scopes_fresh formed found inside same.symm
        simp [apart],
      instanceKeys := fun k v found => by
        simp only [Std.ExtTreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq] at found
        split at found
        · rename_i same
          exact .inr same.symm
        · exact .inl found } busy busyCompact ⟨formed.indexes.tokensIn, (by first | exact countUnmark_noZero formed.indexes.calledIn _ | exact countMark_noZero (countUnmark_noZero formed.indexes.calledIn _) _), formed.indexes.offerRounds⟩ reach formed.tokensIn owners formed.holders formed.registryCompact
      formed.retainedIn formed.resumes indexed formed.triggers stands
    (ScopeOccurrenceId.parent?_child _ _ _) (fun id named => ⟨call, member, Option.some.inj named, begun, rfl⟩)
    fun name same => by
      obtain rfl := Option.some.inj same
      exact (calledBy_tabled (instanceOf_tabled formed.issued call.scope)
        (formed.occurrencesCounted call member).tabled).grow (.insert_insert formed.issuer rfl)

/-- A begun Call that enters its Activity's locals and then its called root, both below its own scope occurrence for its
own element, gives them distinct keys: the two draw on the one counter of that parent and element, so the root's key
was never issued while the locals' stands. The state stays well-formed, its standing keys apart (`Unique.scopes`). -/
theorem localsCalled_apart {s : State} (formed : WellFormed program s) (called : Program) {call : Occurrence}
    (member : call ∈ s.occurrences) (begun : call.begun = true) (locals variables : List (String × Value))
    (definition : DefinitionRef) (businessKey : Option String) :
    ((s.enterScope call.element call.scope locals (some call.id)).1.enterCalled called call variables definition businessKey).2 ≠
        (s.enterScope call.element call.scope locals (some call.id)).2 ∧
      WellFormed program
        ((s.enterScope call.element call.scope locals (some call.id)).1.enterCalled called call variables definition businessKey).1 := by
  have first := enterScope_wellFormed (frame := false) formed call.element (formed.owned.occurrenceScopes call member) locals
    (owner := some call.id) fun id named => ⟨call, member, Option.some.inj named, begun, rfl⟩
  have kept : call ∈ (s.enterScope call.element call.scope locals (some call.id)).1.occurrences := by
    rw [enterScope_eq]; exact member
  refine ⟨fun same => ?_, enterCalled_wellFormed first called kept begun variables definition businessKey⟩
  apply (enterCalled_fresh first called (first.owned.occurrenceScopes call kept) variables definition businessKey).1
  rw [same]
  exact first.historic.issued_key (by rw [enterScope_eq]; exact keys_insert_self rfl rfl)

/-- Entering a scope occurrence below one that stands issues no fewer occurrence keys: the scope occurrence key it takes
was never issued, and the occurrence counters stay. -/
theorem enterScope_occurrenceGrows {frame : Bool} {s : State} (historic : Historic s) (fresh : IssuerFresh s) (element : ElementId)
    {parent : ScopeOccurrenceId} (stands : parent ∈ scopeIds s) (locals : List (String × Value))
    (owner : Option OccurrenceId) : OccurrenceGrows s (s.enterScope element parent locals owner frame).1 := by
  obtain ⟨unissued, _, grows⟩ := enterScope_fresh (frame := frame) historic fresh element stands locals owner
  refine .enter grows (fun x standing => ?_) (by rw [enterScope_eq])
    (.insert_insert (first := .scope { parent, element }) (second := .position) fresh (by rw [enterScope_eq]))
  rw [enterScope_eq] at standing unissued
  rcases keys_insert (s := s) (k := parent.child element (.fresh s.issuing s.issueNext)) rfl rfl x standing with old | new
  · exact .inl old
  · exact .inr (new ▸ unissued)

/-! ## Bare begins -/

/-- What has settled stays settled through a change that issues nothing back, keeps the occurrences and queues only
begins naming no reservation. -/
theorem Settled.bare {s t : State} {id : OccurrenceId} (settled : Settled s id) (issued : OccurrenceGrows s t)
    (occurrences : t.occurrences = s.occurrences)
    (queued : ∀ request, Queued t request → Queued s request ∨ names request = []) : Settled t id := by
  obtain ⟨below, begun, unnamed⟩ := settled
  refine ⟨issued _ below, occurrences ▸ begun, fun request named inside => ?_⟩
  rcases queued request named with old | bare
  · exact unnamed request old inside
  · rw [bare] at inside
    simp at inside

/-- A bare begin, queued, keeps what has settled. -/
theorem Settled.begin {s : State} {id : OccurrenceId} (settled : Settled s id) {request : BeginRequest}
    (bare : names request = []) : Settled (s.signal (.begin request)) id := by
  rw [signal_eq]
  refine settled.bare (.refl _) rfl fun other named => ?_
  rcases named with signal | token
  · rcases List.mem_append.mp (allSignals_append s _ ▸ signal) with old | new
    · exact .inl (.inl old)
    · rw [Signal.begin.inj (List.mem_singleton.mp new)]
      exact .inr bare
  · exact .inl (.inr token)

/-- Bare begins, deferred, keep what has settled. -/
theorem Settled.defer {s : State} {id : OccurrenceId} (settled : Settled s id) {requests : List BeginRequest}
    (bare : ∀ request ∈ requests, names request = []) : Settled (s.deferBegins requests) id := by
  rw [deferBegins_eq]
  refine settled.bare (.refl _) rfl fun other named => ?_
  rcases named with signal | token
  · exact .inl (.inl signal)
  · rcases List.mem_append.mp (allQueuedTokens_append s _ ▸ token) with old | new
    · exact .inl (.inr old)
    · exact .inr (bare other (by simpa using new))

/-- Entering a scope occurrence below one that stands keeps what has settled: it issues no occurrence key, takes a scope
occurrence key never issued, and queues nothing. -/
theorem Settled.enter {s : State} {id : OccurrenceId} (settled : Settled s id) (historic : Historic s)
    (fresh : IssuerFresh s) (element : ElementId) {parent : ScopeOccurrenceId} (stands : parent ∈ scopeIds s)
    (locals : List (String × Value)) (owner : Option OccurrenceId) : Settled (s.enterScope element parent locals owner).1 id := by
  have issued := enterScope_occurrenceGrows (frame := false) historic fresh element stands locals owner
  rw [enterScope_eq] at issued ⊢
  exact settled.transport issued (fun _ member _ => .inl member) fun _ queued => queued

/-- The slots stay settled through such a change that keeps them and the scope occurrences and queues no
compensation. -/
theorem SlotsSettled.bare {s t : State} (settled : SlotsSettled s) (slots : t.slots = s.slots)
    (scopes : t.scopes = s.scopes) (ordinals : t.scopeOrdinals = s.scopeOrdinals) (table : TableGrows s t)
    (issued : OccurrenceGrows s t)
    (occurrences : t.occurrences = s.occurrences)
    (queued : ∀ request, Queued t request → Queued s request ∨ names request = [])
    (compensations : ∀ scope activity trigger leave resume,
      Signal.compensate scope activity trigger leave resume ∈ allSignals t →
        Signal.compensate scope activity trigger leave resume ∈ allSignals s)
    (raises : ∀ raised origin, Signal.raise raised origin ∈ allSignals t → Signal.raise raised origin ∈ allSignals s) :
    SlotsSettled t where
  parked waiting member := (settled.parked waiting (slots ▸ member)).bare issued occurrences queued
  bodies run member := (settled.bodies run (slots ▸ member)).bare issued occurrences queued
  resumed run member occurrence leave resume :=
    (settled.resumed run (slots ▸ member) occurrence leave resume).bare issued occurrences queued
  queued scope activity trigger leave occurrence resume member :=
    (settled.queued scope activity trigger leave occurrence resume
      (compensations scope activity trigger leave _ member)).bare issued occurrences queued
  placed run member := (settled.placed run (slots ▸ member)).transport
    (.of_same (congrArg (List.map ScopeOccurrence.id) scopes) ordinals table) fun _ inside => .inl (scopes ▸ inside)
  coherent run member := settled.coherent run (slots ▸ member)
  runsPlaced run member := (settled.runsPlaced run (slots ▸ member)).transport
    (.of_same (congrArg (List.map ScopeOccurrence.id) scopes) ordinals table) fun _ inside => .inl (scopes ▸ inside)
  raised raised origin host member named :=
    (settled.raised raised origin host (raises raised origin member) named).bare issued occurrences queued
  apart body member := (settled.apart body (slots ▸ member)).shrink (fun _ member => slots ▸ member)
    (fun _ _ _ _ stands => by rw [scopeIds, scopes] at stands; exact stands) fun _ => id

/-- Queuing a bare begin in a scope occurrence that stands keeps the claims single. That the begin is no completion,
`Kernel.Proofs.Step` tells. -/
theorem signal_claimed_begin {s : State} {request : BeginRequest} (formed : WellFormed program s) (bare : names request = [])
    (stands : request.scope ∈ scopeIds s)
    (notComplete : ∀ id leave writes rule, Signal.begin request ≠ .complete id leave writes rule) :
    ReservationsClaimed (s.signal (.begin request)) := by
  rw [signal_eq]
  have queued : ∀ other, Queued { s with batchSignals := s.batchSignals ++ [.begin request] } other →
      Queued s other ∨ other = request := fun other named => by
    rcases named with signal | token
    · rcases List.mem_append.mp (allSignals_append s _ ▸ signal) with old | new
      · exact .inl (.inl old)
      · exact .inr (Signal.begin.inj (List.mem_singleton.mp new))
    · exact .inl (.inr token)
  have named : ∀ other, Queued { s with batchSignals := s.batchSignals ++ [.begin request] } other → ∀ id ∈ names other,
      Queued s other := fun other queuedOther id inside => (queued other queuedOther).resolve_right fun same => by
    rw [same, bare] at inside
    simp at inside
  refine ⟨(fun item member attached reserved other inside same => formed.claimed.attached item
      (items_same member rfl) attached reserved other (items_same inside rfl) same), fun other queuedOther => ?_, fun first second pair id inside => ?_,
    formed.claimed.tokensApart, fun first second signal token id inside => ?_,
    fun other id leave writes rule queuedOther inside completed => ?_, fun other queuedOther => ?_,
    fun other queuedOther id inside => ?_⟩
  · rcases queued other queuedOther with old | rfl
    · exact (formed.claimed.named other old).imp id fun beginnable id inside =>
        ⟨(beginnable id inside).1.congr (.refl _) rfl (Laws.State.items_congr rfl) rfl fun _ => by apply instanceOf_congr <;> rfl,
          (beginnable id inside).2⟩
    · rw [bare]
      exact ⟨List.nodup_nil, fun _ inside => by simp at inside⟩
  · by_cases same : second = request
    · rw [same, bare]
      exact List.not_mem_nil
    · exact formed.claimed.signalsApart first second (pair_of_append (allSignals_append s _ ▸ pair) fun equal => same (Signal.begin.inj equal))
        id inside
  · rcases List.mem_append.mp (allSignals_append s _ ▸ signal) with old | new
    · exact formed.claimed.queuesApart first second old token id inside
    · rw [Signal.begin.inj (List.mem_singleton.mp new), bare] at inside
      simp at inside
  · rcases List.mem_append.mp (allSignals_append s _ ▸ completed) with old | new
    · exact formed.claimed.uncompleted other id leave writes rule (named other queuedOther id inside) inside old
    · exact notComplete id leave writes rule (List.mem_singleton.mp new).symm
  · rcases queued other queuedOther with old | rfl
    · exact formed.claimed.scopesIssued other old
    · obtain ⟨entry, member, named⟩ := List.mem_map.mp stands
      exact named ▸ formed.issued.scopes entry member
  · rcases queued other queuedOther with old | rfl
    · exact formed.claimed.innerPlaced other old id inside
    · have named : id ∈ names other := List.mem_append_right _ inside
      simp [bare] at named

/-- Queuing a bare begin keeps the slots settled: it claims nothing. That the begin is no compensation,
`Kernel.Proofs.Step` tells. -/
theorem signal_settled_begin {s : State} {request : BeginRequest} (formed : WellFormed program s) (bare : names request = [])
    (notCompensate : ∀ scope activity trigger leave resume,
      Signal.begin request ≠ .compensate scope activity trigger leave resume)
    (notRaise : ∀ raised origin, Signal.begin request ≠ .raise raised origin) :
    SlotsSettled (s.signal (.begin request)) := by
  rw [signal_eq]
  refine formed.settled.bare rfl rfl rfl (.refl _) (.refl _) rfl (fun other named => ?_)
    (fun scope activity trigger leave resume member => ?_) fun raised origin member => ?_
  · rcases named with signal | token
    · rcases List.mem_append.mp (allSignals_append s _ ▸ signal) with old | new
      · exact .inl (.inl old)
      · rw [Signal.begin.inj (List.mem_singleton.mp new)]
        exact .inr bare
    · exact .inl (.inr token)
  · rcases List.mem_append.mp (allSignals_append s _ ▸ member) with old | new
    · exact old
    · exact absurd (List.mem_singleton.mp new).symm (notCompensate scope activity trigger leave resume)
  · rcases List.mem_append.mp (allSignals_append s _ ▸ member) with old | new
    · exact old
    · exact absurd (List.mem_singleton.mp new).symm (notRaise raised origin)

/-- `State.deferBegins` queues its begin tokens, last request first, after the queued ones. -/
theorem allQueuedTokens_deferBegins (s : State) (requests : List BeginRequest) :
    allQueuedTokens (s.deferBegins requests) = allQueuedTokens s ++ (requests.map Token.begin).reverse := by
  rw [deferBegins_eq]; exact allQueuedTokens_append s _

/-- Deferring bare begins, each in a scope occurrence that stands and continuing as issued, keeps a state well-formed. -/
theorem deferBegins_wellFormed {s : State} (formed : WellFormed program s) {requests : List BeginRequest}
    (bare : ∀ request ∈ requests, names request = [] ∧ request.scope ∈ scopeIds s)
    (continued : ∀ request ∈ requests, ContinuationIssued s request.continuation) :
    WellFormed program (s.deferBegins requests) := by
  have fresh : ∀ request, Token.begin request ∈ (requests.map Token.begin).reverse → request ∈ requests :=
    fun request member => by simpa using member
  have housed : ∀ token ∈ (requests.map Token.begin).reverse, token.busyScope ∈ scopeIds s := fun token member => by
    obtain ⟨request, inside, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp member)
    rw [busyScope_begin]
    exact (bare request inside).2
  have tokens := allQueuedTokens_deferBegins s requests
  have queued : ∀ request, Queued (s.deferBegins requests) request → Queued s request ∨ request ∈ requests :=
      fun request named => by
    rcases named with signal | token
    · exact .inl (.inl (by rw [deferBegins_eq] at signal; exact signal))
    · rcases List.mem_append.mp (tokens ▸ token) with old | new
      · exact .inl (.inr old)
      · exact .inr (fresh request new)
  have nameless : ∀ request ∈ requests, ∀ id, id ∉ names request := fun request inside id named => by
    rw [(bare request inside).1] at named
    simp at named
  have keys : key (s.deferBegins requests) = key s := funext fun _ =>
    key_congr (instanceOf_congr (s := s) (t := s.deferBegins requests) (by rw [deferBegins_eq]) (by rw [deferBegins_eq]) _)
  have busy := deferBegins_busy formed.busy requests
  have busyCompact := deferBegins_busyCompact formed.busyCompact requests
  have reach := deferBegins_reach formed.reach requests
  rw [deferBegins_eq] at tokens queued keys busy busyCompact reach ⊢
  generalize (requests.map Token.begin).reverse = added at fresh housed tokens queued keys busy busyCompact reach ⊢
  refine {
  claimed := ?claimed
  issued := ⟨formed.issued.occurrences, (fun item member => formed.issued.items item (items_same member rfl)), formed.issued.scopes,
    formed.issued.positions, formed.issued.occurrencePositions,
    formed.issued.namesKept (fun _ member => member) (.of_eq rfl), formed.issued.slotsKept rfl⟩
  distinct := ⟨formed.distinct.occurrencesKeyed, formed.distinct.items, formed.distinct.scopesKeyed, keys ▸ formed.distinct.keys⟩
  startedOnce := formed.startedOnce
  activations := formed.activations.congr rfl
  reservations := by unfold ReservationsUnstarted; rw [keys]; exact formed.reservations
  owned := ⟨formed.owned.occurrenceScopes, (fun item member => formed.owned.itemScopes item (items_same member rfl)), (fun item member => formed.owned.itemOccurrences item (items_same member rfl)),
    (fun item member => formed.owned.attachments item (items_same member rfl)), formed.owned.scopeOwners, formed.owned.variableScopes, fun token member =>
      (List.mem_append.mp (tokens ▸ member)).elim (formed.owned.tokenScopes token) (housed token),
    formed.owned.occurrenceKeys, formed.owned.occurrenceElements, formed.owned.parkedScopes⟩
  rooted := ⟨formed.rooted.1, formed.rooted.2.1, fun scope member =>
    Within.congr (s := s) (by rfl) (formed.rooted.2.2 scope member)⟩
  failure := formed.failure
  queue := ⟨formed.queue.ends, formed.queue.completes, formed.queue.compensates,
    fun raised origin queued => (formed.queue.cancels raised origin queued).keep (.of_same rfl rfl (.refl _)) (fun _ => id) fun _ _ stands => ⟨stands, by apply instanceOf_congr <;> rfl⟩,
    fun id fired queued => (formed.queue.fires id fired queued).imp_left fun sound =>
      sound.keep (fun _ _ held => held) fun _ member _ => .inl (items_same member rfl)⟩
  counted := formed.counted
  occurrencesCounted := by unfold OccurrencesCounted; rw [keys]; exact formed.occurrencesCounted
  ownedBelow := formed.ownedBelow
  settled := formed.settled.bare rfl rfl rfl (.refl _) (.refl _) rfl (fun request named =>
    (queued request named).imp id fun new => (bare request new).1) (fun _ _ _ _ _ member => member)
    fun _ _ member => member
  attachedReserved := (fun item member => formed.attachedReserved item (items_same member rfl))
  typed := (fun item member started => (formed.typed item (items_same member rfl) started).imp id fun rest =>
      ⟨fun other inside => rest.1 other (items_same inside rfl), rest.2⟩)
  worked := (fun item member => formed.worked item (items_same member rfl))
  roles := formed.roles, bodyRoles := formed.bodyRoles
  itemRoles := (fun item member => formed.itemRoles item (items_same member rfl))
  sited := formed.sited.shrink (fun _ member => items_same member rfl) fun _ member => member
  innerStarted := fun request named => by
    rcases queued request named with old | new
    · exact formed.innerStarted request old
    · exact fun id inside => absurd (List.mem_append_right _ inside) (nameless request new id)
  stagedItems := formed.stagedItems.shrink (fun _ member => member) fun _ member => items_same member rfl
  startsPlaced := formed.startsPlaced.congr rfl rfl fun _ member => items_same member rfl, instancesStand := formed.instancesStand.congr rfl rfl
  exits := formed.exits.same rfl rfl rfl, resumesEvent := formed.resumesEvent.same rfl rfl
  raises := formed.raises.same rfl rfl rfl rfl rfl rfl
  issuer := formed.issuer.same rfl rfl rfl rfl
  busy := busy, busyCompact := busyCompact, indexes := ⟨formed.indexes.tokensIn, formed.indexes.calledIn, formed.indexes.offerRounds⟩, tokensIn := formed.tokensIn
  owners := formed.owners, attached := formed.attached
  elements := formed.elements
  holders := formed.holders, registryCompact := formed.registryCompact, retainedIn := formed.retainedIn, resumes := formed.resumes
  reach := reach
  called := formed.called
  refs := by unfold RefsIndexed; rw [keys]; exact formed.refs
  triggers := formed.triggers
  parkedTargets := formed.parkedTargets, parkedArrived := formed.parkedArrived, parkedIndexed := formed.parkedIndexed
  rounds := formed.rounds
  queues := formed.queues
  covered := ?covered }
  case covered =>
    exact formed.covered.shrink (runs := fun run member => ⟨member, formed.covered.runsStanding run member⟩)
      (counts := fun _ => id)
      (fun _ member => member) (fun _ member => member) (fun _ member => items_same member rfl)
      (.refl _) (.of_same rfl rfl (.refl _)) (.of_same rfl rfl rfl (.refl _))
      (fun k v found => ⟨found, (formed.covered.held k v found).2.1⟩) (fun k v found => ⟨found, (formed.covered.bodies k v found).1⟩)
      (fun _ mark => mark) (fun request named => (queued request named).elim (formed.covered.begins request) fun new =>
        ⟨continued request new, fun reserved => by
          have unnamed := (bare request new).1
          simp only [names, List.append_eq_nil_iff, Option.toList_eq_nil_iff] at unnamed
          simp [unnamed.1] at reserved⟩) (.same _)
  case claimed =>
    exact ⟨(fun item member attached reserved other inside same => formed.claimed.attached item
        (items_same member rfl) attached reserved other (items_same inside rfl) same),
      fun request named => by
        rcases queued request named with old | new
        · exact (formed.claimed.named request old).imp id fun beginnable id inside =>
            ⟨(beginnable id inside).1.congr (.refl _) rfl (Laws.State.items_congr rfl) rfl fun _ => by apply instanceOf_congr <;> rfl,
              (beginnable id inside).2⟩
        · rw [(bare request new).1]
          exact ⟨List.nodup_nil, fun _ inside => by simp at inside⟩,
      formed.claimed.signalsApart,
      fun first second pair id inside => by
        by_cases late : second ∈ requests
        · exact nameless second late id
        · have early : first ∉ requests := fun named => nameless first named id inside
          exact formed.claimed.tokensApart first second (pair_of_append_absent (tokens ▸ pair) (fun member => early (fresh _ member))
            fun member => late (fresh _ member)) id inside,
      fun first second signal token id inside => by
        rcases List.mem_append.mp (tokens ▸ token) with old | new
        · exact formed.claimed.queuesApart first second signal old id inside
        · exact nameless second (fresh second new) id,
      fun request id leave writes rule named inside => by
        rcases queued request named with old | new
        · exact formed.claimed.uncompleted request id leave writes rule old inside
        · exact absurd inside (nameless request new id),
      fun request named => by
        rcases queued request named with old | new
        · exact formed.claimed.scopesIssued request old
        · obtain ⟨entry, member, same⟩ := List.mem_map.mp (bare request new).2
          exact same ▸ formed.issued.scopes entry member,
      fun request named id inside => by
        rcases queued request named with old | new
        · exact formed.claimed.innerPlaced request old id inside
        · exact absurd (List.mem_append_right _ inside) (nameless request new id)⟩

/-! ## A Compensation Event Sub-Process's job in the context it entered (R-07)

What `State.openHandlerJob` keeps, in place of the bare begin `Feature.Compensation.beginHandler` queues otherwise: its
anchor is a fresh reservation on the handler's job counter in the handler's context, continuing by its flows, and carries
one job at the `job` site, in the `handler` phase, whose context was entered for the handler (`JobPhase.Stands`), so the
job's run reads the run off its key. Stated over the opener's equation (`openHandlerJob_eq`). -/

/-- A Compensation Event Sub-Process's job (R-07) opened in a handler context that stands, under the handler's child key
of the run's scope occurrence, keeps a state well-formed: a subscription on the job counter of an element that is no
start Event, in the `handler` phase, which no flow names. -/
theorem openHandlerJob_wellFormed {s : State} (formed : WellFormed program s) (dueMs : Nat) (priority : Option Int) {element : ElementId}
    {context : ScopeOccurrenceId} (stands : context ∈ scopeIds s)
    (keyed : ∃ (run : ScopeOccurrenceId) (ordinal : Issue), context = run.child element ordinal) :
    WellFormed program (s.openHandlerJob dueMs priority element context).1 := by
  rw [openHandlerJob_eq]
  obtain ⟨run, ordinal, rfl⟩ := keyed
  exact openJob_wellFormed formed _ element stands (stands_handler.mpr ⟨rfl, rfl⟩) (by nofun)

/-- A Compensation Event Sub-Process's job (R-07) keeps what has settled: its anchor is fresh and unbegun, and it queues
nothing. -/
theorem openHandlerJob_settled {s : State} (formed : WellFormed program s) (dueMs : Nat) (priority : Option Int) (element : ElementId)
    {context : ScopeOccurrenceId} (stands : context ∈ scopeIds s) {id : OccurrenceId} (settled : Settled s id) :
    Settled (s.openHandlerJob dueMs priority element context).1 id := by
  rw [openHandlerJob_eq, openSubscription_eq, putItem_eq]
  have reserves := reserve_reserves s element context ItemSite.job.role
  have fresh : ¬ OccurrenceIssued s (s.reserve element context ItemSite.job.role).2.id :=
    reserves.fresh formed.issuer (by rw [reserves.placed]; exact stands)
  refine settled.transport ((reserves.occurrenceGrows formed.issuer).trans
      (.of_same rfl rfl rfl (TableGrows.insert_insert (reserves.issuer formed.issuer) rfl)))
    (fun occurrence present _ => ?_) fun request queued =>
      queued.shrink (fun _ member => reserves.signals ▸ member) (fun _ member => reserves.tokens ▸ member)
  rcases reserves.mem_occurrences present with old | new
  · exact .inl old
  · rw [new]; exact .inr fresh

/-- A Compensation Event Sub-Process's job (R-07) keeps the scope occurrences and the slots. -/
theorem openHandlerJob_shape (s : State) (dueMs : Nat) (priority : Option Int) (element : ElementId) (context : ScopeOccurrenceId) :
    (s.openHandlerJob dueMs priority element context).1.scopes = s.scopes ∧
      (s.openHandlerJob dueMs priority element context).1.slots = s.slots := by
  have reserves := reserve_reserves s element context ItemSite.job.role
  rw [openHandlerJob_eq, openSubscription_eq, putItem_eq]
  exact ⟨reserves.scopes, reserves.slots⟩

/-- A Compensation Event Sub-Process's job (R-07) under a fresh issuer issues no fewer occurrence and scope keys. -/
theorem openHandlerJob_grows {s : State} (fresh : IssuerFresh s) (dueMs : Nat) (priority : Option Int) (element : ElementId)
    (context : ScopeOccurrenceId) :
    OccurrenceGrows s (s.openHandlerJob dueMs priority element context).1 ∧ ScopeGrows s (s.openHandlerJob dueMs priority element context).1 := by
  have reserves := reserve_reserves s element context ItemSite.job.role
  rw [openHandlerJob_eq, openSubscription_eq, putItem_eq]
  exact ⟨OccurrenceGrows.of_same (by simp only [standingKeys, State.scopes]; rw [reserves.scopeMap])
    reserves.scopeOrdinals reserves.occurrenceOrdinals
    ((reserves.table fresh).trans (TableGrows.insert_insert (reserves.issuer fresh) rfl)),
    .of_same (congrArg (List.map (·.id)) reserves.scopes) reserves.scopeOrdinals
      ((reserves.table fresh).trans (TableGrows.insert_insert (reserves.issuer fresh) rfl))⟩

/-- What a Compensation Event Sub-Process's job (R-07) keeps, for a lane that holds no `WellFormed`: the scope
occurrences, the slots, the committed counters, the instance and the queued signals; under a fresh issuer, a fresh issuer
and a growing issue table; and every occurrence but its anchor, unbegun and numbered by an issue the table did not hold. -/
theorem openHandlerJob_kept (s : State) (dueMs : Nat) (priority : Option Int) (element : ElementId) (context : ScopeOccurrenceId) :
    (s.openHandlerJob dueMs priority element context).1.scopeMap = s.scopeMap ∧
      (s.openHandlerJob dueMs priority element context).1.activations = s.activations ∧
      (s.openHandlerJob dueMs priority element context).1.instanceId = s.instanceId ∧
      allSignals (s.openHandlerJob dueMs priority element context).1 = allSignals s ∧
      (IssuerFresh s → IssuerFresh (s.openHandlerJob dueMs priority element context).1 ∧
        TableGrows s (s.openHandlerJob dueMs priority element context).1) ∧
      ∀ o ∈ (s.openHandlerJob dueMs priority element context).1.occurrences, o ∈ s.occurrences ∨
        o.begun = false ∧ o.activation = .fresh s.issuing (s.issueNext + 1) := by
  have reserves := reserve_reserves s element context ItemSite.job.role
  have numbered := reserve_activation s element context ItemSite.job.role
  rw [openHandlerJob_eq, openSubscription_eq, putItem_eq]
  refine ⟨reserves.scopeMap, numbered.2, reserves.instanceId, ?_, fun fresh =>
    ⟨(reserves.issuer fresh).issue_issue rfl rfl rfl rfl,
      (reserves.table fresh).trans (TableGrows.insert_insert (reserves.issuer fresh) rfl)⟩, fun o inside => ?_⟩
  · exact reserves.signals
  · rcases reserves.mem_occurrences inside with old | rfl
    · exact .inl old
    · exact .inr ⟨reserves.unbegun, numbered.1⟩
