module

public import Kernel.Laws.State.Begins

/-! # Laws of the kernel state: reserving and starting where it stands

What `WellFormed` keeps through a reservation (`Reserves`) and the start of one where it stands (`StartsReserved`),
stated over the fields alone. `Kernel.Laws.State` shows `State.reserve` and `State.startReserved` make them; this
module reads no body. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

variable {program : Program}

open Kernel

/-- What `State.reserve` makes of `before`: an unbegun occurrence of `element` in `scope` that continues by its
flows, under a key never issued before and issued after, numbered as an element activation, above every count its counter had when the
counters are keyed, joins the occurrences. Nothing else changes. -/
structure Reserves (before after : State) (element : ElementId) (scope : ScopeOccurrenceId) (reserved : Occurrence)
    (counter : ActivationRole := .element) (continuation : Continuation := .flow) (released : Option FlowSource := none) :
    Prop where
  /-- The reservation is inserted under its own key unless one stands there; under a fresh key the list view gains it up
  to order (`Reserves.occurrences`). -/
  occurrenceMap : after.occurrenceMap = before.occurrenceMap.insertIfNew reserved.id reserved
  fresh : IssuerFresh before → reserved.scope ∈ standingKeys before → ¬ OccurrenceIssued before reserved.id
  issued : IssuerFresh before → ScopeIssued before reserved.scope → OccurrenceIssued after reserved.id
  occurrenceGrows : IssuerFresh before → OccurrenceGrows before after
  kind : reserved.element = element
  placed : reserved.scope = scope
  role : reserved.role = counter
  unbegun : reserved.begun = false
  activated : ActivationsKeyed before →
    Activated before after (before.instanceOf scope) element counter reserved.activation
  scopeMap : after.scopeMap = before.scopeMap
  scopeOrdinals : after.scopeOrdinals = before.scopeOrdinals
  occurrenceOrdinals : after.occurrenceOrdinals = before.occurrenceOrdinals
  instances : ∀ x, after.instanceOf x = before.instanceOf x
  instanceId : after.instanceId = before.instanceId
  itemMap : after.openItems = before.openItems ∧ after.itemOrdinals = before.itemOrdinals
  tokens : allQueuedTokens after = allQueuedTokens before
  signals : allSignals after = allSignals before
  queues : QueuesKept before after
  variables : after.variables = before.variables
  journal : after.journal = before.journal
  transitions : after.transitions = before.transitions
  offerRounds : after.offerRounds = before.offerRounds := by rfl
  outboxes : after.outboxes = before.outboxes := by rfl
  issuing : after.issuing = before.issuing
  nextOrder : after.nextOrder = before.nextOrder := by rfl
  draft : after.draft = before.draft
  writes : after.writes = before.writes := by rfl
  status : after.status = before.status
  failure : after.failure = before.failure
  slots : after.slots = before.slots
  busyCount : after.busyCount = before.busyCount
  idled : after.idled = before.idled
  continued : reserved.continuation = continuation
  releases : reserved.released = released
  /-- The reservation's key is a fresh issue, which the commit renames. -/
  freshKey : reserved.id.ordinal.isFresh = true
  /-- A reservation is keyed in the scope occurrence it is made in (DC26). -/
  keyed : reserved.id.scope = scope
  /-- A reservation is keyed under its own element. -/
  elementKeyed : reserved.id.element = element
  /-- The issue table only grows under a well-formed issuer, and a well-formed issuer stays one (DC12). -/
  table : IssuerFresh before → TableGrows before after
  /-- The one activation it issues names the reservation's process instance, which is tabled (KD5). -/
  slotsFrom : IssuerFresh before → IssuedBelow before → ∀ (issue : Issue) (slot : ActivationSlot), after.issued[issue]? = some (.activation slot) →
    before.issued[issue]? = some (.activation slot) ∨ NameTabled after slot.processInstance
  issuer : IssuerFresh before → IssuerFresh after
  queued : after.queuedTokens = before.queuedTokens := by rfl
  queuedSignals : after.queuedSignals = before.queuedSignals := by rfl
  batchSignals : after.batchSignals = before.batchSignals := by rfl
  index : after.tokensIn = before.tokensIn := by rfl
  ownersIndex : after.owners = before.owners := by rfl
  attachedIndex : after.attached = before.attached := by rfl
  elementsIndex : after.elements = before.elements := by rfl
  reachIndex : after.reachIn = before.reachIn := by rfl
  clock : after.logicalTimeMs = before.logicalTimeMs := by rfl
  /-- The reservation's record is reported, as every record writer's (`State.reachReported`). -/
  reporting : after.reporting = before.reachReported [] [reserved.id]
  calledIndex : after.calledIn = before.calledIn := by rfl
  /-- A fresh order position of the reservation is its identity's issue, which the issue table records (DC25). -/
  positioned : ∀ unit index, reserved.position = .fresh unit index →
    ∃ slot, after.issued[Issue.fresh unit index]? = some (.occurrence slot)

theorem Reserves.scopes {before after : State} {element : ElementId} {scope : ScopeOccurrenceId} {reserved : Occurrence} {counter : ActivationRole} {continuation : Continuation} {released : Option FlowSource} (reserves : Reserves before after element scope reserved counter continuation released) : after.scopes = before.scopes := by
  rw [scopes_eq, scopes_eq, reserves.scopeMap]

theorem Reserves.occurrencesKeyed {before after : State} {element : ElementId} {scope : ScopeOccurrenceId}
    {reserved : Occurrence} {counter : ActivationRole} {continuation : Continuation} {released : Option FlowSource} (reserves : Reserves before after element scope reserved counter continuation released)
    (keyed : OccurrencesKeyed before.occurrenceMap) : OccurrencesKeyed after.occurrenceMap := by
  rw [reserves.occurrenceMap]; exact Keyed.keyedOn_insertIfNew keyed rfl

/-- An occurrence after a reservation is an old one or the reservation. -/
theorem Reserves.mem_occurrences {before after : State} {element : ElementId} {scope : ScopeOccurrenceId}
    {reserved : Occurrence} {counter : ActivationRole} {continuation : Continuation} {released : Option FlowSource} (reserves : Reserves before after element scope reserved counter continuation released) {o : Occurrence}
    (member : o ∈ after.occurrences) : o ∈ before.occurrences ∨ o = reserved := by
  rw [occurrences_eq, reserves.occurrenceMap, occurrenceList_eq] at member
  rw [occurrences_eq, occurrenceList_eq]
  exact Keyed.mem_values_insertIfNew_sub member

/-- An old occurrence stays when a reservation is made. -/
theorem Reserves.mem_of {before after : State} {element : ElementId} {scope : ScopeOccurrenceId}
    {reserved : Occurrence} {counter : ActivationRole} {continuation : Continuation} {released : Option FlowSource} (reserves : Reserves before after element scope reserved counter continuation released) {o : Occurrence}
    (member : o ∈ before.occurrences) : o ∈ after.occurrences := by
  rw [occurrences_eq, occurrenceList_eq] at member
  rw [occurrences_eq, reserves.occurrenceMap, occurrenceList_eq]
  exact Keyed.mem_values_insertIfNew_of member

/-- Under a key no occurrence carries, a reservation is inserted. -/
theorem Reserves.inserted {before after : State} {element : ElementId} {scope : ScopeOccurrenceId}
    {reserved : Occurrence} {counter : ActivationRole} {continuation : Continuation} {released : Option FlowSource} (reserves : Reserves before after element scope reserved counter continuation released)
    (keyed : OccurrencesKeyed before.occurrenceMap) (fresh : ∀ o ∈ before.occurrences, o.id ≠ reserved.id) :
    after.occurrenceMap = before.occurrenceMap.insert reserved.id reserved := by
  rw [reserves.occurrenceMap]
  refine Keyed.insertIfNew_eq_insert ?_ reserved
  cases found : before.occurrenceMap[reserved.id]? with
  | none => rfl
  | some other =>
    exact absurd (keyed _ other found) (fresh other (mem_occurrenceList.mpr ⟨_, found⟩))

theorem Reserves.reserved_mem {before after : State} {element : ElementId} {scope : ScopeOccurrenceId}
    {reserved : Occurrence} {counter : ActivationRole} {continuation : Continuation} {released : Option FlowSource} (reserves : Reserves before after element scope reserved counter continuation released)
    (keyed : OccurrencesKeyed before.occurrenceMap) (fresh : ∀ o ∈ before.occurrences, o.id ≠ reserved.id) :
    reserved ∈ after.occurrences := by
  rw [occurrences_eq, reserves.inserted keyed fresh]; exact mem_occurrenceList_insert_self

/-- A reservation in a state with no occurrence stands. -/
theorem Reserves.reserved_mem_of_empty {before after : State} {element : ElementId} {scope : ScopeOccurrenceId}
    {reserved : Occurrence} {counter : ActivationRole} {continuation : Continuation} {released : Option FlowSource} (reserves : Reserves before after element scope reserved counter continuation released) (empty : before.occurrenceMap = ∅) :
    reserved ∈ after.occurrences :=
  reserves.reserved_mem (by rw [empty]; exact occurrencesKeyed_empty) fun o inside => by
    rw [occurrences_eq, empty, occurrenceList_empty] at inside; cases inside

/-- A reservation under a key no occurrence carries adds it to the occurrences, up to order. -/
theorem Reserves.occurrences {before after : State} {element : ElementId} {scope : ScopeOccurrenceId}
    {reserved : Occurrence} {counter : ActivationRole} {continuation : Continuation} {released : Option FlowSource} (reserves : Reserves before after element scope reserved counter continuation released)
    (keyed : OccurrencesKeyed before.occurrenceMap) (fresh : ∀ o ∈ before.occurrences, o.id ≠ reserved.id) :
    after.occurrences.Perm (before.occurrences ++ [reserved]) := by
  rw [occurrences_eq, occurrences_eq, reserves.inserted keyed fresh, occurrenceList_eq, occurrenceList_eq]
  refine (Keyed.values_insert_perm keyed rfl).trans ?_
  rw [List.filter_eq_self.mpr fun o member => by
    simpa only [bne_iff_ne, ne_eq] using fresh o (by rw [occurrences_eq, occurrenceList_eq]; exact member)]

/-- **Multiplicity of a reservation** (K0.14): a reservation in a scope occurrence that stands adds one occurrence and
displaces none: its key was never issued (`Reserves.fresh`), and every standing occurrence's was. -/
theorem Reserves.size {before after : State} {element : ElementId} {scope : ScopeOccurrenceId} {reserved : Occurrence}
    (formed : WellFormed program before) {counter : ActivationRole} {continuation : Continuation} {released : Option FlowSource} (reserves : Reserves before after element scope reserved counter continuation released)
    (stands : scope ∈ scopeIds before) : after.occurrenceMap.size = before.occurrenceMap.size + 1 := by
  have fresh := reserves.fresh formed.issuer (reserves.placed ▸ stands)
  have counted := (reserves.occurrences formed.distinct.occurrencesKeyed fun occurrence member same =>
    fresh (same ▸ formed.issued.occurrences occurrence member)).length_eq
  rwa [List.length_append, List.length_singleton, occurrences_eq after, occurrences_eq before, occurrenceList_eq,
    occurrenceList_eq, Keyed.length_values, Keyed.length_values] at counted

/-- The item list stays: the item map does (`itemMap`). -/
theorem Reserves.items {before after : State} {element : ElementId} {scope : ScopeOccurrenceId} {reserved : Occurrence}
    {counter : ActivationRole} {continuation : Continuation} {released : Option FlowSource} (frame : Reserves before after element scope reserved counter continuation released) : itemList after.openItems = itemList before.openItems :=
  items_congr frame.itemMap.1

/-- A reservation in a scope occurrence that stands keeps a state well-formed, and nothing queued names it: it is
issued above every identity a queued begin names. -/
theorem Reserves.wellFormed {before after : State} {element : ElementId} {scope : ScopeOccurrenceId}
    {reserved : Occurrence} {counter : ActivationRole} {continuation : Continuation} {released : Option FlowSource} (formed : WellFormed program before)
    (reserves : Reserves before after element scope reserved counter continuation released)
    (continues : ContinuationIssued before continuation)
    (stands : scope ∈ scopeIds before) (busy : BusyCounted after) (busyCompact : BusyCompact after) (reach : ReachCounted after)
    (refs : KeysApart (key before) after.occurrenceMap → RefsBy (key before) after.refs after.occurrenceMap)
    (roled : ((program.element? element).bind (·.event?)).isSome = true → counter = .element ∨ counter = .job)
    (unbodied : counter ≠ .multiInstanceBody)
    (numbered : ∀ source, released = some source → ∀ unit index, source.activation = .fresh unit index →
      ∃ slot, before.issued[Issue.fresh unit index]? = some (.activation slot) := by
      intro _ named; cases named) :
    WellFormed program after ∧ ∀ request, Queued after request → reserved.id ∉ names request := by
  have keys : ∀ occurrence, key after occurrence = key before occurrence := fun _ => key_congr (reserves.instances _)
  have grows : ScopeGrows before after :=
    .of_same (congrArg (List.map ScopeOccurrence.id) reserves.scopes) reserves.scopeOrdinals (reserves.table formed.issuer)
  have occurrenceGrows := reserves.occurrenceGrows formed.issuer
  have standsReserved : reserved.scope ∈ standingKeys before := reserves.placed ▸ stands
  have fresh := reserves.fresh formed.issuer standsReserved
  have issuedReserved : OccurrenceIssued after reserved.id := reserves.issued formed.issuer <| by
    obtain ⟨standing, member, named⟩ := List.mem_map.mp standsReserved
    exact named ▸ formed.issued.scopes standing member
  have activated := reserves.activated formed.activations
  have keyed : key before reserved =
      { processInstanceId := before.instanceOf scope, element, activation := reserved.activation, role := counter } := by
    simp only [key, reserves.placed, reserves.kind, reserves.role]
  have queuedBefore : ∀ request, Queued after request → Queued before request := fun request queued => by
    simpa only [Queued, reserves.signals, reserves.tokens] using queued
  have members : ∀ occurrence ∈ after.occurrences, occurrence = reserved ∨ occurrence ∈ before.occurrences :=
    fun occurrence member => (reserves.mem_occurrences member).symm
  have above : ∀ occurrence ∈ before.occurrences, occurrence.id ≠ reserved.id := fun occurrence member same =>
    fresh (same ▸ formed.issued.occurrences occurrence member)
  have perm := reserves.occurrences formed.distinct.occurrencesKeyed above
  have startsAfter : starts after = starts before := by simp only [starts, reserves.transitions, reserves.draft]
  have keyFresh : ∀ k, Counted before k → k ≠ key before reserved := fun k counted => by
    rw [keyed]
    exact activated.fresh formed.issuer counted
  refine ⟨?_, fun request queued named => ?_⟩
  rotate_left
  · exact fresh ((formed.claimed.named request (queuedBefore request queued)).2 _ named).1.1
  have distinctAfter : Distinct after := by
    refine ⟨reserves.occurrencesKeyed formed.distinct.occurrencesKeyed, reserves.itemMap.1 ▸ formed.distinct.items,
      reserves.scopeMap ▸ formed.distinct.scopesKeyed, ?_⟩
    · rw [funext keys, (perm.map _).nodup_iff, List.map_append, List.nodup_append]
      refine ⟨formed.distinct.keys, by simp only [List.map_cons, List.map_nil, List.nodup_cons, List.not_mem_nil,
          not_false_eq_true, List.nodup_nil, and_self], ?_⟩
      intro k old other new
      obtain ⟨occurrence, inside, named⟩ := List.mem_map.mp old
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at new
      subst named new
      exact keyFresh _ (formed.occurrencesCounted occurrence inside)
  refine ⟨?issued, ?distinct, ?startedOnce, ?activations, ?reservations, ?owned, ?rooted,
    ?failure, ?queue, ?counted, ?occurrencesCounted, ?ownedBelow, ?claimed, ?settled, ?attachedReserved, ?typed,
    ?worked, ?roles, ?raises, ?bodyRoles, ?itemRoles, ?issuer, ?busy, ?busyCompact, ?indexes, ?tokensIn, ?owners, ?attached, ?elements, ?holders, ?registryCompact,
    ?retainedIn, ?resumes, ?reach, ?called, ?refs, ?triggers, ?parkedTargets, ?parkedArrived, ?parkedIndexed, ?rounds, ?queues, ?covered, ?sited, ?innerStarted, ?stagedItems, ?startsPlaced, ?instancesStand, ?exits, ?resumesEvent⟩
  case innerStarted =>
    exact fun request queued id named found member same => by
      rcases members found member with rfl | old
      · exact absurd (same ▸ ((formed.claimed.named request (queuedBefore request queued)).2 id
          (List.mem_append_right _ named : id ∈ names request)).1.1) fresh
      · exact formed.innerStarted request (queuedBefore request queued) id named found old same
  case startsPlaced =>
    exact formed.startsPlaced.congr reserves.scopeMap (by rw [reserves.slots]) fun _ member => reserves.items ▸ member
  case instancesStand => exact formed.instancesStand.congr reserves.scopeMap (by rw [reserves.slots])
  case exits => exact formed.exits.same reserves.scopes reserves.signals (by rw [reserves.slots]) grows
  case resumesEvent => exact formed.resumesEvent.same reserves.signals (by rw [reserves.slots])
  case queues => exact formed.queues.ofKept reserves.queues reserves.outboxes reserves.transitions
  case covered =>
    have table := reserves.table formed.issuer
    have standing : standingKeys after = standingKeys before := by rw [standingKeys, standingKeys, reserves.scopes]
    have itemsOld : ∀ item ∈ itemList after.openItems, item ∈ itemList before.openItems := fun _ inside =>
      reserves.items ▸ inside
    refine ⟨fun entry inside => formed.covered.scopes entry (reserves.scopes ▸ inside), fun found inside committed => ?_,
      fun found inside => ?_, fun found inside unit index isFresh => ?_, fun found inside source named => ?_,
      fun item inside unit index isFresh => table _ _ (formed.covered.itemPositions item (itemsOld item inside) unit index isFresh),
      fun item inside => formed.covered.items item (itemsOld item inside), fun k v found => ?_,
      fun k v found => ?_, fun k v found => ?_,
      fun request queued => (formed.covered.begins request (queuedBefore request queued)).grow grows occurrenceGrows,
      formed.covered.runsStanding.keep (fun _ member => reserves.slots ▸ member)
        (fun _ member => by show _ ∈ standingKeys after; rw [standing]; exact member),
      formed.covered.resumesIssued.grow grows (fun _ member => reserves.slots ▸ member),
      fun run member => activated.counted formed.issuer (formed.covered.runTriggers run (reserves.slots ▸ member)),
      formed.covered.records.keep table grows occurrenceGrows (fun _ member => reserves.slots ▸ member)
        (fun _ _ member => reserves.slots ▸ member) (Nat.le_of_eq reserves.nextOrder.symm),
      by rw [reserves.slots]; exact formed.covered.committed⟩
    · rcases members found inside with rfl | held
      · rw [reserves.freshKey] at committed; cases committed
      · exact formed.covered.occurrences found held committed
    · rcases members found inside with rfl | held
      · rw [reserves.continued]; exact continues.grow grows occurrenceGrows
      · exact (formed.covered.continuations found held).grow grows occurrenceGrows
    · rcases members found inside with rfl | held
      · exact ⟨_, isFresh ▸ activated.tabled⟩
      · obtain ⟨slot, tabled⟩ := formed.covered.activations found held unit index isFresh
        exact ⟨slot, table _ _ tabled⟩
    · rcases members found inside with rfl | held
      · refine ⟨fun committed => ?_, fun unit index isFresh => ?_⟩
        · rw [reserves.freshKey] at committed; cases committed
        · obtain ⟨slot, tabled⟩ := numbered source (reserves.releases ▸ named) unit index isFresh
          exact ⟨slot, table _ _ tabled⟩
      · obtain ⟨settled, tabled⟩ := formed.covered.released found held source named
        exact ⟨settled, fun unit index isFresh => let ⟨slot, held⟩ := tabled unit index isFresh; ⟨slot, table _ _ held⟩⟩
    · rw [reserves.slots] at found
      obtain ⟨same, inside, below⟩ := formed.covered.held k v found
      exact ⟨same, standing ▸ inside, occurrenceGrows _ below⟩
    · rw [reserves.slots] at found
      obtain ⟨inside, parent⟩ := formed.covered.bodies k v found
      exact ⟨standing ▸ inside, fun entry member named => parent entry (reserves.scopes ▸ member) named⟩
    · rw [reserves.slots] at found ⊢
      exact formed.covered.touched k v found
  case issued =>
    exact ⟨fun occurrence member => by
        rcases members occurrence member with rfl | old
        · exact issuedReserved
        · exact occurrenceGrows _ (formed.issued.occurrences occurrence old),
      fun item member => by
        have member' := reserves.items ▸ member
        obtain ⟨owner, below, tabled⟩ := formed.issued.items item member'
        refine ⟨owner, fun ⟨found, present, same⟩ n committed => ?_,
          fun unit index fresh => (reserves.table formed.issuer) _ _ (tabled unit index fresh)⟩
        rw [reserves.itemMap.2]
        rcases members found present with rfl | old
        · obtain ⟨occurrence, inside, parts⟩ := formed.owned.itemOccurrences item member'
          obtain ⟨named, -, -⟩ := parts
          exact absurd (named.trans same.symm) (above occurrence inside)
        · exact below ⟨found, old, same⟩ n committed,
      fun entry member => grows.issued (formed.issued.scopes entry (reserves.scopes ▸ member)),
      formed.issued.positionsKept (fun _ member => reserves.scopes ▸ member) (reserves.table formed.issuer),
      fun occurrence member unit index pending => by
        rcases members occurrence member with rfl | old
        · exact reserves.positioned unit index pending
        · obtain ⟨slot, held⟩ := formed.issued.occurrencePositions occurrence old unit index pending
          exact ⟨slot, (reserves.table formed.issuer) _ _ held⟩,
      formed.issued.namesKept (fun _ member => reserves.scopes ▸ member) (reserves.table formed.issuer),
      formed.issued.slotsGrow (reserves.table formed.issuer) (reserves.slotsFrom formed.issuer formed.issued)⟩
  case distinct => exact distinctAfter
  case refs =>
    have apartAfter : KeysApart (key before) after.occurrenceMap := by
      have := distinctAfter.apart
      rwa [funext keys] at this
    exact (refs apartAfter).congr (fun _ => rfl) fun _ o _ => keys o
  case startedOnce => simpa only [StartedOnce, startsAfter] using formed.startedOnce
  case activations => exact activated.keyed formed.activations
  case reservations =>
    exact fun occurrence member unbegun fact started => by
      rw [startsAfter] at started
      rw [keys]
      rcases members occurrence member with rfl | old
      · exact keyFresh _ (formed.counted fact started)
      · exact formed.reservations occurrence old unbegun fact started
  case owned =>
    exact {
      occurrenceScopes := fun occurrence member => by
        rw [scopeIds, reserves.scopes]
        rcases members occurrence member with rfl | old
        · exact reserves.placed ▸ stands
        · exact formed.owned.occurrenceScopes occurrence old
      itemScopes := fun item member => by
        simpa only [scopeIds, reserves.scopes, List.mem_map] using formed.owned.itemScopes item (reserves.items ▸ member)
      itemOccurrences := fun item member => by
        obtain ⟨occurrence, inside, rest⟩ := formed.owned.itemOccurrences item (reserves.items ▸ member)
        exact ⟨occurrence, perm.mem_iff.mpr (List.mem_append_left _ inside), rest⟩
      attachments := fun item member host attached => by
        obtain ⟨occurrence, inside, rest⟩ := formed.owned.attachments item (reserves.items ▸ member) host attached
        exact ⟨occurrence, perm.mem_iff.mpr (List.mem_append_left _ inside), rest⟩
      scopeOwners := fun entry member owner owned => by
        obtain ⟨occurrence, inside, rest⟩ := formed.owned.scopeOwners entry (reserves.scopes ▸ member) owner owned
        exact ⟨occurrence, perm.mem_iff.mpr (List.mem_append_left _ inside), rest⟩
      variableScopes := by simpa only [reserves.variables, scopeIds, reserves.scopes, List.mem_map] using formed.owned.variableScopes
      tokenScopes := by simpa only [reserves.tokens, scopeIds, reserves.scopes, List.mem_map] using formed.owned.tokenScopes
      occurrenceKeys := fun occurrence member => by
        rcases members occurrence member with rfl | old
        · rw [reserves.keyed, reserves.placed]
        · exact formed.owned.occurrenceKeys occurrence old
      occurrenceElements := fun occurrence member => by
        rcases members occurrence member with rfl | old
        · rw [reserves.elementKeyed, reserves.kind]
        · exact formed.owned.occurrenceElements occurrence old
      parkedScopes := by simpa only [reserves.slots, scopeIds, reserves.scopes, List.mem_map] using formed.owned.parkedScopes }
  case rooted =>
    obtain ⟨present, parentless, reach⟩ := formed.rooted
    refine ⟨by simpa only [scopeIds, reserves.scopes, List.mem_map] using present, by simpa only [reserves.scopes,
        ScopeOccurrence.parent_eq] using parentless, ?_⟩
    intro x member
    exact Within.congr reserves.scopes (reach x (reserves.scopes ▸ member))
  case failure => simpa only [FailureRecorded, reserves.failure, reserves.status] using formed.failure
  case queue =>
    have queue := formed.queue
    refine ⟨fun status failure queued => queue.ends status failure (reserves.signals ▸ queued), fun id leave writes rule queued => ?_, fun scope activity trigger leave resume queued =>
        (queue.compensates scope activity trigger leave resume (reserves.signals ▸ queued)).keep grows (fun _ counted => activated.counted formed.issuer counted)
          occurrenceGrows,
      fun raised origin queued => (queue.cancels raised origin (reserves.signals ▸ queued)).keep grows (fun _ counted => activated.counted formed.issuer counted)
        fun x _ stands => ⟨by simpa only [scopeIds, reserves.scopes] using stands, reserves.instances x⟩,
      fun id fired queued => (queue.fires id fired (reserves.signals ▸ queued)).imp_left fun sound =>
        sound.keep (reserves.table formed.issuer) fun _ member _ => .inl (items_same member reserves.itemMap.1)⟩
    · obtain ⟨named, unstaged⟩ := queue.completes id leave writes rule (reserves.signals ▸ queued)
      refine ⟨occurrenceGrows _ named, fun found member same => ?_⟩
      rcases members found member with rfl | old
      · exact absurd (same ▸ named) fresh
      · exact unstaged found old same
  case counted => exact fun fact started => activated.counted formed.issuer (formed.counted fact (startsAfter ▸ started))
  case occurrencesCounted =>
    exact fun occurrence member => by
      rw [keys]
      rcases members occurrence member with rfl | old
      · rw [keyed]
        obtain ⟨index, -, pending⟩ := activated.pending
        have tabled := activated.tabled
        rw [pending] at tabled ⊢
        exact tabled
      · exact activated.counted formed.issuer (formed.occurrencesCounted occurrence old)
  case ownedBelow =>
    exact fun entry member occurrence inside owned => by
      rw [reserves.scopes] at member
      rcases members occurrence inside with rfl | old
      · obtain ⟨owner, held, named, _⟩ := formed.owned.scopeOwners entry member _ owned
        exact absurd named (above owner held)
      · exact formed.ownedBelow entry member occurrence old owned
  case claimed =>
    exact {
      attached := fun item member attached reserved other inside same => by
        obtain ⟨found, held, named, unbegun⟩ := reserved
        rcases members found held with rfl | old
        · obtain ⟨waited, waitedIn, same, _⟩ := formed.owned.itemOccurrences item (reserves.items ▸ member)
          exact absurd (named ▸ same ▸ formed.issued.occurrences waited waitedIn) fresh
        · exact formed.claimed.attached item (reserves.items ▸ member) attached ⟨found, old, named, unbegun⟩ other
            (reserves.items ▸ inside) same
      named := fun request queued => by
        obtain ⟨nodup, beginnable⟩ := formed.claimed.named request (queuedBefore request queued)
        refine ⟨nodup, fun id named => ?_⟩
        obtain ⟨⟨below, facts⟩, fits⟩ := beginnable id named
        refine ⟨⟨occurrenceGrows _ below, fun occurrence member same => ?_⟩, fun occurrence member same staged => ?_⟩
        rotate_left
        · rcases members occurrence member with rfl | old
          · exact absurd (same ▸ below) fresh
          · exact fits occurrence old same staged
        rcases members occurrence member with rfl | old
        · exact absurd (same ▸ below) fresh
        · obtain ⟨unbegun, free, instance_, unjob⟩ := facts occurrence old same
          refine ⟨unbegun, by simpa only [reserves.items, ne_eq] using free, fun present => ?_, unjob⟩
          rw [reserves.instances, reserves.instances]
          exact instance_ (by simpa only [scopeIds, List.mem_map, reserves.scopes] using present)
      signalsApart := by simpa only [reserves.signals] using formed.claimed.signalsApart
      tokensApart := by simpa only [reserves.tokens] using formed.claimed.tokensApart
      queuesApart := by simpa only [reserves.signals, reserves.tokens] using formed.claimed.queuesApart
      uncompleted := fun request id leave writes rule queued =>
        reserves.signals ▸ formed.claimed.uncompleted request id leave writes rule (queuedBefore request queued)
      scopesIssued := fun request queued => grows.issued (formed.claimed.scopesIssued request (queuedBefore request queued))
      innerPlaced := fun request queued id named found member same => by
        rcases members found member with rfl | old
        · exact absurd (same ▸ ((formed.claimed.named request (queuedBefore request queued)).2 id
            (List.mem_append_right _ named : id ∈ names request)).1.1) fresh
        · exact formed.claimed.innerPlaced request (queuedBefore request queued) id named found old same }
  case settled =>
    exact formed.settled.transport (.same reserves.slots) occurrenceGrows grows
      (fun found inside _ => by
        rcases members found inside with rfl | old
        · exact .inr fresh
        · exact .inl old)
      queuedBefore (fun _ member => reserves.signals ▸ member) (fun _ member => .inl (reserves.scopes ▸ member))
  case attachedReserved | typed =>
    have begun : ∀ occurrence ∈ after.occurrences, occurrence.begun = true → occurrence ∈ before.occurrences :=
      fun occurrence member flag => (members occurrence member).elim (fun same => by simp only [same, reserves.unbegun,
          Bool.false_eq_true] at flag) fun old => old
    first
      | exact formed.attachedReserved.shrink (fun _ member => reserves.items ▸ member) begun
      | exact formed.typed.shrink (fun _ member => reserves.items ▸ member) begun fun _ member => reserves.signals ▸ member
  case sited =>
    refine formed.sited.transport (fun _ member => reserves.items ▸ member) fun item member found inside named => ?_
    rcases members found inside with rfl | old
    · exact absurd (named ▸ formed.waited item (reserves.items ▸ member)) fresh
    · exact old
  case stagedItems =>
    intro found inside holds item member named
    rcases members found inside with rfl | old
    · exact absurd (named ▸ formed.waited item (reserves.items ▸ member)) fresh
    · obtain ⟨site, single⟩ := formed.stagedItems found old holds item (reserves.items ▸ member) named
      exact ⟨site, fun other present same => single other (reserves.items ▸ present) same⟩
  case worked =>
    exact formed.worked.transport (fun _ member => reserves.items ▸ member) formed.waited fun found inside _ => by
      rcases members found inside with rfl | old
      · exact .inr fresh
      · exact .inl old
  case roles =>
    refine formed.roles.transport fun found inside => ?_
    rcases members found inside with rfl | old
    · exact .inl fun evented => reserves.role ▸ roled (reserves.kind ▸ evented)
    · exact .inr ⟨found, old, rfl, rfl⟩
  case bodyRoles =>
    refine formed.bodyRoles.transport fun found inside body => ?_
    rcases members found inside with rfl | old
    · exact absurd (reserves.role.symm.trans body) unbodied
    · exact .inr ⟨found, old, rfl, rfl⟩
  case issuer => exact reserves.issuer formed.issuer
  case busy => exact busy
  case busyCompact => exact busyCompact
  case holders => exact reserves.slots ▸ formed.holders
  case registryCompact => exact reserves.slots ▸ formed.registryCompact
  case retainedIn => exact reserves.slots ▸ formed.retainedIn
  case resumes => exact reserves.slots ▸ formed.resumes
  case called => exact formed.called.frame reserves.calledIndex reserves.scopeMap
  case triggers => exact reserves.slots ▸ formed.triggers
  case parkedTargets => exact reserves.slots ▸ formed.parkedTargets
  case parkedArrived =>
    -- the reservation's key is fresh, and a parked arrival's was issued
    intro waiting parked occurrence present named
    rw [reserves.slots] at parked
    rcases members occurrence present with rfl | old
    · exact absurd (named ▸ (formed.settled.parked waiting parked).1) fresh
    · exact formed.parkedArrived waiting parked occurrence old named
  case parkedIndexed => exact (SlotsWithin.same reserves.slots).indexed formed.parkedIndexed
  case rounds => exact formed.rounds.frame reserves.offerRounds reserves.transitions
  case indexes => exact formed.indexes.frame reserves.index reserves.calledIndex reserves.offerRounds
  case reach => exact reach
  case tokensIn => exact by rw [TokensIndexed, reserves.queued, reserves.index]; exact formed.tokensIn
  case owners => exact by rw [OwnersIndexed, reserves.ownersIndex, reserves.scopeMap]; exact formed.owners
  case attached => exact by rw [AttachedIndexed, reserves.attachedIndex, reserves.itemMap.1]; exact formed.attached
  case elements => exact by rw [ElementsIndexed, reserves.elementsIndex, reserves.itemMap.1]; exact formed.elements
  case itemRoles =>
    intro item member found inside named
    rcases members found inside with rfl | old
    · -- no item waits on a key never issued
      obtain ⟨waited, present, same, _⟩ := formed.owned.itemOccurrences item (reserves.items ▸ member)
      exact absurd (same.trans named.symm) (above waited present)
    · exact formed.itemRoles item (reserves.items ▸ member) found old named
  -- A reservation takes a key never issued, so never a queued raise's thrower's.
  case raises =>
    intro raised origin queued event
    obtain ⟨below, thrower, begun⟩ := formed.raises raised origin (reserves.signals ▸ queued) event
    refine ⟨grows.issued below, fun _ same => occurrenceGrows _ (thrower _ same), fun found inside named => ?_⟩
    rcases members found inside with rfl | old
    · exact absurd (thrower _ named) fresh
    · exact begun found old named

/-- What `State.startReserved` makes of `before` for an unbegun `occurrence`: it begins where it stands and its start
is journalled under its key. Nothing else changes. -/
structure StartsReserved (before after : State) (occurrence : Occurrence) (sourceType : String) : Prop where
  /-- The begun record is put under the reservation's key, replacing the reservation where it stands; the list view
  changes only there, up to order (`StartsReserved.occurrences`). -/
  occurrenceMap : after.occurrenceMap = before.occurrenceMap.insert occurrence.id { occurrence with begun := true }
  started : after.draft.started =
    before.draft.started ++ [{ occurrence := key after occurrence, parent := before.parentKey occurrence.scope, sourceType }]
  scopeMap : after.scopeMap = before.scopeMap
  scopeOrdinals : after.scopeOrdinals = before.scopeOrdinals
  instances : ∀ x, after.instanceOf x = before.instanceOf x
  instanceId : after.instanceId = before.instanceId
  activations : after.activations = before.activations
  occurrenceOrdinals : after.occurrenceOrdinals = before.occurrenceOrdinals
  itemMap : after.openItems = before.openItems ∧ after.itemOrdinals = before.itemOrdinals
  tokens : allQueuedTokens after = allQueuedTokens before
  signals : allSignals after = allSignals before
  queues : QueuesKept before after
  variables : after.variables = before.variables
  journal : after.journal = before.journal
  transitions : after.transitions = before.transitions
  offerRounds : after.offerRounds = before.offerRounds := by rfl
  outboxes : after.outboxes = before.outboxes := by rfl
  ended : after.draft.ended = before.draft.ended
  status : after.status = before.status
  failure : after.failure = before.failure
  slots : after.slots = before.slots
  issued : after.issued = before.issued
  issuing : after.issuing = before.issuing
  issueNext : after.issueNext = before.issueNext
  nextOrder : after.nextOrder = before.nextOrder := by rfl
  queued : after.queuedTokens = before.queuedTokens := by rfl
  index : after.tokensIn = before.tokensIn := by rfl
  ownersIndex : after.owners = before.owners := by rfl
  attachedIndex : after.attached = before.attached := by rfl
  elementsIndex : after.elements = before.elements := by rfl
  reachIndex : after.reachIn = before.reachIn := by rfl
  calledIndex : after.calledIn = before.calledIn := by rfl
  refsIndex : after.refs = before.refs := by rfl

theorem StartsReserved.scopes {before after : State} {occurrence : Occurrence} {sourceType : String} (starts_ : StartsReserved before after occurrence sourceType) : after.scopes = before.scopes := by
  rw [scopes_eq, scopes_eq, starts_.scopeMap]

theorem StartsReserved.occurrencesKeyed {before after : State} {occurrence : Occurrence} {sourceType : String}
    (starts_ : StartsReserved before after occurrence sourceType) (keyed : OccurrencesKeyed before.occurrenceMap) :
    OccurrencesKeyed after.occurrenceMap := by
  rw [starts_.occurrenceMap]; exact Keyed.keyedOn_insert keyed rfl

/-- An occurrence after a reservation starts is an old one or the begun one. -/
theorem StartsReserved.mem_occurrences {before after : State} {occurrence : Occurrence} {sourceType : String}
    (starts_ : StartsReserved before after occurrence sourceType) {o : Occurrence} (member : o ∈ after.occurrences) :
    o ∈ before.occurrences ∨ o = { occurrence with begun := true } := by
  rw [occurrences_eq, starts_.occurrenceMap] at member; exact mem_occurrenceList_insert_sub member

/-- The begun occurrence stands after a reservation starts. -/
theorem StartsReserved.started_mem {before after : State} {occurrence : Occurrence} {sourceType : String}
    (starts_ : StartsReserved before after occurrence sourceType) : { occurrence with begun := true } ∈ after.occurrences := by
  rw [occurrences_eq, starts_.occurrenceMap]; exact mem_occurrenceList_insert_self

/-- Starting a reservation replaces the record of its identity by the begun one, up to order. -/
theorem StartsReserved.occurrences {before after : State} {occurrence : Occurrence} {sourceType : String}
    (starts_ : StartsReserved before after occurrence sourceType) (keyed : OccurrencesKeyed before.occurrenceMap)
    (member : occurrence ∈ before.occurrences) :
    after.occurrences.Perm
      (before.occurrences.map fun other => if other.id = occurrence.id then { occurrence with begun := true } else other) := by
  rw [occurrences_eq, mem_occurrenceList_keyed keyed] at member
  rw [occurrences_eq, occurrences_eq, starts_.occurrenceMap, Keyed.insert_eq_modify member, occurrenceList_eq,
    occurrenceList_eq]
  exact Keyed.values_modify_perm keyed _ fun _ _ => rfl

/-- The item list stays: the item map does (`itemMap`). -/
theorem StartsReserved.items {before after : State} {occurrence : Occurrence} {sourceType : String}
    (frame : StartsReserved before after occurrence sourceType) : itemList after.openItems = itemList before.openItems :=
  items_congr frame.itemMap.1

/-- Starting an unbegun reservation that no queued begin names and no open item waits on keeps a state well-formed. -/
theorem StartsReserved.wellFormed {before after : State} {occurrence : Occurrence} {sourceType : String}
    (formed : WellFormed program before) (starts_ : StartsReserved before after occurrence sourceType)
    (member : occurrence ∈ before.occurrences) (unbegun : occurrence.begun = false)
    (unnamed : ∀ request, Queued before request → occurrence.id ∉ names request)
    (waitless : ∀ item ∈ itemList before.openItems, item.id.occurrence ≠ occurrence.id) (busy : BusyCounted after) (busyCompact : BusyCompact after)
    (reach : ReachCounted after) : WellFormed program after := by
  have keys : ∀ other, key after other = key before other := fun _ => key_congr (starts_.instances _)
  have refs : KeysApart (key before) after.occurrenceMap → RefsBy (key before) after.refs after.occurrenceMap := fun _ => by
    rw [starts_.refsIndex, starts_.occurrenceMap]
    exact formed.refs.replace ((mem_occurrenceList_keyed formed.distinct.occurrencesKeyed).mp member) (by simp [key])
  have grows : ScopeGrows before after :=
    .of_same (congrArg (List.map ScopeOccurrence.id) starts_.scopes) starts_.scopeOrdinals (.of_eq starts_.issued)
  have issued : OccurrenceGrows before after :=
    .of_same (congrArg (List.map ScopeOccurrence.id) starts_.scopes) starts_.scopeOrdinals starts_.occurrenceOrdinals
      (.of_eq starts_.issued)
  have queuedBefore : ∀ request, Queued after request → Queued before request := fun request queued => by
    simpa only [Queued, starts_.signals, starts_.tokens] using queued
  -- An occurrence after is the started one or one before with another identity.
  have perm := starts_.occurrences formed.distinct.occurrencesKeyed member
  have members : ∀ found ∈ after.occurrences, found = { occurrence with begun := true } ∨
      (found ∈ before.occurrences ∧ found.id ≠ occurrence.id) := fun found inside => by
    replace inside := perm.mem_iff.mp inside
    obtain ⟨old, held, rfl⟩ := List.mem_map.mp inside
    by_cases same : old.id = occurrence.id
    · exact .inl (ite_eq_left same)
    · rw [ite_eq_right same]
      exact .inr ⟨held, same⟩
  have startedIn : { occurrence with begun := true } ∈ after.occurrences :=
    perm.mem_iff.mpr (List.mem_map.mpr ⟨occurrence, member, ite_eq_left rfl⟩)
  have stays : ∀ old ∈ before.occurrences, old.id ≠ occurrence.id → old ∈ after.occurrences := fun old held other =>
    perm.mem_iff.mpr (List.mem_map.mpr ⟨old, held, ite_eq_right other⟩)
  -- The one before with the started identity is the started occurrence.
  have only : ∀ old ∈ before.occurrences, old.id = occurrence.id → old = occurrence := fun old held same =>
    nodup_map_eq formed.distinct.occurrences held member same
  have startsAfter : starts after =
      starts before ++ [{ occurrence := key before occurrence, parent := before.parentKey occurrence.scope, sourceType }] := by
    simp only [starts, starts_.transitions, starts_.started, keys, List.append_assoc]
  have keysOther : ∀ old ∈ before.occurrences, old.id ≠ occurrence.id → key before old ≠ key before occurrence :=
    fun old held other same => other (by rw [nodup_map_eq formed.distinct.keys held member same])
  have distinctAfter : Distinct after := by
    refine ⟨starts_.occurrencesKeyed formed.distinct.occurrencesKeyed, starts_.itemMap.1 ▸ formed.distinct.items,
      starts_.scopeMap ▸ formed.distinct.scopesKeyed, ?_⟩
    · rw [funext keys, (perm.map _).nodup_iff, List.map_map]
      refine (List.map_congr_left fun old held => ?_) ▸ formed.distinct.keys
      by_cases same : old.id = occurrence.id
      · simp only [key, only old held same, Function.comp_apply, ↓reduceIte]
      · simp only [Function.comp_apply, same, ↓reduceIte]
  refine ⟨?issued, ?distinct, ?startedOnce, ?activations, ?reservations, ?owned, ?rooted,
    ?failure, ?queue, ?counted, ?occurrencesCounted, ?ownedBelow, ?claimed, ?settled, ?attachedReserved, ?typed,
    ?worked, ?roles, ?raises, ?bodyRoles, ?itemRoles, ?issuer, ?busy, ?busyCompact, ?indexes, ?tokensIn, ?owners, ?attached, ?elements, ?holders, ?registryCompact,
    ?retainedIn, ?resumes, ?reach, ?called, ?refs, ?triggers, ?parkedTargets, ?parkedArrived, ?parkedIndexed, ?rounds, ?queues, ?covered, ?sited, ?innerStarted, ?stagedItems, ?startsPlaced, ?instancesStand, ?exits, ?resumesEvent⟩
  case innerStarted =>
    exact fun request queued id named found inside same => by
      rcases members found inside with rfl | ⟨old, _⟩
      · exact formed.innerStarted request (queuedBefore request queued) id named occurrence member same
      · exact formed.innerStarted request (queuedBefore request queued) id named found old same
  case startsPlaced =>
    exact formed.startsPlaced.congr starts_.scopeMap (by rw [starts_.slots]) fun _ member => starts_.items ▸ member
  case instancesStand => exact formed.instancesStand.congr starts_.scopeMap (by rw [starts_.slots])
  case exits => exact formed.exits.same starts_.scopes starts_.signals (by rw [starts_.slots]) grows
  case resumesEvent => exact formed.resumesEvent.same starts_.signals (by rw [starts_.slots])
  case queues => exact formed.queues.ofKept starts_.queues starts_.outboxes starts_.transitions
  case covered =>
    have standing : standingKeys after = standingKeys before := by rw [standingKeys, standingKeys, starts_.scopes]
    have itemsOld : ∀ item ∈ itemList after.openItems, item ∈ itemList before.openItems := fun _ inside =>
      starts_.items ▸ inside
    have old : ∀ found ∈ after.occurrences, ∃ was ∈ before.occurrences, was.id = found.id ∧ was.position = found.position ∧
        was.activation = found.activation ∧ was.continuation = found.continuation ∧ was.released = found.released :=
        fun found inside => by
      rcases members found inside with rfl | ⟨held, _⟩
      · exact ⟨occurrence, member, rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨found, held, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨fun entry inside => formed.covered.scopes entry (starts_.scopes ▸ inside), fun found inside committed => ?_,
      fun found inside => ?_, fun found inside unit index isFresh => ?_, fun found inside source named => ?_,
      fun item inside unit index isFresh => starts_.issued ▸ formed.covered.itemPositions item (itemsOld item inside) unit index isFresh,
      fun item inside => formed.covered.items item (itemsOld item inside), fun k v found => ?_,
      fun k v found => ?_, fun k v found => ?_,
      fun request queued => (formed.covered.begins request (queuedBefore request queued)).grow grows issued,
      formed.covered.runsStanding.keep (fun _ member => starts_.slots ▸ member)
        (fun _ member => by show _ ∈ standingKeys after; rw [standing]; exact member),
      formed.covered.resumesIssued.grow grows (fun _ member => starts_.slots ▸ member),
      fun run member => (formed.covered.runTriggers run (starts_.slots ▸ member)).congr starts_.activations
        (fun _ _ held => starts_.issued ▸ held),
      formed.covered.records.keep (fun _ _ held => starts_.issued ▸ held) grows issued (fun _ member => starts_.slots ▸ member)
        (fun _ _ member => starts_.slots ▸ member) (Nat.le_of_eq starts_.nextOrder.symm),
      by rw [starts_.slots]; exact formed.covered.committed⟩
    · obtain ⟨was, held, same, ⟨position, activation, continuation, -⟩⟩ := old found inside
      rw [← position, ← activation, ← continuation]
      exact formed.covered.occurrences was held (same ▸ committed)
    · obtain ⟨was, held, -, ⟨-, -, continuation, -⟩⟩ := old found inside
      rw [← continuation]
      exact (formed.covered.continuations was held).grow grows issued
    · obtain ⟨was, held, -, ⟨-, activation, -, -⟩⟩ := old found inside
      rw [starts_.issued]
      exact formed.covered.activations was held unit index (activation ▸ isFresh)
    · obtain ⟨was, held, same, ⟨-, -, -, released⟩⟩ := old found inside
      rw [starts_.issued, ← same]
      exact formed.covered.released was held source (released ▸ named)
    · rw [starts_.slots] at found
      obtain ⟨same, inside, below⟩ := formed.covered.held k v found
      exact ⟨same, standing ▸ inside, issued _ below⟩
    · rw [starts_.slots] at found
      obtain ⟨inside, parent⟩ := formed.covered.bodies k v found
      exact ⟨standing ▸ inside, fun entry member named => parent entry (starts_.scopes ▸ member) named⟩
    · rw [starts_.slots] at found ⊢
      exact formed.covered.touched k v found
  case issued =>
    exact ⟨fun found inside => by
        rcases members found inside with rfl | ⟨old, _⟩
        · exact issued _ (formed.issued.occurrences occurrence member)
        · exact issued _ (formed.issued.occurrences found old),
      fun item inside => by
        have inside' := starts_.items ▸ inside
        obtain ⟨owner, below, tabled⟩ := formed.issued.items item inside'
        refine ⟨owner, fun ⟨found, present, same⟩ n committed => ?_,
          fun unit index fresh => by rw [starts_.issued]; exact tabled unit index fresh⟩
        rw [starts_.itemMap.2]
        rcases members found present with rfl | ⟨held, _⟩
        · exact below ⟨occurrence, member, same⟩ n committed
        · exact below ⟨found, held, same⟩ n committed,
      fun entry inside => grows.issued (formed.issued.scopes entry (starts_.scopes ▸ inside)),
      formed.issued.positionsKept (fun _ inside => starts_.scopes ▸ inside) (.of_eq starts_.issued),
      fun found inside unit index fresh => by
        rw [starts_.issued]
        rcases members found inside with rfl | ⟨old, _⟩
        · exact formed.issued.occurrencePositions occurrence member unit index fresh
        · exact formed.issued.occurrencePositions found old unit index fresh,
      formed.issued.namesKept (fun _ inside => starts_.scopes ▸ inside) (.of_eq starts_.issued),
      formed.issued.slotsKept starts_.issued⟩
  case distinct => exact distinctAfter
  case refs =>
    have apartAfter : KeysApart (key before) after.occurrenceMap := by
      have := distinctAfter.apart
      rwa [funext keys] at this
    exact (refs apartAfter).congr (fun _ => rfl) fun _ o _ => keys o
  case startedOnce =>
    unfold StartedOnce
    rw [startsAfter, List.map_append, List.nodup_append]
    refine ⟨formed.startedOnce, by simp only [List.map_cons, List.map_nil, List.nodup_cons, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_self], ?_⟩
    intro k old other new
    obtain ⟨fact, inside, named⟩ := List.mem_map.mp old
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at new
    subst named new
    exact formed.reservations occurrence member unbegun fact inside
  case activations => exact formed.activations.congr starts_.activations
  case reservations =>
    exact fun found inside unbegunFound fact started => by
      rcases members found inside with rfl | ⟨old, other⟩
      · simp only [Bool.true_eq_false] at unbegunFound
      · rw [keys]
        rw [startsAfter] at started
        rcases List.mem_append.mp started with earlier | new
        · exact formed.reservations found old unbegunFound fact earlier
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at new
          subst new
          exact fun same => keysOther found old other same.symm
  case owned =>
    exact {
      occurrenceScopes := fun found inside => by
        rw [scopeIds, starts_.scopes]
        rcases members found inside with rfl | ⟨old, _⟩
        · exact formed.owned.occurrenceScopes occurrence member
        · exact formed.owned.occurrenceScopes found old
      itemScopes := fun item inside => by
        simpa only [scopeIds, starts_.scopes, List.mem_map] using formed.owned.itemScopes item (starts_.items ▸ inside)
      itemOccurrences := fun item inside => by
        obtain ⟨old, held, rest⟩ := formed.owned.itemOccurrences item (starts_.items ▸ inside)
        by_cases same : old.id = occurrence.id
        · rw [only old held same] at rest
          exact ⟨_, startedIn, rest⟩
        · exact ⟨old, stays old held same, rest⟩
      attachments := fun item inside host attached => by
        obtain ⟨old, held, named, rest⟩ := formed.owned.attachments item (starts_.items ▸ inside) host attached
        obtain ⟨begunFlag, scope⟩ := rest
        by_cases same : old.id = occurrence.id
        · rw [only old held same] at named scope
          exact ⟨_, startedIn, named, rfl, scope⟩
        · exact ⟨old, stays old held same, named, begunFlag, scope⟩
      scopeOwners := fun entry inside owner owned => by
        obtain ⟨old, held, named, begunFlag⟩ := formed.owned.scopeOwners entry (starts_.scopes ▸ inside) owner owned
        by_cases same : old.id = occurrence.id
        · rw [only old held same] at named
          exact ⟨_, startedIn, named, rfl⟩
        · exact ⟨old, stays old held same, named, begunFlag⟩
      variableScopes := by simpa only [starts_.variables, scopeIds, starts_.scopes, List.mem_map] using formed.owned.variableScopes
      tokenScopes := by simpa only [starts_.tokens, scopeIds, starts_.scopes, List.mem_map] using formed.owned.tokenScopes
      occurrenceKeys := fun found inside => by
        rcases members found inside with rfl | ⟨old, _⟩
        · exact formed.owned.occurrenceKeys occurrence member
        · exact formed.owned.occurrenceKeys found old
      occurrenceElements := fun found inside => by
        rcases members found inside with rfl | ⟨old, _⟩
        · exact formed.owned.occurrenceElements occurrence member
        · exact formed.owned.occurrenceElements found old
      parkedScopes := by simpa only [starts_.slots, scopeIds, starts_.scopes, List.mem_map] using formed.owned.parkedScopes }
  case rooted =>
    obtain ⟨present, parentless, reach⟩ := formed.rooted
    refine ⟨by simpa only [scopeIds, starts_.scopes, List.mem_map] using present, by simpa only [starts_.scopes,
        ScopeOccurrence.parent_eq] using parentless, ?_⟩
    intro x inside
    exact Within.congr starts_.scopes (reach x (starts_.scopes ▸ inside))
  case failure => simpa only [FailureRecorded, starts_.failure, starts_.status] using formed.failure
  case queue =>
    have queue := formed.queue
    refine ⟨fun status failure queued => queue.ends status failure (starts_.signals ▸ queued),
      fun id leave writes rule queued =>
        let ⟨named, unstaged⟩ := queue.completes id leave writes rule (starts_.signals ▸ queued)
        ⟨issued _ named, fun found inside same holds => by
          rcases members found inside with rfl | ⟨old, _⟩
          · simp [StagedInstance] at holds
          · exact unstaged found old same holds⟩, fun scope activity trigger leave resume queued =>
        (queue.compensates scope activity trigger leave resume (starts_.signals ▸ queued)).keep grows (fun _ counted => counted.congr starts_.activations (fun _ _ held => starts_.issued ▸ held))
          issued,
      fun raised origin queued => (queue.cancels raised origin (starts_.signals ▸ queued)).keep grows (fun _ counted => counted.congr starts_.activations (fun _ _ held => starts_.issued ▸ held))
        fun x _ stands => ⟨by simpa only [scopeIds, starts_.scopes] using stands, starts_.instances x⟩,
      fun id fired queued => (queue.fires id fired (starts_.signals ▸ queued)).imp_left fun sound =>
        sound.keep (fun _ _ held => starts_.issued ▸ held) fun _ member _ => .inl (items_same member starts_.itemMap.1)⟩
  case counted =>
    exact fun fact started => by
      rw [startsAfter] at started
      rcases List.mem_append.mp started with earlier | new
      · exact (formed.counted fact earlier).congr starts_.activations (fun _ _ held => starts_.issued ▸ held)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at new
        subst new
        exact (formed.occurrencesCounted occurrence member).congr starts_.activations (fun _ _ held => starts_.issued ▸ held)
  case occurrencesCounted =>
    exact fun found inside => by
      rw [keys]
      rcases members found inside with rfl | ⟨old, _⟩
      · exact (formed.occurrencesCounted occurrence member).congr starts_.activations (fun _ _ held => starts_.issued ▸ held)
      · exact (formed.occurrencesCounted found old).congr starts_.activations (fun _ _ held => starts_.issued ▸ held)
  case ownedBelow =>
    exact fun entry inside found held owned => by
      rw [starts_.scopes] at inside
      rcases members found held with rfl | ⟨old, _⟩
      · exact formed.ownedBelow entry inside occurrence member owned
      · exact formed.ownedBelow entry inside found old owned
  case claimed =>
    exact {
      attached := fun item inside attached reserved other held same => by
        obtain ⟨found, present, named, unbegun⟩ := reserved
        rcases members found present with rfl | ⟨old, _⟩
        · simp only [Bool.true_eq_false] at unbegun
        · exact formed.claimed.attached item (starts_.items ▸ inside) attached ⟨found, old, named, unbegun⟩ other
            (starts_.items ▸ held) same
      named := fun request queued => by
        obtain ⟨nodup, beginnable⟩ := formed.claimed.named request (queuedBefore request queued)
        refine ⟨nodup, fun id named => ?_⟩
        obtain ⟨⟨below, facts⟩, fits⟩ := beginnable id named
        refine ⟨⟨issued _ below, fun found inside same => ?_⟩, fun found inside same staged => ?_⟩
        rotate_left
        · rcases members found inside with rfl | ⟨old, _⟩
          · exact absurd (same ▸ named) (unnamed request (queuedBefore request queued))
          · exact fits found old same staged
        rcases members found inside with rfl | ⟨old, _⟩
        · exact absurd (same ▸ named) (unnamed request (queuedBefore request queued))
        · obtain ⟨oldUnbegun, free, instance_, unjob⟩ := facts found old same
          refine ⟨oldUnbegun, by simpa only [starts_.items, ne_eq] using free, fun present => ?_, unjob⟩
          rw [starts_.instances, starts_.instances]
          exact instance_ (by simpa only [scopeIds, List.mem_map, starts_.scopes] using present)
      signalsApart := by simpa only [starts_.signals] using formed.claimed.signalsApart
      tokensApart := by simpa only [starts_.tokens] using formed.claimed.tokensApart
      queuesApart := by simpa only [starts_.signals, starts_.tokens] using formed.claimed.queuesApart
      uncompleted := fun request id leave writes rule queued =>
        starts_.signals ▸ formed.claimed.uncompleted request id leave writes rule (queuedBefore request queued)
      scopesIssued := fun request queued => grows.issued (formed.claimed.scopesIssued request (queuedBefore request queued))
      innerPlaced := fun request queued id named found inside same => by
        rcases members found inside with rfl | ⟨old, _⟩
        · exact formed.claimed.innerPlaced request (queuedBefore request queued) id named occurrence member same
        · exact formed.claimed.innerPlaced request (queuedBefore request queued) id named found old same }
  case settled =>
    exact formed.settled.transport (.same starts_.slots) issued grows
      (fun found inside unbegun => by
        rcases members found inside with rfl | ⟨old, _⟩
        · simp only [Bool.true_eq_false] at unbegun
        · exact .inl old)
      queuedBefore (fun _ member => starts_.signals ▸ member) (fun _ member => .inl (starts_.scopes ▸ member))
  case stagedItems =>
    refine formed.stagedItems.transport (fun found present holds => ?_) fun _ member => starts_.items ▸ member
    rcases members found present with rfl | ⟨old, _⟩
    · simp [StagedInstance] at holds
    · exact old
  case sited =>
    refine formed.sited.transport (fun _ member => starts_.items ▸ member) fun item inside found present named => ?_
    rcases members found present with rfl | ⟨old, _⟩
    · exact absurd named.symm (waitless item (starts_.items ▸ inside))
    · exact old
  case attachedReserved | typed =>
    have waited : ∀ item ∈ itemList after.openItems, ∀ found ∈ after.occurrences, found.id = item.id.occurrence →
        found.begun = true → found ∈ before.occurrences := fun item inside found present named _ => by
      rcases members found present with rfl | ⟨old, _⟩
      · exact absurd named.symm (waitless item (starts_.items ▸ inside))
      · exact old
    first
      | exact formed.attachedReserved.transport (fun _ member => starts_.items ▸ member) waited
      | exact formed.typed.transport (fun _ member => starts_.items ▸ member) waited fun _ member => starts_.signals ▸ member
  case worked =>
    exact formed.worked.shrink (fun _ member => starts_.items ▸ member) fun found inside unbegun => by
      rcases members found inside with rfl | ⟨old, _⟩
      · simp only [Bool.true_eq_false] at unbegun
      · exact old
  case roles =>
    refine formed.roles.transport fun found inside => ?_
    rcases members found inside with rfl | ⟨old, _⟩
    · exact .inr ⟨occurrence, member, rfl, rfl⟩
    · exact .inr ⟨found, old, rfl, rfl⟩
  case bodyRoles =>
    refine formed.bodyRoles.transport fun found inside _ => ?_
    rcases members found inside with rfl | ⟨old, _⟩
    · exact .inr ⟨occurrence, member, rfl, rfl⟩
    · exact .inr ⟨found, old, rfl, rfl⟩
  case issuer => exact formed.issuer.same starts_.issued starts_.issuing starts_.issueNext starts_.transitions
  case busy => exact busy
  case busyCompact => exact busyCompact
  case holders => exact starts_.slots ▸ formed.holders
  case registryCompact => exact starts_.slots ▸ formed.registryCompact
  case retainedIn => exact starts_.slots ▸ formed.retainedIn
  case resumes => exact starts_.slots ▸ formed.resumes
  case called => exact formed.called.frame starts_.calledIndex starts_.scopeMap
  case triggers => exact starts_.slots ▸ formed.triggers
  case parkedTargets => exact starts_.slots ▸ formed.parkedTargets
  case parkedArrived =>
    -- starting a reservation moves its begun flag only
    intro waiting parked found inside named
    rw [starts_.slots] at parked
    rcases members found inside with rfl | ⟨old, _⟩
    · exact formed.parkedArrived waiting parked occurrence member named
    · exact formed.parkedArrived waiting parked found old named
  case parkedIndexed => exact (SlotsWithin.same starts_.slots).indexed formed.parkedIndexed
  case rounds => exact formed.rounds.frame starts_.offerRounds starts_.transitions
  case indexes => exact formed.indexes.frame starts_.index starts_.calledIndex starts_.offerRounds
  case reach => exact reach
  case tokensIn => exact by rw [TokensIndexed, starts_.queued, starts_.index]; exact formed.tokensIn
  case owners => exact by rw [OwnersIndexed, starts_.ownersIndex, starts_.scopeMap]; exact formed.owners
  case attached => exact by rw [AttachedIndexed, starts_.attachedIndex, starts_.itemMap.1]; exact formed.attached
  case elements => exact by rw [ElementsIndexed, starts_.elementsIndex, starts_.itemMap.1]; exact formed.elements
  case itemRoles =>
    intro item held found inside named
    rcases members found inside with rfl | ⟨old, _⟩
    · exact absurd named.symm (waitless item (starts_.items ▸ held))
    · exact formed.itemRoles item (starts_.items ▸ held) found old named
  case raises =>
    exact formed.raises.transport (fun _ _ queued => starts_.signals ▸ queued) grows issued
      fun found inside unbegun => by
        rcases members found inside with rfl | ⟨old, _⟩
        · simp only [Bool.true_eq_false] at unbegun
        · exact old

end Kernel.Laws.State
