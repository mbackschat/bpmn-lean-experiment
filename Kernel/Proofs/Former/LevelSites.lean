module

public import Kernel.Proofs.Former.LevelSources

/-! # Proofs: the former lanes, where the features have a level source

One lemma per place a feature queues, reserves or stores work, from what its contract field already takes: `WellFormed`,
the lane, and the field's own premises. A hypothesis named `known` is one the feature's code establishes and the field
does not take yet. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Former

open Kernel
open Kernel.Laws.State (WellFormed scopeIds ilParent Queued Within StrictlyWithin)

variable {program : Program} {s t : State} {inv : State → Prop}

/-! ## Elements a scope occurrence declares -/

/-- A child of the element a scope occurrence that calls no instance is of is declared there. -/
theorem child_declared (formed : WellFormed program s) {entry : ScopeOccurrence} (member : entry ∈ s.scopes)
    {owner : ElementId} (own : OfOwn entry owner) {child : Element} (inside : child ∈ program.children (some owner)) :
    child ∈ s.childrenOf program entry.id := by
  have uncalled : entry.calledInstance = none := by simpa using own.2
  rw [Laws.State.childrenOf_eq, Laws.State.scopeOf?_of_mem formed.distinct.scopesKeyed member]
  simpa only [Option.bind_some, uncalled, own.1] using inside

/-- A declared element is a level source. -/
theorem declared_source {scope : ScopeOccurrenceId} (stands : ∃ entry ∈ s.scopes, entry.id = scope) {child : Element}
    (inside : child ∈ s.childrenOf program scope) : LevelSource inv program s child.header.id scope :=
  ⟨child.header.id, .inl rfl, .inl (.inr (.inl ⟨stands, child, inside, rfl⟩))⟩

/-- `FlowOps.openBefore`, `openAfter` and `openFinish`: a job stands for a declared element or a boundary of one. -/
theorem job_source {scope : ScopeOccurrenceId} {element : ElementId} (stands : ∃ entry ∈ s.scopes, entry.id = scope)
    (declared : ∃ child ∈ s.childrenOf program scope, ∃ host, program.element? child.header.id = some host ∧
      host.declares element = true) : LevelSource inv program s element scope := by
  obtain ⟨child, member, host, ⟨found, declares⟩⟩ := declared
  have same := Laws.IL.element?_header found
  rcases Laws.IL.declares_eq_true.mp declares with named | ⟨envelope, has, boundary, ⟨inside, named⟩⟩
  · rw [← named, same]; exact declared_source stands member
  · exact ⟨child.header.id, .inr (.inl ⟨host, envelope, found, has, boundary, inside, named⟩),
      .inl (.inr (.inl ⟨stands, child, member, rfl⟩))⟩

/-! ## Begins -/

/-- `WorkOps.begin`: a called process's start. -/
theorem called_begin {element : ElementId} {scope : ScopeOccurrenceId}
    (called : Laws.Flow.CalledAnchor program s element scope) : BeginSource inv program s { element, scope } :=
  ⟨.inl ⟨rfl, element, .inl rfl, .inl (.inr (.inr called))⟩, fun _ none_ => by cases none_⟩

/-- `ScopesOps.begin`: a child of the Scope whose scope occurrence was entered, naming, if any, a start Event of that Scope.
The field does not take the last: `Laws.Step.HookContract.behaveSubProcess` hands the hook a reservation it knows to be
beginnable and unclaimed, not whose start it is. -/
theorem entered_begin (formed : WellFormed program s) {request : BeginRequest} {entry : ScopeOccurrence} {owner : ElementId}
    (member : entry ∈ s.scopes) (named : entry.id = request.scope) (own : OfOwn entry owner)
    (flows : request.continuation = .flow)
    (child : ∃ child ∈ program.children (some owner), child.header.id = request.element)
    (known : ∀ id, request.reserved = some id → ilParent program id.element = some owner) :
    BeginSource inv program s request := by
  obtain ⟨child, inside, same⟩ := child
  refine ⟨.inl ⟨flows, same ▸ named ▸ declared_source ⟨entry, member, rfl⟩ (child_declared formed member own inside)⟩,
    fun id reserved => .inr ⟨flows, entry, member, owner, named, own, known id reserved⟩⟩

/-- `PropagationOps.begin`: an Event Sub-Process a search caught at, declared in the scope occurrence it reached.
The field takes `Laws.Flow.Anchored` alone. -/
theorem caught_begin {element : ElementId} {scope : ScopeOccurrenceId} {handled : Option InstanceFailure}
    {offers : List WriteEvent} (known : LevelSource inv program s element scope) :
    BeginSource inv program s { element, scope, handled, offers } :=
  ⟨.inl ⟨rfl, known⟩, fun _ none_ => by cases none_⟩

/-- **What one reference leads to from a start Event declared one level below is near the level**: the start itself, its
Event Sub-Process, or the target of its flow. It has no children, boundaries or handlers. -/
theorem linked_start (refs : ReferencesLevelled program) (formed : WellFormed program s) (placed : PlacedLane program s)
    {start element : ElementId} {scope : ScopeOccurrenceId} (declared : ∃ child ∈ Laws.State.declaredAt program s scope,
      Laws.State.StartsUnder program start child.header.id) (linked : Laws.Flow.Linked program start element) :
    OnLevel program s element scope := by
  obtain ⟨child, inside, starts⟩ := declared
  rw [← Laws.State.childrenOf_declaredAt] at inside
  have up := startsUnder_level refs.placed starts
  have on := childrenOf_level refs formed placed inside
  have below : OnLevel program s start scope := fun holder standing named => .inr ⟨_, up, on holder standing named⟩
  obtain ⟨event, listed, rfl, parent⟩ := starts
  have typed : event.start?.isSome = true := by
    cases found : event.start? with
    | none => rw [found] at parent; cases parent
    | some _ => rfl
  have bare : event.envelope? = none := by
    obtain ⟨⟨header, payload⟩, view⟩ := Option.isSome_iff_exists.mp typed
    exact (Laws.Step.start?_bare view).2
  have found := element?_member refs.placed.ids listed
  rcases linked with rfl | ⟨inner, among, -⟩ | ⟨self, among, same⟩ | ⟨host, envelope, at_, ⟨has, -⟩⟩ | ⟨flow, lists, ends⟩ |
      ⟨host, envelope, at_, ⟨has, -⟩⟩
  · exact below
  · rw [refs.bare event listed typed] at among; cases among
  · have parents : ilParent program event.header.id = some element := by
      rw [← same, ilParent_member refs.placed (Laws.IL.mem_children among), Laws.IL.children_parent among]
    obtain rfl := Option.some.inj (parents.symm.trans up)
    exact fun holder standing named => (on holder standing named).near
  · rw [found] at at_; cases at_; rw [bare] at has; cases has
  · exact fun holder standing named => (below holder standing named).beside (lists_level refs lists ends)
  · rw [found] at at_; cases at_; rw [bare] at has; cases has

/-- An Event Sub-Process's start item stands where the Event Sub-Process is declared (`WellFormed.startsPlaced`), so every
begin its firing queues lies there, whatever items and occurrences the firing drops first (`SubscriptionsOps.insideBegin`,
`insideStand`, `closeBegin`, `reopenBegin`, `closeCancelBegin`, `reopenCancelBegin`). `bareBegin` does not take `site`. -/
theorem fired_begin (refs : ReferencesLevelled program) (formed : WellFormed program s) (placed : PlacedLane program s)
    {item : OpenItem} (member : item ∈ itemList s.openItems) (site : item.site = .start) {element : ElementId}
    (linked : Laws.Flow.Linked program item.element element) (writes locals : List (String × Value))
    (inner : Option OccurrenceId) (scopes : ∀ entry ∈ t.scopes, entry ∈ s.scopes) :
    BeginLies program t { element, scope := item.scope, writes, inner, locals } :=
  ⟨((linked_start refs formed placed (formed.startsPlaced item member site) linked).under fun holder standing _ =>
    scopes holder standing).lies, fun _ none_ => by cases none_⟩

/-- An occurrence an open item waits for. -/
theorem item_occurrence (formed : WellFormed program s) {item : OpenItem} (member : item ∈ itemList s.openItems) :
    ∃ o ∈ s.occurrences, o.id = item.id.occurrence ∧ o.element = item.element ∧ o.scope = item.scope ∧
      o.role = item.site.role := by
  obtain ⟨o, inside, named, ⟨element, scope⟩⟩ := formed.owned.itemOccurrences item member
  exact ⟨o, inside, named, element, scope, formed.itemRoles item member o inside named⟩

/-- `SubscriptionsOps.jobRelease`: a staged instance's release begins its reservation where it stands. -/
theorem released_begin (formed : WellFormed program s) {item : OpenItem} (member : item ∈ itemList s.openItems)
    (site : item.site = .staged) {held : Occurrence} (present : held ∈ s.occurrences) (named : held.id = item.id.occurrence) :
    BeginSource inv program (s.closeItem item.id)
      { element := item.element, scope := item.scope, continuation := held.continuation, reserved := some held.id } := by
  have fits := (formed.sited item member).2.2.2
  rw [site] at fits
  obtain ⟨job, kind, phase⟩ := fits
  obtain ⟨unbegun, -, stands⟩ := (formed.sited item member).2.1 job (by rw [kind, Laws.State.job_view]) held present named
  obtain ⟨(role : held.role = .element), into, -⟩ := Laws.State.stands_staged.mp (phase ▸ stands)
  obtain ⟨body, continues⟩ := Continuation.body?_isSome.mp into
  obtain ⟨o, inside, id, ⟨element, scope, -⟩⟩ := item_occurrence formed member
  obtain rfl := Laws.State.nodup_map_eq formed.distinct.occurrences inside present (id.trans named.symm)
  refine ⟨.inr (.inr ⟨o, ?_, ⟨unbegun, role, body, continues⟩, scope, element, rfl⟩), fun id same => .inl ?_⟩
  · rw [Laws.State.closeItem_eq]; exact present
  · cases same; exact (formed.owned.occurrenceElements o present).trans element

/-- `SubscriptionsOps.jobBegin`: a `before` job's anchor stands on its element's job counter where the element begins. The
field does not say that the anchor continues into no body, as a counted instance's does, and neither does the phase
(`JobPhase.Stands`). -/
theorem job_begin (formed : WellFormed program s) {item : OpenItem} (member : item ∈ itemList s.openItems)
    (known : ∀ o ∈ s.occurrences, o.id = item.id.occurrence → o.continuation.body? = none)
    {incoming : Option FlowId} (occurrences : t.occurrences = s.occurrences) :
    BeginSource inv program t { element := item.element, scope := item.scope, incoming } := by
  obtain ⟨o, inside, id, ⟨element, scope, -⟩⟩ := item_occurrence formed member
  exact ⟨.inl ⟨rfl, item.element, .inl rfl, .inl (.inl ⟨o, occurrences ▸ inside, scope, element, .inl (known o inside id)⟩)⟩,
    fun _ none_ => by cases none_⟩

/-- `MultiInstanceOps.begin` and `defer`: an instance begins in the scope occurrence just entered for it, which no
occurrence owns. The fields take `Laws.Flow.BeginAnchored`; `Laws.MultiInstance.Entering` has the element and
`EnteredFor` that nothing owns it. -/
theorem instance_begin {request : BeginRequest} (bare : Laws.State.names request = [])
    (continued : request.continuation.body?.isSome = true) (known : Loops program request.element ∧ ∃ entry ∈ s.scopes,
      entry.id = request.scope ∧ OfOwn entry request.element ∧ entry.occurrence = none) : BeginSource inv program s request :=
  ⟨.inr (.inl ⟨continued, known⟩), fun id named => by simp [Laws.State.names, named] at bare⟩

/-! ## Subscriptions and reservations -/

/-- `MultiInstanceOps.stage`: an instance's reservation in the scope occurrence entered for it. The field takes `Laws.Flow.Anchored`. -/
theorem instance_reserved (formed : WellFormed program s) {element : ElementId} {scope : ScopeOccurrenceId}
    {continuation : Continuation} (into : continuation.body?.isSome = true) (known : Loops program element ∧
      ∃ entry ∈ s.scopes, entry.id = scope ∧ OfOwn entry element ∧ entry.occurrence = none) :
    LiesAt program s continuation element scope := by
  obtain ⟨loops, entry, inside, ⟨named, own, unowned⟩⟩ := known
  intro holder standing at_
  obtain rfl := Laws.State.nodup_map_eq formed.distinct.scopes standing inside (at_.trans named.symm)
  exact .inr ⟨into, loops, own, unowned⟩

/-- `MultiInstanceOps.standAfter`: an instance of a stored run stands where its slot is active, in a scope occurrence of the
run's element (`Laws.State.Placed`) that nothing owns: an owner would lie in the body's own scope occurrence, near its
interior or as an instance, and the body's is neither. -/
theorem instance_stands (refs : ReferencesLevelled program) (formed : WellFormed program s) (lane : LevelLane program s)
    {run : MultiInstanceRun} (held : run ∈ s.slots.multiInstances) {scope : ScopeOccurrenceId}
    (active : Iteration.active scope ∈ run.instances) {continuation : Continuation}
    (into : continuation.body?.isSome = true) : LiesAt program s continuation run.element scope := by
  intro entry inside named
  obtain ⟨linked, own, uncalled⟩ := (formed.settled.placed run held scope active).2 entry inside named
  refine .inr ⟨into, (lane.runs run held).1, ⟨own, by rw [uncalled]; rfl⟩, ?_⟩
  obtain ⟨holder, standing, at_⟩ := List.mem_map.mp (parent_present formed inside linked)
  have interior := (lane.runs run held).2 holder standing at_
  obtain ⟨element, same, split⟩ := lane.split entry inside holder standing (at_ ▸ linked)
  obtain rfl := Option.some.inj (own.symm.trans same)
  cases owned : entry.occurrence with
  | none => rfl
  | some owner =>
    rw [owned] at split
    obtain ⟨_, -, -, ⟨-, near⟩ | ⟨-, -, -, unowned⟩⟩ := split
    · exact absurd near (beside_refused refs.apart interior rfl)
    · have owns : (s.scopeOf? run.scope).bind (·.occurrence) = some run.occurrence :=
        Laws.State.record_scope run ▸ formed.bodiesOwned _ _ (Laws.State.mem_multiInstanceList.mp held)
      rw [← at_, Laws.State.scopeOf?_of_mem formed.distinct.scopesKeyed standing, Option.bind_some, unowned] at owns
      cases owns

/-- What a subscription may reserve runs no loop: a boundary is no element, and a catching element has no envelope. -/
theorem reservable_unlooped (refs : Laws.IL.ReferencesPlaced program) {element : ElementId}
    (reservable : Laws.IL.Reservable program element) : ¬ Loops program element := by
  unfold Loops
  rcases reservable with ⟨host, hosted, envelope, ⟨has, boundary, declared, named⟩⟩ | ⟨found, listed, rfl, ⟨bare, -⟩⟩
  · have none_ := refs.ids.boundaries host hosted envelope has boundary declared
    rw [named] at none_
    simp [none_]
  · simp [element?_member refs.ids listed, bare]

/-- **An open item whose element runs no loop lies near the level**, begun, reserved or an Event Sub-Process's start. With
`reservable_unlooped` it places a boundary's fresh occurrence (`SubscriptionsOps.occur`, `jobOccur`) and a subscription
opened again at its item's site (`reopenComplete`, `reopenBegin`, `reopenCancel`, `reopenCancelBegin`). -/
theorem item_level (formed : WellFormed program s) (lane : LevelLane program s) {item : OpenItem}
    (member : item ∈ itemList s.openItems) (unlooped : ¬ Loops program item.element) :
    OnLevel program s item.element item.scope := by
  obtain ⟨o, inside, -, ⟨element, scope, -⟩⟩ := item_occurrence formed member
  exact element ▸ scope ▸ lane.near inside (.inr (element ▸ unlooped))

/-- `SubscriptionsOps.subscribe*` at a boundary's or an arm's site: the host is no instance, and the subscription's element
is its boundary or the target of its flow. The fields take that the host stands there, and an anchor that need not be the
host. -/
theorem hosted_source {host : Occurrence} (inside : host ∈ s.occurrences) {element : ElementId}
    (known : (host.continuation.body? = none ∨ ¬ Loops program host.element) ∧ Beside program host.element element) :
    LevelSource inv program s element host.scope :=
  ⟨host.element, known.2, .inl (.inl ⟨host, inside, rfl, rfl, known.1⟩)⟩

/-- `HookContract.openBegun` gives the host's half of it: a host whose boundaries open is a body or runs no loop
(`Laws.Step.Opens.hosted`), so it is no instance. -/
theorem host_straight (lane : LevelLane program s) {host : Occurrence} (inside : host ∈ s.occurrences)
    (hosted : host.role = .multiInstanceBody ∨
      ((program.element? host.element).bind (·.envelope?)).bind (·.multiInstance) = none) :
    host.continuation.body? = none ∨ ¬ Loops program host.element :=
  hosted.imp (fun body => (lane.bodies host inside body).2) fun unlooped loops => by rw [Loops, unlooped] at loops; cases loops

/-- `SubscriptionsOps.schedule`: a delivery job stands where its Signal item does. The field does not take that the item's
element is an Event, as `Feature.Subscriptions.trigger` reads it. -/
theorem scheduled_level (formed : WellFormed program s) (lane : LevelLane program s)
    {item : OpenItem} (member : item ∈ itemList s.openItems) (known : ((program.element? item.element).bind (·.event?)).isSome = true) :
    OnLevel program s item.element item.scope :=
  item_level formed lane member fun loops => by
    obtain ⟨⟨header, payload⟩, view⟩ := Option.isSome_iff_exists.mp known
    obtain ⟨element, found, typed⟩ := Option.bind_eq_some_iff.mp view
    rw [Loops, found, Option.bind_some, (Laws.Step.event?_bare typed).2] at loops
    cases loops

/-! ## Occurrences and completions queued -/

/-- `SubscriptionsOps.*Complete`: a fired item's completion by flows its element lists is offered by the item's own
occurrence. -/
theorem fired_offer (formed : WellFormed program s) (holds : inv s) {item : OpenItem}
    (member : item ∈ itemList s.openItems) (occurrences : ∀ o ∈ t.occurrences, o.id = item.id.occurrence → o ∈ s.occurrences)
    (scopes : t.scopes = s.scopes) {leave : Leave}
    (named : ∀ selected, leave = .flows selected → ∀ flow ∈ selected, Laws.Flow.Lists program item.element flow) :
    OfferSource inv program t item.id.occurrence leave := by
  intro selected same flow inside
  obtain ⟨own, present, id, ⟨element, -⟩⟩ := item_occurrence formed member
  refine ⟨s, holds, occurrences, fun _ standing => scopes ▸ standing, fun o stands at_ => ?_⟩
  obtain rfl := Laws.State.nodup_map_eq formed.distinct.occurrences (occurrences o stands at_) present (at_.trans id.symm)
  exact ⟨o, present, rfl, .inl id, .inl (element ▸ named selected same flow inside)⟩

/-- `FlowOps.complete` and `JoinOps.complete`: a gateway or Link offers the flows it leaves by, to itself or to an arrival
parked in its scope occurrence. The fields take `Laws.Flow.LeaveOffered`, whose offering occurrence may be a loop's
instance. -/
theorem arrived_offer (holds : inv s) {x o : Occurrence} (inside : x ∈ s.occurrences) (known : ¬ Loops program x.element)
    (stands : o ∈ s.occurrences) (scope : x.scope = o.scope)
    (distinct : (s.occurrences.map (·.id)).Nodup) {selected : List FlowId}
    (offered : ∀ flow ∈ selected, Laws.Flow.Lists program x.element flow ∨
      (∃ element, program.element? x.element = some element ∧ ∃ link ∈ program.siblings element.header,
        ∃ header payload, link.event? = some (header, payload) ∧ flow ∈ payload.outgoing) ∨
      ∃ waiting ∈ s.slots.parked, waiting.occurrence = x.id ∧ ∃ element,
        (program.target? waiting.flow).bind program.element? = some element ∧ Laws.Flow.Listed element flow) :
    OfferSource inv program s o.id (.flows selected) := by
  intro _ same flow listed
  cases same
  refine ⟨s, holds, fun _ here _ => here, fun _ here => here, fun p present named => ?_⟩
  obtain rfl := Laws.State.nodup_map_eq distinct present stands named
  exact ⟨x, inside, scope, .inr (.inr known), offered flow listed⟩

/-! ## Runs -/

/-- `MultiInstanceOps.runs`: a stored run is of a looping element, and its scope occurrence is one entered for it. The field
takes `Laws.Flow.Anchored`; `Laws.MultiInstance.Entering.source` has the entry, and the hook's loop is its element's. -/
theorem stored_run (formed : WellFormed program s) (lane : LevelLane program s)
    (uncompensated : s.slots.compensation.runs = []) {run : MultiInstanceRun}
    (known : Loops program run.element ∧ Laws.Flow.EntrySource s run.element run.scope none) : RunLies program s run :=
  ⟨known.1, fun _ inside named =>
    entrySource_at (owner := none) lane uncompensated formed.distinct.scopes inside (named.symm ▸ known.2)⟩

end Kernel.Proofs.Former
