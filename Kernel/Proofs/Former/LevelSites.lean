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

/-- An Event Sub-Process's start item stands where the Event Sub-Process is declared (`WellFormed.startsPlaced`), so every
begin its firing queues is one of a declared element, whatever items and occurrences the firing drops first
(`SubscriptionsOps.insideBegin`, `insideStand`, `closeBegin`, `reopenBegin`, `closeCancelBegin`, `reopenCancelBegin`). The
fields take `Laws.Flow.Linked` for `known`, which a flow's target also satisfies. -/
theorem fired_begin (refs : Laws.IL.ReferencesPlaced program) (formed : WellFormed program s) {item : OpenItem}
    (member : item ∈ itemList s.openItems) (site : item.site = .start) {element : ElementId}
    (known : Laws.State.StartsUnder program item.element element) {writes locals : List (String × Value)}
    {inner : Option OccurrenceId} (scopes : t.scopeMap = s.scopeMap) (instances : t.slots.instances = s.slots.instances) :
    BeginSource inv program t { element, scope := item.scope, writes, inner, locals } := by
  obtain ⟨child, inside, starts⟩ := formed.startsPlaced item member site
  have same : element = child.header.id :=
    Option.some.inj ((startsUnder_level refs known).symm.trans (startsUnder_level refs starts))
  have declared : child ∈ t.childrenOf program item.scope := by
    rw [Laws.State.childrenOf_declaredAt]
    simpa only [Laws.State.declaredAt, scopes, instances] using inside
  refine ⟨.inl ⟨rfl, same ▸ declared_source ?_ declared⟩, fun _ none_ => by cases none_⟩
  rw [Laws.State.scopes_congr scopes]
  exact List.mem_map.mp (formed.owned.itemScopes item member)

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
field forgets the phase, so it does not say that the anchor continues into no body, as a counted instance's does. -/
theorem job_begin (formed : WellFormed program s) {item : OpenItem} (member : item ∈ itemList s.openItems)
    (site : item.site = .job) (known : ∀ o ∈ s.occurrences, o.id = item.id.occurrence → o.continuation.body? = none)
    {incoming : Option FlowId} (occurrences : t.occurrences = s.occurrences) :
    BeginSource inv program t { element := item.element, scope := item.scope, incoming } := by
  obtain ⟨o, inside, id, ⟨element, scope, role⟩⟩ := item_occurrence formed member
  refine ⟨.inl ⟨rfl, item.element, .inl rfl, .inl (.inl ⟨o, occurrences ▸ inside, scope, element, known o inside id,
    .inr (.inl ?_)⟩)⟩, fun _ none_ => by cases none_⟩
  rw [role, site, Laws.State.role_job]; simp

/-- `MultiInstanceOps.begin` and `defer`: an instance begins in the scope occurrence just entered for it, which no
occurrence owns. The fields take `Laws.Flow.BeginAnchored`; `Laws.MultiInstance.EnteredFor` has the rest. -/
theorem instance_begin {request : BeginRequest} (bare : Laws.State.names request = [])
    (continued : request.continuation.body?.isSome = true) (known : Loops program request.element ∧ ∃ entry ∈ s.scopes,
      entry.id = request.scope ∧ OfOwn entry request.element ∧ entry.occurrence = none) : BeginSource inv program s request :=
  ⟨.inr (.inl ⟨continued, known⟩), fun id named => by simp [Laws.State.names, named] at bare⟩

/-! ## Subscriptions and reservations -/

/-- An item at a subscription's site is no instance's: its occurrence continues into no body. -/
theorem item_unbodied (formed : WellFormed program s) {item : OpenItem} (member : item ∈ itemList s.openItems)
    (role : item.site.role = .element) (unstaged : item.site ≠ .staged) {o : Occurrence} (inside : o ∈ s.occurrences)
    (named : o.id = item.id.occurrence) (unbegun : o.begun = false) : o.continuation.body? = none := by
  cases into : o.continuation.body? with
  | none => rfl
  | some _ =>
    obtain ⟨body, continues⟩ := Continuation.body?_isSome.mp (by rw [into]; rfl)
    exact absurd (formed.stagedItems o inside ⟨unbegun, (formed.itemRoles item member o inside named).trans role, body, continues⟩
      item member named.symm).1 unstaged

/-- `SubscriptionsOps.subscribe*` at a boundary's or an arm's site: the host has begun there and is no instance, and the
subscription's element is its boundary or the target of its flow. The fields take that the host stands there, and an anchor
that need not be the host. -/
theorem hosted_source {host : Occurrence} (inside : host ∈ s.occurrences) (begun : host.begun = true) {element : ElementId}
    (known : host.continuation.body? = none ∧ Beside program host.element element) :
    LevelSource inv program s element host.scope :=
  ⟨host.element, known.2, .inl (.inl ⟨host, inside, rfl, rfl, known.1, .inl begun⟩)⟩

/-- `HookContract.openBegun` gives the host's half of it: a host whose boundaries open is a body or runs no loop
(`Laws.Step.Opens.hosted`), so it is no instance. -/
theorem host_unbodied (formed : WellFormed program s) (lane : LevelLane program s) {host : Occurrence}
    (inside : host ∈ s.occurrences) (begun : host.begun = true)
    (hosted : host.role = .multiInstanceBody ∨
      ((program.element? host.element).bind (·.envelope?)).bind (·.multiInstance) = none) : host.continuation.body? = none := by
  rcases hosted with body | unlooped
  · exact (lane.bodies host inside body).2
  · obtain ⟨holder, member, named⟩ := List.mem_map.mp (formed.owned.occurrenceScopes host inside)
    rcases lane.begun host inside begun holder member named with ⟨flows, -⟩ | ⟨-, loops, -⟩
    · rw [flows, Continuation.body?_flow]
    · rw [Loops, unlooped] at loops; cases loops

/-- `SubscriptionsOps.subscribe*` at a start's site: the start lies one level below, as the field already says. -/
theorem start_below (refs : ReferencesLevelled program) (formed : WellFormed program s) (placed : PlacedLane program s)
    {element : ElementId} {scope : ScopeOccurrenceId}
    (declared : ∃ child ∈ Laws.State.declaredAt program s scope, Laws.State.StartsUnder program element child.header.id) :
    StartBelow program s element scope := by
  obtain ⟨child, inside, starts⟩ := declared
  rw [← Laws.State.childrenOf_declaredAt] at inside
  exact ⟨child.header.id, starts, childrenOf_level refs formed placed inside⟩

/-- A subscription that opens again at an open item's site lies as the item's own reservation does
(`SubscriptionsOps.reopenComplete`, `reopenBegin`, `reopenCancel`, `reopenCancelBegin`, `follow`), where that is no begun
occurrence. -/
theorem reopened_lies (formed : WellFormed program s) (lane : LevelLane program s) {item : OpenItem}
    (member : item ∈ itemList s.openItems) (role : item.site.role = .element) (unstaged : item.site ≠ .staged)
    (unbegun : Laws.State.Unbegun s item.id.occurrence) :
    LiesAt program s .flow item.element item.scope ∨ StartBelow program s item.element item.scope := by
  obtain ⟨o, inside, named, ⟨element, scope, -⟩⟩ := item_occurrence formed member
  have none_ := item_unbodied formed member role unstaged inside named (unbegun o inside named)
  rw [← element, ← scope]
  exact (lane.reserved o inside (unbegun o inside named)).imp (fun lies => (lies.unbodied none_).lies) (·.2.2)

/-! ## Occurrences and completions queued -/

/-- `SubscriptionsOps.occur` and `jobOccur`: a boundary's fresh occurrence lies where its reservation or its job's anchor
does. The fields do not say at which site the item stands. -/
theorem occurred_source (refs : Laws.IL.ReferencesPlaced program) (formed : WellFormed program s) {item : OpenItem}
    (member : item ∈ itemList s.openItems) (bounded : Laws.IL.BoundaryOf program item.element)
    (known : ∀ o ∈ s.occurrences, o.id = item.id.occurrence → o.continuation.body? = none) :
    LevelSource inv program s item.element item.scope := by
  obtain ⟨o, inside, id, ⟨element, scope, -⟩⟩ := item_occurrence formed member
  refine ⟨item.element, .inl rfl, .inl (.inl ⟨o, inside, scope, element, known o inside id, .inr (.inr ?_)⟩)⟩
  rintro sub ⟨start, listed, same, -⟩
  obtain ⟨host, hosted, envelope, ⟨has, boundary, declared, named⟩⟩ := bounded
  have none_ := refs.ids.boundaries host hosted envelope has boundary declared
  rw [named, ← same, element?_member refs.ids listed] at none_
  cases none_

/-- `SubscriptionsOps.*Complete`: a fired item's completion by flows its element lists is offered by the item's own
occurrence, which is no Event Sub-Process's start. The fields exclude a staged instance's site and not a start's. -/
theorem fired_offer (formed : WellFormed program s) (holds : inv s) {item : OpenItem}
    (member : item ∈ itemList s.openItems) (occurrences : ∀ o ∈ t.occurrences, o.id = item.id.occurrence → o ∈ s.occurrences)
    (scopes : t.scopes = s.scopes) {leave : Leave}
    (named : ∀ selected, leave = .flows selected → ∀ flow ∈ selected, Laws.Flow.Lists program item.element flow)
    (known : ∀ sub, ¬ Laws.State.StartsUnder program item.element sub) :
    OfferSource inv program t item.id.occurrence leave := by
  intro selected same flow inside
  obtain ⟨own, present, id, ⟨element, -⟩⟩ := item_occurrence formed member
  refine ⟨s, holds, occurrences, fun _ standing => scopes ▸ standing, fun o stands at_ => ?_⟩
  obtain rfl := Laws.State.nodup_map_eq formed.distinct.occurrences (occurrences o stands at_) present (at_.trans id.symm)
  exact ⟨⟨o, present, rfl, .inl id, .inl (element ▸ named selected same flow inside)⟩, .inr (.inr (element ▸ known))⟩

/-- `FlowOps.complete` and `JoinOps.complete`: a gateway or Link that has begun offers the flows it leaves by, to itself or to
an arrival parked in its scope occurrence. The fields take `Laws.Flow.LeaveOffered`, whose offering occurrence may be any. -/
theorem arrived_offer (holds : inv s) {x o : Occurrence} (inside : x ∈ s.occurrences) (begun : x.begun = true)
    (known : ¬ Loops program x.element) (stands : o ∈ s.occurrences) (settled : o.begun = true) (scope : x.scope = o.scope)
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
  exact ⟨⟨x, inside, scope, .inr ⟨begun, known⟩, offered flow listed⟩, .inl settled⟩

/-! ## Raises -/

/-- `WorkOps.raise`: an effect's business Error is raised from the occurrence its item waits for, which has begun
(`WellFormed.worked`). -/
theorem effect_raise (formed : WellFormed program s) {item : OpenItem} (member : item ∈ itemList s.openItems)
    (effect : item.kind.view.effect.isSome = true) {origin : Origin} (element : origin.element = item.element)
    (scope : origin.scope = item.scope) : RaiseSource s origin := fun _ => by
  obtain ⟨o, inside, id, ⟨element', scope', -⟩⟩ := item_occurrence formed member
  refine ⟨o, inside, formed.worked item member (.inl fun awaits => ?_) o inside id, element'.trans element.symm,
    scope'.trans scope.symm⟩
  rw [awaits.1] at effect; cases effect

/-- A raise that bears no host owes the lane nothing: a throw's (`PropagationOps.raise`), a take listener's
(`Laws.Listeners.ListenersOps.raiseTaken`). -/
theorem hostless_raise {origin : Origin} (hostless : origin.host = none) : RaiseSource s origin := fun hosted => by
  rw [hostless] at hosted; cases hosted

/-! ## Runs -/

/-- `MultiInstanceOps.runs`, `record` and `standAfter`: a stored run's scope occurrence is one entered for its element, or the
run stood already. The fields take `Laws.Flow.Anchored`; `Laws.MultiInstance.Entering.source` has this. -/
theorem stored_run (formed : WellFormed program s) (lane : LevelLane program s)
    (uncompensated : s.slots.compensation.runs = []) {run : MultiInstanceRun}
    (known : Laws.Flow.EntrySource s run.element run.scope none) :
    ∀ holder ∈ s.scopes, holder.id = run.scope → OfOwn holder run.element := fun holder inside named => by
  rw [← named] at known
  exact entrySource_at (owner := none) lane uncompensated formed.distinct.scopes inside known

end Kernel.Proofs.Former
