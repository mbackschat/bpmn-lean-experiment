module

public import Kernel.Laws.State.Keeps

/-! # Laws of the kernel state: what opening an item keeps

That opening an open item keeps `WellFormed` (`Kernel.Laws.State.Keeps`' contract, for this one family): the item
counter's bump, an item added under the conditions its opener establishes (`addItem_wellFormed`), and through it a wait
for a begun occurrence (`State.openItem`), a subscription on a fresh reservation (`State.openSubscription`) and the jobs
an asynchronous continuation or a staged Multi-Instance instance opens. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

variable {program : Program}

open Kernel

/-- Counting up an occurrence's item ordinal keeps a state well-formed: every counter only grows. -/
theorem bumpItem_wellFormed {s : State} (formed : WellFormed program s) (occurrence : OccurrenceId) :
    WellFormed program
      { s with itemOrdinals := s.itemOrdinals.insert occurrence (s.itemOrdinals.getD occurrence 0 + 1) } :=
  formed.narrow {
      scopeMap := rfl, scopeOrdinals := rfl, occurrenceMap := rfl, activations := rfl, occurrenceOrdinals := rfl,
      instances := fun _ => by apply instanceOf_congr <;> rfl, recorded := id,
      items := ⟨fun _ _ h => h, fun o => getD_bump s.itemOrdinals occurrence o⟩, tokens := .refl _, signals := .refl _,
      starts := fun _ => id, slots := .same rfl, issued := rfl, issuing := rfl, issueNext := rfl } rfl
    formed.startedOnce (formed.busy.frame rfl (busyScopes_congr rfl rfl rfl rfl rfl)) formed.busyCompact (formed.reach.kept rfl rfl rfl rfl rfl rfl)

/-- An item added under an issued key no open item has, waiting for an occurrence that stands in its own scope
occurrence and hanging, if at all, on a begun occurrence there, keeps a state well-formed when nothing queued begins
what it waits for, an item already waiting for that occurrence waits for a begun one, and the item, attached or of a
start Event, waits for an unbegun one. -/
theorem addItem_wellFormed {s : State} (formed : WellFormed program s) {item : OpenItem} {occurrence : Occurrence}
    (fresh : ∀ other ∈ itemList s.openItems, other.id ≠ item.id) (issued : ItemIssued s item.id)
    (waits : ∃ occurrence ∈ s.occurrences, occurrence.id = item.id.occurrence ∧ occurrence.element = item.element ∧
      occurrence.scope = item.scope)
    (hangs : ∀ host, item.attachedTo = some host → ∃ occurrence ∈ s.occurrences, occurrence.id = host ∧
      occurrence.begun = true ∧ occurrence.scope = item.scope)
    (apart : ∀ other ∈ itemList s.openItems, other.id.occurrence = item.id.occurrence → ∀ occurrence ∈ s.occurrences,
      occurrence.id = item.id.occurrence → occurrence.begun = true)
    (unnamed : ∀ request, Queued s request → item.id.occurrence ∉ names request)
    (reserved : item.attachedTo.isSome = true → Unbegun s item.id.occurrence)
    (typed : ((program.element? item.element).bind (·.start?)).isSome = true → Unbegun s item.id.occurrence ∧
      (∀ leave writes rule, Signal.complete item.id.occurrence leave writes rule ∉ allSignals s) ∧ AwaitsTrigger item.kind)
    (working : WaitsBegun item → ∀ occurrence ∈ s.occurrences, occurrence.id = item.id.occurrence →
      occurrence.begun = true)
    (roled : ∀ occurrence ∈ s.occurrences, occurrence.id = item.id.occurrence → occurrence.role = item.site.role)
    (sited : Sited program item.kind item.element ∧ (∀ job, item.kind.view.job = some job → ∀ occurrence ∈ s.occurrences,
      occurrence.id = item.id.occurrence → occurrence.begun = false ∧ occurrence.role = item.site.role ∧
        job.phase.Stands program occurrence.element (jobPlace occurrence)) ∧
      (item.kind.view.timer.isSome = true → TimerStands program item.site item.element) ∧ SiteFits program item.site item.kind item.element)
    (staged : ∀ occurrence ∈ s.occurrences, occurrence.id = item.id.occurrence → StagedInstance occurrence →
      item.site = .staged)
    (positioned : ∀ unit index, item.position = .fresh unit index → s.issued[Issue.fresh unit index]? = some .position)
    (committed : item.id.ordinal.isFresh = false → item.position.isFresh = false ∧
      ∀ host, item.attachedTo = some host → host.ordinal.isFresh = false)
    (unfired : ∀ fired, Signal.fire item.id fired ∉ allSignals s)
    (placed : item.site = .start → ∃ child ∈ declaredAt program s item.scope,
      StartsUnder program item.element child.header.id := by intro site; cases site) :
    WellFormed program (s.putItem item occurrence) := by
  have members : ∀ found ∈ itemList (s.putItem item occurrence).openItems,
      found ∈ itemList s.openItems ∨ found = item := fun found inside => by
    rw [putItem_eq] at inside
    exact ((mem_itemList_insert_fresh formed.distinct.items fun old member => fresh old (member)).mp
      (inside)).imp_left id
  have instances : ∀ x, State.instanceOf (s.putItem item occurrence) x = s.instanceOf x :=
    instanceOf_congr (by rw [putItem_eq]) (by rw [putItem_eq])
  have keys : key (s.putItem item occurrence) = key s := funext fun _ => key_congr (instances _)
  -- An item sharing what another waits for, either attached, makes that occurrence begun, so no reservation.
  have shared : ∀ first ∈ itemList (s.putItem item occurrence).openItems,
      ∀ second ∈ itemList (s.putItem item occurrence).openItems, first ≠ second →
      first.id.occurrence = second.id.occurrence → ∀ occurrence ∈ s.occurrences, occurrence.id = first.id.occurrence →
        occurrence.begun = false → first.attachedTo.isSome = true → False := by
    intro first firstIn second secondIn differ same occurrence present named unbegun attached
    rcases members first firstIn with firstOld | rfl <;> rcases members second secondIn with secondOld | rfl
    · exact differ (formed.claimed.attached first firstOld attached ⟨occurrence, present, named, unbegun⟩ second
        secondOld same.symm).symm
    · simp [apart first firstOld same occurrence present (named.trans same)] at unbegun
    · simp [apart second secondOld same.symm occurrence present named] at unbegun
    · exact differ rfl
  have busy := putItem_busy formed.busy formed.distinct.items item occurrence
  have busyCompact := putItem_busyCompact formed.busyCompact item occurrence
  have reach := putItem_reach formed.reach formed.distinct.items item occurrence
  rw [putItem_eq] at members instances keys shared busy busyCompact reach ⊢
  refine ⟨?issued, ?distinct, formed.startedOnce, formed.activations.congr rfl,
    by unfold ReservationsUnstarted; rw [keys]; exact formed.reservations, ?owned, ?rooted,
    formed.failure,
    ⟨formed.queue.ends, formed.queue.completes,
      formed.queue.compensates,
      fun raised origin queued => (formed.queue.cancels raised origin queued).keep (.of_same rfl rfl (.refl _)) (fun _ => id) fun _ _ stands => ⟨stands, by apply instanceOf_congr <;> rfl⟩,
      fun id fired queued => (formed.queue.fires id fired queued).imp_left fun sound =>
        sound.keep (fun _ _ held => held) fun found inside named => by
          rcases members found inside with old | rfl
          · exact .inl old
          · exact absurd (named ▸ queued) (unfired fired)⟩, formed.counted,
    by unfold OccurrencesCounted; rw [keys]; exact formed.occurrencesCounted, formed.ownedBelow, ?claimed,
    formed.settled.transport (.same rfl) (.refl _) (.refl _) (fun _ member _ => .inl member) (fun _ queued => queued)
      (fun _ member => member) (fun _ member => .inl member), ?attachedReserved, ?typed, ?worked, formed.roles,
    formed.raises.same rfl rfl rfl rfl rfl rfl, formed.bodyRoles, ?itemRoles, formed.issuer.same rfl rfl rfl rfl, busy, busyCompact, ⟨formed.indexes.tokensIn, formed.indexes.calledIn, formed.indexes.offerRounds⟩, formed.tokensIn, formed.owners, formed.attached.put item, formed.elements.put item, formed.holders, formed.registryCompact,
    formed.retainedIn, formed.resumes, reach, formed.called, (by unfold RefsIndexed; rw [keys]; exact formed.refs), formed.triggers, formed.parkedTargets, formed.parkedArrived, formed.parkedIndexed, formed.rounds, formed.queues,
    formed.covered.putItem formed.distinct.items fresh positioned committed rfl, ?sited, formed.innerStarted, ?stagedItems,
    formed.startsPlaced.extend rfl rfl fun found inside => (members found inside).imp id fun same => by subst same; exact placed,
    formed.instancesStand.congr rfl rfl, formed.exits.same rfl rfl rfl, formed.resumesEvent.same rfl rfl⟩
  case stagedItems =>
    intro occurrence present holds found inside named
    have unbegun : occurrence.begun = false := holds.1
    rcases members found inside with old | rfl
    · obtain ⟨site, single⟩ := formed.stagedItems occurrence present holds found old named
      refine ⟨site, fun other otherIn same => ?_⟩
      rcases members other otherIn with older | rfl
      · exact single other older same
      · simp [apart found old (named.trans same.symm) occurrence present same.symm] at unbegun
    · refine ⟨staged occurrence present named.symm holds, fun other otherIn same => ?_⟩
      rcases members other otherIn with older | rfl
      · simp [apart other older (same.trans named.symm) occurrence present named.symm] at unbegun
      · rfl
  case sited =>
    intro found inside
    rcases members found inside with old | rfl
    · exact formed.sited found old
    · exact sited
  case itemRoles =>
    intro found inside
    rcases members found inside with old | rfl
    · exact formed.itemRoles found old
    · exact roled
  case worked =>
    intro found inside
    rcases members found inside with old | rfl
    · exact formed.worked found old
    · exact working
  case attachedReserved =>
    intro found inside attached
    rcases members found inside with old | rfl
    · exact formed.attachedReserved found old attached
    · exact reserved attached
  case typed =>
    intro found inside started
    -- An item already waiting for what the new one waits for waits for a begun occurrence, so for no start's.
    obtain ⟨occurrence, present, named, _⟩ := waits
    have begunShared : ∀ other ∈ itemList s.openItems, other.id.occurrence = item.id.occurrence → Unbegun s item.id.occurrence → False :=
      fun other old same unbegun => by
        have := unbegun occurrence present named
        simp [apart other old same occurrence present named] at this
    rcases members found inside with old | rfl
    · obtain ⟨unbegun, alone, uncompleted, trigger⟩ := formed.typed found old started
      refine ⟨unbegun, fun other held same => ?_, uncompleted, trigger⟩
      rcases members other held with otherOld | rfl
      · exact alone other otherOld same
      · exact (begunShared found old same.symm (same ▸ unbegun)).elim
    · obtain ⟨unbegun, uncompleted, trigger⟩ := typed started
      refine ⟨unbegun, fun other held same => ?_, uncompleted, trigger⟩
      rcases members other held with otherOld | rfl
      · exact (begunShared other otherOld same unbegun).elim
      · rfl
  case issued =>
    refine ⟨formed.issued.occurrences, fun found inside => ?_, formed.issued.scopes, formed.issued.positions,
    formed.issued.occurrencePositions,
      formed.issued.namesKept (fun _ member => member) (.of_eq rfl), formed.issued.slotsKept rfl⟩
    rcases members found inside with old | rfl
    · exact formed.issued.items found old
    · exact issued
  case distinct =>
    refine ⟨formed.distinct.occurrencesKeyed, ?_, formed.distinct.scopesKeyed, keys ▸ formed.distinct.keys⟩
    exact keyedBy_insert formed.distinct.items item
  case owned =>
    obtain ⟨occurrence, present, named, same⟩ := waits
    refine { formed.owned with
      itemScopes := fun found inside => ?_, itemOccurrences := fun found inside => ?_, attachments := fun found inside => ?_ }
    · rcases members found inside with old | rfl
      · exact formed.owned.itemScopes found old
      · exact same.2 ▸ formed.owned.occurrenceScopes occurrence present
    · rcases members found inside with old | rfl
      · exact formed.owned.itemOccurrences found old
      · exact ⟨occurrence, present, named, same⟩
    · rcases members found inside with old | rfl
      · exact formed.owned.attachments found old
      · exact hangs
  case rooted =>
    exact ⟨formed.rooted.1, formed.rooted.2.1, fun scope inside =>
      Within.congr (s := s) (by rfl) (formed.rooted.2.2 scope inside)⟩
  case claimed =>
    refine ⟨fun found inside attached reserved other held same => ?_, fun request queued => ?_,
      formed.claimed.signalsApart, formed.claimed.tokensApart, formed.claimed.queuesApart, formed.claimed.uncompleted,
      formed.claimed.scopesIssued, formed.claimed.innerPlaced⟩
    · obtain ⟨occurrence, present, named, unbegun⟩ := reserved
      exact Classical.byContradiction fun differ =>
        shared found inside other held (Ne.symm differ) same.symm occurrence present named unbegun attached
    · obtain ⟨nodup, beginnable⟩ := formed.claimed.named request queued
      refine ⟨nodup, fun id named => ?_⟩
      obtain ⟨⟨issuedBelow, facts⟩, fits⟩ := beginnable id named
      refine ⟨⟨issuedBelow, fun found present same => ?_⟩, fits⟩
      obtain ⟨unbegun, free, instance_, unjob⟩ := facts found present same
      refine ⟨unbegun, fun waiting inside => ?_, fun stands => by
        rw [instances, instances]
        exact instance_ stands, unjob⟩
      rcases members waiting inside with old | rfl
      · exact free waiting old
      · refine ⟨fun equal => unnamed request queued (equal ▸ named), fun hung => ?_⟩
        obtain ⟨host, hostIn, hostNamed, begun⟩ := hangs id hung
        have := nodup_map_eq formed.distinct.occurrences hostIn present (hostNamed.trans same.symm)
        subst this
        simp [begun.1] at unbegun

/-- The running unit's next issue, tabled for an item of `occurrence`, keys no open item and is an issued item key
(DC12): every open item's fresh key is tabled already, and the issuer's next issue is not. -/
theorem nextItem_issued {s : State} (formed : WellFormed program s) (occurrence : OccurrenceId) (role : ItemRole) :
    (∀ other ∈ itemList s.openItems, other.id ≠ ⟨occurrence, role, .fresh s.issuing s.issueNext⟩) ∧
      ItemIssued { s with issueNext := s.issueNext + 1
                          issued := s.issued.insert (.fresh s.issuing s.issueNext) (.item occurrence) }
        ⟨occurrence, role, .fresh s.issuing s.issueNext⟩ := by
  refine ⟨fun other inside same => ?_, fun _ named => by simp at named, fun _ _ named => by simp at named,
    fun unit index named => ?_⟩
  · have tabled := (formed.issued.items other inside).2.2 s.issuing s.issueNext (by rw [same])
    rw [formed.issuer.next] at tabled
    simp at tabled
  · obtain ⟨rfl, rfl⟩ := Issue.fresh.inj named.symm
    simp

/-- No queued firing names the running unit's next issue: a queued firing's fresh key is tabled (`FireSound`), and the
issuer's next issue is not. -/
theorem nextItem_unfired {s : State} (formed : WellFormed program s) (occurrence : OccurrenceId) (role : ItemRole)
    (fired : Fired) : Signal.fire ⟨occurrence, role, .fresh s.issuing s.issueNext⟩ fired ∉ allSignals s := fun queued => by
  have tabled := (formed.queue.fires _ fired queued).1.1 s.issuing s.issueNext rfl
  rw [formed.issuer.next] at tabled
  simp at tabled

/-- **Multiplicity of an opened item** (K0.14): an item opened under the running unit's next issue adds one open item,
whose key no open item holds (`nextItem_issued`). -/
theorem openItem_size {s : State} (formed : WellFormed program s) (kind : OpenKind) (occurrence : Occurrence) :
    (s.openItem kind occurrence).openItems.size = s.openItems.size + 1 := by
  rw [openItem_eq, putItem_eq]
  have positioned := issue_wellFormed formed .position nofun
  exact Keyed.size_insert_fresh (formed.distinct.items.absent (nextItem_issued positioned occurrence.id .wait).1)

/-- **Multiplicity of an opened subscription** (K0.14): a subscription opened in a scope occurrence that stands adds one
open item and one occurrence, its reservation (`Reserves.size`), whose key no open item names. -/
theorem openSubscription_size {s : State} (formed : WellFormed program s) (kind : OpenKind) (element : ElementId)
    {scope : ScopeOccurrenceId} (stands : scope ∈ scopeIds s) (site : ItemSite) :
    (s.openSubscription kind element scope site).1.openItems.size = s.openItems.size + 1 ∧
      (s.openSubscription kind element scope site).1.occurrenceMap.size = s.occurrenceMap.size + 1 := by
  rw [openSubscription_eq, putItem_eq]
  have reserves := reserve_reserves s element scope site.role
  generalize s.reserve element scope site.role = pair at reserves ⊢
  obtain ⟨t, reservation⟩ := pair
  dsimp only at reserves ⊢
  refine ⟨?_, reserves.size formed stands⟩
  have fresh : ¬ OccurrenceIssued s reservation.id := reserves.fresh formed.issuer (reserves.placed ▸ stands)
  rw [reserves.itemMap.1]
  refine Keyed.size_insert_fresh (formed.distinct.items.absent fun other inside same => ?_)
  obtain ⟨waited, present, named, _⟩ := formed.owned.itemOccurrences other inside
  have occurrence : waited.id = reservation.id := named.trans (congrArg ItemKey.occurrence same)
  exact fresh (occurrence ▸ formed.issued.occurrences waited present)

/-- An item opened under the running unit's next issue for a begun occurrence that stands, of an element the program declares no start
Event, keeps a state well-formed: it holds no reservation, so nothing queued begins what it waits for, and, standing
where its kind says, it is no job, whose anchor is unbegun. -/
theorem openItem_wellFormed {s : State} (formed : WellFormed program s) (kind : OpenKind) {occurrence : Occurrence}
    (member : occurrence ∈ s.occurrences) (begun : occurrence.begun = true)
    (unstarted : (program.element? occurrence.element).bind (·.start?) = none) (role : occurrence.role = .element)
    (sited : Sited program kind occurrence.element) (unjobbed : kind.view.job = none)
    (fits : Subscribed kind → ((program.element? occurrence.element).bind (·.activity?)).isSome = true ∨
      Declares program .wait occurrence.element)
    (timed : kind.view.timer.isSome = true → Laws.IL.Reservable program occurrence.element := by simp) :
    WellFormed program (s.openItem kind occurrence) := by
  rw [openItem_eq]
  -- The item's kind is the one a wait created under its definition's suspension takes, which keeps these premises.
  obtain ⟨sited, unjobbed, subscribed, timer⟩ := created_unjobbed (s.definitionSuspended occurrence.scope) sited unjobbed
  have fits := fun held => fits (subscribed held)
  have timed := fun held => timed (timer held)
  generalize kind.created (s.definitionSuspended occurrence.scope) occurrence.element = kind at sited unjobbed fits timed
  have positioned := issue_wellFormed formed .position nofun
  have counted := issue_wellFormed positioned (.item occurrence.id) nofun
  have next := nextItem_issued positioned occurrence.id .wait
  refine addItem_wellFormed (item :=
      { id := ⟨occurrence.id, .wait, .fresh s.issuing (s.issueNext + 1)⟩, position := .fresh s.issuing s.issueNext, kind,
        element := occurrence.element, scope := occurrence.scope })
    (positioned := fun _ _ same => by
      obtain ⟨rfl, rfl⟩ := Issue.fresh.inj same.symm
      rw [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_insert_self]
      simp)
    (committed := fun committed => absurd committed (by simp only [isFresh_fresh, Bool.true_eq_false, not_false_eq_true]))
    (unfired := nextItem_unfired positioned occurrence.id .wait) counted next.1 next.2
    ⟨occurrence, member, rfl, rfl, rfl⟩ (fun _ hung => by simp at hung)
    (fun _ _ _ found present same => by rw [nodup_map_eq formed.distinct.occurrences present member same]; exact begun)
    (begun_unnamed formed member begun) (fun attached => by simp at attached)
    (fun started => by simp [unstarted] at started)
    (fun _ found present same => by rw [nodup_map_eq formed.distinct.occurrences present member same]; exact begun)
    (fun found present same => by rw [nodup_map_eq formed.distinct.occurrences present member same, role]; exact role_wait.symm)
    ⟨sited, fun _ found => by simp only [unjobbed, reduceCtorEq] at found, fun timer => .inl ⟨role_wait, timed timer⟩, unjobbed, fits⟩
    (fun found present same holds => by
      rw [nodup_map_eq formed.distinct.occurrences present member same] at holds
      simp [StagedInstance, begun] at holds)

/-- Where a job anchored on a fresh reservation stands. -/
theorem Reserves.jobPlace {before after : State} {element : ElementId} {scope : ScopeOccurrenceId} {reserved : Occurrence}
    {counter : ActivationRole} {continuation : Continuation} {released : Option FlowSource}
    (reserves : Reserves before after element scope reserved counter continuation released) : Laws.State.jobPlace reserved =
      placeFor counter continuation scope := by
  rw [Laws.State.jobPlace, reserves.role, reserves.continued, reserves.placed]

/-- A subscription opened in a scope occurrence that stands, hanging, if at all, on a begun occurrence there, keeps a
state well-formed: its reservation is fresh, so no item and nothing queued names it. -/
theorem openSubscription_wellFormed {s : State} (formed : WellFormed program s) (kind : OpenKind) (element : ElementId)
    {scope : ScopeOccurrenceId} (stands : scope ∈ scopeIds s) {site : ItemSite}
    (hangs : ∀ id, site.host? = some id → ∃ occurrence ∈ s.occurrences, occurrence.id = id ∧ occurrence.begun = true ∧
      occurrence.scope = scope)
    (waits : AwaitsTrigger kind) (sited : Sited program kind element)
    (jobStands : ∀ job, kind.view.job = some job → job.phase.Stands program element (placeFor site.role .flow scope))
    (timedRole : kind.view.timer.isSome = true → TimerStands program site element := by simp)
    (fits : SiteFits program site kind element)
    (unwaited : site = .wait → kind.view.signal = none := by intro; simp)
    (placed : site = .start → ∃ child ∈ declaredAt program s scope,
      StartsUnder program element child.header.id := by intro site; cases site)
    (released : Option FlowSource := none)
    (numbered : ∀ source, released = some source → ∀ unit index, source.activation = .fresh unit index →
      ∃ slot, s.issued[Issue.fresh unit index]? = some (.activation slot) := by intro _ named; cases named) :
    WellFormed program (s.openSubscription kind element scope site released).1 := by
  rw [openSubscription_eq s kind element scope site released]
  -- The item's kind is the one a job created under its definition's suspension takes, which keeps these premises.
  obtain ⟨waits, sited, timedRole, ⟨jobStands, fits⟩⟩ := created_premises (s.definitionSuspended scope) waits sited timedRole jobStands fits
  have unwaited := fun waited => created_unsignalled (s.definitionSuspended scope) element (unwaited waited)
  generalize kind.created (s.definitionSuspended scope) element = kind at waits sited timedRole jobStands fits unwaited
  have reserves := reserve_reserves s element scope site.role .flow released
  have unbodied : site.role ≠ .multiInstanceBody := role_ne_body site
  obtain ⟨reserved, unnamed⟩ := reserves.wellFormed formed .flow stands (reserves.busy formed.busy formed.distinct.occurrencesKeyed) (reserves.busyCompact formed.busyCompact)
    (reserves.reach formed.reach) (reserve_refs formed.refs element scope site.role .flow released) (fun _ => role_cases site)
    unbodied numbered
  generalize s.reserve element scope site.role .flow released = pair at reserves reserved unnamed
  obtain ⟨t, reservation⟩ := pair
  dsimp only at reserves reserved unnamed ⊢
  have positioned := issue_wellFormed reserved .position nofun
  have counted := issue_wellFormed positioned (.item reservation.id) nofun
  have next := nextItem_issued positioned reservation.id .subscription
  have fresh : ¬ OccurrenceIssued s reservation.id := reserves.fresh formed.issuer (reserves.placed ▸ stands)
  have above : ∀ other ∈ itemList t.openItems, other.id.occurrence ≠ reservation.id := fun other inside same => by
    obtain ⟨waited, present, named, _⟩ := formed.owned.itemOccurrences other (reserves.items ▸ inside)
    exact fresh (by rw [← same, ← named]; exact formed.issued.occurrences waited present)
  have unbegun : Unbegun t reservation.id := fun occurrence present named => by
    rcases reserves.mem_occurrences present with old | new
    · exact absurd (named ▸ formed.issued.occurrences occurrence old) fresh
    · rw [new]
      exact reserves.unbegun
  refine addItem_wellFormed (item :=
      { id := ⟨reservation.id, .subscription, .fresh t.issuing (t.issueNext + 1)⟩, position := .fresh t.issuing t.issueNext,
        kind, element, scope, site })
    (placed := fun started => (placed started).imp fun _ held =>
      ⟨declaredAt_kept (by exact reserves.scopeMap) (by exact congrArg (·.instances) reserves.slots) held.1, held.2⟩)
    (positioned := fun _ _ same => by
      obtain ⟨rfl, rfl⟩ := Issue.fresh.inj same.symm
      rw [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_insert_self]
      simp)
    (committed := fun committed => absurd committed (by simp only [isFresh_fresh, Bool.true_eq_false, not_false_eq_true]))
    (unfired := nextItem_unfired positioned reservation.id .subscription) counted next.1 next.2
    ⟨reservation, reserves.reserved_mem formed.distinct.occurrencesKeyed
      (fun other inside same => fresh (same ▸ formed.issued.occurrences other inside)), rfl, reserves.kind, reserves.placed⟩ (fun id hung => ?_)
    (fun other inside same => absurd same (above other (items_same inside rfl))) unnamed (fun _ => unbegun)
    (fun _ => ⟨unbegun, fun leave writes rule queued =>
      absurd (formed.queue.completes reservation.id leave writes rule (reserves.signals ▸ queued)).1 fresh, waits⟩)
    (fun working => working.elim (absurd waits) fun ⟨waited, signalled⟩ => by simp [unwaited waited] at signalled) (fun found present same => ?_)
    ⟨sited, fun job found occurrence present named => ?_, timedRole, fits⟩ (fun found present named holds => ?_)
  · obtain ⟨occurrence, present, rest⟩ := hangs id (by simpa using hung)
    exact ⟨occurrence, reserves.mem_of present, rest⟩
  -- What the subscription waits for is its fresh reservation, numbered under its element's counter.
  rcases reserves.mem_occurrences present with old | new
  · simp only at same
    exact absurd (same ▸ formed.issued.occurrences found old) fresh
  · rw [new]
    exact reserves.role
  -- A job's anchor is the fresh reservation, unbegun on the counter the subscription names.
  · rcases reserves.mem_occurrences present with old | new
    · simp only at named
      exact absurd (named ▸ formed.issued.occurrences occurrence old) fresh
    · rw [new, reserves.jobPlace, reserves.kind]
      exact ⟨reserves.unbegun, reserves.role, jobStands job found⟩
  -- The fresh reservation continues by its flows, so it is no staged instance.
  · rcases reserves.mem_occurrences present with old | new
    · simp only at named
      exact absurd (named ▸ formed.issued.occurrences found old) fresh
    · rw [new] at holds
      exact (not_stagedInstance_flow reserves.continued holds).elim

/-- An asynchronous continuation's job opened where its phase stands (`JobPhase.Stands`), on an anchor continuing by its
flows in a scope occurrence that stands, keeps a state well-formed; a Signal delivery job stands at its own site. -/
theorem openJob_wellFormed {s : State} (formed : WellFormed program s) (detail : JobDetail) (element : ElementId)
    {scope : ScopeOccurrenceId} (stands : scope ∈ scopeIds s)
    (placed : detail.phase.Stands program element (placeFor .job .flow scope)) (undelivered : detail.phase ≠ .delivery)
    (released : Option FlowSource := none)
    (numbered : ∀ source, released = some source → ∀ unit index, source.activation = .fresh unit index →
      ∃ slot, s.issued[Issue.fresh unit index]? = some (.activation slot) := by intro _ named; cases named) :
    WellFormed program (s.openSubscription (.job detail) element scope .job released).1 :=
  openSubscription_wellFormed formed _ element stands (site := .job) (fun _ none => by simp at none) (job_awaits _) (job_sited _ _)
    (fun _ found => by rw [job_view] at found; cases found; rw [role_job]; exact placed) (fits := ⟨_, rfl, undelivered⟩)
    (released := released) (numbered := numbered)

/-- A Multi-Instance instance staged behind its job (R-01) in a scope occurrence that stands keeps a state
well-formed: its reservation is fresh, continues into the issued body `body`, and carries only its job. -/
theorem openInstanceJob_wellFormed {s : State} (formed : WellFormed program s) (dueMs : Nat) (priority : Option Int) (element : ElementId)
    {scope : ScopeOccurrenceId} (stands : scope ∈ scopeIds s) {body : OccurrenceId} (issuedBody : OccurrenceIssued s body)
    (looping : program.stagesInstances element = true)
    (unstarted : ((program.element? element).bind (·.start?)).isSome = false) :
    WellFormed program (s.openInstanceJob dueMs priority element scope body).1 := by
  rw [openInstanceJob_eq s dueMs priority element scope body]
  obtain ⟨made, created, phase⟩ := created_job_kind (s.definitionSuspended scope) element { phase := .staged, dueMs, priority }
  rw [created]
  have reserves := reserve_reserves s element scope .element (.multiInstance body)
  obtain ⟨reserved, unnamed⟩ := reserves.wellFormed formed ⟨fun _ same => by cases same; exact issuedBody, nofun⟩ stands
    (reserves.busy formed.busy formed.distinct.occurrencesKeyed) (reserves.busyCompact formed.busyCompact) (reserves.reach formed.reach)
    (reserve_refs formed.refs element scope .element (.multiInstance body)) (fun _ => .inl rfl) nofun
  generalize s.reserve element scope .element (.multiInstance body) = pair at reserves reserved unnamed
  obtain ⟨t, reservation⟩ := pair
  dsimp only at reserves reserved unnamed ⊢
  have positioned := issue_wellFormed reserved .position nofun
  have counted := issue_wellFormed positioned (.item reservation.id) nofun
  have next := nextItem_issued positioned reservation.id .subscription
  have fresh : ¬ OccurrenceIssued s reservation.id := reserves.fresh formed.issuer (reserves.placed ▸ stands)
  have above : ∀ other ∈ itemList t.openItems, other.id.occurrence ≠ reservation.id := fun other inside same => by
    obtain ⟨waited, present, named, _⟩ := formed.owned.itemOccurrences other (reserves.items ▸ inside)
    exact fresh (by rw [← same, ← named]; exact formed.issued.occurrences waited present)
  have unbegun : Unbegun t reservation.id := fun occurrence present named => by
    rcases reserves.mem_occurrences present with old | new
    · exact absurd (named ▸ formed.issued.occurrences occurrence old) fresh
    · rw [new]
      exact reserves.unbegun
  have waits := job_awaits made
  refine addItem_wellFormed (item :=
      { id := ⟨reservation.id, .subscription, .fresh t.issuing (t.issueNext + 1)⟩, position := .fresh t.issuing t.issueNext,
        kind := .job made, element, scope, site := .staged })
    (positioned := fun _ _ same => by
      obtain ⟨rfl, rfl⟩ := Issue.fresh.inj same.symm
      rw [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_insert_self]
      simp)
    (committed := fun committed => absurd committed (by simp only [isFresh_fresh, Bool.true_eq_false, not_false_eq_true]))
    (unfired := nextItem_unfired positioned reservation.id .subscription) counted next.1 next.2
    ⟨reservation, reserves.reserved_mem formed.distinct.occurrencesKeyed
      (fun other inside same => fresh (same ▸ formed.issued.occurrences other inside)), rfl, reserves.kind, reserves.placed⟩
    (fun _ hung => by simp at hung)
    (fun other inside same => absurd same (above other (items_same inside rfl))) unnamed (fun attached => by simp at attached)
    (fun started => by simp [unstarted] at started) (fun working => working.elim (absurd waits) fun waited => by simp at waited) (fun found present same => ?_)
    ⟨job_sited _ _, fun job found occurrence present named => ?_, fun timed => by simp at timed, _, rfl, phase⟩
    (fun _ _ _ _ => rfl)
  -- The staged reservation is fresh and numbered on its element's counter.
  · rcases reserves.mem_occurrences present with old | new
    · simp only at same
      exact absurd (same ▸ formed.issued.occurrences found old) fresh
    · rw [new]
      exact reserves.role.trans role_staged.symm
  -- The job's anchor is the fresh reservation: unbegun, on its element's counter, continuing into its body.
  · rw [job_view] at found
    cases found
    rcases reserves.mem_occurrences present with old | new
    · simp only at named
      exact absurd (named ▸ formed.issued.occurrences occurrence old) fresh
    · rw [new, reserves.jobPlace, reserves.kind]
      rw [phase]
      exact ⟨reserves.unbegun, reserves.role.trans role_staged.symm, stands_staged.mpr ⟨rfl, by simp [placeFor], looping, unstarted⟩⟩

/-- A staged instance (R-01) keeps what has settled: its reservation is fresh and unbegun, and it queues nothing. -/
theorem openInstanceJob_settled {s : State} (formed : WellFormed program s) (dueMs : Nat) (priority : Option Int) (element : ElementId)
    {scope : ScopeOccurrenceId} (stands : scope ∈ scopeIds s) (body : OccurrenceId) {id : OccurrenceId}
    (settled : Settled s id) : Settled (s.openInstanceJob dueMs priority element scope body).1 id := by
  rw [openInstanceJob_eq s dueMs priority element scope body, putItem_eq]
  have reserves := reserve_reserves s element scope .element (.multiInstance body)
  have fresh : ¬ OccurrenceIssued s (s.reserve element scope .element (.multiInstance body)).2.id :=
    reserves.fresh formed.issuer (by rw [reserves.placed]; exact stands)
  refine settled.transport ((reserves.occurrenceGrows formed.issuer).trans
      (.of_same rfl rfl rfl (TableGrows.insert_insert (reserves.issuer formed.issuer) rfl)))
    (fun occurrence present _ => ?_) fun request queued =>
      queued.shrink (fun _ member => reserves.signals ▸ member) (fun _ member => reserves.tokens ▸ member)
  rcases reserves.mem_occurrences present with old | new
  · exact .inl old
  · rw [new]; exact .inr fresh

/-- An open item stays open, under its own key, when a subscription opens beside it in a scope occurrence that stands. -/
theorem openSubscription_mem {s : State} (formed : WellFormed program s) {item : OpenItem}
    (member : item ∈ itemList s.openItems) (kind : OpenKind) (element : ElementId) {scope : ScopeOccurrenceId}
    (stands : scope ∈ scopeIds s) (site : ItemSite) :
    item ∈ itemList (s.openSubscription kind element scope site).1.openItems := by
  rw [openSubscription_eq s kind element scope site]
  have reserves := reserve_reserves s element scope site.role
  generalize s.reserve element scope site.role = pair at reserves
  obtain ⟨t, reservation⟩ := pair
  dsimp only at reserves ⊢
  have fresh : ¬ OccurrenceIssued s reservation.id := reserves.fresh formed.issuer (reserves.placed ▸ stands)
  rw [putItem_eq]
  have keyed : KeyedBy t.openItems := reserves.itemMap.1 ▸ formed.distinct.items
  refine (mem_itemList_insert keyed).mpr (.inr ⟨reserves.items ▸ member, fun same => ?_⟩)
  obtain ⟨waited, present, named, _⟩ := formed.owned.itemOccurrences item member
  have reserved : item.id.occurrence = reservation.id := congrArg ItemKey.occurrence same
  exact fresh (by rw [← reserved, ← named]; exact formed.issued.occurrences waited present)

end Kernel.Laws.State
