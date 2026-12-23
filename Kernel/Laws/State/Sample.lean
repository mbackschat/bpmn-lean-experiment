module

public import Kernel.Laws.State.Derived
public import Kernel.Laws.State.Transitions
public import Kernel.Laws.State.CalledKept

/-! # Laws of the kernel state: the sample's witnesses that read `State.root` or the program

That the sample instance of `Kernel.Laws.State.Invariant` is well-formed, the witnesses of `ReservationsUnstarted`
and `Rooted` that read its process instance or `State.root` (`Laws.State.root_eq`), and those of the clauses on what an
item, a queued begin or a queued raise holds: `Typed`, `EventRoles`, `BodyRoles` and `Raisable`, which read the
program, `Worked`, `AttachedReserved` and `InnerPlaced`. It reads no body. Nothing executable imports this module.
-/

@[expose] public section

/-! ## Laws of the kernel state: the invariant's witnesses

That each clause of `Kernel.Laws.State.Invariant`'s `WellFormed` excludes states: a variant of the sample instance it
declares that breaks the clause, and the sample with a reservation beside it (`reservedState`) that keeps them. It
reads no body.
-/

namespace Kernel.Laws.State

variable {program : Program}

open Kernel

/- The witnesses read their scopes and occurrences through the maps' list views. -/
attribute [local simp] scopes_eq occurrences_eq

/- The witnesses' states queue nothing under a unit key, so the views are their batches. -/
attribute [local simp] allSignals allQueuedTokens

/-- An occurrence key at or above its counter in a standing scope occurrence violates `IssuedBelow`, so the law excludes
states. -/
theorem stale_counter_rejected (kind : OpenKind) : ¬ IssuedBelow { sample kind with occurrenceOrdinals := ∅ } :=
  fun issued => by
  have := (issued.occurrences outerTask (by simp [sample])).2.2.1 _ rfl (by simp [sample] <;> simp [rootScope, outerTask])
  simp [occurrenceCount] at this

/-- A root wait with the reservation `timerKey` beside it, and the start facts of the begun waits in the draft. -/
def reservation : Occurrence :=
  { id := timerKey, element := ⟨"Timer"⟩, scope := processRoot, activation := 1, position := 4, begun := false }

/-- The reserved state's occurrences: the sample's and the reservation `timerKey`. -/
def reservedOccurrences : OccurrenceMap := ofOccurrences [subProcess, innerTask, outerTask, reservation]

@[simp] theorem mem_reservedOccurrences {x : Occurrence} :
    x ∈ occurrenceList reservedOccurrences ↔ x = subProcess ∨ x = innerTask ∨ x = outerTask ∨ x = reservation := by
  rw [reservedOccurrences, mem_ofOccurrences (by simp [subProcess, innerTask, outerTask, reservation, processRoot, subScope])]
  simp

def startFact (occurrence : Occurrence) : StartedFact :=
  { occurrence := { processInstanceId := .named "p", element := occurrence.element, activation := occurrence.activation
                    role := occurrence.role }
    parent := none, sourceType := "task" }

def reservedState (kind : OpenKind) : State :=
  { sample kind with
    occurrenceMap := reservedOccurrences, nextOrder := 8,
    occurrenceOrdinals := sampleCounters.insert { parent := processRoot, element := ⟨"Timer"⟩ } 1,
    draft := { started := [startFact innerTask, startFact outerTask] } }

/- The sample and the reserved state queue nothing under a unit key. -/
@[local simp] theorem sample_queuedSignals (kind : OpenKind) : (sample kind).queuedSignals = ∅ := rfl
@[local simp] theorem sample_queuedTokens (kind : OpenKind) : (sample kind).queuedTokens = ∅ := rfl
@[local simp] theorem reserved_queuedSignals (kind : OpenKind) : (reservedState kind).queuedSignals = ∅ := rfl
@[local simp] theorem reserved_queuedTokens (kind : OpenKind) : (reservedState kind).queuedTokens = ∅ := rfl

theorem reserved_unstarted (kind : OpenKind) : ReservationsUnstarted (reservedState kind) := by
  simp [ReservationsUnstarted, starts, key, reservedState, sample, subProcess, innerTask, outerTask, reservation, startFact]

theorem reserved_started_once (kind : OpenKind) : StartedOnce (reservedState kind) := by
  simp [StartedOnce, starts, reservedState, sample, startFact, innerTask, outerTask]

theorem restart_rejected (kind : OpenKind) :
    ¬ StartedOnce { reservedState kind with draft := { started := [startFact innerTask, startFact innerTask] } } := by
  simp [StartedOnce, starts, reservedState, sample]

/-- An item waiting for an occurrence that is gone breaks `Owned`. -/
theorem dangling_item_rejected (kind : OpenKind) :
    ¬ Owned { sample kind with openItems := ofItems [{ innerItem kind with id := ⟨ghostKey, .wait, 0⟩ }] } := fun owned => by
  obtain ⟨occurrence, member, same, _⟩ := owned.itemOccurrences { innerItem kind with id := ⟨ghostKey, .wait, 0⟩ } (by simp)
  simp only [sample, occurrences_eq, mem_sampleOccurrences] at member
  rcases member with rfl | rfl | rfl <;> simp [subProcess, innerTask, outerTask] at same

/-- An item filed in another scope occurrence than its occurrence's breaks `Owned`. -/
theorem misfiled_item_rejected (kind : OpenKind) :
    ¬ Owned { sample kind with openItems := ofItems [{ innerItem kind with scope := processRoot }] } := fun owned => by
  obtain ⟨occurrence, member, same, facts⟩ := owned.itemOccurrences { innerItem kind with scope := processRoot } (by simp)
  obtain ⟨_, scope⟩ := facts
  simp only [sample, occurrences_eq, mem_sampleOccurrences] at member
  rcases member with rfl | rfl | rfl <;> simp [subProcess, innerTask, outerTask, innerItem, processRoot, subScope] at same scope

/-- A start fact pending without its counter breaks `StartsCounted`. -/
theorem uncounted_start_rejected (kind : OpenKind) :
    ¬ StartsCounted { sample kind with draft := { started := [startFact innerTask] }, activations := ∅ } :=
  fun counted => by
    obtain ⟨_, member, _⟩ := counted (startFact innerTask) (by simp [starts])
    simp [mem_counts] at member

/-- A Sub-Process scope owned by an occurrence of another scope occurrence breaks `OwnedBelow`. -/
theorem misplaced_owner_rejected (kind : OpenKind) :
    ¬ OwnedBelow { sample kind with occurrenceMap := ofOccurrences [{ subProcess with scope := subScope }, innerTask, outerTask] } :=
  fun owned => by
    have := owned childScope (by simp [sample]) { subProcess with scope := subScope }
      (by simp [subProcess, innerTask, outerTask, processRoot, subScope]) (by simp [childScope, subProcess])
    simp [childScope, subScope] at this

/-- A completion of an identity never issued breaks `QueueSound`, and so `WellFormed`: queued work may name an identity
that is gone, never one that was never issued, or a reservation made later would be completed. -/
theorem unissued_completion (kind : OpenKind) :
    ¬ WellFormed program { sample kind with batchSignals := [.complete ghostKey .outgoing (.values []) .outward] } := fun formed => by
  have := (formed.queue.completes ghostKey .outgoing (.values []) .outward (by simp)).1.2.2.1 _ rfl (by simp [sample] <;> simp [rootScope])
  simp [occurrenceCount, sample, sampleCounters, Std.ExtTreeMap.getD_insert] at this

/-- A queued failing instance end without a failure breaks `QueueSound`: it would leave `FailureRecorded` broken. -/
theorem unrecorded_failure_rejected (kind : OpenKind) :
    ¬ QueueSound { sample kind with batchSignals := [.endInstance .failed none] } := fun queue => by
  have := queue.ends .failed none (by simp)
  simp at this

/-- A boundary item filed in the Sub-Process scope but attached to the root's task `outerKey` breaks `Owned`: an arming opens
its items in its host's scope occurrence. -/
theorem misattached_rejected (kind : OpenKind) :
    ¬ Owned { sample kind with openItems := ofItems [{ innerItem kind with site := .boundary outerKey }] } := fun owned => by
  obtain ⟨occurrence, member, named, rest⟩ := owned.attachments { innerItem kind with site := .boundary outerKey } (by simp) outerKey (by simp)
  have placed := rest.2
  simp only [sample, occurrences_eq, mem_sampleOccurrences] at member
  rcases member with rfl | rfl | rfl <;> simp [subProcess, innerTask, outerTask, innerItem, processRoot, subScope] at named placed

/-- A scope occurrence owned by the unbegun reservation `timerKey` breaks `Owned`: only a begun occurrence enters a scope. -/
theorem reservation_owner_rejected (kind : OpenKind) :
    ¬ Owned { reservedState kind with scopeMap := ofScopes [rootScope, { childScope with occurrence := some timerKey }] } := fun owned => by
  obtain ⟨occurrence, member, named, begun⟩ := owned.scopeOwners { childScope with occurrence := some timerKey } (by simp [rootScope, childScope, processRoot, subScope]) timerKey rfl
  simp only [reservedState, occurrences_eq, mem_reservedOccurrences] at member
  rcases member with rfl | rfl | rfl | rfl <;> simp [subProcess, innerTask, outerTask, reservation] at named begun

/-- An occurrence the counters never numbered breaks `OccurrencesCounted`, so a fresh activation could repeat it. -/
theorem uncounted_occurrence_rejected (kind : OpenKind) :
    ¬ OccurrencesCounted { sample kind with activations := ∅ } := fun counted => by
  obtain ⟨_, member, _⟩ := counted subProcess (by simp [sample])
  simp [mem_counts] at member

/-- Two occurrences of one key break `Distinct`. -/
theorem rekeyed_rejected (kind : OpenKind) :
    ¬ Distinct { sample kind with occurrenceMap := ofOccurrences [subProcess, { subProcess with id := ghostKey }] } :=
  fun distinct => by
  have nodup : (([subProcess, { subProcess with id := ghostKey }] : List Occurrence).map (·.id)).Nodup := by
    simp [subProcess, ghostKey, processRoot]
  have := nodup_map_eq distinct.keys (a := subProcess) (b := { subProcess with id := ghostKey })
    ((mem_ofOccurrences nodup).mpr (by simp)) ((mem_ofOccurrences nodup).mpr (by simp)) (by simp [key])
  simp [subProcess, ghostKey, processRoot] at this

/-- A queued begin naming the begun occurrence `outerKey` breaks `ReservationsClaimed`: it would start it twice. -/
theorem rebegin_rejected (kind : OpenKind) :
    ¬ ReservationsClaimed { sample kind with batchSignals := [.begin { element := ⟨"Outer"⟩, scope := processRoot, reserved := some outerKey }] } :=
  fun claimed => by
    obtain ⟨_, beginnable⟩ := claimed.named { element := ⟨"Outer"⟩, scope := processRoot, reserved := some outerKey }
      (.inl (by simp))
    have := (beginnable outerKey (by simp [names, Option.toList])).1.2 outerTask (by simp [sample]) rfl
    simp [outerTask] at this

/-- Two queued begins naming the reservation `timerKey` break `ReservationsClaimed`. -/
theorem claimed_twice_rejected (kind : OpenKind) :
    ¬ ReservationsClaimed { reservedState kind with batchSignals :=
      [.begin { element := ⟨"Timer"⟩, scope := processRoot, reserved := some timerKey },
        .begin { element := ⟨"Timer"⟩, scope := processRoot, reserved := some timerKey }] } := fun claimed => by
  have := claimed.signalsApart { element := ⟨"Timer"⟩, scope := processRoot, reserved := some timerKey }
    { element := ⟨"Timer"⟩, scope := processRoot, reserved := some timerKey } (by simp [Precedes]) timerKey (by simp [names])
  simp [names] at this

/-- A second item holding the reservation `timerKey` an attached item holds breaks `ReservationsClaimed`: disarming the host
would remove the reservation under it. -/
theorem shared_reservation_rejected (kind : OpenKind) :
    ¬ ReservationsClaimed { reservedState kind with openItems := (ofItems
      [{ id := ⟨timerKey, .subscription, 0⟩, position := 8, kind, element := ⟨"Timer"⟩, scope := processRoot, site := .boundary outerKey },
        { id := ⟨timerKey, .subscription, 1⟩, position := 9, kind, element := ⟨"Timer"⟩, scope := processRoot }]) } :=
      fun claimed => by
  have := claimed.attached
    { id := ⟨timerKey, .subscription, 0⟩, position := 8, kind, element := ⟨"Timer"⟩, scope := processRoot, site := .boundary outerKey }
    (by rw [mem_ofItems (by simp)]; simp) (by simp) ⟨reservation, by simp [reservedState], by simp [reservation], rfl⟩
    { id := ⟨timerKey, .subscription, 1⟩, position := 9, kind, element := ⟨"Timer"⟩, scope := processRoot }
    (by simp) (by simp)
  simp at this

/-- A begin of the reservation `timerKey` in the root. -/
def reservedBegin : BeginRequest := { element := ⟨"Timer"⟩, scope := processRoot, reserved := some timerKey }

/-- Two deferred begins of the reservation `timerKey` break `ReservationsClaimed`, as do a queued and a deferred one. -/
theorem deferred_twice_rejected (kind : OpenKind) :
    ¬ ReservationsClaimed { reservedState kind with batchTokens := [.begin reservedBegin, .begin reservedBegin] } :=
  fun claimed => by
    have := claimed.tokensApart reservedBegin reservedBegin (by simp [Precedes]) timerKey (by simp [names, reservedBegin])
    simp [names, reservedBegin] at this

theorem queued_and_deferred_rejected (kind : OpenKind) :
    ¬ ReservationsClaimed { reservedState kind with batchSignals := [.begin reservedBegin], batchTokens := [.begin reservedBegin] } :=
  fun claimed => by
    have := claimed.queuesApart reservedBegin reservedBegin (by simp) (by simp) timerKey
      (by simp [names, reservedBegin])
    simp [names, reservedBegin] at this

/-- A completion of the reservation `timerKey` queued beside its begin breaks `ReservationsClaimed`: it would complete the
occurrence before it begins. -/
theorem completed_reservation_rejected (kind : OpenKind) :
    ¬ ReservationsClaimed { reservedState kind with batchSignals := [.begin reservedBegin, .complete timerKey .outgoing (.values []) .outward] } :=
  fun claimed => claimed.uncompleted reservedBegin timerKey .outgoing (.values []) .outward
    (.inl (List.mem_append_right _ List.mem_cons_self)) (by simp [names, reservedBegin])
    (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))

/-- A begin queued in the scope occurrence `Sub#9`, never issued, breaks `ReservationsClaimed`: a scope occurrence entered
later would be the one it begins in. -/
theorem unissued_begin_scope_rejected (kind : OpenKind) :
    ¬ ReservationsClaimed { sample kind with batchSignals := [.begin { element := ⟨"Outer"⟩, scope := (.ofSegments [{ element := ⟨"Sub"⟩, ordinal := 9 }]) }] } :=
  fun claimed => by
    exact sample_unissued (kind := kind) (claimed.scopesIssued { element := ⟨"Outer"⟩, scope := (.ofSegments [{ element := ⟨"Sub"⟩, ordinal := 9 }]) } (.inl (by simp))) rfl rfl

/-- An unbegun reservation parked at a join breaks `SlotsSettled`: the join's firing would complete it. -/
theorem parked_reservation_rejected (kind : OpenKind) :
    ¬ SlotsSettled { reservedState kind with slots := { parkedMap := (∅ : ParkedMap).insert timerKey ⟨"F"⟩ } } :=
  fun settled => by
    have := (settled.parked _ (mem_parkedList_single.mpr rfl)).2.1 reservation (by simp [reservedState]) rfl
    simp [reservation] at this

/-- The root's task `outerKey` was issued in the reserved state. -/
theorem reserved_outer_issued (kind : OpenKind) : OccurrenceIssued (reservedState kind) outerKey :=
  ⟨(sample_historic kind : Historic (reservedState kind)).issued_key (by simp [sample] <;> simp [rootScope]), fun _ _ => by simp [processRoot],
    fun n same _ => by
      cases (Issue.committed.inj same : 0 = n)
      simp [occurrenceCount, reservedState, sampleCounters, Std.ExtTreeMap.getD_insert],
    fun _ _ same => Issue.noConfusion same⟩

/-- A parked begun occurrence settles. -/
theorem parked_begun_settled (kind : OpenKind) :
    SlotsSettled { reservedState kind with slots := { parkedMap := (∅ : ParkedMap).insert outerKey ⟨"F"⟩ } } where
  parked := by
    simp only [parked_eq, mem_parkedList_single]
    rintro _ rfl
    refine ⟨reserved_outer_issued kind, fun occurrence member same => ?_, fun request queued => ?_⟩
    · simp only [reservedState, occurrences_eq, mem_reservedOccurrences] at member
      rcases member with rfl | rfl | rfl | rfl <;> simp_all [subProcess, innerTask, outerTask, reservation]
    · simp [Queued, reservedState, sample] at queued
  bodies := by simp [multiInstances_eq]
  resumed := by simp
  queued := by simp [reservedState, sample]
  placed := by simp [multiInstances_eq]
  coherent := by simp [multiInstances_eq]
  runsPlaced := by simp
  raised := by simp [reservedState, sample]
  apart := by simp [multiInstances_eq]

/-- A body's run, in `body`, whose one instance is active in `subScope`. -/
def instanceRun (body : ScopeOccurrenceId) : MultiInstanceRun :=
  { scope := body, element := ⟨"Sub"⟩, occurrence := subKey, members := #[], strings := false,
    iterations := Iteration.slotsOf [.active subScope], active := activeAdd ∅ subScope 0 }

/-- `subScope` as an instance's scope occurrence: entered for no occurrence. -/
def instanceScope : ScopeOccurrence := { childScope with occurrence := none }

/-- The sample whose `subScope` is an instance's. -/
def instanceState (kind : OpenKind) : State := { sample kind with scopeMap := ofScopes [rootScope, instanceScope] }

theorem mem_instanceScopes {kind : OpenKind} {entry : ScopeOccurrence} :
    entry ∈ (instanceState kind).scopes ↔ entry = rootScope ∨ entry = instanceScope := by
  simp only [instanceState, scopes_eq]
  rw [mem_ofScopes (by simp [rootScope, instanceScope, childScope, processRoot, subScope])]
  simp

/-- An instance entered below the body's scope occurrence is placed. -/
theorem nested_instance_placed (kind : OpenKind) : Placed (instanceState kind) (instanceRun processRoot) := by
  intro scope active
  simp only [instanceRun, instances_mk_slotsOf, List.mem_singleton, Iteration.active.injEq] at active
  subst active
  obtain ⟨H, history⟩ := sample_historic kind
  have child : H subScope := history.standing childScope (by simp [sample])
  have root : H rootScope.id := history.standing rootScope (by simp [sample])
  have stands : ∀ x ∈ standingKeys (instanceState kind), x ∈ standingKeys (sample kind) := fun x member => by
    obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp member
    rcases mem_instanceScopes.mp inside with rfl | rfl
    · exact List.mem_map.mpr ⟨rootScope, by simp [sample], rfl⟩
    · exact List.mem_map.mpr ⟨childScope, by simp [sample], rfl⟩
  refine ⟨⟨H, { history with
    standing := fun entry member => (mem_instanceScopes.mp member).elim (fun same => same ▸ root) fun same => same ▸ child
    below := fun segment rest n held ordinal member => history.below segment rest n held ordinal (stands _ member) },
    child⟩, fun entry member named => ?_⟩
  rcases mem_instanceScopes.mp member with rfl | rfl <;>
    simp_all [rootScope, instanceScope, childScope, processRoot, subScope, instanceRun]

/-- An instance's scope occurrence that an occurrence owns breaks `Placed`. -/
theorem owned_instance_rejected (kind : OpenKind) : ¬ Placed (sample kind) (instanceRun processRoot) := fun placed => by
  have := (placed subScope (by simp [instanceRun])).2 childScope (by simp [sample]) rfl
  simp [childScope] at this

/-- An instance standing below another scope occurrence than the body's breaks `Placed`. -/
theorem misplaced_instance_rejected (kind : OpenKind) : ¬ Placed (instanceState kind) (instanceRun subScope) := fun placed => by
  have := ((placed subScope (by simp [instanceRun])).2 instanceScope (mem_instanceScopes.mpr (.inr rfl)) rfl).1
  simp [instanceScope, childScope, subScope, instanceRun] at this

/-- The Sub-Process occurrence's public identity, a compensation's trigger. -/
def subTrigger : OccurrenceName :=
  { processInstanceId := .named "p", element := ⟨"Sub"⟩, activation := 1, role := .element }

/-- A compensation run in `scope` whose one handler runs in the context `subScope`. -/
def handlerRun (scope : ScopeOccurrenceId) : CompensationRun :=
  { trigger := subTrigger, scope, pending := ∅, leave := none, onEnd := .resume none,
    running := (∅ : TreeMap ScopeOccurrenceId Compensable compare).insert subScope
      { subject := ⟨"Sub"⟩, handler := some ⟨"Undo"⟩, scope := processRoot
        occurrence := { processInstanceId := .named "I", element := ⟨"Sub"⟩, activation := 1, role := .element } } }

/-- A handler context standing below another scope occurrence than its run's breaks `RunPlaced`. -/
theorem misplaced_handler_rejected (kind : OpenKind) : ¬ RunPlaced (sample kind) (handlerRun subScope) := fun placed => by
  have := (placed subScope (by simp [handlerRun, Std.ExtTreeMap.mem_keys])).2 childScope (by simp [sample]) rfl
  simp [childScope, subScope, handlerRun] at this

/-- A compensation run whose handler runs in a standing instance's scope occurrence breaks `ContextsApart`. -/
theorem held_instance_rejected (kind : OpenKind) :
    ¬ ContextsApart { sample kind with slots := { (sample kind).slots with
      compensation := { runMap := (∅ : RunMap).put (handlerRun processRoot) } } } (instanceRun processRoot) :=
  fun apart => apart (handlerRun processRoot) (by simp) subScope (by simp [handlerRun, Std.ExtTreeMap.mem_keys])
    (List.mem_map.mpr ⟨childScope, by simp [sample], rfl⟩) (by simp [instanceRun])

/-- A compensation that ends by completing the unbegun reservation `timerKey` breaks `Resumable`. -/
theorem unsettled_resume_rejected (kind : OpenKind) :
    ¬ Resumable (reservedState kind) (.complete timerKey .outgoing) := fun resumable => by
  have := (resumable.1 timerKey .outgoing rfl).2.1 reservation (by simp [reservedState]) rfl
  simp [reservation] at this

/-- The run of `instanceRun` whose body is the unbegun reservation `timerKey`. -/
def timerRun : MultiInstanceRun := { instanceRun processRoot with occurrence := timerKey }

/-- The unbegun reservation `timerKey` as a Multi-Instance body breaks `SlotsSettled`, as it does as what a compensation run, or
a queued one, completes once it ends, and as the host a queued raise leaves. -/
theorem reserved_body_rejected (kind : OpenKind) :
    ¬ SlotsSettled { reservedState kind with slots := { multiInstanceMap := (∅ : MultiInstanceMap).insert timerKey timerRun.asRecord } } :=
  fun settled => by
    have member : timerRun ∈ multiInstanceList ((∅ : MultiInstanceMap).insert timerKey timerRun.asRecord) :=
      mem_multiInstanceList.mpr (by simp [timerRun])
    have := (settled.bodies _ member).2.1 reservation (by simp [reservedState, timerRun]) rfl
    simp [reservation] at this

theorem reserved_resume_rejected (kind : OpenKind) :
    ¬ SlotsSettled { reservedState kind with
      slots := { compensation := { runMap := (∅ : RunMap).put { handlerRun processRoot with onEnd := .resume (some (.complete timerKey .outgoing)) } } } } :=
  fun settled => by
    have := (settled.resumed _ (mem_runList_single.mpr rfl) timerKey .outgoing rfl).2.1 reservation (by simp [reservedState]) rfl
    simp [reservation] at this

theorem queued_resume_rejected (kind : OpenKind) :
    ¬ SlotsSettled { reservedState kind with
      batchSignals := [.compensate processRoot none subTrigger none (some (.complete timerKey .outgoing))] } := fun settled => by
  have := (settled.queued processRoot none subTrigger none timerKey .outgoing (by simp)).2.1 reservation
    (by simp [reservedState]) rfl
  simp [reservation] at this

theorem reserved_raise_host_rejected (kind : OpenKind) :
    ¬ SlotsSettled { reservedState kind with
      batchSignals := [.raise .cancel
        { element := ⟨"Timer"⟩, scope := processRoot, activation := 1, thrower := some timerKey, host := some timerKey }] } :=
  fun settled => by
    have := (settled.raised .cancel _ timerKey (List.mem_singleton.mpr rfl) rfl).2.1 reservation (by simp [reservedState]) rfl
    simp [reservation] at this

/-- The root's task `outerKey` numbered as a Multi-Instance body while its item waits for it breaks `ItemRoles`: the item's
public identity would be the body's, which shares its element and activation with the body's first instance. -/
theorem body_item_rejected (kind : OpenKind) :
    ¬ ItemRoles { sample kind with occurrenceMap := ofOccurrences [subProcess, innerTask, { outerTask with role := .multiInstanceBody }] } :=
  fun roles => by
    have := roles (outerItem kind) (by simp [sample, innerItem, outerItem]) { outerTask with role := .multiInstanceBody }
      (by simp [subProcess, innerTask, outerTask, processRoot, subScope]) (by simp [outerTask, outerItem])
    simp [outerItem] at this

end Kernel.Laws.State

namespace Kernel.Laws.State

open Kernel

/- The sample queues nothing under a unit key, so its queue views are its batches. -/
attribute [local simp] allSignals allQueuedTokens scopes_eq occurrences_eq

/-- The sample's scope occurrences read the instance `p`. -/
private theorem sample_instance (kind : OpenKind) :
    (sample kind).instanceOf processRoot = .named "p" ∧ (sample kind).instanceOf subScope = .named "p" := by
  have keyed : ScopesKeyed (sample kind).scopeMap := scopesKeyed_ofScopes _
  have parentless : ∀ entry ∈ (sample kind).scopes, entry.parent = none → entry.id = State.root := by
    simp [sample, rootScope, childScope, processRoot, subScope, root_eq]
  have root : InstanceIn (sample kind) processRoot (.named (sample kind).instanceId) [rootScope] :=
    .root rootScope (by simp [sample]) (by simp [rootScope, processRoot]) (by simp [rootScope, processRoot])
  have sub : InstanceIn (sample kind) subScope (.named (sample kind).instanceId) [childScope, rootScope] :=
    .up childScope processRoot _ [rootScope] (by simp [sample]) rfl (by simp [childScope, subScope, processRoot]) root
  exact ⟨instanceOf_eq keyed parentless root (by simp), instanceOf_eq keyed parentless sub
    (by simp [rootScope, childScope, processRoot, subScope])⟩

/-- The sample instance is well-formed under a program that declares neither of its waiting elements a start Event, for
a kind no job that stands where `Sited` puts it there and, when a subscription's input fires it, at an Activity or a
catch Event. -/
theorem sample_wellFormed (kind : OpenKind) {program : Program}
    (unstarted : ∀ item ∈ itemList (sample kind).openItems, ((program.element? item.element).bind (·.start?)).isSome = false)
    (sited : ∀ item ∈ itemList (sample kind).openItems, Sited program kind item.element) (unjobbed : kind.view.job = none)
    (fits : ∀ item ∈ itemList (sample kind).openItems, Subscribed kind →
      ((program.element? item.element).bind (·.activity?)).isSome = true ∨ Declares program .wait item.element)
    (timed : kind.view.timer.isSome = true → ∀ item ∈ itemList (sample kind).openItems, Laws.IL.Reservable program item.element) :
    WellFormed program (sample kind) where
  issued := ⟨fun occurrence member => by
      simp only [sample, occurrences_eq, mem_sampleOccurrences] at member
      rcases member with rfl | rfl | rfl <;>
        refine ⟨(sample_historic kind).issued_key
          (by simp [sample, rootScope, childScope, subProcess, innerTask, outerTask]),
          .committed rfl (by simp [subProcess, innerTask, outerTask, processRoot, subScope]) fun _ => ?_⟩ <;>
        simp [occurrenceCount, sample, sampleCounters, subProcess, innerTask, outerTask, Std.ExtTreeMap.getD_insert],
    fun item member => by
      simp only [sample, mem_ofItems (show ([innerItem kind, outerItem kind].map (·.id)).Nodup by
        simp [innerItem, outerItem]), List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;>
        exact .committed rfl (by simp [innerItem, outerItem, OccurrenceId.fresh_eq, processRoot, subScope])
          fun _ => by simp [sample, innerItem, outerItem, Std.ExtTreeMap.getD_insert],
    fun _ member => (sample_historic kind).issued member,
    by simp [sample, rootScope, childScope],
    by simp [sample, subProcess, innerTask, outerTask], by simp [sample, rootScope, childScope],
    by simp [sample]⟩
  distinct := ⟨occurrencesKeyed_ofOccurrences _, keyedBy_ofItems _,
    scopesKeyed_ofScopes _,
    (sampleOccurrences_perm.map _).nodup_iff.mpr (by simp [key, sample, subProcess, innerTask, outerTask])⟩
  startedOnce := by simp [StartedOnce, starts, sample]
  activations := ActivationsKeyed.iff.mpr fun slot n found => by
    simp only [sample, Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_empty] at found
    repeat' split at found
    all_goals first
      | (cases found; done)
      | (rename_i same; obtain rfl := Std.LawfulEqOrd.eq_of_compare same; cases found
         exact ⟨by decide +kernel, unresolved_named _⟩)
  reservations := by simp [ReservationsUnstarted, sample, subProcess, innerTask, outerTask]
  owned := {
    occurrenceScopes := by simp [sample, scopeIds, subProcess, innerTask, outerTask, rootScope, childScope]
    itemScopes := by simp [sample, scopeIds, innerItem, outerItem, rootScope, childScope]
    itemOccurrences := by simp [sample, innerItem, outerItem, subProcess, innerTask, outerTask]
    attachments := by simp [sample, innerItem, outerItem]
    scopeOwners := by simp [sample, rootScope, childScope, subProcess, innerTask, outerTask]
    variableScopes := by
      simp [sample, scopeIds, rootScope, childScope]
      rintro _ (rfl | rfl) <;> simp
    tokenScopes := by simp [sample]
    occurrenceKeys := by simp [sample, subProcess, innerTask, outerTask]
    occurrenceElements := by simp [sample, subProcess, innerTask, outerTask]
    parkedScopes := by simp [sample] }
  rooted := ⟨by simp [scopeIds, sample, rootScope, processRoot, root_eq],
    by simp [sample, rootScope, childScope, processRoot, subScope, root_eq], by
      simp only [sample, scopes_eq, mem_sampleScopes]
      rintro scope (rfl | rfl) <;> rw [root_eq]
      · exact .refl _
      · exact sub_within⟩
  failure := by simp [FailureRecorded, sample]
  queue := ⟨by simp [sample], by simp [sample], by simp [sample], by simp [sample], by simp [sample]⟩
  counted := by simp [StartsCounted, starts, sample]
  occurrencesCounted := by
    obtain ⟨root, sub⟩ := sample_instance kind
    intro occurrence member
    simp only [sample, occurrences_eq, mem_sampleOccurrences] at member
    rcases member with rfl | rfl | rfl <;> simp only [Counted, key, subProcess, innerTask, outerTask, root, sub] <;>
      refine ⟨⟨_, _, _, 1⟩, mem_counts.mpr ?_, rfl, rfl, rfl, by decide +kernel⟩ <;>
      simp only [sample, Std.ExtTreeMap.getElem?_insert, Std.LawfulEqOrd.compare_eq_iff_eq] <;> simp
  ownedBelow := by
    simp only [OwnedBelow, sample, scopes_eq, mem_sampleScopes, occurrences_eq, mem_sampleOccurrences]
    rintro scope (rfl | rfl) occurrence (rfl | rfl | rfl) owner <;>
      simp_all [rootScope, childScope, subProcess, innerTask, outerTask, processRoot, subScope]
  claimed := ⟨by simp [sample, innerItem, outerItem], by simp [Queued, sample], by simp [Precedes, sample],
    by simp [Precedes, sample], by simp [sample], by simp [Queued, sample], by simp [Queued, sample],
    by simp [Queued, sample]⟩
  settled := ⟨by simp [sample], by simp [sample], by simp [sample], by simp [sample], by simp [sample],
    by simp [sample], by simp [sample], by simp [sample], by simp [sample]⟩
  attachedReserved := by simp [AttachedReserved, sample, innerItem, outerItem]
  typed := fun item member started => by simp [unstarted item member] at started
  worked := by
    simp only [Worked, sample, occurrences_eq, mem_sampleOccurrences]
    rintro item _ _ occurrence (rfl | rfl | rfl) _ <;> rfl
  roles := by
    simp only [EventRoles, sample, occurrences_eq, mem_sampleOccurrences]
    rintro occurrence (rfl | rfl | rfl) _ <;> exact .inl rfl
  raises := by simp [RaisesSound, sample]
  bodyRoles := by simp [BodyRoles, sample, subProcess, innerTask, outerTask]
  itemRoles := by simp [ItemRoles, sample, subProcess, innerTask, outerTask, innerItem, outerItem]
  sited := fun item member => by
    have same : item.kind = kind := by
      simp only [sample, mem_ofItems (show ([innerItem kind, outerItem kind].map (·.id)).Nodup by
        simp [innerItem, outerItem]), List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> rfl
    have waits : item.site = .wait := by
      simp only [sample, mem_ofItems (show ([innerItem kind, outerItem kind].map (·.id)).Nodup by
        simp [innerItem, outerItem]), List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> rfl
    exact ⟨same ▸ sited item member, fun job found => (by rw [same, unjobbed] at found; cases found),
      fun timer => by rw [waits]; exact .inl ⟨role_wait, timed (same ▸ timer) item member⟩, by rw [waits]; exact ⟨same ▸ unjobbed, fun subscribed => fits item member (same ▸ subscribed)⟩⟩
  stagedItems := fun occurrence member holds => by
    simp only [sample, occurrences_eq, mem_sampleOccurrences] at member
    rcases member with rfl | rfl | rfl <;> exact (not_stagedInstance_flow (by rfl) holds).elim
  startsPlaced := fun item member started => by
    rcases mem_sample_items.mp member with rfl | rfl <;> cases started
  instancesStand := fun _ _ found => by simp [sample] at found
  exits := ⟨fun _ member => by simp [sample] at member, fun _ _ _ _ _ _ _ queued => by simp [sample] at queued⟩
  issuer := ⟨fun _ _ held => by simp [sample] at held, fun _ _ held => by simp [sample] at held,
    fun _ _ _ held => by simp [sample] at held⟩
  holders := fun _ _ => by simp [sample]
  retainedIn := by simp only [sample]; exact RetainedIndexedBy.empty
  resumes := ReachCounts.none
  reach := by
    -- `Inner`'s item in `Sub#0`; `Outer`'s item and the child `Sub#0` in the root.
    refine (ReachCounts.recount [(subScope, (innerItem kind).reachKey), (processRoot, (outerItem kind).reachKey),
      (processRoot, .element ⟨"Sub"⟩)]).congr fun x => ?_
    have items : (itemList (sample kind).openItems).Perm [innerItem kind, outerItem kind] := by
      refine (List.perm_ext_iff_of_nodup ?_ (by simp [innerItem, outerItem])).mpr fun _ =>
        mem_ofItems (by simp [innerItem, outerItem])
      rw [itemList_toList]
      exact Keyed.nodup_of_map (key := OpenItem.id) (Keyed.values_nodup (keyedBy_ofItems _))
    have scopes : (sample kind).scopes.Perm [rootScope, childScope] :=
      (List.perm_ext_iff_of_nodup (Keyed.nodup_of_map (scopeList_nodup (scopesKeyed_ofScopes _)))
        (by simp [rootScope, childScope, processRoot, subScope])).mpr fun _ => by simp
    rw [reachEntries_count, (items.flatMap_right _).count_eq, ← scopes_eq, (scopes.flatMap_right _).count_eq]
    simp [sample, allQueuedTokens, Laws.State.openItem_elementReach_def,
      Laws.State.scopeOccurrence_elementReach_def, innerItem, outerItem, rootScope, childScope,
      parkedList_empty, heldList_empty]
    rw [show subScope.parent? = some processRoot from ScopeOccurrenceId.parent?_cons _ _]
    simp only [List.count_cons, List.count_nil]
    omega
  called := fun x => by
    have scopes : (sample kind).scopes.Perm [rootScope, childScope] :=
      (List.perm_ext_iff_of_nodup (Keyed.nodup_of_map (scopeList_nodup (scopesKeyed_ofScopes _)))
        (by simp [rootScope, childScope, processRoot, subScope])).mpr fun _ => by simp
    rw [(scopes.flatMap_right _).count_eq]
    simp [sample, rootScope, childScope]
  refs := by
    have distinct : Distinct (sample kind) := ⟨occurrencesKeyed_ofOccurrences _, keyedBy_ofItems _, scopesKeyed_ofScopes _,
      (sampleOccurrences_perm.map _).nodup_iff.mpr (by simp [key, sample, subProcess, innerTask, outerTask])⟩
    let base : State := { instanceId := "p", scopeMap := sampleScopes, occurrenceMap := sampleOccurrences }
    have keys : key base = key (sample kind) :=
      funext fun _ => key_congr (instanceOf_congr (s := sample kind) (t := base) rfl rfl _)
    have built := refsOf_indexed (s := base)
      distinct.occurrencesKeyed (by rw [keys]; exact distinct.apart)
    rw [keys] at built
    exact built
  triggers := fun _ => by simp [sample]
  parkedTargets := fun _ member => by simp [sample] at member
  parkedArrived := fun _ member => by simp [sample] at member
  parkedIndexed := fun _ => by simp [sample]
  rounds := .empty (by simp [sample]) (by simp [sample])
  queues := .empty (by simp [sample]) (by simp [sample]) (by simp [sample])
  covered := by
    have items : ∀ {item}, item ∈ itemList (sample kind).openItems → item = innerItem kind ∨ item = outerItem kind :=
      fun member => by
        simpa only [sample, mem_ofItems (show ([innerItem kind, outerItem kind].map (·.id)).Nodup by
          simp [innerItem, outerItem]), List.mem_cons, List.not_mem_nil, or_false] using member
    refine ⟨fun entry member _ => ?_, fun occurrence member _ => ?_, fun occurrence member => ?_,
      fun occurrence member unit index fresh => ?_, fun _ member _ held => by
        simp only [sample, occurrences_eq, mem_sampleOccurrences] at member
        rcases member with rfl | rfl | rfl <;> simp [subProcess, innerTask, outerTask] at held,
      fun item member unit index fresh => ?_, fun item member _ => ?_,
      fun _ _ found => by simp [sample] at found, fun _ _ found => by simp [sample] at found,
      fun _ _ found => by simp [sample] at found, fun request queued => ?_, fun run member => by simp [sample] at member,
      fun run member => by simp [sample] at member, fun run member => by simp [sample] at member,
      ⟨fun _ _ found => by simp [sample] at found, fun _ member => by simp [sample] at member,
        fun _ member => by simp [sample] at member, fun _ member => by simp [sample] at member,
        fun _ member => by simp [sample] at member, fun _ member => by simp [sample] at member⟩,
      ⟨fun _ member => by simp [sample] at member, fun _ _ found => by simp [sample] at found⟩⟩
    · simp only [sample, scopes_eq, mem_sampleScopes] at member
      rcases member with rfl | rfl <;> simp [rootScope, childScope]
    all_goals try simp only [sample, occurrences_eq, mem_sampleOccurrences] at member
    · rcases member with rfl | rfl | rfl <;>
        exact ⟨by simp [subProcess, innerTask, outerTask], by simp [subProcess, innerTask, outerTask], ContinuationSettled.flow⟩
    · rcases member with rfl | rfl | rfl <;> exact ContinuationIssued.flow
    · rcases member with rfl | rfl | rfl <;> simp [subProcess, innerTask, outerTask] at fresh
    · rcases items member with rfl | rfl <;> simp [innerItem, outerItem] at fresh
    · rcases items member with rfl | rfl <;> simp [innerItem, outerItem]
    · rcases queued with signal | token <;> simp [sample] at *
  tokensIn := fun _ _ => by simp [sample]
  owners := ownersOf_indexed sampleScopes
  attached := itemsOf_indexed (·.attachedTo) (ofItems [innerItem kind, outerItem kind])
  elements := itemsOf_indexed (·.byElement) (ofItems [innerItem kind, outerItem kind])
  busy := fun x => by
    -- The root is kept busy by `Outer`'s item, `Sub`, `Outer` and its child `Sub#0`; `Sub#0` by `Inner` and its item.
    have items : (itemList (sample kind).openItems).Perm [innerItem kind, outerItem kind] := by
      refine (List.perm_ext_iff_of_nodup ?_ (by simp [innerItem, outerItem])).mpr fun _ =>
        mem_ofItems (by simp [innerItem, outerItem])
      rw [itemList_toList]
      exact Keyed.nodup_of_map (key := OpenItem.id) (Keyed.values_nodup (keyedBy_ofItems _))
    have scopes : (sample kind).scopes.Perm [rootScope, childScope] :=
      (List.perm_ext_iff_of_nodup (Keyed.nodup_of_map (scopeList_nodup (scopesKeyed_ofScopes _)))
        (by simp [rootScope, childScope, processRoot, subScope])).mpr fun _ => by simp
    rw [busyScopes_count, (items.flatMap_right _).count_eq, (scopes.filterMap _).count_eq, occurrences_eq,
      show (sample kind).occurrenceMap = sampleOccurrences from rfl, (sampleOccurrences_perm.flatMap_right _).count_eq]
    simp [sample, allQueuedTokens, Laws.State.openItem_busy_def, Laws.State.occurrence_busy_def, innerItem, outerItem, subProcess, innerTask, outerTask,
      rootScope, childScope, Std.ExtTreeMap.getD_insert, keptAlive_eq, heldList_empty]
    simp only [subScope, processRoot] at *
    by_cases sub : ScopeOccurrenceId.ofSegments [{ element := ⟨"Sub"⟩, ordinal := 0 }] = x
    · subst sub; simp
    · by_cases root : ScopeOccurrenceId.ofSegments [] = x
      · subst root; simp
      · simp [sub, root]

/-- A start fact carrying the reservation's key breaks `ReservationsUnstarted`. -/
theorem early_start_rejected (kind : OpenKind) :
    ¬ ReservationsUnstarted { reservedState kind with draft := { started := [startFact reservation] } } := fun unstarted => by
  have := unstarted reservation (by simp [reservedState]) rfl (startFact reservation) (by simp [starts])
  simp [key, startFact, reservation] at this
  have same : ∀ t : State, t.scopeMap = (sample kind).scopeMap → t.instanceId = (sample kind).instanceId →
      t.instanceOf processRoot = .named "p" := fun _ scopes named => (instanceOf_congr scopes named processRoot).trans (sample_instance kind).1
  exact this (same { reservedState kind with draft := { started := [startFact reservation] } } rfl rfl).symm

/-- A second parentless scope occurrence is unrepresentable: a key's parent is its tail (KD1), so only the root's key
has none, and `Rooted`'s parentless clause holds of every scope occurrence. -/
theorem parentless_iff_root (scope : ScopeOccurrence) : scope.parent = none ↔ scope.id = State.root := by
  obtain ⟨id, _⟩ := scope
  simp only [ScopeOccurrence.parent, root_eq]
  rcases keyed : id.segments with _ | ⟨segment, rest⟩
  · have root : id = .ofSegments [] := ScopeOccurrenceId.ext (by simp [keyed, ScopeOccurrenceId.ofSegments_segments])
    subst root
    simp
  · simp [ScopeOccurrenceId.parent?_cons_eq keyed, ScopeOccurrenceId.ext_iff, keyed]

/-- A lone parentless scope occurrence other than `State.root` breaks `Rooted`. -/
theorem foreign_root_rejected (kind : OpenKind) :
    ¬ Rooted { sample kind with scopeMap := ofScopes [{ rootScope with id := (.ofSegments [{ element := ⟨"Foreign"⟩, ordinal := 7 }]) }] } := by
  rintro ⟨present, _, _⟩
  simp [scopeIds, root_eq] at present

/-- An item of `Outer` holding the reservation `timerKey`, for a program that declares `Outer` a start Event, as an Event
Sub-Process's is, and `Inner` none. -/
def startItem (kind : OpenKind) : OpenItem :=
  { id := ⟨timerKey, .subscription, 0⟩, position := 8, kind, element := ⟨"Outer"⟩, scope := processRoot, site := .start }

theorem start_item_typed (kind : OpenKind) {program : Program}
    (inner : ((program.element? ⟨"Inner"⟩).bind (·.start?)).isSome = false) (waits : AwaitsTrigger kind) :
    Typed program { reservedState kind with openItems := ofItems [innerItem kind, startItem kind] } := by
  intro item member started
  simp only [mem_ofItems (show ([innerItem kind, startItem kind].map (·.id)).Nodup by
    simp [innerItem, startItem]), List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · simp [innerItem, inner] at started
  · refine ⟨fun occurrence present named => ?_, fun other inside same => ?_, by simp [reservedState, sample], waits⟩
    · simp only [reservedState, occurrences_eq, mem_reservedOccurrences] at present
      rcases present with rfl | rfl | rfl | rfl <;> simp_all [subProcess, innerTask, outerTask, reservation, startItem]
    · simp only [mem_ofItems (show ([innerItem kind, startItem kind].map (·.id)).Nodup by
        simp [innerItem, startItem]), List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl <;> simp_all [innerItem, startItem]

/-- Under such a program, the item of `Outer` waiting for the begun occurrence `outerKey` breaks `Typed`: its firing
would begin `outerKey` again; so do two items of `Outer` holding the reservation `timerKey`, since the firing of one
would leave the other waiting on a begun occurrence. -/
theorem begun_start_rejected (kind : OpenKind) {program : Program}
    (outer : ((program.element? ⟨"Outer"⟩).bind (·.start?)).isSome = true) : ¬ Typed program (sample kind) :=
  fun typed => by
    have := (typed (outerItem kind) (by simp [sample, innerItem, outerItem]) (by simpa [outerItem] using outer)).1 outerTask
      (by simp [sample]) (by simp [outerTask, outerItem])
    simp [outerTask] at this

theorem shared_start_rejected (kind : OpenKind) {program : Program}
    (outer : ((program.element? ⟨"Outer"⟩).bind (·.start?)).isSome = true) :
    ¬ Typed program { reservedState kind with openItems := ofItems [startItem kind, { startItem kind with id := ⟨timerKey, .subscription, 1⟩ }] } :=
  fun typed => by
    have := (typed (startItem kind) (by simp [startItem]) (by simpa [startItem] using outer)).2.1 { startItem kind with id := ⟨timerKey, .subscription, 1⟩ }
      (by simp [startItem]) (by simp [startItem])
    simp [startItem] at this

/-- So does a completion of the reservation `timerKey` queued while its item waits, which would begin it once more, and an item
of `Outer` waiting for an effect result, which would complete it. -/
theorem completed_start_rejected (kind : OpenKind) {program : Program}
    (outer : ((program.element? ⟨"Outer"⟩).bind (·.start?)).isSome = true) :
    ¬ Typed program
      { reservedState kind with openItems := ofItems [startItem kind], batchSignals := [.complete timerKey .outgoing (.values []) .outward] } :=
  fun typed => (typed (startItem kind) (by simp [startItem]) (by simpa [startItem] using outer)).2.2.1 .outgoing (.values []) .outward
    (by simp [startItem])

theorem working_start_rejected (kind : OpenKind) {program : Program}
    (outer : ((program.element? ⟨"Outer"⟩).bind (·.start?)).isSome = true) (work : kind.view.effect.isSome = true) :
    ¬ Typed program { reservedState kind with openItems := ofItems [startItem kind] } :=
  fun typed => by
    have : kind.view.effect = none := (typed (startItem kind) (by simp [startItem]) (by simpa [startItem] using outer)).2.2.2.1
    simp [this] at work

/-- An item that waits for an effect on the reservation `timerKey` breaks `Worked`: no effect result completes a reservation,
and a raise from its occurrence would leave an unbegun host. -/
theorem working_reservation_rejected (kind : OpenKind) (work : kind.view.effect.isSome = true) :
    ¬ Worked { reservedState kind with openItems := ofItems [{ outerItem kind with id := ⟨timerKey, .wait, 0⟩ }] } := fun worked => by
  have := worked { outerItem kind with id := ⟨timerKey, .wait, 0⟩ } (by simp [outerItem]) (.inl fun waits => by
    simp only [outerItem] at waits
    rw [waits.1] at work
    cases work) reservation (by simp [reservedState]) (by simp [reservation])
  simp [reservation] at this

/-- Under a program that declares `Outer` an Event, its occurrence numbered as a Multi-Instance body breaks
`EventRoles`: an Event numbers on its element's or its job counter only. -/
theorem body_event_rejected (kind : OpenKind) {program : Program}
    (event : ((program.element? ⟨"Outer"⟩).bind (·.event?)).isSome = true) :
    ¬ EventRoles program { sample kind with occurrenceMap := ofOccurrences [{ outerTask with role := .multiInstanceBody }] } :=
  fun roles => by
    have := roles { outerTask with role := .multiInstanceBody } (by simp) (by simpa [outerTask] using event)
    simp at this

/-- Under a program that declares `Outer` no Multi-Instance envelope, its occurrence numbered as a body breaks
`BodyRoles`: `Step.dispatch` would hand it to `Outer`'s own hook as an instance of its element. -/
theorem envelopeless_body_rejected (kind : OpenKind) {program : Program}
    (single : (((program.element? ⟨"Outer"⟩).bind (·.envelope?)).bind (·.multiInstance)).isSome = false) :
    ¬ BodyRoles program { sample kind with occurrenceMap := ofOccurrences [{ outerTask with role := .multiInstanceBody }] } :=
  fun bodies => by
    have := bodies { outerTask with role := .multiInstanceBody } (by simp) rfl
    simp [outerTask, single] at this

/-- Under a program that declares `Outer` an Event, a raise from its begun occurrence `outerKey` is `Raisable`. -/
theorem thrower_raisable (kind : OpenKind) {program : Program} :
    Raisable program (sample kind)
      { element := ⟨"Outer"⟩, scope := processRoot, activation := 1, thrower := some outerKey } := fun _ => by
  refine ⟨(sample_historic kind).issued_key (by simp [sample, rootScope]), fun _ same => by
    cases same
    exact ⟨(sample_historic kind).issued_key (by simp [sample, rootScope]), .committed rfl (by simp [processRoot]) fun _ => by
      simp [occurrenceCount, sample, sampleCounters, Std.ExtTreeMap.getD_insert]⟩, ?_⟩
  simp only [sample, occurrences_eq, mem_sampleOccurrences]
  rintro occurrence (rfl | rfl | rfl) <;> simp [subProcess, innerTask, outerTask]

/-- Under a program that declares `Timer` an Event, a raise whose origin names the reservation `timerKey` breaks `Raisable`:
`throwerLeaves` would complete an unbegun occurrence. -/
theorem reservation_raise_rejected (kind : OpenKind) {program : Program}
    (event : ((program.element? ⟨"Timer"⟩).bind (·.event?)).isSome = true) :
    ¬ Raisable program (reservedState kind)
      { element := ⟨"Timer"⟩, scope := processRoot, activation := 1, thrower := some timerKey } :=
  fun raisable => by
    have := (raisable event).2.2 reservation (by simp [reservedState]) rfl
    simp [reservation] at this

/-- An item attached to the root's task `outerKey` holding the reservation `timerKey` is reserved; one waiting for the begun occurrence `outerKey`
itself breaks `AttachedReserved`. -/
theorem attached_reserved (kind : OpenKind) :
    AttachedReserved { reservedState kind with openItems := ofItems [{ startItem kind with site := .boundary outerKey }] } := by
  intro item member _ occurrence present named
  simp only [mem_ofItems_singleton] at member
  subst member
  simp only [reservedState, occurrences_eq, mem_reservedOccurrences] at present
  rcases present with rfl | rfl | rfl | rfl <;> simp_all [subProcess, innerTask, outerTask, reservation, startItem]

theorem attached_begun_rejected (kind : OpenKind) :
    ¬ AttachedReserved { sample kind with openItems := ofItems [{ outerItem kind with site := .boundary subKey }] } :=
  fun reserved => by
    have := reserved { outerItem kind with site := .boundary subKey } (by simp [outerItem]) (by simp) outerTask (by simp [sample])
      (by simp [outerTask, outerItem])
    simp [outerTask] at this

/-- A queued Event Sub-Process begin in the root holding the root's reservation `timerKey` places it; one in the Sub-Process's
scope occurrence does not. -/
theorem inner_placed (kind : OpenKind) :
    InnerPlaced (reservedState kind) { element := ⟨"Esp"⟩, scope := processRoot, inner := some timerKey } := by
  intro id named occurrence member same
  simp only [Option.toList_some, List.mem_singleton] at named
  subst named
  simp only [reservedState, occurrences_eq, mem_reservedOccurrences] at member
  rcases member with rfl | rfl | rfl | rfl <;> simp_all [subProcess, innerTask, outerTask, reservation]

theorem misplaced_inner_rejected (kind : OpenKind) :
    ¬ InnerPlaced (reservedState kind) { element := ⟨"Esp"⟩, scope := subScope, inner := some timerKey } := fun placed => by
  have := placed timerKey (by simp) reservation (by simp [reservedState]) rfl
  simp [reservation, processRoot, subScope] at this

end Kernel.Laws.State
