module

public import Kernel.Laws.State.Derived
public import Kernel.Laws.State.Witnesses
public import Kernel.Laws.State.CalledKept

/-! # Laws of the kernel state: the sample's witnesses that read `State.root` or the program

That the sample instance of `Kernel.Laws.State.Invariant` is well-formed, the witnesses of `ReservationsUnstarted`
and `Rooted` that read its process instance or `State.root` (`Laws.State.root_eq`), and those of the clauses on what an
item, a queued begin or a queued raise holds: `Typed`, `EventRoles`, `BodyRoles` and `Raisable`, which read the
program, `Worked`, `AttachedReserved` and `InnerPlaced`. It reads no body. Nothing executable imports this module.
-/

@[expose] public section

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
      fun occurrence member unit index fresh => ?_, fun item member unit index fresh => ?_, fun item member _ => ?_,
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
      { reservedState kind with openItems := ofItems [startItem kind], batchSignals := [.complete timerKey .outgoing [] .outward] } :=
  fun typed => (typed (startItem kind) (by simp [startItem]) (by simpa [startItem] using outer)).2.2.1 .outgoing [] .outward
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
  have := worked { outerItem kind with id := ⟨timerKey, .wait, 0⟩ } (by simp [outerItem]) (fun waits => by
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
      { element := ⟨"Outer"⟩, scope := processRoot, activation := 1, thrower := outerKey } := fun _ => by
  refine ⟨(sample_historic kind).issued_key (by simp [sample, rootScope]),
    ⟨(sample_historic kind).issued_key (by simp [sample, rootScope]), .committed rfl (by simp [processRoot]) fun _ => by
      simp [occurrenceCount, sample, sampleCounters, Std.ExtTreeMap.getD_insert]⟩, ?_⟩
  simp only [sample, occurrences_eq, mem_sampleOccurrences]
  rintro occurrence (rfl | rfl | rfl) <;> simp [subProcess, innerTask, outerTask]

/-- Under a program that declares `Timer` an Event, a raise whose origin names the reservation `timerKey` breaks `Raisable`:
`throwerLeaves` would complete an unbegun occurrence. -/
theorem reservation_raise_rejected (kind : OpenKind) {program : Program}
    (event : ((program.element? ⟨"Timer"⟩).bind (·.event?)).isSome = true) :
    ¬ Raisable program (reservedState kind)
      { element := ⟨"Timer"⟩, scope := processRoot, activation := 1, thrower := timerKey } :=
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
