module

public import Kernel.Laws.State.Derived
public import Kernel.Laws.State.Committed
public import Kernel.Laws.State.CalledKept

/-! # Laws of the kernel state: the fresh instance

That a start's fresh instance (`State.initial`) is well-formed and holds no occurrence, queued work or body, read by
`Kernel.Laws.State.Keeps` and the lanes' initial states. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

variable {program : Program}

open Kernel

/-! ## The fresh instance -/

/-- The fresh instance's one key, the root, is a history. -/
private theorem initial_historic (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    Historic (State.initial instanceId variables businessKey) :=
  historic_of_standing (by simp only [initial_eq, root_eq, List.mem_map, scopes_eq, mem_scopeList_single,
      exists_eq_left, ScopeOccurrenceId.ofSegments_inj, List.nil_eq, reduceCtorEq, false_implies, implies_true]) (by simp only [initial_eq,
          root_eq, List.mem_map, scopes_eq, mem_scopeList_single, exists_eq_left, ScopeOccurrenceId.ofSegments_inj,
          List.nil_eq, reduceCtorEq, false_implies, implies_true])
    (by simp only [initial_eq, root_eq, List.mem_map, scopes_eq, mem_scopeList_single, exists_eq_left,
        ScopeOccurrenceId.ofSegments_inj, List.nil_eq, reduceCtorEq, Std.ExtTreeMap.not_mem_empty, not_false_eq_true,
        getElem?_neg, imp_false, false_implies, implies_true]) (by simp only [initial_eq, root_eq, List.mem_map,
            scopes_eq, mem_scopeList_single, exists_eq_left, forall_eq', ScopeOccurrenceId.ofSegments_segments, Layered])

section Initial

/- The fresh instance queues nothing under a unit key, so its queue views are its batches; its scopes and occurrences are
its maps'. -/
attribute [local simp] allSignals allQueuedTokens scopes_eq occurrences_eq occurrenceList_empty

/-- A start's fresh instance is committed: it has no transition and an empty issue table, so a run's every before-state
is committed (`Laws.Step.orderJournal_committed` for every other). -/
theorem initial_committed (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    Committed (State.initial instanceId variables businessKey) :=
  ⟨by simp only [initial_eq], by simp only [initial_eq], by simp only [initial_eq, occurrences_eq, occurrenceList_empty,
      List.not_mem_nil, false_implies, implies_true], by simp only [initial_eq], fun entry member _ root _ => by
    simp only [initial_eq, scopes_eq, mem_scopeList_single] at member
    exact absurd (by rw [member]) root, by simp only [initial_eq], by simp only [initial_eq], by simp only [initial_eq]⟩

/-- A start's fresh instance. -/
theorem initial_wellFormed (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    WellFormed program (State.initial instanceId variables businessKey) where
  issued := ⟨by simp only [initial_eq, occurrences_eq, occurrenceList_empty, List.not_mem_nil, false_implies,
      implies_true], by simp only [initial_eq, itemList_empty, List.not_mem_nil, false_implies, implies_true],
    fun _ member => (initial_historic instanceId variables businessKey).issued member, by simp only [initial_eq,
        scopes_eq, mem_scopeList_single, Std.ExtTreeMap.not_mem_empty, not_false_eq_true, getElem?_neg, reduceCtorEq,
        imp_false, forall_eq, implies_true],
    by simp only [initial_eq, occurrences_eq, occurrenceList_empty, List.not_mem_nil, Std.ExtTreeMap.not_mem_empty,
        not_false_eq_true, getElem?_neg, reduceCtorEq, exists_false, imp_false, false_implies, implies_true], by simp only [initial_eq,
            scopes_eq, mem_scopeList_single, forall_eq, reduceCtorEq, false_implies, implies_true], by simp only [initial_eq,
                Std.ExtTreeMap.not_mem_empty, not_false_eq_true, getElem?_neg, reduceCtorEq, false_implies, implies_true]⟩
  distinct := ⟨by simp only [initial_eq]; exact occurrencesKeyed_empty, by simp only [initial_eq, keyedBy_empty],
    by simp only [initial_eq]; exact scopesKeyed_insert_at scopesKeyed_empty rfl, by simp only [initial_eq,
        occurrences_eq, occurrenceList_empty, List.map_nil, List.nodup_nil]⟩
  startedOnce := by simp only [StartedOnce, starts, initial_eq, Keyed.toList_empty, List.map_nil, List.flatMap_nil,
      List.append_nil, List.nodup_nil]
  activations := ⟨by simp only [State.counts, initial_eq, Keyed.toList_empty, List.map_nil, List.not_mem_nil,
      false_implies, implies_true], by simp only [State.counts, initial_eq, Keyed.toList_empty, List.map_nil,
          List.not_mem_nil, false_implies, implies_true]⟩
  reservations := by simp only [ReservationsUnstarted, initial_eq, occurrences_eq, occurrenceList_empty,
      List.not_mem_nil, ne_eq, false_implies, implies_true]
  owned := ⟨by simp only [initial_eq, occurrences_eq, occurrenceList_empty, List.not_mem_nil, false_implies,
      implies_true], by simp only [initial_eq, itemList_empty, List.not_mem_nil, false_implies, implies_true], by simp only [initial_eq,
          itemList_empty, List.not_mem_nil, occurrences_eq, occurrenceList_empty, false_and, exists_false, imp_self,
          implies_true], by simp only [initial_eq, itemList_empty, List.not_mem_nil, occurrences_eq,
              occurrenceList_empty, false_and, exists_false, imp_false, false_implies, implies_true],
    by simp only [initial_eq, scopes_eq, mem_scopeList_single, occurrences_eq, occurrenceList_empty, List.not_mem_nil,
        false_and, exists_false, imp_false, forall_eq, reduceCtorEq, not_false_eq_true, implies_true], by simp only [initial_eq,
            Std.ExtTreeMap.mem_insert, Std.LawfulEqCmp.compare_eq_iff_eq, Std.ExtTreeMap.not_mem_empty, or_false,
            scopeIds, scopes_eq, List.mem_map, mem_scopeList_single, exists_eq_left, imp_self, implies_true], by simp only [allQueuedTokens,
                initial_eq, Keyed.toList_empty, List.map_nil, List.append_nil, List.not_mem_nil, false_implies,
                implies_true], by simp only [initial_eq, occurrences_eq, occurrenceList_empty, List.not_mem_nil,
                    false_implies, implies_true], by simp only [initial_eq, occurrences_eq, occurrenceList_empty,
                    List.not_mem_nil, false_implies, implies_true], by simp only [initial_eq, parked_mk, parkedList_empty,
                        List.not_mem_nil, false_implies, implies_true]⟩
  rooted := ⟨by simp only [scopeIds, initial_eq, scopes_eq, List.mem_map, mem_scopeList_single, exists_eq_left], by simp only [initial_eq,
      root_eq, scopes_eq, mem_scopeList_single, ScopeOccurrence.parent_eq, forall_eq, ScopeOccurrenceId.parent?_nil], by
    simp only [initial_eq, scopes_eq, mem_scopeList_single]; rintro scope rfl; exact .refl _⟩
  failure := by simp only [FailureRecorded, initial_eq, Option.isSome_none, Bool.false_eq_true, reduceCtorEq]
  issuer := ⟨fun _ _ held => by simp only [initial_eq, Std.ExtTreeMap.not_mem_empty, not_false_eq_true, getElem?_neg,
      reduceCtorEq] at held, fun _ _ held => by simp only [initial_eq, Std.ExtTreeMap.not_mem_empty, not_false_eq_true,
          getElem?_neg, reduceCtorEq] at held,
    fun _ _ _ held => by simp only [initial_eq, Std.ExtTreeMap.not_mem_empty, not_false_eq_true, getElem?_neg,
        reduceCtorEq] at held⟩
  queue := ⟨by simp only [allSignals, initial_eq, Keyed.toList_empty, List.map_nil, List.append_nil, List.not_mem_nil,
        false_implies, implies_true],
    by simp only [allSignals, initial_eq, Keyed.toList_empty, List.map_nil, List.append_nil, List.not_mem_nil,
        false_implies, implies_true],
    by simp only [allSignals, initial_eq, Keyed.toList_empty, List.map_nil, List.append_nil, List.not_mem_nil,
        false_implies, implies_true],
    by simp only [allSignals, initial_eq, Keyed.toList_empty, List.map_nil, List.append_nil, List.not_mem_nil,
        false_implies, implies_true],
    by simp only [allSignals, initial_eq, Keyed.toList_empty, List.map_nil, List.append_nil, List.not_mem_nil,
        false_implies, implies_true]⟩
  counted := by simp only [StartsCounted, starts, initial_eq, Keyed.toList_empty, List.map_nil, List.flatMap_nil,
      List.append_nil, List.not_mem_nil, false_implies, implies_true]
  occurrencesCounted := by simp only [OccurrencesCounted, initial_eq, occurrences_eq, occurrenceList_empty,
      List.not_mem_nil, false_implies, implies_true]
  ownedBelow := by simp only [OwnedBelow, initial_eq, scopes_eq, mem_scopeList_single, occurrences_eq,
      occurrenceList_empty, List.not_mem_nil, ScopeOccurrence.parent_eq, false_implies, implies_true]
  claimed := ⟨by simp only [initial_eq, itemList_empty, List.not_mem_nil, occurrences_eq, occurrenceList_empty,
      false_and, exists_false, false_implies, implies_true], by simp only [Queued, allSignals, initial_eq,
          Keyed.toList_empty, List.map_nil, List.append_nil, List.not_mem_nil, allQueuedTokens, or_self, false_implies,
          implies_true], by simp only [Precedes, allSignals, initial_eq, Keyed.toList_empty, List.map_nil,
              List.append_nil, List.sublist_nil, reduceCtorEq, false_implies, implies_true],
    by simp only [Precedes, allQueuedTokens, initial_eq, Keyed.toList_empty, List.map_nil, List.append_nil,
        List.sublist_nil, reduceCtorEq, false_implies, implies_true], by simp only [allSignals, initial_eq,
            Keyed.toList_empty, List.map_nil, List.append_nil, List.not_mem_nil, allQueuedTokens, false_implies,
            implies_true], by simp only [Queued, allSignals, initial_eq, Keyed.toList_empty, List.map_nil,
                List.append_nil, List.not_mem_nil, allQueuedTokens, or_self, not_false_eq_true, implies_true],
    by simp only [Queued, allSignals, initial_eq, Keyed.toList_empty, List.map_nil, List.append_nil, List.not_mem_nil,
        allQueuedTokens, or_self, false_implies, implies_true], by simp only [Queued, allSignals, initial_eq,
            Keyed.toList_empty, List.map_nil, List.append_nil, List.not_mem_nil, allQueuedTokens, or_self,
            false_implies, implies_true]⟩
  settled := ⟨by simp only [initial_eq, parked_mk, parkedList_empty, List.not_mem_nil, false_implies, implies_true], by simp only [initial_eq,
      multiInstances_mk, multiInstanceList_empty, List.not_mem_nil, false_implies, implies_true], by simp only [initial_eq,
          runs_mk, runList_empty, List.not_mem_nil, false_implies, implies_true], by simp only [allSignals, initial_eq,
              Keyed.toList_empty, List.map_nil, List.append_nil, List.not_mem_nil, false_implies, implies_true],
    by simp only [initial_eq, multiInstances_mk, multiInstanceList_empty, List.not_mem_nil, false_implies, implies_true], by simp only [initial_eq,
        multiInstances_mk, multiInstanceList_empty, List.not_mem_nil, false_implies, implies_true], by simp only [initial_eq,
            runs_mk, runList_empty, List.not_mem_nil, false_implies, implies_true], by simp only [allSignals, initial_eq, Keyed.toList_empty, List.map_nil, List.append_nil,
                    List.not_mem_nil, false_implies, implies_true], by simp only [initial_eq,
                      multiInstances_mk, multiInstanceList_empty, List.not_mem_nil, false_implies, implies_true]⟩
  attachedReserved := by simp only [AttachedReserved, initial_eq, itemList_empty, List.not_mem_nil, false_implies,
      implies_true]
  typed := by simp only [Typed, initial_eq, itemList_empty, List.not_mem_nil, false_implies, implies_true, allSignals,
      Keyed.toList_empty, List.map_nil, List.append_nil, not_false_eq_true, true_and]
  worked := by simp only [Worked, initial_eq, itemList_empty, List.not_mem_nil, occurrences_eq, occurrenceList_empty,
      false_implies, implies_true]
  roles := by simp only [EventRoles, initial_eq, occurrences_eq, occurrenceList_empty, List.not_mem_nil, false_implies,
      implies_true]
  bodyRoles := by simp only [BodyRoles, initial_eq, occurrences_eq, occurrenceList_empty, List.not_mem_nil,
      false_implies, implies_true]
  itemRoles := by simp only [ItemRoles, initial_eq, itemList_empty, List.not_mem_nil, occurrences_eq,
      occurrenceList_empty, false_implies, implies_true]
  sited := by simp only [ItemsSited, initial_eq, itemList_empty, List.not_mem_nil, false_implies, implies_true]
  innerStarted := fun _ _ _ _ _ member _ => by
    simp only [initial_eq, occurrences_eq, occurrenceList_empty, List.not_mem_nil] at member
  stagedItems := by simp only [StagedItems, initial_eq, itemList_empty, List.not_mem_nil, false_implies, implies_true]
  startsPlaced := by simp only [StartsPlaced, initial_eq, itemList_empty, List.not_mem_nil, false_implies, implies_true]
  instancesStand := fun k v found => by
    simp only [initial_eq, Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_empty] at found
    split at found
    · rename_i same
      rw [← Std.LawfulEqCmp.compare_eq_iff_eq.mp same]
      simp only [scopeIds, initial_eq, scopes_eq, List.mem_map, mem_scopeList_single, exists_eq_left]
    · cases found
  raises := by simp only [RaisesSound, allSignals, initial_eq, Keyed.toList_empty, List.map_nil, List.append_nil,
      List.not_mem_nil, false_implies, implies_true]
  busy := initial_busy instanceId variables businessKey
  busyCompact := initial_busyCompact instanceId variables businessKey
  indexes := by rw [initial_eq]; exact ⟨fun _ _ => by simp, fun _ => by simp, fun _ => by simp⟩
  holders := fun _ _ => by simp only [initial_eq, Std.ExtTreeMap.getD_empty, Std.ExtTreeMap.not_mem_empty,
      not_false_eq_true, getElem?_neg, reduceCtorEq, false_and, exists_false]
  registryCompact := by rw [initial_eq]; exact ⟨fun _ _ => by simp, fun _ _ => by simp, fun _ => by simp, fun _ _ => by simp⟩
  retainedIn := by rw [initial_eq]; exact RetainedIndexedBy.empty
  resumes := by rw [initial_eq]; exact ReachCounts.none
  reach := initial_reach instanceId variables businessKey
  called := initial_called instanceId variables businessKey
  refs := by rw [initial_eq]; exact RefsBy.empty
  triggers := fun _ => by simp only [initial_eq, Std.ExtTreeMap.getD_empty, runMap_keys_empty, List.map_nil,
      List.count_nil]
  parkedTargets := fun _ member => by simp only [initial_eq, parkedList_empty, List.not_mem_nil] at member
  parkedArrived := fun _ member => by simp only [initial_eq, parked_mk, parkedList_empty, List.not_mem_nil] at member
  parkedIndexed := fun _ => by simp only [initial_eq, Std.ExtTreeMap.not_mem_empty, not_false_eq_true, getElem?_neg,
      Option.isSome_none, Bool.false_eq_true, parkedList_empty, List.not_mem_nil, false_and, exists_false]
  rounds := .empty (by simp only [initial_eq]) (by simp only [initial_eq])
  queues := .empty (by simp only [initial_eq]) (by simp only [initial_eq]) (by simp only [initial_eq])
  covered := by
    refine ⟨fun entry member _ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun request queued => ?_,
      fun run member => by simp [initial_eq] at member, fun run member => by simp [initial_eq] at member,
      fun run member => by simp [initial_eq] at member,
      ⟨fun _ _ found => by simp [initial_eq] at found, fun _ member => by simp [initial_eq] at member,
        fun _ member => by simp [initial_eq] at member, fun _ member => by simp [initial_eq] at member,
        fun _ member => by simp [initial_eq] at member, fun _ member => by simp [initial_eq] at member⟩,
      ⟨fun _ member => by simp [initial_eq] at member, fun _ _ found => by simp [initial_eq] at found⟩⟩ <;>
      simp only [initial_eq, scopes_eq, mem_scopeList_single, occurrences_eq, occurrenceList_empty, itemList_empty,
        List.not_mem_nil, false_implies, implies_true, Std.ExtTreeMap.getElem?_empty, reduceCtorEq] at *
    · subst member; simp
    · rcases queued with signal | token <;> simp [allSignals, allQueuedTokens] at *
  tokensIn := fun _ _ => by simp only [initial_eq, Std.ExtTreeMap.getD_empty, Std.ExtTreeMap.not_mem_empty,
      not_false_eq_true, getElem?_neg, reduceCtorEq, false_and, exists_false]
  owners := by
    rw [OwnersIndexed, initial_eq]
    exact .empty fun scope entry found => by
      simp only [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_empty] at found
      split at found
      · cases Option.some.inj found; rfl
      · cases found
  attached := by rw [AttachedIndexed, initial_eq]; exact .empty _
  elements := by rw [ElementsIndexed, initial_eq]; exact .empty _
  exits := ⟨fun _ member => by simp_all [initial_eq, Keyed.toList_empty],
    fun _ _ _ _ _ _ _ queued => by simp_all [allSignals, initial_eq, Keyed.toList_empty]⟩
  resumesEvent := ⟨fun _ member => by simp_all [initial_eq, Keyed.toList_empty],
    fun _ member _ _ _ _ _ same => by subst same; simp_all [allSignals, initial_eq, Keyed.toList_empty]⟩

/-- The fresh instance's root was issued. -/
theorem initial_rootIssued (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    ScopeIssued (State.initial instanceId variables businessKey) State.root :=
  (initial_historic instanceId variables businessKey).issued_key (by simp only [initial_eq, root_eq, List.mem_map,
      scopes_eq, mem_scopeList_single, exists_eq_left])

/-- The fresh instance's root holds no element and calls no instance, so it declares the root process's elements. -/
theorem initial_bare (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    ∀ entry ∈ (State.initial instanceId variables businessKey).scopes, entry.element = none ∧ entry.calledInstance = none := by
  intro entry inside
  simp only [initial_eq, scopes_eq, mem_scopeList_single] at inside
  subst inside
  exact ⟨rfl, rfl⟩

/-- The fresh instance runs no Multi-Instance body. -/
theorem initial_bodies (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    (State.initial instanceId variables businessKey).slots.multiInstances = [] := by simp only [initial_eq,
        multiInstances_mk, multiInstanceList_empty]

/-- The fresh instance holds no occurrence, queued signal or token, and no compensation run. -/
theorem initial_empty (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    let s := State.initial instanceId variables businessKey
    s.occurrences = [] ∧ allSignals s = [] ∧ allQueuedTokens s = [] ∧ s.slots.compensation.runs = [] := by
  simp only [initial_eq, occurrences_eq, occurrenceList_empty, allSignals, Keyed.toList_empty, List.map_nil,
      List.append_nil, allQueuedTokens, runs_mk, runList_empty, and_self]

end Initial

end Kernel.Laws.State
