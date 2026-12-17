module

public import Kernel.State.MultiInstanceRun
import all Kernel.State.MultiInstanceRun
public import Kernel.Laws.State.Range

/-! # Laws of the kernel state: a Multi-Instance run's operations

What `Kernel.State.MultiInstanceRun`'s operations do, read from their bodies; this is the one module that sees them.
`Kernel.Laws.State.Iterations` states over these equations that a run's indexes agree with its instances. Nothing
executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

theorem runningIn?_active (scope : ScopeOccurrenceId) : (Iteration.active scope).runningIn? = some scope := by
  unfold Iteration.runningIn?; rfl

/-- The instance running in `scope` is the one whose owner query (`Iteration.runningIn?`) names it. -/
theorem runningIn?_eq {slot : Iteration} {scope : ScopeOccurrenceId} : slot.runningIn? = some scope ↔ slot = .active scope := by
  unfold Iteration.runningIn?
  cases slot <;> simp

theorem active_ne_completed {scope : ScopeOccurrenceId} {output : Option Value} :
    Iteration.active scope ≠ .completed output := nofun

/-! ## The Multi-Instance map -/

@[simp] theorem record_run (record : MultiInstanceRecord) (occurrence : OccurrenceId) :
    (record.asRun occurrence).asRecord = record := by
  simp only [MultiInstanceRecord.asRun, MultiInstanceRun.asRecord]

@[simp] theorem run_record (run : MultiInstanceRun) : run.asRecord.asRun run.occurrence = run := by
  simp only [MultiInstanceRecord.asRun, MultiInstanceRun.asRecord]

@[simp] theorem asRecord_iterations (run : MultiInstanceRun) : run.asRecord.iterations = run.iterations := by
  simp only [MultiInstanceRun.asRecord]

theorem record_instances (run : MultiInstanceRun) : run.asRecord.instances = run.instances := by
  simp only [MultiInstanceRecord.instances, MultiInstanceRun.instances, asRecord_iterations]

/-! ## A Multi-Instance run's operations

The bodies `Kernel.State.MultiInstanceRun` hides (guard 5), stated once for the laws and proofs that read them: the running-scope
index's writers and reader, the list view and the two owner primitives. -/

theorem activeAdd_def (index : ActiveIndex) (scope : ScopeOccurrenceId) (item : Nat) :
    activeAdd index scope item = index.insert scope ((index.getD scope ∅).insert item ()) := by
  unfold activeAdd; rfl

theorem activeDrop_def (index : ActiveIndex) (scope : ScopeOccurrenceId) (item : Nat) :
    activeDrop index scope item =
      let rest := (index.getD scope ∅).erase item
      if rest.isEmpty then index.erase scope else index.insert scope rest := by
  unfold activeDrop; rfl

theorem activeMerge_def (index : ActiveIndex) (scope : ScopeOccurrenceId) (items : TreeMap Nat Unit compare) :
    activeMerge index scope items = index.insert scope (index.getD scope ∅ ∪ items) := by
  unfold activeMerge; rfl

theorem activeIndex_def (run : MultiInstanceRun) (scope : ScopeOccurrenceId) :
    run.activeIndex scope = (run.active.getD scope ∅).minKey? := by
  unfold MultiInstanceRun.activeIndex; rfl

theorem instances_def (run : MultiInstanceRun) :
    run.instances = (List.range run.iterations.size).map fun index => run.iterations[index]?.getD .waiting := by
  unfold MultiInstanceRun.instances; rfl

theorem recordInstances_def (record : MultiInstanceRecord) :
    record.instances = (List.range record.iterations.size).map fun index => record.iterations[index]?.getD .waiting := by
  unfold MultiInstanceRecord.instances; rfl

/-- The list view reads the instances alone: two runs with the same instances list the same. -/
theorem instances_congr {run other : MultiInstanceRun} (same : run.iterations = other.iterations) :
    run.instances = other.instances := by
  rw [instances_def, instances_def, same]

theorem waitingFor_def (count : Nat) :
    Iteration.waitingFor count = (List.range count).foldl (fun iterations index => iterations.insert index .waiting) ∅ := by
  unfold Iteration.waitingFor; rfl

theorem beginAt_def (run : MultiInstanceRun) (index : Nat) (scope : ScopeOccurrenceId) :
    run.beginAt index scope =
      { run with iterations := run.iterations.insert index (.active scope), begun := run.begun + 1,
                 active := activeAdd run.active scope index } := by
  unfold MultiInstanceRun.beginAt; rfl

theorem beginAt_begun (run : MultiInstanceRun) (index : Nat) (scope : ScopeOccurrenceId) :
    (run.beginAt index scope).begun = run.begun + 1 := by
  rw [beginAt_def]

/-- How an instance ended: completed with the value its output data item received, or terminated. A law over both
ways states once what `MultiInstanceRun.fill` and `MultiInstanceRun.terminate` do alike. -/
inductive InstanceEnd where
  | completed (output : Option Value)
  | terminated

/-- The slot an instance ended this way leaves. -/
def InstanceEnd.slot : InstanceEnd → Iteration
  | .completed output => .completed output
  | .terminated => .terminated

/-- `run` with its instance `index` ended as `how` says. -/
def endedBy (run : MultiInstanceRun) (index : Nat) : InstanceEnd → MultiInstanceRun
  | .completed output => run.fill index output
  | .terminated => run.terminate index

theorem InstanceEnd.slot_ne_active (how : InstanceEnd) (scope : ScopeOccurrenceId) : how.slot ≠ .active scope := by
  cases how <;> exact nofun

theorem InstanceEnd.slot_ne_waiting (how : InstanceEnd) : how.slot ≠ .waiting := by
  cases how <;> exact nofun

/-- An ended instance's run, by its fields: the two ways differ in the slot they leave and the count they raise. -/
theorem endedBy_def (run : MultiInstanceRun) (index : Nat) (how : InstanceEnd) :
    endedBy run index how =
      { run with iterations := run.iterations.insert index how.slot,
                 completed := match how with | .completed _ => run.completed + 1 | .terminated => run.completed
                 terminated := match how with | .completed _ => run.terminated | .terminated => run.terminated + 1
                 active := match run.iterations[index]? with
                   | some (.active scope) => activeDrop run.active scope index
                   | some .waiting | some (.completed _) | some .terminated | none => run.active
                 awaiting := run.awaiting.erase index } := by
  cases how <;>
    simp only [endedBy, InstanceEnd.slot, MultiInstanceRun.fill, MultiInstanceRun.terminate, MultiInstanceRun.endSlot] <;> rfl

theorem allEnded_iff (run : MultiInstanceRun) :
    run.allEnded = true ↔ run.completed + run.terminated = run.iterations.size := by
  unfold MultiInstanceRun.allEnded; exact beq_iff_eq

theorem instanceRunning_def (owner : ScopeOccurrenceId → Option OccurrenceId) (runs : MultiInstanceMap)
    (scope : ScopeOccurrenceId) :
    instanceRunning owner runs scope = match scope.parent?.bind owner with
      | none => false
      | some body => (runs[body]?).any (·.active.contains scope) := by
  unfold instanceRunning; rfl

/-- A record's run, field by field. -/
theorem run_eq (record : MultiInstanceRecord) (occurrence : OccurrenceId) : record.asRun occurrence =
    { scope := record.scope, element := record.element, occurrence, members := record.members, strings := record.strings
      iterations := record.iterations, begun := record.begun, completed := record.completed, terminated := record.terminated
      active := record.active, results := record.results, awaiting := record.awaiting } := by
  simp only [MultiInstanceRecord.asRun]

@[simp] theorem run_occurrence (record : MultiInstanceRecord) (occurrence : OccurrenceId) :
    (record.asRun occurrence).occurrence = occurrence := by
  simp only [MultiInstanceRecord.asRun]

@[simp] theorem asRun_iterations (record : MultiInstanceRecord) (occurrence : OccurrenceId) :
    (record.asRun occurrence).iterations = record.iterations := by
  simp only [MultiInstanceRecord.asRun]

@[simp] theorem asRun_active (record : MultiInstanceRecord) (occurrence : OccurrenceId) :
    (record.asRun occurrence).active = record.active := by
  simp only [MultiInstanceRecord.asRun]

@[simp] theorem asRun_awaiting (record : MultiInstanceRecord) (occurrence : OccurrenceId) :
    (record.asRun occurrence).awaiting = record.awaiting := by
  simp only [MultiInstanceRecord.asRun]

theorem mem_multiInstanceList {m : MultiInstanceMap} {run : MultiInstanceRun} :
    run ∈ multiInstanceList m ↔ m[run.occurrence]? = some run.asRecord := by
  simp only [multiInstanceList, List.mem_map]
  constructor
  · rintro ⟨⟨k, v⟩, inside, rfl⟩; exact Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp inside
  · intro found; exact ⟨(run.occurrence, run.asRecord), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found, rfl⟩

/-- One run per body occurrence: the list view's body occurrences are the map's distinct keys. -/
theorem multiInstanceList_nodup (m : MultiInstanceMap) : ((multiInstanceList m).map (·.occurrence)).Nodup := by
  have keys : (multiInstanceList m).map (·.occurrence) = m.toList.map (·.1) := by
    simp only [multiInstanceList, List.map_map]; rfl
  rw [keys, List.Nodup, List.pairwise_map]
  exact Std.ExtTreeMap.distinct_keys_toList.imp fun ne eq => ne (by rw [eq]; exact Std.ReflCmp.compare_self)

@[simp] theorem multiInstanceList_empty : multiInstanceList (∅ : MultiInstanceMap) = [] := by simp [multiInstanceList]

/-- A filter of the map filters the list view, in key order: what clearing reads. -/
theorem multiInstanceList_filter_map (m : MultiInstanceMap) (f : OccurrenceId → MultiInstanceRecord → Bool) :
    multiInstanceList (m.filter f) = (multiInstanceList m).filter fun run => f run.occurrence run.asRecord := by
  simp only [multiInstanceList, Std.ExtTreeMap.toList_filter, List.filter_map]; rfl

@[simp] theorem record_scope (run : MultiInstanceRun) : run.asRecord.scope = run.scope := by
  simp only [MultiInstanceRun.asRecord]

@[simp] theorem record_awaiting (run : MultiInstanceRun) : run.asRecord.awaiting = run.awaiting := by
  simp only [MultiInstanceRun.asRecord]

/-- Setting a run puts it in place of the one under its body occurrence's key. -/
theorem mem_multiInstanceList_insert {m : MultiInstanceMap} {next run : MultiInstanceRun} :
    run ∈ multiInstanceList (m.insert next.occurrence next.asRecord) ↔
      run = next ∨ (run ∈ multiInstanceList m ∧ run.occurrence ≠ next.occurrence) := by
  rw [mem_multiInstanceList, mem_multiInstanceList, Std.ExtTreeMap.getElem?_insert]
  constructor
  · intro found
    split at found
    · rename_i same
      have key := Std.LawfulEqCmp.eq_of_compare same
      have record := Option.some.inj found
      rw [← run_record run, ← run_record next, ← key, record]
      exact .inl rfl
    · rename_i apart
      exact .inr ⟨found, fun eq => apart (by rw [eq]; exact Std.ReflCmp.compare_self)⟩
  · rintro (rfl | ⟨found, apart⟩)
    · simp
    · rw [ite_eq_right fun same => apart (Std.LawfulEqCmp.eq_of_compare same).symm]; exact found

/-- The list view of one run's map is that run. -/
@[simp] theorem mem_multiInstanceList_single {next run : MultiInstanceRun} :
    run ∈ multiInstanceList ((∅ : MultiInstanceMap).insert next.occurrence next.asRecord) ↔ run = next := by
  rw [mem_multiInstanceList_insert]
  simp

/-! ## Clearing the runs of the scope occurrences that close -/

/-- Runs each keyed by the occurrence `owner` names for its body's scope occurrence: what reading a scope occurrence's
run by its owner needs (`clearRun_eq`, `instanceRunning_eq`), which `RenameCovered.bodies` gives for the owners the
scope occurrences record (`WellFormed.bodiesOwned`). -/
def BodiesOwned (owner : ScopeOccurrenceId → Option OccurrenceId) (runs : MultiInstanceMap) : Prop :=
  ∀ (k : OccurrenceId) (v : MultiInstanceRecord), runs[k]? = some v → owner v.scope = some k

/-- Runs owned as `owner` says stay owned when some are erased. -/
theorem BodiesOwned.filter {owner : ScopeOccurrenceId → Option OccurrenceId} {runs : MultiInstanceMap}
    (owned : BodiesOwned owner runs) (p : OccurrenceId → MultiInstanceRecord → Bool) :
    BodiesOwned owner (runs.filter p) := fun k v found => by
  rw [Std.ExtTreeMap.getElem?_filter'] at found; exact owned k v (Option.filter_eq_some_iff.mp found).1

/-- **Clearing one scope occurrence's run by its owner is filtering the runs**, for owned runs: every run whose body
scope occurrence is `scope` is keyed by `scope`'s owner, so it is that one run. -/
theorem clearRun_eq {owner : ScopeOccurrenceId → Option OccurrenceId} {runs : MultiInstanceMap}
    (owned : BodiesOwned owner runs) (scope : ScopeOccurrenceId) :
    clearRun owner runs scope = runs.filter fun _ record => !(record.scope == scope) := by
  refine Std.ExtTreeMap.ext_getElem? fun k => ?_
  rw [Std.ExtTreeMap.getElem?_filter']
  unfold clearRun
  cases found : runs[k]? with
  | none => split <;> (try split) <;> simp [Std.ExtTreeMap.getElem?_erase, found]
  | some v =>
    by_cases same : v.scope = scope
    · have up := owned k v found
      rw [same] at up
      simp only [up, found, Option.any_some, same, BEq.rfl, ↓reduceIte, Std.ExtTreeMap.getElem?_erase_self,
        Option.filter_some, Bool.not_true, Bool.false_eq_true]
    · have apart : (v.scope == scope) = false := beq_eq_false_iff_ne.mpr same
      simp only [Option.filter_some, apart, Bool.not_false, ↓reduceIte]
      split
      · exact found
      · rename_i body _
        split
        · rename_i erased
          have other : body ≠ k := by rintro rfl; rw [found] at erased; simp [apart] at erased
          rw [Std.ExtTreeMap.getElem?_erase]
          have : ¬ compare body k = .eq := fun h => other (Std.LawfulEqCmp.eq_of_compare h)
          simp [this, found]
        · exact found

/-- `clearRuns` is the filter of the runs by the scope occurrences cleared, for owned runs (`clearRun_eq`). -/
theorem clearRuns_eq {owner : ScopeOccurrenceId → Option OccurrenceId} :
    ∀ (inside : List ScopeOccurrenceId) {runs : MultiInstanceMap}, BodiesOwned owner runs →
    clearRuns owner runs inside = runs.filter fun _ record => !inside.contains record.scope
  | [], runs, _ => by
    refine Std.ExtTreeMap.ext_getElem? fun k => ?_
    rw [Std.ExtTreeMap.getElem?_filter']
    show runs[k]? = _
    cases runs[k]? <;> rfl
  | scope :: rest, runs, owned => by
    rw [show clearRuns owner runs (scope :: rest) = clearRuns owner (clearRun owner runs scope) rest from rfl,
      clearRun_eq owned scope, clearRuns_eq rest (owned.filter _)]
    refine Std.ExtTreeMap.ext_getElem? fun k => ?_
    simp only [Std.ExtTreeMap.getElem?_filter']
    cases runs[k]? with
    | none => rfl
    | some v =>
      simp only [Option.filter, List.contains_cons, Bool.not_or]
      rcases Bool.eq_false_or_eq_true (v.scope == scope) with same | same <;>
        rcases Bool.eq_false_or_eq_true (rest.contains v.scope) with later | later <;>
        simp only [same, later, Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_false, Bool.true_and,
          Bool.false_eq_true, ↓reduceIte]

/-- `clearRuns` only erases: a run it keeps is one of the runs it was given, whatever their owners. -/
theorem clearRuns_sub {owner : ScopeOccurrenceId → Option OccurrenceId} :
    ∀ (inside : List ScopeOccurrenceId) {runs : MultiInstanceMap} {k : OccurrenceId}
    {v : MultiInstanceRecord}, (clearRuns owner runs inside)[k]? = some v → runs[k]? = some v
  | [], _, _, _, found => found
  | scope :: rest, runs, k, v, found => by
    have kept := clearRuns_sub rest (runs := clearRun owner runs scope) found
    unfold clearRun at kept
    split at kept
    · exact kept
    · split at kept
      · rw [Std.ExtTreeMap.getElem?_erase] at kept
        split at kept
        · cases kept
        · exact kept
      · exact kept

end Kernel.Laws.State
