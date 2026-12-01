module

public import Kernel.Laws.State.Reach
public import Kernel.Laws.State.Slots

/-! # Laws of the kernel state: the resume and trigger indexes kept

`Compensations.resumes` counts the positions the compensation runs' resumes hold (`ResumesCounted`), and
`Compensations.triggers` the process instances the runs throw in (`TriggersCounted`). Their writers are the
compensation slot's own primitives (`Compensations.putRun`, `removeRun`, `unholdContext`, `dropScopes`), so each law is
kept once per primitive, each moving its index by the run it adds and the one it removes (`ReachCounts.shift`,
`countMark_shift`). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

/-- Replacing the retained records keeps the resume index: it summarizes the runs alone. -/
theorem retained_resumes {compensation : Compensations} (counted : ResumesCounted compensation) (retained : List Compensable) :
    ResumesCounted { compensation with retained } :=
  counted

theorem putRun_resumes {compensation : Compensations} (counted : ResumesCounted compensation) (run : CompensationRun) :
    ResumesCounted (compensation.putRun run) := by
  show ReachCounts (reachUnmark (reachMark compensation.resumes run.toRecord.reach)
    ((compensation.runMap[run.key]?).toList.flatMap RunRecord.reach)) (resumeEntries (compensation.runMap.put run))
  refine ReachCounts.shift counted _ _ fun x => ?_
  have := count_flatMap_insert_pair compensation.runMap run.key run.toRecord (fun _ => RunRecord.reach) x
  simp only [resumeEntries, RunMap.put_eq] at *
  omega

theorem startRun_resumes {compensation : Compensations} (counted : ResumesCounted compensation) (run : CompensationRun)
    (kept : List Compensable) : ResumesCounted { compensation.putRun run with retained := kept } :=
  putRun_resumes counted run

theorem removeRun_resumes {compensation : Compensations} (counted : ResumesCounted compensation) (key : RunKey) :
    ResumesCounted (compensation.removeRun key) := by
  show ReachCounts (reachUnmark compensation.resumes ((compensation.runMap[key]?).toList.flatMap RunRecord.reach))
    (resumeEntries (compensation.runMap.erase key))
  refine ReachCounts.shift counted [] _ fun x => ?_
  have := count_flatMap_erase_pair compensation.runMap key (fun _ => RunRecord.reach) x
  simp only [resumeEntries, List.count_nil] at *
  omega

/-- Ending a context's run keeps the run's resume, so the resume index. -/
theorem unholdContext_resumes {compensation : Compensations} (counted : ResumesCounted compensation) (key : RunKey)
    (context : ScopeOccurrenceId) : ResumesCounted (compensation.unholdContext key context) := by
  refine ReachCounts.congr (show ReachCounts (compensation.unholdContext key context).resumes _ from counted) fun x => ?_
  rw [unholdContext_runMap]
  have keep : ∀ (record : RunRecord) (c : Bool), (if c = true then { record with running := record.running.filter (·.1 != context) }
      else record).reach = record.reach := fun _ c => by cases c <;> rfl
  simp only [resumeEntries, Std.ExtTreeMap.toList_map, List.flatMap_map, keep]

theorem dropScopes_resumes (compensation : Compensations) (inside : List ScopeOccurrenceId) :
    ResumesCounted (compensation.dropScopes inside) := by
  rw [show compensation.dropScopes inside = { compensation with
      runMap := compensation.runMap.filter fun key _ => !inside.contains key.scope
      holders := holdersOf (compensation.runMap.filter fun key _ => !inside.contains key.scope)
      resumes := resumesOf (compensation.runMap.filter fun key _ => !inside.contains key.scope)
      triggers := runTriggersOf (compensation.runMap.filter fun key _ => !inside.contains key.scope) } by
    unfold Compensations.dropScopes; rfl]
  exact resumesOf_counts _

theorem flatMap_singleton_eq_map {α β : Type} (l : List α) (f : α → β) : l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [ih]

/-! ## The trigger index -/

theorem count_keys {κ ν α : Type} [Ord κ] [Std.TransOrd κ] [BEq α] (m : TreeMap κ ν compare) (g : κ → α) (x : α) :
    (m.keys.map g).count x = (m.toList.flatMap fun p => [g p.1]).count x := by
  rw [← Std.ExtTreeMap.map_fst_toList_eq_keys, List.map_map, flatMap_singleton_eq_map]; rfl

@[simp] theorem runMap_keys_empty : (∅ : RunMap).keys = [] := Std.ExtTreeMap.keys_eq_nil_iff.mpr rfl

/-- The trigger index of runs built afresh counts them (`runTriggersOf`). -/
theorem runTriggersOf_counted (runs : RunMap) (name : InstanceName) :
    (runTriggersOf runs).getD name 0 = (runs.keys.map (·.trigger.processInstanceId)).count name :=
  countMark_empty _ name

theorem retained_triggers {compensation : Compensations} (counted : TriggersCounted compensation) (retained : List Compensable) :
    TriggersCounted { compensation with retained } :=
  counted

theorem putRun_triggers {compensation : Compensations} (counted : TriggersCounted compensation) (run : CompensationRun) :
    TriggersCounted (compensation.putRun run) := by
  intro name
  show (countUnmark (countMark compensation.triggers [run.trigger.processInstanceId])
    ((compensation.runMap[run.key]?).toList.map fun _ => run.trigger.processInstanceId)).getD name 0 =
      ((compensation.runMap.put run).keys.map (·.trigger.processInstanceId)).count name
  refine countMark_shift counted _ _ (fun x => ?_) name
  have := count_flatMap_insert_pair compensation.runMap run.key run.toRecord (fun key _ => [key.trigger.processInstanceId]) x
  rw [RunMap.put_eq, count_keys, count_keys]
  rw [← flatMap_singleton_eq_map]
  simp only [key_trigger] at this
  omega

theorem startRun_triggers {compensation : Compensations} (counted : TriggersCounted compensation) (run : CompensationRun)
    (kept : List Compensable) : TriggersCounted { compensation.putRun run with retained := kept } :=
  putRun_triggers counted run

theorem removeRun_triggers {compensation : Compensations} (counted : TriggersCounted compensation) (key : RunKey) :
    TriggersCounted (compensation.removeRun key) := by
  intro name
  show (countUnmark (countMark compensation.triggers []) ((compensation.runMap[key]?).toList.map fun _ =>
    key.trigger.processInstanceId)).getD name 0 = ((compensation.runMap.erase key).keys.map (·.trigger.processInstanceId)).count name
  refine countMark_shift counted _ _ (fun x => ?_) name
  have := count_flatMap_erase_pair compensation.runMap key (fun key _ => [key.trigger.processInstanceId]) x
  rw [count_keys, count_keys, ← flatMap_singleton_eq_map]
  simp only [List.count_nil] at *
  omega

/-- Ending a context's run keeps the run, so the trigger index. -/
theorem unholdContext_triggers {compensation : Compensations} (counted : TriggersCounted compensation) (key : RunKey)
    (context : ScopeOccurrenceId) : TriggersCounted (compensation.unholdContext key context) := fun name => by
  show compensation.triggers.getD name 0 = _
  rw [unholdContext_runMap, Std.ExtTreeMap.keys_map]
  exact counted name

theorem dropScopes_triggers (compensation : Compensations) (inside : List ScopeOccurrenceId) :
    TriggersCounted (compensation.dropScopes inside) := by
  rw [show compensation.dropScopes inside = { compensation with
      runMap := compensation.runMap.filter fun key _ => !inside.contains key.scope
      holders := holdersOf (compensation.runMap.filter fun key _ => !inside.contains key.scope)
      resumes := resumesOf (compensation.runMap.filter fun key _ => !inside.contains key.scope)
      triggers := runTriggersOf (compensation.runMap.filter fun key _ => !inside.contains key.scope) } by
    unfold Compensations.dropScopes; rfl]
  exact runTriggersOf_counted _

end Kernel.Laws.State
