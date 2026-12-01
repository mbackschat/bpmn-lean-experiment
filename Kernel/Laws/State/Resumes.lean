module

public import Kernel.Laws.State.Reach
public import Kernel.Laws.State.Slots

/-! # Laws of the kernel state: the resume index kept

`Compensations.resumes` counts the positions the compensation runs' resumes hold (`ResumesCounted`). Its writers are
the compensation slot's own primitives (`Compensations.putRun`, `removeRun`, `unholdContext`, `dropScopes`), so the
law is kept once per primitive, each moving the index by the resume it adds and the one it removes
(`ReachCounts.shift`). Nothing executable imports this module.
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
      resumes := resumesOf (compensation.runMap.filter fun key _ => !inside.contains key.scope) } by
    unfold Compensations.dropScopes; rfl]
  exact resumesOf_counts _

end Kernel.Laws.State
