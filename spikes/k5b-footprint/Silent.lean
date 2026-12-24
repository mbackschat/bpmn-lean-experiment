module

public import EqualTask
public import Kernel.AdmissionRegistry
import all Kernel.Laws.Registry
import all Kernel.Laws.AdmissionRegistry
import all Kernel.Laws.Admission.Work
import all Kernel.Admission.Work
import all Kernel.IL.Types.Work
import all Kernel.Feature.Work

/-! Scratch (K5b Q3, second half): the hooks that do nothing for an admitted program, which declares no listener. -/

@[expose] public section

namespace K5bSilent

open Kernel Kernel.Proofs.Concurrency.Equal

/-- **`listen`, `take` and `processListen` return the state they are given**, whatever it is; `cancelled` may rewrite the draft's frames
(`Unlistened.cancelled`), which only the unit's own journalling reads. -/
theorem silent {ctx : Ctx} (admitted : Kernel.AdmissionRegistry.admit ctx.program = none) : Unlistened ctx := by
  have unheard := Laws.AdmissionRegistry.unheard_of_admit admitted
  refine unlistened_of (Laws.AdmissionRegistry.silent_of_admit admitted) (Laws.AdmissionRegistry.takeSilent_of_admit admitted) (fun listener inside => ?_)
    fun process member listener inside => ?_
  · rw [unheard.1] at inside; cases inside
  · rw [unheard.2 process member] at inside; cases inside

/-- A process's start runs no listener either. -/
theorem started {ctx : Ctx} (admitted : Kernel.AdmissionRegistry.admit ctx.program = none) (event : ListenerEvent) (root : ScopeOccurrenceId) (t : State) :
    Registry.hooks.processListen ctx event root t = .ok t := by
  have unheard := Laws.AdmissionRegistry.unheard_of_admit admitted
  rw [Laws.Registry.hooks_processListen]
  exact Laws.Listeners.processListen_silent unheard.1 unheard.2

/-- An admitted User Task declares no task listener, so no timeout listener (`Kernel.Admission.Work.taskListenerRefusal`). -/
theorem untimed {program : Program} {header : Header} {payload : ActivityPayload} {reading : Expression → Option String}
    (passed : Admission.Work.activity program header payload reading = none) {task : UserWork} (isUser : payload.work = .user task) : task.timeouts = [] := by
  simp only [Admission.Work.activity, isUser, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at passed
  have checked := passed.1
  have passes : ∀ {found rest : Option String}, (if found.isSome = true then found else rest) = none → rest = none :=
    fun {found _} ran => by cases found <;> first | exact ran | cases ran
  unfold Admission.Work.userTask at checked
  extract_lets always field splits assignee users due follow priority groups description at checked
  have checked := passes checked
  split at checked; · cases checked
  have checked := passes checked
  split at checked; · cases checked
  have checked := passes (passes (passes (passes (passes checked))))
  split at checked; · cases checked
  rename_i refused
  have unlistened : task.taskListeners = [] := by
    cases listed : task.taskListeners with
    | nil => rfl
    | cons one rest =>
      rw [listed] at refused
      unfold Admission.Work.taskListenerRefusal at refused
      split at refused; · exact absurd rfl (refused _)
      split at refused; · exact absurd rfl (refused _)
      exact absurd rfl (refused _)
  unfold UserWork.timeouts
  rw [unlistened]
  rfl

/-- **`openTimers` opens nothing**: an admitted User Task has no timeout listener. -/
theorem openTimers_idle {ctx : Ctx} (admitted : Kernel.AdmissionRegistry.admit ctx.program = none) {header : Header} {payload : ActivityPayload}
    (member : Element.activity header payload ∈ ctx.program.elements) (occurrence : Occurrence) (t : State) :
    Registry.hooks.openTimers ctx payload occurrence t = .ok t := by
  rw [Laws.Registry.hooks_openTimers]
  unfold Feature.Work.openTimers
  cases asked : payload.work.user? with
  | none => rfl
  | some task =>
    have isUser : payload.work = .user task := by
      cases work : payload.work <;> rw [work] at asked <;> cases asked; rfl
    simp only [Option.map_some, Option.getD_some, untimed (Laws.AdmissionRegistry.work_of_activity (Laws.AdmissionRegistry.element_of_admit admitted member)) isUser]
    rfl

end K5bSilent

#print axioms K5bSilent.silent
#print axioms K5bSilent.openTimers_idle
