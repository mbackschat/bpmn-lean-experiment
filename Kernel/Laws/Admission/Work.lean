module

public import Kernel.Admission.Work
import all Kernel.Admission.Work

/-! # Laws of Activity admission: what a work's traits say it does

KD4's bridge for the work reading the closure walk takes from `Kernel.Admission.Work.traits`
(`Kernel.AdmissionRegistry.reading`): a Service, Send or Call work, which the law's walk counts as raising
(`Kernel.Laws.Flow.Raises`), is one its traits mark as raising. An admitted looping Activity does work an instance may do
(`instanceBody_of_activity`).
-/

public section

namespace Kernel.Laws.Admission.Work

open Kernel Kernel.Admission.Work

theorem traits_raises {work : Work}
    (raising : (∃ task, work = .service task) ∨ (∃ task, work = .send task) ∨ ∃ call, work = .call call) :
    (traits work).raises = true := by
  rcases raising with ⟨task, rfl⟩ | ⟨task, rfl⟩ | ⟨call, rfl⟩ <;> simp only [traits]

/-- A looping Activity admission admits does work an instance may do (`activity.multiInstanceBody`). -/
theorem instanceBody_of_activity {program : Program} {header : Header} {payload : ActivityPayload}
    {reading : Expression → Option String} (passed : activity program header payload reading = none)
    (looped : payload.envelope.multiInstance.isSome) : (instanceBody payload.work).isSome := by
  simp only [activity, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at passed
  obtain ⟨-, -, enveloped⟩ := passed
  unfold Kernel.Admission.Work.workEnvelope at enveloped
  unfold Kernel.Admission.Work.instanceBody
  cases body : (traits payload.work).instanceBody with
  | some _ => rfl
  | none => simp [body, looped] at enveloped; repeat' split at enveloped <;> simp_all

end Kernel.Laws.Admission.Work
