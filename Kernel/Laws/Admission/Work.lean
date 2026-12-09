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

/-- Under `orderInvariant` an element passes its asynchronous continuations' check only where it passes
`deferredPosition`. -/
theorem deferredPosition_of_continuation {element : Element}
    (passed : deferredContinuation .orderInvariant element = none) : deferredPosition element = none := by
  simpa only [deferredContinuation] using passed

/-- An element that passed `deferredPosition` carries no mark no job stands for, in the terms `marks` reads
(`Laws.State.Unmarked`): its loop's marks and a looping element's own are unset, and a non-looping element's
`asyncBefore` has its job and an incoming flow, its `asyncAfter` its jobs and an outgoing flow. -/
theorem unmarked_of_deferredPosition {element : Element} (passed : deferredPosition element = none)
    {envelope : Envelope} (enveloped : element.envelope? = some envelope) :
    (envelope.multiInstance.isSome → envelope.asyncBefore = false ∧ envelope.asyncAfter = false) ∧
    (∀ loop, envelope.multiInstance = some loop → loop.asyncBefore = false ∧ loop.asyncAfter = false) ∧
    (envelope.asyncBefore && !(element.jobBefore && !element.incoming.isEmpty)) = false ∧
    (envelope.asyncAfter && !(element.jobAfter && !element.outgoing.isEmpty)) = false := by
  simp only [deferredPosition, enveloped, Option.bind_eq_bind, Option.bind_some] at passed
  iterate 7 (split at passed; · simp at passed)
  cases looped : envelope.multiInstance <;> simp_all

end Kernel.Laws.Admission.Work
