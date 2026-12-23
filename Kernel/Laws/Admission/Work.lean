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

/-- A Call whose work passed admission has a None Start Event in the process its selector binds
(`work.call.calledWithoutNoneStart`): the start `Feature.Work.Call.invoke` begins (`Program.calledStart?`). -/
theorem calledStart_of_activity {program : Program} {header : Header} {payload : ActivityPayload}
    {reading : Expression → Option String} (passed : activity program header payload reading = none) {work : CallWork}
    (isCall : payload.work = .call work) {process : CalledProcess}
    (bound : program.calledProcessFor program.options.calledElementResolution (program.caller header) work = [process]) :
    (program.calledStart? process).isSome := by
  simp only [activity, isCall, call, calledStart, boundProcess, bound, Option.orElse_eq_orElse, Option.orElse_eq_or,
    Option.or_eq_none_iff] at passed
  obtain ⟨⟨-, -, -, -, started, -⟩, -⟩ := passed
  split at started
  · assumption
  · cases started

/-- Under `orderInvariant` an element passes its asynchronous continuations' check only where it passes
`deferredPosition` without the in-place positions. -/
theorem deferredPosition_of_continuation {site : EventSite} {element : Element}
    (passed : deferredContinuation .orderInvariant site element = none) : deferredPosition false site element = none := by
  simpa only [deferredContinuation] using passed

/-- Under every schedule an element passes its asynchronous continuations' check only where it passes `deferredPosition`
under some reading of the in-place positions. -/
theorem deferredPosition_of_any {schedule : BranchSchedule} {site : EventSite} {element : Element}
    (passed : deferredContinuation schedule site element = none) : ∃ inPlace, deferredPosition inPlace site element = none := by
  unfold deferredContinuation at passed
  split at passed <;> exact ⟨_, passed⟩

/-- An element that passed `deferredPosition` without the in-place positions carries no mark no job stands for, in the
terms `marks` reads (`Laws.State.Unmarked`): its loop's `asyncBefore` stands each instance's own job, and its `asyncBefore` has its job, its body's for a looping element, and an incoming flow, or stands in its handler context (`Element.standsHandler`, R-07), its
`asyncAfter` its jobs. -/
theorem unmarked_of_deferredPosition {site : EventSite} {element : Element} (passed : deferredPosition false site element = none)
    {envelope : Envelope} (enveloped : element.envelope? = some envelope) :
    (∀ loop, envelope.multiInstance = some loop → (loop.asyncBefore && !element.instanceStanding) = false) ∧
    (envelope.multiInstance.isSome → (envelope.asyncBefore && !(element.jobBefore && !element.incoming.isEmpty)) = false) ∧
    (envelope.asyncBefore && !(element.jobBefore && !element.incoming.isEmpty) && !element.standsHandler &&
      !element.standsParent) = false ∧
    (envelope.asyncAfter && !element.jobAfter) = false := by
  simp only [deferredPosition, enveloped] at passed
  split at passed
  · simp at passed
  -- One conjunct per refused arm: `repeat' split at passed` simplified the whole chain again for each arm, 7.6 s at 17
  -- arms against 0.15 s here (2026-12-12, profiled).
  · simp only [apply_ite (· = none), reduceCtorEq, ite_false_left, ite_true_left] at passed
    cases looped : envelope.multiInstance <;> simp_all

/-- An element other than a compensation handler that passed `deferredPosition`, under either reading of the in-place
positions, carries no mark no job stands for but an effect host's `asyncBefore`, its own or its loop's, in the terms
`marks` reads (`Laws.State.EffectHostMarked`). -/
theorem effectHostMarked_of_deferredPosition {inPlace : Bool} {site : EventSite} {element : Element}
    (passed : deferredPosition inPlace site element = none) {envelope : Envelope} (enveloped : element.envelope? = some envelope)
    (handler : element.isCompensationActivity = false) :
    (envelope.multiInstance.isSome → (envelope.asyncBefore && !(element.jobBefore && !element.incoming.isEmpty)) = false) ∧
    (∀ loop, envelope.multiInstance = some loop →
      (loop.asyncBefore && !element.instanceStanding) = true → element.effectHost = true) ∧
    ((envelope.asyncBefore && !(element.jobBefore && !element.incoming.isEmpty) && !element.standsHandler &&
      !element.standsParent) = true →
      element.effectHost = true) ∧
    (envelope.asyncAfter && !element.jobAfter) = false := by
  simp only [deferredPosition, enveloped] at passed
  split at passed
  · simp at passed
  · simp only [apply_ite (· = none), reduceCtorEq, ite_false_left, ite_true_left] at passed
    cases looped : envelope.multiInstance <;> cases host : element.effectHost <;> simp_all

/-- An element that passed `deferredPosition`, under either reading of the in-place positions, with its loop marked
`asyncBefore` stands each instance's own job (`Element.instanceStanding`), which `Program.stagesInstances` stages, or
hosts an effect, whose wait stands for each instance's job (CIB-EXT-0001): the arm refuses the loop's `asyncBefore`
everywhere else (`job.asynchronous.multiInstanceInstance`), a compensation handler's included. -/
theorem instanceStanding_or_effectHost_of_deferredPosition {inPlace : Bool} {site : EventSite} {element : Element}
    (passed : deferredPosition inPlace site element = none)
    (looping : (element.envelope?.bind (·.multiInstance)).any (·.asyncBefore) = true) :
    element.instanceStanding = true ∨ element.effectHost = true := by
  cases enveloped : element.envelope? with
  | none => simp [enveloped] at looping
  | some envelope =>
    simp only [deferredPosition, enveloped] at passed
    simp only [enveloped, Option.bind_some] at looping
    split at passed
    · simp at passed
    · simp only [apply_ite (· = none), reduceCtorEq, ite_false_left, ite_true_left] at passed
      cases host : element.effectHost <;> simp_all

/-- An element that passed `deferredPosition`, under either reading of the in-place positions, with its loop marked
`asyncAfter` holds no Event Sub-Process (`job.asynchronous.instanceEventSubProcess`): CIB keeps such a Scope's starts
until the instance's job runs, the kernel only until the instance completes. -/
theorem eventSubProcessesHeld_of_deferredPosition {inPlace : Bool} {site : EventSite} {element : Element}
    (passed : deferredPosition inPlace site element = none)
    (looping : (element.envelope?.bind (·.multiInstance)).any (·.asyncAfter) = true) :
    site.eventSubProcesses = false := by
  cases enveloped : element.envelope? with
  | none => simp [enveloped] at looping
  | some envelope =>
    simp only [deferredPosition, enveloped] at passed
    simp only [enveloped, Option.bind_some] at looping
    split at passed
    · simp at passed
    · simp only [apply_ite (· = none), reduceCtorEq, ite_false_left, ite_true_left] at passed
      cases held : site.eventSubProcesses <;> simp_all

/-- An intermediate or End Event that passed `deferredPosition`, under either reading of the in-place positions, carries
no mark no job stands for, in the terms `marks` reads (`Laws.State.EventsMarkedByJobs`): its `asyncBefore` has an
incoming flow, its job standing in place of the arrival, and its `asyncAfter` its jobs (`Element.jobAfter`). The
Event's IL readings arrive as `Laws.Step.marks_of_event`'s, which this module does not import (guard 15 bounds `Laws.IL.Types`' direct
importers). -/
theorem eventMarked_of_deferredPosition {inPlace : Bool} {site : EventSite} {element : Element}
    (passed : deferredPosition inPlace site element = none) {header : Header} {payload : EventPayload}
    (evented : element.event? = some (header, payload))
    (marks : element.envelope? = none ∧ element.jobBefore = payload.envelope.asyncBefore ∧
      element.jobAfter = payload.envelope.asyncAfter ∧ element.beginsImplicitly = element.incoming.isEmpty) :
    (payload.envelope.asyncBefore && !(element.jobBefore && !element.incoming.isEmpty)) = false ∧
    (payload.envelope.asyncAfter && !element.jobAfter) = false := by
  obtain ⟨unenveloped, before, after, implicit⟩ := marks
  simp only [deferredPosition, unenveloped, evented] at passed
  rw [before, after]
  simp only [apply_ite (· = none), reduceCtorEq, ite_false_left, ite_true_left] at passed
  simp_all

/-- No boundary of an element that passed `deferredPosition` is marked `asyncBefore` (`job.asynchronous.boundary`). -/
theorem boundaryMarks_of_deferredPosition {inPlace : Bool} {site : EventSite} {element : Element}
    (passed : deferredPosition inPlace site element = none) {envelope : Envelope} (enveloped : element.envelope? = some envelope) :
    ∀ entry ∈ envelope.boundaries, entry.envelope.asyncBefore = false := fun entry member => by
  simp only [deferredPosition, enveloped] at passed
  split at passed
  · cases passed
  · rename_i clear
    have free := List.findSome?_eq_none_iff.mp (Option.eq_none_iff_forall_ne_some.mpr clear) entry member
    unfold boundaryPosition at free
    cases marked : entry.envelope.asyncBefore with
    | false => rfl
    | true => simp [marked] at free

/-- An Event that passed `deferredPosition` and stands behind its `asyncBefore` job throws nothing only an End throws
(`job.asynchronous.event`). `marked` is `Laws.Step.marks_of_event`'s. -/
theorem unended_of_deferredPosition {inPlace : Bool} {site : EventSite} {element : Element}
    (passed : deferredPosition inPlace site element = none) {header : Header} {payload : EventPayload}
    (evented : element.event? = some (header, payload))
    (marked : element.envelope? = none ∧ element.jobBefore = payload.envelope.asyncBefore) (stands : element.jobBefore = true) :
    site.endOnly = false := by
  have before := marked.2.symm.trans stands
  simp only [deferredPosition, marked.1, evented, before] at passed
  cases ends : site.endOnly with
  | false => rfl
  | true => simp only [ends] at passed; repeat' split at passed
            all_goals simp_all

/-- A called process's start that passed its envelope's check carries no `asyncBefore` (`job.asynchronous.calledStart`). -/
theorem unstood_of_eventEnvelope {admits : String → Bool} {finish : Bool} {envelope : EventEnvelope}
    (passed : eventEnvelope admits (startPosition true envelope) finish envelope = none) : envelope.asyncBefore = false := by
  cases before : envelope.asyncBefore with
  | false => rfl
  | true =>
    unfold eventEnvelope startPosition at passed
    simp only [before] at passed
    repeat' split at passed
    all_goals simp_all

/-- An admitted Activity does no Script work where the profile refuses it (`work.script`). -/
theorem unscripted_of_activity {program : Program} {header : Header} {payload : ActivityPayload}
    {reading : Expression → Option String} (passed : activity program header payload reading = none)
    (refused : program.options.scriptTask = .refused) (work : ScriptWork) : payload.work ≠ .script work := by
  intro scripted
  simp only [activity, scripted, script, refused, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at passed
  have refusal := passed.1
  split at refusal <;> cases refusal

/-- No error definition of an admitted Service has an expression under Simple Boolean
(`work.service.externalErrorDefinition.expression`). -/
theorem undefined_of_activity {program : Program} {header : Header} {payload : ActivityPayload}
    {reading : Expression → Option String} (passed : activity program header payload reading = none)
    (simple : program.options.evaluator = .simpleBoolean) {work : ServiceWork} (isService : payload.work = .service work)
    {declared : DeclaredImplementation} (has : work.declared = some declared) :
    ∀ definition ∈ declared.errorDefinitions, definition.expression = none := fun definition member => by
  simp only [activity, isService, service, has, Option.bind_some, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at passed
  have checked := passed.1.1
  iterate 3 split at checked; cases checked
  simp only [Option.or_eq_none_iff] at checked
  have free := List.findSome?_eq_none_iff.mp checked.2.1 definition member
  unfold errorDefinition at free
  split at free
  · cases free
  · cases body : definition.expression with
    | none => rfl
    | some _ => simp [body, simple] at free

/-- An admitted User Task has no properties (`work.user.property`), so an Activity's entry writes nothing. -/
theorem unpropertied_of_activity {program : Program} {header : Header} {payload : ActivityPayload}
    {reading : Expression → Option String} (passed : activity program header payload reading = none) {task : UserWork}
    (isUser : payload.work = .user task) : task.properties = [] := by
  simp only [activity, isUser, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at passed
  have checked := passed.1
  have passes : ∀ {found rest : Option String}, (if found.isSome = true then found else rest) = none → rest = none :=
    fun {found _} ran => by cases found <;> first | exact ran | cases ran
  unfold userTask at checked
  extract_lets always field splits assignee users due follow priority groups description at checked
  have checked := passes checked
  split at checked; · cases checked
  have checked := passes checked
  split at checked; · cases checked
  have checked := passes (passes (passes (passes (passes checked))))
  split at checked; · cases checked
  split at checked; · cases checked
  rename_i empty
  simpa using empty

end Kernel.Laws.Admission.Work
