module

public import Kernel.AdmissionRegistry
public import Kernel.Laws.AdmissionRegistry
import Kernel.Laws.IL.Types
import all Kernel.AdmissionRegistry
import all Kernel.Admission.Work
import all Kernel.Laws.AdmissionRegistry
import all Kernel.IL.Types

/-! Scratch (K5b Q3, second half): an admitted program carries no job or task priority (`job.priority`, `work.taskPriority`), so no opening evaluates one.

The names account (`Kernel.IL.Reads.armingReads`) does not count the names a priority would read. Admitting priorities has to count them. -/

@[expose] public section

namespace K5bPriced

open Kernel Kernel.AdmissionRegistry Kernel.Laws.AdmissionRegistry

theorem refused_none {carried : Priorities} (passed : Admission.Work.priorityRefusal carried = none) : carried.job = none ∧ carried.task = none := by
  unfold Admission.Work.priorityRefusal at passed
  cases job : carried.job <;> cases task : carried.task <;> simp [job, task] at passed ⊢

theorem jobs_none {admits : String → Bool} {envelope : Envelope} (passed : Admission.Work.jobs admits envelope = none) : envelope.priorities.job = none ∧ envelope.priorities.task = none := by
  unfold Admission.Work.jobs at passed
  dsimp only at passed
  repeat' split at passed
  all_goals first | cases passed | exact refused_none passed

theorem event_none {admits : String → Bool} {asynchronous : Option String} {finish : Bool} {envelope : EventEnvelope}
    (passed : Admission.Work.eventEnvelope admits asynchronous finish envelope = none) : envelope.priorities.job = none ∧ envelope.priorities.task = none := by
  unfold Admission.Work.eventEnvelope at passed
  repeat' split at passed
  all_goals first | (cases passed; done) | skip
  all_goals rename_i free _; exact refused_none (Option.eq_none_iff_forall_ne_some.mpr free)

theorem boundary_none {program : Program} {host : Header} {boundaries : List Boundary} (passed : boundaryData program host boundaries = none)
    {boundary : Boundary} (inside : boundary ∈ boundaries) : boundary.envelope.priorities.job = none := by
  unfold boundaryData at passed
  have one := List.findSome?_eq_none_iff.mp passed boundary inside
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at one
  exact (event_none one.2).1

/-- What an element's own check leaves of its priorities and of its boundaries'. -/
theorem element_none {program : Program} {throws : List Element} {entry : Element} (passed : AdmissionRegistry.element program throws entry = none) :
    (entry.priorities.job = none ∧ entry.priorities.task = none) ∧ ∀ envelope, entry.envelope? = some envelope → ∀ boundary ∈ envelope.boundaries, boundary.envelope.priorities.job = none := by
  cases entry <;>
    simp only [AdmissionRegistry.element, AdmissionRegistry.kindChecks, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at passed
  case activity header payload =>
    have own : Admission.Work.jobs Admission.Subscriptions.retryCycleAdmitted payload.envelope = none := by simp only [passed]
    have hung : boundaryData program header payload.envelope.boundaries = none := by simp only [passed]
    exact ⟨jobs_none own, fun envelope has boundary inside => by cases has; exact boundary_none hung inside⟩
  case scope header payload =>
    have own : Admission.Work.jobs Admission.Subscriptions.retryCycleAdmitted payload.envelope = none := by simp only [passed]
    have hung : boundaryData program header payload.envelope.boundaries = none := by simp only [passed]
    exact ⟨jobs_none own, fun envelope has boundary inside => by cases has; exact boundary_none hung inside⟩
  case event header payload =>
    exact ⟨event_none (by simp only [passed] : Admission.Work.eventEnvelope Admission.Subscriptions.retryCycleAdmitted none (payload.placement == .finish)
      payload.envelope = none), fun envelope has => by cases has⟩
  case gateway header payload =>
    exact ⟨event_none (by simp only [passed] : Admission.Work.eventEnvelope Admission.Subscriptions.retryCycleAdmitted none false payload.envelope = none),
      fun envelope has => by cases has⟩
  case start header payload =>
    obtain ⟨-, -, ⟨-, -, -, -, enveloped, -⟩, -⟩ := passed
    exact ⟨event_none enveloped, fun envelope has => by cases has⟩

/-- No process of an admitted program declares a priority. -/
theorem process_none {program : Program} (admitted : AdmissionRegistry.admit program = none) (header : Header) :
    (program.processPriorities header).job = none ∧ (program.processPriorities header).task = none := by
  have levels := findings_nil_of_admit admitted .executable (by simp [Check.sequence])
  simp only [Check.findings, List.append_eq_nil_iff, List.filterMap_eq_nil_iff, Option.map_eq_none_iff, List.mem_cons, List.mem_map] at levels
  unfold Program.processPriorities
  cases found : program.processOf header with
  | none => exact refused_none (levels.1.2 _ (.inl rfl))
  | some process =>
    have listed : process ∈ program.processes := by unfold Program.processOf at found; exact List.mem_of_find?_eq_some found
    exact refused_none (levels.1.2 _ (.inr ⟨process, listed, rfl⟩))

/-- **An admitted program declares no job priority.** -/
theorem unpriced {program : Program} (admitted : AdmissionRegistry.admit program = none) (id : ElementId) (inner : Bool) :
    program.jobPrioritySource id inner = none := by
  have process := fun header => (process_none admitted header).1
  unfold Program.jobPrioritySource
  cases located : program.boundary? id with
  | some pair =>
    obtain ⟨host, boundary⟩ := pair
    obtain ⟨member, envelope, has, declared, -⟩ := Laws.IL.boundary?_declared located
    simp [(element_none (element_of_admit admitted member)).2 envelope has boundary declared, process]
  | none =>
    cases found : program.element? id with
    | none => rfl
    | some element => simp [(element_none (element_of_admit admitted (Laws.IL.element?_mem found))).1.1, process]

/-- **Nor a task priority.** -/
theorem untasked {program : Program} (admitted : AdmissionRegistry.admit program = none) (id : ElementId) : program.taskPrioritySource id = none := by
  unfold Program.taskPrioritySource
  cases found : program.element? id with
  | none => rfl
  | some element => simp [(element_none (element_of_admit admitted (Laws.IL.element?_mem found))).1.2, (process_none admitted element.header).2]

end K5bPriced

#print axioms K5bPriced.unpriced
