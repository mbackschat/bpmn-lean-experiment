module

public import Kernel.Admission.Data
import all Kernel.Admission.Data

/-! # Laws of data admission: what an element's origin check says of its identifier

An identifier `Kernel.Admission.Data.origin` admits is its authored one as its process shows it, so two admitted
elements of one process with one authored identifier are one element (`origin_apart`), the shape of
`Kernel.Proofs.Former.PublicIdsApart`.
-/

public section

namespace Kernel.Laws.Admission.Data

open Kernel Kernel.Admission.Data

/-- A header `origin` admits has the identifier its process shows for its authored one: that one, or in a copy of
another deployment's process that one renamed by the copy's deployment. -/
theorem shown_of_origin {program : Program} {header : Header} (passed : origin program header = none) :
    header.id.value =
      match ((program.processOf header).bind (·.definition.deployment)).filter (some · != program.identity.deployment) with
      | some deployment => s!"{header.origin.sourceId}@{deployment}"
      | none => header.origin.sourceId := by
  unfold Admission.Data.origin at passed
  split <;> rename_i copied <;> simp only [copied] at passed <;> repeat' split at passed
  all_goals simp_all

/-- Two headers `origin` admits, of processes with one definition and with one authored identifier, have one
identifier: each is that authored identifier, renamed alike in a copy of another deployment's process. -/
theorem origin_apart {program : Program} {first second : Header} (firstPassed : origin program first = none)
    (secondPassed : origin program second = none)
    (process : (program.processOf first).map (·.definition) = (program.processOf second).map (·.definition))
    (source : first.origin.sourceId = second.origin.sourceId) : first.id = second.id := by
  have deployed : (program.processOf first).bind (·.definition.deployment) =
      (program.processOf second).bind (·.definition.deployment) := by
    have mapped := congrArg (·.bind (·.deployment)) process
    simpa only [Option.bind_map, Function.comp_def] using mapped
  have value : first.id.value = second.id.value := by
    rw [shown_of_origin firstPassed, shown_of_origin secondPassed, deployed, source]
  cases firstId : first.id
  cases secondId : second.id
  simp_all

end Kernel.Laws.Admission.Data
