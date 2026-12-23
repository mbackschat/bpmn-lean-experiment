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

/-- What an admitted Data Input Association reads under Simple Boolean: a variable, or a source that needs none
(`mapping.expression`, `mapping.structuredParameter.dialect`). -/
theorem association_of_envelope {options : ProfileOptions} {inputs outputs loop : Site} {fields : Envelope}
    (simple : options.evaluator = .simpleBoolean) (passed : envelope options inputs outputs loop fields = none) {mapping : Mapping}
    (member : mapping ∈ fields.inputs) (associates : mapping.dialect = .dataAssociation) :
    ∃ body, mapping.source = .expression body ∧
      ((∃ name, body = .variable name) ∨ (∃ condition, body = .simpleBoolean condition) ∨ ∃ value, body = .literal value) := by
  simp only [envelope, mappings, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at passed
  have own := List.findSome?_eq_none_iff.mp (List.findSome?_eq_none_iff.mp passed.2.1.2.1 (inputs, fields.inputs) (List.mem_cons_self ..)) mapping member
  unfold Admission.Data.mapping at own
  cases source : mapping.source with
  | structured nodes =>
    simp [source, structured, structuredDialect, associates] at own
  | expression body =>
    simp only [source, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff, valueSource, simple] at own
    refine ⟨body, rfl, ?_⟩
    cases body <;> simp_all

end Kernel.Laws.Admission.Data
