module

public import Kernel.State.Criteria
import all Kernel.State.Criteria

/-! # Laws of the criteria a command may carry

Which criteria a command is refused for before any waiting item or start is asked, and which a start refuses
([CIB-EXT-0025](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-ext-0025--message-correlation-by-api-criteria-and-delivered-variables)),
stated apart from `Kernel.State.Criteria`, and that `criteriaRefusal` and `startCriteriaRefusal` answer exactly so; the
witnesses are `Kernel.Laws.Correlation`'s. Besides, what `criteriaRefusal` answers for a delivery that names no key, which
the commit's check asks with (`Step.keyRefusal?`), and that it reads of its readings their first refusal alone. This is the
one module that sees the body of `Kernel.State.Criteria`. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.Correlation

open Kernel

/-! ## The command's refusal -/

/-- A criterion naming a variable, which CIB's variable query compares. -/
def NamesVariable (criterion : CorrelationMatch) : Prop :=
  match criterion.target with
  | .processVariable _ | .localVariable _ => True
  | .businessKey | .processInstance => False

/-- A Decimal, a String list, a list or a map, which CIB's variable query refuses as an Object value. -/
def ObjectValued : Value → Prop
  | .decimal _ _ | .double _ | .date _ | .stringList _ | .list _ | .map _ | .opaque _ => True
  | .null _ | .bool _ | .int _ _ | .string _ => False

/-- Two criteria name one target: CIB's criteria are a map. -/
def Repeated (criteria : List CorrelationMatch) : Prop :=
  ¬ (criteria.map (·.target)).Nodup

/-- The refusal one profile reading gives criteria that name no target twice; `startOnly` is a publication reaching
only root Message starts. Under `apiCriteria` a start-only publication with a variable criterion is rejected, as CIB
fails it, and otherwise a variable criterion with an Object value is unsupported, as CIB rolls it back; under
`modeledKey`, which reads a criterion only as a modeled key, a target other than a Process variable is unsupported. -/
def ReadingRefuses (correlation : MessageCorrelation) (startOnly : Bool) (criteria : List CorrelationMatch)
    (failure : Failure) : Prop :=
  match correlation with
  | .apiCriteria =>
    (startOnly = true ∧ (∃ criterion ∈ criteria, NamesVariable criterion) ∧ failure = .rejected "criteria-start-only") ∨
    (¬ (startOnly = true ∧ ∃ criterion ∈ criteria, NamesVariable criterion) ∧
      (∃ criterion ∈ criteria, NamesVariable criterion ∧ ObjectValued criterion.expected) ∧
      failure = .unsupported "correlation-criterion-not-primitive")
  | .modeledKey =>
    (∃ criterion ∈ criteria, ∀ name, criterion.target ≠ .processVariable name) ∧
      failure = .unsupported "profile-message-correlation-api-criteria"

/-- The command's verdict on its criteria under the readings of the deployments it may reach, decided before any
waiting item or start is asked: `criteria-duplicate` under every reading, else the refusal of the first reading that
refuses, else none. It reads the criteria, the mode and the readings alone, so it is never read per item as no match. -/
def CommandVerdict (readings : List MessageCorrelation) (startOnly : Bool) (criteria : List CorrelationMatch) :
    Option Failure → Prop
  | some failure =>
    (Repeated criteria ∧ failure = .rejected "criteria-duplicate") ∨
    (¬ Repeated criteria ∧ ∃ earlier reading later, readings = earlier ++ reading :: later ∧
      (∀ admitted ∈ earlier, ∀ other, ¬ ReadingRefuses admitted startOnly criteria other) ∧
      ReadingRefuses reading startOnly criteria failure)
  | none => ¬ Repeated criteria ∧ ∀ reading ∈ readings, ∀ failure, ¬ ReadingRefuses reading startOnly criteria failure

/-- The verdict of criteria that reach a root Message start under `reading`: under `apiCriteria` a business-key or
process-instance criterion is unsupported, since CIB starts under the key or ignores the instance, which the kernel
reproduces neither; variable criteria pass. Under `modeledKey` a start reads no modeled key, so a Process variable
criterion passes, and it refuses the criteria that reading refuses a command. -/
def StartVerdict : MessageCorrelation → List CorrelationMatch → Option Failure → Prop
  | .apiCriteria, criteria, some failure =>
    (∃ criterion ∈ criteria, ¬ NamesVariable criterion) ∧ failure = .unsupported "start-criterion-not-variable"
  | .apiCriteria, criteria, none => ∀ criterion ∈ criteria, NamesVariable criterion
  | .modeledKey, criteria, verdict => CommandVerdict [.modeledKey] false criteria verdict

end Kernel.Laws.Correlation

namespace Kernel.Laws.State

open Kernel Kernel.Laws.Correlation

/-- No reading refuses a command that carries no criterion. -/
theorem criteriaRefusal_nil (reading : MessageCorrelation) (startOnly : Bool) :
    criteriaRefusal [reading] startOnly [] = none := by
  cases reading <;> simp [criteriaRefusal, targetsRepeat]

/-- Readings that give every question the same first answer refuse the same criteria. -/
theorem criteriaRefusal_congr {first second : List MessageCorrelation}
    (same : ∀ refusal : MessageCorrelation → Option Failure, first.findSome? refusal = second.findSome? refusal)
    (startOnly : Bool) (criteria : List CorrelationMatch) :
    criteriaRefusal first startOnly criteria = criteriaRefusal second startOnly criteria := by
  unfold criteriaRefusal
  rw [same]

/-! ## The kernel's refusals are the law's verdicts -/

private theorem eraseDups_length_le {α : Type} [BEq α] : ∀ list : List α, list.eraseDups.length ≤ list.length
  | [] => Nat.le_refl _
  | head :: rest => by
    have shorter := List.length_filter_le (fun other => !other == head) rest
    have kept := eraseDups_length_le (rest.filter fun other => !other == head)
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    omega
  termination_by list => list.length

/-- `List.eraseDups` keeps every element exactly where none repeats. -/
private theorem eraseDups_length_iff {α : Type} [BEq α] [LawfulBEq α] :
    ∀ list : List α, list.eraseDups.length = list.length ↔ list.Nodup
  | [] => by simp
  | head :: rest => by
    have absent : head ∉ rest ↔ (rest.filter fun other => !other == head) = rest := by
      rw [List.filter_eq_self]
      exact ⟨fun absent other member => by
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
        exact fun same => absent (same ▸ member), fun kept member => by
        simpa using kept head member⟩
    have shorter := List.length_filter_le (fun other => !other == head) rest
    have kept := eraseDups_length_le (rest.filter fun other => !other == head)
    rw [List.nodup_cons, List.eraseDups_cons, List.length_cons, List.length_cons, absent, ← eraseDups_length_iff rest]
    constructor
    · intro whole
      have same := (List.filter_sublist (l := rest) (p := fun other => !other == head)).eq_of_length (by omega)
      exact ⟨same, by rw [same] at whole; omega⟩
    · rintro ⟨same, whole⟩
      rw [same, whole]

theorem targetsRepeat_iff {criteria : List CorrelationMatch} : targetsRepeat criteria = true ↔ Repeated criteria := by
  unfold targetsRepeat Repeated
  rw [bne_iff_ne]
  exact not_congr (eraseDups_length_iff _)

theorem namesVariable_iff {criterion : CorrelationMatch} : namesVariable criterion = true ↔ NamesVariable criterion := by
  obtain ⟨target, expected⟩ := criterion
  cases target <;> simp [namesVariable, NamesVariable]

theorem queryable_iff {value : Value} : queryable value = false ↔ ObjectValued value := by
  cases value <;> simp [queryable, ObjectValued]

/-- One reading refuses criteria that name no target twice exactly as the law says. -/
theorem readingRefuses_iff {reading : MessageCorrelation} {startOnly : Bool} {criteria : List CorrelationMatch}
    {failure : Failure} (distinct : targetsRepeat criteria = false) :
    criteriaRefusal [reading] startOnly criteria = some failure ↔ ReadingRefuses reading startOnly criteria failure := by
  cases reading with
  | modeledKey =>
    have other : ∀ target : CriterionTarget,
        (!(target matches .processVariable _)) = true ↔ ∀ name, target ≠ .processVariable name := by
      intro target; cases target <;> simp
    simp only [criteriaRefusal, distinct, ReadingRefuses, ← other, ← List.any_eq_true, List.findSome?_cons,
      List.findSome?_nil]
    grind
  | apiCriteria =>
    simp only [criteriaRefusal, distinct, ReadingRefuses, ← namesVariable_iff, ← queryable_iff, List.findSome?_cons,
      List.findSome?_nil]
    grind

theorem criteriaRefusal_findSome? {readings : List MessageCorrelation} {startOnly : Bool}
    {criteria : List CorrelationMatch} (distinct : targetsRepeat criteria = false) :
    criteriaRefusal readings startOnly criteria =
      readings.findSome? fun reading => criteriaRefusal [reading] startOnly criteria := by
  simp only [criteriaRefusal, distinct, List.findSome?_cons, List.findSome?_nil, Bool.false_eq_true, ite_false]
  congr 1
  funext reading
  grind

/-- **The kernel's verdict on a command's criteria is the law's**, under any readings. -/
theorem criteriaRefusal_verdict (readings : List MessageCorrelation) (startOnly : Bool) (criteria : List CorrelationMatch) :
    CommandVerdict readings startOnly criteria (criteriaRefusal readings startOnly criteria) := by
  cases repeats : targetsRepeat criteria with
  | true =>
    simp only [criteriaRefusal, repeats, ite_true]
    exact .inl ⟨targetsRepeat_iff.mp repeats, rfl⟩
  | false =>
    have distinct : ¬ Repeated criteria := fun repeated => by simp [targetsRepeat_iff.mpr repeated] at repeats
    rw [criteriaRefusal_findSome? repeats]
    cases answer : readings.findSome? fun reading => criteriaRefusal [reading] startOnly criteria with
    | none =>
      exact ⟨distinct, fun reading member failure refuses => nomatch
        (List.findSome?_eq_none_iff.mp answer reading member).symm.trans ((readingRefuses_iff repeats).mpr refuses)⟩
    | some failure =>
      obtain ⟨earlier, reading, later, found⟩ := List.findSome?_eq_some_iff.mp answer
      obtain ⟨split, refused, passed⟩ := found
      exact .inr ⟨distinct, earlier, reading, later, split, fun admitted member other refuses => (nomatch
        (passed admitted member).symm.trans ((readingRefuses_iff repeats).mpr refuses)), (readingRefuses_iff repeats).mp refused⟩

/-- **The kernel's verdict on criteria that reach a start is the law's**, under either reading. -/
theorem startCriteriaRefusal_verdict (reading : MessageCorrelation) (criteria : List CorrelationMatch) :
    StartVerdict reading criteria (startCriteriaRefusal reading criteria) := by
  cases reading with
  | modeledKey => exact criteriaRefusal_verdict [.modeledKey] false criteria
  | apiCriteria =>
    cases named : criteria.all namesVariable with
    | true =>
      simp only [startCriteriaRefusal, named, ite_true]
      exact fun criterion member => namesVariable_iff.mp (List.all_eq_true.mp named criterion member)
    | false =>
      obtain ⟨criterion, member, other⟩ := List.all_eq_false.mp named
      simp only [startCriteriaRefusal, named]
      exact ⟨⟨criterion, member, fun names => other (namesVariable_iff.mpr names)⟩, rfl⟩

end Kernel.Laws.State
