module

public import Kernel.State.Values
public import Kernel.Laws.IL.Values
import all Kernel.State.Values

/-! # Laws of admitting values

What `admitValues` computes, from `Kernel.Laws.IL.inValueDomain_sound`. This is the one module that sees the body of
`Kernel.State.Values`. Nothing executable imports this module.
-/

public section

namespace Kernel.Laws.State

open Kernel

/-- Admitting command values fails only by rejecting a value outside the value domain. -/
theorem admitValues_error {bounds : Bounds} {values : List Value} {failure : Failure}
    (refused : admitValues bounds values = .error failure) :
    failure = .rejected "value-outside-domain" := by
  unfold admitValues at refused
  split at refused
  · cases refused
  · exact (Except.error.inj refused).symm

/-- Admitting values rejects every list holding one value outside the value domain. -/
theorem admitValues_rejects {bounds : Bounds} {values : List Value}
    (outside : ∃ value ∈ values, ¬ Laws.Data.InDomain bounds value) :
    admitValues bounds values = .error (.rejected "value-outside-domain") := by
  obtain ⟨value, mem, notIn⟩ := outside
  have refused : values.all (inValueDomain bounds) = false := Bool.eq_false_iff.mpr fun all =>
    notIn (Laws.IL.inValueDomain_sound (List.all_eq_true.mp all value mem))
  simp [admitValues, refused]

end Kernel.Laws.State
