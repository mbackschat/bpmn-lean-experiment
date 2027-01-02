module

public import Kernel.Admission.Listeners
import all Kernel.Admission.Listeners

/-! # Laws of listener admission

Until listener admission opens (R-18, commit 8), admission refuses every execution listener, so a holder whose listeners
it passes declares none (`siteRefusal_none`): the fact that discharges D9's premise for every admitted program
(`Kernel.Laws.AdmissionRegistry.silent_of_admit`, `Kernel.Laws.AdmissionRegistry.takeSilent_of_admit`,
`Kernel.Laws.AdmissionRegistry.processSilent_of_admit`).
-/

public section

namespace Kernel.Laws.Admission.Listeners

open Kernel Kernel.Admission.Listeners

/-- A holder's listeners that admission does not refuse are none: `siteRefusal`'s last case refuses every other. -/
theorem siteRefusal_none {bounds : Bounds} {root : Option String → Option String} {site : Site}
    {listeners : List ExecutionListener} (passed : siteRefusal bounds root site listeners = none) : listeners = [] := by
  cases listeners with
  | nil => rfl
  | cons first rest =>
    unfold siteRefusal at passed
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false] at passed
    repeat' split at passed
    all_goals cases passed

end Kernel.Laws.Admission.Listeners
