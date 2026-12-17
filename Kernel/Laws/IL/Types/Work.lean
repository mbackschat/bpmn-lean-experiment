module

public import Kernel.IL.Types.Work
import all Kernel.IL.Types.Work

/-! # Laws of the IL's work records: what `Work`'s views return

`Kernel.Laws.Work`, which owns matching on `Work`, and the footprint laws of `Kernel.Laws.IL` read `Work.call?` and
`Work.reader?` by these; this module alone sees `Kernel.IL.Types.Work`'s body. Nothing executable imports it.
-/

public section

namespace Kernel.Laws.IL

open Kernel

/-- A Call's work record names its Call, and no other work record names one: `Kernel.Laws.Work`, which owns matching
on `Work`, reads `Work.call?` by these. -/
theorem call?_call (work : CallWork) : (Work.call work).call? = some work := by simp only [Work.call?]

theorem user?_user (work : UserWork) : (Work.user work).user? = some work := by simp only [Work.user?]

/-- A Call is a scope by its work. -/
theorem standsAsScope_call (work : CallWork) : (Work.call work).standsAsScope = true := by simp [Work.standsAsScope, Work.call?]

theorem call?_none : Work.none.call? = none := by simp only [Work.call?]

theorem call?_manual : Work.manual.call? = none := by simp only [Work.call?]

theorem call?_user (work : UserWork) : (Work.user work).call? = none := by simp only [Work.call?]

theorem call?_receive (work : ReceiveWork) : (Work.receive work).call? = none := by simp only [Work.call?]

theorem call?_service (work : ServiceWork) : (Work.service work).call? = none := by simp only [Work.call?]

theorem call?_send (work : SendWork) : (Work.send work).call? = none := by simp only [Work.call?]

theorem call?_script (work : ScriptWork) : (Work.script work).call? = none := by simp only [Work.call?]

theorem call?_rule (work : RuleWork) : (Work.rule work).call? = none := by simp only [Work.call?]

/-- A Script Task's work reads as a script and a Business Rule Task's as a rule (`Work.reader?`), what
`Kernel.IL.Footprint.workReads` reads of them. -/
theorem reader?_script (work : ScriptWork) : (Work.script work).reader? = some (.inl work) := by
  simp only [Work.reader?]

theorem reader?_rule (work : RuleWork) : (Work.rule work).reader? = some (.inr work) := by simp only [Work.reader?]

end Kernel.Laws.IL
