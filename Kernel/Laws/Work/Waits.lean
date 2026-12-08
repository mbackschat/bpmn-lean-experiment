module

public import Kernel.IL.Types

/-! # Laws of Work: the Tasks that wait on their item

The work kinds whose Activity `Feature.Work.arriveActivity` opens one item for and then waits on (`Feature.Work.openWork`):
a User Task's work item, a Receive Task's Message, a Service or Script Task's effect. The classification DC18's
waiting-Task clause (`Laws.Step.WaitingHolds`) is read under for the registered hooks; it lives here because
`Feature.Work` owns dispatch on the work kind. A plain or manual Task, a Business Rule Task and a Call Activity open no
item of their own, and admission refuses a Send Task (`work.send`). Nothing executable imports this module.
`scripts/kernel-compositions.lean` (`#mirrors`) fails when `Waits` is `true` on other constructors than those whose
`arriveActivity` alternative applies `openWork`.
-/

@[expose] public section

namespace Kernel.Laws.Work

/-- Whether an Activity of this work opens one item and waits on it. -/
def Waits : Work → Bool
  | .user _ => true
  | .receive _ => true
  | .service _ => true
  | .script _ => true
  | .none => false
  | .manual => false
  | .send _ => false
  | .rule _ => false
  | .call _ => false

end Kernel.Laws.Work
