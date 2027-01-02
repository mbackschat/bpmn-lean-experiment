module

public import Kernel.State

/-! # Step: running a deferred action

What a deferred token (`Token.deferred`) does when the closure reaches it, which `Kernel.Step` runs as that token's
micro-step. Each action is refused until its producer is built.
-/

public section

namespace Kernel.Step

/-- Run a deferred action, each refused by its own code. -/
def runDeferred : DeferredAction → Outcome
  | .fire _ _ _ => .error (.unsupported "deferred-fire") -- dynamic-only(mechanism PLAN:G): no firing is queued behind another handler's work yet
  | .cancel _ => .error (.unsupported "deferred-cancel") -- dynamic-only(mechanism PLAN:G): a modification's instruction, a command, which no admission sees
  | .place _ _ _ _ => .error (.unsupported "deferred-place") -- dynamic-only(mechanism PLAN:G): a modification's instruction, a command, which no admission sees

end Kernel.Step
