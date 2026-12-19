module

public import Kernel.State.Input

/-! # Kernel runtime state: what fires a subscription

The variable write a Conditional item is offered, and what a firing carries to the one owner of `Trigger`.
-/

public section

namespace Kernel

/-- Every write logs, a same-value update included (PC-CONDITION-01, PC-CONDITION-04), but not the variables a scope
occurrence is entered with: those reach the journal alone (`WriteFact`), so they fire no Conditional and release
nothing. -/
structure WriteEvent where
  scope : ScopeOccurrenceId
  name : String
  kind : VariableEvent

/-- What fired a subscription. -/
inductive Fired where
  -- guard-exception(3): what a firing carried, handed to the one owner of `Trigger`; it adds no dispatch of its own.
  | timer (logicalTimeMs : Nat)
  | message (delivery : DeliveryInput)
  | signal (firing : SignalFiring)
  | condition (write : Option WriteEvent)

end Kernel
