module

public import Kernel.State.Views
import all Kernel.State.Views

/-! # Laws of the value views

What a view of `Kernel.State.Views` says of the value it read. This is the one module that sees the bodies of
`Kernel.State.Views`. Nothing executable imports this module.
-/

public section

namespace Kernel.Laws.State

open Kernel

/-- A value a site reads as a Boolean is that Boolean. -/
theorem asBool_some {value : Value} {held : Bool} (read : value.asBool = .ok (some held)) : value = .bool held := by
  cases value <;> simp_all [Value.asBool]

end Kernel.Laws.State
