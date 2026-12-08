module

public import Kernel.IL.Types.Options
import all Kernel.IL.Types.Options

/-! # Laws of the IL's profile options: the counter names a Multi-Instance body binds

This module alone sees `Kernel.IL.Types.Options`' body. Nothing executable imports it.
-/

public section

namespace Kernel.Laws.IL

open Kernel

/-- The counter names CIB-INT-0018 binds, in `cibLocals`' order. -/
theorem multiInstanceCounterNames_eq :
    multiInstanceCounterNames = ["loopCounter", "nrOfInstances", "nrOfActiveInstances", "nrOfCompletedInstances"] := by
  simp only [multiInstanceCounterNames]

end Kernel.Laws.IL
