module

public import Kernel.State.Failure
public import Kernel.IL.Values

/-! # Admitting values

An input's values checked against the portable value domain (`Kernel.IL.Values`) before its transition. `Step` and the
features share it here because they never import each other, through `Kernel.Hooks`, which re-exports it.
-/

public section

namespace Kernel

/-- Refuse an input whose values leave the domain `bounds` sets, before its transition: rejected whole, never
truncated. -/
def admitValues (bounds : Bounds) (values : List Value) : Except Failure Unit :=
  if values.all (inValueDomain bounds) then .ok () else .error (.rejected "value-outside-domain")

end Kernel
