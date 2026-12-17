module

public import Kernel.Laws.IL.Reads

/-! # Laws of the IL: an incoming flow ends at the element that lists it

The model premise of a join round's turns (`Kernel.Laws.Flow.fires_after`): a flow a gateway lists as incoming leads to that
gateway (`IncomingEnds`), so no two joins list one flow and a firing consumes only its own join slot's arrivals. It lives
in `Laws`, beside `Laws.IL.ReferencesPlaced`, so that the admission registry's laws, which no proof imports (guard 15's
admission cone), can establish it of every admitted program (`Kernel.Laws.AdmissionRegistry.incomingEnds_of_admit`).
Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.IL

open Kernel

/-- Every flow an element lists as incoming leads to it, which admission refuses as `il.reference` otherwise
(`Admission.Flow.listReference`). A cross-cone premise (guard 15), composed with its discharge in
`scripts/kernel-compositions.lean`. -/
def IncomingEnds (program : Program) : Prop :=
  ∀ id element, program.element? id = some element → ∀ flow ∈ element.incoming, program.target? flow = some id

end Kernel.Laws.IL
