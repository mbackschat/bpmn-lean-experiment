import Kernel.Laws.AdmissionRegistry
import Kernel.Hooks

/-! Scratch (K5b layers, C6): in P6's domain (`Admitted`: admission accepts the program and it selects
`orderInvariant`) no element frames its occurrences, because `localValues = activityLocals` needs the fixed schedule
(`Admission.Profile.orderClasses`, `unclaimed`) and `standards_of_admit` fixes every other option at its standards
reading. So `Ctx.requireFrame` (`own-frame-gone`) never fails there, and the R-49 frame checks need no locality
argument inside P6's claim: they are unreachable, not local. -/

namespace K5bLayers

open Kernel

theorem framesElement_admitted {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (invariant : program.options.branchSchedule = .orderInvariant) (element : Element) :
    program.framesElement element = false := by
  have standards := Laws.AdmissionRegistry.standards_of_admit admitted invariant
  unfold Program.framesElement
  rw [standards]
  rfl

theorem requireFrame_admitted {ctx : Ctx} (admitted : AdmissionRegistry.admit ctx.program = none)
    (invariant : ctx.program.options.branchSchedule = .orderInvariant) (state : State) (element : ElementId)
    (occurrence : OccurrenceId) : ctx.requireFrame state element occurrence = .ok () := by
  have frames := framesElement_admitted admitted invariant
  have none : (ctx.program.element? element).any ctx.program.framesElement = false := by
    cases ctx.program.element? element <;> simp [frames]
  simp only [Ctx.requireFrame, none, Bool.false_and, Bool.false_eq_true, ite_false]

#print axioms framesElement_admitted
#print axioms requireFrame_admitted

end K5bLayers
