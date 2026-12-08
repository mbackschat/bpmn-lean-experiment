module

public import Kernel.IL.Types

/-! # Laws of the IL: elements nest in Scopes of their process

The model premise of the removal bridge (`Kernel.Proofs.Concurrency.Removal`): an element's parent is a Scope of the
element's process, and a top-level element belongs to no called process (`ILNested`). It lives in `Laws`, beside
`Laws.IL.ReferencesPlaced`, so that the admission registry's laws, which no proof imports (guard 15's admission cone),
can establish it of every admitted program (`Kernel.Laws.AdmissionRegistry.ilNested_of_admit`). Nothing executable
imports this module.
-/

@[expose] public section

namespace Kernel.Laws.IL

open Kernel

/-- The IL's nesting the removal bridge reads: an element's parent is a Scope, an element belongs to its parent's
process, a top-level element to none, and an Activity is no Scope. Admission's checks give the first three (every
parent is a Scope listing its child and parent chains end, `Admission.Scopes.membership`; references resolve,
`Admission.Flow.references`); `Kernel.Laws.AdmissionRegistry.ilNested_of_admit` derives them.
A cross-cone premise (guard 15), composed with its discharge in `scripts/kernel-compositions.lean`. -/
structure ILNested (program : Program) : Prop where
  parentsScoped : ∀ id element parent, program.element? id = some element → element.header.parent = some parent →
    ∃ scope, program.element? parent = some scope ∧ scope.scope?.isSome = true
  processes : ∀ id element parent scope, program.element? id = some element → element.header.parent = some parent →
    program.element? parent = some scope → program.processOf element.header = program.processOf scope.header
  tops : ∀ top ∈ program.children none, ∀ element, program.element? top.header.id = some element →
    program.processOf element.header = none
  /-- An Activity has no Scope view. True of every element (`Laws.Step.activity?_scope?`); a field here because neither
  this module, its consumers nor the admission registry's laws may case on `Element` (guard 1), and
  `Laws.Step.Elements` holds guard 15's five importers. -/
  activityUnscoped : ∀ element : Element, element.activity?.isSome = true → element.scope? = none

end Kernel.Laws.IL
