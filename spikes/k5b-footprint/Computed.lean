module

public import Init.WF

/-! # Spike (K5b, seventeenth pilot): the kernel's step, evaluated in a proof

A recursion on a measure rests on a proof that Lean's kernel does not unfold, so `Kernel.Step.step` stops at the first sort or tree minimum when a proof evaluates it. `fueled` is the
same recursion on another proof of the same proposition, one that unfolds 4096 times before it meets the old one. The two are equal by proof irrelevance, so nothing is assumed.
`computable!` (Copying) puts it into a copy of a closed definition. -/

@[expose] public section

namespace K5bComputed

universe u v

variable {α : Sort u} {C : α → Sort v} {r : α → α → Prop}

@[reducible] def guarded : Nat → WellFounded r → WellFounded r
  | 0, given => given
  | n + 1, given => ⟨fun x => ⟨x, fun y _ => (guarded n given).apply y⟩⟩

noncomputable def fueled (given : WellFounded r) (F : ∀ x, (∀ y, r y x → C y) → C x) (x : α) : C x := WellFounded.fix (guarded 4096 given) F x

theorem fueled_eq : @WellFounded.fix.{u, v} = @fueled.{u, v} := rfl

end K5bComputed

#print axioms K5bComputed.fueled_eq
