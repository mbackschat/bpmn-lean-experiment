module

public import Kernel.Step.Budget
import all Kernel.Step.Budget

/-! # Laws of the step function: the closure's budget

`Kernel.Step.Budget`'s `spend` restated, the one module that sees its body: a unit runs, with the closure after it and
the work its scan leaves, only where the step bound leaves a unit and the work bound covers its scan; otherwise the
closure is refused `closure-bound`. `Kernel.Laws.Step` reads its closure laws through these facts. Nothing executable
imports this module.
-/

public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step

/-- No unit runs once the step bound leaves none. -/
theorem spend_none {α β : Type} {work : Nat} {state : State} {run : α → Nat → Except Failure β} :
    spend none work state run = .error (.unsupported "closure-bound") := by
  unfold spend; rfl

/-- A unit the step bound leaves runs unless its scan exceeds the work left. -/
theorem spend_some {α β : Type} {next : α} {work : Nat} {state : State} {run : α → Nat → Except Failure β} :
    spend (some next) work state run =
      if work < state.entryCount then .error (.unsupported "closure-bound") else run next (work - state.entryCount) := by
  unfold spend; rfl

/-- A unit the budget lets run ran with the closure after it, `more` holding one, and the work its scan leaves. -/
theorem spend_ok {α β : Type} {more : Option α} {work : Nat} {state : State} {run : α → Nat → Except Failure β} {out : β}
    (ran : spend more work state run = .ok out) : ∃ next, more = some next ∧ run next (work - state.entryCount) = .ok out := by
  unfold spend at ran
  split at ran
  · cases ran
  · split at ran
    · cases ran
    · exact ⟨_, rfl, ran⟩

/-- A closure fails at a unit on a bound, or as the unit run with the closure after it fails. -/
theorem spend_error {α β : Type} {more : Option α} {work : Nat} {state : State} {run : α → Nat → Except Failure β}
    {failure : Failure} (ran : spend more work state run = .error failure) :
    failure = .unsupported "closure-bound" ∨ ∃ next, more = some next ∧ run next (work - state.entryCount) = .error failure := by
  unfold spend at ran
  split at ran
  · cases ran; exact .inl rfl
  · split at ran
    · cases ran; exact .inl rfl
    · exact .inr ⟨_, rfl, ran⟩

/-- A closure's failure at a unit is its bound's, or `P` when every failure of the unit run with the closure after it is
its bound's or `P`. -/
theorem spend_error_or {α β : Type} {more : Option α} {work : Nat} {state : State} {run : α → Nat → Except Failure β}
    {failure : Failure} {P : Prop} (ran : spend more work state run = .error failure)
    (ran' : ∀ next, more = some next → run next (work - state.entryCount) = .error failure →
      failure = .unsupported "closure-bound" ∨ P) : failure = .unsupported "closure-bound" ∨ P :=
  (spend_error ran).elim .inl fun ⟨next, more, fails⟩ => ran' next more fails

/-- Two runs agree under the budget when they agree on every unit it lets run. -/
theorem spend_congr {α γ β : Type} {more : Option α} {other : Option γ} {work : Nat} {state : State}
    {run : α → Nat → Except Failure β} {run' : γ → Nat → Except Failure β} (none_ : more = none ↔ other = none)
    (same : ∀ next next' left, more = some next → other = some next' → run next left = run' next' left) :
    spend more work state run = spend other work state run' := by
  unfold spend
  cases more <;> cases other <;> simp_all

end Kernel.Laws.Step
