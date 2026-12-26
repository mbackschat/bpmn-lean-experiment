module

public import Kernel.Laws.Step.Offer

/-! # Laws of the step function: skipping a refused offer (DC21)

A round (`Step.roundOf`) keeps the items that fire, or the first of them alone, skipping each item refused. It is the
round of the items a filter keeps, when every item the filter drops is refused (`roundOf_filter`): so
offering only the join slots outside a set of refused ones finds the round `Step.readyJoins` finds. It holds only items
that fire (`roundOf_fires`), and an empty round refused every item (`roundOf_none`). Nothing executable imports this
module.
-/

public section

namespace Kernel.Laws.Step

open Kernel.Step

variable {α β ε : Type} {alone : Bool} {offer : α → Except ε (Option β)}

/-- A round holds only items of its list that fire. -/
theorem roundOf_fires : ∀ {l round : List α}, roundOf alone offer l = .ok round →
    ∀ x ∈ round, x ∈ l ∧ ∃ fired, offer x = .ok (some fired)
  | [], _, ran, x, member => by rw [roundOf_nil] at ran; cases ran; cases member
  | y :: rest, round, ran, x, member => by
    cases tried : offer y with
    | error => rw [roundOf_cons_error rest tried] at ran; cases ran
    | ok found =>
      cases found with
      | none =>
        rw [roundOf_cons_none rest tried] at ran
        exact (roundOf_fires ran x member).imp_left (.tail _)
      | some fired =>
        cases one : alone with
        | true =>
          rw [roundOf_cons_alone rest one tried] at ran
          cases ran
          obtain rfl := List.mem_singleton.mp member
          exact ⟨.head _, fired, tried⟩
        | false =>
          rw [roundOf_cons_some rest one tried] at ran
          cases later : roundOf alone offer rest with
          | error => rw [later] at ran; cases ran
          | ok others =>
            rw [later] at ran
            cases ran
            rcases List.mem_cons.mp member with rfl | inside
            · exact ⟨.head _, fired, tried⟩
            · exact (roundOf_fires later x inside).imp_left (.tail _)

/-- An empty round refused every item. -/
theorem roundOf_none : ∀ {l : List α}, roundOf alone offer l = .ok [] → ∀ x ∈ l, offer x = .ok none
  | [], _, _, member => absurd member List.not_mem_nil
  | y :: rest, ran, x, member => by
    cases tried : offer y with
    | error => rw [roundOf_cons_error rest tried] at ran; cases ran
    | ok found =>
      cases found with
      | none =>
        rw [roundOf_cons_none rest tried] at ran
        rcases List.mem_cons.mp member with rfl | inside
        · exact tried
        · exact roundOf_none ran x inside
      | some fired =>
        cases one : alone with
        | true => rw [roundOf_cons_alone rest one tried] at ran; cases ran
        | false =>
          rw [roundOf_cons_some rest one tried] at ran
          cases later : roundOf alone offer rest <;> rw [later] at ran <;> cases ran

/-- A round that fails fails as one of its items does. -/
theorem roundOf_error {failure : ε} : ∀ {l : List α}, roundOf alone offer l = .error failure →
    ∃ x ∈ l, offer x = .error failure
  | [], ran => by rw [roundOf_nil] at ran; cases ran
  | y :: rest, ran => by
    have later : roundOf alone offer rest = .error failure → ∃ x ∈ y :: rest, offer x = .error failure := fun ran =>
      (roundOf_error ran).imp fun _ found => ⟨.tail _ found.1, found.2⟩
    cases tried : offer y with
    | error => rw [roundOf_cons_error rest tried] at ran; cases ran; exact ⟨y, .head _, tried⟩
    | ok found =>
      cases found with
      | none => exact later (roundOf_cons_none rest tried ▸ ran)
      | some fired =>
        cases one : alone with
        | true => rw [roundOf_cons_alone rest one tried] at ran; cases ran
        | false =>
          rw [roundOf_cons_some rest one tried] at ran
          cases rested : roundOf alone offer rest with
          | error => rw [rested] at ran; cases ran; exact later rested
          | ok => rw [rested] at ran; cases ran

/-- Offering only the items a filter keeps finds the round offering every item finds, when each item it drops is refused:
the skipped offers leave no trace and the kept ones keep their order (DC16). -/
theorem roundOf_filter (p : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, p x = false → offer x = .ok none) → roundOf alone offer l = roundOf alone offer (l.filter p)
  | [], _ => rfl
  | x :: rest, refused => by
    have restRefused : ∀ y ∈ rest, p y = false → offer y = .ok none := fun y member => refused y (.tail _ member)
    have later := roundOf_filter p rest restRefused
    cases kept : p x with
    | false =>
      rw [List.filter_cons, kept, ite_eq_right Bool.false_ne_true, roundOf_cons_none _ (refused x (.head _) kept)]
      exact later
    | true =>
      rw [List.filter_cons, kept, ite_eq_left rfl]
      cases tried : offer x with
      | error => rw [roundOf_cons_error _ tried, roundOf_cons_error _ tried]
      | ok found =>
        cases found with
        | none => rw [roundOf_cons_none _ tried, roundOf_cons_none _ tried]; exact later
        | some =>
          rcases Bool.eq_false_or_eq_true alone with one | one
          · rw [roundOf_cons_alone _ one tried, roundOf_cons_alone _ one tried]
          · rw [roundOf_cons_some _ one tried, roundOf_cons_some _ one tried, later]

end Kernel.Laws.Step
