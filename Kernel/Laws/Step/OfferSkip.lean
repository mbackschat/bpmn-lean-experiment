module

/-! # Laws of the step function: skipping a refused offer (DC21)

The fold `Step.reoffer?` runs finds the first offer an item yields, skipping each item refused (`firstOf`). It finds
what it finds over the items a filter keeps, when every item the filter drops is refused (`firstOf_filter`), and reads
a mapped or partially mapped list as the fold of the composite (`firstOf_map`, `firstOf_filterMap`): so offering only
the join slots outside a set of refused ones finds the offer `reoffer?` finds. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.Step

/-- One step of the first-found fold: keep an offer found, else try the item. -/
def firstStep {α β ε : Type} (f : α → Except ε (Option β)) (found : Option β) (x : α) : Except ε (Option β) :=
  match found with
  | some _ => .ok found
  | none => f x

/-- The first offer `f` yields over `l`, skipping each item it refuses. -/
def firstOf {α β ε : Type} (f : α → Except ε (Option β)) (l : List α) : Except ε (Option β) :=
  l.foldlM (firstStep f) none

/-- A first-found fold returns `found` once it holds it. -/
theorem foldlM_found {α β ε : Type} (f : α → Except ε (Option β)) (b : β) :
    ∀ l : List α, l.foldlM (firstStep f) (some b) = Except.ok (some b) := by
  intro l
  induction l with
  | nil => rfl
  | cons x rest ih => rw [List.foldlM_cons]; exact ih

theorem firstOf_nil {α β ε : Type} (f : α → Except ε (Option β)) : firstOf f [] = .ok none := rfl

/-- A first-found fold over a list headed by an item it refuses is the fold over the rest. -/
theorem firstOf_cons_none {α β ε : Type} {f : α → Except ε (Option β)} {x : α} (l : List α) (refused : f x = .ok none) :
    firstOf f (x :: l) = firstOf f l := by
  simp only [firstOf, List.foldlM_cons, firstStep, refused, bind, Except.bind]

/-- A first-found fold over a list headed by an item it does not refuse is that item's offer. -/
theorem firstOf_cons_found {α β ε : Type} {f : α → Except ε (Option β)} {x : α} (l : List α)
    (found : f x ≠ .ok none) : firstOf f (x :: l) = f x := by
  simp only [firstOf, List.foldlM_cons, firstStep, bind, Except.bind]
  cases fx : f x with
  | error e => rfl
  | ok o =>
    cases o with
    | none => exact absurd fx found
    | some b => exact foldlM_found f b l

/-- Offering only the items a filter keeps finds what offering every item finds, when each item it drops is refused:
the skipped offers leave no trace and the kept ones run in the same order (DC16). -/
theorem firstOf_filter {α β ε : Type} (f : α → Except ε (Option β)) (p : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, p x = false → f x = .ok none) → firstOf f l = firstOf f (l.filter p)
  | [], _ => rfl
  | x :: rest, refused => by
    have restRefused : ∀ y ∈ rest, p y = false → f y = .ok none := fun y member => refused y (.tail _ member)
    cases kept : p x with
    | false =>
      rw [List.filter_cons, kept, ite_eq_right Bool.false_ne_true, firstOf_cons_none _ (refused x (.head _) kept)]
      exact firstOf_filter f p rest restRefused
    | true =>
      rw [List.filter_cons, kept, ite_eq_left rfl]
      by_cases fx : f x = .ok none
      · rw [firstOf_cons_none _ fx, firstOf_cons_none _ fx]
        exact firstOf_filter f p rest restRefused
      · rw [firstOf_cons_found _ fx, firstOf_cons_found _ fx]

/-- A first-found fold over a mapped list is the fold of the composite. -/
theorem firstOf_map {α γ β ε : Type} (g : γ → α) (f : α → Except ε (Option β)) :
    ∀ l : List γ, firstOf f (l.map g) = firstOf (fun x => f (g x)) l
  | [] => rfl
  | x :: rest => by
    rw [List.map_cons]
    by_cases fx : f (g x) = .ok none
    · rw [firstOf_cons_none _ fx, firstOf_cons_none (f := fun x => f (g x)) _ fx]
      exact firstOf_map g f rest
    · rw [firstOf_cons_found _ fx, firstOf_cons_found (f := fun x => f (g x)) _ fx]

/-- A first-found fold over the items a partial map finds is the fold that treats an item it finds nothing for as
refused. -/
theorem firstOf_filterMap {α γ β ε : Type} (g : γ → Option α) (f : α → Except ε (Option β)) :
    ∀ l : List γ, firstOf f (l.filterMap g) = firstOf (fun x => (g x).elim (.ok none) f) l
  | [] => rfl
  | x :: rest => by
    cases gx : g x with
    | none =>
      rw [List.filterMap_cons, gx, firstOf_cons_none (f := fun x => (g x).elim (.ok none) f) _ (by simp [gx])]
      exact firstOf_filterMap g f rest
    | some a =>
      rw [List.filterMap_cons, gx]
      by_cases fa : f a = .ok none
      · rw [firstOf_cons_none _ fa, firstOf_cons_none (f := fun x => (g x).elim (.ok none) f) _ (by simp [gx, fa])]
        exact firstOf_filterMap g f rest
      · rw [firstOf_cons_found _ fa, firstOf_cons_found (f := fun x => (g x).elim (.ok none) f) _ (by simp [gx, fa])]
        simp [gx]

end Kernel.Laws.Step
