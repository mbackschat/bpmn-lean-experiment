module

public import Std.Data.ExtTreeMap
import all Std.Data.DTreeMap.Internal.WF.Defs
import all Std.Data.DTreeMap.Internal.Ordered
import all Std.Data.DTreeMap.Internal.Balanced
import all Std.Data.DTreeMap.Internal.Def

/-! # Spike (K5b, seventeenth pilot): a tree map written down with its proof

A tree map holds a proof that its tree is ordered and balanced. For a tree that is written down, `sound` reads that proof off a check that Lean's kernel evaluates. -/

@[expose] public section

namespace K5bChecked

open Std Std.DTreeMap.Internal Std.DTreeMap.Internal.Impl

universe u v

variable {α : Type u} {β : α → Type v}

def weighed : Impl α β → Bool
  | .leaf => true
  | .inner n _ _ l r => weighed l && weighed r && (decide (l.size + r.size ≤ 1) || (decide (l.size ≤ delta * r.size) && decide (r.size ≤ delta * l.size))) && n == l.size + 1 + r.size

def rising (cmp : α → α → Ordering) : List ((a : α) × β a) → Bool
  | [] => true
  | x :: xs => xs.all (fun y => cmp x.1 y.1 == .lt) && rising cmp xs

theorem balanced_of : ∀ (t : Impl α β), weighed t = true → t.Balanced
  | .leaf, _ => .leaf
  | .inner n k w l r, given => by
    simp only [weighed, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at given
    exact .inner (balanced_of l given.1.1.1) (balanced_of r given.1.1.2) given.1.2 given.2

theorem rising_of (cmp : α → α → Ordering) : ∀ (l : List ((a : α) × β a)), rising cmp l = true → l.Pairwise fun a b => cmp a.1 b.1 = .lt
  | [], _ => .nil
  | x :: xs, given => by
    simp only [rising, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at given
    exact .cons given.1 (rising_of cmp xs given.2)

theorem sound (cmp : α → α → Ordering) (t : Impl α β) (given : (weighed t && rising cmp t.toListModel) = true) : letI : Ord α := ⟨cmp⟩; t.WF := by
  simp only [Bool.and_eq_true] at given
  letI : Ord α := ⟨cmp⟩
  exact .wf (balanced_of t given.1) (rising_of cmp _ given.2)

end K5bChecked

#print axioms K5bChecked.sound
