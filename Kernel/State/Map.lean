module

public import Std.Data.ExtTreeMap

/-! # Kernel maps

The kernel's one import of a container from outside the kernel (guard 4): a transparent alias of `Std.ExtTreeMap`,
the extensional ordered map the state's maps are (KD1), so they keep its lemmas and its equality, and the count maps'
upkeep (`countMark`, `countUnmark`). Part of `Kernel.State`, which re-exports it.
-/

public section

namespace Kernel

universe u v

/-- An ordered map from `α` to `β` under `cmp`, equal when its entries are. -/
abbrev TreeMap (α : Type u) (β : Type v) (cmp : α → α → Ordering) := Std.ExtTreeMap α β cmp

/-- `count` with one more mark on each of `keys`, repeats counted: a count map with no entry for a count of zero
(`State.busyCount`, `State.calledIn`, `Compensations.triggers`). -/
@[expose] def countMark {κ : Type u} [Ord κ] [Std.TransOrd κ] (count : TreeMap κ Nat compare) (keys : List κ) : TreeMap κ Nat compare :=
  keys.foldl (fun count key => count.insert key (count.getD key 0 + 1)) count

/-- `count` with one mark fewer on each of `keys`, a count reaching zero erased. -/
@[expose] def countUnmark {κ : Type u} [Ord κ] [Std.TransOrd κ] (count : TreeMap κ Nat compare) (keys : List κ) : TreeMap κ Nat compare :=
  keys.foldl (fun count key =>
    let n := count.getD key 0
    if n ≤ 1 then count.erase key else count.insert key (n - 1)) count

end Kernel
