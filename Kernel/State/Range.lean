module

public import Kernel.State

/-! # Removal by key range (DC21)

A scope-led key family holds the keys inside a scope occurrence as one interval of its key order (KD1), in either
orientation of that order (`Kernel.State.KeyOrder`): the subtree's root opens the interval in one orientation and closes
it in the other. `eraseRange` therefore never assumes which end the anchor is: it walks away from the anchor in both
directions, each step one successor or predecessor lookup and one erase, and stops at the first key outside, so it costs
O((removed + 1) · log size) whatever the orientation. `Kernel.Laws.State.Range` proves it equal to the filter it replaces
(`eraseRange_eq_filter`) when the anchor and the removed keys form an interval. Part of the State layer.
-/

public section

namespace Kernel

variable {κ ν : Type} [Ord κ] [Std.TransOrd κ]

/-- Erase the keys above `anchor` while `inside` holds, the nearest first; `fuel` bounds the walk by the map's size. -/
def eraseAbove (anchor : κ) (inside : κ → Bool) : Nat → TreeMap κ ν compare → TreeMap κ ν compare
  | 0, m => m
  | fuel + 1, m =>
    match m.getKeyGT? anchor with
    | some k => if inside k then eraseAbove anchor inside fuel (m.erase k) else m
    | none => m

/-- Erase the keys below `anchor` while `inside` holds, the nearest first; `fuel` bounds the walk by the map's size. -/
def eraseBelow (anchor : κ) (inside : κ → Bool) : Nat → TreeMap κ ν compare → TreeMap κ ν compare
  | 0, m => m
  | fuel + 1, m =>
    match m.getKeyLT? anchor with
    | some k => if inside k then eraseBelow anchor inside fuel (m.erase k) else m
    | none => m

/-- Erase the keys `inside` selects, given a key `anchor` that, with them, forms one interval of the key order: the
anchor itself if selected, then the selected keys on either side of it. -/
def eraseRange (m : TreeMap κ ν compare) (anchor : κ) (inside : κ → Bool) : TreeMap κ ν compare :=
  let m := if inside anchor then m.erase anchor else m
  eraseBelow anchor inside m.size (eraseAbove anchor inside m.size m)

end Kernel
