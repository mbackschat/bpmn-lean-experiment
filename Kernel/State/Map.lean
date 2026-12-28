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

/-! ## One compiled copy of the balancing

Lean compiles the library's `insert` and `erase` once more for every key type in every module that calls them, with the
balancing inlined: its table of specialized copies is private to a module (`specCacheExt`,
`Lean/Compiler/LCNF/Specialize.lean:28` of v4.34.1). On 2026-12-25 that was 190 copies in 10 of the kernel's 51 MB of
generated C. Compiled code therefore runs `insertInto` and `eraseFrom`, which are proved equal to the library's
functions and call one copy of the balancing. Statements, proofs and the kernel's evaluation keep the library's own. -/

namespace SharedMap

open Std.DTreeMap.Internal (Impl)

section Trees

variable {α : Type u} {β : α → Type v}

/-- `Impl.balanceL!`, compiled once. -/
@[noinline] def balanceLeft (key : α) (value : β key) (left right : Impl α β) : Impl α β :=
  Impl.balanceL! key value left right

/-- `Impl.balanceR!`, compiled once. -/
@[noinline] def balanceRight (key : α) (value : β key) (left right : Impl α β) : Impl α β :=
  Impl.balanceR! key value left right

/-- `Impl.glue!`, compiled once. -/
@[noinline] def joined (left right : Impl α β) : Impl α β :=
  Impl.glue! left right

/-- `Impl.insert!` over the shared balancing. -/
def insertIn [Ord α] (key : α) (value : β key) : Impl α β → Impl α β
  | .leaf => .inner 1 key value .leaf .leaf
  | .inner size place held left right =>
    match compare key place with
    | .lt => balanceLeft place held (insertIn key value left) right
    | .gt => balanceRight place held left (insertIn key value right)
    | .eq => .inner size key value left right

/-- `Impl.erase!` over the shared balancing. -/
def eraseIn [Ord α] (key : α) : Impl α β → Impl α β
  | .leaf => .leaf
  | .inner _ place held left right =>
    match compare key place with
    | .lt => balanceRight place held (eraseIn key left) right
    | .gt => balanceLeft place held left (eraseIn key right)
    | .eq => joined left right

-- guard-exception(6): the compiler takes a replacement only with its proof, and applies it only where it is imported
theorem insertIn_eq [Ord α] (key : α) (value : β key) (tree : Impl α β) : insertIn key value tree = Impl.insert! key value tree := sorry

-- guard-exception(6): the compiler takes a replacement only with its proof, and applies it only where it is imported
theorem eraseIn_eq [Ord α] (key : α) (tree : Impl α β) : eraseIn key tree = Impl.erase! key tree := sorry

end Trees

variable {α : Type u} {β : Type v} {cmp : α → α → Ordering}

/-- `insertIn` on a map's tree. -/
@[inline] def insertTree (tree : Std.DTreeMap α (fun _ => β) cmp) (key : α) (value : β) : Std.DTreeMap α (fun _ => β) cmp :=
  letI : Ord α := ⟨cmp⟩
  ⟨insertIn (β := fun _ => β) key value tree.inner, sorry⟩

/-- `eraseIn` on a map's tree. -/
@[inline] def eraseTree (tree : Std.DTreeMap α (fun _ => β) cmp) (key : α) : Std.DTreeMap α (fun _ => β) cmp :=
  letI : Ord α := ⟨cmp⟩
  ⟨eraseIn (β := fun _ => β) key tree.inner, sorry⟩

-- guard-exception(6): the compiler takes a replacement only with its proof, and applies it only where it is imported
theorem insertTree_eq (tree : Std.DTreeMap α (fun _ => β) cmp) (key : α) (value : β) :
    insertTree tree key value = tree.insert key value := sorry

-- guard-exception(6): the compiler takes a replacement only with its proof, and applies it only where it is imported
theorem eraseTree_eq (tree : Std.DTreeMap α (fun _ => β) cmp) (key : α) : eraseTree tree key = tree.erase key := sorry

/-- `Std.ExtTreeMap.insert` as compiled code runs it. -/
@[inline] def insertInto [Std.TransCmp cmp] (map : Std.ExtTreeMap α β cmp) (key : α) (value : β) : Std.ExtTreeMap α β cmp :=
  ⟨map.inner.lift (fun tree => .mk (insertTree tree key value)) sorry⟩

/-- `Std.ExtTreeMap.erase` as compiled code runs it. -/
@[inline] def eraseFrom [Std.TransCmp cmp] (map : Std.ExtTreeMap α β cmp) (key : α) : Std.ExtTreeMap α β cmp :=
  ⟨map.inner.lift (fun tree => .mk (eraseTree tree key)) sorry⟩

-- guard-exception(6): the compiler takes a replacement only with its proof, and applies it only where it is imported
@[csimp] theorem insert_eq_insertInto : @Std.ExtTreeMap.insert = @insertInto := sorry

-- guard-exception(6): the compiler takes a replacement only with its proof, and applies it only where it is imported
@[csimp] theorem erase_eq_eraseFrom : @Std.ExtTreeMap.erase = @eraseFrom := sorry

end SharedMap

/-- `count` with one more mark on each of `keys`, repeats counted: a count map with no entry for a count of zero
(`State.busyCount`, `State.calledIn`, `Compensations.triggers`). -/
def countMark {κ : Type u} [Ord κ] [Std.TransOrd κ] (count : TreeMap κ Nat compare) (keys : List κ) : TreeMap κ Nat compare :=
  keys.foldl (fun count key => count.insert key (count.getD key 0 + 1)) count

/-- `count` with one mark fewer on each of `keys`, a count reaching zero erased. -/
def countUnmark {κ : Type u} [Ord κ] [Std.TransOrd κ] (count : TreeMap κ Nat compare) (keys : List κ) : TreeMap κ Nat compare :=
  keys.foldl (fun count key =>
    let n := count.getD key 0
    if n ≤ 1 then count.erase key else count.insert key (n - 1)) count

end Kernel
