module

public import Kernel.State

/-! # Laws of a keyed map: the submap relation

`Sub after before`: `after` holds some of `before`'s values, each under the same key, the relation a feature slot's
laws state of a map an operation only removes from (DC29). It lies apart from `Kernel.Laws.State.Keyed`, which extends
it with the removals that keep it, so a laws module that only states it does not import the map lemmas. Nothing
executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State.Keyed

variable {κ ν : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ]

/-- `after` holds some of `before`'s values, each under the same key. -/
def Sub (after before : TreeMap κ ν compare) : Prop := ∀ (k : κ) (value : ν), after[k]? = some value → before[k]? = some value

omit [Std.LawfulEqOrd κ] in
theorem Sub.refl (m : TreeMap κ ν compare) : Sub m m := fun _ _ h => h

omit [Std.LawfulEqOrd κ] in
theorem Sub.trans {a b c : TreeMap κ ν compare} (one : Sub b a) (two : Sub c b) : Sub c a :=
  fun k value h => one k value (two k value h)

end Kernel.Laws.State.Keyed
