/-! # Spike (K5b gate 2b): the common-tail case of `Square`

Gate 2 named a fifth exchange shape, the "drained square", from 32 B8 pairs it closed only by search. Comparing ends by
full `State` and actions by their full unit key (`FullState.lean`) closes every one of them by a common tail instead:
`x;y;w ≡ y;x;w`, where `w` is `y`'s own forced stretch after `x` (|w| = 1 is gate 2's three-step square, |w| = 2 the
rest). This file is the case adapter for it, over a copy of gate 2's abstract definitions (`spikes/k5b-induction/
Induction.lean`, which is no library module, so it cannot be imported): `ps = y :: w`, `qs = x :: w`. -/

namespace K5bInd2.Tail

structure Sys (γ α : Type) where
  offered : γ → α → Prop
  run : α → γ → Option γ

variable {γ α : Type} {S : Sys γ α}

inductive Runs (S : Sys γ α) : γ → List α → γ → Prop where
  | nil {c} : Runs S c [] c
  | cons {c a c' as m} : S.offered c a → S.run a c = some c' → Runs S c' as m → Runs S c (a :: as) m

def Guided (S : Sys γ α) : γ → List α → Prop
  | _, [] => True
  | c, a :: as => S.offered c a ∧ ∀ c', S.run a c = some c' → Guided S c' as

def SquareAt (S : Sys γ α) (Close : γ → γ → Prop) (c : γ) (x y : α) : Prop :=
  ∀ {a}, S.run x c = some a → ∃ ps, Guided S a ps ∧ ∀ m, Runs S a ps m →
    ∃ b, S.run y c = some b ∧ ∃ qs m', Runs S b qs m' ∧ qs.length = ps.length ∧ Close m m'

/-- **The common-tail square** `x;y;w ≡ y;x;w`: after `x`, `y` and then the tail `w` are guided; once they ran, `y`
then `x` succeed from `c` and the same tail `w` runs to an end related by `Close`. Gate 2's `ofThreeStep` is the case
`w = [r]`. -/
theorem SquareAt.ofCommonTail {Close : γ → γ → Prop} {c : γ} {x y : α} (w : List α)
    (stands : ∀ {a}, S.run x c = some a → S.offered a y)
    (tail : ∀ {a a'}, S.run x c = some a → S.run y a = some a' → Guided S a' w)
    (back : ∀ {a a' m}, S.run x c = some a → S.run y a = some a' → Runs S a' w m →
      ∃ b, S.run y c = some b ∧ S.offered b x ∧ ∃ b', S.run x b = some b' ∧ ∃ m', Runs S b' w m' ∧ Close m m') :
    SquareAt S Close c x y := by
  intro a ranX
  refine ⟨y :: w, ⟨stands ranX, fun a' ranY => tail ranX ranY⟩, fun m run => ?_⟩
  cases run with
  | cons _ ranY rest =>
    obtain ⟨b, ranYc, offX, b', ranXb, m', run', close⟩ := back ranX ranY rest
    exact ⟨b, ranYc, x :: w, m', .cons offX ranXb run', rfl, close⟩

/-- Gate 2's three-step square is the common tail of one root. -/
theorem SquareAt.ofThreeStep' {Close : γ → γ → Prop} {c : γ} {x y r : α}
    (stands : ∀ {a}, S.run x c = some a → S.offered a y)
    (rooted : ∀ {a a'}, S.run x c = some a → S.run y a = some a' → S.offered a' r)
    (back : ∀ {a a' m}, S.run x c = some a → S.run y a = some a' → S.run r a' = some m →
      ∃ b, S.run y c = some b ∧ S.offered b x ∧ ∃ b', S.run x b = some b' ∧ S.offered b' r ∧
        ∃ m', S.run r b' = some m' ∧ Close m m') : SquareAt S Close c x y :=
  SquareAt.ofCommonTail [r] stands (fun ranX ranY => ⟨rooted ranX ranY, fun _ _ => trivial⟩)
    fun ranX ranY run => by
      cases run with
      | cons _ ranR rest =>
        cases rest
        obtain ⟨b, ranYc, offX, b', ranXb, offR, m', ranRb, close⟩ := back ranX ranY ranR
        exact ⟨b, ranYc, offX, b', ranXb, m', .cons offR ranRb .nil, close⟩

end K5bInd2.Tail

