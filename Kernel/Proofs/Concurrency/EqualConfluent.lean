module

/-! # Spike: schedules whose bursts commute end alike

The composition K5b needs, with no kernel fact in it: a system of units, each run under what the unit before it drains. What an
enabled unit starts runs in a burst nothing else interrupts: a signal its batch, a token every signal its work queues. Where
each two bursts that may start in a state commute unit by unit (`Duel`), one complete schedule from there decides every other:
each enabled unit runs, and leaves a complete schedule one unit shorter with the same end (`completes_any`). No bound on a
burst and no termination is assumed, since a burst beside a complete schedule is no longer than that schedule. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal.Confluent

/-- Units that run on states, each enabled under what is drained there. -/
structure System (σ α δ : Type) where
  enabled : δ → α → σ → Prop
  run : α → σ → Option σ
  drains : α → δ

variable {σ α δ : Type} {S : System σ α δ}

/-- A complete schedule of `n` units from a state to `e`, where nothing is enabled. -/
inductive Completes (S : System σ α δ) : δ → σ → Nat → σ → Prop where
  | done {d s} : (∀ u, ¬ S.enabled d u s) → Completes S d s 0 s
  | step {d u s m n e} : S.enabled d u s → S.run u s = some m → Completes S (S.drains u) m n e → Completes S d s (n + 1) e

theorem Completes.redrained {d d' : δ} {s e : σ} {n : Nat} (same : ∀ u, S.enabled d u s ↔ S.enabled d' u s) (complete : Completes S d s n e) :
    Completes S d' s n e := by
  cases complete with
  | done none_ => exact .done fun u enabled => none_ u ((same u).mpr enabled)
  | step enabled ran rest => exact .step ((same _).mp enabled) ran rest

/-- What is drained after the units `us`, from `d`. -/
def after (S : System σ α δ) (d : δ) (us : List α) : δ := us.foldl (fun _ u => S.drains u) d

theorem after_snoc (d : δ) (us : List α) (u : α) : after S d (us ++ [u]) = S.drains u := by simp [after]

theorem after_after (d : δ) (us vs : List α) : after S (after S d us) vs = after S d (us ++ vs) := by simp [after]

theorem after_of_ne {d d' : δ} {us : List α} (some_ : us ≠ []) : after S d us = after S d' us := by
  cases us with
  | nil => exact absurd rfl some_
  | cons u us => rfl

/-- Units that run one after the other, each enabled. -/
inductive Goes (S : System σ α δ) : δ → σ → List α → σ → Prop where
  | nil {d s} : Goes S d s [] s
  | snoc {d s us m u t} : Goes S d s us m → S.enabled (after S d us) u m → S.run u m = some t → Goes S d s (us ++ [u]) t

theorem Goes.completes {d : δ} {s t e : σ} {us : List α} (goes : Goes S d s us t) :
    ∀ {n}, Completes S (after S d us) t n e → Completes S d s (us.length + n) e := by
  induction goes with
  | nil => intro n rest; simpa [after] using rest
  | @snoc us m u t _ enabled ran ih =>
    intro n rest
    rw [after_snoc] at rest
    have := ih (.step enabled ran rest)
    simpa [List.length_append, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this

/-- Units of one burst that run one after the other, enabled or not. -/
inductive Burst (S : System σ α δ) (mine : σ → α → Prop) : σ → List α → σ → Prop where
  | nil {s} : Burst S mine s [] s
  | snoc {s us m u t} : Burst S mine s us m → mine m u → S.run u m = some t → Burst S mine s (us ++ [u]) t

/-- What ran enabled, and of the one burst, which was not over. -/
inductive Own (S : System σ α δ) (mine : σ → α → Prop) (rested : σ → Prop) : δ → σ → List α → σ → Prop where
  | nil {d s} : Own S mine rested d s [] s
  | snoc {d s us m u t} : Own S mine rested d s us m → (us = [] ∨ ¬ rested m) → S.enabled (after S d us) u m → mine m u → S.run u m = some t → Own S mine rested d s (us ++ [u]) t

/-- **One side of two bursts that may start in `s`**: `mine` the units of the one, `theirs` of the other, `rested` where the one is
over. `cell` is the one fact about two units; the others say which units the system enables. -/
structure Side (S : System σ α δ) (d : δ) (s : σ) (mixed : σ → Prop) (mine theirs : σ → α → Prop) (rested rested' : σ → Prop) : Prop where
  keeps : ∀ {m u a}, mixed m → mine m u → S.run u m = some a → mixed a
  /-- A unit of the one leaves a unit of the other standing, with the same outcome, and the two run in either order to one state. -/
  cell : ∀ {m u v a}, mixed m → mine m u → theirs m v → S.run u m = some a → theirs a v ∧ (S.run v m = none → S.run v a = none) ∧
    ∀ b, S.run v m = some b → mine b u ∧ ∃ c, S.run v a = some c ∧ S.run u b = some c
  /-- Until the burst is over something is enabled, and only units of it. -/
  holds : ∀ {us a}, us ≠ [] → Goes S d s us a → Burst S mine s us a → ¬ rested a →
    (∃ u, S.enabled (after S d us) u a) ∧ ∀ u, S.enabled (after S d us) u a → mine a u
  /-- Once it is over, the other's units, until the other is over, are enabled as they were without it. -/
  lifts : ∀ {us a vs b m v}, us ≠ [] → (vs = [] ∨ ¬ rested' b) → Goes S d s us a → Burst S mine s us a → rested a → Goes S d s vs b → Burst S theirs s vs b → Burst S mine b us m →
    Burst S theirs a vs m → theirs b v → S.enabled (after S d vs) v b → S.enabled (after S (after S d us) vs) v m

/-- **Two bursts that may start in `s`, by `x` and by `y`, commute.** -/
structure Duel (S : System σ α δ) (d : δ) (s : σ) (x y : α) (mixed : σ → Prop) (mine theirs : σ → α → Prop) (rested rested' : σ → Prop) : Prop where
  start : mixed s
  first : mine s x
  second : theirs s y
  one : Side S d s mixed mine theirs rested rested'
  other : Side S d s mixed theirs mine rested' rested
  /-- Once both are over, what is enabled does not tell which ended last. -/
  meets : ∀ {us a vs b m}, us ≠ [] → vs ≠ [] → Goes S d s us a → Goes S d s vs b → Burst S mine s us a → Burst S theirs s vs b → rested a → rested' b → Burst S mine b us m → Burst S theirs a vs m →
    ∀ u, S.enabled (after S (after S d us) vs) u m ↔ S.enabled (after S (after S d vs) us) u m

section Grid

variable {d : δ} {s : σ} {mixed : σ → Prop} {mine theirs : σ → α → Prop} {rested rested' : σ → Prop}

theorem Side.mixes (side : Side S d s mixed mine theirs rested rested') {b m : σ} {us : List α} (burst : Burst S mine b us m) : mixed b → mixed m := by
  induction burst with
  | nil => exact id
  | snoc _ own ran ih => exact fun at_ => side.keeps (ih at_) own ran

/-- A burst leaves a unit of the other standing with its outcome, and may run after it. -/
theorem Side.strips (side : Side S d s mixed mine theirs rested rested') {b m : σ} {us : List α} (burst : Burst S mine b us m) {v : α} (at_ : mixed b)
    (stands : theirs b v) : theirs m v ∧ (S.run v b = none → S.run v m = none) ∧
      ∀ b', S.run v b = some b' → ∃ m', S.run v m = some m' ∧ Burst S mine b' us m' := by
  induction burst with
  | nil => exact ⟨stands, id, fun b' ran => ⟨b', ran, .nil⟩⟩
  | snoc before own ran ih =>
    obtain ⟨stands', fails, goes⟩ := ih
    have at' := side.mixes before at_
    obtain ⟨left, none_, some_⟩ := side.cell at' own stands' ran
    refine ⟨left, fun failed => none_ (fails failed), fun b' ran' => ?_⟩
    obtain ⟨m', step, along⟩ := goes b' ran'
    obtain ⟨own', c, one, two⟩ := some_ m' step
    exact ⟨c, one, .snoc along own' two⟩

theorem Burst.ends {b m : σ} {us : List α} (burst : Burst S mine b us m) : us.foldlM (fun s u => S.run u s) b = some m := by
  induction burst with
  | nil => rfl
  | snoc _ _ ran ih => rw [List.foldlM_append, ih]; simp [ran]

theorem Burst.still {b m : σ} (burst : Burst S mine b [] m) : m = b := (Option.some.inj burst.ends).symm

theorem Own.goes {us : List α} {t : σ} (own : Own S mine rested d s us t) : Goes S d s us t := by
  induction own with
  | nil => exact .nil
  | snoc _ _ enabled _ ran ih => exact ih.snoc enabled ran

theorem Own.burst {us : List α} {t : σ} (own : Own S mine rested d s us t) : Burst S mine s us t := by
  induction own with
  | nil => exact .nil
  | snoc _ _ _ mine_ ran ih => exact ih.snoc mine_ ran

theorem Own.mixes {us : List α} {t : σ} (own : Own S mine rested d s us t) (keeps : ∀ {m u a}, mixed m → mine m u → S.run u m = some a → mixed a)
    (at_ : mixed s) : mixed t := by
  induction own with
  | nil => exact at_
  | snoc _ _ _ mine_ ran ih => exact keeps ih mine_ ran

/-- Once the one burst is over, the other runs after it, enabled as it was without it. -/
theorem Side.follows (side : Side S d s mixed mine theirs rested rested') (at_ : mixed s) (back : ∀ {m u a}, mixed m → theirs m u → S.run u m = some a → mixed a)
    {us : List α} {a : σ} (some_ : us ≠ []) (ran : Own S mine rested d s us a) (over : rested a) {vs : List α} {b : σ} (other : Own S theirs rested' d s vs b) :
    ∃ m, Goes S (after S d us) a vs m ∧ Burst S theirs a vs m ∧ Burst S mine b us m := by
  induction other with
  | nil => exact ⟨a, .nil, .nil, ran.burst⟩
  | @snoc vs m v t before open_ enabled own ranV ih =>
    obtain ⟨m', goes, along, across⟩ := ih
    have mixedM : mixed m := before.mixes back at_
    obtain ⟨stands, _, strip⟩ := side.strips across mixedM own
    obtain ⟨t', ranV', across'⟩ := strip t ranV
    exact ⟨t', goes.snoc (side.lifts some_ open_ ran.goes ran.burst over before.goes before.burst across along own enabled) ranV', along.snoc stands ranV', across'⟩

end Grid

/-- **One complete schedule decides every other.** Where bursts that may start together commute, each unit enabled beside a complete
schedule runs, and what it leaves has a complete schedule one unit shorter with the same end. -/
theorem completes_any {good : δ → σ → Prop} (keeps : ∀ {d u s m}, good d s → S.enabled d u s → S.run u s = some m → good (S.drains u) m)
    (duels : ∀ {d s x y}, good d s → S.enabled d x s → S.enabled d y s → x ≠ y →
      ∃ mixed mine theirs rested rested', Duel S d s x y mixed mine theirs rested rested') :
    ∀ (n : Nat) {d : δ} {s e : σ}, good d s → Completes S d s n e → ∀ {y}, S.enabled d y s →
      ∃ k t, n = k + 1 ∧ S.run y s = some t ∧ Completes S (S.drains y) t k e := by
  have along : ∀ {d s us t}, good d s → Goes S d s us t → good (after S d us) t := by
    intro d s us t at_ goes
    induction goes with
    | nil => exact at_
    | snoc _ enabled ran ih => rw [after_snoc]; exact keeps ih enabled ran
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro d s e at_ complete y enabledY
    cases complete with
    | done none_ => exact absurd enabledY (none_ y)
    | @step _ x _ m n' _ enabledX ranX rest =>
    by_cases same : x = y
    · subst same; exact ⟨n', m, rfl, ranX, rest⟩
    obtain ⟨mixed, mine, theirs, rested, rested', duel⟩ := duels at_ enabledX enabledY same
    -- The burst of `x`, read off the complete schedule.
    have burst : ∀ (k : Nat) {us a}, us ≠ [] → Own S mine rested d s us a → Completes S (after S d us) a k e →
        ∃ xs a' k', xs ≠ [] ∧ Own S mine rested d s xs a' ∧ rested a' ∧ Completes S (after S d xs) a' k' e ∧ xs.length + k' = us.length + k := by
      intro k
      induction k with
      | zero =>
        intro us a some_ own complete
        by_cases over : rested a
        · exact ⟨us, a, 0, some_, own, over, complete, rfl⟩
        · obtain ⟨⟨u, enabled⟩, _⟩ := duel.one.holds some_ own.goes own.burst over
          cases complete with
          | done none_ => exact absurd enabled (none_ u)
      | succ k ihk =>
        intro us a some_ own complete
        by_cases over : rested a
        · exact ⟨us, a, k + 1, some_, own, over, complete, rfl⟩
        · cases complete with
          | @step _ u _ m _ _ enabled ran rest =>
            obtain ⟨xs, a', k', facts⟩ := ihk (us := us ++ [u]) (by simp)
              (own.snoc (.inr over) enabled ((duel.one.holds some_ own.goes own.burst over).2 u enabled) ran) (by rw [after_snoc]; exact rest)
            exact ⟨xs, a', k', facts.1, facts.2.1, facts.2.2.1, facts.2.2.2.1, by have := facts.2.2.2.2; simp at this; omega⟩
    obtain ⟨xs, a, k, someX, ownX, over, completeA, length⟩ := burst n' (us := [x]) (by simp)
      (.snoc (us := []) .nil (.inl rfl) enabledX duel.first ranX) (by simpa [after] using rest)
    have length : xs.length + k = n' + 1 := by simp at length; omega
    have positive : 0 < xs.length := List.length_pos_iff.mpr someX
    have goodA := along at_ ownX.goes
    -- The other burst, grown beside the complete schedule until it is over.
    have grown : ∀ (j : Nat) {ys b v}, ys ≠ [] → Own S theirs rested' d s ys b → Burst S mine b xs v → Goes S (after S d xs) a ys v → Burst S theirs a ys v →
        Completes S (after S (after S d xs) ys) v j e → j < n' + 1 → Completes S (after S d ys) b (xs.length + j) e := by
      intro j
      induction j using Nat.strongRecOn with
      | ind j ihj =>
        intro ys b v someY ownY acrossX goesA acrossY complete less
        have mixedB := duel.other.mixes ownY.burst duel.start
        by_cases ended : rested' b
        · -- The other burst is over, so the first may follow it.
          obtain ⟨v', goes, along', _⟩ := duel.other.follows duel.start duel.one.keeps someY ownY ended ownX
          obtain rfl : v = v' := Option.some.inj (acrossX.ends.symm.trans along'.ends)
          refine goes.completes ?_
          exact complete.redrained (duel.meets someX someY ownX.goes ownY.goes ownX.burst ownY.burst over ended acrossX acrossY)
        · obtain ⟨⟨z, enabledZ⟩, only⟩ := duel.other.holds someY ownY.goes ownY.burst ended
          have ownZ := only z enabledZ
          have enabledZ' := duel.one.lifts someX (.inr ended) ownX.goes ownX.burst over ownY.goes ownY.burst acrossX acrossY ownZ enabledZ
          obtain ⟨j', v', rfl, ranZ', complete'⟩ := ih j (by omega) (along goodA goesA) complete enabledZ'
          obtain ⟨stands, fails, strip⟩ := duel.one.strips acrossX mixedB ownZ
          cases ranZ : S.run z b with
          | none => rw [fails ranZ] at ranZ'; cases ranZ'
          | some b' =>
            obtain ⟨v'', ranV, acrossX'⟩ := strip b' ranZ
            rw [ranZ'] at ranV; cases ranV
            have next := ihj j' (by omega) (ys := ys ++ [z]) (by simp) (ownY.snoc (.inr ended) enabledZ ownZ ranZ) acrossX'
              (goesA.snoc enabledZ' ranZ') (acrossY.snoc stands ranZ') (by rw [after_snoc]; exact complete') (by omega)
            rw [after_snoc] at next
            exact .step enabledZ ranZ next
    have enabledY' := duel.one.lifts someX (.inl rfl) ownX.goes ownX.burst over .nil .nil ownX.burst .nil duel.second enabledY
    obtain ⟨k', v, rfl, ranY', complete'⟩ := ih k (by omega) goodA completeA enabledY'
    obtain ⟨stands, fails, strip⟩ := duel.one.strips ownX.burst duel.start duel.second
    cases ranY : S.run y s with
    | none => rw [fails ranY] at ranY'; cases ranY'
    | some t =>
      obtain ⟨v', ranV, acrossX⟩ := strip t ranY
      rw [ranY'] at ranV; cases ranV
      have next := grown k' (ys := [y]) (by simp) (.snoc (us := []) .nil (.inl rfl) enabledY duel.second ranY) acrossX
        (.snoc (us := []) .nil enabledY' ranY') (.snoc (us := []) .nil stands ranY') (by simpa [after] using complete') (by omega)
      exact ⟨xs.length + k', t, by omega, rfl, by simpa [after] using next⟩

/-- **Two complete schedules from one state end in one state**, after as many units, and none fails. -/
theorem completes_one {good : δ → σ → Prop} (keeps : ∀ {d u s m}, good d s → S.enabled d u s → S.run u s = some m → good (S.drains u) m)
    (duels : ∀ {d s x y}, good d s → S.enabled d x s → S.enabled d y s → x ≠ y →
      ∃ mixed mine theirs rested rested', Duel S d s x y mixed mine theirs rested rested') :
    ∀ {n : Nat} {d : δ} {s e : σ}, good d s → Completes S d s n e →
      (∀ {us t}, Goes S d s us t → (∀ u, S.enabled (after S d us) u t → S.run u t ≠ none) ∧ ((∀ u, ¬ S.enabled (after S d us) u t) → t = e)) := by
  intro n d s e at_ complete us t goes
  suffices ∃ k, Completes S (after S d us) t k e ∧ good (after S d us) t by
    obtain ⟨k, rest, at'⟩ := this
    refine ⟨fun u enabled failed => ?_, fun none_ => ?_⟩
    · obtain ⟨_, _, _, ran, _⟩ := completes_any keeps duels k at' rest enabled
      rw [failed] at ran; cases ran
    · cases rest with
      | done => rfl
      | step enabled => exact absurd enabled (none_ _)
  induction goes with
  | nil => exact ⟨n, complete, at_⟩
  | snoc _ enabled ran ih =>
    obtain ⟨k, rest, at'⟩ := ih
    obtain ⟨k', t', _, ran', rest'⟩ := completes_any keeps duels k at' rest enabled
    rw [ran] at ran'; cases ran'
    exact ⟨k', by rw [after_snoc]; exact ⟨rest', keeps at' enabled ran⟩⟩

end Kernel.Proofs.Concurrency.Equal.Confluent
