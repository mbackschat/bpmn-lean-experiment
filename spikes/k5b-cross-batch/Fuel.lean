/-! Scratch measurement: the strong-confluence core of `RunBounded`. A relation whose every two distinct steps from one
state rejoin in one step each (the diamond at the relation's own granularity) bounds every run by every committing run:
a run that stops with a step still offered is strictly shorter. -/

namespace XB.Fuel

variable {σ : Type} (R : σ → σ → Prop)

inductive Path : σ → Nat → σ → Prop where
  | refl (s : σ) : Path s 0 s
  | cons {s t u : σ} {n : Nat} : R s t → Path t n u → Path s (n + 1) u

def Terminal (s : σ) : Prop := ∀ t, ¬ R s t

def Diamond : Prop := ∀ s a b, R s a → R s b → a = b ∨ ∃ c, R a c ∧ R b c

variable {R}

theorem Path.snoc {s t u : σ} {n : Nat} (path : Path R s n t) (step : R t u) : Path R s (n + 1) u := by
  induction path with
  | refl => exact .cons step (.refl _)
  | cons first _ ih => exact .cons first (ih step)

/-- Where every run is bounded, some run reaches a state with no step. -/
theorem exists_terminal : ∀ (bound : Nat) (s : σ), (∀ n t, Path R s n t → n ≤ bound) →
    ∃ j v, Path R s j v ∧ Terminal R v := by
  intro bound
  induction bound with
  | zero =>
    intro s bounded
    refine ⟨0, s, .refl _, fun t step => ?_⟩
    have := bounded 1 t (.cons step (.refl _))
    omega
  | succ bound ih =>
    intro s bounded
    by_cases stops : Terminal R s
    · exact ⟨0, s, .refl _, stops⟩
    · obtain ⟨t, step⟩ : ∃ t, R s t := Classical.byContradiction fun none_ => stops fun t step => none_ ⟨t, step⟩
      obtain ⟨j, v, path, terminal⟩ := ih t fun n u path => by
        have := bounded (n + 1) u (.cons step path)
        omega
      exact ⟨j + 1, v, .cons step path, terminal⟩

/-- Under the diamond, a committing run of length `m` bounds every run by `m`, and every committing run has length `m`. -/
theorem bounds (diamond : Diamond R) : ∀ (m : Nat) (s u : σ), Path R s m u → Terminal R u →
    (∀ n t, Path R s n t → n ≤ m) ∧ (∀ n t, Path R s n t → Terminal R t → n = m) := by
  intro m
  induction m with
  | zero =>
    intro s u path terminal
    cases path
    refine ⟨fun n t path => ?_, fun n t path _ => ?_⟩ <;> cases path with
    | refl => omega
    | cons step _ => exact absurd step (terminal _)
  | succ m ih =>
    intro s u path terminal
    cases path with
    | cons first rest =>
    rename_i s1
    obtain ⟨bound1, exact1⟩ := ih s1 u rest terminal
    -- every first step other than `first` rejoins it, so its target commits in `m` steps too
    have other : ∀ t1, R s t1 → ∃ v, Path R t1 m v ∧ Terminal R v := by
      intro t1 step
      rcases diamond s s1 t1 first step with same | ⟨c, toC, fromT⟩
      · subst same
        exact ⟨u, rest, terminal⟩
      · obtain ⟨j, v, path, stops⟩ := exists_terminal m c fun n t path => by
          have := bound1 (n + 1) t (.cons toC path)
          omega
        have := exact1 (j + 1) v (.cons toC path) stops
        subst this
        exact ⟨v, .cons fromT path, stops⟩
    refine ⟨fun n t path => ?_, fun n t path stops => ?_⟩
    · cases path with
      | refl => omega
      | cons step rest' =>
        obtain ⟨v, path1, stops1⟩ := other _ step
        have := (ih _ v path1 stops1).1 _ _ rest'
        omega
    · cases path with
      | refl =>
        exact absurd first (stops _)
      | cons step rest' =>
        obtain ⟨v, path1, stops1⟩ := other _ step
        have := (ih _ v path1 stops1).2 _ _ rest' stops
        omega

/-- **`RunBounded`'s shape**: under the diamond, a run that ends with a step still offered is shorter than every
committing run from the same start. -/
theorem run_bounded (diamond : Diamond R) {s t u : σ} {n m : Nat} (run : Path R s n t) (offered : ∃ t', R t t')
    (commits : Path R s m u) (terminal : Terminal R u) : n < m := by
  obtain ⟨t', step⟩ := offered
  have := (bounds diamond m s u commits terminal).1 (n + 1) t' (run.snoc step)
  omega

/-- **`equal_length`'s shape**: two committing runs from one start have one length. -/
theorem equal_length (diamond : Diamond R) {s u v : σ} {m n : Nat} (commits : Path R s m u) (terminal : Terminal R u)
    (commits' : Path R s n v) (terminal' : Terminal R v) : n = m :=
  (bounds diamond m s u commits terminal).2 n v commits' terminal'

end XB.Fuel
