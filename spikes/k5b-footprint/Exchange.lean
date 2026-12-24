module

/-! # Spike (K5b, repricing): the charged-remainder induction with exchanges of unknown length

Taken from the draft on `spike/k5b-statesquare` (`spikes/k5b-induction/Induction.lean`), whose exchanges ran along a list of actions fixed
before the run. Under `due` two tokens exchange with all the signals each of them causes, and how many there are is known only as they run.
A `Plan` therefore chooses each next action from the state reached. No proof that a stretch ends is owed: the reference completion has a
length, and every action of a plan takes one from it.

A *system* offers actions at a configuration and runs an offered action to a successor or to a failure (`none`). A *completion* of `c` is a
run of offered, succeeding actions to a configuration that offers nothing. From a premise about pairs of offered actions (`Square`),
`progress` shows that from a completable configuration every offered action succeeds and leaves a completion one shorter, its end equal up to
`E`. `agree`, `never_fails` and `terminal_length` are what K5b's statement asks. -/

@[expose] public section

namespace K5bExchange

/-- A system: what a configuration offers, and what running an action does (`none`: the offered action fails). -/
structure Sys (γ α : Type) where
  offered : γ → α → Prop
  run : α → γ → Option γ

variable {γ α : Type} {S : Sys γ α}

def Terminal (S : Sys γ α) (c : γ) : Prop := ∀ a, ¬ S.offered c a

/-- A completion of `n` charged actions from `c` to `e`, where nothing is offered. -/
inductive Completes (S : Sys γ α) : γ → Nat → γ → Prop where
  | done {c} : Terminal S c → Completes S c 0 c
  | step {c a c' n e} : S.offered c a → S.run a c = some c' → Completes S c' n e → Completes S c (n + 1) e

/-- The actions `as` run from `c` to `m`, each offered where it starts and succeeding. -/
inductive Runs (S : Sys γ α) : γ → List α → γ → Prop where
  | nil {c} : Runs S c [] c
  | cons {c a c' as m} : S.offered c a → S.run a c = some c' → Runs S c' as m → Runs S c (a :: as) m

/-- **A plan** from `a`: after any run `as` of it that kept to `On`, either the goal is met, or some offered action keeps to `On` however
it leaves the state. It names no action in advance and promises no success and no end: the induction supplies the first, and the
completion's own length the second. -/
def Plan (S : Sys γ α) (a : γ) (Goal : List α → γ → Prop) : Prop :=
  ∃ On : List α → γ → Prop, On [] a ∧ ∀ as m, On as m → Runs S a as m →
    Goal as m ∨ ∃ next, S.offered m next ∧ ∀ m', S.run next m = some m' → On (as ++ [next]) m'

/-- `Close m m'`: one of `m`, `m'` offers no more than the other, either way (`Preempt.lean`'s `Duel'.meets`: a group
root and a draining head end in one state under two drainings), both offer something or neither, each action runs on
`m'` as on `m` up to `Close`, and the two are `E`-equal when they end. Literal equality is one. -/
structure Sim (S : Sys γ α) (Close : γ → γ → Prop) (E : γ → γ → Prop) : Prop where
  meets : ∀ {m m'}, Close m m' → ((∀ a, S.offered m' a → S.offered m a) ∨ (∀ a, S.offered m a → S.offered m' a)) ∧
    ((∃ a, S.offered m a) ↔ ∃ a, S.offered m' a)
  runs : ∀ {m m' a t}, Close m m' → S.run a m = some t → ∃ t', S.run a m' = some t' ∧ Close t t'
  ends : ∀ {m m'}, Close m m' → Terminal S m → E m m'

/-- **The exchange premise.** From a configuration in `good`, two distinct offered actions `x` (which ran, to `a`) and `y`: a plan from
`a` that ends where `y` succeeds from `c` and as many actions as the plan took run from there to an `m'` with `Close m m'`. -/
def Square (S : Sys γ α) (good : γ → Prop) (Close : γ → γ → Prop) : Prop :=
  ∀ {c x y a}, good c → S.offered c x → S.offered c y → x ≠ y → S.run x c = some a →
    Plan S a fun ps m => ∃ b, S.run y c = some b ∧ ∃ qs m', Runs S b qs m' ∧ qs.length = ps.length ∧ Close m m'

/-- An equivalence on ends. -/
structure Equiv (E : γ → γ → Prop) : Prop where
  refl : ∀ a, E a a
  trans : ∀ {a b c}, E a b → E b c → E a c

theorem Completes.offers {c e : γ} {n : Nat} (complete : Completes S c n e) {a : α} (offered : S.offered c a) : 0 < n := by
  cases complete with
  | done stops => exact absurd offered (stops a)
  | step => omega

theorem Runs.completes {c m e : γ} {as : List α} (run : Runs S c as m) : ∀ {k}, Completes S m k e → Completes S c (as.length + k) e := by
  induction run with
  | nil => intro k rest; simpa using rest
  | cons offered ran _ ih =>
    intro k rest
    have := Completes.step offered ran (ih rest)
    simpa [List.length_cons, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this

theorem Runs.append {c m t : γ} {as bs : List α} (one : Runs S c as m) (two : Runs S m bs t) : Runs S c (as ++ bs) t := by
  induction one with
  | nil => exact two
  | cons offered ran _ ih => exact .cons offered ran (ih two)

theorem Runs.snoc {c m t : γ} {as : List α} {a : α} (run : Runs S c as m) (offered : S.offered m a) (ran : S.run a m = some t) :
    Runs S c (as ++ [a]) t := run.append (.cons offered ran .nil)

/-- What the induction proves at remainder `N`: every offered action succeeds and leaves a completion one shorter, its
end `E`-equal. -/
def Steps (S : Sys γ α) (good : γ → Prop) (E : γ → γ → Prop) (N : Nat) : Prop :=
  ∀ {c e}, good c → Completes S c N e → ∀ {a}, S.offered c a →
    ∃ c' k e', N = k + 1 ∧ S.run a c = some c' ∧ Completes S c' k e' ∧ E e e'

section Step

variable {good : γ → Prop} {Close E : γ → γ → Prop}

/-- A completion passes along `Close`, given the step at every shorter remainder. -/
theorem transfer (sim : Sim S Close E) (eqv : Equiv E) (keeps : ∀ {c a c'}, good c → S.offered c a → S.run a c = some c' → good c')
    {N : Nat} (ih : ∀ n < N, Steps S good E n) :
    ∀ k, k < N → ∀ {m m' e}, good m → Completes S m k e → Close m m' → ∃ e', Completes S m' k e' ∧ E e e' := by
  intro k
  induction k with
  | zero =>
    intro _ m m' e _ complete close
    cases complete with
    | done stops =>
      refine ⟨m', .done fun a offered => ?_, sim.ends close stops⟩
      obtain ⟨b, offered'⟩ := (sim.meets close).2.mpr ⟨a, offered⟩
      exact stops b offered'
  | succ k ihk =>
    intro less m m' e good_ complete close
    rcases (sim.meets close).1 with narrow | wide
    · -- `m'` offers less: run one of its actions, which `m` offers and the step at `m` lets succeed.
      have some_ : ∃ a, S.offered m a := by
        cases complete with
        | step offered _ _ => exact ⟨_, offered⟩
      obtain ⟨a, offered'⟩ := (sim.meets close).2.mp some_
      have offered := narrow a offered'
      obtain ⟨t, k', e1, same, ran, rest, e_e1⟩ := ih (k + 1) less good_ complete offered
      obtain rfl : k' = k := by omega
      obtain ⟨t', ran', close'⟩ := sim.runs close ran
      obtain ⟨e2, rest', e1_e2⟩ := ihk (by omega) (keeps good_ offered ran) rest close'
      exact ⟨e2, .step offered' ran' rest', eqv.trans e_e1 e1_e2⟩
    · -- `m'` offers more: the completion's own first action is offered there too (`Preempt.widened`).
      cases complete with
      | step offered ran rest =>
        obtain ⟨t', ran', close'⟩ := sim.runs close ran
        obtain ⟨e2, rest', e_e2⟩ := ihk (by omega) (keeps good_ offered ran) rest close'
        exact ⟨e2, .step (wide _ offered) ran' rest', e_e2⟩

/-- A plan from a completable configuration reaches its goal, given the step at every remainder up to the configuration's. -/
theorem follow (eqv : Equiv E) (keeps : ∀ {c a c'}, good c → S.offered c a → S.run a c = some c' → good c')
    {N : Nat} (ih : ∀ n < N, Steps S good E n) {a : γ} {Goal On : List α → γ → Prop}
    (plan : ∀ as m, On as m → Runs S a as m →
      Goal as m ∨ ∃ next, S.offered m next ∧ ∀ m', S.run next m = some m' → On (as ++ [next]) m') :
    ∀ (n : Nat) {as m e}, n < N → good m → Completes S m n e → On as m → Runs S a as m →
      ∃ ps t k e1, Runs S a ps t ∧ Goal ps t ∧ as.length + n = ps.length + k ∧ Completes S t k e1 ∧ E e e1 ∧ good t := by
  intro n
  induction n with
  | zero =>
    intro as m e less good_ complete on ran
    rcases plan as m on ran with met | ⟨next, offered, _⟩
    · exact ⟨as, m, 0, e, ran, met, rfl, complete, eqv.refl e, good_⟩
    · exact absurd (complete.offers offered) (by omega)
  | succ n ihn =>
    intro as m e less good_ complete on ran
    rcases plan as m on ran with met | ⟨next, offered, keeps_⟩
    · exact ⟨as, m, n + 1, e, ran, met, rfl, complete, eqv.refl e, good_⟩
    · obtain ⟨m', k, e', same, ran', rest, e_e'⟩ := ih (n + 1) less good_ complete offered
      obtain rfl : k = n := by omega
      obtain ⟨ps, t, k', e1, run, met, length, rest', e'_e1, goodT⟩ :=
        ihn (by omega) (keeps good_ offered ran') rest (keeps_ m' ran') (ran.snoc offered ran')
      exact ⟨ps, t, k', e1, run, met, by simp at length; omega, rest', eqv.trans e_e' e'_e1, goodT⟩

/-- **The abstract step.** From a completable configuration, every offered action succeeds, leads to a completable
configuration, and shortens the charged remainder by its charge (one), the end kept up to `E`. -/
theorem progress (square : Square S good Close) (sim : Sim S Close E) (eqv : Equiv E)
    (keeps : ∀ {c a c'}, good c → S.offered c a → S.run a c = some c' → good c') : ∀ N, Steps S good E N := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro c e good_ complete y offeredY
    cases complete with
    | done stops => exact absurd offeredY (stops y)
    | @step _ x a n _ offeredX ranX rest =>
    by_cases same : x = y
    · subst same; exact ⟨a, n, e, rfl, ranX, rest, eqv.refl e⟩
    obtain ⟨On, on, plan⟩ := square good_ offeredX offeredY same ranX
    obtain ⟨ps, m, k, e1, run, ⟨b, ranY, qs, m', runQ, lengthQ, closeM⟩, length, restM, e_e1, goodM⟩ :=
      follow eqv keeps ih plan (N := n + 1) n (by omega) (keeps good_ offeredX ranX) rest on .nil
    simp only [List.length_nil, Nat.zero_add] at length
    obtain ⟨e2, restM', e1_e2⟩ := transfer sim eqv keeps ih k (by omega) goodM restM closeM
    exact ⟨b, qs.length + k, e2, by omega, ranY, runQ.completes restM', eqv.trans e_e1 e1_e2⟩

/-- Every successful prefix of a completable configuration is completable with the charged remainder it has left. -/
theorem agree (square : Square S good Close) (sim : Sim S Close E) (eqv : Equiv E)
    (keeps : ∀ {c a c'}, good c → S.offered c a → S.run a c = some c' → good c') {c e : γ} {N : Nat}
    (good_ : good c) (complete : Completes S c N e) :
    ∀ {as m}, Runs S c as m → ∃ k e', N = as.length + k ∧ Completes S m k e' ∧ E e e' ∧ good m := by
  intro as m run
  induction run generalizing N e with
  | nil => exact ⟨N, e, by simp, complete, eqv.refl e, good_⟩
  | cons offered ran _ ih =>
    obtain ⟨c', k, e', same, ran', rest, e_e'⟩ := progress square sim eqv keeps N good_ complete offered
    rw [ran] at ran'; cases ran'
    obtain ⟨k', e'', length, rest', e'_e'', goodM⟩ := ih (keeps good_ offered ran) rest
    exact ⟨k', e'', by simp; omega, rest', eqv.trans e_e' e'_e'', goodM⟩

/-- **Commit-or-refuse, positive form (P6).** No action offered after a successful prefix of a completable configuration
fails. -/
theorem never_fails (square : Square S good Close) (sim : Sim S Close E) (eqv : Equiv E)
    (keeps : ∀ {c a c'}, good c → S.offered c a → S.run a c = some c' → good c') {c e : γ} {N : Nat}
    (good_ : good c) (complete : Completes S c N e) {as m} (run : Runs S c as m) {a : α} (offered : S.offered m a) :
    ∃ t, S.run a m = some t := by
  obtain ⟨k, e', -, rest, -, goodM⟩ := agree square sim eqv keeps good_ complete run
  obtain ⟨t, -, -, -, ran, -⟩ := progress square sim eqv keeps k goodM rest offered
  exact ⟨t, ran⟩

/-- Every schedule that ends charges the same remainder and ends `E`-equal to the reference completion. -/
theorem terminal_length (square : Square S good Close) (sim : Sim S Close E) (eqv : Equiv E)
    (keeps : ∀ {c a c'}, good c → S.offered c a → S.run a c = some c' → good c') {c e : γ} {N : Nat}
    (good_ : good c) (complete : Completes S c N e) {as m} (run : Runs S c as m) (stops : Terminal S m) :
    as.length = N ∧ E e m := by
  obtain ⟨k, e', length, rest, e_e', -⟩ := agree square sim eqv keeps good_ complete run
  cases rest with
  | done => exact ⟨by omega, e_e'⟩
  | step offered => exact absurd offered (stops _)

/-- A prefix that leaves an action offered is strictly shorter than the charged remainder (strict charged progress). -/
theorem offered_shorter (square : Square S good Close) (sim : Sim S Close E) (eqv : Equiv E)
    (keeps : ∀ {c a c'}, good c → S.offered c a → S.run a c = some c' → good c') {c e : γ} {N : Nat}
    (good_ : good c) (complete : Completes S c N e) {as m} (run : Runs S c as m) {a : α} (offered : S.offered m a) :
    as.length < N := by
  obtain ⟨k, e', length, rest, -, -⟩ := agree square sim eqv keeps good_ complete run
  have := rest.offers offered
  omega

end Step

/-! ## The two shapes `due` needs -/

section Cases

variable {good : γ → Prop} {Close : γ → γ → Prop}

/-- One pair's exchange, stated where it holds. -/
def SquareAt (S : Sys γ α) (Close : γ → γ → Prop) (c : γ) (x y : α) : Prop :=
  ∀ {a}, S.run x c = some a →
    Plan S a fun ps m => ∃ b, S.run y c = some b ∧ ∃ qs m', Runs S b qs m' ∧ qs.length = ps.length ∧ Close m m'

/-- **Two units exchange**: `x;y` against `y;x`. -/
theorem SquareAt.ofUnits {c : γ} {x y : α} (stands : ∀ {a}, S.run x c = some a → S.offered a y)
    (back : ∀ {a m}, S.run x c = some a → S.run y a = some m → ∃ b, S.run y c = some b ∧ S.offered b x ∧
      ∃ m', S.run x b = some m' ∧ Close m m') : SquareAt S Close c x y := by
  intro a ranX
  refine ⟨fun as m => as = [] ∧ m = a ∨ as = [y] ∧ S.run y a = some m, .inl ⟨rfl, rfl⟩, fun as m on _ => ?_⟩
  rcases on with ⟨rfl, rfl⟩ | ⟨rfl, ranY⟩
  · exact .inr ⟨y, stands ranX, fun m' ranY => .inr ⟨rfl, ranY⟩⟩
  · obtain ⟨b, ranY', offered, m', ranX', close⟩ := back ranX ranY
    exact .inl ⟨b, ranY', [x], m', .cons offered ranX' .nil, rfl, close⟩

/-- `as` ran from `a` to `m`, and the stretch was `busy` before each of them. It is over where `m` is not. -/
inductive Part (S : Sys γ α) (busy : γ → Prop) (a : γ) : List α → γ → Prop where
  | nil : Part S busy a [] a
  | snoc {as m next t} : Part S busy a as m → busy m → S.offered m next → S.run next m = some t → Part S busy a (as ++ [next]) t

theorem Part.runs {busy : γ → Prop} {a m : γ} {as : List α} (part : Part S busy a as m) : Runs S a as m := by
  induction part with
  | nil => exact .nil
  | snoc _ _ offered ran ih => exact ih.snoc offered ran

/-- **Two stretches exchange**: `x` and the work `xs` it causes, then `y` and `ys`, against the other order. A state is `busy` while such
work is left, which offers some of it (`work`), and `y` is offered where the first stretch ends (`stands`). Nobody has to say how long
either is, or that it ends. -/
theorem SquareAt.ofStretches {c : γ} {x y : α} (busy : γ → Prop) (work : ∀ {m}, busy m → ∃ next, S.offered m next)
    (stands : ∀ {a xs t}, S.run x c = some a → Part S busy a xs t → ¬ busy t → S.offered t y)
    (back : ∀ {a xs t u ys m}, S.run x c = some a → Part S busy a xs t → ¬ busy t → S.run y t = some u → Part S busy u ys m → ¬ busy m →
      ∃ b, S.run y c = some b ∧ ∃ m', Runs S b (ys ++ x :: xs) m' ∧ Close m m') : SquareAt S Close c x y := by
  classical
  intro a ranX
  refine ⟨fun as m => Part S busy a as m ∨ ∃ xs t u ys, as = xs ++ y :: ys ∧ Part S busy a xs t ∧ ¬ busy t ∧ S.run y t = some u ∧
    Part S busy u ys m, .inl .nil, fun as m on _ => ?_⟩
  rcases on with part | ⟨xs, t, u, ys, rfl, part, over, ranY, part'⟩
  · by_cases held : busy m
    · obtain ⟨next, offered⟩ := work held
      exact .inr ⟨next, offered, fun m' ran => .inl (.snoc part held offered ran)⟩
    · exact .inr ⟨y, stands ranX part held, fun m' ran => .inr ⟨as, m, m', [], rfl, part, held, ran, .nil⟩⟩
  · by_cases held : busy m
    · obtain ⟨next, offered⟩ := work held
      exact .inr ⟨next, offered, fun m' ran => .inr ⟨xs, t, u, ys ++ [next], by simp, part, over, ranY, .snoc part' held offered ran⟩⟩
    · obtain ⟨b, ranY', m', run, close⟩ := back ranX part over ranY part' held
      exact .inl ⟨b, ranY', _, m', run, by simp; omega, close⟩

/-! ## A stretch exchange is filled cell by cell -/

/-- `as` runs from `c` to `m`, whether or not it is offered there: between two stretches lie states no order of the system reaches. -/
inductive Path (S : Sys γ α) : γ → List α → γ → Prop where
  | nil {c} : Path S c [] c
  | cons {c a c' as m} : S.run a c = some c' → Path S c' as m → Path S c (a :: as) m

theorem Path.snoc {c m t : γ} {as : List α} {a : α} (path : Path S c as m) (ran : S.run a m = some t) : Path S c (as ++ [a]) t := by
  induction path with
  | nil => exact .cons ran .nil
  | cons one _ ih => exact .cons one (ih ran)

/-- One cell: where `x` and then `y` run from `c`, so do `y` and then `x`, to the same end. The premise of the unit square (`ofUnits`)
without what is offered. -/
def Meets (S : Sys γ α) (c : γ) (x y : α) : Prop :=
  ∀ {a m}, S.run x c = some a → S.run y a = some m → ∃ b, S.run y c = some b ∧ S.run x b = some m

/-- **The grid**: `xs` and then `ys` ran, and at every state between, after some of `xs` and some of `ys`, the next of each meet. Then
`ys` and then `xs` run, to the same end. `At` is what is known at such a state; both units keep it. -/
theorem grid {At : List α → List α → γ → Prop}
    (left : ∀ {as x bs c a}, At (x :: as) bs c → S.run x c = some a → At as bs a)
    (right : ∀ {as y bs c b}, At as (y :: bs) c → S.run y c = some b → At as bs b)
    (meets : ∀ {as x bs y c}, At (x :: as) (y :: bs) c → Meets S c x y) :
    ∀ {ys xs : List α} {c t m : γ}, At xs ys c → Path S c xs t → Path S t ys m → ∃ b, Path S c ys b ∧ Path S b xs m := by
  -- one unit `y` moved in front of all of `xs`
  have row : ∀ {xs : List α} {y bs} {c t u : γ}, At xs (y :: bs) c → Path S c xs t → S.run y t = some u →
      ∃ b, S.run y c = some b ∧ Path S b xs u := by
    intro xs
    induction xs with
    | nil => intro y bs c t u _ path ran; cases path; exact ⟨u, ran, .nil⟩
    | cons x xs ih =>
      intro y bs c t u at_ path ran
      cases path with
      | cons ranX rest =>
        obtain ⟨m, ranY, rest'⟩ := ih (left at_ ranX) rest ran
        obtain ⟨b, ranY', ranX'⟩ := meets at_ ranX ranY
        exact ⟨b, ranY', .cons ranX' rest'⟩
  intro ys
  induction ys with
  | nil => intro xs c t m _ path rest; cases rest; exact ⟨c, .nil, path⟩
  | cons y ys ih =>
    intro xs c t m at_ path rest
    cases rest with
    | cons ranY rest =>
      obtain ⟨b, ranY', path'⟩ := row at_ path ranY
      obtain ⟨b', pathY, pathX⟩ := ih (right at_ ranY') path' rest
      exact ⟨b', .cons ranY' pathY, pathX⟩

end Cases

end K5bExchange
