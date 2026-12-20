import Kernel.Proofs.Concurrency
import Kernel.Run

/-! # Spike (K5b gate 2): one charged-prefix completion induction

The second opinion found that the fuel induction (`Exchange.lean`, which counts individual firings and quantifies over
any state with a path to no successful successor) and the settlement induction (`EqualSchedule`, which counts a whole
`fireRound` once) count different actions, and that an offered action can fail. This file replaces round 3's shift with
one induction over charged actions that serves both.

A *system* offers actions at a configuration and runs an offered action to a successor or to a failure (`none`). A
*completion* of `c` is a run of offered, succeeding actions to a configuration that offers nothing; its length is the
*charged remainder* of `c` (one charge per action: an ordinary unit, one firing of a join round, the root completion).
The abstract step (`progress`) shows, from a premise about pairs of offered actions (`Square`), that from a completable
configuration every offered action succeeds, leads to a completable configuration, and shortens the charged remainder
by one, with the end preserved up to `E`. Commit-or-refuse (`agree`, `never_fails`, `terminal_length`) and uniform fuel
(`uniform_fuel`) are corollaries of the same induction.

`Square` admits every exchange shape the calibrations found, as its cases show (`SquareAt.ofDisjoint`, `.ofShifted`,
`.ofThreeStep`, `.ofStretches`): the first action `x` is followed by a *guided* list `ps` (each action offered once the ones before it
succeeded; the induction supplies their success), and `y` by a list `qs`, of the same length, the two ends related by
`Close`, a simulation (`Sim`): ordinary and Multi-Instance group squares (`ps = [y]`, `qs = [x]`), the shifted square
(`ps = [root, y]`, `qs = [x, root]`), the compensation three-step square (`ps = [y, root]`, `qs = [x, root]`) and B9's
forced stretches (`ps = fx ++ y :: fy`, `qs = fy ++ x :: fx`). -/

namespace K5bInd

/-! ## Part 1: the abstract induction -/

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

/-- The actions `as` are offered one after another from `c` as long as each succeeds: what an exchange may promise of
a path without knowing that its actions succeed, which the induction then supplies. -/
def Guided (S : Sys γ α) : γ → List α → Prop
  | _, [] => True
  | c, a :: as => S.offered c a ∧ ∀ c', S.run a c = some c' → Guided S c' as

/-- `Close m m'`: one of `m`, `m'` offers no more than the other, either way (`Preempt.lean`'s `Duel'.meets`: a group
root and a draining head end in one state under two drainings), both offer something or neither, each action runs on
`m'` as on `m` up to `Close`, and the two are `E`-equal when they end. Literal equality is one. -/
structure Sim (S : Sys γ α) (Close : γ → γ → Prop) (E : γ → γ → Prop) : Prop where
  meets : ∀ {m m'}, Close m m' → ((∀ a, S.offered m' a → S.offered m a) ∨ (∀ a, S.offered m a → S.offered m' a)) ∧
    ((∃ a, S.offered m a) ↔ ∃ a, S.offered m' a)
  runs : ∀ {m m' a t}, Close m m' → S.run a m = some t → ∃ t', S.run a m' = some t' ∧ Close t t'
  ends : ∀ {m m'}, Close m m' → Terminal S m → E m m'

/-- **The exchange premise.** From a configuration in `good`, two distinct offered actions `x` (which ran, to `a`) and
`y`: some guided list `ps` from `a`; once it has run to `m`, `y` succeeds from `c`, and a list `qs` as long as `ps` runs
from there to an `m'` with `Close m m'`. -/
def Square (S : Sys γ α) (good : γ → Prop) (Close : γ → γ → Prop) : Prop :=
  ∀ {c x y a}, good c → S.offered c x → S.offered c y → x ≠ y → S.run x c = some a →
    ∃ ps, Guided S a ps ∧ ∀ m, Runs S a ps m →
      ∃ b, S.run y c = some b ∧ ∃ qs m', Runs S b qs m' ∧ qs.length = ps.length ∧ Close m m'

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

/-- A guided list from a completable configuration runs, given the step at every remainder up to the configuration's. -/
theorem follow (eqv : Equiv E) (keeps : ∀ {c a c'}, good c → S.offered c a → S.run a c = some c' → good c')
    {N : Nat} (ih : ∀ n < N, Steps S good E n) :
    ∀ (ps : List α) {a e} {n : Nat}, n < N → good a → Completes S a n e → Guided S a ps →
      ∃ m k e1, Runs S a ps m ∧ n = ps.length + k ∧ Completes S m k e1 ∧ E e e1 ∧ good m := by
  intro ps
  induction ps with
  | nil => intro a e n _ good_ complete _; exact ⟨a, n, e, .nil, by simp, complete, eqv.refl e, good_⟩
  | cons p ps ihp =>
    intro a e n less good_ complete guided
    obtain ⟨offered, next⟩ := guided
    obtain ⟨a', k, e', same, ran, rest, e_e'⟩ := ih n less good_ complete offered
    obtain ⟨m, k', e1, run, length, rest', e'_e1, goodM⟩ := ihp (by omega) (keeps good_ offered ran) rest (next a' ran)
    exact ⟨m, k', e1, .cons offered ran run, by simp at length ⊢; omega, rest', eqv.trans e_e' e'_e1, goodM⟩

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
    obtain ⟨ps, guided, close⟩ := square good_ offeredX offeredY same ranX
    obtain ⟨m, k, e1, run, length, restM, e_e1, goodM⟩ :=
      follow eqv keeps ih ps (N := n + 1) (by omega) (keeps good_ offeredX ranX) rest guided
    obtain ⟨b, ranY, qs, m', runQ, lengthQ, closeM⟩ := close m run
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

/-! ### Uniform fuel

A metered run spends one unit of fuel in front of each action, as `Step.spend` does once an action is offered
(`11a44de3b`): it stops on fuel only with an action offered, fails when an offered action fails (a failed round read
included, which `settle` reports before spending), and commits where nothing is offered. -/

inductive Outcome (γ : Type) where
  | commit (e : γ)
  | stop
  | fail

inductive MRun (S : Sys γ α) : Nat → γ → Outcome γ → Prop where
  | commit {F c} : Terminal S c → MRun S F c (.commit c)
  | stop {c a} : S.offered c a → MRun S 0 c .stop
  | fail {F c a} : S.offered c a → S.run a c = none → MRun S F c .fail
  | step {F c a c' o} : S.offered c a → S.run a c = some c' → MRun S F c' o → MRun S (F + 1) c o

/-- **Uniform fuel (`RunBounded`'s positive form).** Whatever the schedule, a metered run of a completable configuration
with charged remainder `N` commits, `E`-equal to the reference end, exactly when its fuel `F` covers `N`, and otherwise
stops on fuel; it never fails. -/
theorem uniform_fuel (square : Square S good Close) (sim : Sim S Close E) (eqv : Equiv E)
    (keeps : ∀ {c a c'}, good c → S.offered c a → S.run a c = some c' → good c') {F : Nat} {c : γ} {o : Outcome γ}
    (metered : MRun S F c o) : ∀ {N e}, good c → Completes S c N e →
      (N ≤ F → ∃ e', o = .commit e' ∧ E e e') ∧ (F < N → o = .stop) := by
  induction metered with
  | commit stops =>
    intro N e _ complete
    cases complete with
    | done => exact ⟨fun _ => ⟨_, rfl, eqv.refl _⟩, fun less => absurd less (by omega)⟩
    | step offered => exact absurd offered (stops _)
  | stop offered =>
    intro N e _ complete
    have := complete.offers offered
    exact ⟨fun le => absurd le (by omega), fun _ => rfl⟩
  | fail offered failed =>
    intro N e good_ complete
    obtain ⟨_, _, _, _, ran, _⟩ := progress square sim eqv keeps N good_ complete offered
    rw [failed] at ran; cases ran
  | step offered ran _ ih =>
    intro N e good_ complete
    obtain ⟨c', k, e', same, ran', rest, e_e'⟩ := progress square sim eqv keeps N good_ complete offered
    rw [ran] at ran'; cases ran'
    obtain ⟨commits, stops⟩ := ih (keeps good_ offered ran) rest
    refine ⟨fun le => ?_, fun less => stops (by omega)⟩
    obtain ⟨e'', same', e'_e''⟩ := commits (by omega)
    exact ⟨e'', same', eqv.trans e_e' e'_e''⟩

end Step

/-! ### The premise's cases

Each exchange shape the calibrations found is a `Square` instance from a premise stated in its own terms. -/

section Cases

variable {good : γ → Prop} {Close : γ → γ → Prop}

/-- One pair's exchange, stated where it holds: the premise `Square` asks for every pair. -/
def SquareAt (S : Sys γ α) (Close : γ → γ → Prop) (c : γ) (x y : α) : Prop :=
  ∀ {a}, S.run x c = some a → ∃ ps, Guided S a ps ∧ ∀ m, Runs S a ps m →
    ∃ b, S.run y c = some b ∧ ∃ qs m', Runs S b qs m' ∧ qs.length = ps.length ∧ Close m m'

theorem square_of (each : ∀ {c x y}, good c → S.offered c x → S.offered c y → x ≠ y → SquareAt S Close c x y) :
    Square S good Close := fun good_ offX offY apart ranX => each good_ offX offY apart ranX

/-- **Ordinary disjoint square (`kinds_commute`) and the Multi-Instance group square (gate 1's `hook_square`)**:
`x;y` and `y;x` both run and meet. Success of `y` before `x` is read back from its success after `x` (`back`), which
`Side.cell`'s failure clause gives. -/
theorem SquareAt.ofDisjoint {c : γ} {x y : α}
    (stands : ∀ {a}, S.run x c = some a → S.offered a y)
    (back : ∀ {a m}, S.run x c = some a → S.run y a = some m → ∃ b, S.run y c = some b ∧ S.offered b x ∧
      ∃ m', S.run x b = some m' ∧ Close m m') : SquareAt S Close c x y := by
  intro a ranX
  refine ⟨[y], ⟨stands ranX, fun _ _ => trivial⟩, fun m run => ?_⟩
  cases run with
  | cons _ ranY rest =>
    cases rest
    obtain ⟨b, ranY', offX, m', ranX', close⟩ := back ranX ranY
    exact ⟨b, ranY', [x], m', .cons offX ranX' .nil, rfl, close⟩

/-- **The shifted square (gate 1's one-sided pair)**: `x` queues a group root `r` that is offered first, so `y` waits:
`x;r;y` against `y;x;r`. -/
theorem SquareAt.ofShifted {c : γ} {x y r : α}
    (rooted : ∀ {a}, S.run x c = some a → S.offered a r)
    (after : ∀ {a a'}, S.run x c = some a → S.run r a = some a' → S.offered a' y)
    (back : ∀ {a a' m}, S.run x c = some a → S.run r a = some a' → S.run y a' = some m →
      ∃ b, S.run y c = some b ∧ S.offered b x ∧ ∃ b', S.run x b = some b' ∧ S.offered b' r ∧
        ∃ m', S.run r b' = some m' ∧ Close m m') : SquareAt S Close c x y := by
  intro a ranX
  refine ⟨[r, y], ⟨rooted ranX, fun a' ranR => ⟨after ranX ranR, fun _ _ => trivial⟩⟩, fun m run => ?_⟩
  cases run with
  | cons _ ranR rest =>
    cases rest with
    | cons _ ranY rest' =>
      cases rest'
      obtain ⟨b, ranY', offX, b', ranX', offR, m', ranR', close⟩ := back ranX ranR ranY
      exact ⟨b, ranY', [x, r], m', .cons offX ranX' (.cons offR ranR' .nil), rfl, close⟩

/-- **The compensation three-step square (gate 1)**: the two handler completions meet only once the readiness root `r`
the second one queues has run: `x;y;r` against `y;x;r`. -/
theorem SquareAt.ofThreeStep {c : γ} {x y r : α}
    (stands : ∀ {a}, S.run x c = some a → S.offered a y)
    (rooted : ∀ {a a'}, S.run x c = some a → S.run y a = some a' → S.offered a' r)
    (back : ∀ {a a' m}, S.run x c = some a → S.run y a = some a' → S.run r a' = some m →
      ∃ b, S.run y c = some b ∧ S.offered b x ∧ ∃ b', S.run x b = some b' ∧ S.offered b' r ∧
        ∃ m', S.run r b' = some m' ∧ Close m m') : SquareAt S Close c x y := by
  intro a ranX
  refine ⟨[y, r], ⟨stands ranX, fun a' ranY => ⟨rooted ranX ranY, fun _ _ => trivial⟩⟩, fun m run => ?_⟩
  cases run with
  | cons _ ranY rest =>
    cases rest with
    | cons _ ranR rest' =>
      cases rest'
      obtain ⟨b, ranY', offX, b', ranX', offR, m', ranR', close⟩ := back ranX ranY ranR
      exact ⟨b, ranY', [x, r], m', .cons offX ranX' (.cons offR ranR' .nil), rfl, close⟩

/-- **B9's forced stretches (CE1's corrected form)**: each of `x` and `y` forces its own stretch of signal work (`fx`,
`fy`, either possibly empty), offered first; `x;fx;y;fy` against `y;fy;x;fx`. The comparison is the one CE1 asks for:
each side runs the same unit after the same predecessors' effects, never a state after `x` against one before it. -/
theorem SquareAt.ofStretches {c : γ} {x y : α} (fx fy : List α)
    (forced : ∀ {a}, S.run x c = some a → Guided S a (fx ++ y :: fy))
    (back : ∀ {a m}, S.run x c = some a → Runs S a (fx ++ y :: fy) m →
      ∃ b, S.run y c = some b ∧ ∃ m', Runs S b (fy ++ x :: fx) m' ∧ Close m m') : SquareAt S Close c x y := by
  intro a ranX
  refine ⟨fx ++ y :: fy, forced ranX, fun m run => ?_⟩
  obtain ⟨b, ranY, m', run', close⟩ := back ranX run
  exact ⟨b, ranY, fy ++ x :: fx, m', run', by simp; omega, close⟩

end Cases


/-! ## Part 2: the system at `Kernel.Step` actions

A configuration is round 3's `Cl` (draining batch, outstanding join-round suffix, run log, state). The actions are the
metered decision's (`METERED-CAPACITY-DECISION.md`): an ordinary unit, the next join firing, the root completion, plus
the round read when it fails, which `settle` reports before spending. What is offered is a list, so a schedule picks
one of its members: the corrected relation's units (`enabledUnits` under the draining batch, and the group root that is
the global breadth minimum), else the round's next slot, else the instance's completion. Each unit runs with the body
context `Step.settle` gives it (`settleCtx`). -/

namespace Concrete

open Kernel

structure Cl where
  draining : Option UnitKey
  round : List SlotKey
  log : Step.RunLog
  state : State

inductive Action where
  | unit (enabled : Step.Enabled)
  | slot (slot : SlotKey)
  | read
  | finish

def unitOf : Step.Enabled → Proofs.Concurrency.ClosureUnit
  | .signal unit _ _ => .signal unit
  | .token unit _ => .token unit
  | .idle scope => .idle scope.id

/-- The corrected relation's offered units (round 1's `enabledFixed`). -/
def units (c : Cl) : List Step.Enabled :=
  Step.enabledUnits c.state c.draining (Step.idleChecks c.state) ++ Proofs.Concurrency.rootFirst c.state

/-- The body context a unit runs with, as `Step.settle` builds it. -/
abbrev body (ctx : Ctx) (c : Cl) : Ctx := Step.settleCtx ctx c.log c.state

/-- What a running configuration offers: the round's next slot while a round is outstanding (M17: a phase of its own),
else the offered units, else the head of the round read at rest, its failure, or the root completion. -/
def offers (hooks : Hooks) (ctx : Ctx) (c : Cl) : List Action :=
  if c.state.status.isRunning then
    match c.round with
    | slot :: _ => [.slot slot]
    | [] =>
      match units c with
      | _ :: _ => (units c).map .unit
      | [] =>
        match Step.readyJoins hooks (body ctx c) c.state with
        | .error _ => [.read]
        | .ok (slot :: _) => [.slot slot]
        | .ok [] => if c.state.idle State.root && c.state.queuedSignals.isEmpty then [.finish] else []
  else []

/-- The round suffix after firing the round's next slot. -/
def later (hooks : Hooks) (ctx : Ctx) (c : Cl) : List SlotKey :=
  match c.round with
  | _ :: rest => rest
  | [] => match Step.readyJoins hooks (body ctx c) c.state with
    | .ok (_ :: rest) => rest
    | _ => []

def run (hooks : Hooks) (ctx : Ctx) : Action → Cl → Option Cl
  | .unit e, c => match Step.runEnabled hooks (body ctx c) e c.state with
    | .ok (key, after) => some ⟨(unitOf e).draining, [], c.log.record key, { after with reporting := [] }⟩
    | .error _ => none
  | .slot s, c => match Step.fireJoin hooks (body ctx c) s c.state with
    | .ok (key, after) => some ⟨none, later hooks ctx c, c.log.record key, { after with reporting := [] }⟩
    | .error _ => none
  | .read, _ => none
  | .finish, c => match Step.microStep hooks (body ctx c) (.ofRoot (.idle [])) (.idle State.root) none State.root
      (fun s => .ok (Step.endInstance (body ctx c).positionLe .completed none s)) c.state with
    | .ok after => some ⟨none, [], c.log.record (.ofRoot (.idle [])), after⟩
    | .error _ => none

/-- The closure relation as a system, one charged action per step. -/
def sys (hooks : Hooks) (ctx : Ctx) : Sys Cl Action where
  offered c a := a ∈ offers hooks ctx c
  run := run hooks ctx

/-! ### The run log is inert under `orderInvariant` (DC16)

`settleCtx` reads the log only through `issuerOrder`, `issueRanks` and `scheduledRuns`, which ignore it under
`orderInvariant`. So configurations equal but for their logs offer and run alike, and the log-free equality is a `Sim`:
the "log order" part of round 3's `E` costs nothing. -/

theorem body_log (ctx : Ctx) (invariant : ctx.program.options.branchSchedule = .orderInvariant) (c c' : Cl) :
    body ctx c = body ctx c' := by
  simp only [body, Step.settleCtx, Step.unitCtx, Step.issuerOrder, Step.issueRanks, Step.scheduledRuns, invariant]

/-- Equal but for the run log. -/
def LogFree (c c' : Cl) : Prop := c.draining = c'.draining ∧ c.round = c'.round ∧ c.state = c'.state

theorem offers_logFree {hooks : Hooks} {ctx : Ctx} (invariant : ctx.program.options.branchSchedule = .orderInvariant)
    {c c' : Cl} (same : LogFree c c') : offers hooks ctx c = offers hooks ctx c' := by
  obtain ⟨d, r, st⟩ := same
  have hb := body_log ctx invariant c c'
  unfold offers units
  rw [hb, d, r, st]

theorem run_logFree {hooks : Hooks} {ctx : Ctx} (invariant : ctx.program.options.branchSchedule = .orderInvariant)
    {c c' t : Cl} (same : LogFree c c') {a : Action} (ran : run hooks ctx a c = some t) :
    ∃ t', run hooks ctx a c' = some t' ∧ LogFree t t' := by
  obtain ⟨d, r, st⟩ := same
  have hb := body_log ctx invariant c c'
  cases a with
  | unit e =>
    simp only [run] at ran ⊢
    rw [← hb, ← st]
    split at ran
    · rename_i key after _; cases ran; exact ⟨_, rfl, rfl, rfl, rfl⟩
    · cases ran
  | slot s =>
    simp only [run] at ran ⊢
    have hl : later hooks ctx c = later hooks ctx c' := by unfold later; rw [hb, r, st]
    rw [← hb, ← st, ← hl]
    split at ran
    · cases ran; exact ⟨_, rfl, rfl, rfl, rfl⟩
    · cases ran
  | read => simp [run] at ran
  | finish =>
    simp only [run] at ran ⊢
    rw [← hb, ← st]
    split at ran
    · cases ran; exact ⟨_, rfl, rfl, rfl, rfl⟩
    · cases ran

/-- **`Close := LogFree` is a simulation** with `E := LogFree` under `orderInvariant`. -/
theorem logFree_sim {hooks : Hooks} {ctx : Ctx} (invariant : ctx.program.options.branchSchedule = .orderInvariant) :
    Sim (sys hooks ctx) LogFree LogFree where
  meets close := by
    have := offers_logFree (hooks := hooks) invariant close
    refine ⟨.inl fun a offered => ?_, ⟨fun ⟨a, h⟩ => ⟨a, ?_⟩, fun ⟨a, h⟩ => ⟨a, ?_⟩⟩⟩
    · show a ∈ offers hooks ctx _; rw [this]; exact offered
    · show a ∈ offers hooks ctx _; rw [← this]; exact h
    · show a ∈ offers hooks ctx _; rw [this]; exact h
  runs close ran := run_logFree invariant close ran
  ends close _ := close

theorem logFree_equiv : Equiv LogFree where
  refl _ := ⟨rfl, rfl, rfl⟩
  trans := fun ⟨a, b, c⟩ ⟨d, e, f⟩ => ⟨a.trans d, b.trans e, c.trans f⟩

/-! ### A draining batch with nothing queued is inert

Two orders of a pair can end in one state under two draining batches (B9: `x;fx;y;fy` ends draining `y`'s last batch,
`y;fy;x;fx` `x`'s). While no signal is queued the draining batch selects nothing (`enabledTail` finds no head), so such
configurations offer and run alike: `Inert` is a simulation and an equivalence, which the B9 check below needs. -/

def Quiet (c : Cl) : Prop := ∀ k : UnitKey, c.state.queuedSignals[k]? = none

/-- Equal but for the run log and, while nothing is queued, the draining batch. -/
def Inert (c c' : Cl) : Prop := c.round = c'.round ∧ c.state = c'.state ∧ (c.draining = c'.draining ∨ Quiet c)

theorem units_quiet {c c' : Cl} (state : c.state = c'.state) (quiet : Quiet c) : units c = units c' := by
  have none_ : Laws.Step.headsOf c.state = [] := List.eq_nil_iff_forall_not_mem.mpr fun p member => by
    have inList := (Laws.Step.headsOf_spec c.state).within p member
    have found := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp inList
    rw [quiet] at found
    cases found
  unfold units
  rw [Laws.Step.enabledUnits_eq, Laws.Step.enabledUnits_eq, ← state, none_]
  simp only [Laws.Step.signalsOf, List.mergeSort_nil, List.map_nil, Laws.Step.enabledTail, List.find?_nil]
  cases c.draining <;> cases c'.draining <;> rfl

theorem offers_inert {hooks : Hooks} {ctx : Ctx} (invariant : ctx.program.options.branchSchedule = .orderInvariant)
    {c c' : Cl} (same : Inert c c') : offers hooks ctx c = offers hooks ctx c' := by
  obtain ⟨r, st, d⟩ := same
  have hb := body_log ctx invariant c c'
  rcases d with d | quiet
  · exact offers_logFree invariant ⟨d, r, st⟩
  · have hu := units_quiet st quiet
    unfold offers
    rw [hb, r, hu, st]

theorem run_inert {hooks : Hooks} {ctx : Ctx} (invariant : ctx.program.options.branchSchedule = .orderInvariant)
    {c c' t : Cl} (same : Inert c c') {a : Action} (ran : run hooks ctx a c = some t) :
    ∃ t', run hooks ctx a c' = some t' ∧ Inert t t' := by
  obtain ⟨r, st, -⟩ := same
  obtain ⟨t', ran', d, r', st'⟩ := run_logFree invariant (c := c) (c' := { c' with draining := c.draining })
    ⟨rfl, r, st⟩ ran
  refine ⟨t', ?_, r', st', .inl d⟩
  rw [← ran']
  cases a <;> rfl

/-- **`Close := Inert` is a simulation** with `E := Inert` under `orderInvariant`. -/
theorem inert_sim {hooks : Hooks} {ctx : Ctx} (invariant : ctx.program.options.branchSchedule = .orderInvariant) :
    Sim (sys hooks ctx) Inert Inert where
  meets close := by
    have := offers_inert (hooks := hooks) invariant close
    refine ⟨.inl fun a offered => ?_, ⟨fun ⟨a, h⟩ => ⟨a, ?_⟩, fun ⟨a, h⟩ => ⟨a, ?_⟩⟩⟩
    · show a ∈ offers hooks ctx _; rw [this]; exact offered
    · show a ∈ offers hooks ctx _; rw [← this]; exact h
    · show a ∈ offers hooks ctx _; rw [this]; exact h
  runs close ran := run_inert invariant close ran
  ends close _ := close

theorem inert_equiv : Equiv Inert where
  refl _ := ⟨rfl, rfl, .inl rfl⟩
  trans := fun ⟨r1, s1, d1⟩ ⟨r2, s2, d2⟩ => ⟨r1.trans r2, s1.trans s2, by
    rcases d1 with d1 | q1
    · rcases d2 with d2 | q2
      · exact .inl (d1.trans d2)
      · exact .inr fun k => by have := q2 k; rwa [← s1] at this
    · exact .inr q1⟩

/-- A round outstanding offers exactly its next slot: join rounds are a phase of their own (M17), deterministic. -/
theorem offers_round {hooks : Hooks} {ctx : Ctx} {c : Cl} {slot : SlotKey} {rest : List SlotKey}
    (running : c.state.status.isRunning = true) (round : c.round = slot :: rest) : offers hooks ctx c = [.slot slot] := by
  simp [offers, running, round]

/-- While a signal is queued, only units are offered, and only signals among them (B9's forced work), so a stretch of
forced work is a run of `unit` actions. -/
theorem offered_signal {hooks : Hooks} {ctx : Ctx} {c : Cl} {k : UnitKey} {sig : Signal}
    (queued : c.state.queuedSignals[k]? = some sig) {a : Action} (member : a ∈ offers hooks ctx c) :
    c.round ≠ [] ∨ ∃ u next batch, a = .unit (.signal u next batch) := by
  by_cases r : c.round = []
  · right
    have listed : units c ≠ [] := by
      obtain ⟨p, pIn, -⟩ := (Laws.Step.headsOf_spec c.state).covers (k, sig)
        (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr queued)
      have inSignals := Laws.Step.mem_signalsOf.mpr ⟨p, pIn, rfl⟩
      have : Laws.Step.signalsOf (Laws.Step.headsOf c.state) ≠ [] := List.ne_nil_of_mem inSignals
      intro none_
      have empty := (List.append_eq_nil_iff.mp none_).1
      rw [Laws.Step.enabledUnits_eq] at empty
      unfold Laws.Step.enabledTail at empty
      split at empty <;> simp_all
    unfold offers at member
    split at member
    · rw [r] at member
      simp only at member
      obtain ⟨hd, tl, eq⟩ := List.exists_cons_of_ne_nil listed
      rw [eq] at member
      simp only at member
      rw [← eq] at member
      obtain ⟨e, eIn, rfl⟩ := List.mem_map.mp member
      rcases List.mem_append.mp eIn with inUnits | inRoot
      · obtain ⟨p, -, same⟩ := (Laws.Step.enabled_heads (d := c.draining) (idle := Step.idleChecks c.state) queued).1 e inUnits
        exact ⟨p.1, p.2, _, by rw [same]⟩
      · obtain ⟨u, next, same, -⟩ := Proofs.Concurrency.mem_rootFirst inRoot
        exact ⟨u, next, _, by rw [same]⟩
    · cases member
  · exact .inl r

end Concrete


/-! ## Part 3: the risk-bearing premise evaluated on the witnesses (Lean kernel)

Not a proof: the Lean kernel run on the witnesses, to show the premise `Square` asks is the one that holds there. For the
start closure of `b9-one` (CE1) and `b9-both` (two nonempty drains), the command closures of `m12-two` and `m12-nested`
(gate 1's one-sided pairs) and the last command closures of B8's witnesses, every configuration the system reaches is
visited once (memoized by its log-free fingerprint): the charged lengths and ends of every complete run, every pair of
distinct offered actions checked as `Square` asks (`x`, `x`'s stretch until `y` is offered again, `y`, `y`'s stretch;
against `y;fy;x;fx` (`ofStretches`), else any run of the same length, searched), and the metered outcome over every
schedule at fuels around the charged length, beside `Step.step` at the same `closureSteps`. Ends compare by a fingerprint
(status, queue, token and transition keys, journal length, position counter, round, host observation), not by full
state equality, which `State` does not decide. Run from the repository root:
`./scripts/lake.sh env lean spikes/k5b-induction/Induction.lean`. -/

namespace B9Check

open Kernel Kernel.Step K5bInd.Concrete

def stepText : UnitStep → String
  | .signal i => s!"signal{i}" | .token i => s!"token{i}" | .idle i => s!"idle{i}"
  | .offer i r => s!"offer{i}.{r}" | .finish i o => s!"finish{i}.{o}" | .ready i o => s!"ready{i}.{o}"

def keyText (k : UnitKey) : String :=
  "/".intercalate ((match k.root with | .input => "input" | _ => "root") :: k.path.reverse.map stepText)

def actText : Action → String
  | .unit (.signal u next _) => s!"{signalName next}@{keyText u}"
  | .unit (.token u _) => s!"token@{keyText u}"
  | .unit (.idle _) => "idle"
  | .slot _ => "slot" | .read => "read" | .finish => "finish"

/-- What the check compares of a configuration: the host observation, the status, queue and token keys, transition
keys, journal length and position counter, and the draining batch and round (the log excluded, `LogFree`). -/
def fingerprint (program : Program) (c : Cl) : String :=
  let obs := match Run.observationJson program c.state with | .ok j => j.compress | .error _ => "observation-error"
  s!"{c.state.status.statusName}|sig={c.state.queuedSignals.toList.map (keyText ·.1)}|tok={c.state.queuedTokens.toList.map (keyText ·.1)}|tr={c.state.transitions.toList.map (keyText ·.1)}|journal={c.state.journal.length}|next={c.state.nextOrder}|d={c.draining.map keyText}|round={c.round.length}|{obs}"

/-- An input's closure, as `Step.step` opens it: its context and the configuration after its own micro-step. A start
input opens from nothing; a command opens on `before` as `Step.onRunning` does. -/
def opened (program : Program) (before : Option State) (input : Input) : Except Failure (Ctx × Cl) := do
  let hooks := Registry.hooks
  let ctx : Ctx := { issuerContext hooks program (inputHead input).2.2.2.1 (inputAnswers input) with
    conditionChoices := (inputHead input).2.2.1 }
  let unit := UnitKey.ofRoot .input
  match input, before with
  | .start payload, none =>
    let start ← chooseStart payload.startEvent (← admittedStartsFired hooks ctx payload)
    let initial ← advanceClock payload.atMs
      ((State.initial payload.instanceId (startVariables program payload) payload.businessKey).queueBatch (.ofRoot .seed))
    admitHead hooks ctx .start payload.transients
    let s ← microStep hooks ctx unit (.input .start) (some start) State.root (beginRoot hooks ctx start payload.trigger) initial
    pure (ctx, ⟨none, [], RunLog.record {} unit, { s with reporting := [] }⟩)
  | .command data, some state =>
    let ctx := withTakeOrder ctx before .lastFirst (commandResumed? ctx · data)
    let (tag, at?, _, _, transients) := inputHead input
    let cleared : State := { state with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := state.nextOrder }
    let start ← advanceClock at? cleared
    admitHead hooks ctx tag transients
    let s ← microStep hooks ctx unit (.input tag) none State.root (command hooks ctx data) start
    pure (ctx, ⟨none, [], RunLog.record {} unit, { s with reporting := [] }⟩)
  | _, _ => .error (.rejected "not-opened-here")

/-- The metered outcomes at fuel `F` over every schedule (`uniform_fuel`'s `MRun`), memoized by log-free configuration:
exhaustive over the system. -/
partial def metered (program : Program) (ctx : Ctx) (F : Nat) (c : Cl) (memo : Std.HashMap (String × Nat) (List String)) :
    List String × Std.HashMap (String × Nat) (List String) :=
  let key := (fingerprint program c, F)
  match memo[key]? with
  | some r => (r, memo)
  | none =>
    let (r, memo) := match offers Registry.hooks ctx c, F with
      | [], _ => (["commit"], memo)
      | _, 0 => (["stop"], memo)
      | os, F + 1 => os.foldl (init := ([], memo)) fun (r, memo) a => match run Registry.hooks ctx a c with
        | some c' => let (r', memo) := metered program ctx F c' memo; ((r ++ r').eraseDups, memo)
        | none => ((r ++ ["fail"]).eraseDups, memo)
    (r, memo.insert key r)

/-- What `Inert` compares: the fingerprint, the draining batch dropped while nothing is queued. -/
def inertKey (program : Program) (c : Cl) : String :=
  if c.state.queuedSignals.isEmpty then fingerprint program { c with draining := none } else fingerprint program c

/-- The charged lengths of every complete run from `c`, and its ends, memoized: exhaustive over the system. -/
partial def lengths (program : Program) (ctx : Ctx) (c : Cl) (memo : Std.HashMap String (List Nat × List String)) :
    (List Nat × List String) × Std.HashMap String (List Nat × List String) :=
  let key := fingerprint program c
  match memo[key]? with
  | some r => (r, memo)
  | none =>
    let (r, memo) := match offers Registry.hooks ctx c with
      | [] => (([0], [inertKey program c]), memo)
      | os => os.foldl (init := (([], []), memo)) fun ((ls, es), memo) a => match run Registry.hooks ctx a c with
        | some c' => let ((ls', es'), memo) := lengths program ctx c' memo
          (((ls ++ ls'.map (· + 1)).eraseDups, (es ++ es').eraseDups), memo)
        | none => ((ls, (es ++ ["FAIL"]).eraseDups), memo)
    (r, memo.insert key r)

instance : BEq Action where
  beq a b := actText a == actText b

/-- A unit's forced stretch before `other` is offered again: while `other` is not offered, the first offered action,
run; with `other := none`, while a signal is queued. Where a stretch offers several (two begins of one batch after a
group root), any one is a `Guided` continuation for `Square`; the other order is searched (`reach`). -/
partial def stretch (ctx : Ctx) (c : Cl) (acc : List Action) (other : Option Action := none) :
    Except String (List Action × Cl) :=
  let os := offers Registry.hooks ctx c
  let done := match other with
    | some o => os.any (actText · == actText o)
    | none => c.state.queuedSignals.isEmpty
  if done then .ok (acc.reverse, c)
  else match os with
    | a :: _ => match run Registry.hooks ctx a c with
      | some c' => stretch ctx c' (a :: acc) other
      | none => .error s!"stretch step {actText a} failed"
    | [] => .error "stretch: nothing offered"

/-- Run `as` from `c`, each offered where it starts. -/
def runs (ctx : Ctx) : Cl → List Action → Except String Cl
  | c, [] => .ok c
  | c, a :: as => if (offers Registry.hooks ctx c).contains a then
      match run Registry.hooks ctx a c with
      | some c' => runs ctx c' as
      | none => .error s!"{actText a} failed"
    else .error s!"{actText a} not offered"

/-- The `inertKey`s of every configuration `n` actions from `c`, over every schedule, memoized. -/
partial def reach (program : Program) (ctx : Ctx) (n : Nat) (c : Cl) (memo : Std.HashMap (String × Nat) (List String)) :
    List String × Std.HashMap (String × Nat) (List String) :=
  let key := (fingerprint program c, n)
  match memo[key]? with
  | some r => (r, memo)
  | none =>
    let (r, memo) := match n with
      | 0 => ([inertKey program c], memo)
      | n + 1 => (offers Registry.hooks ctx c).foldl (init := ([], memo)) fun (r, memo) a =>
        match run Registry.hooks ctx a c with
        | some c' => let (r', memo) := reach program ctx n c' memo; ((r ++ r').eraseDups, memo)
        | none => (r, memo)
    (r, memo.insert key r)

/-- A run of `n` actions from `c` ending `inertKey`-equal to `target`, if any (the searched `qs`). -/
partial def findPath (program : Program) (ctx : Ctx) (target : String) : Nat → Cl → Option (List Action)
  | 0, c => if inertKey program c == target then some [] else none
  | n + 1, c => (offers Registry.hooks ctx c).findSome? fun a =>
    (run Registry.hooks ctx a c).bind fun c' => (findPath program ctx target n c').map (a :: ·)

/-- `Square`'s premise at `c` for `x`, `y`, with `ps := fx ++ y :: fy` (`x`'s forced stretch, `y`, `y`'s): `y`
succeeds, and some run of `|ps|` actions after `y` ends `Inert`-equal to `x;ps`'s end. The canonical `qs := fy ++ x :: fx`
(`ofStretches`) is tried first and reported when it is the witness. -/
def square (program : Program) (ctx : Ctx) (c : Cl) (x y : Action) : Except String String := do
  let some a := run Registry.hooks ctx x c | .error "x failed"
  let (fx, ax) ← stretch ctx a [] (some y)
  let some b := run Registry.hooks ctx y c | .error "OPEN: y fails"
  let (fy, _) ← stretch ctx b [] (some x)
  -- `y` after `x`'s stretch is followed by its own stretch where it then runs, which may differ from `fy`.
  let ay ← runs ctx ax [y]
  let (fy', m) ← stretch ctx ay []
  let ps := fx ++ y :: fy'
  let shownY := if fy'.length == fy.length then "" else s!" (y's stretch {fy.length} first, {fy'.length} after x)"
  let shown := s!"|fx|={fx.length} |fy|={fy.length}{shownY}: {actText x};{ps.map actText}"
  match runs ctx b (fy ++ x :: fx) with
  | .ok m' =>
    if fingerprint program m == fingerprint program m' then return s!"closed canonical {shown}"
    if inertKey program m == inertKey program m' then return s!"closed canonical (Inert) {shown}"
  | .error _ => pure ()
  match findPath program ctx (inertKey program m) ps.length b with
  | some qs => .ok s!"closed searched {shown} = {actText y};{qs.map actText}"
  | none => .error s!"OPEN {shown}"

/-- The premise at every pair of distinct offered actions of every reachable configuration, each configuration once
(by its log-free fingerprint): the pairs' verdicts and the number of configurations visited. -/
partial def squares (program : Program) (ctx : Ctx) (c : Cl) (seen : Std.HashSet String) (acc : Array String) :
    Std.HashSet String × Array String :=
  let key := fingerprint program c
  if seen.contains key then (seen, acc) else
  let seen := seen.insert key
  let os := offers Registry.hooks ctx c
  let acc := os.foldl (init := acc) fun acc x => os.foldl (init := acc) fun acc y =>
    if x == y then acc else acc.push (match square program ctx c x y with | .ok t => t | .error t => t)
  os.foldl (init := (seen, acc)) fun (seen, acc) a => match run Registry.hooks ctx a c with
    | some c' => squares program ctx c' seen acc
    | none => (seen, acc)

def withSteps (program : Program) (n : Nat) : Program :=
  { program with options := { program.options with bounds := { program.options.bounds with closureSteps := n } } }

/-- The state each stimulus but the last commits (the default schedule), and the last input. -/
def prefixOf (program : Program) (stimuli : List Run.RunStimulus) : Except String (Option State × Input) := do
  let some stimulus := stimuli.getLast? | .error "no stimuli"
  let last := stimulus.2.1
  let before ← (stimuli.dropLast).foldlM (init := (none : Option State)) fun before stimulus =>
    match Step.step Registry.hooks program before stimulus.2.1 with
    | .ok s => .ok (some s)
    | .error _ => .error "a prefix stimulus failed"
  pure (before, last)

/-- Check the closure of stimulus `at` of fixture `name` (the stimuli before it committed under the default schedule). -/
def check (name : String) (at_ : Nat) (fuels : List Nat) : IO Unit := do
  let dir := "spikes/k5b-induction/fixtures"
  let program ← Run.orFail name (Codec.programFromJson (← Run.readJson s!"{dir}/{name}.program.json"))
  let stimuli ← Run.orFail name (Run.stimuliFromJson (← Run.readJson s!"{dir}/{name}.scenario.json"))
  if let some refused := AdmissionRegistry.admit program then throw (IO.userError s!"{name}: refused {refused}")
  let (before, input) ← Run.orFail name (prefixOf program (stimuli.take (at_ + 1)))
  let (ctx, c0) ← match opened program before input with
    | .ok r => pure r
    | .error _ => throw (IO.userError s!"{name}: opening failed")
  let ((ls, ends), visited) := lengths program ctx c0 {}
  IO.println s!"== {name} stimulus {at_}: {visited.size} configurations (exhaustive, memoized), complete-run lengths {ls}, {ends.length} distinct ends{if ends.contains "FAIL" then " (a FAIL among them)" else ""}"
  if ends.length != 1 then
    for e in ends do IO.println s!"   END {e.take 3000}"
    throw (IO.userError s!"{name}: ends differ")
  let (_, sq) := squares program ctx c0 {} #[]
  let closed := sq.filter (·.startsWith "closed")
  let opens := sq.filter (·.startsWith "OPEN")
  let others := sq.filter fun t => !t.startsWith "closed" && !t.startsWith "OPEN"
  let count (p : String → Bool) := (sq.filter p).size
  IO.println s!"   ordered pairs checked {sq.size}: closed {closed.size} (canonical {count (·.startsWith "closed canonical |")} + canonical Inert {count (·.startsWith "closed canonical (Inert)")} + searched {count (·.startsWith "closed searched")}), open {opens.size}, unchecked {others.size}"
  let shapeOf (t : String) : String := (((t.splitOn "|fx|=").getD 1 "").splitOn ":").head!
  let shapes := (closed.toList.map shapeOf).eraseDups.map fun sh => s!"(|fx|={sh}) x{(closed.filter (shapeOf · == sh)).size}"
  IO.println s!"   closed by stretch shape: {shapes}"
  for t in (sq.toList.filter fun t => t.startsWith "closed searched").eraseDups.take 3 do IO.println s!"   {t.take 700}"
  for t in (opens ++ others).toList.take 4 do IO.println s!"   ! {t.take 700}"
  let mut memo : Std.HashMap (String × Nat) (List String) := {}
  let fuels := match fuels, ls with
    | [], [n] => [0, 1, n - 1, n, n + 1]
    | _, _ => fuels
  for F in fuels do
    let (outs, memo') := metered program ctx F c0 memo
    memo := memo'
    let kernel := match Step.step Registry.hooks (withSteps program F) before input with
      | .ok s => s!"committed {s.status.statusName}" | .error (.unsupported code) => s!"unsupported {code}" | .error _ => "other failure"
    IO.println s!"   fuel {F}: metered outcomes over every schedule {outs}; Step.step (native schedule): {kernel}"
  let some a := (offers Registry.hooks ctx c0).head? | throw (IO.userError "control: nothing offered")
  let some c1 := run Registry.hooks ctx a c0 | throw (IO.userError "control: first action failed")
  if fingerprint program c0 == fingerprint program c1 then throw (IO.userError "control: fingerprint blind")
  IO.println "   control: fingerprint separates a configuration from its successor"

#eval show IO Unit from do
  check "b9-one" 0 [0, 1, 5, 6, 7]
  check "b9-both" 0 [0, 1, 8, 9, 10]
  check "m12-two" 1 [0, 1, 22, 23, 24, 25, 26]
  check "m12-nested" 1 [0, 1, 31, 32, 33]
  -- B8's witnesses (`spikes/k5b-relation/B8Check.lean`): the last command's closure, fuels around its charged length.
  check "YZW-71" 5 []
  check "ZYW-71" 5 []
  check "c-deep" 5 []
  check "b8-waitZ-YZW-plain" 6 []
  IO.println "CHECK DONE"

end B9Check

end K5bInd

#print axioms K5bInd.progress
#print axioms K5bInd.agree
#print axioms K5bInd.never_fails
#print axioms K5bInd.terminal_length
#print axioms K5bInd.offered_shorter
#print axioms K5bInd.uniform_fuel
#print axioms K5bInd.SquareAt.ofShifted
#print axioms K5bInd.SquareAt.ofThreeStep
#print axioms K5bInd.SquareAt.ofStretches
#print axioms K5bInd.Concrete.logFree_sim
#print axioms K5bInd.Concrete.offered_signal
#print axioms K5bInd.Concrete.inert_sim
#print axioms K5bInd.Concrete.inert_equiv
