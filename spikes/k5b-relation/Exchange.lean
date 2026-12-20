import Kernel.Proofs.Concurrency

/-! Scratch (K5b round 3, B9/M17): the charged-length-preserving exchange. Part 1 generalizes `RD.lean`'s random
descent to a diamond that rejoins up to an equivalence `E` (states equal up to the run log's order and a bijection of
issued identities, as `CommitsAgree` compares them), asked only where a terminal run exists (a failure inside a
component is P6's `FailureSideAgrees`, not the exchange's). Part 2 states the relation at `Kernel.Step` units, one
charged action (one unit of `closureSteps` fuel, `Step.spend`) per ordinary unit, per join firing of a round (M17: the
round a phase of its own, its outstanding suffix kept) and for the root completion, and proves every case of its
diamond but two distinct ordinary units. Part 3 is the hardest case's offer structure (B9). -/

namespace K5bRel.Exchange

/-! ## Part 1: random descent up to an equivalence -/

section Abstract

variable {σ : Type} (R : σ → σ → Prop) (E : σ → σ → Prop)

inductive Path : σ → Nat → σ → Prop where
  | refl (s : σ) : Path s 0 s
  | cons {s t u : σ} {n : Nat} : R s t → Path t n u → Path s (n + 1) u

def Terminal (s : σ) : Prop := ∀ t, ¬ R s t

/-- Some run from `s` reaches a state with no step: the diamond is asked only there. -/
def Ends (s : σ) : Prop := ∃ m u, Path R s m u ∧ Terminal R u

/-- `E` is an equivalence that `R` cannot tell apart, step for step. -/
structure Respects : Prop where
  refl : ∀ a, E a a
  symm : ∀ a b, E a b → E b a
  step : ∀ a b a', E a b → R a a' → ∃ b', R b b' ∧ E a' b'

/-- **The charged-length-preserving exchange**: two steps from a state that ends rejoin up to `E` by paths of one
length (each side: the other's unit and the forced work both bring). -/
def Diamond : Prop :=
  ∀ s a b, Ends R s → R s a → R s b → E a b ∨ ∃ c c' n, Path R a n c ∧ Path R b n c' ∧ E c c'

variable {R E}

theorem Path.snoc {s t u : σ} {n : Nat} (path : Path R s n t) (step : R t u) : Path R s (n + 1) u := by
  induction path with
  | refl => exact .cons step (.refl _)
  | cons first _ ih => exact .cons first (ih step)

theorem Path.append {s t u : σ} {n k : Nat} (one : Path R s n t) (two : Path R t k u) : Path R s (n + k) u := by
  induction one with
  | refl => simpa using two
  | cons first _ ih =>
    have := Path.cons first (ih two)
    rwa [Nat.add_right_comm] at this

theorem Path.transfer (resp : Respects R E) {a b c : σ} {n : Nat} (path : Path R a n c) (same : E a b) :
    ∃ c', Path R b n c' ∧ E c c' := by
  induction path generalizing b with
  | refl => exact ⟨b, .refl _, same⟩
  | cons first _ ih =>
    obtain ⟨b', step, same'⟩ := resp.step _ _ _ same first
    obtain ⟨c', path, last⟩ := ih same'
    exact ⟨c', .cons step path, last⟩

theorem Terminal.transfer (resp : Respects R E) {a b : σ} (stops : Terminal R a) (same : E a b) : Terminal R b :=
  fun t step => by
    obtain ⟨t', back, -⟩ := resp.step _ _ _ (resp.symm _ _ same) step
    exact stops t' back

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

/-- Under the exchange, a run of length `m` to a terminal state bounds every run by `m`, and every run to a terminal
state has length `m`. -/
theorem bounds (resp : Respects R E) (diamond : Diamond R E) : ∀ (m : Nat) (s u : σ), Path R s m u → Terminal R u →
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
    have other : ∀ t1, R s t1 → ∃ v, Path R t1 m v ∧ Terminal R v := by
      intro t1 step
      rcases diamond s s1 t1 ⟨m + 1, u, .cons first rest, terminal⟩ first step with same | ⟨c, c', k, toC, fromT, alike⟩
      · obtain ⟨u', moved, last⟩ := rest.transfer resp same
        exact ⟨u', moved, terminal.transfer resp last⟩
      · obtain ⟨j, v, path, stops⟩ := exists_terminal m c fun n t path => by
          have := bound1 (k + n) t (toC.append path)
          omega
        have := exact1 (k + j) v (toC.append path) stops
        obtain ⟨v', moved, last⟩ := path.transfer resp alike
        refine ⟨v', ?_, stops.transfer resp last⟩
        rw [← this]
        exact fromT.append moved
    refine ⟨fun n t path => ?_, fun n t path stops => ?_⟩
    · cases path with
      | refl => omega
      | cons step rest' =>
        obtain ⟨v, path1, stops1⟩ := other _ step
        have := (ih _ v path1 stops1).1 _ _ rest'
        omega
    · cases path with
      | refl => exact absurd first (stops _)
      | cons step rest' =>
        obtain ⟨v, path1, stops1⟩ := other _ step
        have := (ih _ v path1 stops1).2 _ _ rest' stops
        omega

/-- **`RunBounded`'s shape** up to `E`: a run that ends with a step still offered is shorter than every run to a terminal
state from the same start, whatever stopped it (fuel, work, or a round cut between two firings). -/
theorem run_bounded (resp : Respects R E) (diamond : Diamond R E) {s t u : σ} {n m : Nat} (run : Path R s n t)
    (offered : ∃ t', R t t') (commits : Path R s m u) (terminal : Terminal R u) : n < m := by
  obtain ⟨t', step⟩ := offered
  have := (bounds resp diamond m s u commits terminal).1 (n + 1) t' (run.snoc step)
  omega

theorem equal_length (resp : Respects R E) (diamond : Diamond R E) {s u v : σ} {m n : Nat} (commits : Path R s m u)
    (terminal : Terminal R u) (commits' : Path R s n v) (terminal' : Terminal R v) : n = m :=
  (bounds resp diamond m s u commits terminal).2 n v commits' terminal'

end Abstract

#print axioms run_bounded

/-! ## Part 2: the relation at `Kernel.Step` units -/

section Concrete

open Kernel

/-- A closure state of the charged relation: the batch draining, the outstanding suffix of a join round (M17), the run
log and the state. The meter is not part of it: a metered run is a prefix of a path here, cut where `Step.spend`
refuses (fuel or work), so a stop between two firings of one round is a path ending with `round ≠ []`. -/
structure Cl where
  draining : Option UnitKey
  round : List SlotKey
  log : Step.RunLog
  state : State

/-- What the corrected relation offers (round 1): `Step.enabledUnits` under the draining batch, and the group root that
is the global breadth minimum. -/
def offered (c : Cl) : List Step.Enabled :=
  Step.enabledUnits c.state c.draining (Step.idleChecks c.state) ++ Proofs.Concurrency.rootFirst c.state

def unitOf : Step.Enabled → Proofs.Concurrency.ClosureUnit
  | .signal unit _ _ => .signal unit
  | .token unit _ => .token unit
  | .idle scope => .idle scope.id

abbrev completion (hooks : Hooks) (ctx : Ctx) (state : State) : Outcome :=
  Step.microStep hooks ctx (.ofRoot (.idle [])) (.idle State.root) none State.root
    (fun s => .ok (Step.endInstance ctx.positionLe .completed none s)) state

/-- An ordinary unit `e` offered at `c` runs, leaving `a`. -/
def UnitStep (hooks : Hooks) (ctx : Ctx) (c : Cl) (e : Step.Enabled) (a : Cl) : Prop :=
  c.state.status = .running ∧ c.round = [] ∧ e ∈ offered c ∧ ∃ key after,
    Step.runEnabled hooks ctx e c.state = .ok (key, after) ∧
    a = ⟨(unitOf e).draining, [], Step.RunLog.record c.log key, { after with reporting := [] }⟩

/-- **One charged action** (one unit of `closureSteps` fuel): an ordinary unit, one firing of a join round, the round
read once nothing is offered, or the instance's completion. -/
inductive Act (hooks : Hooks) (ctx : Ctx) : Cl → Cl → Prop where
  | unit {c a : Cl} {e : Step.Enabled} : UnitStep hooks ctx c e a → Act hooks ctx c a
  | join {c : Cl} {slot : SlotKey} {later : List SlotKey} {key : UnitKey} {after : State} :
      c.state.status = .running →
      (c.round = slot :: later ∨ c.round = [] ∧ offered c = [] ∧ Step.readyJoins hooks ctx c.state = .ok (slot :: later)) →
      Step.fireJoin hooks ctx slot c.state = .ok (key, after) →
      Act hooks ctx c ⟨none, later, Step.RunLog.record c.log key, { after with reporting := [] }⟩
  | finish {c : Cl} {after : State} :
      c.state.status = .running → c.round = [] → offered c = [] → Step.readyJoins hooks ctx c.state = .ok [] →
      c.state.idle State.root = true → completion hooks ctx c.state = .ok after →
      Act hooks ctx c ⟨none, [], Step.RunLog.record c.log (.ofRoot (.idle [])), after⟩

variable {hooks : Hooks} {ctx : Ctx}

theorem unitStep_eq {c a b : Cl} {e : Step.Enabled} (one : UnitStep hooks ctx c e a) (two : UnitStep hooks ctx c e b) :
    a = b := by
  obtain ⟨-, -, -, key, after, ran, rfl⟩ := one
  obtain ⟨-, -, -, key', after', ran', rfl⟩ := two
  rw [ran] at ran'
  cases ran'
  rfl

/-- **Every case of the exchange but two distinct ordinary units is one step**: a round fires its next join alone
(M17), the round is read and the instance completes only once nothing is offered, and one offered unit runs one way. -/
theorem act_branch {c a b : Cl} (one : Act hooks ctx c a) (two : Act hooks ctx c b) :
    a = b ∨ ∃ e e', e ≠ e' ∧ UnitStep hooks ctx c e a ∧ UnitStep hooks ctx c e' b := by
  cases one with
  | unit stepA =>
    rename_i e
    cases two with
    | unit stepB =>
      rename_i e'
      by_cases same : e = e'
      · subst same
        exact .inl (unitStep_eq stepA stepB)
      · exact .inr ⟨e, e', same, stepA, stepB⟩
    | join _ ready _ =>
      obtain ⟨-, quiet, member, -⟩ := stepA
      rcases ready with round | ⟨-, none_, -⟩
      · rw [quiet] at round
        cases round
      · rw [none_] at member
        cases member
    | finish _ _ none_ =>
      obtain ⟨-, -, member, -⟩ := stepA
      rw [none_] at member
      cases member
  | join _ ready fired =>
    cases two with
    | unit stepB =>
      obtain ⟨-, quiet, member, -⟩ := stepB
      rcases ready with round | ⟨-, none_, -⟩
      · rw [quiet] at round
        cases round
      · rw [none_] at member
        cases member
    | join _ ready' fired' =>
      left
      rcases ready with round | ⟨quiet, -, joins⟩ <;> rcases ready' with round' | ⟨quiet', -, joins'⟩
      · rw [round] at round'
        cases round'
        rw [fired] at fired'
        cases fired'
        rfl
      · rw [round] at quiet'
        cases quiet'
      · rw [quiet] at round'
        cases round'
      · rw [joins] at joins'
        cases joins'
        rw [fired] at fired'
        cases fired'
        rfl
    | finish _ quiet _ joins' =>
      rcases ready with round | ⟨-, -, joins⟩
      · rw [quiet] at round
        cases round
      · rw [joins] at joins'
        cases joins'
  | finish _ quiet none_ joins _ completed =>
    cases two with
    | unit stepB =>
      obtain ⟨-, -, member, -⟩ := stepB
      rw [none_] at member
      cases member
    | join _ ready _ =>
      rcases ready with round | ⟨-, -, joins'⟩
      · rw [quiet] at round
        cases round
      · rw [joins] at joins'
        cases joins'
    | finish _ _ _ _ _ completed' =>
      rw [completed] at completed'
      cases completed'
      exact .inl rfl

/-- **The exchange reduces to its unit case**: where `E` is reflexive, the relation's diamond holds once two distinct
ordinary units offered at a state that ends rejoin. -/
theorem diamond_of_units {E : Cl → Cl → Prop} (refl : ∀ a, E a a)
    (units : ∀ c a b e e', Ends (Act hooks ctx) c → e ≠ e' → UnitStep hooks ctx c e a → UnitStep hooks ctx c e' b →
      ∃ x y n, Path (Act hooks ctx) a n x ∧ Path (Act hooks ctx) b n y ∧ E x y) :
    Diamond (Act hooks ctx) E := by
  intro c a b ends one two
  rcases act_branch one two with same | ⟨e, e', apart, stepA, stepB⟩
  · subst same
    exact .inl (refl a)
  · exact .inr (units c a b e e' ends apart stepA stepB)

end Concrete

#print axioms act_branch
#print axioms diamond_of_units

/-! ## Part 3: the hardest case's offer structure (B9)

Two distinct ordinary units offered at one state are two signal heads, or two of the tokens and idle checks that are
offered only while no signal is queued. A unit that leaves a signal queued blocks every token and idle check until the
queue is empty (signal priority, B9), after which a token still queued is offered again; while signals are queued what
is offered reads only the queue and the draining batch, so a signal stretch replays wherever both agree. -/

section Offers

open Kernel

/-- While a signal is queued, the relation offers only signals: no token and no idle check (B9's forced work). -/
theorem offered_signal {c : Cl} {k : UnitKey} {sig : Signal} (queued : c.state.queuedSignals[k]? = some sig)
    {e : Step.Enabled} (member : e ∈ offered c) : ∃ u next batch, e = .signal u next batch := by
  rcases List.mem_append.mp member with inUnits | inRoot
  · obtain ⟨p, -, same⟩ := (Laws.Step.enabled_heads (d := c.draining) (idle := Step.idleChecks c.state) queued).1 e inUnits
    exact ⟨p.1, p.2, _, same⟩
  · obtain ⟨u, next, same, -⟩ := Proofs.Concurrency.mem_rootFirst inRoot
    exact ⟨u, next, _, same⟩

/-- Once no signal is queued, a token still queued is offered again (B9: the other token runs after the forced work). -/
theorem token_offered {c : Cl} (quiet : ∀ k : UnitKey, c.state.queuedSignals[k]? = none) {t : UnitKey} {tok : Token}
    (queued : c.state.queuedTokens[t]? = some tok) : Step.Enabled.token t tok ∈ offered c := by
  have none_ : Laws.Step.headsOf c.state = [] := List.eq_nil_iff_forall_not_mem.mpr fun p member => by
    have inList := (Laws.Step.headsOf_spec c.state).within p member
    have found := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp inList
    rw [quiet] at found
    cases found
  apply List.mem_append_left
  rw [Laws.Step.enabledUnits_eq, none_]
  simp only [Laws.Step.signalsOf, List.mergeSort_nil, List.map_nil, Laws.Step.enabledTail, List.find?_nil]
  cases c.draining <;> simp [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, queued]

/-- **The offer frame of a signal stretch**: while a signal is queued, what is offered reads only the signal queue and the
draining batch, so two states that agree on both offer the same units. -/
theorem offered_congr {c c' : Cl} (drains : c.draining = c'.draining) (same : c.state.queuedSignals = c'.state.queuedSignals)
    {k : UnitKey} {sig : Signal} (queued : c.state.queuedSignals[k]? = some sig) : offered c = offered c' := by
  have heads : Laws.Step.headsOf c.state = Laws.Step.headsOf c'.state := by
    unfold Laws.Step.headsOf
    rw [same]
  have roots : Proofs.Concurrency.rootFirst c.state = Proofs.Concurrency.rootFirst c'.state := by
    unfold Proofs.Concurrency.rootFirst
    rw [same]
  have listed : Laws.Step.signalsOf (Laws.Step.headsOf c.state) ≠ [] := by
    obtain ⟨p, pIn, -⟩ := (Laws.Step.headsOf_spec c.state).covers (k, sig)
      (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr queued)
    exact List.ne_nil_of_mem (Laws.Step.mem_signalsOf.mpr ⟨p, pIn, rfl⟩)
  unfold offered
  rw [Laws.Step.enabledUnits_eq, Laws.Step.enabledUnits_eq, ← heads, roots, drains]
  congr 1
  generalize Laws.Step.signalsOf (Laws.Step.headsOf c.state) = signals at listed ⊢
  unfold Laws.Step.enabledTail
  split
  · rfl
  · simp [listed]

end Offers

#print axioms offered_signal
#print axioms token_offered
#print axioms offered_congr

/-! ## Part 4: the hardest case assembled (two tokens with forced signal work, B9)

Two tokens offered at one state, each forcing the signal stretch it queues before anything else runs. The exchange
runs the first token's stretch, then the other token and its stretch replayed, on each side, so both sides charge
`1 + f + 1 + g` actions. What the assembly takes as premises is exactly the remaining kernel content: that each stretch
ends (`Drain`), that a stretch's signal steps replay on the other side (`Replays`, the unit-level commutation read
through `offered_congr`), that the other token is offered and starts the shift after a stretch (`token_offered`
and the token square), and that the two shifted end states are equal up to `E`. -/

section Hardest

open Kernel

variable {hooks : Hooks} {ctx : Ctx}

def Quiet (c : Cl) : Prop := ∀ k : UnitKey, c.state.queuedSignals[k]? = none

/-- A forced signal stretch: signal steps until no signal is queued. -/
inductive Drain (hooks : Hooks) (ctx : Ctx) : Cl → Nat → Cl → Prop where
  | quiet {c : Cl} : Quiet c → Drain hooks ctx c 0 c
  | step {c a d : Cl} {n : Nat} {u : UnitKey} {next : Signal} {batch : UnitKey} :
      UnitStep hooks ctx c (.signal u next batch) a → Drain hooks ctx a n d → Drain hooks ctx c (n + 1) d

theorem Drain.path {c d : Cl} {n : Nat} (drain : Drain hooks ctx c n d) : Path (Act hooks ctx) c n d := by
  induction drain with
  | quiet => exact .refl _
  | step first _ ih => exact .cons (.unit first) ih

/-- A shift `Sh x y` (y is x with the other token's stretch also run) replays every signal step of a stretch. -/
def Replays (hooks : Hooks) (ctx : Ctx) (Sh : Cl → Cl → Prop) : Prop :=
  ∀ x y x' u next batch, Sh x y → UnitStep hooks ctx x (.signal u next batch) x' →
    ∃ y', UnitStep hooks ctx y (.signal u next batch) y' ∧ Sh x' y'

theorem Drain.replay {Sh : Cl → Cl → Prop} (replays : Replays hooks ctx Sh) (quiets : ∀ x y, Sh x y → Quiet x → Quiet y)
    {x x' y : Cl} {n : Nat} (drain : Drain hooks ctx x n x') (shifted : Sh x y) :
    ∃ y', Drain hooks ctx y n y' ∧ Sh x' y' := by
  induction drain generalizing y with
  | quiet still => exact ⟨y, .quiet (quiets _ _ shifted still), shifted⟩
  | step first _ ih =>
    obtain ⟨y1, step1, shifted1⟩ := replays _ _ _ _ _ _ shifted first
    obtain ⟨y', rest, last⟩ := ih shifted1
    exact ⟨y', .step step1 rest, last⟩

/-- **The token exchange (B9's case), assembled**: both sides charge the two tokens and both stretches, `f + 1 + g`
after the first token, and end equal up to `E`. -/
theorem token_exchange {E : Cl → Cl → Prop} {a b a1 b1 : Cl} {t1 t2 : UnitKey} {k1 k2 : Token} {f g : Nat}
    (drainA : Drain hooks ctx a f a1) (drainB : Drain hooks ctx b g b1)
    {ShA ShB : Cl → Cl → Prop} (replaysA : Replays hooks ctx ShA) (replaysB : Replays hooks ctx ShB)
    (quietsA : ∀ x y, ShA x y → Quiet x → Quiet y) (quietsB : ∀ x y, ShB x y → Quiet x → Quiet y)
    (offerA : ∃ b2, UnitStep hooks ctx b1 (.token t1 k1) b2) (offerB : ∃ a2, UnitStep hooks ctx a1 (.token t2 k2) a2)
    (startA : ∀ b2, UnitStep hooks ctx b1 (.token t1 k1) b2 → ShA a b2)
    (startB : ∀ a2, UnitStep hooks ctx a1 (.token t2 k2) a2 → ShB b a2)
    (close : ∀ x y, ShB b1 x → ShA a1 y → E x y) :
    ∃ x y n, Path (Act hooks ctx) a n x ∧ Path (Act hooks ctx) b n y ∧ E x y := by
  obtain ⟨a2, runB⟩ := offerB
  obtain ⟨b2, runA⟩ := offerA
  obtain ⟨a3, replayedB, endA⟩ := drainB.replay replaysB quietsB (startB a2 runB)
  obtain ⟨b3, replayedA, endB⟩ := drainA.replay replaysA quietsA (startA b2 runA)
  refine ⟨a3, b3, f + (g + 1), drainA.path.append (.cons (.unit runB) replayedB.path), ?_, close _ _ endA endB⟩
  have := drainB.path.append (.cons (.unit runA) replayedA.path)
  rwa [show g + (f + 1) = f + (g + 1) by omega] at this

/-- **`Replays` from the unit-level commutation alone**: a shift that keeps the signal queue and the draining batch offers
each replayed signal (`offered_congr`), so what remains is that the signal runs on the shifted state and keeps the
shift, which is K5b's unit-level diamond for the pair. -/
theorem replays_of {Sh : Cl → Cl → Prop}
    (frame : ∀ x y, Sh x y → x.draining = y.draining ∧ x.state.queuedSignals = y.state.queuedSignals ∧ y.round = [] ∧
      y.state.status = .running)
    (runs : ∀ x y u next batch key after, Sh x y → x.state.queuedSignals[u]? = some next →
      Step.runEnabled hooks ctx (.signal u next batch) x.state = .ok (key, after) →
      ∃ key' after', Step.runEnabled hooks ctx (.signal u next batch) y.state = .ok (key', after') ∧
        Sh ⟨(unitOf (.signal u next batch)).draining, [], Step.RunLog.record x.log key, { after with reporting := [] }⟩
          ⟨(unitOf (.signal u next batch)).draining, [], Step.RunLog.record y.log key', { after' with reporting := [] }⟩) :
    Replays hooks ctx Sh := by
  intro x y x' u next batch shifted step
  obtain ⟨-, -, member, key, after, ran, rfl⟩ := step
  have queued : x.state.queuedSignals[u]? = some next :=
    Proofs.Concurrency.mem_offered (s := x.state) (d := x.draining) (idle := Step.idleChecks x.state) member
  obtain ⟨drains, same, quiet, running⟩ := frame x y shifted
  have member' : Step.Enabled.signal u next batch ∈ offered y := offered_congr drains same queued ▸ member
  obtain ⟨key', after', ran', kept⟩ := runs x y u next batch key after shifted queued ran
  exact ⟨_, ⟨running, quiet, member', key', after', ran', rfl⟩, kept⟩

end Hardest

/-! ## Shift form from the draft's unit diamond (calibration: restatement cost)

The draft K5b states its unit diamond over bare states (`Commute`, `strip`, `runs_commute` in
`Proofs/Concurrency/EqualRuns.lean` of the draft): one step each, literal state equality, each unit standing after the
other. Here that form is instantiated at `Kernel.Step` units and lifted to `Cl`, to read off round 3's `Replays`,
`quiets` and the token square. -/

section Shift

open Kernel

variable {σ α : Type} {step : α → σ → σ → Prop} {good : σ → Prop}

inductive Run (step : α → σ → σ → Prop) (mine : σ → α → Prop) : σ → List α → σ → Prop where
  | nil {s} : Run step mine s [] s
  | cons {s m t a as} : mine s a → step a s m → Run step mine m as t → Run step mine s (a :: as) t

def Commute (step : α → σ → σ → Prop) (good : σ → Prop) (mine theirs : σ → α → Prop) : Prop :=
  ∀ s t t' a b, good s → mine s a → theirs s b → step a s t → step b s t' → theirs t b ∧ mine t' a ∧ ∃ x, step b t x ∧ step a t' x

def Keeps (step : α → σ → σ → Prop) (good : σ → Prop) (mine : σ → α → Prop) : Prop := ∀ s t a, good s → mine s a → step a s t → good t

theorem strip {mine theirs : σ → α → Prop} (commute : Commute step good mine theirs) (keeps : Keeps step good mine) {s t : σ} {as : List α}
    (run : Run step mine s as t) : ∀ {b t'}, good s → theirs s b → step b s t' → ∃ x, step b t x ∧ Run step mine t' as x ∧ theirs t b := by
  induction run with
  | nil => exact fun _ stands ran => ⟨_, ran, .nil, stands⟩
  | cons first ran rest ih =>
    intro b t' good_ stands ran'
    obtain ⟨standsM, first', x, one, two⟩ := commute _ _ _ _ _ good_ first stands ran ran'
    obtain ⟨y, last, rest', standsT⟩ := ih (keeps _ _ _ good_ first ran) standsM one
    exact ⟨y, last, .cons first' two rest', standsT⟩

variable {hooks : Hooks} {ctx : Ctx}

/-- The draft's unit step on bare states (`Equal.unitRun`). -/
def Ran (hooks : Hooks) (ctx : Ctx) (e : Step.Enabled) (s t : State) : Prop :=
  (Step.runEnabled hooks ctx e s).map (fun ran => { ran.2 with reporting := [] }) = .ok t

theorem Ran.of {e : Step.Enabled} {s : State} {key : UnitKey} {after : State} (ran : Step.runEnabled hooks ctx e s = .ok (key, after)) :
    Ran hooks ctx e s { after with reporting := [] } := by
  simp [Ran, ran, Except.map]

theorem Ran.to {e : Step.Enabled} {s t : State} (ran : Ran hooks ctx e s t) :
    ∃ key after, Step.runEnabled hooks ctx e s = .ok (key, after) ∧ t = { after with reporting := [] } := by
  unfold Ran at ran
  cases h : Step.runEnabled hooks ctx e s with
  | error _ => simp [h, Except.map] at ran
  | ok r => simp [h, Except.map] at ran; exact ⟨r.1, r.2, rfl, ran.symm⟩

theorem Ran.det {e : Step.Enabled} {s t t' : State} (one : Ran hooks ctx e s t) (two : Ran hooks ctx e s t') : t = t' := by
  unfold Ran at one two; rw [one] at two; cases two; rfl

/-- `y` is `x` with the other side's units `es` (a token and its whole stretch) also run: round 3's shift. -/
def Shift (hooks : Hooks) (ctx : Ctx) (good : State → Prop) (mine : State → Step.Enabled → Prop) (x y : Cl) : Prop :=
  x.draining = y.draining ∧ x.state.queuedSignals = y.state.queuedSignals ∧ y.round = [] ∧ y.state.status = .running ∧
    good x.state ∧ ∃ es, Run (Ran hooks ctx) mine x.state es y.state

/-- **`Replays` from the draft's diamond**: the shift replays every signal step, given the diamond (`Commute`, `Keeps`)
and two frames the draft's form does not carry: the signal queue agrees after the same step on both sides (`queue`),
and the other side's run keeps the instance running (`alive`). -/
theorem shift_replays {good : State → Prop} {mine theirs : State → Step.Enabled → Prop} (commute : Commute (Ran hooks ctx) good mine theirs)
    (keeps : Keeps (Ran hooks ctx) good mine) (keeps' : Keeps (Ran hooks ctx) good theirs)
    (signals : ∀ s u next batch, good s → s.queuedSignals[u]? = some next → theirs s (.signal u next batch))
    (queue : ∀ s t e s' t' es, Run (Ran hooks ctx) mine s es t → Ran hooks ctx e s s' → Ran hooks ctx e t t' →
      s.queuedSignals = t.queuedSignals → s'.queuedSignals = t'.queuedSignals)
    (alive : ∀ s es t, good s → Run (Ran hooks ctx) mine s es t → t.status = .running) :
    Replays hooks ctx (Shift hooks ctx good mine) := by
  refine replays_of (fun x y shifted => ⟨shifted.1, shifted.2.1, shifted.2.2.1, shifted.2.2.2.1⟩) ?_
  intro x y u next batch key after shifted queued ran
  obtain ⟨_, same, _, _, good_, es, run⟩ := shifted
  obtain ⟨z, ran', run', _⟩ := strip commute keeps run good_ (signals _ _ _ batch good_ queued) (Ran.of ran)
  obtain ⟨key', after', ran'', rfl⟩ := Ran.to ran'
  have good' := keeps' _ _ _ good_ (signals _ _ _ batch good_ queued) (Ran.of ran)
  exact ⟨key', after', ran'', rfl, queue _ _ _ _ _ es run (Ran.of ran) (Ran.of ran'') same, rfl, alive _ _ _ good' run', good', es, run'⟩

theorem shift_quiets {good : State → Prop} {mine : State → Step.Enabled → Prop} (x y : Cl)
    (shifted : Shift hooks ctx good mine x y) (still : Quiet x) : Quiet y := fun k => shifted.2.1 ▸ still k

/-- **The token square from the draft's diamond**: running the first token after the other side's whole run lands in
the shift of running it first. -/
theorem shift_start {good : State → Prop} {mine theirs : State → Step.Enabled → Prop} (commute : Commute (Ran hooks ctx) good mine theirs)
    (keeps : Keeps (Ran hooks ctx) good mine) (keeps' : Keeps (Ran hooks ctx) good theirs)
    (alive : ∀ s es t, good s → Run (Ran hooks ctx) mine s es t → t.status = .running)
    {s : State} {a b1 : Cl} {t1 : UnitKey} {k1 : Token} (good_ : good s) (stands : theirs s (.token t1 k1))
    (first : Ran hooks ctx (.token t1 k1) s a.state) (drains : a.draining = (unitOf (.token t1 k1)).draining)
    {es : List Step.Enabled} (run : Run (Ran hooks ctx) mine s es b1.state)
    (queues : a.state.queuedSignals = b1.state.queuedSignals → ∀ b2 : Cl, Ran hooks ctx (.token t1 k1) b1.state b2.state →
      a.state.queuedSignals = b2.state.queuedSignals)
    (quietA : a.state.queuedSignals = b1.state.queuedSignals) :
    ∀ b2, UnitStep hooks ctx b1 (.token t1 k1) b2 → Shift hooks ctx good mine a b2 := by
  intro b2 step
  obtain ⟨_, _, _, key, after, ran, rfl⟩ := step
  obtain ⟨z, ran', run', _⟩ := strip commute keeps run good_ stands first
  have := Ran.det ran' (Ran.of ran)
  subst this
  have good' := keeps' _ _ _ good_ stands first
  exact ⟨drains, queues quietA _ ran', rfl, alive _ _ _ good' run', good', es, run'⟩

end Shift

#print axioms shift_replays
#print axioms shift_start
#print axioms token_exchange
#print axioms replays_of

end K5bRel.Exchange
