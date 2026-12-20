module

public import Kernel.Proofs.Concurrency
public import Kernel.Proofs.Concurrency.Settles
public import Kernel.Laws.Step.Settled
public import Kernel.Laws.AdmissionRegistry
import all Kernel.Step

/-! # Scratch sketch: K5b's metered capacity relation (statement design, 2026-12-20)

A metered refinement of the closure relation (`Proofs.Concurrency.Reaches`, `Runs`). A metered state carries the
remaining fuel and work, the signal batch it drains, the outstanding suffix of a join round, the run log and the actual
execution prefix (the entry count each action was charged). An action is an ordinary enabled unit (`Step.Enabled`), one
firing of a join round, or the root completion; capacity is checked only once such an action is offered, as `Step.spend`
checks it. A schedule (`Sched`) fixes which ordinary units are offered and the context bodies read: `anySched` is the
closure relation's, `kernelSched` is `Step.settle`'s own order. Erasure to the unmetered relation, the executable
correspondence and the equal-length result are separate statements. Scratch only: `import all Kernel.Step` lets
`settle_sound` unfold `Step.settle`, which in the repository only `Laws.Step` may do. Every statement is proved here but
`journal_count`, the one `sorry`; `equal_length` rests on it. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Metered

open Kernel Kernel.Proofs.Concurrency

/-! ## The metered relation -/

/-- A metered state: the closure relation's state, draining batch and run log, plus the outstanding join-round suffix
(R3), the remaining meter, and the actual execution prefix, newest first: the `State.entryCount` of the state each action
ran from, which is what `Step.spend` charged (R4). The meter counts actions, never the run log, which also holds the
input's own unit (R2). -/
structure Metered where
  draining : Option UnitKey
  round : List SlotKey
  log : Step.RunLog
  charges : List Nat
  fuel : Nat
  work : Nat
  state : State

/-- What a closure runs next (R1): an ordinary unit `Step.enabledUnits` offers (a signal, a token, an idle check), one
firing of a join round, or the instance's completion. A proofs-layer type: only this module matches it. -/
inductive Action where
  | unit (enabled : Step.Enabled)
  | join (slot : SlotKey)
  | finish

/-- The closure relation's name for an ordinary unit, so a metered unit erases to the same `fire` call. -/
def unitOf : Step.Enabled → ClosureUnit
  | .signal unit _ _ => .signal unit
  | .token unit _ => .token unit
  | .idle scope => .idle scope.id

/-- The metered state where an input's closure begins under the meter `fuel`, `work`: no batch draining, no round
outstanding, the run log that records the input's own unit, nothing charged, and `start` with its reach reports emptied. -/
def initialWith (start : State) (fuel work : Nat) : Metered :=
  { draining := none, round := [], log := Step.RunLog.record {} (.ofRoot .input), charges := [], fuel, work,
    state := { start with reporting := [] } }

/-- `initialWith` at the program's two bounds (`Step.closureBound`, `Step.closureWorkBound`). -/
abbrev initial (ctx : Ctx) (start : State) : Metered :=
  initialWith start (Step.closureBound ctx) (Step.closureWorkBound ctx)

/-- `m` after an action ran under `key` and left `state`: the log records it, the prefix holds the entry count it was
charged, and the meter drops one unit and that count, as `Step.spend` does. -/
def Metered.charge (m : Metered) (key : UnitKey) (draining : Option UnitKey) (round : List SlotKey) (state : State) : Metered :=
  { draining, round, log := m.log.record key, charges := m.state.entryCount :: m.charges, fuel := m.fuel - 1,
    work := m.work - m.state.entryCount, state }

/-- Whether the meter admits one more action from `m`: a unit of fuel left, and the entries the action scans. -/
def Spendable (m : Metered) : Prop := 0 < m.fuel ∧ m.state.entryCount ≤ m.work

/-- A schedule of the metered relation: the context each body reads, the ordinary units it offers, and whether none is
left (`rest`), after which the round's joins and then the completion come. Joins and the completion are not a schedule's
choice: a round fires in `readyJoins` order (DC16), so `Sched` does not name them. -/
structure Sched where
  body : Metered → Ctx
  picks : Metered → Step.Enabled → Prop
  rest : Metered → Prop

/-- The closure relation's schedule: any unit `Step.enabledUnits` offers while `draining` drains, found as `fire` finds
it, bodies reading `ctx` (under `orderInvariant`, `Step.settleCtx` is `ctx`). -/
def anySched (ctx : Ctx) : Sched where
  body := fun _ => ctx
  picks := fun m e => (Step.enabledUnits m.state m.draining (Step.idleChecks m.state)).find? (unitOf e).names = some e
  rest := fun m => Step.enabledUnits m.state m.draining (Step.idleChecks m.state) = []

/-- `Step.settle`'s own order: its pick (`Laws.Step.Picked`), bodies reading `Step.settleCtx` of the log. -/
def kernelSched (ctx : Ctx) : Sched where
  body := fun m => Step.settleCtx ctx m.log m.state
  picks := fun m e => Laws.Step.Picked ctx m.log m.state e
  rest := fun m => Step.firstBreadth m.state.queuedSignals = none ∧ Step.nextToken ctx m.log m.state = none ∧
    Step.idleScope? (Step.settleCtx ctx m.log m.state) m.state = none

/-- The join `slot` fires next from `m`, `later` left after it: the outstanding round's head, or, with none outstanding
and no ordinary unit left, the head of the round the rest is ready for. -/
def JoinNext (hooks : Hooks) (S : Sched) (m : Metered) (slot : SlotKey) (later : List SlotKey) : Prop :=
  m.round = slot :: later ∨ m.round = [] ∧ S.rest m ∧ Step.readyJoins hooks (S.body m) m.state = .ok (slot :: later)

/-- The instance's completion is next from `m`: nothing else left, no join ready, the root idle and no signal queued. -/
def Finishes (hooks : Hooks) (S : Sched) (m : Metered) : Prop :=
  m.round = [] ∧ S.rest m ∧ Step.readyJoins hooks (S.body m) m.state = .ok [] ∧ m.state.idle State.root = true ∧
    m.state.queuedSignals.isEmpty = true

/-- The actions `S` offers at `m`, before any meter. -/
def Offered (hooks : Hooks) (S : Sched) (m : Metered) : Action → Prop
  | .unit e => m.round = [] ∧ S.picks m e
  | .join slot => ∃ later, JoinNext hooks S m slot later
  | .finish => Finishes hooks S m

/-- The completion's micro-step, as `Step.settle` runs it. -/
abbrev completion (hooks : Hooks) (ctx : Ctx) (state : State) : Outcome :=
  Step.microStep hooks ctx (.ofRoot (.idle [])) (.idle State.root) none State.root
    (fun s => .ok (Step.endInstance ctx.positionLe .completed none s)) state

/-- One metered move that the closure goes on after: an ordinary unit or a join firing, charged before it runs. -/
inductive Moves (hooks : Hooks) (S : Sched) : Metered → Action → Metered → Prop where
  | unit {m : Metered} {e : Step.Enabled} {key : UnitKey} {after : State} :
      m.state.status = .running → m.round = [] → S.picks m e → Spendable m →
      Step.runEnabled hooks (S.body m) e m.state = .ok (key, after) →
      Moves hooks S m (.unit e) (m.charge key (unitOf e).draining [] { after with reporting := [] })
  | join {m : Metered} {slot : SlotKey} {later : List SlotKey} {key : UnitKey} {after : State} :
      m.state.status = .running → JoinNext hooks S m slot later → Spendable m →
      Step.fireJoin hooks (S.body m) slot m.state = .ok (key, after) →
      Moves hooks S m (.join slot) (m.charge key none later { after with reporting := [] })

/-- Metered moves from `m` to `m'` with the actions `trace`, in run order. -/
inductive MReaches (hooks : Hooks) (S : Sched) : Metered → List Action → Metered → Prop where
  | refl (m : Metered) : MReaches hooks S m [] m
  | step {m m' m'' : Metered} {a : Action} {trace : List Action} :
      Moves hooks S m a m' → MReaches hooks S m' trace m'' → MReaches hooks S m (a :: trace) m''

/-- The capacity stop: running, an action offered, and the meter cannot pay for it. -/
def Stops (hooks : Hooks) (S : Sched) (m : Metered) : Prop :=
  m.state.status = .running ∧ (∃ a, Offered hooks S m a) ∧ ¬ Spendable m

/-- Nothing left to run: the instance stopped, or no round outstanding, no ordinary unit, no join ready, and the root
busy. -/
def Settled (hooks : Hooks) (S : Sched) (m : Metered) : Prop :=
  m.state.status ≠ .running ∨ m.round = [] ∧ S.rest m ∧ Step.readyJoins hooks (S.body m) m.state = .ok [] ∧
    (m.state.idle State.root && m.state.queuedSignals.isEmpty) = false

/-- How the closure fails at `m`: reading the rest's round, which is no action and so charges nothing; or an offered
action the meter pays for. -/
inductive MFails (hooks : Hooks) (S : Sched) (m : Metered) : Failure → Prop where
  | ready {failure : Failure} : m.state.status = .running → m.round = [] → S.rest m →
      Step.readyJoins hooks (S.body m) m.state = .error failure → MFails hooks S m failure
  | unit {e : Step.Enabled} {failure : Failure} : m.state.status = .running → m.round = [] → S.picks m e → Spendable m →
      Step.runEnabled hooks (S.body m) e m.state = .error failure → MFails hooks S m failure
  | join {slot : SlotKey} {later : List SlotKey} {failure : Failure} : m.state.status = .running →
      JoinNext hooks S m slot later → Spendable m → Step.fireJoin hooks (S.body m) slot m.state = .error failure →
      MFails hooks S m failure
  | finish {failure : Failure} : m.state.status = .running → Finishes hooks S m → Spendable m →
      completion hooks (S.body m) m.state = .error failure → MFails hooks S m failure

/-- A complete metered run from `m` with its actions and its outcome in `Step.settle`'s form: settled, completed by the
root completion (which ends the closure and keeps its reach reports), failed, or stopped by the meter. -/
inductive MRuns (hooks : Hooks) (S : Sched) (m : Metered) : List Action → Except Failure (State × Step.RunLog) → Prop where
  | settled {trace : List Action} {m' : Metered} : MReaches hooks S m trace m' → Settled hooks S m' →
      MRuns hooks S m trace (.ok (m'.state, m'.log))
  | finished {trace : List Action} {m' : Metered} {after : State} : MReaches hooks S m trace m' →
      m'.state.status = .running → Finishes hooks S m' → Spendable m' → completion hooks (S.body m') m'.state = .ok after →
      MRuns hooks S m (trace ++ [.finish]) (.ok (after, m'.log.record (.ofRoot (.idle []))))
  | failed {trace : List Action} {m' : Metered} {failure : Failure} : MReaches hooks S m trace m' →
      MFails hooks S m' failure → MRuns hooks S m trace (.error failure)
  | stopped {trace : List Action} {m' : Metered} : MReaches hooks S m trace m' → Stops hooks S m' →
      MRuns hooks S m trace (.error (.unsupported "closure-bound"))

/-! ## (a) Erasure -/

/-- A metered state mid-round drains no batch, since a join drains none: what every move keeps. -/
def Calm (m : Metered) : Prop := m.round = [] ∨ m.draining = none

/-- The run log once `key` and then `keys` ran. -/
theorem recorded_cons (log : Step.RunLog) (key : UnitKey) (keys : List UnitKey) :
    recorded log (key :: keys) = recorded (log.record key) keys := rfl

/-- `fire` of an ordinary unit's name, where `find?` finds that unit, runs it as `Step.runEnabled` does. -/
theorem fire_unitOf {hooks : Hooks} {ctx : Ctx} {d : Option UnitKey} {e : Step.Enabled} {s after : State} {key : UnitKey}
    (found : (Step.enabledUnits s d (Step.idleChecks s)).find? (unitOf e).names = some e)
    (ran : Step.runEnabled hooks ctx e s = .ok (key, after)) :
    fire hooks ctx d (unitOf e) s = some (.ok ([key], { after with reporting := [] })) := by
  cases e <;> simp only [fire, unitOf] at found ⊢ <;> simp [found, ran, Except.map]

/-- **(a) core.** A metered run of the closure relation's schedule that ends between rounds, or where the instance
stopped, erases to `Reaches`: the outstanding round of its start fires as one `fireRound`, every later round as one
`.round` unit, every ordinary unit as `fire` of its name. The meter is dropped. -/
theorem erase_reaches {hooks : Hooks} {ctx : Ctx} {m m' : Metered} {trace : List Action}
    (run : MReaches hooks (anySched ctx) m trace m') (calm : Calm m) (ends : m'.round = [] ∨ m'.state.status ≠ .running) :
    ∃ keys mid, fireRound hooks ctx m.round m.state = .ok (keys, mid) ∧
      Reaches hooks ctx m.draining (recorded m.log keys) mid m'.draining m'.log m'.state := by
  induction run with
  | refl m =>
    rcases ends with empty | stopped
    · exact ⟨[], m.state, by rw [empty]; rfl, .refl _ _ _⟩
    · refine ⟨[], m.state, ?_, .refl _ _ _⟩
      have : m.state.status.isRunning = false := by
        cases h : m.state.status.isRunning
        · rfl
        · exact absurd (Laws.State.isRunning_iff.mp h) stopped
      cases round : m.round with
      | nil => rfl
      | cons slot slots => simp [fireRound, this]
  | @step m m₁ m'' a trace moved rest ih =>
    cases moved with
    | @unit e key after running empty picked _ ran =>
      obtain ⟨keys, mid, fired, reached⟩ := ih (.inl rfl) ends
      simp only [Metered.charge, fireRound] at fired
      cases fired
      refine ⟨[], m.state, by rw [empty]; rfl, ?_⟩
      exact .step running (fire_unitOf picked ran) reached
    | @join slot later key after running next _ ran =>
      obtain ⟨keys, mid, fired, reached⟩ := ih (.inr rfl) ends
      simp only [Metered.charge] at fired reached
      have round : fireRound hooks ctx (slot :: later) m.state = .ok (key :: keys, mid) := by
        simp only [fireRound, Laws.State.isRunning_iff.mpr running, Bool.not_true, Bool.false_eq_true, ite_false]
        simp only [anySched] at ran
        simp [ran, fired, bind, Except.bind, pure, Except.pure]
      rcases next with head | ⟨empty, rested, ready⟩
      · have drained : m.draining = none := by
          rcases calm with nil | none_
          · rw [head] at nil; cases nil
          · exact none_
        refine ⟨key :: keys, mid, by rw [head]; exact round, ?_⟩
        rw [drained, recorded_cons]
        exact reached
      · refine ⟨[], m.state, by rw [empty]; rfl, ?_⟩
        have fired : fire hooks ctx m.draining .round m.state = some (.ok (key :: keys, mid)) := by
          simp only [anySched] at rested ready
          simp only [fire, rested, List.isEmpty_nil, ite_true, ready, round]
        exact .step running fired (by rw [recorded_cons]; exact reached)

/-- A run of the closure relation extended by one more unit at its end. -/
theorem Reaches.trans_step {hooks : Hooks} {ctx : Ctx} {d d' : Option UnitKey} {log log' : Step.RunLog} {s s' after : State}
    {unit : ClosureUnit} {keys : List UnitKey} (reached : Reaches hooks ctx d log s d' log' s')
    (running : s'.status = .running) (fired : fire hooks ctx d' unit s' = some (.ok (keys, after))) :
    Reaches hooks ctx d log s unit.draining (recorded log' keys) after := by
  induction reached with
  | refl => exact .step running fired (.refl _ _ _)
  | step alive stepped _ ih => exact .step alive stepped (ih running fired)

/-- A run of the closure relation that fails where it stands: from `s` under `log`, draining `d`, it reaches a running
state where some unit fails, as `Runs.fail` reads it. -/
def FailsFrom (hooks : Hooks) (ctx : Ctx) (d : Option UnitKey) (log : Step.RunLog) (s : State) (failure : Failure) : Prop :=
  ∃ d' log' before unit, Reaches hooks ctx d log s d' log' before ∧ before.status = .running ∧
    fire hooks ctx d' unit before = some (.error failure)

/-- An ordinary unit that fails fails as `fire` of its name. -/
theorem fire_unitOf_error {hooks : Hooks} {ctx : Ctx} {d : Option UnitKey} {e : Step.Enabled} {s : State} {failure : Failure}
    (found : (Step.enabledUnits s d (Step.idleChecks s)).find? (unitOf e).names = some e)
    (ran : Step.runEnabled hooks ctx e s = .error failure) :
    fire hooks ctx d (unitOf e) s = some (.error failure) := by
  cases e <;> simp only [fire, unitOf] at found ⊢ <;> simp [found, ran, Except.map]

/-- The failure half of (a): a metered run that fails erases to a failing run of the closure relation, its start's
outstanding round failing inside `fireRound` or completing first. -/
theorem erase_fails {hooks : Hooks} {ctx : Ctx} {m m' : Metered} {trace : List Action} {failure : Failure}
    (run : MReaches hooks (anySched ctx) m trace m') (calm : Calm m) (fails : MFails hooks (anySched ctx) m' failure) :
    fireRound hooks ctx m.round m.state = .error failure ∨ ∃ keys mid, fireRound hooks ctx m.round m.state = .ok (keys, mid) ∧
      FailsFrom hooks ctx m.draining (recorded m.log keys) mid failure := by
  induction run with
  | refl m =>
    cases fails with
    | ready running empty rested ready =>
      refine .inr ⟨[], m.state, by rw [empty]; rfl, _, _, _, .round, .refl _ _ _, running, ?_⟩
      simp only [anySched] at rested ready
      simp only [fire, rested, List.isEmpty_nil, ite_true, ready]
    | unit running empty picked _ ran =>
      exact .inr ⟨[], m.state, by rw [empty]; rfl, _, _, _, _, .refl _ _ _, running, fire_unitOf_error picked ran⟩
    | @join slot later _ running next _ ran =>
      simp only [anySched] at ran
      rcases next with head | ⟨empty, rested, ready⟩
      · left
        rw [head]
        simp [fireRound, Laws.State.isRunning_iff.mpr running, ran, bind, Except.bind]
      · refine .inr ⟨[], m.state, by rw [empty]; rfl, _, _, _, .round, .refl _ _ _, running, ?_⟩
        simp only [anySched] at rested ready
        simp [fire, rested, ready, fireRound, Laws.State.isRunning_iff.mpr running, ran, bind, Except.bind]
    | finish running finishes _ ran =>
      obtain ⟨empty, rested, ready, idle, _⟩ := finishes
      refine .inr ⟨[], m.state, by rw [empty]; rfl, _, _, _, .finish, .refl _ _ _, running, ?_⟩
      simp only [anySched] at rested ready ran
      simp [fire, rested, ready, idle, ran, Except.map]
  | @step m m₁ m'' a trace moved rest ih =>
    cases moved with
    | @unit e key after running empty picked _ ran =>
      rcases ih (.inl rfl) fails with failed | ⟨keys, mid, fired, failing⟩
      · simp [Metered.charge, fireRound] at failed
      · simp only [Metered.charge, fireRound] at fired
        cases fired
        obtain ⟨d', log', before, u, reached, alive, broke⟩ := failing
        exact .inr ⟨[], m.state, by rw [empty]; rfl, d', log', before, u,
          .step running (fire_unitOf picked ran) reached, alive, broke⟩
    | @join slot later key after running next _ ran =>
      simp only [anySched] at ran
      have head : ∀ {r}, fireRound hooks ctx later { after with reporting := [] } = r →
          fireRound hooks ctx (slot :: later) m.state = (do
            let (keys, last) ← r
            return (key :: keys, last)) := fun {r} later_ => by
        simp only [fireRound, Laws.State.isRunning_iff.mpr running, Bool.not_true, Bool.false_eq_true, ite_false]
        simp [ran, later_, bind, Except.bind]
      rcases next with front | ⟨empty, rested, ready⟩
      · have drained : m.draining = none := by
          rcases calm with nil | none_
          · rw [front] at nil; cases nil
          · exact none_
        rw [front, drained]
        rcases ih (.inr rfl) fails with failed | ⟨keys, mid, fired, failing⟩
        · left
          simp only [Metered.charge] at failed
          rw [head failed]; rfl
        · right
          simp only [Metered.charge] at fired failing
          refine ⟨key :: keys, mid, by rw [head fired]; rfl, ?_⟩
          rw [recorded_cons]; exact failing
      · simp only [anySched] at rested ready
        rcases ih (.inr rfl) fails with failed | ⟨keys, mid, fired, failing⟩
        · simp only [Metered.charge] at failed
          refine .inr ⟨[], m.state, by rw [empty]; rfl, _, _, _, .round, .refl _ _ _, running, ?_⟩
          simp only [fire, rested, List.isEmpty_nil, ite_true, ready, head failed]; rfl
        · simp only [Metered.charge] at fired failing
          obtain ⟨d', log', before, u, reached, alive, broke⟩ := failing
          have round : fire hooks ctx m.draining .round m.state = some (.ok (key :: keys, mid)) := by
            simp only [fire, rested, List.isEmpty_nil, ite_true, ready, head fired]; rfl
          refine .inr ⟨[], m.state, by rw [empty]; rfl, d', log', before, u, .step running round ?_, alive, broke⟩
          rw [recorded_cons]; exact reached

/-- Where the closure relation's metered schedule settles, the closure relation is complete. -/
theorem settled_complete {hooks : Hooks} {ctx : Ctx} {m : Metered} (settled : Settled hooks (anySched ctx) m) :
    Complete hooks ctx m.state := by
  rcases settled with stopped | ⟨_, rested, ready, busy⟩
  · exact .inl stopped
  · right
    simp only [anySched] at rested ready
    have none_ := Laws.Step.unsignalled_of_empty (by rw [rested]; rfl)
    have cleared : m.state.queuedSignals = ∅ := Std.ExtTreeMap.ext_getElem? fun k => by simp [none_ k]
    have unsignalled : Step.firstBreadth m.state.queuedSignals = none :=
      Laws.Step.firstBreadth_eq_none.mpr (by rw [cleared]; simp)
    have plain : Step.enabledUnits m.state none (Step.idleChecks m.state) = [] := by
      rw [enabled_unsignalled unsignalled, ← enabled_unsignalled (d := m.draining) unsignalled, rested]
    have idle : m.state.idle State.root = false := by simpa [cleared] using busy
    intro unit
    cases unit <;> simp [fire, plain, ready, idle]

/-- The instance's completion stops it (`Concurrency.Picks.completes`, per state): `Runs` ends a run that completes
the instance only where it no longer runs. An existing premise of the settle bridge, not a new obligation. -/
def CompletionStops (hooks : Hooks) (ctx : Ctx) : Prop :=
  ∀ s after, s.status = .running → completion hooks ctx s = .ok after → after.status ≠ .running

/-- **(a).** A complete metered run of the closure relation's schedule from where a closure begins is a complete run of
the closure relation (`Runs`) with the same outcome, or it stopped on its meter with an action offered. -/
theorem erase_runs {hooks : Hooks} {ctx : Ctx} (completes : CompletionStops hooks ctx) {start : State}
    {trace : List Action} {outcome : Except Failure (State × Step.RunLog)}
    (run : MRuns hooks (anySched ctx) (initial ctx start) trace outcome) :
    Runs hooks ctx (Step.RunLog.record {} (.ofRoot .input)) start outcome ∨
      outcome = .error (.unsupported "closure-bound") ∧ ∃ trace' m, MReaches hooks (anySched ctx) (initial ctx start) trace' m ∧
        Stops hooks (anySched ctx) m := by
  cases run with
  | settled reach settled =>
    have ends : _ ∨ _ := settled.elim (fun stopped => .inr stopped) fun rest => .inl rest.1
    obtain ⟨keys, mid, fired, reached⟩ := erase_reaches reach (.inl rfl) ends
    simp only [initialWith, fireRound] at fired
    cases fired
    exact .inl (.done reached (settled_complete settled))
  | @finished _ m' after reach running finishes _ ran =>
    obtain ⟨keys, mid, fired, reached⟩ := erase_reaches reach (.inl rfl) (.inl finishes.1)
    simp only [initialWith, fireRound] at fired
    cases fired
    obtain ⟨_, rested, ready, idle, _⟩ := finishes
    simp only [anySched] at rested ready ran
    have fired : fire hooks ctx m'.draining .finish m'.state = some (.ok ([.ofRoot (.idle [])], after)) := by
      simp [fire, rested, ready, idle, ran, Except.map]
    exact .inl (.done (Reaches.trans_step reached running fired) (.inl (completes _ _ running ran)))
  | failed reach fails =>
    rcases erase_fails reach (.inl rfl) fails with failed | ⟨keys, mid, fired, d', log', before, u, reached, alive, broke⟩
    · simp [initialWith, fireRound] at failed
    · simp only [initialWith, fireRound] at fired
      cases fired
      exact .inl (.fail reached alive broke)
  | stopped reach stops => exact .inr ⟨rfl, _, _, reach, stops⟩

/-- The one entry of `l` that a name matches is the one `find?` finds. -/
theorem find_of_sole {l : List Step.Enabled} {u : ClosureUnit} {e : Step.Enabled} (member : e ∈ l)
    (named : u.names e = true) (sole : ∀ e' ∈ l, u.names e' = true → e' = e) : l.find? u.names = some e := by
  cases got : l.find? u.names with
  | none => exact absurd named (by simpa using List.find?_eq_none.mp got e member)
  | some e' => rw [sole e' (List.mem_of_find?_eq_some got) (List.find?_some got)]

/-- Where `Concurrency.Picks` holds, the unit `Step.settle` picks is the one the closure relation's schedule finds under its
name (`fire_of_picked`'s argument, stopped before `fire`). -/
theorem picks_lift {hooks : Hooks} {ctx : Ctx} (ordered : ctx.program.options.branchSchedule = .orderInvariant)
    (fixed : ∀ log s, Step.settleCtx ctx log s = ctx) {log : Step.RunLog} {d : Option UnitKey} {e : Step.Enabled}
    {s : State} (picks : Picks hooks ctx d s) (picked : Laws.Step.Picked ctx log s e) :
    (Step.enabledUnits s d (Step.idleChecks s)).find? (unitOf e).names = some e := by
  cases e with
  | signal other next batch =>
    obtain ⟨batched, first⟩ := picked
    subst batched
    refine find_of_sole (picks.signal _ _ first) (by simp [unitOf, ClosureUnit.names]) (fun e' member named => ?_)
    obtain ⟨p, _, head⟩ := (Laws.Step.enabled_heads (Laws.Step.firstBreadth_mem first)).1 e' member
    subst head
    have same : other = p.1 := by simpa [unitOf, ClosureUnit.names] using named
    subst same
    have queued : s.queuedSignals[p.1]? = some p.2 := Laws.Step.mem_enabledUnits member
    rw [Laws.Step.firstBreadth_mem first] at queued
    rw [Option.some.inj queued]
  | token other token =>
    obtain ⟨unsignalled, next⟩ := picked
    rw [Laws.Step.nextToken_orderInvariant ordered] at next
    have queued := Laws.Step.earliest_mem next
    refine find_of_sole (e := .token other token) ?_ (by simp [unitOf, ClosureUnit.names]) (fun e' member named => ?_)
    · rw [enabled_unsignalled unsignalled]
      exact List.mem_append_left _
        (List.mem_map.mpr ⟨(other, token), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr queued, by simp⟩)
    · have inside := Laws.Step.mem_enabledUnits member
      cases e' with
      | signal | idle => simp [unitOf, ClosureUnit.names] at named
      | token other' =>
        have same : other = other' := by simpa [unitOf, ClosureUnit.names] using named
        subst same
        rw [Option.some.inj (queued.symm.trans inside.1)]
  | idle scope =>
    obtain ⟨unsignalled, _, idle⟩ := picked
    rw [fixed] at idle
    have checked : scope ∈ Step.idleChecks s := by
      rw [Laws.Step.idleScope?_eq, ← Laws.Step.idleChecks_eq] at idle
      exact Laws.Step.leastPosition_mem idle
    refine find_of_sole (e := .idle scope) ?_ (by simp [unitOf, ClosureUnit.names]) (fun e' member named => ?_)
    · rw [enabled_unsignalled unsignalled]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨scope, checked, by simp⟩)
    · have inside := Laws.Step.mem_enabledUnits member
      cases e' with
      | signal | token => simp [unitOf, ClosureUnit.names] at named
      | idle other =>
        have standing : ∀ {x}, x ∈ Step.idleChecks s → x ∈ s.scopes := fun member => by
          rw [Laws.Step.idleChecks_eq] at member; exact (List.mem_filter.mp member).1
        have same : scope.id = other.id := by simpa [unitOf, ClosureUnit.names] using named
        have found := Laws.State.scopeOf?_of_mem picks.scopes (standing inside)
        rw [← same, Laws.State.scopeOf?_of_mem picks.scopes (standing checked)] at found
        rw [Option.some.inj found]

/-- Where the kernel has no unit left, neither has the closure relation. -/
theorem rest_lift {ctx : Ctx} (ordered : ctx.program.options.branchSchedule = .orderInvariant)
    (fixed : ∀ log s, Step.settleCtx ctx log s = ctx) {m : Metered} (rested : (kernelSched ctx).rest m) :
    (anySched ctx).rest m := by
  obtain ⟨unsignalled, untokened, unidle⟩ := rested
  rw [fixed] at unidle
  exact enabled_rested ordered unsignalled untokened unidle

/-- The kernel's next join is the closure relation's schedule's. -/
theorem joinNext_lift {hooks : Hooks} {ctx : Ctx} (ordered : ctx.program.options.branchSchedule = .orderInvariant)
    (fixed : ∀ log s, Step.settleCtx ctx log s = ctx) {m : Metered} {slot : SlotKey} {later : List SlotKey}
    (next : JoinNext hooks (kernelSched ctx) m slot later) : JoinNext hooks (anySched ctx) m slot later := by
  rcases next with head | ⟨empty, rested, ready⟩
  · exact .inl head
  · simp only [kernelSched, fixed] at ready
    exact .inr ⟨empty, rest_lift ordered fixed rested, ready⟩

/-- The kernel's completion is the closure relation's schedule's. -/
theorem finishes_lift {hooks : Hooks} {ctx : Ctx} (ordered : ctx.program.options.branchSchedule = .orderInvariant)
    (fixed : ∀ log s, Step.settleCtx ctx log s = ctx) {m : Metered} (finishes : Finishes hooks (kernelSched ctx) m) :
    Finishes hooks (anySched ctx) m := by
  obtain ⟨empty, rested, ready, idle, quiet⟩ := finishes
  simp only [kernelSched, fixed] at ready
  exact ⟨empty, rest_lift ordered fixed rested, ready, idle, quiet⟩

/-- **(a') the kernel's order is the relation's.** Under `orderInvariant`, where `Concurrency.Picks` holds before a unit
is picked (K5b's restated `Picks`, open), each kernel move is a move of the closure relation's schedule with the same
metered result. -/
theorem kernel_moves {hooks : Hooks} {ctx : Ctx} (fixed : ∀ log s, Step.settleCtx ctx log s = ctx)
    (ordered : ctx.program.options.branchSchedule = .orderInvariant)
    {m m' : Metered} {a : Action} (picks : m.round = [] → Picks hooks ctx m.draining m.state)
    (moved : Moves hooks (kernelSched ctx) m a m') : Moves hooks (anySched ctx) m a m' := by
  cases moved with
  | unit running empty picked spend ran =>
    simp only [kernelSched, fixed] at ran
    exact .unit running empty (picks_lift ordered fixed (picks empty) picked) spend ran
  | join running next spend fired =>
    simp only [kernelSched, fixed] at fired
    exact .join running (joinNext_lift ordered fixed next) spend fired

/-- `Concurrency.Picks` at every running state between rounds that the kernel's metered run reaches from `m₀`: the
existing open premise of the settle bridge (`settle_runs`), restated over metered states. -/
def PicksAlong (hooks : Hooks) (ctx : Ctx) (m₀ : Metered) : Prop :=
  ∀ trace m, MReaches hooks (kernelSched ctx) m₀ trace m → m.state.status = .running → m.round = [] →
    Picks hooks ctx m.draining m.state

/-- **(a') for whole runs.** Under `PicksAlong`, a complete metered run in the kernel's order is one in the closure
relation's schedule with the same actions and outcome: its moves by `kernel_moves`, its end (settled, completed,
failed or stopped) because the kernel's `rest` is the relation's (`enabled_rested`) and its picks are offered. -/
theorem kernel_runs {hooks : Hooks} {ctx : Ctx} (fixed : ∀ log s, Step.settleCtx ctx log s = ctx)
    (ordered : ctx.program.options.branchSchedule = .orderInvariant) {m₀ : Metered}
    (picks : PicksAlong hooks ctx m₀) {trace : List Action} {outcome : Except Failure (State × Step.RunLog)}
    (run : MRuns hooks (kernelSched ctx) m₀ trace outcome) : MRuns hooks (anySched ctx) m₀ trace outcome := by
  have picksAt : ∀ {trace m}, MReaches hooks (kernelSched ctx) m₀ trace m → m.state.status = .running →
      ∀ {e}, Offered hooks (kernelSched ctx) m (.unit e) → Offered hooks (anySched ctx) m (.unit e) :=
    fun reach running _ ⟨empty, picked⟩ => ⟨empty, picks_lift ordered fixed (picks _ _ reach running empty) picked⟩
  have offeredLift : ∀ {trace m a}, MReaches hooks (kernelSched ctx) m₀ trace m → m.state.status = .running →
      Offered hooks (kernelSched ctx) m a → Offered hooks (anySched ctx) m a := by
    intro trace m a reach running offered
    cases a with
    | unit e => exact picksAt reach running offered
    | join slot => obtain ⟨later, next⟩ := offered; exact ⟨later, joinNext_lift ordered fixed next⟩
    | finish => exact finishes_lift ordered fixed offered
  have reachLift : ∀ {m trace m'}, PicksAlong hooks ctx m → MReaches hooks (kernelSched ctx) m trace m' →
      MReaches hooks (anySched ctx) m trace m' := by
    intro m trace m' along reach
    induction reach with
    | refl => exact .refl _
    | @step m₁ m₂ m₃ a trace moved _ ih =>
      have running : m₁.state.status = .running := by cases moved <;> assumption
      exact .step (kernel_moves fixed ordered (fun empty => along [] _ (.refl _) running empty) moved)
        (ih fun trace m reach => along _ m (.step moved reach))
  cases run with
  | settled reach settled =>
    refine .settled (reachLift picks reach) ?_
    rcases settled with stopped | ⟨empty, rested, ready, busy⟩
    · exact .inl stopped
    · simp only [kernelSched, fixed] at ready
      exact .inr ⟨empty, rest_lift ordered fixed rested, ready, busy⟩
  | finished reach running finishes spend ended =>
    simp only [kernelSched, fixed] at ended
    exact .finished (reachLift picks reach) running (finishes_lift ordered fixed finishes) spend ended
  | failed reach fails =>
    refine .failed (reachLift picks reach) ?_
    cases fails with
    | ready running empty rested ready =>
      simp only [kernelSched, fixed] at ready
      exact .ready running empty (rest_lift ordered fixed rested) ready
    | unit running empty picked spend ran =>
      simp only [kernelSched, fixed] at ran
      exact .unit running empty (picksAt reach running ⟨empty, picked⟩).2 spend ran
    | join running next spend fired =>
      simp only [kernelSched, fixed] at fired
      exact .join running (joinNext_lift ordered fixed next) spend fired
    | finish running finishes spend ended =>
      simp only [kernelSched, fixed] at ended
      exact .finish running (finishes_lift ordered fixed finishes) spend ended
  | stopped reach stops =>
    obtain ⟨running, ⟨a, offered⟩, spent⟩ := stops
    exact .stopped (reachLift picks reach) ⟨running, ⟨a, offeredLift reach running offered⟩, spent⟩

/-! ## (b) Executable correspondence -/

/-- A complete metered run after one more move in front. -/
theorem MRuns.cons {hooks : Hooks} {S : Sched} {m m' : Metered} {a : Action} {trace : List Action}
    {outcome : Except Failure (State × Step.RunLog)} (moved : Moves hooks S m a m') (run : MRuns hooks S m' trace outcome) :
    MRuns hooks S m (a :: trace) outcome := by
  cases run with
  | settled reach settled => exact .settled (.step moved reach) settled
  | finished reach running finishes spend ran => exact .finished (.step moved reach) running finishes spend ran
  | failed reach fails => exact .failed (.step moved reach) fails
  | stopped reach stops => exact .stopped (.step moved reach) stops

/-- **(b) core, soundness half (calibration).** What `Step.settle` returns from any entry, a round outstanding or not,
is the outcome of a complete metered run in the kernel's order from the metered state of that entry, whatever batch it
names as draining and whatever prefix it carries. Proved by unfolding `settle`, which only a module that imports
`Kernel.Step` whole sees: in the repository this proof's unfoldings belong to `Laws.Step`. -/
theorem settle_sound (hooks : Hooks) (ctx : Ctx) : ∀ (fuel work : Nat) (log : Step.RunLog) (round : List SlotKey)
    (entered : State) (draining : Option UnitKey) (charges : List Nat) (outcome : Except Failure (State × Step.RunLog)),
    Step.settle hooks ctx fuel work log round entered = outcome →
    ∃ trace, MRuns hooks (kernelSched ctx)
      { draining, round, log, charges, fuel, work, state := { entered with reporting := [] } } trace outcome := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
  intro work log round entered draining charges outcome ran
  unfold Step.settle at ran
  generalize emptied : ({ entered with reporting := [] } : State) = state at ran ⊢
  have unreported : { state with reporting := [] } = state := by rw [← emptied]
  dsimp only at ran
  split at ran
  · subst ran
    have stopped : state.status ≠ .running := by
      intro running; simp_all
    exact ⟨[], .settled (.refl _) (.inl stopped)⟩
  have running : state.status = .running := by simpa using ‹¬(!state.status.isRunning) = true›
  -- one move charged by the meter, then the rest of the closure
  have go : ∀ {a : Action} {key : UnitKey} {after : State} {d : Option UnitKey} {later : List SlotKey} {k : Nat},
      fuel = k + 1 → state.entryCount ≤ work →
      Moves hooks (kernelSched ctx) { draining, round, log, charges, fuel, work, state } a
        (Metered.charge { draining, round, log, charges, fuel, work, state } key d later { after with reporting := [] }) →
      Step.settle hooks ctx k (work - state.entryCount) (log.record key) later after = outcome →
      ∃ trace, MRuns hooks (kernelSched ctx) { draining, round, log, charges, fuel, work, state } trace outcome := by
    intro a key after d later k succ _ moved rest
    obtain ⟨trace, run⟩ := ih k (by omega) _ _ _ _ d (state.entryCount :: charges) _ rest
    refine ⟨a :: trace, MRuns.cons moved ?_⟩
    simp only [Metered.charge, succ, Nat.add_sub_cancel] at run ⊢
    exact run
  -- the meter refuses an offered action
  have stop : ∀ {a : Action}, Offered hooks (kernelSched ctx) { draining, round, log, charges, fuel, work, state } a →
      (fuel = 0 ∨ work < state.entryCount) →
      ∃ trace, MRuns hooks (kernelSched ctx) { draining, round, log, charges, fuel, work, state } trace
        (.error (.unsupported "closure-bound")) := by
    intro a offered spent
    refine ⟨[], .stopped (.refl _) ⟨running, ⟨a, offered⟩, ?_⟩⟩
    simp only [Spendable]; omega
  split at ran
  · -- a round outstanding: its next join
    rename_i slot later
    have next : JoinNext hooks (kernelSched ctx) { draining, round := slot :: later, log, charges, fuel, work, state } slot later :=
      .inl rfl
    cases fuel with
    | zero => rw [Laws.Step.spend_none] at ran; subst ran; exact stop (a := .join slot) ⟨later, next⟩ (.inl rfl)
    | succ k =>
      rw [Laws.Step.spend_some] at ran
      split at ran
      · rename_i spent
        subst ran; exact stop (a := .join slot) ⟨later, next⟩ (.inr spent)
      · rename_i paid
        have paid : state.entryCount ≤ work := Nat.le_of_not_lt paid
        have spend : Spendable { draining, round := slot :: later, log, charges, fuel := k + 1, work, state } := by
          simp only [Spendable]; omega
        cases fired : Step.fireJoin hooks (Step.settleCtx ctx log state) slot state with
        | error failure =>
          simp only [fired, bind, Except.bind] at ran; subst ran
          exact ⟨[], .failed (.refl _) (.join running next spend fired)⟩
        | ok pair =>
          obtain ⟨key, after⟩ := pair
          simp only [fired, bind, Except.bind] at ran
          exact go rfl paid (.join running next spend fired) ran
  · -- no round outstanding: a signal, a token, an idle check, a ready round, the completion, or rest
    have meter : ∀ {k : Nat}, fuel = k + 1 → state.entryCount ≤ work →
        Spendable { draining, round := [], log, charges, fuel, work, state } := fun succ paid => by
      simp only [Spendable, succ]; omega
    split at ran
    · rename_i unit next first
      have picked : Offered hooks (kernelSched ctx) { draining, round := [], log, charges, fuel, work, state }
          (.unit (.signal unit next (Step.batchOf unit))) := ⟨rfl, rfl, first⟩
      cases fuel with
      | zero => rw [Laws.Step.spend_none] at ran; subst ran; exact stop picked (.inl rfl)
      | succ k =>
        rw [Laws.Step.spend_some] at ran
        split at ran
        · rename_i spent; subst ran; exact stop picked (.inr spent)
        · rename_i paid
          have paid : state.entryCount ≤ work := Nat.le_of_not_lt paid
          cases stepped : Step.microStep hooks (Step.settleCtx ctx log state) unit (Cause.signal (Step.signalName next)) none
              State.root (Step.dispatchSignal hooks (Step.settleCtx ctx log state) next)
              { state with queuedSignals := state.queuedSignals.erase unit } with
          | error failure =>
            simp only [stepped, bind, Except.bind] at ran; subst ran
            exact ⟨[], .failed (.refl _) (.unit running rfl picked.2 (meter rfl paid)
              (by simp [kernelSched, Step.runEnabled, stepped, bind, Except.bind]))⟩
          | ok after =>
            simp only [stepped, bind, Except.bind] at ran
            exact go rfl paid (.unit running rfl picked.2 (meter rfl paid)
              (by simp [kernelSched, Step.runEnabled, stepped, bind, Except.bind, pure, Except.pure])) ran
    · rename_i unsignalled
      split at ran
      · rename_i unit token tokened
        have picked : Offered hooks (kernelSched ctx) { draining, round := [], log, charges, fuel, work, state }
            (.unit (.token unit token)) := ⟨rfl, unsignalled, tokened⟩
        cases fuel with
        | zero => rw [Laws.Step.spend_none] at ran; subst ran; exact stop picked (.inl rfl)
        | succ k =>
          rw [Laws.Step.spend_some] at ran
          split at ran
          · rename_i spent; subst ran; exact stop picked (.inr spent)
          · rename_i paid
            have paid : state.entryCount ≤ work := Nat.le_of_not_lt paid
            cases moved : Step.moveToken hooks (Step.settleCtx ctx log state) unit token (state.takeToken unit) with
            | error failure =>
              simp only [moved, bind, Except.bind] at ran; subst ran
              exact ⟨[], .failed (.refl _) (.unit running rfl picked.2 (meter rfl paid)
                (by simp [kernelSched, Step.runEnabled, moved, bind, Except.bind]))⟩
            | ok after =>
              simp only [moved, bind, Except.bind] at ran
              exact go rfl paid (.unit running rfl picked.2 (meter rfl paid)
                (by simp [kernelSched, Step.runEnabled, moved, bind, Except.bind, pure, Except.pure])) ran
      · rename_i untokened
        split at ran
        · rename_i scope idle
          have picked : Offered hooks (kernelSched ctx) { draining, round := [], log, charges, fuel, work, state }
              (.unit (.idle scope)) := ⟨rfl, unsignalled, untokened, idle⟩
          cases fuel with
          | zero => rw [Laws.Step.spend_none] at ran; subst ran; exact stop picked (.inl rfl)
          | succ k =>
            rw [Laws.Step.spend_some] at ran
            split at ran
            · rename_i spent; subst ran; exact stop picked (.inr spent)
            · rename_i paid
              have paid : state.entryCount ≤ work := Nat.le_of_not_lt paid
              cases keyed : UnitKey.idleUnit? scope.id with
              | none =>
                simp only [keyed] at ran; subst ran
                exact ⟨[], .failed (.refl _) (.unit running rfl picked.2 (meter rfl paid) (by simp [kernelSched, Step.runEnabled, keyed]))⟩
              | some unit =>
                simp only [keyed] at ran
                cases stepped : Step.microStep hooks (Step.settleCtx ctx log state) unit (.idle scope.id) scope.element scope.id
                    (Step.completeIdleScope hooks (Step.settleCtx ctx log state) scope) state with
                | error failure =>
                  simp only [stepped, bind, Except.bind] at ran; subst ran
                  exact ⟨[], .failed (.refl _) (.unit running rfl picked.2 (meter rfl paid)
                    (by simp [kernelSched, Step.runEnabled, keyed, stepped, bind, Except.bind]))⟩
                | ok after =>
                  simp only [stepped, bind, Except.bind] at ran
                  exact go rfl paid (.unit running rfl picked.2 (meter rfl paid)
                    (by simp [kernelSched, Step.runEnabled, keyed, stepped, bind, Except.bind, pure, Except.pure])) ran
        · rename_i unidle
          have rest : (kernelSched ctx).rest { draining, round := [], log, charges, fuel, work, state } :=
            ⟨unsignalled, untokened, unidle⟩
          cases ready : Step.readyJoins hooks (Step.settleCtx ctx log state) state with
          | error failure =>
            simp only [ready, bind, Except.bind] at ran; subst ran
            exact ⟨[], .failed (.refl _) (.ready running rfl rest ready)⟩
          | ok slots =>
            simp only [ready, bind, Except.bind] at ran
            split at ran
            · rename_i slot later
              have next : JoinNext hooks (kernelSched ctx) { draining, round := [], log, charges, fuel, work, state } slot later :=
                .inr ⟨rfl, rest, ready⟩
              cases fuel with
              | zero => rw [Laws.Step.spend_none] at ran; subst ran; exact stop (a := .join slot) ⟨later, next⟩ (.inl rfl)
              | succ k =>
                rw [Laws.Step.spend_some] at ran
                split at ran
                · rename_i spent; subst ran; exact stop (a := .join slot) ⟨later, next⟩ (.inr spent)
                · rename_i paid
                  have paid : state.entryCount ≤ work := Nat.le_of_not_lt paid
                  cases fired : Step.fireJoin hooks (Step.settleCtx ctx log state) slot state with
                  | error failure =>
                    simp only [fired, bind, Except.bind] at ran; subst ran
                    exact ⟨[], .failed (.refl _) (.join running next (meter rfl paid) fired)⟩
                  | ok pair =>
                    obtain ⟨key, after⟩ := pair
                    simp only [fired, bind, Except.bind] at ran
                    exact go rfl paid (.join running next (meter rfl paid) fired) ran
            · split at ran
              · rename_i quiet
                simp only [Bool.and_eq_true] at quiet
                have finishes : Finishes hooks (kernelSched ctx) { draining, round := [], log, charges, fuel, work, state } :=
                  ⟨rfl, rest, ready, quiet.1, quiet.2⟩
                cases fuel with
                | zero => rw [Laws.Step.spend_none] at ran; subst ran; exact stop (a := .finish) finishes (.inl rfl)
                | succ k =>
                  rw [Laws.Step.spend_some] at ran
                  split at ran
                  · rename_i spent; subst ran; exact stop (a := .finish) finishes (.inr spent)
                  · rename_i paid
                    have paid : state.entryCount ≤ work := Nat.le_of_not_lt paid
                    cases ended : completion hooks (Step.settleCtx ctx log state) state with
                    | error failure =>
                      simp only [completion] at ended
                      simp only [ended, bind, Except.bind] at ran; subst ran
                      exact ⟨[], .failed (.refl _) (.finish running finishes (meter rfl paid) ended)⟩
                    | ok after =>
                      have ended' := ended
                      simp only [completion] at ended'
                      simp only [ended', bind, Except.bind, pure, Except.pure] at ran; subst ran
                      exact ⟨[.finish], .finished (.refl _) running finishes (meter rfl paid) ended⟩
              · rename_i busy
                subst ran
                exact ⟨[], .settled (.refl _) (.inr ⟨rfl, rest, ready, by simpa using busy⟩)⟩

/-- `Step.settle`'s pick is unique. -/
theorem picked_unique {ctx : Ctx} {log : Step.RunLog} {s : State} {e e' : Step.Enabled}
    (p : Laws.Step.Picked ctx log s e) (q : Laws.Step.Picked ctx log s e') : e = e' := by
  cases e <;> cases e' <;> simp_all [Laws.Step.Picked]

/-- Where `Step.settle` picks a unit, something is left before the joins. -/
theorem picked_not_rest {ctx : Ctx} {m : Metered} {e : Step.Enabled} (p : (kernelSched ctx).picks m e) :
    ¬ (kernelSched ctx).rest m := by
  simp only [kernelSched] at p ⊢
  cases e <;> simp_all [Laws.Step.Picked]

/-- The kernel's next join is unique. -/
theorem joinNext_unique {hooks : Hooks} {ctx : Ctx} {m : Metered} {slot slot' : SlotKey} {later later' : List SlotKey}
    (p : JoinNext hooks (kernelSched ctx) m slot later) (q : JoinNext hooks (kernelSched ctx) m slot' later') :
    slot = slot' ∧ later = later' := by
  rcases p with p | ⟨pe, _, pr⟩ <;> rcases q with q | ⟨qe, _, qr⟩
  · rw [p] at q; simpa using q
  · rw [p] at qe; cases qe
  · rw [q] at pe; cases pe
  · rw [pr] at qr; simpa using qr

/-- A unit the kernel picks excludes its next join. -/
theorem picked_not_join {hooks : Hooks} {ctx : Ctx} {m : Metered} {e : Step.Enabled} {slot : SlotKey}
    {later : List SlotKey} (empty : m.round = []) (p : (kernelSched ctx).picks m e)
    (q : JoinNext hooks (kernelSched ctx) m slot later) : False := by
  rcases q with q | ⟨_, rested, _⟩
  · rw [q] at empty; cases empty
  · exact picked_not_rest p rested

/-- Where the completion is next, the kernel picks no unit and fires no join. -/
theorem finishes_excludes {hooks : Hooks} {ctx : Ctx} {m : Metered} (finishes : Finishes hooks (kernelSched ctx) m) :
    (∀ e, ¬ (kernelSched ctx).picks m e) ∧ ∀ slot later, ¬ JoinNext hooks (kernelSched ctx) m slot later := by
  obtain ⟨empty, rested, ready, _⟩ := finishes
  refine ⟨fun e p => picked_not_rest p rested, fun slot later q => ?_⟩
  rcases q with q | ⟨_, _, ready'⟩
  · rw [q] at empty; cases empty
  · rw [ready] at ready'; cases ready'

/-- Each kernel move is a function of the state it runs from. -/
theorem moves_functional {hooks : Hooks} {ctx : Ctx} {m m₁ m₂ : Metered} {a a' : Action}
    (p : Moves hooks (kernelSched ctx) m a m₁) (q : Moves hooks (kernelSched ctx) m a' m₂) : a = a' ∧ m₁ = m₂ := by
  cases p with
  | unit _ empty picked _ ran =>
    cases q with
    | unit _ _ picked' _ ran' =>
      cases picked_unique picked picked'
      rw [ran] at ran'; cases ran'; exact ⟨rfl, rfl⟩
    | join _ next' _ _ => exact (picked_not_join empty picked next').elim
  | join _ next _ fired =>
    cases q with
    | unit _ empty' picked' _ _ => exact (picked_not_join empty' picked' next).elim
    | join _ next' _ fired' =>
      obtain ⟨same, same'⟩ := joinNext_unique next next'
      subst same same'
      rw [fired] at fired'; cases fired'; exact ⟨rfl, rfl⟩

/-- How a kernel run ends where it stands, with its outcome. -/
inductive Ends (hooks : Hooks) (ctx : Ctx) (m : Metered) : Except Failure (State × Step.RunLog) → Prop where
  | settled : Settled hooks (kernelSched ctx) m → Ends hooks ctx m (.ok (m.state, m.log))
  | finished {after : State} : m.state.status = .running → Finishes hooks (kernelSched ctx) m → Spendable m →
      completion hooks ((kernelSched ctx).body m) m.state = .ok after →
      Ends hooks ctx m (.ok (after, m.log.record (.ofRoot (.idle []))))
  | failed {failure : Failure} : MFails hooks (kernelSched ctx) m failure → Ends hooks ctx m (.error failure)
  | stopped : Stops hooks (kernelSched ctx) m → Ends hooks ctx m (.error (.unsupported "closure-bound"))

/-- A complete kernel run is moves, then an end. -/
theorem MRuns.ends {hooks : Hooks} {ctx : Ctx} {m : Metered} {trace : List Action}
    {outcome : Except Failure (State × Step.RunLog)} (run : MRuns hooks (kernelSched ctx) m trace outcome) :
    ∃ trace' m', MReaches hooks (kernelSched ctx) m trace' m' ∧ Ends hooks ctx m' outcome := by
  cases run with
  | settled reach settled => exact ⟨_, _, reach, .settled settled⟩
  | finished reach running finishes spend ran => exact ⟨_, _, reach, .finished running finishes spend ran⟩
  | failed reach fails => exact ⟨_, _, reach, .failed fails⟩
  | stopped reach stops => exact ⟨_, _, reach, .stopped stops⟩

/-- The kernel's offered action at a running state that settles: none. -/
theorem settled_not_offered {hooks : Hooks} {ctx : Ctx} {m : Metered} (settled : Settled hooks (kernelSched ctx) m)
    (running : m.state.status = .running) (a : Action) : ¬ Offered hooks (kernelSched ctx) m a := by
  rcases settled with stopped | ⟨empty, rested, ready, busy⟩
  · exact absurd running stopped
  · cases a with
    | unit e => exact fun ⟨_, p⟩ => picked_not_rest p rested
    | join slot =>
      rintro ⟨later, q | ⟨_, _, ready'⟩⟩
      · rw [q] at empty; cases empty
      · rw [ready] at ready'; cases ready'
    | finish =>
      rintro ⟨_, _, _, idle, quiet⟩
      simp [idle, quiet] at busy

/-- A kernel move excludes every end where it stands. -/
theorem moves_not_ends {hooks : Hooks} {ctx : Ctx} {m m₁ : Metered} {a : Action}
    {outcome : Except Failure (State × Step.RunLog)} (moved : Moves hooks (kernelSched ctx) m a m₁)
    (ends : Ends hooks ctx m outcome) : False := by
  have offered : ∃ a, Offered hooks (kernelSched ctx) m a ∧ Spendable m ∧ m.state.status = .running := by
    cases moved with
    | @unit e _ _ running empty picked spend _ => exact ⟨.unit e, ⟨empty, picked⟩, spend, running⟩
    | @join slot later _ _ running next spend _ => exact ⟨.join slot, ⟨later, next⟩, spend, running⟩
  obtain ⟨b, isOffered, spend, running⟩ := offered
  cases ends with
  | settled settled => exact settled_not_offered settled running b isOffered
  | finished _ finishes _ _ =>
    obtain ⟨noPick, noJoin⟩ := finishes_excludes finishes
    cases moved with
    | unit _ _ picked _ _ => exact noPick _ picked
    | join _ next _ _ => exact noJoin _ _ next
  | stopped stops => exact stops.2.2 spend
  | failed fails =>
    cases fails with
    | ready _ empty rested ready =>
      cases moved with
      | unit _ _ picked _ _ => exact picked_not_rest picked rested
      | join _ next _ _ =>
        rcases next with q | ⟨_, _, ready'⟩
        · rw [q] at empty; cases empty
        · rw [ready] at ready'; cases ready'
    | unit _ empty picked' _ ran' =>
      cases moved with
      | unit _ _ picked _ ran => cases picked_unique picked picked'; rw [ran] at ran'; cases ran'
      | join _ next _ _ => exact picked_not_join empty picked' next
    | join _ next' _ fired' =>
      cases moved with
      | unit _ empty picked _ _ => exact picked_not_join empty picked next'
      | join _ next _ fired =>
        obtain ⟨same, _⟩ := joinNext_unique next next'
        subst same; rw [fired] at fired'; cases fired'
    | finish _ finishes _ _ =>
      obtain ⟨noPick, noJoin⟩ := finishes_excludes finishes
      cases moved with
      | unit _ _ picked _ _ => exact noPick _ picked
      | join _ next _ _ => exact noJoin _ _ next

/-- Where reading the rest's round fails, the kernel has no unit, join or completion to run. -/
theorem ready_excludes {hooks : Hooks} {ctx : Ctx} {m : Metered} {failure : Failure} (empty : m.round = [])
    (rested : (kernelSched ctx).rest m) (ready : Step.readyJoins hooks ((kernelSched ctx).body m) m.state = .error failure) :
    ∀ a, ¬ Offered hooks (kernelSched ctx) m a := by
  intro a
  cases a with
  | unit e => exact fun ⟨_, p⟩ => picked_not_rest p rested
  | join slot =>
    rintro ⟨later, q | ⟨_, _, ready'⟩⟩
    · rw [q] at empty; cases empty
    · rw [ready] at ready'; cases ready'
  | finish => rintro ⟨_, _, ready', _⟩; rw [ready] at ready'; cases ready'

/-- A failure that pays for its action offered that action. -/
theorem MFails.offered {hooks : Hooks} {ctx : Ctx} {m : Metered} {failure : Failure}
    (fails : MFails hooks (kernelSched ctx) m failure) :
    m.state.status = .running ∧ ((∃ a, Offered hooks (kernelSched ctx) m a ∧ Spendable m) ∨
      m.round = [] ∧ (kernelSched ctx).rest m ∧ ∃ f, Step.readyJoins hooks ((kernelSched ctx).body m) m.state = .error f) := by
  cases fails with
  | ready running empty rested ready => exact ⟨running, .inr ⟨empty, rested, _, ready⟩⟩
  | @unit e _ running empty picked spend _ => exact ⟨running, .inl ⟨.unit e, ⟨empty, picked⟩, spend⟩⟩
  | @join slot later _ running next spend _ => exact ⟨running, .inl ⟨.join slot, ⟨later, next⟩, spend⟩⟩
  | finish running finishes spend _ => exact ⟨running, .inl ⟨.finish, finishes, spend⟩⟩

/-- The kernel fails at most one way where it stands. -/
theorem mfails_unique {hooks : Hooks} {ctx : Ctx} {m : Metered} {failure failure' : Failure}
    (p : MFails hooks (kernelSched ctx) m failure) (q : MFails hooks (kernelSched ctx) m failure') : failure = failure' := by
  cases p with
  | ready _ empty rested ready =>
    cases q with
    | ready _ _ _ ready' => rw [ready] at ready'; cases ready'; rfl
    | unit _ _ picked _ _ => exact (picked_not_rest picked rested).elim
    | join _ next _ _ => exact (ready_excludes empty rested ready (.join _) ⟨_, next⟩).elim
    | finish _ finishes _ _ => exact (ready_excludes empty rested ready .finish finishes).elim
  | unit _ empty picked _ ran =>
    cases q with
    | ready _ _ rested _ => exact (picked_not_rest picked rested).elim
    | unit _ _ picked' _ ran' => cases picked_unique picked picked'; rw [ran] at ran'; cases ran'; rfl
    | join _ next _ _ => exact (picked_not_join empty picked next).elim
    | finish _ finishes _ _ => exact ((finishes_excludes finishes).1 _ picked).elim
  | join _ next _ fired =>
    cases q with
    | ready _ empty rested ready => exact (ready_excludes empty rested ready (.join _) ⟨_, next⟩).elim
    | unit _ empty picked _ _ => exact (picked_not_join empty picked next).elim
    | join _ next' _ fired' =>
      obtain ⟨same, _⟩ := joinNext_unique next next'
      subst same; rw [fired] at fired'; cases fired'; rfl
    | finish _ finishes _ _ => exact ((finishes_excludes finishes).2 _ _ next).elim
  | finish _ finishes _ ended =>
    cases q with
    | ready _ empty rested ready => exact (ready_excludes empty rested ready .finish finishes).elim
    | unit _ _ picked _ _ => exact ((finishes_excludes finishes).1 _ picked).elim
    | join _ next _ _ => exact ((finishes_excludes finishes).2 _ _ next).elim
    | finish _ _ _ ended' => rw [ended] at ended'; cases ended'; rfl

/-- Where the kernel settles it neither fails nor stops nor completes the instance. -/
theorem settled_excludes {hooks : Hooks} {ctx : Ctx} {m : Metered} (settled : Settled hooks (kernelSched ctx) m) :
    (∀ failure, ¬ MFails hooks (kernelSched ctx) m failure) ∧ ¬ Stops hooks (kernelSched ctx) m ∧
      (m.state.status = .running → ¬ Finishes hooks (kernelSched ctx) m) := by
  refine ⟨fun failure fails => ?_, fun ⟨running, ⟨a, offered⟩, _⟩ => settled_not_offered settled running a offered,
    fun running finishes => settled_not_offered settled running .finish finishes⟩
  obtain ⟨running, ⟨a, offered, _⟩ | ⟨_, _, f, ready⟩⟩ := fails.offered
  · exact settled_not_offered settled running a offered
  · rcases settled with stopped | ⟨_, _, ready', _⟩
    · exact stopped running
    · rw [ready] at ready'; cases ready'

/-- Where the meter stops the kernel, it does not fail. -/
theorem stops_not_fails {hooks : Hooks} {ctx : Ctx} {m : Metered} {failure : Failure}
    (stops : Stops hooks (kernelSched ctx) m) (fails : MFails hooks (kernelSched ctx) m failure) : False := by
  obtain ⟨_, ⟨a, offered, spend⟩ | ⟨empty, rested, f, ready⟩⟩ := fails.offered
  · exact stops.2.2 spend
  · obtain ⟨b, offeredB⟩ := stops.2.1
    exact ready_excludes empty rested ready b offeredB

/-- Two ends where a kernel run stands agree. -/
theorem ends_functional {hooks : Hooks} {ctx : Ctx} {m : Metered} {outcome outcome' : Except Failure (State × Step.RunLog)}
    (p : Ends hooks ctx m outcome) (q : Ends hooks ctx m outcome') : outcome = outcome' := by
  cases p with
  | settled settled =>
    cases q with
    | settled => rfl
    | finished running finishes _ _ => exact ((settled_excludes settled).2.2 running finishes).elim
    | failed fails => exact ((settled_excludes settled).1 _ fails).elim
    | stopped stops => exact ((settled_excludes settled).2.1 stops).elim
  | finished running finishes spend ended =>
    cases q with
    | settled settled => exact ((settled_excludes settled).2.2 running finishes).elim
    | finished _ _ _ ended' => rw [ended] at ended'; cases ended'; rfl
    | failed fails =>
      cases fails with
      | ready _ empty rested ready => exact (ready_excludes empty rested ready .finish finishes).elim
      | unit _ _ picked _ _ => exact ((finishes_excludes finishes).1 _ picked).elim
      | join _ next _ _ => exact ((finishes_excludes finishes).2 _ _ next).elim
      | finish _ _ _ ended' => rw [ended] at ended'; cases ended'
    | stopped stops => exact (stops.2.2 spend).elim
  | failed fails =>
    cases q with
    | settled settled => exact ((settled_excludes settled).1 _ fails).elim
    | finished running finishes spend ended =>
      cases fails with
      | ready _ empty rested ready => exact (ready_excludes empty rested ready .finish finishes).elim
      | unit _ _ picked _ _ => exact ((finishes_excludes finishes).1 _ picked).elim
      | join _ next _ _ => exact ((finishes_excludes finishes).2 _ _ next).elim
      | finish _ _ _ ended' => rw [ended] at ended'; cases ended'
    | failed fails' => rw [mfails_unique fails fails']
    | stopped stops => exact (stops_not_fails stops fails).elim
  | stopped stops =>
    cases q with
    | settled settled => exact ((settled_excludes settled).2.1 stops).elim
    | finished _ _ spend _ => exact (stops.2.2 spend).elim
    | failed fails => exact (stops_not_fails stops fails).elim
    | stopped => rfl

/-- **(b) completeness half.** The kernel's metered relation is functional: its pick is unique (`Laws.Step.Picked`
reads three functions in order, `JoinNext` the outstanding round or `readyJoins`), each move is a function of its
action, and its four ends exclude each other and a move. With `settle_sound` it gives the converse of (b). -/
theorem kernel_functional {hooks : Hooks} {ctx : Ctx} {m : Metered} {trace trace' : List Action}
    {outcome outcome' : Except Failure (State × Step.RunLog)} (run : MRuns hooks (kernelSched ctx) m trace outcome)
    (run' : MRuns hooks (kernelSched ctx) m trace' outcome') : outcome = outcome' := by
  obtain ⟨_, m₁, reach, ends⟩ := run.ends
  obtain ⟨tr₂, m₂, reach', ends'⟩ := run'.ends
  clear run run'
  induction reach generalizing tr₂ m₂ with
  | refl m =>
    cases reach' with
    | refl => exact ends_functional ends ends'
    | step moved _ => exact (moves_not_ends moved ends).elim
  | step moved _ ih =>
    cases reach' with
    | refl => exact (moves_not_ends moved ends').elim
    | step moved' rest' =>
      obtain ⟨_, same⟩ := moves_functional moved moved'
      subst same
      exact ih ends _ _ rest' ends'

/-- **(b) core.** `Step.settle` from a state with no round outstanding returns `outcome` exactly when the kernel's metered
run from there, with the same fuel, work and log, ends in `outcome`. No premise: it is the executable read as a relation
(`Laws.Step.settle_entry`'s cases, `Step.spend`'s two refusals). -/
theorem settle_metered (hooks : Hooks) (ctx : Ctx) (fuel work : Nat) (log : Step.RunLog) (state : State)
    (outcome : Except Failure (State × Step.RunLog)) :
    Step.settle hooks ctx fuel work log [] state = outcome ↔
      ∃ trace, MRuns hooks (kernelSched ctx)
        { draining := none, round := [], log, charges := [], fuel, work, state := { state with reporting := [] } } trace outcome := by
  constructor
  · exact settle_sound hooks ctx fuel work log [] state none [] outcome
  · rintro ⟨trace, run⟩
    obtain ⟨_, run'⟩ := settle_sound hooks ctx fuel work log [] state none [] _ rfl
    exact kernel_functional run' run

/-- The kernel's settler (`Proofs.Step.With.kernelSettler` on the spike branch): `Step.settleFrom` at the program's bounds. -/
abbrev Settler := Ctx → UnitKey → State → State → Except Failure (State × Step.RunLog)

def kernelSettler (hooks : Hooks) : Settler := fun ctx => Step.settleFrom hooks ctx (Step.closureBound ctx) (Step.closureWorkBound ctx)

/-- **(b).** Where an input's closure begins (`Laws.Step.settleFrom_settle`'s premises: the existing hook contract, no
new obligation), what the kernel's settler returns is the outcome of the kernel's metered run from `initial`. -/
theorem settler_metered {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} {inv base : Program → State → Prop}
    (contract : Laws.Step.HookContract hooks hookWrites inv) (phases : Laws.Step.ClosurePhases inv)
    (facts : Laws.Step.StateFacts) (pipeline : Laws.Step.PipelineKeeps hooks inv)
    (framing : Laws.Step.Framing hooks hookWrites base) (based : ∀ program s, inv program s → base program s)
    {ctx : Ctx} {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId} {body : State → Outcome}
    {clocked start : State} (holds : inv ctx.program clocked) (between : Laws.Step.Between clocked)
    (unqueued : clocked.queuedTokens = ∅ ∧ clocked.transitions = ∅ ∧ Laws.State.IdleTracked clocked)
    (seeded : Laws.Step.Seeded hooks ctx clocked)
    (byBody : ∀ {pick : Laws.Step.Pick} (keep : Program → State → Prop), Laws.Step.HookContract hooks hookWrites keep →
      Laws.Step.BodyPhases keep pick → keep ctx.program { clocked with issuing := .ofRoot .input, issueNext := 0 } →
      ∀ next, body { clocked with issuing := .ofRoot .input, issueNext := 0 } = .ok next → keep ctx.program next)
    (stepped : Step.microStep hooks ctx (.ofRoot .input) cause element owner body clocked = .ok start)
    (outcome : Except Failure (State × Step.RunLog)) :
    kernelSettler hooks ctx (.ofRoot .input) clocked start = outcome ↔
      ∃ trace, MRuns hooks (kernelSched ctx) (initial ctx start) trace outcome := by
  unfold kernelSettler
  rw [Laws.Step.settleFrom_settle contract phases facts pipeline framing based holds between unqueued seeded byBody stepped]
  exact settle_metered hooks ctx _ _ _ start outcome

/-- **(b) for the refusal.** The kernel refuses `closure-bound` exactly where its metered run stops, or where one of its
actions itself fails with that code: a hook is a parameter, so nothing excludes the second without a hook obligation,
which this design does not add. -/
theorem settle_bound_iff (hooks : Hooks) (ctx : Ctx) (fuel work : Nat) (log : Step.RunLog) (state : State) :
    Step.settle hooks ctx fuel work log [] state = .error (.unsupported "closure-bound") ↔
      let m₀ : Metered := { draining := none, round := [], log, charges := [], fuel, work, state := { state with reporting := [] } }
      (∃ trace m, MReaches hooks (kernelSched ctx) m₀ trace m ∧ Stops hooks (kernelSched ctx) m) ∨
        ∃ trace m, MReaches hooks (kernelSched ctx) m₀ trace m ∧ MFails hooks (kernelSched ctx) m (.unsupported "closure-bound") := by
  rw [settle_metered]
  constructor
  · rintro ⟨trace, run⟩
    cases run with
    | stopped reach stops => exact .inl ⟨_, _, reach, stops⟩
    | failed reach fails => exact .inr ⟨_, _, reach, fails⟩
  · rintro (⟨trace, m, reach, stops⟩ | ⟨trace, m, reach, fails⟩)
    · exact ⟨trace, .stopped reach stops⟩
    · exact ⟨trace, .failed reach fails⟩

/-! ## Accounting: what the prefix records -/

/-- The meter and the prefix agree: each action took one unit of fuel and the entry count it recorded, so the fuel left
is the bound less the actions run and the work left the bound less the prefix's sum. -/
theorem accounting {hooks : Hooks} {S : Sched} {m m' : Metered} {trace : List Action}
    (run : MReaches hooks S m trace m') :
    m'.charges.length = trace.length + m.charges.length ∧ m'.fuel + trace.length = m.fuel ∧
      m'.work + m'.charges.sum = m.work + m.charges.sum := by
  induction run with
  | refl m => simp
  | step moved rest ih =>
    obtain ⟨counted, fueled, worked⟩ := ih
    cases moved with
    | unit _ _ _ spend _ =>
      simp only [Spendable] at spend
      simp only [Metered.charge, List.length_cons, List.sum_cons] at counted fueled worked ⊢
      omega
    | join _ _ spend _ =>
      simp only [Spendable] at spend
      simp only [Metered.charge, List.length_cons, List.sum_cons] at counted fueled worked ⊢
      omega

/-! ## (c) Equal length -/

/-- The admission premise (decided 2026-12-17): the program admission accepts, under `orderInvariant`. -/
def Admitted (program : Program) : Prop :=
  AdmissionRegistry.admit program = none ∧ program.options.branchSchedule = .orderInvariant

/-- The closure context of `input`. -/
abbrev closureCtx (hooks : Hooks) (program : Program) (input : Input) : Ctx := Laws.Step.inputCtx hooks program none input

/-- The run log a closure starts under. -/
abbrev inputLog : Step.RunLog := Step.RunLog.record {} (.ofRoot .input)

/-- The draft's `Attempt` (spike `EqualFinal`), unchanged. -/
def Attempt (hooks : Hooks) (good : Program → State → Prop) (program : Program) (input : Input) (clocked start : State) :
    Prop :=
  (∃ payload fired element, input = .start payload ∧
    hooks.startsFired (Laws.Step.inputCtx hooks program none input) payload = .ok fired ∧
    chooseStart payload.startEvent fired = .ok element ∧
    Step.advanceClock payload.atMs
      ((State.initial payload.instanceId (Step.startVariables program payload) payload.businessKey).queueBatch
        (.ofRoot .seed)) = .ok clocked ∧
    Step.microStep hooks (Laws.Step.inputCtx hooks program none input) (.ofRoot .input) (.input .start) (some element)
      State.root (Step.beginRoot hooks (Laws.Step.inputCtx hooks program none input) element payload.trigger) clocked = .ok start) ∨
  ∃ before running transition, good program before ∧ before.status = .running ∧
    Laws.Step.RunsTransition hooks (Laws.Step.inputCtx hooks program (some before) input) transition ∧
    Step.advanceClock (Step.inputHead running).2.1 { before with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := before.nextOrder } =
      .ok clocked ∧
    Step.microStep hooks (Laws.Step.inputCtx hooks program (some before) input) (.ofRoot .input) (.input (Step.inputHead running).1)
      none State.root transition clocked = .ok start

/-- The draft's literal `SameCommit` (D1 withdrawn, kept). -/
def SameCommit (left right : State) : Prop :=
  { left with journal := [], intents := [] } = { right with journal := [], intents := [] } ∧
    left.journal.Perm right.journal ∧ left.intents.Perm right.intents

/-- The draft's strict `ClosureAgrees`, unchanged. -/
def ClosureAgrees (hooks : Hooks) (good : Program → State → Prop) : Prop :=
  ∀ (program : Program) (input : Input) (clocked start left : State) (committed : State × Step.RunLog)
    (outcome : Except Failure (State × Step.RunLog)), Admitted program → Attempt hooks good program input clocked start →
    Runs hooks (closureCtx hooks program input) inputLog start (.ok committed) →
    Runs hooks (closureCtx hooks program input) inputLog start outcome →
    Step.orderJournal program.options.branchSchedule clocked (.ok committed) = .ok left →
    ∃ other right, outcome = .ok other ∧ Step.orderJournal program.options.branchSchedule clocked (.ok other) = .ok right ∧
      SameCommit left right

/-- The actions a complete metered run ran: its trace. -/
abbrev actions (trace : List Action) : Nat := trace.length

/-- The existing hook contract, with `good` among its invariants: the premises `Laws.Step.settleFrom_settle` already
takes. `Framing` carries that no hook or phase writes `State.transitions` (`Laws.Step.Framed`), which the journal count
reads; no new obligation. -/
def Contracted (hooks : Hooks) (good : Program → State → Prop) : Prop :=
  ∃ (hookWrites : Laws.Step.PipelineWrites) (inv base : Program → State → Prop),
    Laws.Step.HookContract hooks hookWrites inv ∧ Laws.Step.ClosurePhases inv ∧ Laws.Step.StateFacts ∧
    Laws.Step.PipelineKeeps hooks inv ∧ Laws.Step.Framing hooks hookWrites base ∧ (∀ p s, inv p s → base p s) ∧
    ∀ p s, good p s → inv p s

/-- **Journal count.** A metered run that commits journals one transition per action and one for the input's unit: every
micro-step inserts its own unit key into `State.transitions`, refusing a reused one (`unit-key-reused`), no body writes
a transition, and `orderJournal` lists each once (`byRun`, then `compact`'s renaming). -/
theorem journal_count {hooks : Hooks} {good : Program → State → Prop} (contracted : Contracted hooks good)
    {program : Program} {input : Input} {clocked start left : State} {trace : List Action} {out : State × Step.RunLog}
    (attempt : Attempt hooks good program input clocked start)
    (run : MRuns hooks (anySched (closureCtx hooks program input)) (initial (closureCtx hooks program input) start) trace (.ok out))
    (committed : Step.orderJournal program.options.branchSchedule clocked (.ok out) = .ok left) :
    left.journal.length = actions trace + 1 := by
  sorry

/-- **(c) equal length.** Premise: `ClosureAgrees` (K5b's settle-agreement result, which the diamond proves; not the
diamond itself) and the journal count. Two complete metered runs from where an attempted input's closure begins that
both settle, one committing, ran as many actions. The same work does not follow and is false in general: the meter
charges each action its pre-state's entry count, which the order changes (see `WorkAgrees`). -/
theorem equal_length {hooks : Hooks} {good : Program → State → Prop} (agrees : ClosureAgrees hooks good)
    (completes : ∀ program input, CompletionStops hooks (closureCtx hooks program input))
    (contracted : Contracted hooks good) {program : Program} {input : Input} {clocked start left : State} {trace trace' : List Action}
    {out out' : State × Step.RunLog} (admitted : Admitted program) (attempt : Attempt hooks good program input clocked start)
    (run : MRuns hooks (anySched (closureCtx hooks program input)) (initial (closureCtx hooks program input) start) trace (.ok out))
    (run' : MRuns hooks (anySched (closureCtx hooks program input)) (initial (closureCtx hooks program input) start) trace' (.ok out'))
    (committed : Step.orderJournal program.options.branchSchedule clocked (.ok out) = .ok left) :
    actions trace = actions trace' := by
  have erased := (erase_runs (completes program input) run).resolve_right fun ⟨failed, _⟩ => by cases failed
  have erased' := (erase_runs (completes program input) run').resolve_right fun ⟨failed, _⟩ => by cases failed
  obtain ⟨other, right, same, committed', alike⟩ :=
    agrees program input clocked start left out (.ok out') admitted attempt erased erased' committed
  cases same
  have count := journal_count contracted attempt run committed
  have count' := journal_count contracted attempt run' committed'
  have := alike.2.1.length_eq
  omega

/-- The same-work claim, stated only to be refuted: two committing metered runs from one start charge the same sum.
False: a Parallel split into a None End branch and a User Task branch charges `e + (e - 1)` in one order and
`e + (e + 1)` in the other (`e` the split's rest's entry count), which is KD8 finding 1, the work bound's exemption. -/
def WorkAgrees (hooks : Hooks) (ctx : Ctx) (start : State) : Prop :=
  ∀ trace trace' (m m' : Metered), MReaches hooks (anySched ctx) (initial ctx start) trace m → Settled hooks (anySched ctx) m →
    MReaches hooks (anySched ctx) (initial ctx start) trace' m' → Settled hooks (anySched ctx) m' → m.charges.sum = m'.charges.sum

/-- The diamond's run bound, the premise of the uniform fuel stop: from where a closure begins, under any two meters, a
run that ends running with an action offered is shorter than every run that commits. The strong-confluence corollary of
the settle-agreement diamond at the relation's own granularity (whole signal batches, rounds), with `FailureSideAgrees`
for an offered action that would fail and meter monotonicity; not `ClosureAgrees`, whose count (`journal_count`) never
reaches a run that stopped. -/
def RunBounded (hooks : Hooks) (ctx : Ctx) (start : State) : Prop :=
  ∀ fuel work fuel' work' trace (m : Metered) trace' out,
    MReaches hooks (anySched ctx) (initialWith start fuel work) trace m → m.state.status = .running →
    (∃ a, Offered hooks (anySched ctx) m a) → MRuns hooks (anySched ctx) (initialWith start fuel' work') trace' (.ok out) →
    trace.length < trace'.length

/-- **(c') uniform fuel stop.** Under `RunBounded`, where one schedule stops on fuel, no schedule commits at the same
bounds: the fuel half of `closure-bound` is a property of the closure, not of its order. The work half stays
schedule-dependent (KD8 finding 1, `WorkAgrees`). -/
theorem fuel_stop_uniform {hooks : Hooks} {ctx : Ctx} {start : State} (bounded : RunBounded hooks ctx start)
    {trace : List Action} {m : Metered} (run : MReaches hooks (anySched ctx) (initial ctx start) trace m)
    (stops : Stops hooks (anySched ctx) m) (fuel : m.fuel = 0) :
    ∀ trace' out, ¬ MRuns hooks (anySched ctx) (initial ctx start) trace' (.ok out) := by
  intro trace' out committed
  have shorter := bounded _ _ _ _ trace m trace' out run stops.1 stops.2.1 committed
  have spent := (accounting run).2.1
  simp only [initialWith, fuel, Nat.zero_add] at spent
  cases committed with
  | settled reach _ =>
    have bound := (accounting reach).2.1
    simp only [initialWith] at bound
    omega
  | finished reach _ _ spend _ =>
    have bound := (accounting reach).2.1
    simp only [Spendable] at spend
    simp only [initialWith] at bound
    simp only [List.length_append, List.length_singleton] at shorter
    omega

/-! ## (d) The revised statements the main theorem uses -/

/-- **A capacity stop** (revised): `closure-bound`, and a metered run of the closure relation from where the closure
begins, at the program's bounds, reaches a running state where an action is offered and the meter cannot pay for it.
It replaces the draft's `¬ Complete` reached state, which neither counted joins nor the completion (R1), nor split a
round (R3), nor saw the work the prefix spent (R4). The one refusal code is kept for both bounds. -/
def CapacityStop (hooks : Hooks) (ctx : Ctx) (start : State) (outcome : Except Failure (State × Step.RunLog)) : Prop :=
  outcome = .error (.unsupported "closure-bound") ∧ ∃ trace m,
    MReaches hooks (anySched ctx) (initial ctx start) trace m ∧ Stops hooks (anySched ctx) m

/-- **The kernel's order is one schedule** (revised; the kernel's own settler only, root decision): on an admitted
program, what the kernel's settler returns where an attempted input's closure begins is a complete run's outcome or a
capacity stop. It follows from (b) `settler_metered`, (a') `kernel_moves` and (a) `erase_runs`. -/
def KernelScheduled (hooks : Hooks) (good : Program → State → Prop) : Prop :=
  ∀ program input clocked start, Admitted program → Attempt hooks good program input clocked start →
    Runs hooks (closureCtx hooks program input) inputLog start
        (kernelSettler hooks (closureCtx hooks program input) (.ofRoot .input) clocked start) ∨
      CapacityStop hooks (closureCtx hooks program input) start
        (kernelSettler hooks (closureCtx hooks program input) (.ofRoot .input) clocked start)

/-- The kernel's metered statement, which `KernelScheduled` erases: the settler's outcome is its own metered run's. -/
def KernelMetered (hooks : Hooks) (good : Program → State → Prop) : Prop :=
  ∀ program input clocked start, Admitted program → Attempt hooks good program input clocked start →
    ∃ trace, MRuns hooks (kernelSched (closureCtx hooks program input)) (initial (closureCtx hooks program input) start) trace
      (kernelSettler hooks (closureCtx hooks program input) (.ofRoot .input) clocked start)

/-- **`KernelScheduled` assembled** from the kernel's metered statement, `PicksAlong` and `CompletionStops` (both
existing open premises of the settle bridge), (a') and (a): the composition is checked here, the parts are not. -/
theorem kernelScheduled_of {hooks : Hooks} {good : Program → State → Prop} (metered : KernelMetered hooks good)
    (picks : ∀ program input clocked start, Admitted program → Attempt hooks good program input clocked start →
      PicksAlong hooks (closureCtx hooks program input) (initial (closureCtx hooks program input) start))
    (completes : ∀ program input, CompletionStops hooks (closureCtx hooks program input)) :
    KernelScheduled hooks good := by
  intro program input clocked start admitted attempt
  obtain ⟨trace, run⟩ := metered program input clocked start admitted attempt
  have fixed : ∀ log s, Step.settleCtx (closureCtx hooks program input) log s = closureCtx hooks program input :=
    fun _ _ => Laws.Step.settleCtx_orderInvariant admitted.2
  have ordered : (closureCtx hooks program input).program.options.branchSchedule = .orderInvariant := by
    rw [Laws.Step.inputCtx_program, admitted.2]
  rcases erase_runs (completes program input)
      (kernel_runs fixed ordered (picks program input clocked start admitted attempt) run) with ran | ⟨bound, stop⟩
  · exact .inl ran
  · exact .inr ⟨bound, stop⟩

end Kernel.Proofs.Concurrency.Metered
