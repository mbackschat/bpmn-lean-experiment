module

public import Kernel.Proofs.Concurrency
public import Kernel.Laws.Step.Settled

/-! # Proofs: the metered closure relation (P6)

The closure relation (`Proofs.Concurrency.Reaches`, `Runs`) with the capacity `Step.settle` spends: a metered state carries
the fuel and work left, the signal batch it drains, the outstanding suffix of a join round, the run log and what each
action was charged. An action is an ordinary enabled unit (`Step.Enabled`), one firing of a join round, or the root
completion; capacity is checked only once an action is offered, as `Step.spend` checks it. A schedule (`Sched`) fixes
which ordinary units are offered and the context bodies read: `anySched` offers any unit the relation enables, `kernelSched`
follows `Step.settle`'s own order. Design and rejected forms:
[metered capacity decision](../../../docs/kernel/k5b/METERED-CAPACITY-DECISION.md). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Metered

open Kernel Kernel.Proofs.Concurrency

/-! ## The metered relation -/

/-- A metered state: the closure relation's state, draining batch and run log, plus the outstanding join-round suffix, the remaining meter, and the actual execution prefix, newest first: the `State.entryCount` of the state each action
ran from, which is what `Step.spend` charged. The meter counts actions, never the run log, which also holds the
input's own unit. -/
structure Metered where
  draining : Option UnitKey
  round : List SlotKey
  log : Step.RunLog
  charges : List Nat
  fuel : Nat
  work : Nat
  state : State

/-- What a closure runs next: an ordinary unit `Step.enabledUnits` offers (a signal, a token, an idle check), one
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

/-- A schedule of the metered relation: the context each body reads, the ordinary units it offers, the signal batch that
drains once such a unit ran (`drains`), and whether none is left (`rest`), after which the round's joins and then the completion come. Joins and the completion are not a schedule's
choice: a round fires in `readyJoins` order (DC16), so `Sched` does not name them. -/
structure Sched where
  body : Metered → Ctx
  picks : Metered → Step.Enabled → Prop
  drains : Step.Enabled → Option UnitKey := fun enabled => (unitOf enabled).draining
  rest : Metered → Prop

/-- Any unit `Step.enabledUnits` offers while the drained batch drains, bodies reading `ctx` (under `orderInvariant`,
`Step.settleCtx` is `ctx`). The joins of a round fire in `Step.readyJoins`' order, so a `Schedule.choose` run that draws
another order of them (`Step.drawnRound`) is no run of it. -/
def anySched (ctx : Ctx) : Sched where
  body := fun _ => ctx
  picks := fun m e => e ∈ Step.enabledUnits m.state m.draining (Step.idleChecks m.state)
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
      Moves hooks S m (.unit e) (m.charge key (S.drains e) [] { after with reporting := [] })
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

end Kernel.Proofs.Concurrency.Metered
