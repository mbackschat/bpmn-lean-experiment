module

public import Kernel.Laws.Step.Inputs
public import Kernel.Laws.State
public import Kernel.Laws.Flow.Concurrent
public import Kernel.Laws.Step.Waiting
public import Kernel.Laws.Step.Commits
public import Kernel.Proofs.Concurrency.Ghost
public import Kernel.Proofs.Concurrency.Bridge

/-! # Proofs: concurrency (P6)

The statement of the proof wave's concurrency lane ([PLAN, P6](../../docs/PLAN.md#proof-wave)): under
`BranchSchedule.orderInvariant` and the order-invariance premise, the complete runs of the closure relation from where
an attempted input's closure begins, each picking any enabled unit (`fire`, `Runs`), commit results equal up to a
bijection of issued identities, with journal and intents compared at the canonical-result observation boundary, and if
one commits none fails: `Step.settle`'s fixed order, one such run (`SettleRuns`), is immaterial. A Conditional
contest is not covered: the input's ranking decides it by design. Stated over a hooks parameter; the lane closes when
`Kernel.Proofs.Step` proves it of `Registry.hooks`.

Model premises: the profile option `branchSchedule = .orderInvariant`, and `Laws.Flow.Apart`, the order-invariance
condition admission enforces with `flow.concurrentWrite`, `flow.concurrentInterference` and
`multiInstance.concurrentInstances` (#81): two units of work one closure may hold together (`Laws.Flow.Concurrent`)
neither race on a name, by the read and write account of `Kernel.IL.Footprint` with a Conditional subscription's
opening and end reading its condition's names (`Laws.Flow.Lifetime`), nor act on each other's work, by
removing a region that holds it, resuming a subscription it opens or compensating a record it leaves. The units are
those of the mechanisms that queue more than one work item, one case each: a split's emission (BPMN 2.0.2 §13.3.1,
Table 13.1), a parallel body's instances (§13.3.7), a Signal throw's firings beside its continuation (§10.5.1: a Signal
reaches every catcher), a non-interrupting catch beside its thrower, which goes on (§10.5.1), the Conditional firings
one write offers (`Feature.Subscriptions.offerWrites`), the handlers one Compensation throw begins (§13.5.5), the
children a Scope's entry begins without a start Event (§13.3.4), the Conditional items one arming finds true beside the
entry's begun work (§13.4.4), and the continuations of the joins one round fires (Tables 13.1 and 13.3); an
Error no catcher takes ends every unit (Table 10.88). `Laws.Flow.Concurrent`'s cases are exactly the cases of P6's
provenance lemma, that two items queued together at a reachable closure state lie in distinct units of one case
(`Paired.paired_enabled`, over the ghost of `Proofs.Concurrency.Ghost`), and they must match the mechanisms
`Admission.Flow.Concurrency.concurrentLevel` counts as making a level concurrent. That admission enforces `Apart` stays scenario evidence (`scenarios/open-rows/split-branch-order`,
`scenarios/open-rows/branch-fan-out-order`), since a law may not name the admission evaluator. The ghost pairing and the idle gate
are `Proofs.Concurrency.Paired` and `Proofs.Concurrency.Idle`. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Concurrency

open Kernel

/-- The global breadth minimum when it is a group root: the kernel's interruption of a draining batch (B8). -/
def rootFirst (s : State) : List Step.Enabled :=
  match Step.firstBreadth s.queuedSignals with
  | some (u, sig) => if Laws.Step.groupRoot u then [.signal u sig (Step.batchOf u)] else []
  | none => []

/-- A unit of the closure relation, what a closure runs next under any pick (probe P18's `KUnit`, with its later layer's
apart): a queued signal or token by its key, a scope occurrence's idle check by its identifier, the round of every join
ready at rest, which is a function of the state and so names nothing, and the instance's completion. -/
inductive ClosureUnit where
  | signal (key : UnitKey)
  | token (key : UnitKey)
  | idle (scope : ScopeOccurrenceId)
  | round
  | finish

/-- The signal batch a run drains after running `unit`: a signal's batch (`Step.batchOf`), none after a group root
(`Laws.Step.groupRoot`), after which the kernel runs the global breadth minimum, not the root's batch (B8, M15), and none
after any other unit. -/
def ClosureUnit.draining : ClosureUnit → Option UnitKey
  | .signal key => if Laws.Step.groupRoot key then none else some (Step.batchOf key)
  | _ => none

/-- Whether the unit `enabled` of `Step.enabledUnits` is `unit`. -/
def ClosureUnit.names : ClosureUnit → Step.Enabled → Bool
  | .signal key, .signal other _ _ => key == other
  | .token key, .token other _ => key == other
  | .idle id, .idle scope => id == scope.id
  | _, _ => false

/-- Fire the joins `slots` of a round one after the other, each in its turn as a unit of its own (`Step.fireJoin`), with
the unit keys that ran. A round ends where the instance stops running, as `Step.settle` ends there. -/
def fireRound (hooks : Hooks) (ctx : Ctx) : List SlotKey → State → Except Failure (List UnitKey × State)
  | [], state => .ok ([], state)
  | slot :: slots, state =>
    if !state.status.isRunning then .ok ([], state)
    else do
      let (key, after) ← Step.fireJoin hooks ctx slot state
      let (keys, last) ← fireRound hooks ctx slots { after with reporting := [] }
      return (key :: keys, last)

/-- What `unit` runs on `state`, with the unit keys of its micro-steps in run order, or `none` when `unit` is not enabled
there, the run draining the signal batch `draining`. Layer 0 is `Step.enabledUnits` (K3): signal batches before every
token and idle check, a batch whole in breadth order, then every queued token and every idle check (`Step.idleChecks`),
each run as `Step.settle` runs it (`Step.runEnabled`); and the group root that is the global breadth minimum
(`rootFirst`), which the kernel's order runs while another batch drains (B8). Once none is enabled, the joins ready there fire as one round
(`Step.readyJoins`, `fireRound`), a failing offer failing the round; once none is ready, the instance completes when its
root is idle (`Step.settle`'s last branch). `orderInvariant` admits any pick of layer 0 (KD3), so the relation picks any
enabled unit where `Step.settle` picks one, and the round is enabled alone, so nothing picks among its joins (DC16).

The state a micro-step leaves reports nothing (`State.reporting`), since `Step.settle` empties the reach reports as it
enters again after every unit but the instance's completion, which it returns as the micro-step left it. So the relation's
states are `settle`'s own, field by field, which `SettleRuns` needs. -/
def fire (hooks : Hooks) (ctx : Ctx) (draining : Option UnitKey) (unit : ClosureUnit) (state : State) :
    Option (Except Failure (List UnitKey × State)) :=
  let enabled := Step.enabledUnits state draining (Step.idleChecks state) ++ rootFirst state
  match unit with
  | .round =>
    if enabled.isEmpty then
      match Step.readyJoins hooks ctx state with
      | .error failure => some (.error failure)
      | .ok [] => none
      | .ok (slot :: slots) => some (fireRound hooks ctx (slot :: slots) state)
    else none
  | .finish =>
    if enabled.isEmpty && state.idle State.root then
      match Step.readyJoins hooks ctx state with
      | .ok [] => some ((Step.microStep hooks ctx (.ofRoot (.idle [])) (.idle State.root) none State.root
          (fun state => .ok (Step.endInstance ctx.positionLe .completed none state)) state).map ([.ofRoot (.idle [])], ·))
      | _ => none
    else none
  | _ => (enabled.find? unit.names).map fun found =>
      (Step.runEnabled hooks ctx found state).map fun (key, after) => ([key], { after with reporting := [] })

/-- A run log once the units `keys` ran, in that order. -/
def recorded (log : Step.RunLog) (keys : List UnitKey) : Step.RunLog := keys.foldl .record log

/-- `after` under the run log `log'`, draining `draining'`, is reached from `state` under `log`, draining `draining`,
by committed units of the closure relation, any enabled unit at each, the log recording each micro-step as it runs. -/
inductive Reaches (hooks : Hooks) (ctx : Ctx) :
    Option UnitKey → Step.RunLog → State → Option UnitKey → Step.RunLog → State → Prop where
  | refl (draining : Option UnitKey) (log : Step.RunLog) (state : State) : Reaches hooks ctx draining log state draining log state
  | step {draining draining' : Option UnitKey} {log log' : Step.RunLog} {unit : ClosureUnit} {keys : List UnitKey}
      {state middle after : State} :
      state.status = .running → fire hooks ctx draining unit state = some (.ok (keys, middle)) →
      Reaches hooks ctx unit.draining (recorded log keys) middle draining' log' after →
      Reaches hooks ctx draining log state draining' log' after

/-- No unit of the closure relation runs on `state`: the instance stopped running, or no unit is enabled. Read with no
batch draining, since a batch that is draining holds a queued signal, which is enabled whichever batch drains. -/
def Complete (hooks : Hooks) (ctx : Ctx) (state : State) : Prop :=
  state.status ≠ .running ∨ ∀ unit, fire hooks ctx none unit state = none

/-- A complete run of the closure relation from `state` under `log` with its outcome in `Step.settle`'s form: it reaches
a complete state (`ok`), or a unit enabled where it stopped fails (`error`). It starts draining no batch, since the
input's own micro-step is no queued signal, and from `state` with its reach reports emptied, as `Step.settle` empties
them on entry. Probe P18's `Runs` over this relation. -/
inductive Runs (hooks : Hooks) (ctx : Ctx) : Step.RunLog → State → Except Failure (State × Step.RunLog) → Prop where
  | done {draining : Option UnitKey} {log log' : Step.RunLog} {state after : State} :
      Reaches hooks ctx none log { state with reporting := [] } draining log' after → Complete hooks ctx after →
      Runs hooks ctx log state (.ok (after, log'))
  | fail {draining : Option UnitKey} {log log' : Step.RunLog} {state before : State} {unit : ClosureUnit}
      {failure : Failure} :
      Reaches hooks ctx none log { state with reporting := [] } draining log' before → before.status = .running →
      fire hooks ctx draining unit before = some (.error failure) → Runs hooks ctx log state (.error failure)

/-- A bijection of scope keys fixing every key `state` issued (`Laws.State.ScopeIssued`), so only the scope occurrences
entered from `state` on are renamed. -/
structure ScopesRenamed (state : State) (rename : ScopeOccurrenceId → ScopeOccurrenceId) : Prop where
  injective : ∀ first second, rename first = rename second → first = second
  surjective : ∀ target, ∃ source, rename source = target
  fixed : ∀ x, Laws.State.ScopeIssued state x → rename x = x

/-- A bijection of activations: it keeps an occurrence key's instance, element and role, and fixes every activation
`state` had already counted, so only those numbered from `state` on are renamed. -/
structure Activations (state : State) (rename : OccurrenceKey → OccurrenceKey) : Prop where
  injective : ∀ first second, rename first = rename second → first = second
  surjective : ∀ target, ∃ source, rename source = target
  keeps : ∀ key, (rename key).processInstanceId = key.processInstanceId ∧ (rename key).element = key.element ∧
    (rename key).role = key.role
  fixed : ∀ key n, key.activation = .committed n → (∃ count ∈ state.counts,
    count.processInstance = key.processInstanceId ∧ count.element = key.element ∧ count.role = key.role ∧
    n ≤ count.count) → rename key = key

/-- The open items of a state at the observation boundary: the public key of the occurrence each waits for, and its
kind. -/
def openKeys (state : State) : List (OccurrenceKey × OpenKind) :=
  (itemList state.openItems).filterMap fun item => (state.occurrence? item.id.occurrence).map fun occurrence => (state.keyOf occurrence, item.kind)

/-- Equal at the canonical-result observation boundary up to `ids` and `keys`: status and failure, the variable sets
by renamed scope occurrence, each set equal (keyed by name), the journal's start and end facts and the open waits by
renamed key, and the intents, each as a multiset. -/
structure Alike (ids : ScopeOccurrenceId → ScopeOccurrenceId) (keys : OccurrenceKey → OccurrenceKey) (left right : State) : Prop where
  status : left.status = right.status
  failure : left.failure = right.failure
  variables : ∃ matched : List (ScopeOccurrenceId × Variables), matched.Perm right.variables.toList ∧
    matched.length = left.variables.size ∧
    ∀ pair ∈ left.variables.toList.zip matched, pair.2.1 = ids pair.1.1 ∧ pair.1.2 = pair.2.2
  started : ((left.journal.flatMap (·.started)).map fun fact => keys fact.occurrence).Perm
    ((right.journal.flatMap (·.started)).map (·.occurrence))
  ended : ((left.journal.flatMap (·.ended)).map fun fact => (keys fact.1, fact.2)).Perm (right.journal.flatMap (·.ended))
  waits : ((openKeys left).map fun entry => (keys entry.1, entry.2)).Perm (openKeys right)
  intents : (left.intents.map fun intent => (intent.address, intent.variables, intent.businessKey)).Perm
    (right.intents.map fun intent => (intent.address, intent.variables, intent.businessKey))

/-- A committed state of a run of `program`: what a committed start leaves, or what a committed input leaves on a
committed state of a run. -/
inductive Committed (hooks : Hooks) (program : Program) : State → Prop where
  | start {input : Input} {after : State} : Step.step hooks program none input = .ok after → Committed hooks program after
  | step {before after : State} {input : Input} : Committed hooks program before →
      Step.step hooks program (some before) input = .ok after → Committed hooks program after

/-- `start` is where the closure of `input` begins when `input` commits, the state its transition micro-step leaves,
which `Step.step` then settles. For a start, the begin of the start Event `chooseStart` picks among those its trigger
fired, on the fresh instance whose clock it advanced (`Laws.Step.StartRan`). For an input on `before`, a committed
state of a run, `Step.onRunning`'s transition (`Laws.Step.step_ok`) on `before` emptied of its per-input record and its
clock advanced (`Laws.Step.onRunning_ok`). -/
def Opens (hooks : Hooks) (program : Program) (input : Input) (start : State) : Prop :=
  (∃ payload after fired element initial, input = .start payload ∧ Step.step hooks program none input = .ok after ∧
    hooks.startsFired (Laws.Step.inputCtx hooks program none input) payload = .ok fired ∧
    chooseStart payload.startEvent fired = .ok element ∧
    Step.advanceClock payload.atMs
      ((State.initial payload.instanceId (Step.startVariables program payload) payload.businessKey).queueBatch
        (.ofRoot .seed)) = .ok initial ∧
    Step.microStep hooks (Laws.Step.inputCtx hooks program none input) (.ofRoot .input) (.input .start) (some element)
      State.root (Step.beginRoot hooks (Laws.Step.inputCtx hooks program none input) element payload.trigger) initial = .ok start) ∨
  ∃ before after running transition clocked, Committed hooks program before ∧
    Step.step hooks program (some before) input = .ok after ∧
    Laws.Step.RunsTransition hooks (Laws.Step.inputCtx hooks program (some before) input) transition ∧
    Step.onRunning hooks (Laws.Step.inputCtx hooks program (some before) input) running (some before) transition = .ok after ∧
    Step.advanceClock (Step.inputHead running).2.1 { before with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := before.nextOrder } =
      .ok clocked ∧
    Step.microStep hooks (Laws.Step.inputCtx hooks program (some before) input) (.ofRoot .input) (.input (Step.inputHead running).1)
      none State.root transition clocked = .ok start

/-- `start` is where the closure of `input` begins once `input` is attempted, whether or not it then commits: `Opens`
without its two commit equalities (`Step.step … = .ok after`, `Step.onRunning … = .ok after`), with the running status
`Step.onRunning` checks before it runs the transition. A law stated over `Opens` presupposes that the input commits in
the schedule `Step.settle` takes, so it is vacuous for an input that fails there and silent on the failure's class
(probe P01, 2026-11-20). -/
def OpensAttempt (hooks : Hooks) (program : Program) (input : Input) (start : State) : Prop :=
  (∃ payload fired element initial, input = .start payload ∧
    hooks.startsFired (Laws.Step.inputCtx hooks program none input) payload = .ok fired ∧
    chooseStart payload.startEvent fired = .ok element ∧
    Step.advanceClock payload.atMs
      ((State.initial payload.instanceId (Step.startVariables program payload) payload.businessKey).queueBatch
        (.ofRoot .seed)) = .ok initial ∧
    Step.microStep hooks (Laws.Step.inputCtx hooks program none input) (.ofRoot .input) (.input .start) (some element)
      State.root (Step.beginRoot hooks (Laws.Step.inputCtx hooks program none input) element payload.trigger) initial = .ok start) ∨
  ∃ before running transition clocked, Committed hooks program before ∧ before.status = .running ∧
    Laws.Step.RunsTransition hooks (Laws.Step.inputCtx hooks program (some before) input) transition ∧
    Step.advanceClock (Step.inputHead running).2.1 { before with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := before.nextOrder } =
      .ok clocked ∧
    Step.microStep hooks (Laws.Step.inputCtx hooks program (some before) input) (.ofRoot .input) (.input (Step.inputHead running).1)
      none State.root transition clocked = .ok start

/-- Every input `Opens` speaks of is attempted: drop its commit equalities, and read the running status off
`Step.onRunning`'s success. -/
theorem opensAttempt_of_opens {hooks : Hooks} {program : Program} {input : Input} {start : State}
    (opens : Opens hooks program input start) : OpensAttempt hooks program input start := by
  rcases opens with ⟨payload, _, rest⟩ | ⟨before, _, running, rest⟩
  · obtain ⟨fired, element, initial, facts⟩ := rest
    obtain ⟨starts, _, started⟩ := facts
    exact .inl ⟨payload, fired, element, initial, starts, started⟩
  · obtain ⟨transition, clocked, committed, facts⟩ := rest
    obtain ⟨_, runs, ran, moved⟩ := facts
    obtain ⟨state, _, _, ok⟩ := Laws.Step.onRunning_ok ran
    obtain ⟨_, same, status, _⟩ := ok
    cases same
    exact .inr ⟨before, running, transition, clocked, committed, status, runs, moved⟩

/-- P6's commit side: under `orderInvariant` and the order-invariance premise, any two complete runs of the closure
relation (`Runs`) from where an attempted input's closure begins that both commit, commit results alike up to a
bijection of the identities and activations issued from that state on.

The runs start at a state a run reaches, not at any `Laws.State.WellFormed` state (P0's form), which is false:
`WellFormed` admits queues no run produces, and two flow tokens queued in the root of a sequential
`Start → User Task → Terminate End` process settle in one order beginning the User Task again before the End and in the
other ending the instance first, with no renaming relating the two journals (P6 design, witness W1). The order-invariance
argument rests on the queue having come from a run, so the start is reachable (root decision D1, 2026-11-15): the state
an attempted input's transition micro-step leaves on a committed state of a run, or the start's begin (`OpensAttempt`),
under the run log that records the input's micro-step, and the closure context `Step.step` gives that input, which
under `orderInvariant` reads no before-state (`Laws.Step.inputCtx_orderInvariant`), so `none` names it here. Schedules
are runs of the closure relation (probe P18), so no bijection of unit keys renames one schedule's queues into another's;
the results are compared once committed (`Step.orderJournal`). -/
def CommitsAgree (admitted : Program → Prop) (hooks : Hooks) : Prop :=
  ∀ (program : Program) (input : Input) (start left right : State)
    (outcome outcome' : Except Failure (State × Step.RunLog)), admitted program →
    program.options.branchSchedule = .orderInvariant → Laws.Flow.Apart program → OpensAttempt hooks program input start →
    Runs hooks (Laws.Step.inputCtx hooks program none input) (Step.RunLog.record {} (.ofRoot .input)) start outcome →
    Runs hooks (Laws.Step.inputCtx hooks program none input) (Step.RunLog.record {} (.ofRoot .input)) start outcome' →
    Step.orderJournal program.options.branchSchedule start outcome = .ok left → Step.orderJournal program.options.branchSchedule start outcome' = .ok right →
    ∃ ids keys, ScopesRenamed start ids ∧ Activations start keys ∧ Alike ids keys left right

/-- P6's failure side, commit-or-refuse agreement (KD8's settle-agreement, T42): under `orderInvariant` and the
order-invariance premise, if one complete run of the closure of an attempted input commits, every complete run from
there commits. Probe P18's `failure_side_L0` is its shape through the real `Step.settle`.

It compares no failure's class or code: with two independently failing units in one closure, the run reports whichever
ran first, so the code may differ between schedules (P13 `both_fail_order`), and so may the class (P18
`fail_class_differs`: on the kernel, a Parallel split whose branches fail with `rolledBack` and `semanticFailure`).
Whether they must agree is the owner's open item P13 F4; the root recommends that they need not, a refused command
reporting one enabled failing unit's class and code, outside the order-invariant observation (BPMN orders no concurrent
failures). Runs carry no bound, so `Step.settle`'s own refusal by its bounds is outside this statement: by `SettleRuns`
a `settle` that fails where another schedule commits fails by its fuel or its work bound, and the work bound charges
each micro-step the size of the whole state, so one schedule can exceed it where another commits (KD8 finding 1, an
owner decision since K3 measured a closure's issued identities linear in its micro-steps, flat or growing). Not yet true of the kernel either: `Step.deferred` reads `State.crossed`, so whether a
unit fails can depend on which boundary the schedule crossed first (probes P01 and P13). Under `orderInvariant`
admission refuses every crossed mark (DC8 and root decision OD-1, `Admission.Work.deferredContinuation`), so on an
admitted program `deferred` is the identity (`Laws.AdmissionRegistry.unmarked_of_admit`, `Laws.Step.deferred_unmarked`),
which K5b's proof takes from admission (T53). -/
def FailureSideAgrees (admitted : Program → Prop) (hooks : Hooks) : Prop :=
  ∀ (program : Program) (input : Input) (start : State) (committed : State × Step.RunLog)
    (outcome : Except Failure (State × Step.RunLog)), admitted program →
    program.options.branchSchedule = .orderInvariant → Laws.Flow.Apart program → OpensAttempt hooks program input start →
    Runs hooks (Laws.Step.inputCtx hooks program none input) (Step.RunLog.record {} (.ofRoot .input)) start (.ok committed) →
    Runs hooks (Laws.Step.inputCtx hooks program none input) (Step.RunLog.record {} (.ofRoot .input)) start outcome →
    ∃ other, outcome = .ok other

/-- The bridge from `Step.settle` to the closure relation (probe P18's `settle_runs` and `settle_fails`): under
`orderInvariant`, what `settle` commits from where an attempted input's closure begins is a complete run's outcome, and
a failure it reports other than its bounds' `closure-bound` is a unit's failure on a run. So the runs `SchedulesAgree`
compares include `settle`'s own; its case to cover is a group-keyed signal (`Step.firstBreadth`) queued while another
batch still holds signals. `Proofs.Concurrency.settle_runs` proves the first half where the relation admits `settle`'s
picks (`Picks`). Statement only: open (#163). -/
def SettleRuns (hooks : Hooks) : Prop :=
  ∀ (program : Program) (input : Input) (start : State) (fuel work : Nat),
    program.options.branchSchedule = .orderInvariant → OpensAttempt hooks program input start →
    (∀ committed, Step.settle hooks (Laws.Step.inputCtx hooks program none input) fuel work
        (Step.RunLog.record {} (.ofRoot .input)) [] start = .ok committed →
      Runs hooks (Laws.Step.inputCtx hooks program none input) (Step.RunLog.record {} (.ofRoot .input)) start (.ok committed)) ∧
    ∀ failure, Step.settle hooks (Laws.Step.inputCtx hooks program none input) fuel work
        (Step.RunLog.record {} (.ofRoot .input)) [] start = .error failure → failure ≠ .unsupported "closure-bound" →
      Runs hooks (Laws.Step.inputCtx hooks program none input) (Step.RunLog.record {} (.ofRoot .input)) start (.error failure)

/-- P6: under `orderInvariant` and the order-invariance premise, the schedules of the closure of every attempted input
agree: those that commit commit results alike (`CommitsAgree`), and if one commits every one commits
(`FailureSideAgrees`). With `SettleRuns`, `Step.settle`'s fixed order is immaterial. Statement only: open (#163).

Both halves speak of the programs `admitted` holds of, which the registry instance takes as the admitted ones: only those run. Without it the
statement is not shown false. It is not provable this way, since the proof reads facts only admission gives, that the IL nests and that the
roots an account removes are whole (`Equal.Lawful`), which `Laws.Flow.Apart` does not say. -/
def SchedulesAgree (admitted : Program → Prop) (hooks : Hooks) : Prop := CommitsAgree admitted hooks ∧ FailureSideAgrees admitted hooks

/-- PC-HUM-04 (`DTB-COMMUTE-01`): a token to a None End beside a token entering an embedded Sub-Process commute under
`orderInvariant` (BPMN 2.0.2 §10.5.3, §13.5.6). Running either token first from a state that queues both, which a run
of the closure of a committed input reaches, extends to a complete run, so the former theorem is this lane under
`Laws.Flow.Apart` between `Step.settle`'s run and any other, with no premise about the pair's elements. -/
theorem endBesideEntry {hooks : Hooks} {admitted : Program → Prop} (agree : SchedulesAgree admitted hooks) (bridge : SettleRuns hooks)
    (program : Program) (admits : admitted program) (input : Input) (start state left right : State) (log : Step.RunLog)
    (committed : State × Step.RunLog) (outcome : Except Failure (State × Step.RunLog)) (fuel work : Nat)
    (toEnd toEntry : FlowId) (scope : ScopeOccurrenceId) (endSource entrySource : Option FlowSource) (split : UnitKey)
    (_pair : ∃ draining, Reaches hooks (Laws.Step.inputCtx hooks program none input) none (Step.RunLog.record {} (.ofRoot .input))
        { start with reporting := [] } draining log state ∧
      state.queuedTokens[split.tokenUnit 0]? = some (.flow toEnd scope endSource) ∧
      state.queuedTokens[split.tokenUnit 1]? = some (.flow toEntry scope entrySource))
    (invariant : program.options.branchSchedule = .orderInvariant) (separate : Laws.Flow.Apart program)
    (opens : Opens hooks program input start)
    (settled : Step.settle hooks (Laws.Step.inputCtx hooks program none input) fuel work
      (Step.RunLog.record {} (.ofRoot .input)) [] start = .ok committed)
    (other : Runs hooks (Laws.Step.inputCtx hooks program none input) (Step.RunLog.record {} (.ofRoot .input)) start outcome)
    (journalled : Step.orderJournal program.options.branchSchedule start (.ok committed) = .ok left)
    (journalled' : Step.orderJournal program.options.branchSchedule start outcome = .ok right) :
    ∃ ids keys, ScopesRenamed start ids ∧ Activations start keys ∧ Alike ids keys left right :=
  agree.1 program input start left right (.ok committed) outcome admits invariant separate (opensAttempt_of_opens opens)
    ((bridge program input start fuel work invariant (opensAttempt_of_opens opens)).1 committed settled) other journalled
    journalled'

/-! ## DC18: a waiting Task holds its item across the closure relation

DC18's clause (`Laws.Step.WaitingHolds`) as the closure-level premise L1's `complete_downstream` reads, at every state
the closure relation reaches from where an attempted input's closure begins, whichever enabled unit runs at each step
(`holds_reachable`), with (C) one queued completion per waiting Task (`Laws.Step.OneCompletion`) beside it. Its facts:

- (D), no withdrawal while a waiting Task's completion is queued (`NoWithdrawal`), is proved (`noWithdrawal`): it holds
  by schedule, since only a `write` of the completion's batch runs while the completion waits in its provenance shape
  (`Laws.Step.pending_runEnabled`), and not per withdrawal site, where it is false (T84).
- (E), every unit that queues a waiting Task's completion leaves the Task holding its item and the completion in that
  shape, is the premise `Establishing`, at the closure's start (the input's own micro-step) and at each unit run after
  it. A `write` unit establishes it vacuously (`Laws.Step.writeUnit_establishes`).

The hooks enter only through `Laws.Step.WaitingHooks`, the obligations of the hooks a `write` unit runs.

**What K5b discharges** for the registered hooks and `Laws.Work.Waits`: `WaitingHooks Registry.hooks` per field
(`writeOutputs` from `Data.writeOutputs`, `cancelled` from `Listeners.cancelledEnds`, `written` from `Subscriptions.offerWrites`), and
`Establishing` on the closures L1 reads: at the start, the input hooks `Hooks.completeUserTask` and
`Hooks.effectResult`, which queue a waiting Task's completion behind its writes on the empty queue a committed state
holds (`Laws.State.Committed.unsignalled`), while `Hooks.updateUserTask` queues nothing, only rekinding the task's item; after it, the units that queue one, `Hooks.raise` for an effect's business
Error (its host's completion first in its batch, no group-keyed signal behind it, the host no Multi-Instance key, which
`Laws.Step.waiting_unkeyed` gives under `Laws.Step.BodiedInv`, kept by every phase from `HookContract hooks
Laws.Step.BodiedInv`), and that every other unit queues none and begins no occurrence a queued completion names. It reads
no hook body.
-/

section Waiting

open Kernel.Laws.Step

/-- **(E)**, closure-level: the clause holds at `start`, the state after the input's own micro-step, and every unit run
at a reachable state establishes it for the waiting completions it does not carry (`Laws.Step.Establishes`). A round, the
one unit of several micro-steps, runs where no completion is queued, so which of them names it is immaterial. -/
def Establishing (waits : Work → Bool) (hooks : Hooks) (ctx : Ctx) (log : Step.RunLog) (start : State) : Prop :=
  Pending waits ctx.program start none ∧
  ∀ draining log' state, Reaches hooks ctx none log start draining log' state →
    ∀ unit keys after, fire hooks ctx draining unit state = some (.ok (keys, after)) →
      ∀ key ∈ keys, Establishes waits ctx.program state key unit.draining after

/-- **(D)**, closure-level: every unit run at a reachable state keeps the item of every waiting Task whose completion
is queued at another key. -/
def NoWithdrawal (waits : Work → Bool) (hooks : Hooks) (ctx : Ctx) (log : Step.RunLog) (start : State) : Prop :=
  ∀ draining log' state, Reaches hooks ctx none log start draining log' state →
    ∀ unit keys after, fire hooks ctx draining unit state = some (.ok (keys, after)) →
      ∀ k o, CompletionAt state k o → k ∉ keys → WaitingTask waits ctx.program state o → HoldsItem state o →
        HoldsItem after o

/-- The closure relation extended by one unit at its end. -/
theorem reaches_snoc {hooks : Hooks} {ctx : Ctx} {d d' : Option UnitKey} {log log' : Step.RunLog}
    {start state after : State} (reach : Reaches hooks ctx d log start d' log' state) (running : state.status = .running)
    {unit : ClosureUnit} {keys : List UnitKey} (fired : fire hooks ctx d' unit state = some (.ok (keys, after))) :
    Reaches hooks ctx d log start unit.draining (recorded log' keys) after := by
  induction reach with
  | refl => exact .step running fired (.refl _ _ _)
  | step r f _ ih => exact .step r f (ih running fired)

/-- An enabled unit of the closure relation that commits ran as `Step.runEnabled` runs it, its reach reports then
emptied. -/
theorem fire_enabled {hooks : Hooks} {ctx : Ctx} {enabled : List Step.Enabled} {unit : ClosureUnit} {s after : State}
    {keys : List UnitKey}
    (fired : (enabled.find? unit.names).map (fun found => (Step.runEnabled hooks ctx found s).map fun (key, after) =>
      ([key], { after with reporting := [] })) = some (.ok (keys, after))) :
    ∃ e ∈ enabled, unit.names e = true ∧ ∃ key left, keys = [key] ∧ Step.runEnabled hooks ctx e s = .ok (key, left) ∧
      after = { left with reporting := [] } := by
  obtain ⟨e, found, ran⟩ := Option.map_eq_some_iff.mp fired
  refine ⟨e, List.mem_of_find?_eq_some found, List.find?_some found, ?_⟩
  cases made : Step.runEnabled hooks ctx e s with
  | error => rw [made] at ran; cases ran
  | ok pair => rw [made] at ran; cases ran; exact ⟨pair.1, pair.2, by simp⟩

/-- **What each firing of a round keeps, the round keeps**: the one induction over a round. -/
theorem fireRound_keeps {hooks : Hooks} {ctx : Ctx} {P : State → Prop}
    (kept : ∀ slot s key left, P s → s.status = .running → Step.fireJoin hooks ctx slot s = .ok (key, left) →
      P { left with reporting := [] }) :
    ∀ {slots : List SlotKey} {s after : State} {keys : List UnitKey}, P s →
      fireRound hooks ctx slots s = .ok (keys, after) → P after
  | [], _, _, _, holds, ran => by cases ran; exact holds
  | slot :: slots, s, after, keys, holds, ran => by
    unfold fireRound at ran
    split at ran
    · cases ran; exact holds
    · rename_i running
      obtain ⟨⟨_, _⟩, fired, ran⟩ := Laws.Step.bind_ok ran
      obtain ⟨⟨_, _⟩, later, ran⟩ := Laws.Step.bind_ok ran
      cases ran
      exact fireRound_keeps kept (kept _ _ _ _ holds (by simpa using running) fired) later

/-- A round that ran no micro-step left its state. -/
theorem fireRound_nil {hooks : Hooks} {ctx : Ctx} {slots : List SlotKey} {s after : State}
    (ran : fireRound hooks ctx slots s = .ok ([], after)) : after = s := by
  cases slots with
  | nil => cases ran; rfl
  | cons slot slots =>
    unfold fireRound at ran
    split at ran
    · cases ran; rfl
    · obtain ⟨⟨_, _⟩, _, ran⟩ := Laws.Step.bind_ok ran
      obtain ⟨⟨_, _⟩, _, ran⟩ := Laws.Step.bind_ok ran
      cases ran

/-- A group root `rootFirst` offers is the queued global breadth minimum. -/
theorem mem_rootFirst {s : State} {e : Step.Enabled} (member : e ∈ rootFirst s) :
    ∃ u sig, e = .signal u sig (Step.batchOf u) ∧
      (Step.firstBreadth s.queuedSignals = some (u, sig) ∧ Laws.Step.groupRoot u = true) := by
  unfold rootFirst at member
  split at member
  · rename_i u sig first
    split at member
    · rename_i g
      exact ⟨u, sig, List.mem_singleton.mp member, first, g⟩
    · cases member
  · cases member

/-- What the relation offers is queued, as `Laws.Step.mem_enabledUnits` reads `Step.enabledUnits`'s offers. -/
theorem mem_offered {s : State} {d : Option UnitKey} {idle : List ScopeOccurrence} {e : Step.Enabled}
    (member : e ∈ Step.enabledUnits s d idle ++ rootFirst s) :
    match e with
    | .signal unit next _ => s.queuedSignals[unit]? = some next
    | .token unit token => s.queuedTokens[unit]? = some token ∧ Step.firstBreadth s.queuedSignals = none
    | .idle scope => scope ∈ idle := by
  rcases List.mem_append.mp member with inUnits | inRoot
  · have listed := Laws.Step.mem_enabledUnits inUnits
    cases e <;> exact listed
  · obtain ⟨u, sig, same, picked⟩ := mem_rootFirst inRoot
    subst same
    exact Laws.Step.firstBreadth_mem picked.1

/-- `rootFirst` offers a root only where a signal is queued, so `enabledUnits` offers one too. -/
theorem offered_isEmpty (s : State) (d : Option UnitKey) (idle : List ScopeOccurrence) :
    (Step.enabledUnits s d idle ++ rootFirst s).isEmpty = (Step.enabledUnits s d idle).isEmpty := by
  cases r : rootFirst s with
  | nil => simp
  | cons e rest =>
    obtain ⟨u, sig, -, picked⟩ := mem_rootFirst (r ▸ List.mem_cons_self : e ∈ rootFirst s)
    obtain ⟨-, nonempty, -⟩ := Laws.Step.enabled_heads (d := d) (idle := idle) (Laws.Step.firstBreadth_mem picked.1)
    cases h : Step.enabledUnits s d idle with
    | nil => exact absurd h nonempty
    | cons _ _ => simp

/-- What a unit of the closure relation runs: an enabled unit by `Step.runEnabled`, its reach reports then emptied, or,
once none is enabled, the round of the joins ready there or the instance's completion. -/
theorem fire_cases {hooks : Hooks} {ctx : Ctx} {d : Option UnitKey} {unit : ClosureUnit} {s after : State}
    {keys : List UnitKey} (fired : fire hooks ctx d unit s = some (.ok (keys, after))) :
    (∃ e ∈ Step.enabledUnits s d (Step.idleChecks s) ++ rootFirst s, unit.names e = true ∧
      ∃ key left, keys = [key] ∧ Step.runEnabled hooks ctx e s = .ok (key, left) ∧ after = { left with reporting := [] }) ∨
    ((Step.enabledUnits s d (Step.idleChecks s)).isEmpty = true ∧
      ((∃ slots, Step.readyJoins hooks ctx s = .ok slots ∧ fireRound hooks ctx slots s = .ok (keys, after)) ∨
        keys = [.ofRoot (.idle [])] ∧ Step.microStep hooks ctx (.ofRoot (.idle [])) (.idle State.root) none State.root
          (fun state => .ok (Step.endInstance ctx.positionLe .completed none state)) s = .ok after)) := by
  cases unit with
  | round =>
    dsimp only [fire] at fired
    split at fired
    · rename_i empty
      rw [offered_isEmpty] at empty
      split at fired
      · cases fired
      · cases fired
      · rename_i ready
        exact .inr ⟨empty, .inl ⟨_, ready, Option.some.inj fired⟩⟩
    · cases fired
  | finish =>
    dsimp only [fire] at fired
    split at fired
    · rename_i ready
      split at fired
      · cases made : Step.microStep hooks ctx (.ofRoot (.idle [])) (.idle State.root) none State.root
            (fun state => .ok (Step.endInstance ctx.positionLe .completed none state)) s with
        | error => rw [made] at fired; cases fired
        | ok =>
          rw [made] at fired
          cases fired
          have empty := (Bool.and_eq_true _ _ ▸ ready).1
          rw [offered_isEmpty] at empty
          exact .inr ⟨empty, .inr (by simp)⟩
      · cases fired
    · cases fired
  | signal | token | idle => exact .inl (fire_enabled fired)

/-- **What every micro-step of the closure relation keeps, a committed unit keeps**: an enabled unit's queued signal or
token, or idle check (`Laws.Step.mem_enabledUnits`), and, once none is enabled, each firing of a round and the instance's
completion are micro-steps under `free` (`Laws.Step.FireStep`), each but the completion with its reach reports then
emptied. -/
theorem fire_keeps {hooks : Hooks} {ctx : Ctx} {P : State → Prop}
    (kept : ∀ key s left, P s → Laws.Step.FireStep .free hooks ctx key s left → P left)
    (cleared : ∀ s, P s → P { s with reporting := [] }) {d : Option UnitKey} {unit : ClosureUnit} {s after : State}
    {keys : List UnitKey} (holds : P s) (fired : fire hooks ctx d unit s = some (.ok (keys, after))) : P after := by
  rcases fire_cases fired with ⟨e, member, _, ⟨key, left, _, ran, rfl⟩⟩ | ⟨_, ⟨_, _, ran⟩ | ⟨_, stepped⟩⟩
  · refine cleared _ (kept key s left holds ?_)
    have listed := mem_offered member
    cases e with
    | signal =>
      obtain ⟨same, stepped⟩ := Laws.Step.runEnabled_signal ran
      subst same
      exact .signal listed stepped
    | token =>
      obtain ⟨same, moved⟩ := Laws.Step.runEnabled_token ran
      subst same
      exact .token (fun _ => listed.2) listed.1 moved
    | idle scope =>
      obtain ⟨keyed, stepped⟩ := Laws.Step.runEnabled_idle ran
      simp only [Laws.Step.idleChecks_eq] at listed
      exact .idle (List.mem_filter.mp listed).1 keyed stepped
  · refine fireRound_keeps (fun slot s key left holds _ fired => ?_) holds ran
    exact cleared _ (kept key s left holds (Laws.Step.fireStep_join fired))
  · exact kept _ s after holds (.finish stepped)

section Carries

variable {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} {inv base : Program → State → Prop}

/-- **A committed unit of the closure relation keeps `inv`** between micro-steps, whichever enabled unit it runs, from
phases that hold under `free` (`Laws.Step.fireStep_carries`), among them that emptying the reach reports keeps it
(`Laws.Step.ClosurePhases.unreport`). -/
theorem fire_carries (contract : Laws.Step.HookContract hooks hookWrites inv) (phases : Laws.Step.ClosurePhases inv)
    (facts : Laws.Step.StateFacts) (pipeline : Laws.Step.PipelineKeeps hooks inv) (framing : Laws.Step.Framing hooks hookWrites base)
    (based : ∀ program s, inv program s → base program s) {ctx : Ctx} {d : Option UnitKey} {unit : ClosureUnit}
    {keys : List UnitKey} {state after : State} (holds : inv ctx.program state) (between : Laws.Step.Between state)
    (fired : fire hooks ctx d unit state = some (.ok (keys, after))) : inv ctx.program after ∧ Laws.Step.Between after :=
  fire_keeps (P := fun s => inv ctx.program s ∧ Laws.Step.Between s)
    (fun _ _ _ held stepped => Laws.Step.fireStep_carries contract phases facts pipeline framing based held.1 held.2 stepped)
    (fun _ held => ⟨phases.unreport _ _ held.1, held.2.untabled, held.2.seed, held.2.seeded⟩) ⟨holds, between⟩ fired

/-- **Every state the closure relation reaches keeps `inv`**, whichever enabled unit runs at each step. -/
theorem reaches_carries (contract : Laws.Step.HookContract hooks hookWrites inv) (phases : Laws.Step.ClosurePhases inv)
    (facts : Laws.Step.StateFacts) (pipeline : Laws.Step.PipelineKeeps hooks inv) (framing : Laws.Step.Framing hooks hookWrites base)
    (based : ∀ program s, inv program s → base program s) {ctx : Ctx} {d d' : Option UnitKey} {log log' : Step.RunLog}
    {state after : State} (reach : Reaches hooks ctx d log state d' log' after) (holds : inv ctx.program state)
    (between : Laws.Step.Between state) : inv ctx.program after ∧ Laws.Step.Between after := by
  induction reach with
  | refl => exact ⟨holds, between⟩
  | step _ fired _ ih =>
    have next := fire_carries contract phases facts pipeline framing based holds between fired
    exact ih next.1 next.2

end Carries

/-- **One unit of the closure relation carries the clause** (DC18 (D) at a step): from a quiet state whose waiting
completions are pending, a unit that establishes (E) leaves a quiet state whose waiting completions are pending while
its batch drains, and every waiting Task whose completion it leaves queued at another key keeps its item. -/
theorem fire_pending {waits : Work → Bool} {hooks : Hooks} (obligations : WaitingHooks hooks) {ctx : Ctx}
    {d : Option UnitKey} {unit : ClosureUnit} {s after : State} {keys : List UnitKey}
    (pending : Pending waits ctx.program s d) (quiet : Quiet s)
    (fired : fire hooks ctx d unit s = some (.ok (keys, after)))
    (establishes : ∀ key ∈ keys, Establishes waits ctx.program s key unit.draining after) :
    (Pending waits ctx.program after unit.draining ∧ Quiet after) ∧
      ∀ k o, CompletionAt s k o → WaitingTask waits ctx.program s o → k ∉ keys → HoldsItem after o := by
  have none_ : (Step.enabledUnits s d (Step.idleChecks s)).isEmpty = true → ∀ k o, ¬ CompletionAt s k o :=
    fun empty k _ ⟨_, _, _, found⟩ => by rw [unsignalled_of_empty empty k] at found; cases found
  rcases fire_cases fired with ⟨e, enabled, named, committed⟩ | ⟨empty, ⟨slots, ready, ran⟩ | ⟨ended, stepped⟩⟩
  · obtain ⟨key, left, one, ranTo⟩ := committed
    obtain ⟨ran, emptied⟩ := ranTo
    subst one
    have ran : Step.runEnabled hooks ctx e s = .ok (key, { after with reporting := left.reporting }) := by
      rw [ran, emptied]
    have establishes := establishes key (.head _)
    have carried : ∀ k o, CompletionAt s k o → WaitingTask waits ctx.program s o → k ≠ key →
        unit.draining = some (Step.batchOf k) ∧ CompletionAt after k o ∧ HoldsItem after o ∧
          Shape after (some (Step.batchOf k)) k ∧ Before after k := by
      intro k o queued waiting other
      rcases List.mem_append.mp enabled with listed | root
      · obtain ⟨⟨⟨signal, named'⟩, sameBatch, ungrouped⟩, kept⟩ :=
          pending_runEnabled obligations pending quiet listed ran queued waiting other
        subst e
        refine ⟨?_, kept⟩
        cases unit with
        | signal key0 =>
          simp only [ClosureUnit.names, beq_iff_eq] at named
          subst named
          simp [ClosureUnit.draining, ungrouped, sameBatch]
        | token => simp [ClosureUnit.names] at named
        | idle => simp [ClosureUnit.names] at named
        | round => simp [ClosureUnit.names] at named
        | finish => simp [ClosureUnit.names] at named
      · -- a group root runs only as the global minimum, which `Before` puts after every waiting completion
        exfalso
        obtain ⟨u, sig, picks, ⟨first, isRoot⟩⟩ := mem_rootFirst root
        subst picks
        obtain ⟨same, -⟩ := Laws.Step.runEnabled_signal ran
        subst same
        obtain ⟨-, -, before⟩ := pending k o queued waiting
        obtain ⟨_, _, _, found⟩ := queued
        obtain ⟨-, -, ungrouped, -⟩ := before _ sig (Laws.Step.firstBreadth_mem first) (Ne.symm other)
          (Laws.Step.firstBreadth_least first found other)
        rw [isRoot] at ungrouped
        cases ungrouped
    refine ⟨⟨fun k o queued waiting => ?_, (runEnabled_quiet obligations ran :)⟩,
      fun k o queued waiting other => (carried k o queued waiting (by simpa using other)).2.2.1⟩
    by_cases before : CompletionAt s k o ∧ WaitingTask waits ctx.program s o ∧ k ≠ key
    · obtain ⟨draining, _, kept⟩ := carried k o before.1 before.2.1 before.2.2
      exact ⟨kept.1, draining ▸ kept.2.1, kept.2.2⟩
    · exact establishes k o queued waiting before
  · have quietAfter : Quiet after := fireRound_keeps (P := Quiet) (fun _ _ _ _ _ _ fired => by
      cases Laws.Step.fireJoin_ok fired with
      | intro _ _ stepped => exact (microStep_quiet obligations stepped :)) quiet ran
    refine ⟨⟨fun k o queued waiting => ?_, quietAfter⟩, fun k o queued => absurd queued (none_ empty k o)⟩
    cases keys with
    | nil =>
      -- No micro-step ran, so the state is the one before, which queues no completion.
      exact absurd (fireRound_nil ran ▸ queued) (none_ empty k o)
    | cons key rest => exact establishes key (.head _) k o queued waiting fun held => none_ empty k o held.1
  · subst ended
    exact ⟨⟨fun k o queued waiting => establishes _ (.head _) k o queued waiting fun held => none_ empty k o held.1,
      (microStep_quiet obligations stepped :)⟩, fun k o queued => absurd queued (none_ empty k o)⟩

/-- **The clause's carrier**: at every state the closure relation reaches from `start`, every waiting Task whose
completion is queued holds its item, the completion in `Shape` while the batch drains, and the state is quiet. -/
theorem pending_reachable {waits : Work → Bool} {hooks : Hooks} (obligations : WaitingHooks hooks) {ctx : Ctx}
    {log : Step.RunLog} {start : State} (establishing : Establishing waits hooks ctx log start) (quiet : Quiet start)
    {draining : Option UnitKey} {log' : Step.RunLog} {state : State}
    (reach : Reaches hooks ctx none log start draining log' state) :
    Pending waits ctx.program state draining ∧ Quiet state := by
  -- Carry the pair along the run, each prefix of it a run from `start`.
  suffices carry : ∀ (d₀ : Option UnitKey) (l₀ : Step.RunLog) (s₀ : State) (d : Option UnitKey) (l : Step.RunLog)
      (s : State), Reaches hooks ctx d₀ l₀ s₀ d l s → Reaches hooks ctx none log start d₀ l₀ s₀ →
      Pending waits ctx.program s₀ d₀ ∧ Quiet s₀ → Pending waits ctx.program s d ∧ Quiet s from
    carry _ _ _ _ _ _ reach (.refl _ _ _) ⟨establishing.1, quiet⟩
  intro d₀ l₀ s₀ d l s r
  induction r with
  | refl => intro _ held; exact held
  | step running fired _ ih =>
    intro pre held
    exact ih (reaches_snoc pre running fired)
      (fire_pending obligations held.1 held.2 fired (establishing.2 _ _ _ pre _ _ _ fired)).1

/-- **DC18's clause and (C) at every reachable state of a closure** (the reader of L1's `complete_downstream`): from
the hooks' obligations (`WaitingHooks`), (E) (`Establishing`) and a quiet start (`opensAttempt_quiet`), every waiting Task
whose completion is queued holds its item, and has one queued completion. -/
theorem holds_reachable {waits : Work → Bool} {hooks : Hooks} (obligations : WaitingHooks hooks) {ctx : Ctx}
    {log : Step.RunLog} {start : State} (establishing : Establishing waits hooks ctx log start) (quiet : Quiet start)
    {draining : Option UnitKey} {log' : Step.RunLog} {state : State}
    (reach : Reaches hooks ctx none log start draining log' state) :
    WaitingHolds waits ctx.program state ∧ OneCompletion waits ctx.program state :=
  have pending := (pending_reachable obligations establishing quiet reach).1
  ⟨fun k o queued waiting => (pending k o queued waiting).1, pending_one pending⟩

/-- **(D) holds on every closure that establishes (E)**: proved, by schedule, over every enabled unit. -/
theorem noWithdrawal {waits : Work → Bool} {hooks : Hooks} (obligations : WaitingHooks hooks) {ctx : Ctx}
    {log : Step.RunLog} {start : State} (establishing : Establishing waits hooks ctx log start) (quiet : Quiet start) :
    NoWithdrawal waits hooks ctx log start := by
  intro draining log' state reach unit keys after fired k o queued other waiting _
  obtain ⟨pending, quietState⟩ := pending_reachable obligations establishing quiet reach
  exact (fire_pending obligations pending quietState fired (establishing.2 _ _ _ reach _ _ _ fired)).2 k o queued
    waiting other

/-- Where an attempted input's closure begins is quiet: it is a micro-step's result. -/
theorem opensAttempt_quiet {hooks : Hooks} (obligations : WaitingHooks hooks) {program : Program} {input : Input}
    {start : State} (opens : OpensAttempt hooks program input start) : Quiet start := by
  rcases opens with ⟨_, _, _, rest⟩ | ⟨_, _, _, rest⟩
  · obtain ⟨_, _, _, rest⟩ := rest
    obtain ⟨_, _, stepped⟩ := rest
    exact microStep_quiet obligations stepped
  · obtain ⟨_, _, _, rest⟩ := rest
    obtain ⟨_, _, stepped⟩ := rest
    exact microStep_quiet obligations stepped

end Waiting

end Kernel.Proofs.Concurrency
