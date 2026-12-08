module

public import Kernel.Laws.Step.Inputs
public import Kernel.Laws.Data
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
entry's begun work (§13.4.4), and the continuations of Inclusive joins a quiescent closure offers again (Table 13.3); an
Error no catcher takes ends every unit (Table 10.88). `Laws.Flow.Concurrent`'s cases are exactly the cases of P6's
provenance lemma, that two items queued together at a reachable closure state lie in distinct units of one case
(`Paired.paired_enabled`, over the ghost of `Proofs.Concurrency.Ghost`), and they must match the mechanisms
`Admission.Flow.Concurrency.concurrentLevel` counts as making a level concurrent. That admission enforces `Apart` stays scenario evidence (`scenarios/open-rows/split-branch-order`,
`scenarios/open-rows/branch-fan-out-order`), since a law may not name the admission evaluator. `Laws.Data` is this
module's path to `Laws.State`, whose importers are all feature `Laws` modules. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Concurrency

open Kernel

/-- A unit of the closure relation, what one micro-step of a closure runs under any pick (probe P18's `KUnit`, with its
later layer's picks apart): a queued signal or token by its key, a scope occurrence's idle check by its identifier, the
offer of a parked arrival by its index in the parked list, and the instance's completion. -/
inductive ClosureUnit where
  | signal (key : UnitKey)
  | token (key : UnitKey)
  | idle (scope : ScopeOccurrenceId)
  | offer (index : Nat)
  | finish

/-- The signal batch a run drains after running `unit`: a signal's batch (`Step.batchOf`), none after any other unit. -/
def ClosureUnit.draining : ClosureUnit → Option UnitKey
  | .signal key => some (Step.batchOf key)
  | _ => none

/-- Whether the unit `enabled` of `Step.enabledUnits` is `unit`. -/
def ClosureUnit.names : ClosureUnit → Step.Enabled → Bool
  | .signal key, .signal other _ _ => key == other
  | .token key, .token other _ => key == other
  | .idle id, .idle scope => id == scope.id
  | _, _ => false

/-- The micro-step `unit` runs on `state` with the unit key it runs under, or `none` when `unit` is not enabled there,
the run draining the signal batch `draining`. Layer 0 is `Step.enabledUnits` (K3): signal batches before every token
and idle check, a batch whole in breadth order, then every queued token and every idle check (`Step.idleChecks`), each
run as `Step.settle` runs it (`Step.runEnabled`). Once none is enabled, every parked arrival whose offer fires is
offered again, a failing offer failing as its unit; once no offer fires, the instance completes when its root is idle
(`Step.settle`'s last branch). `orderInvariant` admits any of these picks (KD3), so the relation picks any enabled
unit where `Step.settle` picks one. -/
def fire (hooks : Hooks) (ctx : Ctx) (draining : Option UnitKey) (unit : ClosureUnit) (state : State) :
    Option (Except Failure (UnitKey × State)) :=
  let enabled := Step.enabledUnits state draining (Step.idleChecks ctx state)
  match unit with
  | .offer index =>
    if enabled.isEmpty then
      state.slots.parked[index]?.bind fun waiting =>
        match Step.offerParked hooks ctx state waiting state.slots.parked with
        | .error failure => some (.error failure)
        | .ok none => none
        | .ok (some (gateway, scope, occurrence, offered)) =>
          match UnitKey.offerUnit? occurrence (Step.offerRound state occurrence) with
          | none => some (.error (.semanticFailure .invariant "offer-unit-unkeyed"))
          | some key =>
            some ((Step.microStep hooks ctx key (.idle scope) (some gateway) scope (fun _ => .ok offered) state).map (key, ·))
    else none
  | .finish =>
    if enabled.isEmpty && state.idle State.root then
      match Step.reoffer? hooks ctx state with
      | .ok none => some ((Step.microStep hooks ctx (.ofRoot (.idle [])) (.idle State.root) none State.root
          (fun state => .ok (Step.endInstance ctx.positionLe .completed none state)) state).map (.ofRoot (.idle []), ·))
      | _ => none
    else none
  | _ => (enabled.find? unit.names).map (Step.runEnabled hooks ctx · state)

/-- `after` under the run log `log'`, draining `draining'`, is reached from `state` under `log`, draining `draining`,
by committed micro-steps of the closure relation, any enabled unit at each, the log recording each unit as it runs. -/
inductive Reaches (hooks : Hooks) (ctx : Ctx) :
    Option UnitKey → Step.RunLog → State → Option UnitKey → Step.RunLog → State → Prop where
  | refl (draining : Option UnitKey) (log : Step.RunLog) (state : State) : Reaches hooks ctx draining log state draining log state
  | step {draining draining' : Option UnitKey} {log log' : Step.RunLog} {unit : ClosureUnit} {key : UnitKey}
      {state middle after : State} :
      state.status = .running → fire hooks ctx draining unit state = some (.ok (key, middle)) →
      Reaches hooks ctx unit.draining (log.record key) middle draining' log' after →
      Reaches hooks ctx draining log state draining' log' after

/-- No unit of the closure relation runs on `state`: the instance stopped running, or no unit is enabled. Read with no
batch draining, since a batch that is draining holds a queued signal, which is enabled whichever batch drains. -/
def Complete (hooks : Hooks) (ctx : Ctx) (state : State) : Prop :=
  state.status ≠ .running ∨ ∀ unit, fire hooks ctx none unit state = none

/-- A complete run of the closure relation from `state` under `log` with its outcome in `Step.settle`'s form: it reaches
a complete state (`ok`), or a unit enabled where it stopped fails (`error`). It starts draining no batch, since the
input's own micro-step is no queued signal. Probe P18's `Runs` over this relation. -/
inductive Runs (hooks : Hooks) (ctx : Ctx) : Step.RunLog → State → Except Failure (State × Step.RunLog) → Prop where
  | done {draining : Option UnitKey} {log log' : Step.RunLog} {state after : State} :
      Reaches hooks ctx none log state draining log' after → Complete hooks ctx after →
      Runs hooks ctx log state (.ok (after, log'))
  | fail {draining : Option UnitKey} {log log' : Step.RunLog} {state before : State} {unit : ClosureUnit}
      {failure : Failure} :
      Reaches hooks ctx none log state draining log' before → before.status = .running →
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
    hooks.startsFired (Laws.Step.inputCtx hooks program input) payload = .ok fired ∧
    chooseStart payload.startEvent fired = .ok element ∧
    Step.advanceClock payload.atMs
      (((State.initial payload.instanceId (Step.startVariables program payload) payload.businessKey).signal (.armScope State.root)).queueBatch
        (.ofRoot .seed)) = .ok initial ∧
    Step.microStep hooks (Laws.Step.inputCtx hooks program input) (.ofRoot .input) (.input .start) (some element)
      State.root (Step.begin hooks (Laws.Step.inputCtx hooks program input)
        { element, scope := State.root, trigger := payload.trigger }) initial = .ok start) ∨
  ∃ before after running transition clocked, Committed hooks program before ∧
    Step.step hooks program (some before) input = .ok after ∧
    Laws.Step.RunsTransition hooks (Laws.Step.inputCtx hooks program input) transition ∧
    Step.onRunning hooks (Laws.Step.inputCtx hooks program input) running (some before) transition = .ok after ∧
    Step.advanceClock (Step.inputHead running).2.1 { before with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := before.nextCompletion } =
      .ok clocked ∧
    Step.microStep hooks (Laws.Step.inputCtx hooks program input) (.ofRoot .input) (.input (Step.inputHead running).1)
      none State.root transition clocked = .ok start

/-- `start` is where the closure of `input` begins once `input` is attempted, whether or not it then commits: `Opens`
without its two commit equalities (`Step.step … = .ok after`, `Step.onRunning … = .ok after`), with the running status
`Step.onRunning` checks before it runs the transition. A law stated over `Opens` presupposes that the input commits in
the schedule `Step.settle` takes, so it is vacuous for an input that fails there and silent on the failure's class
(probe P01, 2026-11-20). -/
def OpensAttempt (hooks : Hooks) (program : Program) (input : Input) (start : State) : Prop :=
  (∃ payload fired element initial, input = .start payload ∧
    hooks.startsFired (Laws.Step.inputCtx hooks program input) payload = .ok fired ∧
    chooseStart payload.startEvent fired = .ok element ∧
    Step.advanceClock payload.atMs
      (((State.initial payload.instanceId (Step.startVariables program payload) payload.businessKey).signal (.armScope State.root)).queueBatch
        (.ofRoot .seed)) = .ok initial ∧
    Step.microStep hooks (Laws.Step.inputCtx hooks program input) (.ofRoot .input) (.input .start) (some element)
      State.root (Step.begin hooks (Laws.Step.inputCtx hooks program input)
        { element, scope := State.root, trigger := payload.trigger }) initial = .ok start) ∨
  ∃ before running transition clocked, Committed hooks program before ∧ before.status = .running ∧
    Laws.Step.RunsTransition hooks (Laws.Step.inputCtx hooks program input) transition ∧
    Step.advanceClock (Step.inputHead running).2.1 { before with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := before.nextCompletion } =
      .ok clocked ∧
    Step.microStep hooks (Laws.Step.inputCtx hooks program input) (.ofRoot .input) (.input (Step.inputHead running).1)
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
under the run log that records the input's micro-step, and the closure context `Step.step` gives that input. Schedules
are runs of the closure relation (probe P18), so no bijection of unit keys renames one schedule's queues into another's;
the results are compared once committed (`Step.orderJournal`). -/
def CommitsAgree (hooks : Hooks) : Prop :=
  ∀ (program : Program) (input : Input) (start left right : State) (outcome outcome' : Except Failure (State × Step.RunLog)),
    program.options.branchSchedule = .orderInvariant → Laws.Flow.Apart program → OpensAttempt hooks program input start →
    Runs hooks (Laws.Step.inputCtx hooks program input) (Step.RunLog.record {} (.ofRoot .input)) start outcome →
    Runs hooks (Laws.Step.inputCtx hooks program input) (Step.RunLog.record {} (.ofRoot .input)) start outcome' →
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
unit fails can depend on which boundary the schedule crossed first (probes P01 and P13; DC8, until J retires it). -/
def FailureSideAgrees (hooks : Hooks) : Prop :=
  ∀ (program : Program) (input : Input) (start : State) (committed : State × Step.RunLog)
    (outcome : Except Failure (State × Step.RunLog)),
    program.options.branchSchedule = .orderInvariant → Laws.Flow.Apart program → OpensAttempt hooks program input start →
    Runs hooks (Laws.Step.inputCtx hooks program input) (Step.RunLog.record {} (.ofRoot .input)) start (.ok committed) →
    Runs hooks (Laws.Step.inputCtx hooks program input) (Step.RunLog.record {} (.ofRoot .input)) start outcome →
    ∃ other, outcome = .ok other

/-- The bridge from `Step.settle` to the closure relation (probe P18's `settle_runs` and `settle_fails`): under
`orderInvariant`, what `settle` commits from where an attempted input's closure begins is a complete run's outcome, and
a failure it reports other than its bounds' `closure-bound` is a unit's failure on a run. So the runs `SchedulesAgree`
compares include `settle`'s own; its case to cover is a group-keyed signal (`Step.firstBreadth`) queued while another
batch still holds signals. Statement only: open (#163). -/
def SettleRuns (hooks : Hooks) : Prop :=
  ∀ (program : Program) (input : Input) (start : State) (fuel work : Nat),
    program.options.branchSchedule = .orderInvariant → OpensAttempt hooks program input start →
    (∀ committed, Step.settle hooks (Laws.Step.inputCtx hooks program input) fuel work
        (Step.RunLog.record {} (.ofRoot .input)) start = .ok committed →
      Runs hooks (Laws.Step.inputCtx hooks program input) (Step.RunLog.record {} (.ofRoot .input)) start (.ok committed)) ∧
    ∀ failure, Step.settle hooks (Laws.Step.inputCtx hooks program input) fuel work
        (Step.RunLog.record {} (.ofRoot .input)) start = .error failure → failure ≠ .unsupported "closure-bound" →
      Runs hooks (Laws.Step.inputCtx hooks program input) (Step.RunLog.record {} (.ofRoot .input)) start (.error failure)

/-- P6: under `orderInvariant` and the order-invariance premise, the schedules of the closure of every attempted input
agree: those that commit commit results alike (`CommitsAgree`), and if one commits every one commits
(`FailureSideAgrees`). With `SettleRuns`, `Step.settle`'s fixed order is immaterial. Statement only: open (#163). -/
def SchedulesAgree (hooks : Hooks) : Prop := CommitsAgree hooks ∧ FailureSideAgrees hooks

/-- PC-HUM-04 (`DTB-COMMUTE-01`): a token to a None End beside a token entering an embedded Sub-Process commute under
`orderInvariant` (BPMN 2.0.2 §10.5.3, §13.5.6). Running either token first from a state that queues both, which a run
of the closure of a committed input reaches, extends to a complete run, so the former theorem is this lane under
`Laws.Flow.Apart` between `Step.settle`'s run and any other, with no premise about the pair's elements. -/
theorem endBesideEntry {hooks : Hooks} (agree : SchedulesAgree hooks) (bridge : SettleRuns hooks)
    (program : Program) (input : Input) (start state left right : State) (log : Step.RunLog)
    (committed : State × Step.RunLog) (outcome : Except Failure (State × Step.RunLog)) (fuel work : Nat)
    (toEnd toEntry : FlowId) (scope : ScopeOccurrenceId) (split : UnitKey)
    (_pair : ∃ draining, Reaches hooks (Laws.Step.inputCtx hooks program input) none (Step.RunLog.record {} (.ofRoot .input))
        start draining log state ∧
      state.queuedTokens[split.tokenUnit 0]? = some (.flow toEnd scope) ∧
      state.queuedTokens[split.tokenUnit 1]? = some (.flow toEntry scope))
    (invariant : program.options.branchSchedule = .orderInvariant) (separate : Laws.Flow.Apart program)
    (opens : Opens hooks program input start)
    (settled : Step.settle hooks (Laws.Step.inputCtx hooks program input) fuel work
      (Step.RunLog.record {} (.ofRoot .input)) start = .ok committed)
    (other : Runs hooks (Laws.Step.inputCtx hooks program input) (Step.RunLog.record {} (.ofRoot .input)) start outcome)
    (journalled : Step.orderJournal program.options.branchSchedule start (.ok committed) = .ok left)
    (journalled' : Step.orderJournal program.options.branchSchedule start outcome = .ok right) :
    ∃ ids keys, ScopesRenamed start ids ∧ Activations start keys ∧ Alike ids keys left right :=
  agree.1 program input start left right (.ok committed) outcome invariant separate (opensAttempt_of_opens opens)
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
(`writeOutputs` from `Data.writeOutputs`, `cancelled` by the default, `written` from `Subscriptions.offerWrites`), and
`Establishing` on the closures L1 reads: at the start, the input hooks `Hooks.completeUserTask` and
`Hooks.effectResult`, which queue a waiting Task's completion behind its writes on the empty queue a committed state
holds (`Laws.State.Committed.unsignalled`); after it, the units that queue one, `Hooks.raise` for an effect's business
Error (its host's completion first in its batch, no group-keyed signal behind it, the host no Multi-Instance key, which
`Laws.Step.waiting_unkeyed` gives under `Laws.Step.BodiedInv`, kept by every phase from `HookContract hooks
Laws.Step.BodiedInv`), and that every other unit queues none and begins no occurrence a queued completion names. It reads
no hook body.
-/

section Waiting

open Kernel.Laws.Step

/-- **(E)**, closure-level: the clause holds at `start`, the state after the input's own micro-step, and every unit run
at a reachable state establishes it for the waiting completions it does not carry (`Laws.Step.Establishes`). -/
def Establishing (waits : Work → Bool) (hooks : Hooks) (ctx : Ctx) (log : Step.RunLog) (start : State) : Prop :=
  Pending waits ctx.program start none ∧
  ∀ draining log' state, Reaches hooks ctx none log start draining log' state →
    ∀ unit key after, fire hooks ctx draining unit state = some (.ok (key, after)) →
      Establishes waits ctx.program state key unit.draining after

/-- **(D)**, closure-level: every unit run at a reachable state keeps the item of every waiting Task whose completion
is queued at another key. -/
def NoWithdrawal (waits : Work → Bool) (hooks : Hooks) (ctx : Ctx) (log : Step.RunLog) (start : State) : Prop :=
  ∀ draining log' state, Reaches hooks ctx none log start draining log' state →
    ∀ unit key after, fire hooks ctx draining unit state = some (.ok (key, after)) →
      ∀ k o, CompletionAt state k o → k ≠ key → WaitingTask waits ctx.program state o → HoldsItem state o →
        HoldsItem after o

/-- The closure relation extended by one unit at its end. -/
theorem reaches_snoc {hooks : Hooks} {ctx : Ctx} {d d' : Option UnitKey} {log log' : Step.RunLog}
    {start state after : State} (reach : Reaches hooks ctx d log start d' log' state) (running : state.status = .running)
    {unit : ClosureUnit} {key : UnitKey} (fired : fire hooks ctx d' unit state = some (.ok (key, after))) :
    Reaches hooks ctx d log start unit.draining (log'.record key) after := by
  induction reach with
  | refl => exact .step running fired (.refl _ _ _)
  | step r f _ ih => exact .step r f (ih running fired)

/-- A run paired with its unit's key committed as that run. -/
theorem map_key_ok {x : Except Failure State} {key key' : UnitKey} {after : State}
    (ran : x.map (key, ·) = .ok (key', after)) : key' = key ∧ x = .ok after := by
  cases x with
  | error => cases ran
  | ok v =>
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at ran
    exact ⟨ran.1.symm, by rw [ran.2]⟩

/-- What a unit of the closure relation runs: an enabled unit by `Step.runEnabled`, or, once none is enabled, a
micro-step (a parked join's offer, the instance's completion). -/
theorem fire_cases {hooks : Hooks} {ctx : Ctx} {d : Option UnitKey} {unit : ClosureUnit} {s after : State}
    {key : UnitKey} (fired : fire hooks ctx d unit s = some (.ok (key, after))) :
    (∃ e ∈ Step.enabledUnits s d (Step.idleChecks ctx s), unit.names e = true ∧
      Step.runEnabled hooks ctx e s = .ok (key, after)) ∨
    ((Step.enabledUnits s d (Step.idleChecks ctx s)).isEmpty = true ∧
      ∃ cause element owner body, Step.microStep hooks ctx key cause element owner body s = .ok after) := by
  cases unit with
  | offer index =>
    dsimp only [fire] at fired
    split at fired
    · rename_i empty
      obtain ⟨waiting, _, offered⟩ := Option.bind_eq_some_iff.mp fired
      split at offered
      · cases offered
      · cases offered
      · split at offered
        · cases offered
        · obtain ⟨same, stepped⟩ := map_key_ok (Option.some.inj offered)
          subst key
          exact .inr ⟨empty, _, _, _, _, stepped⟩
    · cases fired
  | finish =>
    dsimp only [fire] at fired
    split at fired
    · rename_i ready
      split at fired
      · obtain ⟨same, stepped⟩ := map_key_ok (Option.some.inj fired)
        subst key
        exact .inr ⟨(Bool.and_eq_true _ _ ▸ ready).1, _, _, _, _, stepped⟩
      · cases fired
    · cases fired
  | signal key0 =>
    dsimp only [fire] at fired
    obtain ⟨e, found, ran⟩ := Option.map_eq_some_iff.mp fired
    exact .inl ⟨e, List.mem_of_find?_eq_some found, List.find?_some found, ran⟩
  | token key0 =>
    dsimp only [fire] at fired
    obtain ⟨e, found, ran⟩ := Option.map_eq_some_iff.mp fired
    exact .inl ⟨e, List.mem_of_find?_eq_some found, List.find?_some found, ran⟩
  | idle scope =>
    dsimp only [fire] at fired
    obtain ⟨e, found, ran⟩ := Option.map_eq_some_iff.mp fired
    exact .inl ⟨e, List.mem_of_find?_eq_some found, List.find?_some found, ran⟩

/-- **Every committed unit of the closure relation is a micro-step under `free`** (`Laws.Step.FireStep`): an enabled
unit's queued signal or token, or idle check (`Laws.Step.mem_enabledUnits`), or, once none is enabled, a parked
arrival's offer or the instance's completion. -/
theorem fire_step {hooks : Hooks} {ctx : Ctx} {d : Option UnitKey} {unit : ClosureUnit} {s after : State} {key : UnitKey}
    (fired : fire hooks ctx d unit s = some (.ok (key, after))) : Laws.Step.FireStep .free hooks ctx key s after := by
  have enabled : ∀ e ∈ Step.enabledUnits s d (Step.idleChecks ctx s), Step.runEnabled hooks ctx e s = .ok (key, after) →
      Laws.Step.FireStep .free hooks ctx key s after := fun e member ran => by
    have listed := Laws.Step.mem_enabledUnits member
    cases e with
    | signal =>
      obtain ⟨same, stepped⟩ := Laws.Step.runEnabled_signal ran
      subst same
      exact .signal listed stepped
    | token =>
      obtain ⟨same, moved⟩ := Laws.Step.runEnabled_token ran
      subst same
      exact .token listed.2 listed.1 moved
    | idle scope =>
      obtain ⟨keyed, stepped⟩ := Laws.Step.runEnabled_idle ran
      simp only [Laws.Step.idleChecks_eq] at listed
      exact .idle (List.mem_filter.mp listed).1 keyed stepped
  cases unit with
  | offer index =>
    dsimp only [fire] at fired
    split at fired
    · obtain ⟨waiting, _, offered⟩ := Option.bind_eq_some_iff.mp fired
      split at offered
      · cases offered
      · cases offered
      · rename_i found
        split at offered
        · cases offered
        · rename_i keyed
          obtain ⟨same, stepped⟩ := map_key_ok (Option.some.inj offered)
          subst key
          exact .offer (fun _ member => member) found keyed stepped
    · cases fired
  | finish =>
    dsimp only [fire] at fired
    split at fired
    · split at fired
      · obtain ⟨same, stepped⟩ := map_key_ok (Option.some.inj fired)
        subst key
        exact .finish stepped
      · cases fired
    · cases fired
  | signal | token | idle =>
    dsimp only [fire] at fired
    obtain ⟨e, found, ran⟩ := Option.map_eq_some_iff.mp fired
    exact enabled e (List.mem_of_find?_eq_some found) ran

section Carries

variable {hooks : Hooks} {inv base : Program → State → Prop}

/-- **A committed unit of the closure relation keeps `inv`** between micro-steps, whichever enabled unit it runs, from
phases that hold under `free` (`Laws.Step.fireStep_carries`). -/
theorem fire_carries (contract : Laws.Step.HookContract hooks inv) (phases : Laws.Step.ClosurePhases inv)
    (facts : Laws.Step.StateFacts) (pipeline : Laws.Step.PipelineKeeps hooks inv) (framing : Laws.Step.Framing hooks base)
    (based : ∀ program s, inv program s → base program s) {ctx : Ctx} {d : Option UnitKey} {unit : ClosureUnit}
    {key : UnitKey} {state after : State} (holds : inv ctx.program state) (between : Laws.Step.Between state)
    (fired : fire hooks ctx d unit state = some (.ok (key, after))) : inv ctx.program after ∧ Laws.Step.Between after :=
  Laws.Step.fireStep_carries contract phases facts pipeline framing based holds between (fire_step fired)

/-- **Every state the closure relation reaches keeps `inv`**, whichever enabled unit runs at each step. -/
theorem reaches_carries (contract : Laws.Step.HookContract hooks inv) (phases : Laws.Step.ClosurePhases inv)
    (facts : Laws.Step.StateFacts) (pipeline : Laws.Step.PipelineKeeps hooks inv) (framing : Laws.Step.Framing hooks base)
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
    {d : Option UnitKey} {unit : ClosureUnit} {s after : State} {key : UnitKey}
    (pending : Pending waits ctx.program s d) (quiet : Quiet s)
    (fired : fire hooks ctx d unit s = some (.ok (key, after)))
    (establishes : Establishes waits ctx.program s key unit.draining after) :
    (Pending waits ctx.program after unit.draining ∧ Quiet after) ∧
      ∀ k o, CompletionAt s k o → WaitingTask waits ctx.program s o → k ≠ key → HoldsItem after o := by
  rcases fire_cases fired with ⟨e, enabled, named, ran⟩ | ⟨empty, _, _, ⟨_, _, stepped⟩⟩
  · have carried : ∀ k o, CompletionAt s k o → WaitingTask waits ctx.program s o → k ≠ key →
        unit.draining = some (Step.batchOf k) ∧ CompletionAt after k o ∧ HoldsItem after o ∧
          Shape after (some (Step.batchOf k)) k := by
      intro k o queued waiting other
      obtain ⟨⟨⟨signal, named'⟩, sameBatch⟩, kept⟩ :=
        pending_runEnabled obligations pending quiet enabled ran queued waiting other
      subst e
      refine ⟨?_, kept⟩
      cases unit with
      | signal key0 =>
        simp only [ClosureUnit.names, beq_iff_eq] at named
        rw [ClosureUnit.draining, named, sameBatch]
      | token => simp [ClosureUnit.names] at named
      | idle => simp [ClosureUnit.names] at named
      | offer => simp [ClosureUnit.names] at named
      | finish => simp [ClosureUnit.names] at named
    refine ⟨⟨fun k o queued waiting => ?_, runEnabled_quiet obligations ran⟩,
      fun k o queued waiting other => (carried k o queued waiting other).2.2.1⟩
    by_cases before : CompletionAt s k o ∧ WaitingTask waits ctx.program s o ∧ k ≠ key
    · obtain ⟨draining, _, holds, shape⟩ := carried k o before.1 before.2.1 before.2.2
      exact ⟨holds, draining ▸ shape⟩
    · exact establishes k o queued waiting before
  · have none_ : ∀ k o, ¬ CompletionAt s k o := fun k _ ⟨_, _, _, found⟩ => by
      rw [unsignalled_of_empty empty k] at found; cases found
    exact ⟨⟨fun k o queued waiting => establishes k o queued waiting fun held => none_ k o held.1,
      microStep_quiet obligations stepped⟩, fun k o queued => absurd queued (none_ k o)⟩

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
  intro draining log' state reach unit key after fired k o queued other waiting _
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

/-! ## KD8: the ghost pairing over the closure relation

P6's provenance-pairing lemma over the real closure relation (`Proofs.Concurrency.fire`, `Reaches`): the ghost invariant
(`Ghost.Holds`) over a state's live items (`Live`: queued signals and tokens, idle checks, parked arrivals) holds at every
state the closure relation reaches from where it held, whichever enabled unit runs at each step (`holds_reachable`), so
two distinct units enabled together there part at two siblings of one fan-out (`paired_enabled`), a `Concurrent` pair of
its mechanism, and under `Laws.Flow.Apart` what they do meets the diamond's premise (`apart'_enabled`).

The ghost is derived from the derivation (T4e): `holds_reachable` builds each state's lineages from the previous
state's along `Reaches`, with no second step function. What a unit's micro-step queues and removes is a hook body's
fact, so it enters as one obligation per unit kind of `fire` (`GhostSteps`), each that the step is a ghost `Birth`, which
K5b discharges per `Hooks` field from the hooks each kind runs: a signal its `Step.signalWork` hook, a token `begin`'s
dispatch to the element's `arrive*` hook and the completion pipeline (`leave`, `select`, `writeOutputs`, `completed`,
`outflow`), an idle check `completeScope`, `completeCall` or `completeBody`, an offer the join's firing, the finish
`endInstance`. The cover each lineage branch gives an item is K5b's footprint-soundness bound (`Bridge.Sound`) of the
item's run-time effect (`effect`), a parked arrival's being its arrival's, since its join's firing is the offer unit's.
The pairs a fan-out orders never run together (`Unordered`, K5b: signals run before tokens and a batch in breadth
order; a preempting resumption's first visit removes the continuation it orders; the input ranks a contest).

A re-rooted item's partings are given directly (`Ghost.Birth.rerooted`): an idle scope's completion, which no single
lineage covers when Signal throws in two of its regions resume catchers outside it, since each region's branch
account stops below the Scope while each thrower's continuation ascends into its completion.
-/

namespace Kernel.Proofs.Concurrency.Paired

open Kernel Kernel.Laws.Flow Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Ghost Kernel.Proofs.Concurrency.Bridge

/-- A unit of work one closure holds: a queued signal or token by its key, a scope occurrence's idle check, a parked
arrival by its occurrence. -/
inductive Item where
  | signal (key : UnitKey)
  | token (key : UnitKey)
  | idle (scope : ScopeOccurrenceId)
  | parked (occurrence : OccurrenceId)

/-- The items `state` holds. -/
def Live (ctx : Ctx) (state : State) : Item → Prop
  | .signal key => ∃ signal, state.queuedSignals[key]? = some signal
  | .token key => ∃ token, state.queuedTokens[key]? = some token
  | .idle scope => ∃ checked ∈ Step.idleChecks ctx state, checked.id = scope
  | .parked occurrence => ∃ waiting ∈ state.slots.parked, waiting.occurrence = occurrence

/-- The item a unit of the closure relation runs on `state`: none for the instance's completion. -/
def itemOf (state : State) : ClosureUnit → Option Item
  | .signal key => some (.signal key)
  | .token key => some (.token key)
  | .idle scope => some (.idle scope)
  | .offer index => (state.slots.parked[index]?).map fun waiting => .parked waiting.occurrence
  | .finish => none

theorem itemOf_signal (state : State) (key : UnitKey) : itemOf state (.signal key) = some (.signal key) := rfl

theorem itemOf_token (state : State) (key : UnitKey) : itemOf state (.token key) = some (.token key) := rfl

/-- **The item a unit enabled on `state` runs is live there.** -/
theorem live_of_fire {hooks : Hooks} {ctx : Ctx} {d : Option UnitKey} {unit : ClosureUnit} {state : State}
    {outcome : Except Failure (UnitKey × State)} {item : Item} (fired : fire hooks ctx d unit state = some outcome)
    (named : itemOf state unit = some item) : Live ctx state item := by
  cases unit with
  | offer index =>
    simp only [itemOf, Option.map_eq_some_iff] at named
    obtain ⟨waiting, found, rfl⟩ := named
    exact ⟨waiting, List.mem_of_getElem? found, rfl⟩
  | finish => cases named
  | signal key =>
    cases named
    dsimp only [fire] at fired
    obtain ⟨e, found, _⟩ := Option.map_eq_some_iff.mp fired
    have listed := Laws.Step.mem_enabledUnits (List.mem_of_find?_eq_some found)
    have names := List.find?_some found
    cases e with
    | signal other next _ =>
      simp only [ClosureUnit.names, beq_iff_eq] at names
      subst names
      exact ⟨next, listed⟩
    | token => simp [ClosureUnit.names] at names
    | idle => simp [ClosureUnit.names] at names
  | token key =>
    cases named
    dsimp only [fire] at fired
    obtain ⟨e, found, _⟩ := Option.map_eq_some_iff.mp fired
    have listed := Laws.Step.mem_enabledUnits (List.mem_of_find?_eq_some found)
    have names := List.find?_some found
    cases e with
    | token other token =>
      simp only [ClosureUnit.names, beq_iff_eq] at names
      subst names
      exact ⟨token, listed.1⟩
    | signal => simp [ClosureUnit.names] at names
    | idle => simp [ClosureUnit.names] at names
  | idle scope =>
    cases named
    dsimp only [fire] at fired
    obtain ⟨e, found, _⟩ := Option.map_eq_some_iff.mp fired
    have listed := Laws.Step.mem_enabledUnits (List.mem_of_find?_eq_some found)
    have names := List.find?_some found
    cases e with
    | idle checked =>
      simp only [ClosureUnit.names, beq_iff_eq] at names
      exact ⟨checked, listed, names.symm⟩
    | signal => simp [ClosureUnit.names] at names
    | token => simp [ClosureUnit.names] at names

variable (hooks : Hooks) (ctx : Ctx) (cover : State → Account → Item → Prop)

/-- A body's finish root or a compensation run's readiness root (`UnitKey.finishUnit?`, `UnitKey.readyUnit?`), where
DC30 keys a signal the closure queues in whichever unit completes the group last. -/
def GroupKey (key : UnitKey) : Prop :=
  (key.path = [] ∧ ((∃ scope element ordinal, key.root = .finish scope element ordinal) ∨
    ∃ scope trigger ordinal, key.root = .ready scope trigger ordinal)) ∨
  (∃ index ordinal rest, key.path = .finish index ordinal :: rest) ∨
    ∃ index ordinal rest, key.path = .ready index ordinal :: rest

/-- What a signal's or a token's birth in a token's drain keeps for the idle gate's cascade (`Idle.GroupDrains`): every
idle check live before it survives it, and it re-roots a signal only at a group key. It constrains `Birth`'s `born` and
`rerooted` of idle checks and `rerooted` of signals, never `keep`: a run may cut a born item's lineage, as one that
leaves a Scope idle does for its idle check, since a split's branch walk stops below the Scope (`Laws.Flow.branchWalk`). -/
structure Keeps {program : Program} (birth : Birth program Item) (live : Item → Prop) : Prop where
  idles : ∀ scope, live (.idle scope) → birth.Survives (.idle scope)
  signals : ∀ key, birth.rerooted (.signal key) → GroupKey key

/-- **The ghost's step obligations, one per unit kind of `fire`** (K5b, per `Hooks` field of the hooks the kind runs):
each committed unit run where the invariant holds is a ghost `Birth` consuming the unit's item; the instance's completion
leaves the invariant holding. A `Birth.Valid`'s `kept` clause is #163's provenance obligation (`Birth.Provenance`), met
by every kind but a closing join's offer by `Birth.provenance_whole`. What the idle gate's cascade reads beyond it, in a
token's drain only, is `Idle.GroupDrains`. -/
structure GhostSteps : Prop where
  signal : ∀ d key state k after (lineage : Item → List (Branch ctx.program) → Prop), state.status = .running →
    fire hooks ctx d (.signal key) state = some (.ok (k, after)) → Holds ctx.program (Live ctx state) (cover state) lineage →
    ∃ birth : Birth ctx.program Item,
      birth.Valid (Live ctx state) (Live ctx after) (cover state) (cover after) lineage (.signal key)
  token : ∀ d key state k after (lineage : Item → List (Branch ctx.program) → Prop), state.status = .running →
    fire hooks ctx d (.token key) state = some (.ok (k, after)) → Holds ctx.program (Live ctx state) (cover state) lineage →
    ∃ birth : Birth ctx.program Item,
      birth.Valid (Live ctx state) (Live ctx after) (cover state) (cover after) lineage (.token key)
  idle : ∀ d scope state k after (lineage : Item → List (Branch ctx.program) → Prop), state.status = .running →
    fire hooks ctx d (.idle scope) state = some (.ok (k, after)) → Holds ctx.program (Live ctx state) (cover state) lineage →
    ∃ birth : Birth ctx.program Item,
      birth.Valid (Live ctx state) (Live ctx after) (cover state) (cover after) lineage (.idle scope)
  offer : ∀ d index state k after waiting (lineage : Item → List (Branch ctx.program) → Prop),
    state.status = .running → fire hooks ctx d (.offer index) state = some (.ok (k, after)) →
    state.slots.parked[index]? = some waiting → Holds ctx.program (Live ctx state) (cover state) lineage →
    ∃ birth : Birth ctx.program Item,
      birth.Valid (Live ctx state) (Live ctx after) (cover state) (cover after) lineage (.parked waiting.occurrence)
  finish : ∀ d state k after (lineage : Item → List (Branch ctx.program) → Prop), state.status = .running →
    fire hooks ctx d .finish state = some (.ok (k, after)) → Holds ctx.program (Live ctx state) (cover state) lineage →
    ∃ lineage' : Item → List (Branch ctx.program) → Prop, Holds ctx.program (Live ctx after) (cover after) lineage'

variable {hooks ctx cover}

/-- **One unit of the closure relation carries the ghost invariant**, for every unit kind, from its obligation. -/
theorem fire_holds (steps : GhostSteps hooks ctx cover) {d : Option UnitKey} {unit : ClosureUnit} {state after : State}
    {k : UnitKey} {lineage : Item → List (Branch ctx.program) → Prop} (running : state.status = .running)
    (fired : fire hooks ctx d unit state = some (.ok (k, after)))
    (holds : Holds ctx.program (Live ctx state) (cover state) lineage) :
    ∃ lineage' : Item → List (Branch ctx.program) → Prop, Holds ctx.program (Live ctx after) (cover after) lineage' := by
  cases unit with
  | signal key =>
    obtain ⟨birth, valid⟩ := steps.signal d key state k after lineage running fired holds
    exact ⟨_, valid.carries holds⟩
  | token key =>
    obtain ⟨birth, valid⟩ := steps.token d key state k after lineage running fired holds
    exact ⟨_, valid.carries holds⟩
  | idle scope =>
    obtain ⟨birth, valid⟩ := steps.idle d scope state k after lineage running fired holds
    exact ⟨_, valid.carries holds⟩
  | offer index =>
    cases found : state.slots.parked[index]? with
    | none =>
      dsimp only [fire] at fired
      split at fired
      · rw [found] at fired
        cases fired
      · cases fired
    | some waiting =>
      obtain ⟨birth, valid⟩ := steps.offer d index state k after waiting lineage running fired found holds
      exact ⟨_, valid.carries holds⟩
  | finish => exact steps.finish d state k after lineage running fired holds

/-- **The ghost invariant at every state the closure relation reaches** (KD8's derivation-derived ghost), whichever
enabled unit runs at each step, from where it held. -/
theorem holds_reachable (steps : GhostSteps hooks ctx cover) {d d' : Option UnitKey} {log log' : Step.RunLog}
    {start state : State} (reach : Reaches hooks ctx d log start d' log' state)
    {lineage : Item → List (Branch ctx.program) → Prop}
    (holds : Holds ctx.program (Live ctx start) (cover start) lineage) :
    ∃ lineage' : Item → List (Branch ctx.program) → Prop, Holds ctx.program (Live ctx state) (cover state) lineage' := by
  induction reach generalizing lineage with
  | refl => exact ⟨lineage, holds⟩
  | step running fired _ ih =>
    obtain ⟨lineage', holds'⟩ := fire_holds steps running fired holds
    exact ih holds'

/-- A unit enabled on `state` runs the item `x`. -/
def Enabled (hooks : Hooks) (ctx : Ctx) (d : Option UnitKey) (state : State) (x : Item) : Prop :=
  ∃ unit outcome, fire hooks ctx d unit state = some outcome ∧ itemOf state unit = some x

theorem live_of_enabled {hooks : Hooks} {ctx : Ctx} {d : Option UnitKey} {state : State} {x : Item}
    (enabled : Enabled hooks ctx d state x) : Live ctx state x := by
  obtain ⟨_, _, fired, named⟩ := enabled
  exact live_of_fire fired named

/-- Two units enabled together on `state` that run distinct items. -/
def Together (hooks : Hooks) (ctx : Ctx) (d : Option UnitKey) (state : State) (x y : Item) : Prop :=
  x ≠ y ∧ Enabled hooks ctx d state x ∧ Enabled hooks ctx d state y

/-- The pairs a fan-out orders never run together (K5b): two items enabled together at a state the closure relation
reaches never part at siblings their fan-out orders. -/
def Unordered (hooks : Hooks) (ctx : Ctx) (cover : State → Account → Item → Prop) (log : Step.RunLog) (start : State) :
    Prop :=
  ∀ d log' state (lineage : Item → List (Branch ctx.program) → Prop) x y lx ly (a b : Branch ctx.program),
    Reaches hooks ctx none log start d log' state → Holds ctx.program (Live ctx state) (cover state) lineage →
    Together hooks ctx d state x y → lineage x lx → lineage y ly → Parts lx ly a b → ¬ a.Ordered b

/-- **P6's provenance-pairing lemma**: two units enabled together at a state the closure relation reaches from where
the ghost invariant held run items that part at two siblings of one fan-out, whose accounts against each other cover
them, a `Concurrent` pair of the fan-out's mechanism, in one orientation. -/
theorem paired_enabled (steps : GhostSteps hooks ctx cover) {log : Step.RunLog} {start : State}
    {lineage : Item → List (Branch ctx.program) → Prop}
    (holds : Holds ctx.program (Live ctx start) (cover start) lineage) (unordered : Unordered hooks ctx cover log start)
    {d : Option UnitKey} {log' : Step.RunLog} {state : State} (reach : Reaches hooks ctx none log start d log' state)
    {x y : Item} (together : Together hooks ctx d state x y) :
    ∃ a b : Branch ctx.program, (cover state (a.against b) x ∧ cover state (b.against a) y) ∧
      (Concurrent ctx.program a.fan.mechanism (a.against b) (b.against a) ∨
        Concurrent ctx.program a.fan.mechanism (b.against a) (a.against b)) := by
  obtain ⟨lineage', holds'⟩ := holds_reachable steps reach holds
  obtain ⟨parting⟩ :=
    holds'.parted x y (live_of_enabled together.2.1) (live_of_enabled together.2.2) together.1
  exact ⟨parting.a, parting.b, ⟨parting.coverLeft, parting.coverRight⟩, parting.paired
    (unordered d log' state lineage' x y parting.left parting.right parting.a parting.b reach holds' together
      parting.inLeft parting.inRight parting.parts)⟩

/-- The `exposed` half of the `withdraws` bridge for every pair of live items at a state the closure relation reaches
(K5b, from the scope tree's agreement with the IL nesting, `Removal.removes_of_run`): for two items whose lineages part
at siblings `a` and `b` their fan-out leaves unordered, a removal the first makes within a region its account against
`b` withdraws reaches the second's work only at an element the second's account exposes. It is read of live items, not
of units enabled together, since a signal drain runs while the idle check it is held against is live but not enabled
(`idle_drains`); and only of unordered siblings, whose accounts are a `Concurrent` pair, since `FanOut` leaves an
ordered pair's accounts free and `Sound` bounds no account's `exposed`, so an ordered parting exposing nothing would
falsify it where one item removes the other's work: the Error End of a Sub-Process an interrupting Error boundary
catches queues its completion before its raise (`Feature.Propagation.arriveThrow`), and once the completion has run the
Sub-Process's idle check is live beside the raise that removes it. -/
def ExposedPairs (hooks : Hooks) (ctx : Ctx) (bounded : State → Region → (Place → Prop) → Prop)
    (effect : State → Item → Effect) (log : Step.RunLog) (start : State) : Prop :=
  ∀ d log' state (lineage : Item → List (Branch ctx.program) → Prop) x y lx ly (a b : Branch ctx.program),
    Reaches hooks ctx none log start d log' state →
    Holds ctx.program (Live ctx state) (fun account item => Sound ctx.program (bounded state) account (effect state item))
      lineage →
    x ≠ y → Live ctx state x → Live ctx state y → lineage x lx → lineage y ly → Parts lx ly a b → ¬ a.Ordered b →
    ExposedApart ctx.program (bounded state) (a.against b) (b.against a) (effect state x) (effect state y)

/-- **The diamond's premise for every pair of units enabled together** (KD8): under `Laws.Flow.Apart`, when each
item's cover is K5b's footprint-soundness bound of its run-time effect, read at the state through `bounded`, and the
pair meets `ExposedPairs`, what two units enabled together at a reachable state do meets `Apart'`, through the seven
`Account` bridges. -/
theorem apart'_enabled {bounded : State → Region → (Place → Prop) → Prop} {effect : State → Item → Effect}
    (steps : GhostSteps hooks ctx fun state account item => Sound ctx.program (bounded state) account (effect state item))
    (apart : Apart ctx.program) {log : Step.RunLog} {start : State}
    {lineage : Item → List (Branch ctx.program) → Prop}
    (holds : Holds ctx.program (Live ctx start)
      (fun account item => Sound ctx.program (bounded start) account (effect start item)) lineage)
    (unordered : Unordered hooks ctx
      (fun state account item => Sound ctx.program (bounded state) account (effect state item)) log start)
    (exposed : ExposedPairs hooks ctx bounded effect log start)
    {d : Option UnitKey} {log' : Step.RunLog} {state : State} (reach : Reaches hooks ctx none log start d log' state)
    {x y : Item} (together : Together hooks ctx d state x y) : Apart' (effect state x) (effect state y) := by
  obtain ⟨lineage', holds'⟩ := holds_reachable steps reach holds
  obtain ⟨parting⟩ :=
    holds'.parted x y (live_of_enabled together.2.1) (live_of_enabled together.2.2) together.1
  have free := unordered d log' state lineage' x y parting.left parting.right parting.a parting.b reach holds' together
    parting.inLeft parting.inRight parting.parts
  have paired := parting.paired free
  have liveX := live_of_enabled together.2.1
  have liveY := live_of_enabled together.2.2
  have forth := exposed d log' state lineage' x y parting.left parting.right parting.a parting.b reach holds' together.1
    liveX liveY parting.inLeft parting.inRight parting.parts free
  have back := exposed d log' state lineage' y x parting.right parting.left parting.b parting.a reach holds'
    (Ne.symm together.1) liveY liveX parting.inRight parting.inLeft parting.parts.symm
    (parting.parts.sibling.unordered free)
  rcases paired with forward | backward
  · exact apart'_of_concurrent apart forward parting.coverLeft parting.coverRight forth back
  · exact (apart'_of_concurrent apart backward parting.coverRight parting.coverLeft back forth).symm

end Kernel.Proofs.Concurrency.Paired

/-! ## L0: the idle gate over the closure relation

L0's "a unit stays enabled" premise for idle checks, on its hook-free part: an idle check enabled at a state stays
live across any other unit run there whose effect is apart from its own (`Paired.apart'_enabled`), and a queued token
stays queued across a unit apart from it (`token_stays`). Re-offers and the instance's completion never run beside an
enabled unit (`offer_blocked`, `finish_blocked`), and no idle check is enabled while a signal is queued
(`idle_not_enabled_of_signal`, K3), so the units an idle check is enabled together with are tokens and other idle
checks.

What a unit's micro-step does to the busy index, the scope tree and the token queue is a hook body's fact, so it enters
as the premise structure `IdleCovers`, one clause per fact, which K5b discharges per unit kind of `fire` from the hooks
each kind runs, as it does `Paired.GhostSteps`. A signal a token queues runs once the token's unit is done, while no
idle check is enabled, so no pair the diamond reads holds it against the idle check: under `orderInvariant`, where the
token's drain keeps every idle check and parts each signal it re-roots at a group key from the idle check where its
consumed item did (`GroupDrains`), every signal of the drain parts from the idle check where the token did, and the idle
check stays live across the token and its whole signal drain (`idle_drains`). The gate lives in this module because a module importing it would reach
`Feature.Data` without importing `Laws.Data`, which is at guard 15's importer ceiling.
-/

namespace Kernel.Proofs.Concurrency.Idle

open Kernel Kernel.Laws.Flow Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Ghost Kernel.Proofs.Concurrency.Bridge
  Kernel.Proofs.Concurrency.Paired

/-- **What a unit's run does to idle checks and queued tokens** (K5b, per unit kind of `fire` from the hooks it runs),
read through the run-time effect `effect` the diamond's premise `Apart'` is stated over: an idle check's work lies in
its scope occurrence, which its run removes; a unit that makes an idle scope occurrence busy places work in it; a unit
that removes a scope occurrence, or changes whether it is an Activity's local scope occurrence, makes a removal reaching
every place in it; a unit that takes away a queued token other than its own makes a removal reaching a place of the
token's work. -/
structure IdleCovers (hooks : Hooks) (ctx : Ctx) (effect : State → Item → Effect) : Prop where
  idleAt : ∀ s scope, Live ctx s (.idle scope) → ∃ element, (effect s (.idle scope)).places ⟨scope, element⟩
  idleRemoves : ∀ s scope, Live ctx s (.idle scope) →
    ∃ removed, (effect s (.idle scope)).removes removed ∧ ∀ element, removed ⟨scope, element⟩
  busy : ∀ d unit s k after x scope, s.status = .running → fire hooks ctx d unit s = some (.ok (k, after)) →
    itemOf s unit = some x → s.idle scope = true → after.idle scope = false →
    ∃ element, (effect s x).places ⟨scope, element⟩
  stays : ∀ d unit s k after x, s.status = .running → fire hooks ctx d unit s = some (.ok (k, after)) →
    itemOf s unit = some x → ∀ scope ∈ s.scopes,
      (∃ scope' ∈ after.scopes, scope'.id = scope.id ∧
        Step.activityLocal ctx after scope' = Step.activityLocal ctx s scope) ∨
      ∃ removed, (effect s x).removes removed ∧ ∀ element, removed ⟨scope.id, element⟩
  tokenStays : ∀ d unit s k after x key token, s.status = .running → fire hooks ctx d unit s = some (.ok (k, after)) →
    itemOf s unit = some x → x ≠ .token key → s.queuedTokens[key]? = some token →
      (∃ token', after.queuedTokens[key]? = some token') ∨
      ∃ removed place, (effect s x).removes removed ∧ (effect s (.token key)).places place ∧ removed place

variable {hooks : Hooks} {ctx : Ctx} {effect : State → Item → Effect}

/-- **A re-offer never runs beside an enabled unit**: `fire` offers a parked arrival again only once none is enabled. -/
theorem offer_blocked {d : Option UnitKey} {s : State} (index : Nat)
    (enabled : (Step.enabledUnits s d (Step.idleChecks ctx s)).isEmpty = false) :
    fire hooks ctx d (.offer index) s = none := by
  simp only [fire, enabled, Bool.false_eq_true, ite_false]

/-- **The instance's completion never runs beside an enabled unit**: `fire` completes it only once none is enabled. -/
theorem finish_blocked {d : Option UnitKey} {s : State}
    (enabled : (Step.enabledUnits s d (Step.idleChecks ctx s)).isEmpty = false) : fire hooks ctx d .finish s = none := by
  simp only [fire, enabled, Bool.false_and, Bool.false_eq_true, ite_false]

/-- **No idle check is enabled while a signal is queued** (K3): an idle check beside a queued signal would complete a
scope occurrence the signal still needs. -/
theorem idle_not_enabled_of_signal {s : State} {d : Option UnitKey} {idle : List ScopeOccurrence} {key : UnitKey}
    {signal : Signal} (queued : s.queuedSignals[key]? = some signal) (scope : ScopeOccurrence) :
    Step.Enabled.idle scope ∉ Step.enabledUnits s d idle := by
  intro listed
  obtain ⟨_, _, same⟩ := (Laws.Step.enabled_heads (d := d) (idle := idle) queued).1 _ listed
  cases same

/-- **An idle check stays live across another unit apart from it**: the unit removes no place in the idle check's scope
occurrence, since the check's work lies there, so the scope occurrence stands with its Activity-local reading; and it
places no work there, since the check's removal reaches every place in it, so the scope occurrence stays idle. -/
theorem idle_stays (covers : IdleCovers hooks ctx effect) {d : Option UnitKey} {unit : ClosureUnit} {s after : State}
    {k : UnitKey} {x : Item} {scope : ScopeOccurrenceId} (running : s.status = .running)
    (fired : fire hooks ctx d unit s = some (.ok (k, after))) (named : itemOf s unit = some x)
    (live : Live ctx s (.idle scope)) (apart : Apart' (effect s (.idle scope)) (effect s x)) :
    Live ctx after (.idle scope) := by
  obtain ⟨checked, listed, rfl⟩ := live
  have listed' := listed
  rw [Laws.Step.idleChecks_eq] at listed'
  obtain ⟨member, keep⟩ := List.mem_filter.mp listed'
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at keep
  obtain ⟨⟨notRoot, idle⟩, local_⟩ := keep
  obtain ⟨element, at_⟩ := covers.idleAt s checked.id ⟨checked, listed, rfl⟩
  obtain ⟨removed, removes, covered⟩ := covers.idleRemoves s checked.id ⟨checked, listed, rfl⟩
  rcases covers.stays d unit s k after x running fired named checked member with
    ⟨scope', member', same, local'⟩ | ⟨removed', removes', covered'⟩
  · refine ⟨scope', ?_, same⟩
    rw [Laws.Step.idleChecks_eq]
    refine List.mem_filter.mpr ?_
    have idle' : after.idle scope'.id = true := by
      cases busy : after.idle scope'.id with
      | true => rfl
      | false =>
        rw [same] at busy
        obtain ⟨placed, places⟩ := covers.busy d unit s k after x checked.id running fired named idle busy
        exact absurd ⟨removes, places, covered placed⟩ ((apart.withdraws _ _).1)
    rw [same] at idle'
    simp only [member', same, notRoot, idle', local', local_, Bool.not_false, Bool.and_self, true_and]
  · exact absurd ⟨removes', at_, covered' element⟩ ((apart.withdraws _ _).2)

/-- **A queued token stays queued across another unit apart from it**: a unit taking it away makes a removal reaching
a place of the token's work. -/
theorem token_stays (covers : IdleCovers hooks ctx effect) {d : Option UnitKey} {unit : ClosureUnit} {s after : State}
    {k key : UnitKey} {x : Item} (running : s.status = .running)
    (fired : fire hooks ctx d unit s = some (.ok (k, after))) (named : itemOf s unit = some x)
    (other : x ≠ .token key) (live : Live ctx s (.token key)) (apart : Apart' (effect s (.token key)) (effect s x)) :
    Live ctx after (.token key) := by
  obtain ⟨token, queued⟩ := live
  rcases covers.tokenStays d unit s k after x key token running fired named other queued with
    kept | reached
  · exact kept
  · obtain ⟨removed, place, reaches⟩ := reached
    obtain ⟨removes, places, inside⟩ := reaches
    exact absurd ⟨removes, places, inside⟩ ((apart.withdraws _ _).2)

/-- An enabled idle check runs while no signal is queued. -/
theorem unsignalled_of_idle {d : Option UnitKey} {s : State} {scope : ScopeOccurrenceId}
    (enabled : Enabled hooks ctx d s (.idle scope)) (key : UnitKey) : ¬ Live ctx s (.signal key) := by
  obtain ⟨unit, outcome, fired, named⟩ := enabled
  rintro ⟨signal, queued⟩
  cases unit with
  | idle checked =>
    dsimp only [fire] at fired
    obtain ⟨e, found, _⟩ := Option.map_eq_some_iff.mp fired
    have listed := List.mem_of_find?_eq_some found
    have names := List.find?_some found
    cases e with
    | idle inside => exact idle_not_enabled_of_signal queued inside listed
    | signal => simp [ClosureUnit.names] at names
    | token => simp [ClosureUnit.names] at names
  | offer index =>
    simp only [itemOf, Option.map_eq_some_iff] at named
    obtain ⟨_, _, same⟩ := named
    cases same
  | signal => cases named
  | token => cases named
  | finish => cases named

/-- The closure relation restricted to signal units: the drain of the signals queued from where it starts. -/
inductive Drains (hooks : Hooks) (ctx : Ctx) :
    Option UnitKey → Step.RunLog → State → Option UnitKey → Step.RunLog → State → Prop where
  | refl (draining : Option UnitKey) (log : Step.RunLog) (state : State) : Drains hooks ctx draining log state draining log state
  | step {draining draining' : Option UnitKey} {log log' : Step.RunLog} {key k : UnitKey} {state middle after : State} :
      state.status = .running → fire hooks ctx draining (.signal key) state = some (.ok (k, middle)) →
      Drains hooks ctx (some (Step.batchOf key)) (log.record k) middle draining' log' after →
      Drains hooks ctx draining log state draining' log' after

/-- A drain extended by one more signal unit. -/
theorem Drains.snoc {d d' : Option UnitKey} {log log' : Step.RunLog} {s s' middle : State} {key k : UnitKey}
    (drains : Drains hooks ctx d log s d' log' s') (running : s'.status = .running)
    (fired : fire hooks ctx d' (.signal key) s' = some (.ok (k, middle))) :
    Drains hooks ctx d log s (some (Step.batchOf key)) (log'.record k) middle := by
  induction drains with
  | refl => exact .step running fired (.refl _ _ _)
  | step running' fired' _ ih => exact .step running' fired' (ih running fired)

/-- A birth parts every signal it re-roots at a group key from the idle check `idle` where the consumed item `parent`
parted from it, at the same siblings, covered by the same account. -/
def GroupParts {program : Program} (birth : Birth program Item) (live' : Item → Prop) (cover cover' : Account → Item → Prop)
    (lineage : Item → List (Branch program) → Prop) (parent idle : Item) : Prop :=
  ∀ key, birth.rerooted (.signal key) → GroupKey key → live' (.signal key) → ∀ lu li (a b : Branch program),
    lineage parent lu → lineage idle li → Parts lu li a b → cover (a.against b) parent →
    ∃ l, birth.roots (.signal key) l ∧ Parts l li a b ∧ cover' (a.against b) (.signal key)

/-- **The births of a token's drain beside an idle check** (K5b, under `orderInvariant`): when a token `key0` runs at
a reachable state where the idle check of `scope` is enabled beside it, its own birth and that of every signal unit of
its drain keep every idle check (`Paired.Keeps`) and part each signal they re-root at a group key from that idle check
where their consumed item did (`GroupParts`). Under `declarationDepthFirst` the settle-agreement says nothing, since that
schedule admits one pick, and a token's run fires a ready join in place (`Feature.Flow.join`).

It is stated of a token's drain, not of every birth, because an idle-unit drain falsifies it: there an idle check that
descends from inside the group can be live when the group's signal is born, parting from the consumed item inside the
group, where no account covers the group's signal (scratch probes, 2026-12-08, admitted under the fixture profile with
`orderInvariant`). M4: the instances of a parallel Multi-Instance Sub-Process throw an Escalation that a non-interrupting
boundary catches into a Sub-Process S2; the finish is born in an instance's idle drain beside two idle S2 checks, one
parting at two instances, whose account (`Laws.Flow.instances`) does not ascend to the body's completion. C5: two
Sub-Process compensation handlers each throw a Signal a non-interrupting Signal Event Sub-Process S2 catches; the run's
end is born in one handler's idle drain beside the other's S2, parting at two handlers (`Laws.Flow.handlerAccount`).

K5b's discharge, per group kind:
- A Multi-Instance body's finish never lies in a token's drain. An admitted body is a User, Receive, Service, Script or
  Call Task, or a Sub-Process (`Admission/Work.lean:47-60,84`); an instance completes in its `.complete` signal
  (`Step.continueAfter`, `Step.lean:130`), which an idle unit queues for a Sub-Process instance or a called root
  (`Step.completeIdleScope`, `Step.lean:270-287`) and an input unit for a Task that waits (`Feature/Work.lean:268-279`);
  an empty collection completes the body with no run record (`Feature/MultiInstance.lean:225-228`), so with no group key
  (`Step.finishOf?`, `Step/Finish.lean:32-41`).
- A compensation readiness in a token's drain has its run's `.compensate` in that drain, by induction over the run's
  joins: a readiness runs once its last awaited handler completes, a none Task handler completes at once, and every other
  handler completes only in an idle or an input unit, so each awaited handler began in the drain, from the run's start or
  from a readiness in it. The idle check beside the token is older than the run, so it parts from the run's start where
  the token did, above the run. The discharge re-roots the readiness at the lineage the ghost gave the run's
  `.compensate` signal, extended by a fresh tag of the compensating fan-out that signal queued, ordered against every
  handler's tag, so `Birth.Valid.rerootParted` holds against the run's own items at an ordered pair, whose accounts
  `Ghost.FanOut` leaves free, and the readiness keeps the parting above the run; it is a re-rooted item, so no
  `Birth.Provenance` obligation reads it, and `Keeps.signals` admits it at its readiness key. The parting's account covers
  the readiness, since the branch walk through the Compensation throw passes its handlers to the thrower's completion
  (`Laws.Flow.Beyond.trigger`).

The scratch models C1 (`X → Y → fork → S | Compensation End`, none Task handlers) and C2 (`X | Y → join → fork → S |
Compensation End`) exercise it: the token to the End runs beside S's enabled idle check, and its drain ends in the run's
readiness. -/
def GroupDrains (hooks : Hooks) (ctx : Ctx) (cover : State → Account → Item → Prop) (log : Step.RunLog) (start : State) :
    Prop :=
  ctx.program.options.branchSchedule = .orderInvariant →
  ∀ d0 log0 s0 key0 k0 mid0 scope, Reaches hooks ctx none log start d0 log0 s0 → s0.status = .running →
    Together hooks ctx d0 s0 (.token key0) (.idle scope) → fire hooks ctx d0 (.token key0) s0 = some (.ok (k0, mid0)) →
    (∀ (lineage : Item → List (Branch ctx.program) → Prop), Holds ctx.program (Live ctx s0) (cover s0) lineage →
      ∃ birth : Birth ctx.program Item,
        birth.Valid (Live ctx s0) (Live ctx mid0) (cover s0) (cover mid0) lineage (.token key0) ∧
          Keeps birth (Live ctx s0) ∧
          GroupParts birth (Live ctx mid0) (cover s0) (cover mid0) lineage (.token key0) (.idle scope)) ∧
    ∀ d log' s key k after (lineage : Item → List (Branch ctx.program) → Prop),
      Drains hooks ctx none (log0.record k0) mid0 d log' s → s.status = .running →
      fire hooks ctx d (.signal key) s = some (.ok (k, after)) → Holds ctx.program (Live ctx s) (cover s) lineage →
      ∃ birth : Birth ctx.program Item,
        birth.Valid (Live ctx s) (Live ctx after) (cover s) (cover after) lineage (.signal key) ∧
          Keeps birth (Live ctx s) ∧ GroupParts birth (Live ctx after) (cover s) (cover after) lineage (.signal key) (.idle scope)

/-- A birth of a token's drain carries the cascade's invariant: every live signal after it parts from the surviving
idle check at the siblings `a` and `b` where every live signal before it and its consumed item did, a born one through
`Ghost.Birth.Valid.bornAt`, a re-rooted one through `GroupParts`. -/
theorem drainParts {program : Program} {birth : Birth program Item} {live live' : Item → Prop}
    {cover cover' : Account → Item → Prop} {lineage : Item → List (Branch program) → Prop} {parent : Item}
    (valid : birth.Valid live live' cover cover' lineage parent) (keeps : Keeps birth live)
    {scope : ScopeOccurrenceId} (grouped : GroupParts birth live' cover cover' lineage parent (.idle scope))
    (wasIdle : live (.idle scope)) (isIdle : live' (.idle scope)) {lu idle : List (Branch program)} {a b : Branch program}
    (inU : lineage parent lu) (inIdle : lineage (.idle scope) idle) (parts : Parts lu idle a b)
    (covered : cover (a.against b) parent)
    (signals : ∀ key, live (.signal key) → ∃ l, lineage (.signal key) l ∧ Parts l idle a b ∧ cover (a.against b) (.signal key))
    (key : UnitKey) (liveY : live' (.signal key)) :
    ∃ l, birth.lineage lineage parent (.signal key) l ∧ Parts l idle a b ∧ cover' (a.against b) (.signal key) := by
  have idleSurvives := keeps.idles scope wasIdle
  by_cases rooted : birth.rerooted (.signal key)
  · obtain ⟨l, inRoots, partsY, coverY⟩ :=
      grouped key rooted (keeps.signals key rooted) liveY lu idle a b inU inIdle parts covered
    exact ⟨l, .inl ⟨rooted, inRoots⟩, partsY, coverY⟩
  by_cases born : birth.born (.signal key)
  · exact valid.bornAt liveY rooted born isIdle idleSurvives inU inIdle parts covered
  · have survives : birth.Survives (.signal key) := ⟨rooted, born⟩
    obtain ⟨was, kept⟩ := valid.survives _ liveY survives
    obtain ⟨l, inY, partsY, coverY⟩ := signals key was
    exact ⟨l, Birth.lineage_survives survives inY, partsY, kept _ coverY⟩

variable {bounded : State → Region → (Place → Prop) → Prop}

/-- The idle check stays live along a token's drain whose every live signal parts from it at the unordered siblings
`a` and `b`: each is apart from it, and each birth of the drain carries the parting (`drainParts`). -/
theorem drains_idle {log : Step.RunLog} {start : State}
    (groups : GroupDrains hooks ctx (fun state account item => Sound ctx.program (bounded state) account (effect state item))
      log start)
    (covers : IdleCovers hooks ctx effect) (apart : Apart ctx.program)
    (exposed : ExposedPairs hooks ctx bounded effect log start)
    (scheduled : ctx.program.options.branchSchedule = .orderInvariant) {d0 : Option UnitKey} {log0 : Step.RunLog}
    {s0 mid0 : State} {key0 k0 : UnitKey} {scope : ScopeOccurrenceId} (reach0 : Reaches hooks ctx none log start d0 log0 s0)
    (running0 : s0.status = .running) (together0 : Together hooks ctx d0 s0 (.token key0) (.idle scope))
    (fired0 : fire hooks ctx d0 (.token key0) s0 = some (.ok (k0, mid0)))
    {idle : List (Branch ctx.program)} {a b : Branch ctx.program} (free : ¬ a.Ordered b)
    (concurrent : Concurrent ctx.program a.fan.mechanism (a.against b) (b.against a) ∨
      Concurrent ctx.program a.fan.mechanism (b.against a) (a.against b))
    {d d' : Option UnitKey} {log' log'' : Step.RunLog} {s after : State} (drains : Drains hooks ctx d log' s d' log'' after)
    (before : Drains hooks ctx none (log0.record k0) mid0 d log' s)
    (reach : Reaches hooks ctx none log start d log' s) {lineage : Item → List (Branch ctx.program) → Prop}
    (holds : Holds ctx.program (Live ctx s)
      (fun account item => Sound ctx.program (bounded s) account (effect s item)) lineage)
    (live : Live ctx s (.idle scope)) (inIdle : lineage (.idle scope) idle)
    (idleCover : Sound ctx.program (bounded s) (b.against a) (effect s (.idle scope)))
    (signals : ∀ key, Live ctx s (.signal key) → ∃ l, lineage (.signal key) l ∧ Parts l idle a b ∧
      Sound ctx.program (bounded s) (a.against b) (effect s (.signal key))) :
    Live ctx after (.idle scope) := by
  induction drains generalizing lineage with
  | refl => exact live
  | @step _ _ _ _ key k s middle _ running fired _ ih =>
    have liveC : Live ctx s (.signal key) := live_of_fire fired (itemOf_signal s key)
    obtain ⟨lc, inC, partsC, coverC⟩ := signals key liveC
    have distinct : Item.signal key ≠ .idle scope := fun same => by cases same
    have forth := exposed _ _ s lineage _ _ _ _ a b reach holds distinct liveC live inC inIdle partsC free
    have back := exposed _ _ s lineage _ _ _ _ b a reach holds (Ne.symm distinct) live liveC inIdle inC partsC.symm
      (partsC.sibling.unordered free)
    have apartC : Apart' (effect s (.signal key)) (effect s (.idle scope)) := by
      rcases concurrent with forward | backward
      · exact apart'_of_concurrent apart forward coverC idleCover forth back
      · exact (apart'_of_concurrent apart backward idleCover coverC back forth).symm
    have live' := idle_stays covers running fired (itemOf_signal s key) live apartC.symm
    obtain ⟨birth, valid, keeps, grouped⟩ :=
      (groups scheduled d0 log0 s0 key0 k0 mid0 scope reach0 running0 together0 fired0).2 _ _ s key k middle lineage before
        running fired holds
    have idleSurvives := keeps.idles scope live
    exact ih (before.snoc running fired) (reaches_snoc reach running fired) (valid.carries holds) live'
      (Birth.lineage_survives idleSurvives inIdle) ((valid.survives _ live' idleSurvives).2 _ idleCover)
      (drainParts valid keeps grouped live live' inC inIdle partsC coverC signals)

/-- **An idle check enabled together with a token stays live across the token and its whole signal drain**
(`orderInvariant`): the signals the token's run queues, and those they queue in turn, each part from the idle check
where the token did and are apart from it. -/
theorem idle_drains
    (steps : GhostSteps hooks ctx fun state account item => Sound ctx.program (bounded state) account (effect state item))
    {log : Step.RunLog} {start : State}
    (groups : GroupDrains hooks ctx (fun state account item => Sound ctx.program (bounded state) account (effect state item))
      log start)
    (covers : IdleCovers hooks ctx effect) (apart : Apart ctx.program)
    {lineage : Item → List (Branch ctx.program) → Prop}
    (holds : Holds ctx.program (Live ctx start)
      (fun account item => Sound ctx.program (bounded start) account (effect start item)) lineage)
    (unordered : Unordered hooks ctx
      (fun state account item => Sound ctx.program (bounded state) account (effect state item)) log start)
    (exposed : ExposedPairs hooks ctx bounded effect log start)
    (scheduled : ctx.program.options.branchSchedule = .orderInvariant) {d d' : Option UnitKey}
    {log' log'' : Step.RunLog} {s middle after : State} {key k : UnitKey} {scope : ScopeOccurrenceId}
    (reach : Reaches hooks ctx none log start d log' s) (together : Together hooks ctx d s (.token key) (.idle scope))
    (running : s.status = .running) (fired : fire hooks ctx d (.token key) s = some (.ok (k, middle)))
    (drains : Drains hooks ctx none (log'.record k) middle d' log'' after) : Live ctx after (.idle scope) := by
  obtain ⟨lineage', holds'⟩ := Paired.holds_reachable steps reach holds
  have liveT := live_of_enabled together.2.1
  have liveI := live_of_enabled together.2.2
  obtain ⟨parting⟩ := holds'.parted _ _ liveT liveI together.1
  have free := unordered d log' s lineage' _ _ parting.left parting.right parting.a parting.b reach holds' together
    parting.inLeft parting.inRight parting.parts
  have concurrent := parting.paired free
  have forth := exposed d log' s lineage' _ _ parting.left parting.right parting.a parting.b reach holds' together.1
    liveT liveI parting.inLeft parting.inRight parting.parts free
  have back := exposed d log' s lineage' _ _ parting.right parting.left parting.b parting.a reach holds'
    (Ne.symm together.1) liveI liveT parting.inRight parting.inLeft parting.parts.symm
    (parting.parts.sibling.unordered free)
  have apartT : Apart' (effect s (.token key)) (effect s (.idle scope)) := by
    rcases concurrent with forward | backward
    · exact apart'_of_concurrent apart forward parting.coverLeft parting.coverRight forth back
    · exact (apart'_of_concurrent apart backward parting.coverRight parting.coverLeft back forth).symm
  have live' := idle_stays covers running fired (itemOf_token s key) liveI apartT.symm
  obtain ⟨birth, valid, keeps, grouped⟩ :=
    (groups scheduled d log' s key k middle scope reach running together fired).1 lineage' holds'
  have idleSurvives := keeps.idles scope liveI
  exact drains_idle groups covers apart exposed scheduled reach running together fired free concurrent drains
    (.refl _ _ _) (reaches_snoc reach running fired) (valid.carries holds') live'
    (Birth.lineage_survives idleSurvives parting.inRight) ((valid.survives _ live' idleSurvives).2 _ parting.coverRight)
    (drainParts valid keeps grouped liveI live' parting.inLeft parting.inRight parting.parts parting.coverLeft
      fun key' was => absurd was (unsignalled_of_idle together.2.2 key'))

end Kernel.Proofs.Concurrency.Idle
