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
entry's begun work (§13.4.4), and the continuations of Inclusive joins a quiescent closure offers again (Table 13.3); an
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
unit where `Step.settle` picks one.

The state a unit leaves reports nothing (`State.reporting`), since `Step.settle` empties the reach reports as it enters
again after every unit but the instance's completion, which it returns as the micro-step left it. So the relation's
states are `settle`'s own, field by field, which `SettleRuns` needs. -/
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
            some ((Step.microStep hooks ctx key (.idle scope) (some gateway) scope (fun _ => .ok offered) state).map
              fun after => (key, { after with reporting := [] }))
    else none
  | .finish =>
    if enabled.isEmpty && state.idle State.root then
      match Step.reoffer? hooks ctx state with
      | .ok none => some ((Step.microStep hooks ctx (.ofRoot (.idle [])) (.idle State.root) none State.root
          (fun state => .ok (Step.endInstance ctx.positionLe .completed none state)) state).map (.ofRoot (.idle []), ·))
      | _ => none
    else none
  | _ => (enabled.find? unit.names).map fun found =>
      (Step.runEnabled hooks ctx found state).map fun (key, after) => (key, { after with reporting := [] })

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
      State.root (Step.begin hooks (Laws.Step.inputCtx hooks program none input)
        { element, scope := State.root, trigger := payload.trigger }) initial = .ok start) ∨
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
      State.root (Step.begin hooks (Laws.Step.inputCtx hooks program none input)
        { element, scope := State.root, trigger := payload.trigger }) initial = .ok start) ∨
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
def CommitsAgree (hooks : Hooks) : Prop :=
  ∀ (program : Program) (input : Input) (start left right : State)
    (outcome outcome' : Except Failure (State × Step.RunLog)),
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
def FailureSideAgrees (hooks : Hooks) : Prop :=
  ∀ (program : Program) (input : Input) (start : State) (committed : State × Step.RunLog)
    (outcome : Except Failure (State × Step.RunLog)),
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
        (Step.RunLog.record {} (.ofRoot .input)) start = .ok committed →
      Runs hooks (Laws.Step.inputCtx hooks program none input) (Step.RunLog.record {} (.ofRoot .input)) start (.ok committed)) ∧
    ∀ failure, Step.settle hooks (Laws.Step.inputCtx hooks program none input) fuel work
        (Step.RunLog.record {} (.ofRoot .input)) start = .error failure → failure ≠ .unsupported "closure-bound" →
      Runs hooks (Laws.Step.inputCtx hooks program none input) (Step.RunLog.record {} (.ofRoot .input)) start (.error failure)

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
    (_pair : ∃ draining, Reaches hooks (Laws.Step.inputCtx hooks program none input) none (Step.RunLog.record {} (.ofRoot .input))
        { start with reporting := [] } draining log state ∧
      state.queuedTokens[split.tokenUnit 0]? = some (.flow toEnd scope) ∧
      state.queuedTokens[split.tokenUnit 1]? = some (.flow toEntry scope))
    (invariant : program.options.branchSchedule = .orderInvariant) (separate : Laws.Flow.Apart program)
    (opens : Opens hooks program input start)
    (settled : Step.settle hooks (Laws.Step.inputCtx hooks program none input) fuel work
      (Step.RunLog.record {} (.ofRoot .input)) start = .ok committed)
    (other : Runs hooks (Laws.Step.inputCtx hooks program none input) (Step.RunLog.record {} (.ofRoot .input)) start outcome)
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

/-- A unit's run whose state's reach reports `fire` then emptied, as that run. -/
theorem map_unreport_ok {x : Except Failure State} {key key' : UnitKey} {after : State}
    (ran : x.map (fun state => (key, { state with reporting := [] })) = .ok (key', after)) :
    key' = key ∧ ∃ left, x = .ok left ∧ after = { left with reporting := [] } := by
  cases x with
  | error => cases ran
  | ok left => cases ran; exact ⟨rfl, left, rfl, rfl⟩

/-- `map_unreport_ok` of a run that returns its key with its state. -/
theorem map_unreport_pair_ok {x : Except Failure (UnitKey × State)} {key : UnitKey} {after : State}
    (ran : x.map (fun (key, state) => (key, { state with reporting := [] })) = .ok (key, after)) :
    ∃ left, x = .ok (key, left) ∧ after = { left with reporting := [] } := by
  cases x with
  | error => cases ran
  | ok pair => cases ran; exact ⟨pair.2, rfl, rfl⟩

/-- An enabled unit of the closure relation that commits ran as `Step.runEnabled` runs it, its reach reports then
emptied. -/
theorem fire_enabled {hooks : Hooks} {ctx : Ctx} {enabled : List Step.Enabled} {unit : ClosureUnit} {s after : State}
    {key : UnitKey}
    (fired : (enabled.find? unit.names).map (fun found => (Step.runEnabled hooks ctx found s).map fun (key, after) =>
      (key, { after with reporting := [] })) = some (.ok (key, after))) :
    ∃ e ∈ enabled, unit.names e = true ∧ ∃ left, Step.runEnabled hooks ctx e s = .ok (key, left) ∧
      after = { left with reporting := [] } := by
  obtain ⟨e, found, ran⟩ := Option.map_eq_some_iff.mp fired
  exact ⟨e, List.mem_of_find?_eq_some found, List.find?_some found, map_unreport_pair_ok ran⟩

/-- What a unit of the closure relation runs: an enabled unit by `Step.runEnabled`, or, once none is enabled, a
micro-step (a parked join's offer, the instance's completion), the state it leaves `after` but for its reach reports. -/
theorem fire_cases {hooks : Hooks} {ctx : Ctx} {d : Option UnitKey} {unit : ClosureUnit} {s after : State}
    {key : UnitKey} (fired : fire hooks ctx d unit s = some (.ok (key, after))) :
    (∃ e ∈ Step.enabledUnits s d (Step.idleChecks ctx s), unit.names e = true ∧
      ∃ reports, Step.runEnabled hooks ctx e s = .ok (key, { after with reporting := reports })) ∨
    ((Step.enabledUnits s d (Step.idleChecks ctx s)).isEmpty = true ∧
      ∃ cause element owner body reports, Step.microStep hooks ctx key cause element owner body s =
        .ok { after with reporting := reports }) := by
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
        · obtain ⟨same, left, stepped, emptied⟩ := map_unreport_ok (Option.some.inj offered)
          subst key emptied
          exact .inr ⟨empty, _, _, _, _, left.reporting, stepped⟩
    · cases fired
  | finish =>
    dsimp only [fire] at fired
    split at fired
    · rename_i ready
      split at fired
      · obtain ⟨same, stepped⟩ := map_key_ok (Option.some.inj fired)
        subst key
        exact .inr ⟨(Bool.and_eq_true _ _ ▸ ready).1, _, _, _, _, after.reporting, stepped⟩
      · cases fired
    · cases fired
  | signal | token | idle =>
    obtain ⟨e, member, named, run⟩ := fire_enabled fired
    obtain ⟨left, ran, emptied⟩ := run
    subst emptied
    exact .inl ⟨e, member, named, left.reporting, ran⟩

/-- **Every committed unit of the closure relation is a micro-step under `free`** (`Laws.Step.FireStep`): an enabled
unit's queued signal or token, or idle check (`Laws.Step.mem_enabledUnits`), or, once none is enabled, a parked
arrival's offer, each with its reach reports then emptied, or the instance's completion as it stands. -/
theorem fire_step {hooks : Hooks} {ctx : Ctx} {d : Option UnitKey} {unit : ClosureUnit} {s after : State} {key : UnitKey}
    (fired : fire hooks ctx d unit s = some (.ok (key, after))) :
    ∃ left, Laws.Step.FireStep .free hooks ctx key s left ∧ (after = left ∨ after = { left with reporting := [] }) := by
  have enabled : ∀ e ∈ Step.enabledUnits s d (Step.idleChecks ctx s), ∀ left, Step.runEnabled hooks ctx e s = .ok (key, left) →
      Laws.Step.FireStep .free hooks ctx key s left := fun e member left ran => by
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
          obtain ⟨same, left, stepped, emptied⟩ := map_unreport_ok (Option.some.inj offered)
          subst key
          exact ⟨left, .offer (fun _ member => member) found keyed stepped, .inr emptied⟩
    · cases fired
  | finish =>
    dsimp only [fire] at fired
    split at fired
    · split at fired
      · obtain ⟨same, stepped⟩ := map_key_ok (Option.some.inj fired)
        subst key
        exact ⟨after, .finish stepped, by simp⟩
      · cases fired
    · cases fired
  | signal | token | idle =>
    obtain ⟨e, member, _, run⟩ := fire_enabled fired
    obtain ⟨left, ran, emptied⟩ := run
    exact ⟨left, enabled e member left ran, .inr emptied⟩

section Carries

variable {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} {inv base : Program → State → Prop}

/-- **A committed unit of the closure relation keeps `inv`** between micro-steps, whichever enabled unit it runs, from
phases that hold under `free` (`Laws.Step.fireStep_carries`), among them that emptying the reach reports keeps it
(`Laws.Step.ClosurePhases.unreport`). -/
theorem fire_carries (contract : Laws.Step.HookContract hooks hookWrites inv) (phases : Laws.Step.ClosurePhases inv)
    (facts : Laws.Step.StateFacts) (pipeline : Laws.Step.PipelineKeeps hooks inv) (framing : Laws.Step.Framing hooks hookWrites base)
    (based : ∀ program s, inv program s → base program s) {ctx : Ctx} {d : Option UnitKey} {unit : ClosureUnit}
    {key : UnitKey} {state after : State} (holds : inv ctx.program state) (between : Laws.Step.Between state)
    (fired : fire hooks ctx d unit state = some (.ok (key, after))) : inv ctx.program after ∧ Laws.Step.Between after := by
  obtain ⟨left, stepped, emptied⟩ := fire_step fired
  have carried := Laws.Step.fireStep_carries contract phases facts pipeline framing based holds between stepped
  rcases emptied with rfl | rfl
  · exact carried
  · exact ⟨phases.unreport _ _ carried.1, carried.2.untabled, carried.2.seed, carried.2.seeded⟩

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
    {d : Option UnitKey} {unit : ClosureUnit} {s after : State} {key : UnitKey}
    (pending : Pending waits ctx.program s d) (quiet : Quiet s)
    (fired : fire hooks ctx d unit s = some (.ok (key, after)))
    (establishes : Establishes waits ctx.program s key unit.draining after) :
    (Pending waits ctx.program after unit.draining ∧ Quiet after) ∧
      ∀ k o, CompletionAt s k o → WaitingTask waits ctx.program s o → k ≠ key → HoldsItem after o := by
  rcases fire_cases fired with ⟨e, enabled, named, ⟨_, ran⟩⟩ | ⟨empty, _, _, ⟨_, _, _, stepped⟩⟩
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
    refine ⟨⟨fun k o queued waiting => ?_, (runEnabled_quiet obligations ran :)⟩,
      fun k o queued waiting other => (carried k o queued waiting other).2.2.1⟩
    by_cases before : CompletionAt s k o ∧ WaitingTask waits ctx.program s o ∧ k ≠ key
    · obtain ⟨draining, _, holds, shape⟩ := carried k o before.1 before.2.1 before.2.2
      exact ⟨holds, draining ▸ shape⟩
    · exact establishes k o queued waiting before
  · have none_ : ∀ k o, ¬ CompletionAt s k o := fun k _ ⟨_, _, _, found⟩ => by
      rw [unsignalled_of_empty empty k] at found; cases found
    exact ⟨⟨fun k o queued waiting => establishes k o queued waiting fun held => none_ k o held.1,
      (microStep_quiet obligations stepped :)⟩, fun k o queued => absurd queued (none_ k o)⟩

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
