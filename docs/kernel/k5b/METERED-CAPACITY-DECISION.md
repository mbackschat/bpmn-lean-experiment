# K5b metered capacity relation: statement design (2026-12-20)

Scratch design, base `integrate/stack64` at `11a44de3b`. Sketch: `spikes/k5b-metered/Sketch.lean` on branch `spike/k5b-metered` (1,280 lines). It elaborates with `nice -n 10 timeout 1800 ./scripts/lake.sh env lean …/Sketch.lean` from run-owner's root: exit 0, one `sorry` (`journal_count`), no errors, nine unused-simp-argument lint warnings (log: `elab-final.log`). `#print axioms` (log: `axioms.log`): every statement below is free of `sorryAx` except `equal_length`, which rests on `journal_count`. No repository file was edited.

## Design

A metered refinement of the closure relation (`Proofs.Concurrency.Reaches`/`Runs`). It is one relation, parametrised by a schedule `Sched`:

- `anySched ctx` is the closure relation's schedule: any unit `Step.enabledUnits` offers, found the way `fire` finds it. It erases to `Runs`.
- `kernelSched ctx` is `Step.settle`'s own order (`Laws.Step.Picked`, bodies reading `Step.settleCtx`). It corresponds exactly to the executable.

| Component | Why (review requirement) |
|---|---|
| `Action := unit (Step.Enabled) \| join SlotKey \| finish` | R1: the executable charges join firings, including later firings of an already selected round, and the root completion. `Enabled` has only signal, token and idle, so `Action` wraps it and adds the other two kinds. It is a Proofs type, matched only in its own module. |
| `Metered.round`: the outstanding join-round suffix; `JoinNext` (outstanding head, or the head of the ready round once nothing else is left) | R3: one relational `.round` unit is many metered actions, and the meter can stop between two of them (`Stops` with `JoinNext`'s left disjunct). |
| `Metered.fuel`, `Metered.work`, `Spendable`, `Metered.charge` | `Step.spend`: one unit of fuel and `State.entryCount` of the pre-action state per action. Capacity is checked only after an action is `Offered`. `Stops` = running ∧ ∃ offered action ∧ ¬`Spendable`. A failure to read the round (`MFails.ready`) charges nothing, as in `settle`. |
| `Metered.charges` (newest first) and `MReaches`' action trace | R4: the actual execution prefix. Cumulative work is path-dependent, so it is carried in the run, not read off the final state (`accounting`: `work' + charges.sum = work`). |
| `initialWith start fuel work` with log `RunLog.record {} (.ofRoot .input)` | R2: the run log already holds the input's own unit, so its size is the number of closure units plus one. The meter counts actions (`accounting`: `fuel' + trace.length = fuel`) and never reads the log's size. |
| `Metered.draining` | The relation's active signal batch, so `anySched` is exactly `enabledUnits`. It is ghost for `kernelSched` and set as the relation would set it (`(unitOf e).draining`), so `Picks` reads the relation's batch. |
| `MRuns`: `settled` \| `finished` \| `failed` \| `stopped` | The four ends of `settle`. `finished` is terminal (`settle` returns the completion's state with its reports), so no move follows a completion. |
| Separate lemmas | (a) erasure; (a') the kernel's order embeds into the relation's; (b) executable correspondence; (c) equal length. The shared refusal code is kept: `stopped` yields `unsupported "closure-bound"` for both bounds. With one code, `spend`'s priority when both bounds are spent is unobservable. |

Requirement 1's witness, traced by hand (not executed): Start → Manual Task → End runs the actions `[unit token, unit token, finish]`. At `closureBound = 2`, after two moves `fuel = 0`, `Finishes` is offered and the meter cannot pay, so `Stops` holds and the outcome is `closure-bound`. At `closureBound = 3` the run ends in `MRuns.finished`.

### The relation (elaborated, doc comments stripped)

```lean
structure Metered where
  draining : Option UnitKey
  round : List SlotKey
  log : Step.RunLog
  charges : List Nat
  fuel : Nat
  work : Nat
  state : State

inductive Action where
  | unit (enabled : Step.Enabled)
  | join (slot : SlotKey)
  | finish

def unitOf : Step.Enabled → ClosureUnit
  | .signal unit _ _ => .signal unit
  | .token unit _ => .token unit
  | .idle scope => .idle scope.id

def initialWith (start : State) (fuel work : Nat) : Metered :=
  { draining := none, round := [], log := Step.RunLog.record {} (.ofRoot .input), charges := [], fuel, work,
    state := { start with reporting := [] } }

abbrev initial (ctx : Ctx) (start : State) : Metered :=
  initialWith start (Step.closureBound ctx) (Step.closureWorkBound ctx)

def Metered.charge (m : Metered) (key : UnitKey) (draining : Option UnitKey) (round : List SlotKey) (state : State) : Metered :=
  { draining, round, log := m.log.record key, charges := m.state.entryCount :: m.charges, fuel := m.fuel - 1,
    work := m.work - m.state.entryCount, state }

def Spendable (m : Metered) : Prop := 0 < m.fuel ∧ m.state.entryCount ≤ m.work

structure Sched where
  body : Metered → Ctx
  picks : Metered → Step.Enabled → Prop
  rest : Metered → Prop

def anySched (ctx : Ctx) : Sched where
  body := fun _ => ctx
  picks := fun m e => (Step.enabledUnits m.state m.draining (Step.idleChecks m.state)).find? (unitOf e).names = some e
  rest := fun m => Step.enabledUnits m.state m.draining (Step.idleChecks m.state) = []

def kernelSched (ctx : Ctx) : Sched where
  body := fun m => Step.settleCtx ctx m.log m.state
  picks := fun m e => Laws.Step.Picked ctx m.log m.state e
  rest := fun m => Step.firstBreadth m.state.queuedSignals = none ∧ Step.nextToken ctx m.log m.state = none ∧
    Step.idleScope? (Step.settleCtx ctx m.log m.state) m.state = none

def JoinNext (hooks : Hooks) (S : Sched) (m : Metered) (slot : SlotKey) (later : List SlotKey) : Prop :=
  m.round = slot :: later ∨ m.round = [] ∧ S.rest m ∧ Step.readyJoins hooks (S.body m) m.state = .ok (slot :: later)

def Finishes (hooks : Hooks) (S : Sched) (m : Metered) : Prop :=
  m.round = [] ∧ S.rest m ∧ Step.readyJoins hooks (S.body m) m.state = .ok [] ∧ m.state.idle State.root = true ∧
    m.state.queuedSignals.isEmpty = true

def Offered (hooks : Hooks) (S : Sched) (m : Metered) : Action → Prop
  | .unit e => m.round = [] ∧ S.picks m e
  | .join slot => ∃ later, JoinNext hooks S m slot later
  | .finish => Finishes hooks S m

abbrev completion (hooks : Hooks) (ctx : Ctx) (state : State) : Outcome :=
  Step.microStep hooks ctx (.ofRoot (.idle [])) (.idle State.root) none State.root
    (fun s => .ok (Step.endInstance ctx.positionLe .completed none s)) state

inductive Moves (hooks : Hooks) (S : Sched) : Metered → Action → Metered → Prop where
  | unit {m : Metered} {e : Step.Enabled} {key : UnitKey} {after : State} :
      m.state.status = .running → m.round = [] → S.picks m e → Spendable m →
      Step.runEnabled hooks (S.body m) e m.state = .ok (key, after) →
      Moves hooks S m (.unit e) (m.charge key (unitOf e).draining [] { after with reporting := [] })
  | join {m : Metered} {slot : SlotKey} {later : List SlotKey} {key : UnitKey} {after : State} :
      m.state.status = .running → JoinNext hooks S m slot later → Spendable m →
      Step.fireJoin hooks (S.body m) slot m.state = .ok (key, after) →
      Moves hooks S m (.join slot) (m.charge key none later { after with reporting := [] })

inductive MReaches (hooks : Hooks) (S : Sched) : Metered → List Action → Metered → Prop where
  | refl (m : Metered) : MReaches hooks S m [] m
  | step {m m' m'' : Metered} {a : Action} {trace : List Action} :
      Moves hooks S m a m' → MReaches hooks S m' trace m'' → MReaches hooks S m (a :: trace) m''

def Stops (hooks : Hooks) (S : Sched) (m : Metered) : Prop :=
  m.state.status = .running ∧ (∃ a, Offered hooks S m a) ∧ ¬ Spendable m

def Settled (hooks : Hooks) (S : Sched) (m : Metered) : Prop :=
  m.state.status ≠ .running ∨ m.round = [] ∧ S.rest m ∧ Step.readyJoins hooks (S.body m) m.state = .ok [] ∧
    (m.state.idle State.root && m.state.queuedSignals.isEmpty) = false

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
```

## Statements (elaborated)

### (d) and the premises the main theorem uses

```lean
def CompletionStops (hooks : Hooks) (ctx : Ctx) : Prop :=
  ∀ s after, s.status = .running → completion hooks ctx s = .ok after → after.status ≠ .running

def PicksAlong (hooks : Hooks) (ctx : Ctx) (m₀ : Metered) : Prop :=
  ∀ trace m, MReaches hooks (kernelSched ctx) m₀ trace m → m.state.status = .running → m.round = [] →
    Picks hooks ctx m.draining m.state

def Contracted (hooks : Hooks) (good : Program → State → Prop) : Prop :=
  ∃ (hookWrites : Laws.Step.PipelineWrites) (inv base : Program → State → Prop),
    Laws.Step.HookContract hooks hookWrites inv ∧ Laws.Step.ClosurePhases inv ∧ Laws.Step.StateFacts ∧
    Laws.Step.PipelineKeeps hooks inv ∧ Laws.Step.Framing hooks hookWrites base ∧ (∀ p s, inv p s → base p s) ∧
    ∀ p s, good p s → inv p s

def WorkAgrees (hooks : Hooks) (ctx : Ctx) (start : State) : Prop :=
  ∀ trace trace' (m m' : Metered), MReaches hooks (anySched ctx) (initial ctx start) trace m → Settled hooks (anySched ctx) m →
    MReaches hooks (anySched ctx) (initial ctx start) trace' m' → Settled hooks (anySched ctx) m' → m.charges.sum = m'.charges.sum

def RunBounded (hooks : Hooks) (ctx : Ctx) (start : State) : Prop :=
  ∀ fuel work fuel' work' trace (m : Metered) trace' out,
    MReaches hooks (anySched ctx) (initialWith start fuel work) trace m → m.state.status = .running →
    (∃ a, Offered hooks (anySched ctx) m a) → MRuns hooks (anySched ctx) (initialWith start fuel' work') trace' (.ok out) →
    trace.length < trace'.length

def CapacityStop (hooks : Hooks) (ctx : Ctx) (start : State) (outcome : Except Failure (State × Step.RunLog)) : Prop :=
  outcome = .error (.unsupported "closure-bound") ∧ ∃ trace m,
    MReaches hooks (anySched ctx) (initial ctx start) trace m ∧ Stops hooks (anySched ctx) m

def KernelScheduled (hooks : Hooks) (good : Program → State → Prop) : Prop :=
  ∀ program input clocked start, Admitted program → Attempt hooks good program input clocked start →
    Runs hooks (closureCtx hooks program input) inputLog start
        (kernelSettler hooks (closureCtx hooks program input) (.ofRoot .input) clocked start) ∨
      CapacityStop hooks (closureCtx hooks program input) start
        (kernelSettler hooks (closureCtx hooks program input) (.ofRoot .input) clocked start)

def KernelMetered (hooks : Hooks) (good : Program → State → Prop) : Prop :=
  ∀ program input clocked start, Admitted program → Attempt hooks good program input clocked start →
    ∃ trace, MRuns hooks (kernelSched (closureCtx hooks program input)) (initial (closureCtx hooks program input) start) trace
      (kernelSettler hooks (closureCtx hooks program input) (.ofRoot .input) clocked start)
```

### (a), (a'), (b), accounting, (c), (c'), assembly

```lean
theorem erase_runs {hooks : Hooks} {ctx : Ctx} (completes : CompletionStops hooks ctx) {start : State}
    {trace : List Action} {outcome : Except Failure (State × Step.RunLog)}
    (run : MRuns hooks (anySched ctx) (initial ctx start) trace outcome) :
    Runs hooks ctx (Step.RunLog.record {} (.ofRoot .input)) start outcome ∨
      outcome = .error (.unsupported "closure-bound") ∧ ∃ trace' m, MReaches hooks (anySched ctx) (initial ctx start) trace' m ∧
        Stops hooks (anySched ctx) m

theorem kernel_moves {hooks : Hooks} {ctx : Ctx} (fixed : ∀ log s, Step.settleCtx ctx log s = ctx)
    (ordered : ctx.program.options.branchSchedule = .orderInvariant)
    {m m' : Metered} {a : Action} (picks : m.round = [] → Picks hooks ctx m.draining m.state)
    (moved : Moves hooks (kernelSched ctx) m a m') : Moves hooks (anySched ctx) m a m'

theorem kernel_runs {hooks : Hooks} {ctx : Ctx} (fixed : ∀ log s, Step.settleCtx ctx log s = ctx)
    (ordered : ctx.program.options.branchSchedule = .orderInvariant) {m₀ : Metered}
    (picks : PicksAlong hooks ctx m₀) {trace : List Action} {outcome : Except Failure (State × Step.RunLog)}
    (run : MRuns hooks (kernelSched ctx) m₀ trace outcome) : MRuns hooks (anySched ctx) m₀ trace outcome

theorem settle_metered (hooks : Hooks) (ctx : Ctx) (fuel work : Nat) (log : Step.RunLog) (state : State)
    (outcome : Except Failure (State × Step.RunLog)) :
    Step.settle hooks ctx fuel work log [] state = outcome ↔
      ∃ trace, MRuns hooks (kernelSched ctx)
        { draining := none, round := [], log, charges := [], fuel, work, state := { state with reporting := [] } } trace outcome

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
      ∃ trace, MRuns hooks (kernelSched ctx) (initial ctx start) trace outcome

theorem settle_bound_iff (hooks : Hooks) (ctx : Ctx) (fuel work : Nat) (log : Step.RunLog) (state : State) :
    Step.settle hooks ctx fuel work log [] state = .error (.unsupported "closure-bound") ↔
      let m₀ : Metered := { draining := none, round := [], log, charges := [], fuel, work, state := { state with reporting := [] } }
      (∃ trace m, MReaches hooks (kernelSched ctx) m₀ trace m ∧ Stops hooks (kernelSched ctx) m) ∨
        ∃ trace m, MReaches hooks (kernelSched ctx) m₀ trace m ∧ MFails hooks (kernelSched ctx) m (.unsupported "closure-bound")

theorem accounting {hooks : Hooks} {S : Sched} {m m' : Metered} {trace : List Action}
    (run : MReaches hooks S m trace m') :
    m'.charges.length = trace.length + m.charges.length ∧ m'.fuel + trace.length = m.fuel ∧
      m'.work + m'.charges.sum = m.work + m.charges.sum

theorem journal_count {hooks : Hooks} {good : Program → State → Prop} (contracted : Contracted hooks good)
    {program : Program} {input : Input} {clocked start left : State} {trace : List Action} {out : State × Step.RunLog}
    (attempt : Attempt hooks good program input clocked start)
    (run : MRuns hooks (anySched (closureCtx hooks program input)) (initial (closureCtx hooks program input) start) trace (.ok out))
    (committed : Step.orderJournal program.options.branchSchedule clocked (.ok out) = .ok left) :
    left.journal.length = actions trace + 1

theorem equal_length {hooks : Hooks} {good : Program → State → Prop} (agrees : ClosureAgrees hooks good)
    (completes : ∀ program input, CompletionStops hooks (closureCtx hooks program input))
    (contracted : Contracted hooks good) {program : Program} {input : Input} {clocked start left : State} {trace trace' : List Action}
    {out out' : State × Step.RunLog} (admitted : Admitted program) (attempt : Attempt hooks good program input clocked start)
    (run : MRuns hooks (anySched (closureCtx hooks program input)) (initial (closureCtx hooks program input) start) trace (.ok out))
    (run' : MRuns hooks (anySched (closureCtx hooks program input)) (initial (closureCtx hooks program input) start) trace' (.ok out'))
    (committed : Step.orderJournal program.options.branchSchedule clocked (.ok out) = .ok left) :
    actions trace = actions trace'

theorem fuel_stop_uniform {hooks : Hooks} {ctx : Ctx} {start : State} (bounded : RunBounded hooks ctx start)
    {trace : List Action} {m : Metered} (run : MReaches hooks (anySched ctx) (initial ctx start) trace m)
    (stops : Stops hooks (anySched ctx) m) (fuel : m.fuel = 0) :
    ∀ trace' out, ¬ MRuns hooks (anySched ctx) (initial ctx start) trace' (.ok out)

theorem kernelScheduled_of {hooks : Hooks} {good : Program → State → Prop} (metered : KernelMetered hooks good)
    (picks : ∀ program input clocked start, Admitted program → Attempt hooks good program input clocked start →
      PicksAlong hooks (closureCtx hooks program input) (initial (closureCtx hooks program input) start))
    (completes : ∀ program input, CompletionStops hooks (closureCtx hooks program input)) :
    KernelScheduled hooks good
```

Proof status in the sketch:

| Statement | Status |
|---|---|
| (a) `erase_runs`, with `erase_reaches`, `erase_fails` (a mid-round failure becomes `fireRound`'s failure) and `settled_complete` | Proved |
| (a') `kernel_moves`, `kernel_runs`, with `picks_lift` (`fire_of_picked`'s argument), `rest_lift`, `joinNext_lift` and `finishes_lift` | Proved |
| (b) `settle_sound` (settle ⇒ a kernel metered run), `kernel_functional` (the kernel relation is functional: unique pick, unique join, moves functional, four ends pairwise exclusive), and from them `settle_metered`, `settle_bound_iff` and `settler_metered` (through the existing `Laws.Step.settleFrom_settle`) | Proved. `settle_sound` uses `import all Kernel.Step` (see open question 1). |
| `accounting`, `fuel_stop_uniform` (from `RunBounded`) | Proved |
| `kernelScheduled_of`: `KernelScheduled` from `KernelMetered` + `PicksAlong` + `CompletionStops` | Proved |
| `equal_length`: from `ClosureAgrees` + `journal_count` + `erase_runs` | Proved over `journal_count` |
| `journal_count` | Open (`sorry`) |

### (c): the premise

Equal action count for complete runs follows from `ClosureAgrees` itself: K5b's settle-agreement result with the root's literal `SameCommit`. It is not the diamond. The steps:

1. `SameCommit` gives `journal.Perm`, so the two journals have equal length.
2. `journal_count`: a committing run journals `actions + 1` transitions. `microStep` inserts its own fresh key (`unit-key-reused` refuses a reused one), `Framing`'s `Framed` keeps every hook off `transitions`, `byRun` lists each transition once, and `compact` maps the journal.

The extra premises are `CompletionStops` and `Contracted`. Both are existing contract premises (`Picks.completes`, `settleFrom_settle`'s).

Same work is false and is not claimed. Take a Parallel split into a None End branch and a User Task branch, and let `e` be the entry count where the split rests. One order charges `e + (e − 1)`, the other `e + (e + 1)`. `WorkAgrees` is stated only to be refuted. This is KD8 finding 1: the work stop stays the one schedule-dependent exception, under the shared code.

`fuel_stop_uniform` (c′, "where one schedule stops on fuel, no schedule commits at the same bounds") needs `RunBounded`, the diamond's strong-confluence corollary. `ClosureAgrees` cannot give it, because a stopped run never commits, so `journal_count` never reaches it.

## Hub check ([hub census](https://github.com/mbackschat/bpmn-lean-experiment/blob/main/docs/kernel/ARCHITECTURE-SPEC.md#hub-census))

Verdict: no hub.

| Form | Finding |
|---|---|
| New case or field in a type consumed outside its owner | None. No State, IL, wire or law type changes. The new types `Metered`, `Action`, `Sched` and `Ends` live in `Kernel.Proofs.Concurrency.Metered` and are matched only there. Two new matchers on existing unguarded types: `unitOf` on `Step.Enabled`, beside the existing `ClosureUnit.names`, `Laws.Step.Picked` and `runEnabled`, so a new `Enabled` case would have one more Proofs site; and `cases` on `ClosureUnit` in its own Proofs module. `InstanceStatus` (guarded, owner `Laws.State`) is only compared as a Prop, as `Concurrency.lean` does. `Signal` and `Token` are never split: they are bound as variables inside `Enabled` patterns, and no alternative names their constructors. |
| New obligation per hook | None. Premises used: `Picks` (as `PicksAlong`), `Picks.completes` (as `CompletionStops`), and `settleFrom_settle`'s contract including `Framing` (as `Contracted`). All exist. `journal_count` reads `Framed`'s transitions clause, which the contract already carries. |
| Premise discharged as impossible, made possible | None. The executable is unchanged, and no state component changes what it holds at a commit or quiet point. |
| Fact keyed on a producer's arguments | None. The meter reads `State.entryCount`, a State function, not a producer's fact. |
| Check-first pass | No runtime check is added or newly reached (no executable change), so no invariant-check register rows. H6: no shared fact made false. Identities unchanged. |

The census tool and the narrow dispatch scan were not run. The design touches no repository module, so the census delta against the base is empty, and the sketch is not a built module the scan can import. Both run when the module lands.

Placement:

- **Step:** nothing.
- **Laws.Step:** one unfolding lemma, `settle_eq` (see open question 1).
- **Proofs.Concurrency.Metered:** everything else, with `CapacityStop` and `KernelScheduled` used by the main-theorem module (`EqualFinal`).

## Price

Measured, spike quality, on this machine's wall clock (each figure includes elaboration rounds; the factor to production quality is unmeasured, PLAN's ×2.5 applies):

| Item | Wall time | Rounds | Lines |
|---|---|---|---|
| (a) whole | 9 min 10 s (about 3 min of it waiting on another process's `lake build` in run-owner) | 6 | ~150 |
| `accounting` + `fuel_stop_uniform` | about 1 min | 1 | — |
| (b) `settle_sound` | about 3 min | 4 | ~190 |
| (b) `kernel_functional` with the exclusivity lemmas | about 2.5 min | 4 | ~230 |
| (b) assemblies | — | 1 | — |
| (a′) | about 1.5 min | 3 | ~170 |
| (c) and (d) assemblies | — | 1 each | — |

The costliest lemma of (a)–(d), by measurement, is (b): about 420 lines, about 5.5 min. The costliest open lemma is `journal_count`: unmeasured, 1–4 h raw. It crosses three areas:

- `microStep`/`conclude`, through a transitions-insert law derived from `Framing` as `Laws.Step.Indexed`'s `recorded` derives it (Indexed.lean:128);
- the walk over metered moves;
- `orderJournal`'s length: `byRun` keeps length, `compact`'s `renameTouched` maps the journal (State/Rename.lean:455).

Remaining for a repository landing, unmeasured, raw:

| Item | Hours |
|---|---|
| `Laws.Step.settle_eq` | 0.5–1 |
| `journal_count` | 1–4 |
| Port of the sketch to house style (comments, names, guard scans) | 2–4 |
| Total, excluding the premises below | 3.5–9 (about 9–23 active at ×2.5) |

Routed but not added by this design:

- `PicksAlong` / `CompletionStops`: PLAN's `KernelScheduled` item, 6–10 h. This design needs `Picks` only where the kernel picks a unit (running, `round = []`); a round's joins lift unconditionally. That narrows "Picks restated for rounds of joins".
- `ClosureAgrees`: the main theorem.
- `RunBounded`: only if (c′) is wanted. Unmeasured, possibly costly: it crosses features through the diamond.

## Open questions

1. **Where `settle_sound` unfolds `Step.settle`.** Only `Laws.Step` may `import all Kernel.Step`.
   - Recommendation: add `Laws.Step.settle_eq`, an unfolding equation of `settle` proved by `rfl`, with `Laws.Step.enabledUnits_eq` as precedent. `settle_sound` then stays in Proofs, unchanged except `rw [Laws.Step.settle_eq]`.
   - Alternative: move `kernelSched`/`MRuns` into `Laws.Step` next to `Enters`/`EntryFails`, their natural home. That makes `Action` a Laws type, against the brief's placement.
2. **`settle_bound_iff`'s second disjunct**, a hook failing with the code `closure-bound`. A hook is a parameter, and dropping the disjunct needs a hook obligation (a hub) or a registry fact. Recommendation: keep it. The main theorem uses the functional (b), not the iff.
3. **(c′) in acceptance.** At signal granularity the one-step diamond fails: a draining batch disables other batches' heads (`enabledUnits`), so `RunBounded` needs the diamond at batch and round granularity. Recommendation: keep (c′) out of acceptance unless the diamond proof yields `RunBounded` directly. `CapacityStop`'s existential is honest without it.
4. **`PicksAlong` narrower than PLAN's wording.** Is it acceptable that `Picks` is required only between rounds at picked units? This design's `kernel_runs` needs nothing more. Recommendation: yes; re-price PLAN's `KernelScheduled` row once `PicksAlong` is attempted.
5. **A finished run's total work.** It is `m'.charges.sum + m'.state.entryCount`, because `MRuns.finished` is terminal and stores no metered state. Recommendation: no change unless a statement needs a finished run's work.
6. **Process note.** Every Lean call but one followed the bounded wait for an idle machine. One elaboration call (about 14:54) ran while another process's `scripts/lake.sh build Kernel.Fake` was running in run-owner: my `pgrep` printed it, but the call did not wait. The wrapper did not refuse, and elaboration succeeded.

## Root decisions (2026-12-20)

Root-verified: the sketch elaborates with one `sorry` (`journal_count`), and `#print axioms` shows `sorryAx` only under `equal_length`; `erase_runs`, `kernel_runs`, `settle_metered`, `settler_metered`, `settle_bound_iff`, `accounting`, `fuel_stop_uniform`, `kernelScheduled_of` and `kernel_functional` rest on `propext`, `Classical.choice` and `Quot.sound` only.

1. `settle` is unfolded by a `Laws.Step.settle_eq` proved by `rfl`, following `enabledUnits_eq`; the metered relation stays in `Kernel.Proofs.Concurrency.Metered` and only `Laws.Step` opens `Kernel.Step` (guard 5).
2. `settle_bound_iff` keeps its second disjunct (a unit failing with the same code); dropping it would need a hook obligation, a hub.
3. Revised after the third external review (M7, 2026-12-20): PLAN's K5b row exempts only the state-size work measure, so uniform fuel exhaustion is in acceptance, as `RunBounded` or the weaker result that where one schedule commits within fuel F no schedule stops on fuel at F (`equal_length` plus every metered prefix extending to a complete run), priced with the cross-batch diamond. Corrected after the fourth review (M10): a fuel stop is already a complete `MRuns`, so the weaker route needs genuine prefix progress, a strict extension of the stopped prefix by at least one charged action to an unmetered complete execution, to which the length comparison applies; `RunBounded` stays the calibration target until the weaker route shows a measured saving. Changing that promise needs an owner decision. The work stop stays existential (`CapacityStop`), because the work charge is schedule-dependent (a Parallel split into a None End and a User Task charges differently per order, KD8 finding 1).
4. `PicksAlong` needs `Picks` only where the kernel picks a unit between rounds; PLAN's `KernelScheduled` row is repriced with it.
5. The work of a finished run is not stored; no statement uses it.
