module

public import Kernel.Proofs.Concurrency.Metered
public import Kernel.Laws.Step.Opening

/-! # Proofs: step order never changes a result (P6, the statements of K5b's stage one)

`ClosuresAgree` is what K5b proves of the registered hooks: from where an attempted input's closure begins, if one
schedule commits, no schedule reaches a failing action or runs out of fuel, and each that settles commits the same
(`Agrees`). So a run returns that commit or its own refusal on the work bound (`Agrees.outcome`). `inputs_agree` and `histories_agree`
carry it to whole inputs and to whole histories, so they hold once it does. Two schedules are compared: the kernel's own
order, and any order at all of the units the closure relation enables, each kept for the whole closure (`Claimed`).

- **The programs** are a parameter, `domain`, so that no concurrency proof depends on the admission evaluator. K5b's stage one
  takes `Laws.AdmissionRegistry.StageOne`: every program admission accepts under `BranchSchedule.orderInvariant` in which no
  element compensates.
- **The order of the joins inside one round** is not varied: both schedules fire a round as `Step.readyJoins` lists it, while
  the test schedule `Schedule.choose` also draws that order. Nothing is claimed for such a draw.
- **Failing attempts** are covered as commit or refuse. Which failure is reported may depend on the order, since BPMN
  orders no concurrent failures. That some schedule commits is a premise, never a conclusion.
- **The work bound** is the one exception: it charges each unit the size of the state it runs on, which the order changes.
- **A committed state** is compared literally in everything a later input reads, and its journal and intents as multisets
  of whole entries (`SameCommit`).

A state's history enters only through `good`, an invariant of committed states. `histories_agree` compares two histories of
one program that both commit every input; it does not say that the second exists. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Agreement

open Kernel Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Metered

/-- The closure context of `input`, which under `orderInvariant` reads no before-state
(`Laws.Step.inputCtx_orderInvariant`). -/
abbrev closureCtx (hooks : Hooks) (program : Program) (input : Input) : Ctx := Laws.Step.inputCtx hooks program none input

/-- The schedules compared, one kept for a whole closure: any order of the enabled units, or the kernel's own. A run that
changes between them midway is none, and nothing claims anything about it. -/
def Claimed (ctx : Ctx) (schedule : Sched) : Prop := schedule = anySched ctx ∨ schedule = kernelSched ctx

/-- **Two commits agree**: equal in every field a later input reads, journals and intents as multisets. `State`'s maps are
extensional, so `=` is equality of content. -/
def SameCommit (left right : State) : Prop :=
  { left with journal := [], intents := [] } = { right with journal := [], intents := [] } ∧
    left.journal.Perm right.journal ∧ left.intents.Perm right.intents

/-- The run of the actions `trace` from `m` stopped on the work bound alone: fuel was left, an action was offered, and the
work left could not pay for the state it would run on. It speaks of that run, not of another of the same schedule. -/
def WorkStop (hooks : Hooks) (schedule : Sched) (m : Metered) (trace : List Action) : Prop :=
  ∃ m', MReaches hooks schedule m trace m' ∧ Stops hooks schedule m' ∧ 0 < m'.fuel

/-- **What a commit rules out and fixes**, for the closure that begins at `start` and committed `left` under some
schedule: whatever schedule runs, no reachable action fails, none is refused for want of fuel, and every run that settles
commits the same. -/
structure Agrees (hooks : Hooks) (program : Program) (ctx : Ctx) (clocked start left : State) (schedule : Sched) : Prop where
  succeeds : ∀ trace m failure, MReaches hooks schedule (initial ctx start) trace m → ¬ MFails hooks schedule m failure
  fuelled : ∀ trace m, MReaches hooks schedule (initial ctx start) trace m → Stops hooks schedule m → 0 < m.fuel
  same : ∀ trace settled, MRuns hooks schedule (initial ctx start) trace (.ok settled) →
    ∃ right, Laws.Step.closing program clocked (.ok settled) = .ok right ∧ SameCommit left right

/-- **The closures agree**: for a program of `domain`, from where an attempted input's closure begins, one schedule's commit
makes every schedule agree with it. -/
def ClosuresAgree (hooks : Hooks) (domain : Program → Prop) (good : Program → State → Prop) : Prop :=
  ∀ (program : Program) (before : Option State) (input : Input) (clocked start : State), domain program →
    (∀ state, before = some state → good program state) →
    Laws.Step.inputOpening hooks program before input = .ok (clocked, start) →
    ∀ (schedule schedule' : Sched), Claimed (closureCtx hooks program input) schedule →
      Claimed (closureCtx hooks program input) schedule' → ∀ (trace : List Action) (settled : State × Step.RunLog) (left : State),
        MRuns hooks schedule (initial (closureCtx hooks program input) start) trace (.ok settled) →
        Laws.Step.closing program clocked (.ok settled) = .ok left →
        Agrees hooks program (closureCtx hooks program input) clocked start left schedule'

/-- What a schedule that agrees returns: the same commit, or this very run's refusal on the work bound. -/
theorem Agrees.outcome {hooks : Hooks} {program : Program} {ctx : Ctx} {clocked start left : State} {schedule : Sched}
    (agrees : Agrees hooks program ctx clocked start left schedule) {trace : List Action}
    {outcome : Except Failure (State × Step.RunLog)} (run : MRuns hooks schedule (initial ctx start) trace outcome) :
    (outcome = .error (.unsupported "closure-bound") ∧ WorkStop hooks schedule (initial ctx start) trace) ∨
      ∃ right, Laws.Step.closing program clocked outcome = .ok right ∧ SameCommit left right := by
  cases outcome with
  | ok settled => exact .inr (agrees.same trace settled run)
  | error failure =>
    cases run with
    | failed reach fails => exact (agrees.succeeds _ _ _ reach fails).elim
    | stopped reach stops => exact .inl ⟨by trivial, _, reach, stops, agrees.fuelled _ _ reach stops⟩

/-- What `input` answers on `before` under `schedule` by the closure run `trace`: its opening's failure, which runs none, or
the commit of a complete run of its closure. -/
inductive Answers (hooks : Hooks) (program : Program) (before : Option State) (input : Input) (schedule : Sched) :
    List Action → Outcome → Prop where
  | refused {failure : Failure} : Laws.Step.inputOpening hooks program before input = .error failure →
      Answers hooks program before input schedule [] (.error failure)
  | settled {clocked start : State} {trace : List Action} {outcome : Except Failure (State × Step.RunLog)} :
      Laws.Step.inputOpening hooks program before input = .ok (clocked, start) →
      MRuns hooks schedule (initial (closureCtx hooks program input) start) trace outcome →
      Answers hooks program before input schedule trace (Laws.Step.closing program clocked outcome)

/-- The closure run `trace` of `input` stopped on the work bound alone. -/
def OutOfWork (hooks : Hooks) (program : Program) (before : Option State) (input : Input) (schedule : Sched)
    (trace : List Action) : Prop :=
  ∃ clocked start, Laws.Step.inputOpening hooks program before input = .ok (clocked, start) ∧
    WorkStop hooks schedule (initial (closureCtx hooks program input) start) trace

/-- A commit is a settled closure's. -/
theorem closing_ok {program : Program} {clocked after : State} {outcome : Except Failure (State × Step.RunLog)}
    (closed : Laws.Step.closing program clocked outcome = .ok after) : ∃ settled, outcome = .ok settled := by
  cases outcome with
  | ok settled => exists settled
  | error failure => rw [Laws.Step.closing_error] at closed; cases closed

/-- **Whole inputs agree**: where one schedule commits an input, what any run of any schedule answers is the same commit or
its own refusal on the work bound. -/
theorem inputs_agree {hooks : Hooks} {domain : Program → Prop} {good : Program → State → Prop}
    (agree : ClosuresAgree hooks domain good)
    {program : Program} {before : Option State} {input : Input} (stage : domain program)
    (held : ∀ state, before = some state → good program state) {schedule schedule' : Sched}
    (claimed : Claimed (closureCtx hooks program input) schedule) (claimed' : Claimed (closureCtx hooks program input) schedule')
    {trace trace' : List Action} {left : State} {outcome : Outcome} (one : Answers hooks program before input schedule trace (.ok left))
    (other : Answers hooks program before input schedule' trace' outcome) :
    (outcome = .error (.unsupported "closure-bound") ∧ OutOfWork hooks program before input schedule' trace') ∨
      ∃ right, outcome = .ok right ∧ SameCommit left right := by
  generalize same : (.ok left : Outcome) = answer at one
  cases one with
  | refused => cases same
  | @settled clocked start trace settled opened run =>
    obtain ⟨settled, rfl⟩ := closing_ok same.symm
    cases other with
    | refused refused => rw [opened] at refused; cases refused
    | @settled clocked' start' trace' outcome opened' run' =>
      rw [opened] at opened'
      cases opened'
      rcases (agree program before input clocked start stage held opened schedule schedule' claimed claimed' _ settled left run
        same.symm).outcome run' with ⟨rfl, stopped⟩ | agreed
      · exact .inl ⟨Laws.Step.closing_error, clocked, start, opened, stopped⟩
      · exact .inr agreed

/-- **An input reads nothing two agreeing commits differ in.** -/
theorem opening_same {hooks : Hooks} {program : Program} (invariant : program.options.branchSchedule = .orderInvariant)
    {left right : State} (same : SameCommit left right) (input : Input) :
    Laws.Step.inputOpening hooks program (some left) input = Laws.Step.inputOpening hooks program (some right) input := by
  obtain ⟨durable, -, -⟩ := same
  have fresh : Laws.Step.refreshed left = Laws.Step.refreshed right := by
    have := congrArg Laws.Step.refreshed durable
    exact this
  have status : left.status = right.status := by
    have := congrArg State.status durable
    exact this
  have running : ∀ ctx transition, Laws.Step.runningOpening hooks ctx input transition left =
      Laws.Step.runningOpening hooks ctx input transition right := fun ctx transition => by
    unfold Laws.Step.runningOpening; rw [fresh, status]
  unfold Laws.Step.inputOpening
  rw [Laws.Step.inputCtx_orderInvariant invariant, Laws.Step.inputCtx_orderInvariant (before := some right) invariant]
  cases input with
  | start | cancelInstance => rfl
  | command | deliver | timerFire | effectResult => exact running _ _

/-- The inputs `inputs` committed one after another from `before`, each under a schedule of its own, leave `last`. -/
inductive History (hooks : Hooks) (program : Program) : Option State → List Input → Option State → Prop where
  | nil (state : Option State) : History hooks program state [] state
  | step {before : Option State} {input : Input} {schedule : Sched} {trace : List Action} {after : State} {inputs : List Input} {last : Option State} :
      Claimed (closureCtx hooks program input) schedule → Answers hooks program before input schedule trace (.ok after) →
      History hooks program (some after) inputs last → History hooks program before (input :: inputs) last

/-- What an input answers on two agreeing commits is the same. -/
theorem answers_same {hooks : Hooks} {program : Program} (invariant : program.options.branchSchedule = .orderInvariant)
    {left right : State} (same : SameCommit left right) {input : Input} {schedule : Sched} {trace : List Action} {outcome : Outcome}
    (answers : Answers hooks program (some left) input schedule trace outcome) :
    Answers hooks program (some right) input schedule trace outcome := by
  cases answers with
  | refused refused => exact .refused ((opening_same invariant same input).symm.trans refused)
  | settled opened run => exact .settled ((opening_same invariant same input).symm.trans opened) run

theorem SameCommit.symm {left right : State} (same : SameCommit left right) : SameCommit right left :=
  ⟨same.1.symm, same.2.1.symm, same.2.2.symm⟩

/-- **Whole histories agree**: the same inputs, each committed under any schedule, leave the same state. No exception
remains, since a run that stopped on the work bound commits nothing. -/
theorem histories_agree {hooks : Hooks} {domain : Program → Prop} {good : Program → State → Prop}
    (agree : ClosuresAgree hooks domain good) {program : Program}
    (stage : domain program) (invariant : program.options.branchSchedule = .orderInvariant)
    (kept : ∀ before input schedule trace after, (∀ state, before = some state → good program state) →
      Claimed (closureCtx hooks program input) schedule → Answers hooks program before input schedule trace (.ok after) →
        good program after)
    {before : Option State} {inputs : List Input} {left : Option State} (one : History hooks program before inputs left) :
    ∀ {before' right : Option State}, (∀ state, before = some state → good program state) →
      (before = before' ∨ ∃ s t, before = some s ∧ before' = some t ∧ SameCommit s t) →
      History hooks program before' inputs right → left = right ∨ ∃ s t, left = some s ∧ right = some t ∧ SameCommit s t := by
  induction one with
  | nil state => intro before' right _ start other; cases other; exact start
  | step claimed answers _ ih =>
    intro before' right held start other
    cases other with
    | step claimed' answers' rest' =>
      have answers' := show Answers hooks program _ _ _ _ _ from by
        rcases start with rfl | ⟨s, t, rest⟩
        · exact answers'
        · obtain ⟨rfl, rfl, same⟩ := rest
          exact answers_same invariant same.symm answers'
      rcases inputs_agree agree stage held claimed claimed' answers answers' with ⟨failed, _⟩ | ⟨_, committed, same⟩
      · cases failed
      · cases committed
        exact ih (fun state named => by cases named; exact kept _ _ _ _ _ held claimed answers) (.inr ⟨_, _, rfl, rfl, same⟩) rest'

end Kernel.Proofs.Concurrency.Agreement
