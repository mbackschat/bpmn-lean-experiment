module

public import Kernel.Proofs.Concurrency.Metered
public import Kernel.Laws.Step.Opening
public import Kernel.Laws.AdmissionRegistry

/-! # Proofs: step order never changes a result (P6, the statements of K5b's stage one)

`ClosuresAgree` is what K5b proves of the registered hooks: from where an attempted input's closure begins, if one
schedule commits, every schedule commits the same, or stops on the work bound alone. `inputs_agree` and `histories_agree`
carry it to whole inputs and to whole histories, so they hold once it does. Two schedules are compared: the kernel's own
order, and any order at all of the units the closure relation enables, each kept for the whole closure (`Claimed`).

- **The domain** is every program admission accepts under `BranchSchedule.orderInvariant` in which no element compensates
  (`StageOne`): no Compensation throw, no Cancel End, and no raise where the profile compensates on an Error exit.
- **Failing attempts** are covered as commit or refuse: where one schedule fails, none commits, but for the work bound.
  Which failure is reported may depend on the order, since BPMN orders no concurrent failures.
- **The fuel bound** is no exception: a schedule that commits shows that none stops on fuel. **The work bound** is one:
  it charges each unit the size of the state it runs on, which the order changes.
- **A committed state** is compared literally in everything a later input reads, and its journal and intents as multisets
  of whole entries (`SameCommit`).

A state's history enters only through `good`, an invariant of committed states, never through a run of one fixed program,
so extending a program needs no new statement. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Agreement

open Kernel Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Metered

/-- The programs of K5b's stage one: admitted under `orderInvariant`, no element compensating. -/
structure StageOne (program : Program) : Prop where
  admitted : AdmissionRegistry.admit program = none
  invariant : program.options.branchSchedule = .orderInvariant
  uncompensated : ∀ element ∈ program.elements, ¬ Laws.Flow.Compensates program element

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

/-- A run from `m` stopped on the work bound alone: fuel was left, an action was offered, and the work left could not pay
for the state it would run on. -/
def WorkStop (hooks : Hooks) (schedule : Sched) (m : Metered) : Prop :=
  ∃ trace m', MReaches hooks schedule m trace m' ∧ Stops hooks schedule m' ∧ 0 < m'.fuel

/-- **K5b's stage one**: from where an attempted input's closure begins, a schedule that commits makes every schedule
commit the same or stop on the work bound. -/
def ClosuresAgree (hooks : Hooks) (good : Program → State → Prop) : Prop :=
  ∀ (program : Program) (before : Option State) (input : Input) (clocked start : State), StageOne program →
    (∀ state, before = some state → good program state) →
    Laws.Step.opening hooks program before input = .ok (clocked, start) →
    ∀ (schedule schedule' : Sched), Claimed (closureCtx hooks program input) schedule →
      Claimed (closureCtx hooks program input) schedule' →
      ∀ (trace trace' : List Action) (settled : State × Step.RunLog) (outcome : Except Failure (State × Step.RunLog)) (left : State),
        MRuns hooks schedule (initial (closureCtx hooks program input) start) trace (.ok settled) →
        MRuns hooks schedule' (initial (closureCtx hooks program input) start) trace' outcome →
        Laws.Step.closing program clocked (.ok settled) = .ok left →
        (outcome = .error (.unsupported "closure-bound") ∧
            WorkStop hooks schedule' (initial (closureCtx hooks program input) start)) ∨
          ∃ right, Laws.Step.closing program clocked outcome = .ok right ∧ SameCommit left right

/-- What `input` answers on `before` under `schedule`: its opening's failure, or the commit of a complete run of its
closure. -/
inductive Answers (hooks : Hooks) (program : Program) (before : Option State) (input : Input) (schedule : Sched) : Outcome → Prop where
  | refused {failure : Failure} : Laws.Step.opening hooks program before input = .error failure →
      Answers hooks program before input schedule (.error failure)
  | settled {clocked start : State} {trace : List Action} {outcome : Except Failure (State × Step.RunLog)} :
      Laws.Step.opening hooks program before input = .ok (clocked, start) →
      MRuns hooks schedule (initial (closureCtx hooks program input) start) trace outcome →
      Answers hooks program before input schedule (Laws.Step.closing program clocked outcome)

/-- `input` stopped on the work bound alone under `schedule`. -/
def OutOfWork (hooks : Hooks) (program : Program) (before : Option State) (input : Input) (schedule : Sched) : Prop :=
  ∃ clocked start, Laws.Step.opening hooks program before input = .ok (clocked, start) ∧
    WorkStop hooks schedule (initial (closureCtx hooks program input) start)

/-- A commit is a settled closure's. -/
theorem closing_ok {program : Program} {clocked after : State} {outcome : Except Failure (State × Step.RunLog)}
    (closed : Laws.Step.closing program clocked outcome = .ok after) : ∃ settled, outcome = .ok settled := by
  cases outcome with
  | ok settled => exact ⟨settled, rfl⟩
  | error failure => rw [Laws.Step.closing_error] at closed; cases closed

/-- **Whole inputs agree**: where one schedule commits an input, what any run of any schedule answers is the same commit or
its own refusal on the work bound. -/
theorem inputs_agree {hooks : Hooks} {good : Program → State → Prop} (agree : ClosuresAgree hooks good)
    {program : Program} {before : Option State} {input : Input} (stage : StageOne program)
    (held : ∀ state, before = some state → good program state) {schedule schedule' : Sched}
    (claimed : Claimed (closureCtx hooks program input) schedule) (claimed' : Claimed (closureCtx hooks program input) schedule')
    {left : State} {outcome : Outcome} (one : Answers hooks program before input schedule (.ok left))
    (other : Answers hooks program before input schedule' outcome) :
    (outcome = .error (.unsupported "closure-bound") ∧ OutOfWork hooks program before input schedule') ∨ ∃ right, outcome = .ok right ∧ SameCommit left right := by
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
      rcases agree program before input clocked start stage held opened schedule schedule' claimed claimed' trace trace' settled
        outcome left run run' same.symm with ⟨rfl, stopped⟩ | agreed
      · exact .inl ⟨Laws.Step.closing_error, clocked, start, opened, stopped⟩
      · exact .inr agreed

/-- **An input reads nothing two agreeing commits differ in.** -/
theorem opening_same {hooks : Hooks} {program : Program} (invariant : program.options.branchSchedule = .orderInvariant)
    {left right : State} (same : SameCommit left right) (input : Input) :
    Laws.Step.opening hooks program (some left) input = Laws.Step.opening hooks program (some right) input := by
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
  unfold Laws.Step.opening
  rw [Laws.Step.inputCtx_orderInvariant invariant, Laws.Step.inputCtx_orderInvariant (before := some right) invariant]
  cases input with
  | start | cancelInstance => rfl
  | command | deliver | timerFire | effectResult => exact running _ _

/-- The inputs `inputs` committed one after another from `before`, each under a schedule of its own, leave `last`. -/
inductive History (hooks : Hooks) (program : Program) : Option State → List Input → Option State → Prop where
  | nil (state : Option State) : History hooks program state [] state
  | step {before : Option State} {input : Input} {schedule : Sched} {after : State} {inputs : List Input} {last : Option State} :
      Claimed (closureCtx hooks program input) schedule → Answers hooks program before input schedule (.ok after) →
      History hooks program (some after) inputs last → History hooks program before (input :: inputs) last

/-- What an input answers on two agreeing commits is the same. -/
theorem answers_same {hooks : Hooks} {program : Program} (invariant : program.options.branchSchedule = .orderInvariant)
    {left right : State} (same : SameCommit left right) {input : Input} {schedule : Sched} {outcome : Outcome}
    (answers : Answers hooks program (some left) input schedule outcome) : Answers hooks program (some right) input schedule outcome := by
  cases answers with
  | refused refused => exact .refused ((opening_same invariant same input).symm.trans refused)
  | settled opened run => exact .settled ((opening_same invariant same input).symm.trans opened) run

theorem SameCommit.symm {left right : State} (same : SameCommit left right) : SameCommit right left :=
  ⟨same.1.symm, same.2.1.symm, same.2.2.symm⟩

/-- **Whole histories agree**: the same inputs, each committed under any schedule, leave the same state. No exception
remains, since a run that stopped on the work bound commits nothing. -/
theorem histories_agree {hooks : Hooks} {good : Program → State → Prop} (agree : ClosuresAgree hooks good) {program : Program}
    (stage : StageOne program)
    (kept : ∀ before input schedule after, (∀ state, before = some state → good program state) →
      Claimed (closureCtx hooks program input) schedule → Answers hooks program before input schedule (.ok after) → good program after)
    {before : Option State} {inputs : List Input} {left : Option State} (one : History hooks program before inputs left) :
    ∀ {before' right : Option State}, (∀ state, before = some state → good program state) →
      (before = before' ∨ ∃ s t, before = some s ∧ before' = some t ∧ SameCommit s t) →
      History hooks program before' inputs right → left = right ∨ ∃ s t, left = some s ∧ right = some t ∧ SameCommit s t := by
  induction one with
  | nil state => intro before' right _ start other; cases other; exact start
  | @step before input schedule after inputs last claimed answers _ ih =>
    intro before' right held start other
    cases other with
    | @step _ _ schedule' after' _ _ claimed' answers' rest' =>
      have answers' : Answers hooks program before input schedule' (.ok after') := by
        rcases start with rfl | ⟨s, t, rfl, rfl, same⟩
        · exact answers'
        · exact answers_same stage.invariant same.symm answers'
      rcases inputs_agree agree stage held claimed claimed' answers answers' with ⟨failed, _⟩ | ⟨_, committed, same⟩
      · cases failed
      · cases committed
        exact ih (fun state named => by cases named; exact kept _ _ _ _ held claimed answers) (.inr ⟨_, _, rfl, rfl, same⟩) rest'

end Kernel.Proofs.Concurrency.Agreement
