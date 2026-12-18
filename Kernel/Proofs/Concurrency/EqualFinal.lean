module

public import Kernel.Proofs.Concurrency
public import Kernel.Proofs.Step.With
public import Kernel.Laws.AdmissionRegistry

/-! # Spike: P6's final statements (#344), over every settler of a whole input

The statements K5b proves, restated with the decisions of 2026-12-16 and 2026-12-17: a settler is one schedule when
what it returns is a complete run's outcome or a capacity stop (`Scheduled`), the kernel's own settler among them
(`KernelScheduled`, which replaces `SettleRuns`, its `Picks` and its failure half); the premise is admission
(`AdmissionRegistry.admit`), from which `Laws.Flow.Apart` follows; a state's history enters only through `good`, the
invariants the registered steps keep (2026-12-17: the registered invariants, `Laws.State.Committed`, `Laws.Step.Rested`),
in place of `Concurrency.Committed`; committed states agree literally on their durable
content and their journals and intents as multisets (`SameCommit`, replacing `Alike` and its two bijections); and the
failure side is stated per closure and, for a whole input, as commit-or-refuse (`InputAgrees`). Joins fire in rounds at
rest, so no offer is a schedule choice and no statement names one. Statement only: nothing here is proved, and nothing
executable imports this module. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Final

open Kernel Kernel.Proofs.Concurrency Kernel.Proofs.Step

/-- The admission premise (decided 2026-12-17): the program admission accepts, under `orderInvariant`. -/
def Admitted (program : Program) : Prop :=
  AdmissionRegistry.admit program = none ∧ program.options.branchSchedule = .orderInvariant

/-- Where the closure of `input` begins on `program`, with the arguments `stepWith` hands its settler: `clocked`, the
state the input's micro-step ran on, and `start`, the one it left. `OpensAttempt` with `good` in place of
`Concurrency.Committed` and `clocked` named. -/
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

/-- The closure context of `input`: under `orderInvariant` it reads no before-state (`Laws.Step.inputCtx_orderInvariant`). -/
abbrev closureCtx (hooks : Hooks) (program : Program) (input : Input) : Ctx := Laws.Step.inputCtx hooks program none input

/-- The run log a closure starts under. -/
abbrev inputLog : Step.RunLog := Step.RunLog.record {} (.ofRoot .input)

/-- A capacity stop: `closure-bound` where a run from the start reaches a state that is not complete. Its fuel half
rests on every complete run being as long (the one-step diamond's corollary), its work half on the work bound's
exemption (2026-12-08). -/
def CapacityStop (hooks : Hooks) (ctx : Ctx) (start : State) (outcome : Except Failure (State × Step.RunLog)) : Prop :=
  outcome = .error (.unsupported "closure-bound") ∧ ∃ draining log reached,
    Reaches hooks ctx none inputLog { start with reporting := [] } draining log reached ∧ ¬ Complete hooks ctx reached

/-- **A settler is one schedule**: on an admitted program, what it returns where an attempted input's closure begins is
the outcome of a complete run of the closure relation, or a capacity stop. -/
def Scheduled (hooks : Hooks) (good : Program → State → Prop) (settler : Settler) : Prop :=
  ∀ program input clocked start, Admitted program → Attempt hooks good program input clocked start →
    Runs hooks (closureCtx hooks program input) inputLog start (settler (closureCtx hooks program input) (.ofRoot .input) clocked start) ∨
      CapacityStop hooks (closureCtx hooks program input) start (settler (closureCtx hooks program input) (.ofRoot .input) clocked start)

/-- **The kernel's order is one schedule** (replaces `SettleRuns`: its commit half, its failure half and `Picks`). -/
def KernelScheduled (hooks : Hooks) (good : Program → State → Prop) : Prop := Scheduled hooks good (kernelSettler hooks)

/-- **Two commits agree literally**: equal durable content, journals and intents equal as multisets of whole entries.
`State`'s maps are `Std.ExtTreeMap`, so `=` is equality of content. -/
def SameCommit (left right : State) : Prop :=
  { left with journal := [], intents := [] } = { right with journal := [], intents := [] } ∧
    left.journal.Perm right.journal ∧ left.intents.Perm right.intents

/-- A refusal that claims nothing about the model: `unsupported`, a host request, or an invariant failure. -/
def Refused (failure : Failure) : Prop :=
  (∃ code, failure = .unsupported code) ∨ (∃ code, failure = .semanticFailure .invariant code) ∨
    ∃ request, failure = .request request

/-- **The closure's schedules agree**: from where an attempted input's closure begins, if one complete run commits,
every complete run commits, and the two commit the same (`SameCommit`, after `Step.orderJournal`). -/
def ClosureAgrees (hooks : Hooks) (good : Program → State → Prop) : Prop :=
  ∀ (program : Program) (input : Input) (clocked start left : State) (committed : State × Step.RunLog)
    (outcome : Except Failure (State × Step.RunLog)), Admitted program → Attempt hooks good program input clocked start →
    Runs hooks (closureCtx hooks program input) inputLog start (.ok committed) →
    Runs hooks (closureCtx hooks program input) inputLog start outcome →
    Step.orderJournal program.options.branchSchedule clocked (.ok committed) = .ok left →
    ∃ other right, outcome = .ok other ∧ Step.orderJournal program.options.branchSchedule clocked (.ok other) = .ok right ∧
      SameCommit left right

/-- **A whole input's schedules agree** (the failure side found false for a whole input, restated 2026-12-16): of two
settlers that are schedules, where one commits the other commits the same or refuses (`Refused`),
so no two schedules commit different results. -/
def InputAgrees (hooks : Hooks) (good : Program → State → Prop) : Prop :=
  ∀ (settler settler' : Settler) (program : Program) (before : Option State) (input : Input) (after : State),
    Admitted program → (∀ state, before = some state → good program state) →
    Scheduled hooks good settler → Scheduled hooks good settler' →
    stepWith settler hooks program before input = .ok after →
    (∀ after', stepWith settler' hooks program before input = .ok after' → SameCommit after after') ∧
      ∀ failure, stepWith settler' hooks program before input = .error failure → Refused failure

end Kernel.Proofs.Concurrency.Final
