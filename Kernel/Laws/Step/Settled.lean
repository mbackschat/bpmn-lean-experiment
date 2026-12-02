module

public import Kernel.Laws.Step.OfferKept

/-! # Laws of the step function: the closure the indexes run is `Step.settle` (DC21)

`Step.settleIndexed` reads the closure's next token, next idle scope occurrence and next offer off the indexes its
settle record carries beside the run log (`TokenQueue`, `IdleRanked`, the arrivals' record, `OfferQueue`), and runs as
`Step.settle` from a state they cover (`settleIndexed_eq`), so `Step.settleFrom` commits what `Step.settle` commits
(`settleFrom_settle`, `running_settles`). Nothing executable imports this module.
-/

public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step

section Walk

variable {hooks : Hooks} {inv : Program → State → Prop} {base : Program → State → Prop}

/-- The closure's indexes cover a state as they cover it with its reach reports emptied, which none reads. -/
theorem indexes_unreport {ctx : Ctx} {log : RunLog} {queue : TokenQueue} {idle : IdleRanked} {runs : ParkedIndex}
    {state : State} (indexed : Indexed log queue state)
    (idled : IdleIndexed ctx.program.options.branchSchedule log idle state)
    (exact : RunsExact ctx.program.options.branchSchedule log runs state) :
    Indexed log queue { state with reporting := [] } ∧
      IdleIndexed ctx.program.options.branchSchedule log idle { state with reporting := [] } ∧
      RunsExact ctx.program.options.branchSchedule log runs { state with reporting := [] } :=
  ⟨⟨indexed.placed, indexed.covers, indexed.ran⟩, ⟨idled.covered, idled.journalled, idled.below, idled.distinct⟩,
    exact.unreport⟩

/-- `Step.settleIndexed` runs as `Step.settle` from a state that reports nothing and that the token schedule index, the
idle index, the settle record and the offer queue cover, between micro-steps that leave no running batch, for hooks that
keep `inv` and, beside it, queue no token outside the running batch, report what they may leave idle, the arrivals whose
parking they change and what a parked join's offer reads, and refuse offers only by what they read (`Framing`). -/
theorem settleIndexed_eq (contract : HookContract hooks inv) (phases : ClosurePhases inv) (facts : StateFacts)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks base)
    (based : ∀ program s, inv program s → base program s) {ctx : Ctx} :
    ∀ (fuel work : Nat) (log : RunLog) (queue : TokenQueue) (idle : IdleRanked) (runs : ParkedIndex)
      (offers : OfferQueue) (state : State),
      inv ctx.program state → Between state → state.batchSignals = [] → Unreported state → Indexed log queue state →
      IdleIndexed ctx.program.options.branchSchedule log idle state →
      RunsExact ctx.program.options.branchSchedule log runs state →
      OffersCover hooks (settleCtx ctx log state) log state offers →
      settleIndexed hooks ctx fuel work log queue idle runs offers state = settle hooks ctx fuel work log state :=
  fun fuel work log queue idle runs offers state holds between unbatched unreported indexed idled exact cover =>
    settleIndexed_eq_of (fun log queue idle runs offers state =>
        Unreported state ∧ ((inv ctx.program state ∧ Between state) ∧ state.batchSignals = []) ∧ Indexed log queue state ∧
        IdleIndexed ctx.program.options.branchSchedule log idle state ∧
        RunsExact ctx.program.options.branchSchedule log runs state ∧
        OffersCover hooks (settleCtx ctx log state) log state offers)
      (fun _ _ _ _ _ _ related => related.1)
      (fun _ _ _ _ _ _ related => related.2.2.2.2.1.agree)
      (fun _ _ _ _ _ _ related _ =>
        have read := nextIndexed_indexed (hooks := hooks) (ctx := ctx)
          (framing.formed _ _ (based _ _ related.2.1.1.1)).distinct.scopesKeyed related.2.2.1 related.2.2.2.1
        ⟨read.1, related.1, related.2.1, read.2.1, read.2.2, related.2.2.2.2⟩)
      (fun _ _ _ _ _ _ related _ =>
        have read := idleIndexed_indexed (hooks := hooks) (ctx := ctx) (framing.formed _ _ (based _ _ related.2.1.1.1))
          related.2.1.1.2 related.2.2.2.1
        ⟨read.1, related.1, related.2.1, related.2.2.1, read.2, related.2.2.2.2⟩)
      (fun _ _ _ _ _ _ related _ =>
        have read := reofferIndexed_eq (hooks := hooks)
          (tagged_of_covers (framing.formed _ _ (based _ _ related.2.1.1.1)).parkedIndexed) rfl related.2.2.2.2.2
        ⟨read.1, related.1, related.2.1, related.2.2.1, related.2.2.2.1, related.2.2.2.2.1, read.2⟩)
      (fun _ _ _ _ _ _ _ _ related step =>
        have exact := closureStep_runsExact contract phases facts pipeline framing based related.2.1.1.1 related.2.1.1.2
          related.2.2.1 related.2.2.2.1 related.2.2.2.2.1 step
        have carried := closureStep_carries contract phases facts pipeline framing based related.2.1.1.1 related.2.1.1.2 step
        have unbatchedAfter := (closureStep_unbatched framing.queueUnbatched step).1
        have indexes := indexes_unreport
          (closureStep_indexed contract phases facts pipeline framing based related.2.1.1.1 related.2.1.1.2 related.2.2.1 step)
          (closureStep_idleIndexed contract phases facts pipeline framing based related.2.1.1.1 related.2.1.1.2
            related.2.2.1 related.2.2.2.1 step) exact
        have covers := closureStep_offersCover contract phases facts pipeline framing based related.2.1.1.1
          related.2.1.1.2 related.2.1.2 related.2.2.1 related.2.2.2.1 related.2.2.2.2.2 step
        ⟨rfl, ⟨⟨phases.unreport _ _ carried.1, carried.2.untabled, carried.2.seed⟩, unbatchedAfter⟩, indexes.1, indexes.2.1,
          indexes.2.2, by
            rw [exact.agree]
            exact offersCover_unreport framing.offers
              (tagged_of_covers (framing.formed _ _ (based _ _ carried.1)).parkedIndexed) unbatchedAfter covers⟩)
      fuel work log queue idle runs offers state
      ⟨unreported, ⟨⟨holds, between⟩, unbatched⟩, indexed, idled, exact, cover⟩

/-- What `Step.settleFrom` commits after a closure's first micro-step, from a state that queued no token, ran no
unit and reported every idle scope occurrence, is what `Step.settle` commits: the indexes it builds cover the queue and the idle scope occurrences
(`indexed_first`, `idleIndexed_first`), the offer queue marks every slot, and `settleIndexed_eq` from the state with the
unit's reach reports emptied, which `Step.settle` empties first (`settle_unreport`). -/
theorem settleFrom_settle (contract : HookContract hooks inv) (phases : ClosurePhases inv) (facts : StateFacts)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks base)
    (based : ∀ program s, inv program s → base program s) {ctx : Ctx} {unit : UnitKey} {cause : Cause}
    {element : Option ElementId} {owner : ScopeOccurrenceId} {body : State → Outcome} {start moved : State}
    {fuel work : Nat} (holds : inv ctx.program start) (between : Between start)
    (unqueued : start.queuedTokens = ∅ ∧ start.transitions = ∅ ∧ Laws.State.IdleTracked start)
    (byBody : ∀ (keep : Program → State → Prop), HookContract hooks keep → BodyPhases keep →
      keep ctx.program { start with issuing := unit, issueNext := 0 } →
      ∀ next, body { start with issuing := unit, issueNext := 0 } = .ok next → keep ctx.program next)
    (stepped : microStep hooks ctx unit cause element owner body start = .ok moved) :
    settleFrom hooks ctx fuel work (RunLog.record {} unit) moved = settle hooks ctx fuel work (RunLog.record {} unit) moved := by
  have movedHolds := microStep_carries contract phases pipeline framing based holds between byBody stepped
  rw [settleFrom_eq, ← settle_unreport]
  have queued := microStep_queued contract phases pipeline framing based holds between byBody stepped
  have indexes := indexes_unreport (ctx := ctx) (indexed_first unqueued.1 queued)
    (idleIndexed_first unqueued.2.1 queued (framing.formed _ _ (based _ _ movedHolds.1)).distinct.scopesKeyed unqueued.2.2)
    (runsExact_first (framing.formed _ _ (based _ _ holds)) between unqueued.2.1
      (microStep_parked contract phases pipeline framing based holds between byBody stepped))
  exact settleIndexed_eq contract phases facts pipeline framing based _ _ _ _ _ _ _ _
    (phases.unreport _ _ movedHolds.1) ⟨movedHolds.2.untabled, movedHolds.2.seed⟩
    (microStep_unbatched framing.queueUnbatched stepped).1 rfl indexes.1 indexes.2.1 indexes.2.2 (Or.inl rfl)

/-- `Step.settleFrom` settles as `Step.settle` after an input's transition, from a state that keeps `inv`, queues no
token and reports every idle scope occurrence: what a walk generic in its hooks takes as a premise where it reads the closure through `Step.settle`. -/
abbrev SettlesFrom (hooks : Hooks) (inv : Program → State → Prop) : Prop :=
  ∀ (ctx : Ctx) (unit : UnitKey) (cause : Cause) (transition : State → Outcome) (start moved : State) (fuel work : Nat),
    RunsTransition hooks ctx transition → inv ctx.program start → Between start →
    start.queuedTokens = ∅ ∧ start.transitions = ∅ ∧ Laws.State.IdleTracked start →
    microStep hooks ctx unit cause none State.root transition start = .ok moved →
    settleFrom hooks ctx fuel work (RunLog.record {} unit) moved = settle hooks ctx fuel work (RunLog.record {} unit) moved

theorem settlesFrom_of (contract : HookContract hooks inv) (phases : ClosurePhases inv) (facts : StateFacts)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks base)
    (based : ∀ program s, inv program s → base program s) : SettlesFrom hooks inv :=
  fun _ _ _ _ _ _ _ _ runs holds between unqueued stepped =>
    settleFrom_settle contract phases facts pipeline framing based holds between unqueued
      (fun _ keeps keepPhases kept _ transitioned => transition_keeps keeps keepPhases runs kept transitioned) stepped

/-- `Step.step` on a running instance settles in a state that keeps `inv` of the program it runs, whose journal and
intents ordered by the run log (`Step.orderJournal`) are the committed state's, for hooks that keep their contract,
from a committed before-state whose input start keeps it. It needs no `Phases.runOrder`, so an invariant of the
closure's keyed content holds there. -/
theorem running_settles (contract : HookContract hooks inv) (phases : ClosurePhases inv) (facts : StateFacts)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks base)
    (based : ∀ program s, inv program s → base program s) {program : Program} {before : State} {input : Input}
    {after : State} (committed : Laws.State.Committed before)
    (holds : inv program { before with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := before.nextCompletion })
    (ran : step hooks program (some before) input = .ok after) :
    ∃ (start : State) (settled : State × RunLog), (inv program settled.1 ∧ Between settled.1) ∧
      orderJournal program.options.branchSchedule start (.ok settled) = .ok after := by
  rcases step_ok ran with ⟨_, _, fresh, _⟩ | ⟨_, _, runs, ran⟩
  · simp at fresh
  · obtain ⟨state, start, moved, rest⟩ := onRunning_ok ran
    obtain ⟨settled, present, _, rest⟩ := rest
    obtain ⟨clocked, stepped, settling, made⟩ := rest
    obtain rfl := Option.some.inj present
    have entered : inv (inputCtx hooks program input).program
        { before with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := before.nextCompletion } := by
      rw [inputCtx_program]
      exact holds
    have started := advanceClock_keeps phases.toBodyPhases entered clocked
    have between := advanceClock_between (reset_between committed) clocked
    rw [settleFrom_settle contract phases facts pipeline framing based started between (reset_unqueued committed clocked)
      (fun _ keeps keepPhases kept _ transitioned => transition_keeps keeps keepPhases runs kept transitioned) stepped]
      at settling
    have done := input_carries contract phases facts pipeline framing based runs started between stepped settling
    rw [inputCtx_program] at done made
    exact ⟨start, settled, done, made⟩

end Walk

end Kernel.Laws.Step
