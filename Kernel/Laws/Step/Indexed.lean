module

public import Kernel.Laws.Step.Keeps
public import Kernel.Laws.Step.Idle

/-! # Laws of the step function: the token schedule index and the idle index (DC21)

`Step.settleIndexed` reads the closure's next token off the token schedule index (`TokenQueue`) that its record
carries beside the run log, and runs as `Step.settle` from a state the index covers (`Laws.Step.settleIndexed_eq`), for
hooks that keep an invariant and, beside it, queue no token outside the running batch (`Framing`,
`Laws.State.QueuedFrom`).
The index's coherence is a settle invariant (`Indexed`), not a `WellFormed` law, since the order it keeps is the run
log's (DC4). The idle index (`IdleRanked`) is one too (`IdleIndexed`): each micro-step reports under its unit what it
may have left idle (`Laws.State.IdleReported`, `QueuedBy`), and a place keeps its rank since every fresh position's
unit ran. Nothing executable imports this module.
-/

public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step

/-- The token schedule index covers the closure's queued tokens under the run log `log`: each place is its unit's
under the log and reads a unit the log recorded, each queued token's place is there, and every unit the log recorded
holds a transition. -/
structure Indexed (log : RunLog) (queue : TokenQueue) (state : State) : Prop where
  placed : ∀ place ∈ queue.places, place = tokenPlace log place.unit ∧ orderUnit place.unit ∈ log.positions
  covers : ∀ unit ∈ state.queuedTokens, tokenPlace log unit ∈ queue.places
  ran : ∀ unit ∈ log.positions, unit ∈ state.transitions

theorem Indexed.covered {log : RunLog} {queue : TokenQueue} {state : State} (indexed : Indexed log queue state) :
    Covers log queue.places state.queuedTokens :=
  ⟨fun place inside => (indexed.placed place inside).1, indexed.covers⟩

/-- The idle index covers the closure's idle scope occurrences under the run log `log` (`IdleCovered`): every unit
that holds a transition the log recorded, at a position no other recorded unit holds, so every fresh position's unit
ran and keeps its rank (`IdleIndexed.logged`). -/
structure IdleIndexed (schedule : BranchSchedule) (log : RunLog) (idle : IdleRanked) (state : State) : Prop where
  covered : IdleCovered schedule log state idle.places
  journalled : ∀ unit, state.transitions.contains unit = true → unit ∈ log.positions
  below : ∀ unit ∈ log.positions, log.runPosition unit < log.positions.size
  distinct : ∀ u ∈ log.positions, ∀ v ∈ log.positions, log.runPosition u = log.runPosition v → u = v

/-- Between micro-steps every fresh position of a well-formed state is a unit's the log recorded: the issue table holds
it, under a unit that ran, since none is the issuer's. -/
theorem IdleIndexed.logged {schedule : BranchSchedule} {log : RunLog} {idle : IdleRanked} {state : State}
    {program : Program} (indexed : IdleIndexed schedule log idle state) (formed : Laws.State.WellFormed program state)
    (between : Between state) : ∀ entry ∈ state.scopes, ∀ u i, entry.position = .fresh u i → u ∈ log.positions :=
  fun entry member u i fresh => by
    have issued := formed.issued.positions entry member u i fresh
    rcases formed.issuer.ran u i _ issued with ran | issuing
    · exact indexed.journalled u ran
    · rw [issuing, between.untabled i] at issued
      cases issued

/-- The indexes' read of the next token is `Step.nextToken`'s, and leaves indexes that cover the queue and the idle
scope occurrences. -/
theorem nextIndexed_indexed {hooks : Hooks} {ctx : Ctx} {log : RunLog} {queue : TokenQueue} {idle : IdleRanked}
    {state : State} (keyed : Laws.State.ScopesKeyed state.scopeMap) (indexed : Indexed log queue state)
    (idled : IdleIndexed ctx.program.options.branchSchedule log idle state) :
    (nextIndexed hooks ctx log queue idle state).1 = nextToken hooks ctx log state ∧
      Indexed log (nextIndexed hooks ctx log queue idle state).2.1 state ∧
      IdleIndexed ctx.program.options.branchSchedule log (nextIndexed hooks ctx log queue idle state).2.2 state := by
  have read := fun newest => next_eq (queue := queue) newest indexed.covered
  have keep : ∀ newest, Indexed log (queue.next state.queuedTokens newest).2 state := fun newest =>
    ⟨fun place inside => indexed.placed place ((read newest).2.2 place inside), (read newest).2.1.covers, indexed.ran⟩
  obtain ⟨ready, covers⟩ := idleIndexed_isSome (hooks := hooks) (ctx := ctx) keyed idled.covered
  have idleKept : IdleIndexed ctx.program.options.branchSchedule log (idleIndexed hooks ctx log idle state).2 state :=
    ⟨covers, idled.journalled, idled.below, idled.distinct⟩
  rw [nextIndexed_eq, nextToken_eq]
  split
  · exact ⟨(read false).1, keep false, idled⟩
  · rw [← ready]
    split
    · exact ⟨rfl, indexed, idleKept⟩
    · exact ⟨(read true).1, keep true, idleKept⟩

/-- The idle index's read of the next idle scope occurrence under the closure's order of units is `Step.idleScope?`'s,
and leaves an index that covers the idle scope occurrences. -/
theorem idleIndexed_indexed {hooks : Hooks} {ctx : Ctx} {log : RunLog} {idle : IdleRanked} {state : State}
    {program : Program} (formed : Laws.State.WellFormed program state) (between : Between state)
    (indexed : IdleIndexed ctx.program.options.branchSchedule log idle state) :
    (idleIndexed hooks (settleCtx ctx log state) log idle state).1 = idleScope? hooks (settleCtx ctx log state) state ∧
      IdleIndexed ctx.program.options.branchSchedule log (idleIndexed hooks (settleCtx ctx log state) log idle state).2 state :=
  have read := idleIndexed_spec (hooks := hooks) (ctx := settleCtx ctx log state) formed.distinct.scopesKeyed indexed.covered
    (indexed.logged formed between) indexed.distinct rfl
  ⟨read.1, read.2, indexed.journalled, indexed.below, indexed.distinct⟩

/-- Inserting the tokens of a batch under a unit's keys adds exactly those keys. -/
private theorem mem_foldl_insert (unit : UnitKey) :
    ∀ (entries : List (Token × Nat)) (queued : TreeMap UnitKey Token compare) (key : UnitKey),
      key ∈ entries.foldl (fun queued (token, index) => queued.insert (unit.tokenUnit index) token) queued ↔
        key ∈ queued ∨ ∃ entry ∈ entries, key = unit.tokenUnit entry.2
  | [], _, _ => by simp only [List.foldl_nil, List.not_mem_nil, false_and, exists_false, or_false]
  | (token, index) :: rest, queued, key => by
    rw [List.foldl_cons, mem_foldl_insert unit rest, Std.ExtTreeMap.mem_insert]
    constructor
    · rintro ((same | old) | ⟨entry, inside, rfl⟩)
      · exact .inr ⟨(token, index), List.mem_cons_self .., (Std.LawfulEqOrd.eq_of_compare same).symm⟩
      · exact .inl old
      · exact .inr ⟨entry, List.mem_cons_of_mem _ inside, rfl⟩
    · rintro (old | ⟨entry, inside, rfl⟩)
      · exact .inl (.inr old)
      · rcases List.mem_cons.mp inside with rfl | later
        · exact .inl (.inl Std.ReflCmp.compare_self)
        · exact .inr ⟨entry, later, rfl⟩

section Walk

variable {hooks : Hooks} {inv : Program → State → Prop} {base : Program → State → Prop}

/-- What a micro-step of the unit `unit` leaves queued and journalled: the tokens the state queued, less those it took
or removed, and the `count` tokens of its batch under `unit`'s keys; `unit`'s transition beside the state's; every
scope occurrence other than the root it holds idle idle before or reported under `unit`, and every report kept. -/
def QueuedBy (unit : UnitKey) (state after : State) : Prop :=
  ∃ count, ((∀ i < count, after.queuedTokens.contains (unit.tokenUnit i) = true) ∧
      ∀ key ∈ after.queuedTokens, key ∈ state.queuedTokens ∨ ∃ i < count, key = unit.tokenUnit i) ∧
    ((∀ key ∈ state.transitions, key ∈ after.transitions) ∧ unit ∈ after.transitions ∧
      ∀ key ∈ after.transitions, key ∈ state.transitions ∨ key = unit) ∧
    (∀ entry ∈ after.scopes, entry.id ≠ State.root → after.idle entry.id = true →
      (entry ∈ state.scopes ∧ state.idle entry.id = true) ∨ entry.id ∈ after.idled.getD unit ∅) ∧
    ∀ u x, x ∈ state.idled.getD u ∅ → x ∈ after.idled.getD u ∅

/-- A conclusion from a state the hooks framed since the body began at `state` leaves what `QueuedBy` says: the
journal and the hooks it runs keep what the body reported (`Laws.State.IdleReported`), and the reset of the issuer
keeps the reports. -/
theorem conclude_queued (framing : Framing hooks base) {ctx : Ctx} {unit : UnitKey} {cause : Cause}
    {element : Option ElementId} {owner : ScopeOccurrenceId} {state mid after : State}
    (framedMid : Framed base { state with issuing := unit, issueNext := 0 } ctx.program mid)
    (unrun : state.transitions.contains unit = false)
    (concluded : conclude hooks ctx unit cause element owner mid = .ok after) : QueuedBy unit state after := by
  obtain ⟨based', ⟨transitions, _⟩, queuedMid, ⟨idleMid, -⟩⟩ := framedMid
  obtain ⟨notified, written, grouped, ⟨notifying, writing, _, rfl⟩⟩ := conclude_ok concluded
  have fresh : mid.transitions.contains unit = false := by rw [transitions]; exact unrun
  let transition : Transition := ⟨cause, element, owner, mid.draft.started, mid.draft.ended, mid.draft.ready⟩
  have journalledBase := framing.phases.journal _ mid unit transition based' (Laws.State.getElem?_of_contains fresh)
    (by simp only [transition]) (by simp only [transition])
  have framedWritten := (framing.contract _).written _ _ _ _ (foldlM_keeps
    (fun _ _ _ kept ran => (framing.contract _).cancelled _ _ _ _ kept ran) _ _ _
    (⟨journalledBase, ⟨rfl, rfl⟩, fun _ inside => inside, .refl _, .refl _⟩ : Framed base
      { mid with transitions := mid.transitions.insert unit transition, offerRounds := mid.offerCounted unit, draft := {}, writes := [] } ctx.program
      { mid with transitions := mid.transitions.insert unit transition, offerRounds := mid.offerCounted unit, draft := {}, writes := [] }) notifying) writing
  obtain ⟨_, ⟨writtenTransitions, _⟩, queuedWritten, ⟨idleWritten, -⟩⟩ := framedWritten
  obtain ⟨queuedTransitions, _⟩ := framing.queueBatch written unit grouped
  have queued : (written.queueBatch unit grouped).queuedTokens = written.batchTokens.zipIdx.foldl
      (fun queued (token, index) => queued.insert (unit.tokenUnit index) token) written.queuedTokens := by
    rw [Laws.State.queueBatch_grouped_eq]
  have recorded : (written.queueBatch unit grouped).transitions = state.transitions.insert unit transition := by
    rw [queuedTransitions, writtenTransitions, transitions]
  have idleQueued := framing.queueIdle _ _ unit grouped ((idleMid.kept rfl rfl (.same rfl rfl)).trans
    (idleWritten.of_base rfl rfl rfl rfl))
  refine ⟨written.batchTokens.length, ⟨fun i below => ?_, fun key inside => ?_⟩, ⟨fun key inside => ?_, ?_,
    fun key inside => ?_⟩, fun entry member root idle => ?_, idleQueued.2.1⟩
  · show (written.queueBatch unit grouped).queuedTokens.contains _ = true
    rw [queued, ← Std.ExtTreeMap.mem_iff_contains, mem_foldl_insert]
    exact .inr ⟨(written.batchTokens[i], i), List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem below), rfl⟩
  · change key ∈ (written.queueBatch unit grouped).queuedTokens at inside
    rw [queued, mem_foldl_insert] at inside
    rcases inside with old | ⟨entry, member, rfl⟩
    · exact .inl (queuedMid key (queuedWritten key old))
    · exact .inr ⟨entry.2, (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp member)).1, rfl⟩
  · show key ∈ (written.queueBatch unit grouped).transitions
    rw [recorded, Std.ExtTreeMap.mem_insert]
    exact .inr inside
  · show unit ∈ (written.queueBatch unit grouped).transitions
    rw [recorded, Std.ExtTreeMap.mem_insert]
    exact .inl Std.ReflCmp.compare_self
  · change key ∈ (written.queueBatch unit grouped).transitions at inside
    rw [recorded, Std.ExtTreeMap.mem_insert] at inside
    rcases inside with same | old
    · exact .inr (Std.LawfulEqOrd.eq_of_compare same).symm
    · exact .inl old
  · exact (idleQueued.2.2 entry member root (by simpa only [Laws.State.idle_def] using idle)).imp
      (fun held => ⟨held.1, by simpa only [Laws.State.idle_def] using held.2⟩) id

/-- A closure micro-step leaves what `QueuedBy` says. -/
theorem closureStep_queued (contract : HookContract hooks inv) (phases : ClosurePhases inv) (facts : StateFacts)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks base)
    (based : ∀ program s, inv program s → base program s) {ctx : Ctx} {log : RunLog} {unit : UnitKey}
    {state after : State} (holds : inv ctx.program state) (between : Between state)
    (step : ClosureStep hooks ctx log unit state after) : QueuedBy unit state after := by
  obtain ⟨unrun, unseeded⟩ := closureStep_fresh step
  have framed : Framed base { state with issuing := unit, issueNext := 0 } ctx.program
      { state with issuing := unit, issueNext := 0 } :=
    ⟨framing.phases.enterUnit _ _ _ (based _ _ holds) unrun unseeded between.untabled, ⟨rfl, rfl⟩,
      fun _ inside => inside, .refl _, .refl _⟩
  obtain ⟨mid, _, _, ⟨_, ⟨_, framedMid⟩, concluded⟩⟩ := closureStep_concludes contract phases.toBodyPhases pipeline
    (framing.contract _) (framing.body _) (framing.pipeline _) facts
    (phases.enterUnit _ _ _ holds unrun unseeded between.untabled) framed step
  exact conclude_queued (ctx := settleCtx ctx log state) framing framedMid unrun concluded

/-- What a micro-step of the unit `unit` leaves of the parked arrivals (DC21): every report kept, and every arrival
parked as before or reported under `unit`. -/
@[expose] def ParkedSince (unit : UnitKey) (state after : State) : Prop :=
  (∀ u w, w ∈ state.slots.parkedBy.getD u [] → w ∈ after.slots.parkedBy.getD u []) ∧
    ∀ w : Parked, (w ∈ after.slots.parked ↔ w ∈ state.slots.parked) ∨ w ∈ after.slots.parkedBy.getD unit []

/-- A conclusion from a state the hooks framed since the body began at `state` leaves what `ParkedSince` says: the
journal and the hooks it runs keep what the body reported (`Laws.State.ParkedReported`), and queueing the batch and
the reset of the issuer park nothing. -/
theorem conclude_parked (framing : Framing hooks base) {ctx : Ctx} {unit : UnitKey} {cause : Cause}
    {element : Option ElementId} {owner : ScopeOccurrenceId} {state mid after : State}
    (framedMid : Framed base { state with issuing := unit, issueNext := 0 } ctx.program mid)
    (unrun : state.transitions.contains unit = false)
    (concluded : conclude hooks ctx unit cause element owner mid = .ok after) : ParkedSince unit state after := by
  obtain ⟨based', ⟨transitions, _⟩, -, ⟨-, ⟨parkedMid, -⟩⟩⟩ := framedMid
  obtain ⟨notified, written, grouped, ⟨notifying, writing, _, rfl⟩⟩ := conclude_ok concluded
  have fresh : mid.transitions.contains unit = false := by rw [transitions]; exact unrun
  let transition : Transition := ⟨cause, element, owner, mid.draft.started, mid.draft.ended, mid.draft.ready⟩
  have journalledBase := framing.phases.journal _ mid unit transition based' (Laws.State.getElem?_of_contains fresh)
    (by simp only [transition]) (by simp only [transition])
  have framedWritten := (framing.contract _).written _ _ _ _ (foldlM_keeps
    (fun _ _ _ kept ran => (framing.contract _).cancelled _ _ _ _ kept ran) _ _ _
    (⟨journalledBase, ⟨rfl, rfl⟩, fun _ inside => inside, .refl _, .refl _⟩ : Framed base
      { mid with transitions := mid.transitions.insert unit transition, offerRounds := mid.offerCounted unit, draft := {}, writes := [] } ctx.program
      { mid with transitions := mid.transitions.insert unit transition, offerRounds := mid.offerCounted unit, draft := {}, writes := [] }) notifying) writing
  obtain ⟨_, -, -, ⟨-, ⟨parkedWritten, -⟩⟩⟩ := framedWritten
  obtain ⟨_, grows, local_⟩ := framing.queueParked _ _ unit grouped
    ((parkedMid.kept rfl (.same rfl rfl)).trans parkedWritten)
  exact ⟨grows, local_⟩

/-- A closure micro-step leaves what `ParkedSince` says. -/
theorem closureStep_parked (contract : HookContract hooks inv) (phases : ClosurePhases inv) (facts : StateFacts)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks base)
    (based : ∀ program s, inv program s → base program s) {ctx : Ctx} {log : RunLog} {unit : UnitKey}
    {state after : State} (holds : inv ctx.program state) (between : Between state)
    (step : ClosureStep hooks ctx log unit state after) : ParkedSince unit state after := by
  obtain ⟨unrun, unseeded⟩ := closureStep_fresh step
  have framed : Framed base { state with issuing := unit, issueNext := 0 } ctx.program
      { state with issuing := unit, issueNext := 0 } :=
    ⟨framing.phases.enterUnit _ _ _ (based _ _ holds) unrun unseeded between.untabled, ⟨rfl, rfl⟩,
      fun _ inside => inside, .refl _, .refl _⟩
  obtain ⟨mid, _, _, ⟨_, ⟨_, framedMid⟩, concluded⟩⟩ := closureStep_concludes contract phases.toBodyPhases pipeline
    (framing.contract _) (framing.body _) (framing.pipeline _) facts
    (phases.enterUnit _ _ _ holds unrun unseeded between.untabled) framed step
  exact conclude_parked (ctx := settleCtx ctx log state) framing framedMid unrun concluded

/-- A micro-step whose body keeps every invariant its hooks and phases keep leaves what `ParkedSince` says. -/
theorem microStep_parked (contract : HookContract hooks inv) (phases : ClosurePhases inv)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks base) (based : ∀ program s, inv program s → base program s)
    {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId}
    {body : State → Outcome} {state after : State} (holds : inv ctx.program state) (between : Between state)
    (byBody : ∀ (keep : Program → State → Prop), HookContract hooks keep → BodyPhases keep →
      keep ctx.program { state with issuing := unit, issueNext := 0 } →
      ∀ next, body { state with issuing := unit, issueNext := 0 } = .ok next → keep ctx.program next)
    (ran : microStep hooks ctx unit cause element owner body state = .ok after) : ParkedSince unit state after := by
  obtain ⟨unrun, unseeded, -⟩ := microStep_ok ran
  have entered := phases.enterUnit _ _ _ holds unrun unseeded between.untabled
  have framed : Framed base { state with issuing := unit, issueNext := 0 } ctx.program
      { state with issuing := unit, issueNext := 0 } :=
    ⟨framing.phases.enterUnit _ _ _ (based _ _ holds) unrun unseeded between.untabled, ⟨rfl, rfl⟩,
      fun _ inside => inside, .refl _, .refl _⟩
  obtain ⟨mid, ⟨_, framedMid⟩, concluded⟩ := microStep_concludes phases.toBodyPhases pipeline (framing.body _)
    (framing.pipeline _) (fun next ran => ⟨byBody _ contract phases.toBodyPhases entered next ran,
      byBody _ (framing.contract _) (framing.body _) framed next ran⟩) ran
  exact conclude_parked framing framedMid unrun concluded

/-- A micro-step whose body keeps every invariant its hooks and phases keep leaves what `QueuedBy` says. -/
theorem microStep_queued (contract : HookContract hooks inv) (phases : ClosurePhases inv)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks base) (based : ∀ program s, inv program s → base program s)
    {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId}
    {body : State → Outcome} {state after : State} (holds : inv ctx.program state) (between : Between state)
    (byBody : ∀ (keep : Program → State → Prop), HookContract hooks keep → BodyPhases keep →
      keep ctx.program { state with issuing := unit, issueNext := 0 } →
      ∀ next, body { state with issuing := unit, issueNext := 0 } = .ok next → keep ctx.program next)
    (ran : microStep hooks ctx unit cause element owner body state = .ok after) : QueuedBy unit state after := by
  obtain ⟨unrun, unseeded, -⟩ := microStep_ok ran
  have entered := phases.enterUnit _ _ _ holds unrun unseeded between.untabled
  have framed : Framed base { state with issuing := unit, issueNext := 0 } ctx.program
      { state with issuing := unit, issueNext := 0 } :=
    ⟨framing.phases.enterUnit _ _ _ (based _ _ holds) unrun unseeded between.untabled, ⟨rfl, rfl⟩,
      fun _ inside => inside, .refl _, .refl _⟩
  obtain ⟨mid, ⟨_, framedMid⟩, concluded⟩ := microStep_concludes phases.toBodyPhases pipeline (framing.body _)
    (framing.pipeline _) (fun next ran => ⟨byBody _ contract phases.toBodyPhases entered next ran,
      byBody _ (framing.contract _) (framing.body _) framed next ran⟩) ran
  exact conclude_queued framing framedMid unrun concluded

/-- A micro-step keeps every idle scope occurrence reported. -/
theorem QueuedBy.tracked {unit : UnitKey} {state after : State} (queued : QueuedBy unit state after)
    (tracked : Laws.State.IdleTracked state) : Laws.State.IdleTracked after := by
  obtain ⟨_, -, -, idleness⟩ := queued
  obtain ⟨reports, kept⟩ := idleness
  intro entry member root idle
  rcases reports entry member root idle with ⟨old, idleOld⟩ | reported
  · obtain ⟨u, inside⟩ := tracked entry old root idleOld
    exact ⟨u, kept u _ inside⟩
  · exact ⟨unit, reported⟩

/-- The closure keeps every idle scope occurrence reported. -/
theorem settle_tracked (contract : HookContract hooks inv) (phases : ClosurePhases inv) (facts : StateFacts)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks base)
    (based : ∀ program s, inv program s → base program s) {ctx : Ctx} :
    ∀ (fuel work : Nat) (log : RunLog) (state : State) (after : State × RunLog), inv ctx.program state →
      Between state → Laws.State.IdleTracked state → settle hooks ctx fuel work log state = .ok after →
        Laws.State.IdleTracked after.1 :=
  fun fuel work log state after holds between tracked ran =>
    (settle_induction (fun s => (inv ctx.program s ∧ Between s) ∧ Laws.State.IdleTracked s)
      (fun _ _ _ _ related step =>
        ⟨closureStep_carries contract phases facts pipeline framing based related.1.1 related.1.2 step,
          (closureStep_queued contract phases facts pipeline framing based related.1.1 related.1.2 step).tracked related.2⟩)
      (fun _ held => ⟨⟨phases.unreport _ _ held.1.1, held.1.2.untabled, held.1.2.seed⟩, held.2.of_same rfl rfl rfl⟩)
      fuel work log state after ⟨⟨holds, between⟩, tracked⟩ ran).2

/-- A closure micro-step keeps the index covering the queue once the index adds the places of the tokens it queued. -/
theorem closureStep_indexed (contract : HookContract hooks inv) (phases : ClosurePhases inv) (facts : StateFacts)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks base)
    (based : ∀ program s, inv program s → base program s) {ctx : Ctx} {log : RunLog} {queue : TokenQueue}
    {unit : UnitKey} {state after : State} (holds : inv ctx.program state) (between : Between state)
    (indexed : Indexed log queue state) (step : ClosureStep hooks ctx log unit state after) :
    Indexed (log.record unit) (queue.ran (log.record unit) unit after.queuedTokens) after := by
  obtain ⟨count, ⟨present, origin⟩, ⟨grows, journalled, -⟩, -⟩ :=
    closureStep_queued contract phases facts pipeline framing based holds between step
  have unlogged : unit ∉ log.positions := fun logged => by
    have := Std.ExtTreeMap.mem_iff_contains.mp (indexed.ran unit logged)
    rw [(closureStep_fresh step).1] at this
    cases this
  have moved : ∀ place ∈ queue.places, tokenPlace (log.record unit) place.unit = place ∧
      orderUnit place.unit ∈ (log.record unit).positions := fun place inside => by
    obtain ⟨same, logged⟩ := indexed.placed place inside
    exact ⟨(tokenPlace_record logged fun eq => unlogged (by rw [← eq]; exact logged)).trans same.symm, mem_record.mpr (.inr logged)⟩
  have reach := batch_count_le present
  obtain ⟨kept, added⟩ := batch_covers (log.record unit) unit after.queuedTokens count present after.queuedTokens.size 0
    _ (by omega)
  obtain ⟨subset, keeps⟩ := ran_kept (places := queue.places) (log := log.record unit) (unit := unit)
    (queued := after.queuedTokens)
  refine ⟨fun place inside => ?_, fun key inside => ?_, fun key inside => ?_⟩
  · rw [ran_places] at inside
    rcases batch_mem _ _ _ _ _ _ place inside with old | ⟨i, _, rfl⟩
    · exact ⟨(moved place (subset place old)).1.symm, (moved place (subset place old)).2⟩
    · exact ⟨by rw [tokenPlace_unit], by rw [tokenPlace_unit, orderUnit_tokenUnit]; exact mem_record.mpr (.inl rfl)⟩
  · rcases origin key inside with old | ⟨i, below, rfl⟩
    · have place := indexed.covers key old
      have := (moved _ place).1
      rw [tokenPlace_unit] at this
      rw [ran_places]
      exact kept _ (keeps key inside (this ▸ place))
    · rw [ran_places]
      exact added i (Nat.zero_le _) below
  · rcases mem_record.mp inside with rfl | logged
    · exact journalled
    · exact grows key (indexed.ran key logged)

/-- A closure micro-step keeps the idle index covering the idle scope occurrences once the index adds the places of
the scope occurrences it reported (`IdleRanked.reported`): one it left idle was idle at its place or is reported, and an old
place keeps its rank, since the unit is new to the log. -/
theorem closureStep_idleIndexed (contract : HookContract hooks inv) (phases : ClosurePhases inv) (facts : StateFacts)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks base)
    (based : ∀ program s, inv program s → base program s) {ctx : Ctx} {log : RunLog} {queue : TokenQueue}
    {idle : IdleRanked} {unit : UnitKey} {state after : State} (holds : inv ctx.program state) (between : Between state)
    (indexed : Indexed log queue state) (idled : IdleIndexed ctx.program.options.branchSchedule log idle state)
    (step : ClosureStep hooks ctx log unit state after) :
    IdleIndexed ctx.program.options.branchSchedule (log.record unit)
      (idle.reported ctx.program.options.branchSchedule (log.record unit) unit after) after := by
  obtain ⟨_, -, ⟨-, -, origin⟩, idleness⟩ := closureStep_queued contract phases facts pipeline framing based holds between step
  have reports := idleness.1
  have unlogged : unit ∉ log.positions := fun logged => by
    have := Std.ExtTreeMap.mem_iff_contains.mp (indexed.ran unit logged)
    rw [(closureStep_fresh step).1] at this
    cases this
  have formed := framing.formed _ _ (based _ _ holds)
  have formedAfter := framing.formed _ _ (based _ _ (closureStep_carries contract phases facts pipeline framing based
    holds between step).1)
  have logged := idled.logged formed between
  obtain ⟨keeps, adds⟩ := reported_spec ctx.program.options.branchSchedule idle (log.record unit) unit after
  have recorded : ∀ key ∈ log.positions, (log.record unit).runPosition key = log.runPosition key := fun key old => by
    have apart : key ≠ unit := fun same => unlogged (same ▸ old)
    rw [runPosition_record log unit key (.inr old), ite_eq_right_iff.mpr fun same => absurd same apart]
  have newest : (log.record unit).runPosition unit = log.positions.size := by
    rw [runPosition_record log unit unit (.inl rfl)]
    simp only [↓reduceIte]
  refine ⟨fun entry member root idleE => ?_, fun key contains => ?_, fun key inside => ?_,
    fun u inU v inV same => ?_⟩
  · rcases reports entry member root idleE with ⟨old, idleOld⟩ | reported
    · rw [idlePlace_record unlogged (logged entry old)]
      exact keeps _ (idled.covered entry old root idleOld)
    · exact adds entry reported ((Laws.State.mem_scopeList_keyed formedAfter.distinct.scopesKeyed).mp member) root idleE
  · rcases origin key (Std.ExtTreeMap.mem_iff_contains.mpr contains) with old | rfl
    · exact mem_record.mpr (.inr (idled.journalled key (Std.ExtTreeMap.mem_iff_contains.mp old)))
    · exact mem_record.mpr (.inl rfl)
  · rw [size_record unlogged]
    rcases mem_record.mp inside with rfl | old
    · rw [newest]; omega
    · rw [recorded key old]; have := idled.below key old; omega
  · rcases mem_record.mp inU with rfl | oldU <;> rcases mem_record.mp inV with rfl | oldV
    · rfl
    · rw [newest, recorded v oldV] at same; have := idled.below v oldV; omega
    · rw [newest, recorded u oldU] at same; have := idled.below u oldU; omega
    · rw [recorded u oldU, recorded v oldV] at same; exact idled.distinct u oldU v oldV same

/-- The settle record is, as a body reads it (`scheduledRuns`), the record `Step.settle` builds from the state
(`runsOf`): a settle invariant beside the run log, never a `WellFormed` law, since its ranks are the log's (DC4). -/
def RunsExact (schedule : BranchSchedule) (log : RunLog) (runs : ParkedIndex) (state : State) : Prop :=
  scheduledRuns schedule runs = scheduledRuns schedule (runsOf log state)

/-- An exact record stays exact once the reach reports are emptied, which it does not read. -/
theorem RunsExact.unreport {schedule : BranchSchedule} {log : RunLog} {runs : ParkedIndex} {state : State}
    (exact : RunsExact schedule log runs state) : RunsExact schedule log runs { state with reporting := [] } := by
  unfold RunsExact
  exact exact.trans (congrArg _ (runsOf_slots log (s := state) (t := { state with reporting := [] }) rfl).symm)

/-- A body reads what `Step.settle` gives it from an exact record. -/
theorem RunsExact.agree {ctx : Ctx} {log : RunLog} {runs : ParkedIndex} {state : State}
    (exact : RunsExact ctx.program.options.branchSchedule log runs state) : unitCtx ctx log runs = settleCtx ctx log state :=
  by
    unfold settleCtx unitCtx
    rw [show scheduledRuns ctx.program.options.branchSchedule runs =
      scheduledRuns ctx.program.options.branchSchedule (runsOf log state) from exact]

/-- Between micro-steps every fresh arrival of a well-formed state is a unit's the log recorded: the issue table holds
its issue, under a unit that ran, since none is the issuer's. -/
theorem IdleIndexed.parkedLogged {schedule : BranchSchedule} {log : RunLog} {idle : IdleRanked} {state : State}
    {program : Program} (indexed : IdleIndexed schedule log idle state) (formed : Laws.State.WellFormed program state)
    (between : Between state) :
    ∀ w ∈ state.slots.parked, ∀ u i, w.occurrence.ordinal = .fresh u i → u ∈ log.positions :=
  fun w member u i fresh => by
    have issued := (formed.settled.parked w member).1.2.2.2 u i fresh
    rcases formed.issuer.ran u i _ issued with ran | issuing
    · exact indexed.journalled u ran
    · rw [issuing, between.untabled i] at issued
      cases issued

/-- A closure micro-step keeps the settle record exact once it re-reads the arrivals the micro-step reported: every
other arrival is parked as before (`ParkedSince`) at its rank, which the unit, new to the log, moves for no unit that
ran. -/
theorem closureStep_runsExact (contract : HookContract hooks inv) (phases : ClosurePhases inv) (facts : StateFacts)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks base)
    (based : ∀ program s, inv program s → base program s) {ctx : Ctx} {log : RunLog} {queue : TokenQueue}
    {idle : IdleRanked} {runs : ParkedIndex} {unit : UnitKey} {state after : State} (holds : inv ctx.program state)
    (between : Between state) (indexed : Indexed log queue state)
    (idled : IdleIndexed ctx.program.options.branchSchedule log idle state)
    (exact : RunsExact ctx.program.options.branchSchedule log runs state)
    (step : ClosureStep hooks ctx log unit state after) :
    RunsExact ctx.program.options.branchSchedule (log.record unit)
      (rereadRuns ctx.program.options.branchSchedule runs (log.record unit) unit after) after := by
  have unlogged : unit ∉ log.positions := fun logged => by
    have := Std.ExtTreeMap.mem_iff_contains.mp (indexed.ran unit logged)
    rw [(closureStep_fresh step).1] at this
    cases this
  have logged := idled.parkedLogged (framing.formed _ _ (based _ _ holds)) between
  have reported := (closureStep_parked contract phases facts pipeline framing based holds between step).2
  unfold RunsExact at exact ⊢
  generalize ctx.program.options.branchSchedule = schedule at exact ⊢
  cases schedule with
  | orderInvariant => rw [Laws.Step.scheduledRuns_orderInvariant, Laws.Step.scheduledRuns_orderInvariant]
  | declarationDepthFirst =>
    simp only [Laws.Step.scheduledRuns_orderInvariant, Laws.Step.scheduledRuns_declarationDepthFirst] at exact ⊢
    rw [exact]
    exact rereadRuns_eq unlogged logged reported

/-- The index built from the queue a closure's first unit `unit` left, from a state that queued no token, covers it. -/
theorem indexed_first {unit : UnitKey} {start moved : State} (unqueued : start.queuedTokens = ∅)
    (queued : QueuedBy unit start moved) :
    Indexed (RunLog.record {} unit) (TokenQueue.ofQueued (RunLog.record {} unit) moved.queuedTokens) moved := by
  obtain ⟨_, ⟨-, origin⟩, ⟨-, journalled, -⟩, -⟩ := queued
  have first : ∀ key ∈ moved.queuedTokens, orderUnit key = unit := fun key inside => by
    rcases origin key inside with old | ⟨i, _, rfl⟩
    · rw [unqueued] at old; simp only [Std.ExtTreeMap.not_mem_empty] at old
    · exact orderUnit_tokenUnit unit i
  refine ⟨fun place inside => ?_, fun key inside => ofQueued_mem.mpr ⟨key, inside, rfl⟩, fun key inside => ?_⟩
  · obtain ⟨key, member, rfl⟩ := ofQueued_mem.mp inside
    exact ⟨by rw [tokenPlace_unit], by rw [tokenPlace_unit, first key member]; exact mem_record.mpr (.inl rfl)⟩
  · rcases mem_record.mp inside with rfl | none
    · exact journalled
    · simp only [Std.ExtTreeMap.not_mem_empty] at none

/-- The idle index built from the reports of the state a closure's first unit `unit` left, from a state that ran no
unit and reported every idle scope occurrence, covers it. -/
theorem idleIndexed_first {schedule : BranchSchedule} {unit : UnitKey} {start moved : State}
    (untransitioned : start.transitions = ∅) (queued : QueuedBy unit start moved) (keyed : Laws.State.ScopesKeyed moved.scopeMap)
    (tracked : Laws.State.IdleTracked start) :
    IdleIndexed schedule (RunLog.record {} unit) (IdleRanked.seeded schedule (RunLog.record {} unit) moved) moved := by
  have movedTracked := queued.tracked tracked
  obtain ⟨_, -, ⟨-, -, origin⟩, -⟩ := queued
  have only : ∀ key ∈ (RunLog.record {} unit).positions, key = unit := fun key inside => by
    rcases mem_record.mp inside with same | none
    · exact same
    · simp only [Std.ExtTreeMap.not_mem_empty] at none
  have position : (RunLog.record {} unit).runPosition unit = 0 := by
    rw [runPosition_record {} unit unit (.inl rfl)]
    simp only [↓reduceIte, Std.ExtTreeMap.size_empty]
  refine ⟨seeded_covers schedule _ moved keyed movedTracked, fun key contains => ?_, fun key inside => ?_,
    fun u inU v inV _ => (only u inU).trans (only v inV).symm⟩
  · rcases origin key (Std.ExtTreeMap.mem_iff_contains.mpr contains) with old | rfl
    · rw [untransitioned] at old; simp only [Std.ExtTreeMap.not_mem_empty] at old
    · exact mem_record.mpr (.inl rfl)
  · obtain rfl := only key inside
    rw [position, size_record (by simp only [Std.ExtTreeMap.not_mem_empty, not_false_eq_true])]
    simp only [Std.ExtTreeMap.size_empty, Nat.zero_add, Nat.lt_add_one]

/-- The settle record built from the reports of the state a closure's first unit `unit` left is exact, from a
well-formed state that ran no unit: every arrival it parks with a fresh issue that unit parked and reported, since the
issue table holds no issue of a unit that did not run but the issuer's, and none of the issuer's (`Between`). -/
theorem runsExact_first {schedule : BranchSchedule} {program : Program} {unit : UnitKey} {start moved : State}
    (formed : Laws.State.WellFormed program start) (between : Between start) (untransitioned : start.transitions = ∅)
    (parked : ParkedSince unit start moved) :
    RunsExact schedule (RunLog.record {} unit) (seededRuns schedule (RunLog.record {} unit) moved) moved := by
  unfold RunsExact
  cases schedule with
  | orderInvariant => rw [Laws.Step.scheduledRuns_orderInvariant, Laws.Step.scheduledRuns_orderInvariant]
  | declarationDepthFirst =>
    simp only [Laws.Step.scheduledRuns_orderInvariant, Laws.Step.scheduledRuns_declarationDepthFirst]
    rw [seededRuns_declarationDepthFirst]
    refine rereadOne_seeded fun w member fresh => Laws.State.mem_parkedReported (unit := unit) ?_
    rcases parked.2 w with same | reported
    · exfalso
      have old := same.mp member
      cases ordinal : w.occurrence.ordinal with
      | committed n => rw [ordinal, Laws.State.isFresh_committed] at fresh; cases fresh
      | fresh u i =>
        have issued := (formed.settled.parked w old).1.2.2.2 u i ordinal
        rcases formed.issuer.ran u i _ issued with ran | issuing
        · rw [untransitioned] at ran; simp only [Std.ExtTreeMap.contains_empty, Bool.false_eq_true] at ran
        · rw [issuing, between.untabled i] at issued
          cases issued
    · exact reported

/-- A closure's first micro-step and the closure after it keep every idle scope occurrence reported. -/
theorem first_tracked (contract : HookContract hooks inv) (phases : ClosurePhases inv) (facts : StateFacts)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks base)
    (based : ∀ program s, inv program s → base program s) {ctx : Ctx} {unit : UnitKey} {cause : Cause}
    {element : Option ElementId} {owner : ScopeOccurrenceId} {body : State → Outcome} {start moved : State}
    {fuel work : Nat} {log : RunLog} {settled : State × RunLog} (holds : inv ctx.program start) (between : Between start)
    (tracked : Laws.State.IdleTracked start)
    (byBody : ∀ (keep : Program → State → Prop), HookContract hooks keep → BodyPhases keep →
      keep ctx.program { start with issuing := unit, issueNext := 0 } →
      ∀ next, body { start with issuing := unit, issueNext := 0 } = .ok next → keep ctx.program next)
    (stepped : microStep hooks ctx unit cause element owner body start = .ok moved)
    (settling : settle hooks ctx fuel work log moved = .ok settled) : Laws.State.IdleTracked settled.1 :=
  have movedHolds := microStep_carries contract phases pipeline framing based holds between byBody stepped
  settle_tracked contract phases facts pipeline framing based _ _ _ _ _ movedHolds.1 movedHolds.2
    ((microStep_queued contract phases pipeline framing based holds between byBody stepped).tracked tracked) settling

/-- The closure holds a transition for every unit its run log records: a micro-step journals its unit beside the
transitions it began with (`QueuedBy`). -/
theorem settle_journalled (contract : HookContract hooks inv) (phases : ClosurePhases inv) (facts : StateFacts)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks base)
    (based : ∀ program s, inv program s → base program s) {ctx : Ctx} :
    ∀ (fuel work : Nat) (log : RunLog) (state : State) (after : State × RunLog), inv ctx.program state →
      Between state → (∀ unit ∈ log.positions, unit ∈ state.transitions) → settle hooks ctx fuel work log state = .ok after →
        ∀ unit ∈ after.2.positions, unit ∈ after.1.transitions :=
  fun fuel work log state after holds between journalled ran =>
    (settle_induction_log (fun log s => (inv ctx.program s ∧ Between s) ∧ ∀ unit ∈ log.positions, unit ∈ s.transitions)
      (fun _ _ _ _ related step => by
        obtain ⟨_, -, ⟨grows, added, -⟩, -⟩ :=
          closureStep_queued contract phases facts pipeline framing based related.1.1 related.1.2 step
        refine ⟨closureStep_carries contract phases facts pipeline framing based related.1.1 related.1.2 step,
          fun _ logged => ?_⟩
        rcases mem_record.mp logged with rfl | old
        · exact added
        · exact grows _ (related.2 _ old))
      (fun _ _ held => ⟨⟨phases.unreport _ _ held.1.1, held.1.2.untabled, held.1.2.seed⟩, held.2⟩)
      fuel work log state after ⟨⟨holds, between⟩, journalled⟩ ran).2

/-- A closure's first micro-step and the closure after it hold a transition for every unit the run log records. -/
theorem first_journalled (contract : HookContract hooks inv) (phases : ClosurePhases inv) (facts : StateFacts)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks base)
    (based : ∀ program s, inv program s → base program s) {ctx : Ctx} {unit : UnitKey} {cause : Cause}
    {element : Option ElementId} {owner : ScopeOccurrenceId} {body : State → Outcome} {start moved : State}
    {fuel work : Nat} {settled : State × RunLog} (holds : inv ctx.program start) (between : Between start)
    (byBody : ∀ (keep : Program → State → Prop), HookContract hooks keep → BodyPhases keep →
      keep ctx.program { start with issuing := unit, issueNext := 0 } →
      ∀ next, body { start with issuing := unit, issueNext := 0 } = .ok next → keep ctx.program next)
    (stepped : microStep hooks ctx unit cause element owner body start = .ok moved)
    (settling : settle hooks ctx fuel work (RunLog.record {} unit) moved = .ok settled) :
    ∀ unit ∈ settled.2.positions, unit ∈ settled.1.transitions :=
  have movedHolds := microStep_carries contract phases pipeline framing based holds between byBody stepped
  settle_journalled contract phases facts pipeline framing based _ _ _ _ _ movedHolds.1 movedHolds.2
    (fun _ logged => by
      obtain ⟨_, -, ⟨-, added, -⟩, -⟩ := microStep_queued contract phases pipeline framing based holds between byBody stepped
      rcases mem_record.mp logged with rfl | empty
      · exact added
      · simp only [Std.ExtTreeMap.not_mem_empty] at empty) settling

/-- An input's start on a committed state queues no token, has run no unit and reports every idle scope occurrence. -/
theorem reset_unqueued {before start : State} {at? : Option Nat} (committed : Laws.State.Committed before)
    (clocked : advanceClock at? { before with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := before.nextCompletion } = .ok start) :
    start.queuedTokens = ∅ ∧ start.transitions = ∅ ∧ Laws.State.IdleTracked start := by
  rcases advanceClock_ok clocked with rfl | ⟨_, rfl⟩ <;> exact ⟨committed.unqueued, rfl, committed.tracked.of_same rfl rfl rfl⟩

/-- A fresh instance queues no token, has run no unit and holds no scope occurrence but the root before its start
micro-step. -/
theorem initial_unqueued {payload : StartInput} {initial : State}
    (clocked : advanceClock payload.atMs
      (((State.initial payload.instanceId payload.variables payload.businessKey).signal (.armScope State.root)).queueBatch
        (.ofRoot .seed)) = .ok initial) :
    initial.queuedTokens = ∅ ∧ initial.transitions = ∅ ∧ Laws.State.IdleTracked initial := by
  rcases advanceClock_ok clocked with rfl | ⟨_, rfl⟩ <;>
    refine ⟨by simp only [State.initial_eq, State.signal_eq, List.nil_append, State.queueBatch_grouped_eq,
        List.zipIdx_nil, List.foldl_nil, Option.getD_none, List.zipIdx_cons, Nat.zero_add, List.foldl_cons,
        List.isEmpty_nil, ↓reduceIte, Std.ExtTreeMap.not_mem_empty, not_false_eq_true, getElem?_neg, Option.map_none,
        List.filterMap_nil, State.busyUnmark_nil, State.idleReport_nil, Option.toList_none, List.flatMap_nil,
        State.reachUnmark_nil, List.map_nil],
      by simp only [State.initial_eq, State.signal_eq, List.nil_append, State.queueBatch_grouped_eq, List.zipIdx_nil,
          List.foldl_nil, Option.getD_none, List.zipIdx_cons, Nat.zero_add, List.foldl_cons, List.isEmpty_nil,
          ↓reduceIte, Std.ExtTreeMap.not_mem_empty, not_false_eq_true, getElem?_neg, Option.map_none,
          List.filterMap_nil, State.busyUnmark_nil, State.idleReport_nil, Option.toList_none, List.flatMap_nil,
          State.reachUnmark_nil, List.map_nil],
      fun entry member root _ => ?_⟩ <;>
    simp only [Laws.State.queueBatch_grouped_eq, Laws.State.signal_eq, Laws.State.initial_eq, Laws.State.scopes_eq,
      Laws.State.mem_scopeList_single] at member <;>
    exact absurd (by rw [member]) root

end Walk

end Kernel.Laws.Step
