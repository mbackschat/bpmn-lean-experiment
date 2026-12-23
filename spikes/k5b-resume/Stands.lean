module

public import Accuracy
public import Kernel.Proofs.Concurrency.Looped
public import Kernel.Proofs.Concurrency.Excluded
public import Kernel.Proofs.MultiInstance.Registered
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Finish
import all Kernel.Feature.Subscriptions
import all Kernel.Step.Release
import all Kernel.Hooks
import all Kernel.State
import all Kernel.Feature.Flow
import all Kernel.Feature.Compensation
import all Kernel.Feature.Subscriptions.Conditions

/-! Row Q3, the location clause: where the firing that withdraws a stale condition stands. `Accuracy.lean` proves every open condition accurate
or excused along every schedule; this file proves that while one is excused by a queued firing, that firing's batch is the only work offered.

It reads the compiled spike (`import Accuracy`), so it is checked with the spike's olean on `LEAN_PATH` (README). -/

@[expose] public section

namespace K5bStands

open Kernel Kernel.Laws.State Kernel.Step K5bAccuracy

variable [Waits] {ctx : Ctx} {s t : State} {P : Signal → Prop}

/-! ## A completion that leaves by its flows queues no signal -/

theorem openJob_adds {scope : ScopeOccurrenceId} {source : Option FlowSource} {job : ElementId × JobPhase}
    (ran : Feature.Flow.openJob ctx scope source s job = .ok t) : Adds P s t := by
  unfold Feature.Flow.openJob at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals first
    | (cases ran; done)
    | (cases ran; exact opens_adds ..)

theorem openJobs_adds {scope : ScopeOccurrenceId} {source : Option FlowSource} : ∀ (jobs : List (ElementId × JobPhase)) (s t : State),
    jobs.foldlM (Feature.Flow.openJob ctx scope source) s = .ok t → Adds P s t
  | [], _, _, ran => by cases ran; exact .none rfl rfl
  | _ :: rest, _, _, ran => by
    rw [List.foldlM_cons] at ran
    obtain ⟨_, first, ran⟩ := Laws.ok_bind ran
    exact (openJob_adds first).trans (openJobs_adds rest _ _ ran)

theorem leaveBy_adds {occurrence : Occurrence} {flows : List FlowId} (ran : Feature.Flow.leaveBy ctx occurrence flows s = .ok t) : Adds P s t := by
  unfold Feature.Flow.leaveBy at ran
  obtain ⟨_, -, ran⟩ := Laws.ok_bind ran
  split at ran
  · exact openJobs_adds _ _ _ ran
  · cases ran; rw [emit_eq]; exact .none rfl rfl

theorem outflow_adds {occurrence : Occurrence} {leave : Leave} (ran : Feature.Flow.outflow ctx occurrence leave s = .ok t) : Adds P s t := by
  unfold Feature.Flow.outflow at ran
  split at ran
  · split at ran
    · cases ran
    · exact leaveBy_adds ran
  · split at ran
    · split at ran
      · cases ran
      · obtain ⟨_, -, ran⟩ := Laws.ok_bind ran
        exact leaveBy_adds ran
    · cases ran
  · cases ran

theorem completed_adds {occurrence : Occurrence} (ran : Feature.Compensation.completed ctx occurrence s = .ok t) : Adds P s t := by
  unfold Feature.Compensation.completed at ran
  split at ran
  · cases ran; exact .none rfl rfl
  · dsimp only at ran
    split at ran
    · cases ran; exact .none rfl rfl
    · split at ran
      · cases ran; rw [Laws.State.retain_eq]; exact .none rfl rfl
      · cases ran; rw [Laws.State.retain_eq, Laws.State.issuePosition_eq]; exact .none rfl rfl

theorem leaveScope_adds (le : Issue → Issue → Bool) (s : State) (scope : ScopeOccurrenceId) : Adds P s (s.leaveScope le scope) := by
  obtain ⟨_, cleared⟩ := Laws.State.clearInside_eq (le := le) s scope []
  have left := (Laws.State.leaveScope_eq (le := le) s scope).1
  have roled : Roled s (s.clearInside le scope) := by rw [cleared]; exact .filter rfl
  exact .none (by rw [left]; dsimp only; rw [cleared]) (by rw [left]; dsimp only; rw [cleared]) (roled.trans (by rw [left]; exact .same rfl))

theorem removeOccurrence_adds {program : Program} {le : Issue → Issue → Bool} (formed : WellFormed program s) (id : OccurrenceId) :
    Adds P s (s.removeOccurrence le id) :=
  Laws.State.removeOccurrence_kept (le := le) formed
    (fun _ _ _ _ _ kept => kept.trans (leaveScope_adds ..))
    (fun _ _ aligned kept => by obtain ⟨_, _, rfl⟩ := aligned; exact kept.trans (.none rfl rfl))
    (fun t _ _ kept => by
      have roled : Roled t _ := .fewer (Laws.State.withoutRecord_occurrences_sublist t id).subset
      rw [Laws.State.withoutRecord_eq] at roled ⊢; exact kept.trans (.none rfl rfl roled)) (.none rfl rfl)

/-- A reservation that starts keeps its role and its continuation. -/
theorem starts_roled {occurrence : Occurrence} (member : occurrence ∈ s.occurrences) (sourceType : String) (id : OccurrenceId) :
    Roled s ((s.startReserved occurrence sourceType).1.closeOwnItems id) := by
  refine Roled.trans (t := (s.startReserved occurrence sourceType).1) ?_ (by rw [Laws.State.closeOwnItems_def]; exact .same rfl)
  cases begun : occurrence.begun
  · intro o inside
    rcases (Laws.State.startReserved_starts s sourceType begun).mem_occurrences inside with old | rfl
    · exact .inl ⟨o, old, rfl, rfl, rfl⟩
    · exact .inl ⟨occurrence, member, rfl, rfl, rfl⟩
  · rw [Laws.State.startReserved_begun s sourceType begun]; exact .same rfl

theorem recordEnd_adds (s : State) (key : OccurrenceKey) (terminal : Terminal) : Adds P s (s.recordEnd key terminal) := by
  rw [Laws.State.recordEnd_eq]; exact .none rfl rfl

section Completion

variable {base : Program → State → Prop} {pick : Laws.Step.Pick} {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites}

/-- What goes on after a completion of an occurrence that continues into no body queues no signal, where no run holds a context. -/
theorem continueAfter_adds (pipeline : Pipeline hooks ctx) {occurrence : Occurrence} {leave : Leave} {writes : List (String × Value)}
    (unlooped : ∀ body, occurrence.continuation ≠ .multiInstance body) (unheld : ∀ scope, s.slots.compensation.holder? scope = none)
    (ran : Step.continueAfter hooks ctx occurrence leave writes s = .ok t) : Adds P s t := by
  have handled : ∀ {u : State}, Feature.Compensation.handlerCompleted ctx occurrence s = .ok u → False := fun ran => by
    obtain ⟨_, holds, -⟩ := Laws.Compensation.handlerCompleted_spec ran
    rw [unheld] at holds; cases holds
  cases on : occurrence.continuation with
  | flow =>
    rcases Laws.Step.continueAfter_ok ran with rfl | ⟨-, flowed⟩ | _
    · exact .none rfl rfl
    · rw [pipeline.outflow] at flowed; exact outflow_adds flowed
    · unfold Step.continueAfter at ran
      cases leave <;> simp only [on, Bool.false_eq_true, ite_true, ite_false] at ran
      · rw [pipeline.outflow] at ran; exact outflow_adds ran
      · rw [pipeline.outflow] at ran; exact outflow_adds ran
      · cases ran; exact .none rfl rfl
  | multiInstance body => exact absurd on (unlooped body)
  | compensation home =>
    unfold Step.continueAfter at ran
    cases leave <;> simp only [on, Bool.false_eq_true, ite_true, ite_false] at ran
    · rw [pipeline.handlerCompleted] at ran; exact (handled ran).elim
    · rw [pipeline.handlerCompleted] at ran; exact (handled ran).elim
    · rw [pipeline.handlerEnded] at ran
      rcases Laws.Compensation.handlerEnded_spec ran with ⟨-, released⟩ | ⟨-, rfl⟩
      · exact (handled released).elim
      · exact .none rfl rfl

/-- **A completion of an occurrence that continues into no body queues no signal**, along the walk of `complete_upkept`. -/
theorem complete_adds (implies : ∀ program state, base program state → WellFormed program state) (phases : Laws.Step.BodyPhases base pick)
    (pipes : Laws.Step.PipelinePhases base) (contract : Laws.Step.HookContract hooks hookWrites base) (pipeline : Pipeline hooks ctx)
    (unheld : ∀ state, base ctx.program state → ∀ scope, state.slots.compensation.holder? scope = none) {id : OccurrenceId}
    {leave : Leave} {outputs : Outputs} {rule : WriteRule} (based : base ctx.program s)
    (unnamed : ∀ request, Laws.State.Queued s request → id ∉ Laws.State.names request)
    (unstaged : ∀ occurrence ∈ s.occurrences, occurrence.id = id → ¬ Laws.State.StagedInstance occurrence)
    (origin : Laws.Step.CompletionFrom (base ctx.program) s id)
    (unlooped : ∀ occurrence ∈ s.occurrences, occurrence.id = id → ∀ body, occurrence.continuation ≠ .multiInstance body)
    (ran : Step.complete hooks ctx id leave outputs rule [] s = .ok t) : Adds P s t := by
  have formed := implies _ _ based
  have facts := Proofs.State.stateFacts
  obtain ⟨occurrence, sourceType, caught, cut, found, _, catching, rest⟩ := Laws.Step.complete_ok ran
  obtain ⟨member, named⟩ := facts.found _ _ _ found
  obtain ⟨begunMember, begunFlag, begunId, begunScope, reservedScopes, begunElement, begunContinuation, reservedInstances⟩ :=
    facts.startReserved s occurrence sourceType member
  have closedHolds := pipes.startReserved _ s occurrence sourceType based member ⟨named ▸ unnamed, unstaged occurrence member named⟩ (named ▸ origin)
  rw [named] at closedHolds
  have closed : Adds P s ((s.startReserved occurrence sourceType).1.closeOwnItems id) := (starts_cut formed.distinct.items occurrence sourceType id).adds (starts_roled member sourceType id)
  obtain ⟨closedFrame, closedFree⟩ := facts.closeOwnItems (s.startReserved occurrence sourceType).1 id
    (Laws.State.startReserved_openItems s occurrence sourceType ▸ formed.distinct.items)
  have inClosed := closedFrame.begun _ begunMember begunFlag
  have identity : (s.startReserved occurrence sourceType).2.id = id := begunId.trans named
  obtain rfl : (s.startReserved occurrence sourceType).1.closeOwnItems id = caught := by
    unfold Step.offerCaught at catching; cases catching; rfl
  rcases rest with ⟨-, rfl⟩ | ⟨begun, left, selected, leaving, made, choosing, heard⟩
  · exact closed
  subst made
  obtain ⟨leftHolds, leftFrame, detached⟩ := contract.leave _ _ _ _ closedHolds inClosed leaving
  have begunLeft := leftFrame.begun _ inClosed begunFlag
  have toLeft : Adds P s left := closed.trans (by
    rw [pipeline.leave] at leaving; cases leaving; have roled := disarm_roled ((s.startReserved occurrence sourceType).1.closeOwnItems id) (s.startReserved occurrence sourceType).2.id; rw [Laws.State.disarm_def] at roled ⊢; exact .none rfl rfl roled)
  rcases heard with out | ⟨offered, writes, written, through, _, writing, finishes⟩
  · rcases out with raised | ⟨_, _, listened, -⟩
    · rw [pipeline.silent] at raised; cases raised
    · rw [pipeline.silent] at listened; cases listened
  obtain rfl : left = offered := by
    rcases through with silent | ⟨_, _, listened, -⟩
    · rw [pipeline.silent] at silent; cases silent; rfl
    · rw [pipeline.silent] at listened; cases listened
  have stands : Laws.Step.ScopeStands left (s.startReserved occurrence sourceType).2.scope := by
    obtain ⟨entry, inside, same⟩ := phases.housed _ s occurrence based member
    exact ⟨entry, by rw [leftFrame.scopes, closedFrame.scopes, reservedScopes]; exact inside, same.trans begunScope.symm⟩
  obtain ⟨writtenHolds, writtenFrame⟩ := contract.writeOutputs _ _ _ _ _ _ leftHolds stands writing
  have inWritten := writtenFrame.begun _ begunLeft begunFlag
  have toWritten : Adds P s written := toLeft.trans (by
    rw [pipeline.write] at writing
    have same := Laws.Data.writeOutputs_inPlace writing
    have places : written.occurrenceMap = left.occurrenceMap := Laws.Data.writeOutputs_induction (fun u => u.occurrenceMap = left.occurrenceMap)
      (fun u offered target name value kept => by
        rcases Laws.State.setVariableAs_cases u offered target name value with set | set <;> rw [set]
        · rw [Laws.State.setVariable_eq]; exact kept
        · rw [Laws.State.setUnoffered_eq]; exact kept)
      (fun _ _ kept => by rw [Laws.State.recordWrites_eq]; exact kept)
      (fun _ _ _ kept => by rw [Laws.State.holdTransient_eq]; exact kept) rfl writing
    exact .none same.2.1 same.1 (.same places))
  have free : ∀ item ∈ itemList written.openItems, item.id.occurrence ≠ (s.startReserved occurrence sourceType).2.id ∧
      item.attachedTo ≠ some (s.startReserved occurrence sourceType).2.id := fun item inside =>
    ⟨identity ▸ closedFree item (leftFrame.items item (writtenFrame.items item inside)), detached item (writtenFrame.items item inside)⟩
  have flows : ∀ body, (s.startReserved occurrence sourceType).2.continuation ≠ .multiInstance body := begunContinuation ▸ unlooped occurrence member named
  cases finishes with
  | raised continuing =>
    obtain ⟨removedHolds, -⟩ := pipes.removeOccurrence _ ctx.positionLe written _ writtenHolds inWritten free
    rw [identity] at removedHolds
    exact ((toWritten.trans (removeOccurrence_adds (implies _ _ writtenHolds) id)).trans (recordEnd_adds ..)).trans
      (continueAfter_adds pipeline flows (unheld _ (pipes.recordEnd _ _ _ _ removedHolds)) continuing)
  | @left _ _ retained _ unraised retaining continuing =>
    obtain ⟨retainedHolds, retainedFrame⟩ := contract.completed _ _ _ _ writtenHolds inWritten retaining
    rw [pipeline.completed] at retaining
    have free' := fun item (inside : item ∈ itemList retained.openItems) => free item ((completed_rekinds retaining).2 ▸ inside)
    obtain ⟨removedHolds, -⟩ := pipes.removeOccurrence _ ctx.positionLe _ _ retainedHolds (retainedFrame.begun _ inWritten begunFlag) free'
    rw [identity] at removedHolds
    exact (((toWritten.trans (completed_adds retaining)).trans (removeOccurrence_adds (implies _ _ retainedHolds) id)).trans
      (continueAfter_adds pipeline flows (unheld _ removedHolds) continuing)).trans (recordEnd_adds ..)

end Completion

end K5bStands
