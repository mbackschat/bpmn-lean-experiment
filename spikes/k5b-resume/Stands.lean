module

public import Accuracy
public import Along
public import Kernel.Proofs.Concurrency.Looped
public import Kernel.Proofs.Concurrency.Excluded
public import Kernel.Proofs.MultiInstance.Registered
import all Kernel.Step
import all Kernel.Laws.Step
import all Kernel.Step.Begin
import all Kernel.Step.Finish
import all Kernel.Feature.Subscriptions
import all Kernel.Step.Release
import all Kernel.Hooks
import all Kernel.State
import all Kernel.State.Wait
import all Kernel.State.Items
import all Kernel.State.Root
import all Kernel.State.MultiInstanceRun
import all Kernel.IL.Types
import all Kernel.Feature.Subscriptions.Delivery
import all Kernel.Feature.Flow
import all Kernel.Feature.Work
import all Kernel.Feature.Compensation
import all Kernel.Feature.Subscriptions.Conditions

/-! Row Q3, the location clause: where the firing that withdraws a stale condition stands. `Accuracy.lean` proves every open condition accurate
or excused along every schedule; this file proves that while one is excused by a queued firing, that firing's batch is the only work offered.

It reads the compiled spike (`import Accuracy`), so it is checked with the spike's olean on `LEAN_PATH` (README). -/

@[expose] public section

namespace K5bStands

open Kernel Kernel.Laws.State Kernel.Step K5bAccuracy

variable {ctx : Ctx} {s t : State} {P : Signal → Prop}

section Walk

variable [Waits]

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

/-! ## What the end of a unit queues -/

/-- An offer queues firings alone, and changes no slot. -/
def Offered (s t : State) : Prop := Adds Shot s t ∧ t.slots = s.slots

theorem Offered.refl (s : State) : Offered s s := ⟨.none rfl rfl, rfl⟩

theorem Offered.trans {u : State} (one : Offered s t) (two : Offered t u) : Offered s u := ⟨one.1.trans two.1, two.2.trans one.2⟩

theorem fireAll_offered (write : Option WriteEvent) (items : List OpenItem) (s : State) : Offered s (Feature.Subscriptions.fireAll write items s) := by
  unfold Feature.Subscriptions.fireAll
  induction items generalizing s with
  | nil => exact .refl s
  | cons item rest next =>
    rw [List.foldl_cons]
    exact Offered.trans ⟨.signal s ⟨item.id, write, rfl⟩, by rw [signal_eq]⟩ (next _)

theorem evaluateItem_offered {item : OpenItem} {trigger : ConditionTrigger} {fires : Bool}
    (ran : Feature.Subscriptions.evaluateItem ctx item trigger s = .ok (t, fires)) : Offered s t := by
  unfold Feature.Subscriptions.evaluateItem at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals first
    | (cases ran; done)
    | (cases ran; exact .refl _)
    | (cases ran; exact ⟨by rw [rekindItem_eq]; exact .none rfl rfl, by rw [rekindItem_eq]⟩)

theorem offerWrites_offered {writes : List WriteEvent} (ran : Feature.Subscriptions.offerWrites ctx writes s = .ok t) : Offered s t := by
  unfold Feature.Subscriptions.offerWrites at ran
  obtain ⟨⟨u, fired⟩, beside, ran⟩ := Laws.ok_bind ran
  cases ran
  unfold Feature.Subscriptions.offerBeside at beside
  refine Laws.Compensation.foldlM_keeps (fun a : State × List OpenItem => Offered s a.1) _ writes _ _ (fun a write c _ held ran => ?_) (Offered.refl s) beside
  obtain ⟨⟨v, struck⟩, walked, ran⟩ := Laws.ok_bind ran
  obtain ⟨⟨firings, dropped⟩, -, ran⟩ := Laws.ok_bind ran
  cases ran
  have toV : Offered s v := by
    refine Laws.Compensation.foldlM_keeps (fun a : State × List OpenItem => Offered s a.1) _ _ (a.1, []) _ (fun b item d _ held ran => ?_) held walked
    obtain ⟨⟨w, fires⟩, evaluated, ran⟩ := Laws.ok_bind ran
    cases ran
    exact held.trans (evaluateItem_offered evaluated)
  refine toV.trans (Offered.trans ⟨by rw [recordDropped_eq]; exact .none rfl rfl, by rw [recordDropped_eq]⟩ (fireAll_offered ..))

theorem offerWrites_none (ran : Feature.Subscriptions.offerWrites ctx [] s = .ok t) : t = s := by
  unfold Feature.Subscriptions.offerWrites Feature.Subscriptions.offerBeside at ran
  cases ran; rfl

/-- What the conclusion of `unit` queues behind `mid`: the batch, then the firings its writes make, then the releases, each under its place, or
under a group root where it ends a body or readies a compensation run. -/
structure Concluded (unit : UnitKey) (mid after : State) (fired releases : List Signal) (grouped : Nat → Option UnitKey) : Prop where
  queue : after.queuedSignals = (mid.batchSignals ++ fired ++ releases).zipIdx.foldl
    (fun queued (signal, index) => queued.insert (batchKey unit grouped index) signal) mid.queuedSignals
  shots : ∀ signal ∈ fired, Shot signal
  held : ∀ signal ∈ releases, ∃ id, signal = .release id
  quiet : mid.writes = [] → fired = [] ∧ releases = []
  roots : ∀ index key, grouped index = some key →
    (∃ id leave writes rule, (mid.batchSignals ++ fired ++ releases)[index]? = some (.complete id leave writes rule) ∧ (mid.slots.multiInstanceMap[id]?).isSome = true) ∨
      ∃ scope trigger ordinal, (mid.batchSignals ++ fired ++ releases)[index]? = some (.compensationReady scope trigger ordinal)

/-- **What the end of a unit queues.** -/
theorem conclude_queues {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (ends : Concludes hooks hookWrites ctx) (written : hooks.written = Feature.Subscriptions.offerWrites)
    {unit : UnitKey} {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId} {start mid after : State}
    (framed : Laws.Step.Framed WellFormed start ctx.program mid) (ran : Step.conclude hooks ctx unit cause element owner mid = .ok after) :
    ∃ fired releases grouped, Concluded unit mid after fired releases grouped := by
  unfold Step.conclude at ran
  obtain ⟨cancelled, fold, ran⟩ := Laws.ok_bind ran
  obtain ⟨folded, ended, ran⟩ := Laws.ok_bind ran
  obtain ⟨-, frames, same⟩ := ends.notified framed ⟨cancelled, fold, ended⟩
  rw [Laws.Step.journalDraft_eq] at ran
  obtain ⟨offered, wrote, ran⟩ := Laws.ok_bind ran
  obtain ⟨groups, keyed, ran⟩ := Laws.ok_bind ran
  split at ran
  · cases ran
  split at ran
  · cases ran
  cases ran
  rw [written] at wrote
  obtain ⟨⟨queued, -, fired, made, shots⟩, slots⟩ := offerWrites_offered wrote
  have batch : (Step.queueReleases ctx folded.writes offered).batchSignals =
      mid.batchSignals ++ fired ++ (Step.releases ctx folded.writes offered).map (.release ·.id) := by
    rw [Laws.Step.queueReleases_eq]; dsimp only; rw [made]; subst same; rfl
  have kept : (Step.queueReleases ctx folded.writes offered).slots = mid.slots := by
    rw [Laws.Step.queueReleases_eq]; dsimp only; rw [slots]; subst same; rfl
  refine ⟨fired, (Step.releases ctx folded.writes offered).map (.release ·.id), fun index => groups[index]?.join, ?_, shots, fun signal inside => ?_, fun unwritten => ?_, fun index key found => ?_⟩
  · refine (congrArg State.queuedSignals (queueBatch_grouped_eq (Step.queueReleases ctx folded.writes offered) unit fun index => groups[index]?.join)).trans ?_
    dsimp only
    rw [batch]
    have : (Step.queueReleases ctx folded.writes offered).queuedSignals = mid.queuedSignals := by
      rw [Laws.Step.queueReleases_eq]; dsimp only; rw [queued]; subst same; rfl
    rw [this]
  · obtain ⟨occurrence, -, rfl⟩ := List.mem_map.mp inside
    exact ⟨_, rfl⟩
  · have none_ : folded.writes = [] := by subst same; exact unwritten
    rw [none_, List.drop_nil] at wrote
    have still := offerWrites_none wrote
    subst still
    dsimp only at made
    refine ⟨by simpa using made, ?_⟩
    rw [none_, Laws.Step.releases_nil]; rfl
  · have each : ∀ (work : SignalWork) (key : UnitKey), Step.groupKey? ctx (Step.queueReleases ctx folded.writes offered) work = .ok (some key) →
        (∃ body, work.completion = true ∧ work.acts = [body] ∧ (mid.slots.multiInstanceMap[body]?).isSome = true) ∨ work.ready.isSome = true := by
      intro work key keyed
      unfold Step.groupKey? at keyed
      obtain ⟨finish, finished, keyed⟩ := Laws.ok_bind keyed
      cases finish with
      | none => exact .inr (Laws.Step.readyKey_ready keyed)
      | some root =>
        have is : (Step.finishOf? ctx (Step.queueReleases ctx folded.writes offered) work).isSome = true := by
          unfold Step.finishKey? at finished
          cases run : Step.finishOf? ctx (Step.queueReleases ctx folded.writes offered) work with
          | none => rw [run] at finished; cases finished
          | some _ => rfl
        obtain ⟨-, completes, body, acts, mapped⟩ := Laws.Step.finishOf_isSome is
        exact .inl ⟨body, completes, acts, kept ▸ mapped⟩
    obtain ⟨signal, at_, holds⟩ := Laws.Step.groupKeys_each (work := signalWork hooks ctx) each keyed index key found
    · rw [batch] at at_
      rcases holds with ⟨body, completes, acts, mapped⟩ | ready
      · cases signal <;> simp only [signalWork, Bool.false_eq_true] at completes
        simp only [signalWork, List.cons.injEq, and_true] at acts
        subst acts
        exact .inl ⟨_, _, _, _, at_, mapped⟩
      · cases signal <;> simp only [signalWork, Option.isSome_none, Bool.false_eq_true] at ready
        exact .inr ⟨_, _, _, at_⟩

/-! ## What a condition's firing queues -/

/-- An element with no envelope, so with no loop: an Event, a start or a Gateway. -/
def Loopless (ctx : Ctx) (id : ElementId) : Prop := (ctx.program.element? id).bind (·.envelope?) = none

theorem Loopless.unlooped {id : ElementId} (loopless : Loopless ctx id) :
    ((ctx.program.element? id).bind (·.envelope?)).bind (·.multiInstance) = none := by
  unfold Loopless at loopless; rw [loopless]; rfl

theorem event_loopless {id : ElementId} (is : ((ctx.program.element? id).bind (·.event?)).isSome = true) : Loopless ctx id := by
  unfold Loopless
  cases found : ctx.program.element? id with
  | none => rfl
  | some element =>
    rw [found] at is
    cases enveloped : element.envelope? with
    | none => exact enveloped
    | some _ => have alone := (enveloped_alone (element := element) (by rw [enveloped]; rfl)).1; rw [Option.bind_some, alone] at is; cases is

theorem gateway_loopless {id : ElementId} (is : ((ctx.program.element? id).bind (·.gateway?)).isSome = true) : Loopless ctx id := by
  unfold Loopless
  cases found : ctx.program.element? id with
  | none => rfl
  | some element =>
    rw [found] at is
    cases enveloped : element.envelope? with
    | none => exact enveloped
    | some _ => have alone := (enveloped_alone (element := element) (by rw [enveloped]; rfl)).2.2; rw [Option.bind_some, alone] at is; cases is

/-- A condition's firing goes to no Activity: an Activity holds no condition of its own. -/
theorem fired_inactive {hooks : Hooks} {work : Feature.Work.WorkHooks} (activities : hooks.triggerActivity = Feature.Work.triggerActivity work Feature.Data.writeOutputs)
    {g : OpenItem} {write : Option WriteEvent} {p : State} (kind : g.kind.view.conditional.isSome = true) (ran : Step.fireItem hooks ctx g (.condition write) p = .ok t) :
    (ctx.program.element? g.element).bind (·.activity?) = none ∧ hooks.trigger ctx g (.condition write) p = .ok t := by
  have jobless : g.kind.view.job.isSome = false := by
    cases job : g.kind.view.job with
    | none => rfl
    | some detail => rw [job_kind job, job_plain] at kind; cases kind
  rw [Laws.Step.fireItem_eq, jobless] at ran
  simp only [Bool.false_eq_true, ite_false] at ran
  cases active : (ctx.program.element? g.element).bind (·.activity?) with
  | none => rw [active] at ran; exact ⟨rfl, ran⟩
  | some found =>
    obtain ⟨header, payload⟩ := found
    rw [active] at ran
    rw [activities] at ran
    dsimp only [Option.elim] at ran
    unfold Feature.Work.triggerActivity at ran; cases ran

/-- **A condition's item, and the Gateway it is an arm of, are of elements that never loop.** -/
theorem fired_loopless (admits : Admits ctx) {g : OpenItem} {p : State} (formed : WellFormed ctx.program p) (openG : g ∈ itemList p.openItems)
    (kind : g.kind.view.conditional.isSome = true) (inactive : (ctx.program.element? g.element).bind (·.activity?) = none) :
    Loopless ctx g.element ∧ ∀ id, g.site = .arm id → Loopless ctx id.element := by
  have fits := (formed.sited g openG).2.2.2
  have declared : ∀ {site : ItemSite}, (((ctx.program.element? g.element).bind (·.event?)).bind (·.2.catch?)).isSome = true → Loopless ctx g.element := fun is => by
    refine event_loopless ?_
    cases found : (ctx.program.element? g.element).bind (·.event?) with
    | none => rw [found] at is; cases is
    | some _ => rfl
  have jobbed : ∀ job, g.kind = .job job → False := fun job is => by rw [is, job_plain] at kind; cases kind
  unfold SiteFits at fits
  cases site : g.site <;> rw [site] at fits <;> dsimp only at fits
  case boundary host =>
    refine ⟨?_, nofun⟩
    unfold Loopless
    cases found : ctx.program.element? g.element with
    | none => rfl
    | some element =>
      have bound := fits.2.1
      unfold Declares at bound
      dsimp only at bound
      rw [admits.unbound _ (by rw [found]; rfl)] at bound; cases bound
  case arm gateway =>
    exact ⟨declared (site := .wait) (by have is := fits.2.1; unfold Declares at is; exact is), fun id same => by
      cases same; have hangs := fits.2.2; unfold HangsOn at hangs; exact gateway_loopless hangs⟩
  case wait =>
    refine ⟨?_, nofun⟩
    rcases fits.2 (.inr (.inr (.inr kind))) with active | is
    · rw [inactive] at active; cases active
    · exact declared (site := .wait) (by unfold Declares at is; exact is)
  case start =>
    refine ⟨?_, nofun⟩
    have is := fits.2
    unfold Declares at is
    obtain ⟨start, member, named, parent⟩ := is
    unfold Loopless
    rw [← named, admits.named start member]
    cases enveloped : start.envelope? with
    | none => exact enveloped
    | some _ => have alone := (enveloped_alone (element := start) (by rw [enveloped]; rfl)).2.1; rw [alone] at parent; cases parent
  case job => obtain ⟨job, is, -⟩ := fits; exact (jobbed job is).elim
  case staged => obtain ⟨job, is, -⟩ := fits; exact (jobbed job is).elim
  case delivery => obtain ⟨job, is, -⟩ := fits; exact (jobbed job is).elim
  case timeout =>
    obtain ⟨⟨timer, is⟩, -⟩ := fits
    rw [is] at kind; cases open_ : timer.incidentOpen <;> simp [OpenKind.view, open_] at kind

/-- An arm's firing ends its Gateway first and its own occurrence last. -/
theorem arm_last {hooks : Feature.Subscriptions.SubscriptionsHooks} {g : OpenItem} {gateway : OccurrenceId} {write : Option WriteEvent} {p : State} (site : g.site = .arm gateway)
    (ran : Feature.Subscriptions.trigger hooks ctx g (.condition write) p = .ok t) :
    ∃ before leave writes rule, t.batchSignals = before ++ [.complete g.id.occurrence leave writes rule] := by
  unfold Feature.Subscriptions.trigger at ran
  split at ran
  · cases ran
  rw [site] at ran
  dsimp only at ran
  split at ran
  · rw [show Feature.Subscriptions.scheduledSignal (.condition write) = false from rfl] at ran
    simp only [Bool.false_eq_true, ite_false] at ran
    unfold Feature.Subscriptions.fireCatch at ran
    obtain ⟨⟨u, values⟩, -, ran⟩ := Laws.ok_bind ran
    obtain ⟨v, -, ran⟩ := Laws.ok_bind ran
    obtain ⟨_, -, ran⟩ := Laws.ok_bind ran
    cases ran
    exact ⟨_, _, _, _, by rw [signal_eq]⟩
  · cases ran

section Lane

variable {base : Program → State → Prop} {pick : Laws.Step.Pick} {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites}
  {work : Feature.Work.WorkHooks} {subscriptions : Feature.Subscriptions.SubscriptionsHooks} {propagation : Feature.Propagation.PropagationHooks}
  {settledAt : State → OccurrenceId → Prop} (lane : Lane ctx base pick hooks hookWrites work subscriptions propagation settledAt)

include lane

/-- **A sole completion run within its unit adds nothing**, where it ends an occurrence that continues into no body. -/
theorem absorb_adds {u v : State} (based : base ctx.program u) (adds : Adds P s u)
    (unlooped : ∀ id leave writes rule, u.batchSignals.drop s.batchSignals.length = [.complete id leave writes rule] →
      ∀ occurrence ∈ u.occurrences, occurrence.id = id → ∀ body, occurrence.continuation ≠ .multiInstance body)
    (ran : Step.absorb hooks ctx s.batchSignals.length u = .ok v) : Adds P s v := by
  rcases Laws.Step.absorb_ok ran with rfl | ⟨id, leave, writes, rule, sole, completed⟩
  · exact adds
  have head : Signal.complete id leave writes rule ∈ allSignals u :=
    List.mem_append_right _ (List.mem_of_mem_drop (i := s.batchSignals.length) (sole ▸ List.mem_singleton_self _))
  have fewer := Laws.State.allSignals_batch (s := u) (List.take_sublist s.batchSignals.length u.batchSignals)
  have free := lane.phases.completeQueued _ _ _ _ _ _ based head
  have cut : Adds P s { u with batchSignals := u.batchSignals.take s.batchSignals.length } := by
    obtain ⟨more, made, -⟩ := adds.batch
    refine .none adds.keyed ?_ fun o inside => adds.roled o inside
    show u.batchSignals.take s.batchSignals.length = s.batchSignals
    rw [made, List.take_left]
  refine cut.trans (complete_adds lane.implies lane.phases lane.pipes lane.contract lane.pipeline lane.unheld
    (lane.phases.dequeue _ _ _ based (Laws.Step.unqueues_take sole)) ?_ free.2 (.inl ⟨u, based, ⟨_, _, _, head⟩, _, _, rfl⟩) (unlooped _ _ _ _ sole) completed)
  exact fun request queued => free.1 request (Laws.State.Queued.shrink (before := u) (after := { u with batchSignals := u.batchSignals.take s.batchSignals.length }) fewer
    (fun _ inside => inside) queued)

end Lane

/-! ## The input that loads a begin -/

/-- What a firing that hands values on leaves in the running batch: its begin alone. A Message's item is no Timer, so its firing leaves no reservation. -/
def Laden (s t : State) : Prop := t.queuedSignals = s.queuedSignals ∧ t.writes = s.writes ∧
  ∃ request, t.batchSignals = s.batchSignals ++ [.begin request]

theorem Laden.begins {u : State} (still : u.queuedSignals = s.queuedSignals ∧ u.batchSignals = s.batchSignals ∧ u.writes = s.writes) (request : BeginRequest) :
    Laden s (u.signal (.begin request)) := by
  rw [signal_eq]; exact ⟨still.1, still.2.2, request, by rw [← still.2.1]⟩

/-- A delivered Message sets no local and no triggered-scope variables. -/
theorem delivered_untargeted (mapped : ctx.program.options.deliveryVariables = .mappedOnly) {data : DeliveryInput} {g : OpenItem} {delivery : DeliveryInput}
    (ran : Feature.Subscriptions.delivered ctx data s = .ok (g, .message delivery)) : Feature.Subscriptions.firedTargets (.message delivery) = ([], []) := by
  unfold Feature.Subscriptions.delivered at ran
  dsimp only at ran
  have off : (ctx.program.options.deliveryVariables == .installs) = false := by rw [mapped]; rfl
  cases trigger : data.trigger with
  | message channel =>
    rw [trigger] at ran
    simp only [off, Bool.not_false, Bool.and_true] at ran
    split at ran
    · cases ran
    split at ran
    · cases ran
    rename_i targets
    split at ran
    · cases ran
    split at ran
    · cases ran
    split at ran
    · cases ran
    split at ran
    · cases ran
    cases ran
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, not_or, Classical.not_not] at targets
    simp only [Feature.Subscriptions.firedTargets, targets.1, targets.2]
  | signal address reach =>
    rw [trigger] at ran
    dsimp only at ran
    repeat' split at ran
    all_goals cases ran

/-- Closing the fired item changes no queue and no write. -/
theorem afterFiring_still (s : State) (g : OpenItem) : (Feature.Subscriptions.afterFiring s g).1.queuedSignals = s.queuedSignals ∧
    (Feature.Subscriptions.afterFiring s g).1.batchSignals = s.batchSignals ∧ (Feature.Subscriptions.afterFiring s g).1.writes = s.writes := by
  have closed := Cut.close s g.id
  unfold Feature.Subscriptions.afterFiring
  split
  · exact ⟨rfl, rfl, rfl⟩
  · dsimp only
    split
    · exact ⟨closed.queues.1, closed.queues.2, closed.log.1⟩
    · rw [openSubscription_eq, putItem_eq]
      exact ⟨closed.queues.1, closed.queues.2, closed.log.1⟩

/-- **An input's firing hands its start nothing, or loads one begin and queues at most a cancellation before it.** -/
theorem valued_or_laden {hooks : Hooks} {subscriptions : Feature.Subscriptions.SubscriptionsHooks} {work : Feature.Work.WorkHooks} {propagation : Feature.Propagation.PropagationHooks}
    (inputs : Inputs ctx hooks) (signals : Signals ctx hooks subscriptions work propagation) (admits : Admits ctx) {g : OpenItem} {fired : Fired}
    (picked : Picked hooks ctx s g fired) (ran : Step.fireItem hooks ctx g fired s = .ok t) : Valued subscriptions ctx g fired s ∨ Laden s t := by
  refine Classical.or_iff_not_imp_right.mpr fun light eventSubProcess parent subscription interrupting state values start admitted unstood => ?_
  refine Classical.byContradiction fun stale => light ?_
  have loaded : values ≠ [] := fun same => stale (.inl same)
  have starts : ((ctx.program.element? g.element).bind (·.start?)).isSome = true := by
    obtain ⟨_, is, -⟩ := Option.bind_eq_some_iff.mp parent; rw [is]; rfl
  cases fired with
  | condition write => exact (stale (signals.valued (.inl ⟨write, rfl⟩) _ parent _ _ _ _ start admitted unstood)).elim
  | signal firing => exact (stale (signals.valued (.inr ⟨firing, rfl⟩) _ parent _ _ _ _ start admitted unstood)).elim
  | timer =>
    unfold Feature.Subscriptions.admitFiring at admitted
    dsimp only at admitted
    repeat' split at admitted
    all_goals cases admitted
    all_goals exact absurd rfl loaded
  | message delivery =>
    have untargeted : Feature.Subscriptions.firedTargets (.message delivery) = ([], []) := by
      rcases picked with ⟨-, _, other⟩ | ⟨data, found⟩
      · cases other
      · rw [inputs.delivered] at found; exact delivered_untargeted inputs.mapped found
    obtain ⟨element, found, isStart⟩ : ∃ element, ctx.program.element? g.element = some element ∧ element.start?.isSome = true := by
      cases found : ctx.program.element? g.element with
      | none => rw [found] at starts; cases starts
      | some element => rw [found] at starts; exact ⟨element, rfl, starts⟩
    have inactive : element.activity? = none ∧ element.event? = none := by cases element <;> simp_all [Element.activity?, Element.event?, Element.start?]
    rcases Laws.Step.fireItem_ok ran with ⟨_, _, active, -⟩ | ran
    · rw [found, Option.bind_some, inactive.1] at active; cases active
    rw [signals.trigger] at ran
    unfold Feature.Subscriptions.trigger at ran
    split at ran
    · cases ran
    dsimp only at ran
    have undue : ∀ {dueMs}, Feature.Subscriptions.jobDue (.message delivery) dueMs s = false := rfl
    split at ran
    case h_1 => simp only [undue, Bool.false_eq_true, ite_false] at ran; split at ran <;> cases ran
    case h_2 => simp only [undue, Bool.false_eq_true, ite_false] at ran; split at ran <;> cases ran
    case h_3 => rw [admits.unbound _ (by rw [found]; rfl)] at ran; cases ran
    case h_4 => rw [found, Option.bind_some, inactive.2] at ran; cases ran
    case h_5 => rw [found, Option.bind_some, inactive.2] at ran; cases ran
    case h_7 => cases ran
    case h_8 => simp only [undue, Bool.false_eq_true, ite_false] at ran; split at ran <;> cases ran
    case h_6 =>
      rw [parent] at ran
      dsimp only at ran
      unfold Feature.Subscriptions.fireEventStart at ran
      dsimp only at ran
      rw [start] at ran
      dsimp only at ran
      have same := Laws.Subscriptions.admitFiring_state admitted
      subst same
      obtain ⟨_, again, ran⟩ := Laws.ok_bind ran
      cases admitted.symm.trans again
      have targets : Feature.Subscriptions.eventStartTargets ctx eventSubProcess g (.message delivery) state = .ok state := by
        unfold Feature.Subscriptions.eventStartTargets; rw [untargeted]; rfl
      obtain ⟨_, targeted, ran⟩ := Laws.ok_bind ran
      cases targets.symm.trans targeted
      rw [unstood] at ran
      simp only [Bool.false_eq_true, ite_false] at ran
      have after := afterFiring_still state g
      split at ran
      · cases ran
        have cleared : ((((state.closeItem g.id).withdrawHost g.scope).withdrawInside g.scope).withdrawHeld g.scope).queuedSignals = state.queuedSignals ∧
            ((((state.closeItem g.id).withdrawHost g.scope).withdrawInside g.scope).withdrawHeld g.scope).batchSignals = state.batchSignals ∧
            ((((state.closeItem g.id).withdrawHost g.scope).withdrawInside g.scope).withdrawHeld g.scope).writes = state.writes := by
          have closed := Cut.close state g.id
          have inside := Cut.inside ((state.closeItem g.id).withdrawHost g.scope) g.scope
          have host : ((state.closeItem g.id).withdrawHost g.scope).queuedSignals = (state.closeItem g.id).queuedSignals ∧
              ((state.closeItem g.id).withdrawHost g.scope).batchSignals = (state.closeItem g.id).batchSignals ∧
              ((state.closeItem g.id).withdrawHost g.scope).writes = (state.closeItem g.id).writes := by
            rcases withdrawHost_cases (state.closeItem g.id) g.scope with same | ⟨host, same⟩ <;> rw [same]
            · exact ⟨rfl, rfl, rfl⟩
            · rw [disarm_def]; exact ⟨rfl, rfl, rfl⟩
          rw [withdrawHeld_eq]
          exact ⟨inside.queues.1.trans (host.1.trans closed.queues.1), inside.queues.2.trans (host.2.1.trans closed.queues.2), inside.log.1.trans (host.2.2.trans closed.log.1)⟩
        exact .begins cleared _
      · split at ran
        · cases ran
          cases reserved : (Feature.Subscriptions.afterFiring state g).2 with
          | none => exact .begins after _
          | some id =>
            exfalso
            have channel : state.openItems = state.openItems ∧ g.kind.view.channel.isSome = true := by
              unfold Feature.Subscriptions.admitFiring at admitted
              dsimp only at admitted
              obtain ⟨_, -, admitted⟩ := Laws.ok_bind admitted
              split at admitted
              · cases admitted
              · rename_i found; rw [found]; exact ⟨rfl, rfl⟩
            have timeless : g.kind.view.timer = none := by
              cases kind : g.kind <;> rw [kind] at channel <;> unfold OpenKind.view at channel ⊢ <;> dsimp only at channel ⊢ <;> first | rfl | cases channel.2 | skip
              all_goals split at channel <;> first | cases channel.2 | rfl
            unfold Feature.Subscriptions.afterFiring at reserved
            rw [timeless] at reserved; cases reserved
        · cases ran
          exact .begins after _

/-! ## The unit that fires a condition -/

/-- An item on a condition waits on its element's own counter. -/
theorem conditional_role {g : OpenItem} {p : State} (formed : WellFormed ctx.program p) (openG : g ∈ itemList p.openItems)
    (kind : g.kind.view.conditional.isSome = true) : g.site.role = .element := by
  have fits := (formed.sited g openG).2.2.2
  have jobbed : ∀ job, g.kind = .job job → False := fun job is => by rw [is, job_plain] at kind; cases kind
  unfold SiteFits at fits
  cases site : g.site <;> rw [site] at fits <;> dsimp only at fits
  case job => obtain ⟨job, is, -⟩ := fits; exact (jobbed job is).elim
  case delivery => obtain ⟨job, is, -⟩ := fits; exact (jobbed job is).elim
  case timeout =>
    obtain ⟨⟨timer, is⟩, -⟩ := fits
    rw [is] at kind; cases open_ : timer.incidentOpen <;> simp [OpenKind.view, open_] at kind
  all_goals rfl

/-- **What a condition's firing leaves**: tame signals behind the running batch, and its own occurrence in no loop. -/
theorem fired_adds {hooks : Hooks} {subscriptions : Feature.Subscriptions.SubscriptionsHooks} {work : Feature.Work.WorkHooks} {propagation : Feature.Propagation.PropagationHooks}
    (signals : Signals ctx hooks subscriptions work propagation) (admits : Admits ctx) {g : OpenItem} {write : Option WriteEvent} {p : State}
    (formed : WellFormed ctx.program p) (loops : Proofs.Concurrency.Looped.OfLoops ctx.program p) (openG : g ∈ itemList p.openItems)
    (kind : g.kind.view.conditional.isSome = true) (ran : Step.fireItem hooks ctx g (.condition write) p = .ok t) :
    Adds (Tame g) p t ∧ (∀ o ∈ t.occurrences, o.id = g.id.occurrence → ∀ body, o.continuation ≠ .multiInstance body) ∧
      Loopless ctx g.id.occurrence.element ∧ (∀ id, g.site = .arm id → Loopless ctx id.element) ∧
      ∀ id, g.site = .arm id → ∃ before leave writes rule, t.batchSignals = before ++ [.complete g.id.occurrence leave writes rule] := by
  obtain ⟨inactive, triggered⟩ := fired_inactive signals.activities kind ran
  obtain ⟨own, arms⟩ := fired_loopless admits formed openG kind inactive
  rw [signals.trigger] at triggered
  obtain ⟨anchor, anchored, named, element, -⟩ := formed.owned.itemOccurrences g openG
  have same : g.id.occurrence.element = g.element := by rw [← named, formed.owned.occurrenceElements anchor anchored, element]
  have adds : Adds (Tame g) p t := by
    rcases trigger_left (stands_flow signals.flow) admits.unbound formed openG (signals.valued (.inl ⟨write, rfl⟩)) triggered with ⟨q, queued, fires⟩ | ⟨scheduled, -⟩
    · rcases queued with rfl | ⟨_, _, _, -, rfl⟩
      · exact fires.adds
      · exact (Adds.signal p ⟨nofun, nofun⟩).trans fires.adds
    · cases scheduled
  refine ⟨adds, fun o inside is body => ?_, same ▸ own, arms, fun id site => arm_last site triggered⟩
  rcases adds.roled o inside with ⟨old, stood, id, -, continued⟩ | flows
  · rw [← continued]
    have role : old.role = .element := (formed.itemRoles g openG old stood (id.trans is)).trans (conditional_role formed openG kind)
    refine loops.unlooped stood role ?_ body
    rw [← formed.owned.occurrenceElements old stood, id, is, same]
    exact own.unlooped
  · exact flows body

/-- A body stands on an element with an envelope, so a loopless one is no running loop's. -/
theorem Loopless.unmapped {id : OccurrenceId} (loopless : Loopless ctx id.element) (framed : Proofs.MultiInstance.Framed ctx.program s) :
    (s.slots.multiInstanceMap[id]?).isSome = false := by
  cases found : s.slots.multiInstanceMap[id]? with
  | none => rfl
  | some record =>
    obtain ⟨body, stands, named, -, role⟩ := (framed.2.framed (record.asRun id) (by
      rw [multiInstances_eq, mem_multiInstanceList, run_occurrence, found, run_eq]
      simp only [MultiInstanceRun.asRecord])).owned.body
    have looped := framed.1.bodyRoles body stands role
    rw [← framed.1.owned.occurrenceElements body stands, named, run_occurrence, loopless.unlooped] at looped
    cases looped

/-- What a unit leaves queued where nothing it queued ends a body: what stood queued, and its own batch, each signal under its place. -/
structure Behaved (unit : UnitKey) (sigs : List Signal) (s t : State) : Prop where
  old : ∀ {key signal}, t.queuedSignals[key]? = some signal →
    s.queuedSignals[key]? = some signal ∨ ∃ index, key = unit.signalUnit index ∧ sigs[index]? = some signal
  kept : ∀ {key signal}, s.queuedSignals[key]? = some signal → (∀ index, key ≠ unit.signalUnit index) → t.queuedSignals[key]? = some signal

theorem Concluded.behaved {unit : UnitKey} {mid after : State} {fired releases : List Signal} {grouped : Nat → Option UnitKey}
    (concluded : Concluded unit mid after fired releases grouped) (keyed : mid.queuedSignals = s.queuedSignals)
    (none_ : ∀ index, grouped index = none) : Behaved unit (mid.batchSignals ++ fired ++ releases) s after := by
  have place : ∀ index, signalPlace grouped index = index := fun index => by
    induction index with
    | zero => rfl
    | succ index next => rw [signalPlace, next, none_]; rfl
  have key : batchKey unit grouped = unit.signalUnit := funext fun index => by rw [batchKey_none (none_ index), place]
  have queue := concluded.queue
  rw [key, keyed] at queue
  refine ⟨fun {at_ signal} found => ?_, fun {at_ signal} found apart => ?_⟩
  · rw [queue] at found
    rcases foldl_insert_getElem? _ _ _ _ _ found with ⟨index, is, inside⟩ | old
    · exact .inr ⟨index, is, (List.mem_zipIdx_iff_getElem?.mp inside)⟩
    · exact .inl old
  · rw [queue]
    exact Proofs.Compensation.foldl_insert_keeps _ _ _ _ _ found fun entry _ same => apart entry.2 same.symm

section Unit

variable {base : Program → State → Prop} {pick : Laws.Step.Pick}
  {work : Feature.Work.WorkHooks} {subscriptions : Feature.Subscriptions.SubscriptionsHooks} {propagation : Feature.Propagation.PropagationHooks}
  {settledAt : State → OccurrenceId → Prop} (lane : Lane ctx base pick Registry.hooks Proofs.Step.registeredWrites work subscriptions propagation settledAt)

include lane

/-- **What the unit that fires a condition leaves queued**: what else stood queued, and its own batch under its own places. -/
theorem fired_behaves (ends : Concludes Registry.hooks Proofs.Step.registeredWrites ctx) (pipeline : Laws.Step.PipelineKeeps Registry.hooks base)
    {unit : UnitKey} {start after : State} (entered : base ctx.program { s with issuing := unit, issueNext := 0 })
    (framed : Laws.Step.Framed WellFormed start ctx.program { s with issuing := unit, issueNext := 0 })
    (loops : Proofs.Concurrency.Looped.OfLoops ctx.program s) (instances : Proofs.MultiInstance.Framed ctx.program { s with issuing := unit, issueNext := 0 })
    (empty : s.batchSignals = [])
    {key : ItemKey} {write : Option WriteEvent} (picked : pick.TakesSignal s.queuedSignals unit (.fire key (.condition write)))
    {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId}
    (ran : Step.microStep Registry.hooks ctx unit cause element owner (Step.dispatchSignal Registry.hooks ctx (.fire key (.condition write)))
      { s with queuedSignals := s.queuedSignals.erase unit } = .ok after) :
    ∃ sigs, Behaved unit sigs { s with queuedSignals := s.queuedSignals.erase unit } after := by
  obtain ⟨-, -, next, mid, dispatched, absorbed, concluded⟩ := Laws.Step.microStep_ok ran
  have facts := Proofs.State.stateFacts
  obtain ⟨p, is⟩ : ∃ p, p = { s with queuedSignals := s.queuedSignals.erase unit, issuing := unit, issueNext := 0 } := ⟨_, rfl⟩
  have basedP : base ctx.program p := is ▸ lane.phases.unqueue _ _ _ rfl entered
  have formedP := lane.implies _ _ basedP
  have basedN := Laws.Step.signal_keeps lane.contract lane.phases facts pipeline entered rfl picked dispatched
  have framedN := Laws.Step.signal_keeps (pick := .free) (ends.framing.contract _) (ends.framing.body _) facts (ends.framing.pipeline _) framed rfl picked.queued dispatched
  have framedM := Laws.Step.absorb_keeps (ends.framing.body _) (ends.framing.pipeline _) framedN absorbed
  have phases := Proofs.MultiInstance.framed_phases.toBodyPhases
  have pipe := Laws.Step.complete_keeps Proofs.MultiInstance.framed_contract phases (Proofs.MultiInstance.runsFramed_pipelinePhases Proofs.Step.pipelinePhases) facts
  have instancesN := Laws.Step.signal_keeps (pick := .free) Proofs.MultiInstance.framed_contract phases facts pipe instances rfl picked.queued dispatched
  have instancesM := Laws.Step.absorb_keeps phases pipe instancesN absorbed
  have loopsP : Proofs.Concurrency.Looped.OfLoops ctx.program p := loops.shrink (by rw [is]; exact fun _ inside => inside)
    (by rw [is]; exact allSignals_unqueue (s := s)) (by rw [is]; exact fun _ inside => inside)
  have emptyP : p.batchSignals = [] := by rw [is]; exact empty
  have absorbs : ∀ u, (∀ id leave writes rule, u.batchSignals ≠ [.complete id leave writes rule]) → Step.absorb Registry.hooks ctx s.batchSignals.length u = .ok mid → mid = u := by
    intro u sole ran
    rcases Laws.Step.absorb_ok ran with rfl | ⟨id, leave, writes, rule, only, -⟩
    · rfl
    · rw [empty] at only; exact (sole _ _ _ _ only).elim
  have adds : Adds (fun signal => (∀ id leave writes rule, signal = .complete id leave writes rule → Loopless ctx id.element) ∧
      ∀ scope trigger ordinal, signal ≠ .compensationReady scope trigger ordinal) p mid := by
    rcases fire_ran dispatched with ⟨g, stored, fires⟩ | ⟨-, same⟩
    · have openG : g ∈ itemList p.openItems := by rw [is]; exact mem_itemList.mpr ⟨_, stored⟩
      obtain rfl := (lane.implies _ _ entered).distinct.items _ _ stored
      have kind : g.kind.view.conditional.isSome = true :=
        ((lane.implies _ _ entered).queue.fires _ _ (mem_allSignals_of picked.queued)).1.2 g (mem_itemList.mpr ⟨_, stored⟩) rfl
      obtain ⟨adds, own, loopless, arms, last⟩ := fired_adds lane.signals lane.admits formedP loopsP openG kind (by rw [is]; exact fires)
      have all := absorb_adds lane basedN adds (fun id leave writes rule sole o inside named => ?_) (by rw [emptyP, ← empty]; exact absorbed)
      · refine all.imp fun signal tame => ⟨fun id leave writes rule same => ?_, tame.2⟩
        rcases tame.1 _ _ _ _ same with rfl | site
        · exact loopless
        · exact arms id site
      · rw [emptyP] at sole
        change next.batchSignals = _ at sole
        have ownId : id = g.id.occurrence := by
          obtain ⟨more, made, holds⟩ := adds.batch
          rw [emptyP, List.nil_append] at made
          rcases (holds (.complete id leave writes rule) (by rw [← made, sole]; exact List.mem_singleton_self _)).1 _ _ _ _ rfl with same | site
          · exact same
          · obtain ⟨before, _, _, _, ending⟩ := last id site
            rw [sole] at ending
            have := congrArg List.getLast? ending
            rw [List.getLast?_append] at this
            simp only [List.getLast?_singleton, Option.some_or, Option.some.injEq, Signal.complete.injEq] at this
            exact this.1
        exact own o inside (named.trans ownId)
    · subst same
      have := absorbs _ (fun _ _ _ _ sole => by rw [empty] at sole; cases sole) absorbed
      rw [this, is]; exact .none rfl rfl
  obtain ⟨fired, releases, grouped, made⟩ := conclude_queues ends lane.signals.written framedM concluded
  refine ⟨_, made.behaved (adds.keyed.trans (by rw [is])) fun index => ?_⟩
  cases found : grouped index with
  | none => rfl
  | some root =>
    exfalso
    have among : ∀ signal, (mid.batchSignals ++ fired ++ releases)[index]? = some signal → signal ∈ mid.batchSignals ∨ Shot signal ∨ ∃ id, signal = .release id := fun signal at_ => by
      rcases List.mem_append.mp (List.mem_of_getElem? at_) with inside | released
      · exact (List.mem_append.mp inside).imp_right fun shot => .inl (made.shots _ shot)
      · exact .inr (.inr (made.held _ released))
    obtain ⟨more, batch, tame⟩ := adds.batch
    rw [emptyP, List.nil_append] at batch
    rcases made.roots _ _ found with ⟨id, leave, writes, rule, at_, mapped⟩ | ⟨scope, trigger, ordinal, at_⟩
    · rcases among _ at_ with inside | ⟨_, _, same⟩ | ⟨_, same⟩
      · rw [((tame _ (batch ▸ inside)).1 _ _ _ _ rfl).unmapped instancesM] at mapped; cases mapped
      · cases same
      · cases same
    · rcases among _ at_ with inside | ⟨_, _, same⟩ | ⟨_, same⟩
      · exact (tame _ (batch ▸ inside)).2 _ _ _ rfl
      · cases same
      · cases same

end Unit

end Walk

/-! ## The stages of a closure -/

section Modes

theorem Settled.mode {one two : Waits} (may : ∀ key write, one.may key → Signal.fire key (.condition write) ∈ allSignals s → two.may key)
    (settled : @Settled one ctx s) : @Settled two ctx s := fun item inside trigger condition => by
  rcases settled item inside trigger condition with accurate | ⟨key, write, named, queued, removes⟩ | waits
  · exact .inl accurate
  · exact .inr (.inl ⟨key, write, may key write named queued, queued, removes⟩)
  · exact .inr (.inr waits)

/-- A signal that begins nothing needs the same in every mode. -/
theorem Sorted.unbegun {one two : Waits} {signal : Signal} (plain : ∀ request, signal ≠ .begin request) (sorted : @Sorted one ctx signal) : @Sorted two ctx signal :=
  @Sorted.mk two _ _ (@Sorted.begins one _ _ sorted) (@Sorted.offered one _ _ sorted) (@Sorted.firing one _ _ sorted)
    (fun request same => absurd same (plain request)) (@Sorted.bare one _ _ sorted)

theorem Sorts.mode {one two : Waits} (signals : ∀ signal ∈ allSignals s, @Sorted one ctx signal → @Sorted two ctx signal) (sorts : @Sorts one ctx s) : @Sorts two ctx s :=
  @Sorts.mk two _ _ (fun signal inside => ⟨signals signal inside (@Sorts.signals one _ _ sorts signal inside).1, (@Sorts.signals one _ _ sorts signal inside).2⟩)
    (@Sorts.stood one _ _ sorts) (@Sorts.undeferred one _ _ sorts) (@Sorts.starts one _ _ sorts) (@Sorts.single one _ _ sorts) (@Sorts.unhung one _ _ sorts)
    (@Sorts.lasting one _ _ sorts) (@Sorts.silent one _ _ sorts) (@Sorts.heard one _ _ sorts)

theorem Rests.mode {one two : Waits} (may : ∀ key write, one.may key → Signal.fire key (.condition write) ∈ allSignals s → two.may key)
    (signals : ∀ signal ∈ allSignals s, @Sorted one ctx signal → @Sorted two ctx signal) (rests : @Rests one ctx s) : @Rests two ctx s :=
  @Rests.mk two _ _ (Settled.mode may (@Rests.settled one _ _ rests)) (@Rests.drained one _ _ rests) (Sorts.mode signals (@Rests.sorts one _ _ rests))
    (@Rests.batches one _ _ rests)

end Modes

open Kernel.Proofs.Concurrency (Metered.MReaches Metered.Metered Metered.Action Metered.Moves Schedules.general Schedules.groupRoot Schedules.enabledFixed)

/-- The items whose firing stands queued in batch `k`. -/
def Due (s : State) (k : UnitKey) (key : ItemKey) : Prop := ∃ unit write, s.queuedSignals[unit]? = some (.fire key (.condition write)) ∧ batchOf unit = k

/-- No firing is named and no begin carries writes: every condition is accurate, or its instance not started. -/
@[reducible] def calm : Waits := .only fun _ => False

/-- **A batch of firings runs**: only its own firings may withdraw a stale condition, they stand before its releases, and nothing else is offered. -/
structure Falling (ctx : Ctx) (m : Metered.Metered) (k : UnitKey) : Prop where
  rests : @Rests (.only (Due m.state k)) ctx m.state
  round : m.round = []
  plain : ∀ {key signal}, m.state.queuedSignals[key]? = some signal → Schedules.groupRoot key = false
  drains : m.draining = some k ∨ ∀ {key signal}, m.state.queuedSignals[key]? = some signal → batchOf key = k
  placed : ∀ {key signal}, m.state.queuedSignals[key]? = some signal → batchOf key = k → ∃ index, key = k.signalUnit index ∧ (Shot signal ∨ ∃ id, signal = .release id)
  ordered : ∀ {i j signal id}, m.state.queuedSignals[k.signalUnit i]? = some signal → Shot signal →
    m.state.queuedSignals[k.signalUnit j]? = some (.release id) → i < j
  shot : ∃ key signal, m.state.queuedSignals[key]? = some signal ∧ batchOf key = k ∧ Shot signal

/-- **One begin alone is queued**, which may carry writes. -/
structure Loading (ctx : Ctx) (m : Metered.Metered) : Prop where
  rests : @Rests (.only (fun _ => False) True) ctx m.state
  round : m.round = []
  alone : ∃ unit request, m.state.queuedSignals[unit]? = some (.begin request) ∧ Schedules.groupRoot unit = false ∧
    ∀ {key signal}, m.state.queuedSignals[key]? = some signal → key = unit

/-- Where a closure of stage one stands between two units. -/
inductive Stage (ctx : Ctx) (m : Metered.Metered) : Prop where
  | calm (rests : @Rests calm ctx m.state)
  | falling (k : UnitKey) (falling : Falling ctx m k)
  | loading (loading : Loading ctx m)

/-- What the stages read beside the conditions: `Beside`, and the two invariants of the loops. -/
structure Keep (program : Program) (s : State) : Prop where
  beside : Beside program s
  instances : Proofs.MultiInstance.Framed program s
  loops : Proofs.Concurrency.Looped.Held program s

theorem framed_complete : Laws.Step.PipelineKeeps Registry.hooks Proofs.MultiInstance.Framed :=
  Laws.Step.complete_keeps Proofs.MultiInstance.framed_contract Proofs.MultiInstance.framed_phases.toBodyPhases
    (Proofs.MultiInstance.runsFramed_pipelinePhases Proofs.Step.pipelinePhases) Proofs.State.stateFacts

theorem keep_extras (plain : Proofs.Concurrency.Absence.Plain ctx.program) (il : Laws.IL.ILNested ctx.program) :
    Extras ctx Registry.hooks (Keep ctx.program) where
  steps unit state after keep between step := {
    beside := (@beside_extras _ .all plain il).steps _ _ _ keep.beside between step
    instances := (Laws.Step.fireStep_carries Proofs.MultiInstance.framed_contract Proofs.MultiInstance.framed_phases.toClosurePhases Proofs.State.stateFacts
      framed_complete Proofs.Step.registered_framing (fun _ _ kept => kept.1) keep.instances between step).1
    loops := (Laws.Step.fireStep_carries Proofs.Concurrency.Looped.loops_contract Proofs.Concurrency.Looped.loops_phases.toClosurePhases Proofs.State.stateFacts
      Proofs.Concurrency.Looped.loops_complete Proofs.Step.registered_framing (fun _ _ kept => kept.1) keep.loops between step).1 }
  cleared state keep := {
    beside := (@beside_extras _ .all plain il).cleared _ keep.beside
    instances := Proofs.MultiInstance.framed_phases.toClosurePhases.unreport _ _ keep.instances
    loops := Proofs.Concurrency.Looped.loops_phases.toClosurePhases.unreport _ _ keep.loops }
  stands state keep batch := (@beside_extras _ .all plain il).stands _ keep.beside batch

/-- What the closure carries whatever its stage. -/
def Carried (ctx : Ctx) (s : State) : Prop := (Proofs.Concurrency.Absence.Held ctx.program s ∧ Laws.Step.Between s) ∧ Keep ctx.program s

/-- A key lies apart from what it was pushed on. -/
theorem signalUnit_ne (unit : UnitKey) (index : Nat) : unit.signalUnit index ≠ unit := fun same => by
  have := congrArg (fun key : UnitKey => key.path.length) same
  simp [UnitKey.signalUnit] at this

/-- One batch's keys lie in their index order. -/
theorem siblings_lt (unit : UnitKey) {i j : Nat} (lt : i < j) : UnitKey.breadth.val (unit.signalUnit i) (unit.signalUnit j) = .lt := by
  refine (Laws.State.UnitKey.breadth_siblings unit (.signal i) (.signal j)).trans ?_
  show compareLex _ _ _ _ = _
  simp only [compareLex, compareOn, UnitStep.stepRank, Std.ReflCmp.compare_self, Ordering.eq_then, Nat.compare_eq_lt.mpr lt]
  rfl

/-- The queue without one of its keys. -/
theorem erased {map : UnitKey} {signal : Signal} {unit : UnitKey} : (s.queuedSignals.erase unit)[map]? = some signal ↔ s.queuedSignals[map]? = some signal ∧ map ≠ unit := by
  rw [Std.ExtTreeMap.getElem?_erase]
  split
  · rename_i same; exact ⟨nofun, fun both => absurd (Std.LawfulEqOrd.eq_of_compare same).symm both.2⟩
  · rename_i other; exact ⟨fun found => ⟨found, fun same => other (by rw [same]; exact Std.ReflCmp.compare_self)⟩, fun both => both.1⟩

theorem Rests.unreport [Waits] (rests : Rests ctx s) : Rests ctx { s with reporting := [] } :=
  ⟨rests.settled.same rfl rfl rfl rfl rfl fun _ inside => inside, rests.drained, rests.sorts.same rfl rfl rfl rfl, rests.batches⟩

/-- What the schedule offers while a signal is queued and no group root is: a batch's least signal, of the batch that drains if one does. -/
theorem offered {d : Option UnitKey} {idle : List ScopeOccurrence} {k : UnitKey} (plain : ∀ {key signal}, s.queuedSignals[key]? = some signal → Schedules.groupRoot key = false)
    (drains : d = some k ∨ ∀ {key signal}, s.queuedSignals[key]? = some signal → batchOf key = k)
    {at_ : UnitKey} {signal : Signal} (queued : s.queuedSignals[at_]? = some signal) (batch : batchOf at_ = k) :
    Schedules.enabledFixed s d idle ≠ [] ∧ ∀ e ∈ Schedules.enabledFixed s d idle, ∃ unit next, e = .signal unit next (batchOf unit) ∧ s.queuedSignals[unit]? = some next ∧
      batchOf unit = k ∧ ∀ {key other}, s.queuedSignals[key]? = some other → batchOf key = k → UnitKey.breadth.val key unit ≠ .lt := by
  rw [K5bAlong.fixed_plain fun _ _ => plain]
  obtain ⟨heads, some_, drained⟩ := Laws.Step.enabled_heads (d := d) (idle := idle) queued
  have spec := Laws.Step.headsOf_spec s
  refine ⟨some_, fun e member => ?_⟩
  obtain ⟨p, head, is, lies⟩ : ∃ p ∈ Laws.Step.headsOf s, e = .signal p.1 p.2 (batchOf p.1) ∧ batchOf p.1 = k := by
    rcases drains with drains | only
    · obtain ⟨p, head, is, lies⟩ := drained (batch ▸ drains) e member; exact ⟨p, head, is, lies.trans batch⟩
    · obtain ⟨p, head, is⟩ := heads e member
      exact ⟨p, head, is, only (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (spec.within _ head))⟩
  exact ⟨p.1, p.2, is, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (spec.within _ head), lies, fun {key other} there same =>
    spec.least p head (key, other) (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr there) (same.trans lies.symm)⟩

section Stages

variable (wired : Wired ctx)

include wired

/-- **The unit that fires a doomed batch's next firing**: what that firing withdrew is gone, so only the batch's other firings are still named. -/
theorem falls {k unit : UnitKey} {key : ItemKey} {write : Option WriteEvent} {after : State} (carried : Carried ctx s) (rests : @Rests (.only (Due s k)) ctx s)
    (queued : s.queuedSignals[unit]? = some (.fire key (.condition write)))
    {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId}
    (ran : Step.microStep Registry.hooks ctx unit cause element owner (Step.dispatchSignal Registry.hooks ctx (.fire key (.condition write)))
      { s with queuedSignals := s.queuedSignals.erase unit } = .ok after) :
    @Rests (.only fun other => Due s k other ∧ other ≠ key) ctx after ∧ ∃ sigs, Behaved unit sigs { s with queuedSignals := s.queuedSignals.erase unit } after := by
  have opened := Laws.Step.microStep_ok ran
  have facts := Proofs.State.stateFacts
  have closing := Proofs.Concurrency.Absence.absent_phases.toClosurePhases
  have formed : WellFormed ctx.program s := carried.1.1.1
  have enters := closing.enterUnit _ _ _ carried.1.1 opened.1 opened.2.1 carried.1.2
  have framed : Laws.Step.Framed WellFormed { s with issuing := unit, issueNext := 0 } ctx.program { s with issuing := unit, issueNext := 0 } :=
    ⟨Proofs.Step.registered_framing.phases.enterUnit _ _ _ formed opened.1 opened.2.1 carried.1.2, ⟨rfl, rfl⟩, .refl _, .refl _, .refl _⟩
  have pipeline := Proofs.Concurrency.Absence.absent_complete
  have empty := (@Rests.batches (.only (Due s k)) _ _ rests).1
  letI other : Waits := .only fun other => Due s k other ∧ other ≠ key
  have lane := wired.lane
  refine ⟨lane.unit (s := { s with queuedSignals := s.queuedSignals.erase unit }) wired.concludes formed rfl (fun next dispatched =>
    ⟨Laws.Step.signal_keeps lane.contract lane.phases facts pipeline enters rfl queued dispatched,
      Laws.Step.signal_keeps (pick := .free) (Proofs.Step.registered_framing.contract _) (Proofs.Step.registered_framing.body _) facts
        (Proofs.Step.registered_framing.pipeline _) framed rfl queued dispatched, ?_⟩) ran,
    fired_behaves lane wired.concludes pipeline enters framed carried.2.loops.2
      (Proofs.MultiInstance.framed_phases.toClosurePhases.enterUnit _ _ _ carried.2.instances opened.1 opened.2.1 carried.1.2) empty queued ran⟩
  have standing := (keep_extras wired.plain wired.nested).stands _ carried.2 empty
  obtain ⟨p, is⟩ : ∃ p, p = { s with queuedSignals := s.queuedSignals.erase unit, issuing := unit, issueNext := 0 } := ⟨_, rfl⟩
  have formedP : WellFormed ctx.program p := is ▸ (lane.implies _ _ (lane.phases.unqueue _ _ _ rfl enters))
  have popped : ∀ signal ∈ allSignals s, signal = .fire key (.condition write) ∨ signal ∈ allSignals p := is ▸ popped_signals queued
  have fewer : ∀ signal ∈ allSignals p, signal ∈ allSignals s := is ▸ allSignals_unqueue
  have sorted : Sorts ctx s := Sorts.mode (one := .only (Due s k)) (two := other) (fun _ _ => Sorted.mode (one := .only (Due s k)) (two := other) id) (@Rests.sorts (.only (Due s k)) _ _ rests)
  have sortedP : Sorts ctx p := by
    rw [is]; exact sorted.taken (allSignals_unqueue (s := s)) (fun _ inside => inside) rfl (fun _ inside => inside) (.of rfl) rfl
  have settledB : ∀ g, s.openItems[key]? = some g → SettledBut ctx s g (.condition write) := fun g stored item inside trigger condition => by
    obtain rfl := formed.distinct.items _ _ stored
    rcases @Rests.settled (.only (Due s k)) _ _ rests item inside trigger condition with accurate | ⟨by_, reads, may, waits, removes⟩ | waits
    · exact .inl accurate
    · by_cases same : by_ = g.id
      · subst same; exact .inr (.inr ⟨⟨write, rfl⟩, removes⟩)
      · exact .inr (.inl (.inl ⟨by_, reads, ⟨may, same⟩, waits, removes⟩))
    · exact .inr (.inl (.inr waits))
  have drained := @Rests.drained (.only (Due s k)) _ _ rests
  rcases fire_ran dispatched with ⟨g, stored, fires⟩ | ⟨gone, same⟩
  · change s.openItems[key]? = some g at stored
    have settled := settledB g stored
    obtain rfl := formed.distinct.items _ _ stored
    rw [← is] at fires
    exact fireItem_upkept lane.admits.plain lane.signals.trigger lane.signals.flow lane.signals.activities lane.admits.unbound formed
      (hosts_of formed standing.owners lane.admits.unbound) settled (Nat.le_of_eq drained) (mem_itemList.mpr ⟨_, stored⟩) sortedP
      (.inr ⟨⟨write, .inl rfl⟩, ⟨by rw [is], by rw [is], by rw [is], by rw [is], by rw [is], by rw [is], fewer, by rw [is]; exact (Rekinds.refl s).items⟩, by rw [is], formedP, popped⟩)
      (lane.signals.valued (.inl ⟨write, rfl⟩)) fires
  · subst same
    rw [← is]
    refine Settled.upkept (fun item inside trigger condition => ?_) (by rw [is]; exact Nat.le_of_eq drained) sortedP
    rcases @Rests.settled (.only (Due s k)) _ _ rests item (by rw [is] at inside; exact inside) trigger condition with
      accurate | ⟨by_, reads, may, waits, f, withdraw, stored, withdraws, struck⟩ | ⟨at_, root, request, waits, lies⟩
    · exact .inl (accurate.reads (by rw [is]) (by rw [is]) (by rw [is]) (by rw [is]))
    · refine .inr (.inl ⟨by_, reads, ⟨may, fun same => ?_⟩, (popped _ waits).resolve_left fun same => ?_, f, withdraw, by rw [is]; exact stored, withdraws,
        struck.congr (by rw [is]) (by rw [is]) rfl rfl rfl⟩)
      · subst same; change s.openItems[_]? = none at gone; rw [stored] at gone; cases gone
      · cases same; change s.openItems[_]? = none at gone; rw [stored] at gone; cases gone
    · exact .inr (.inr ⟨at_, by rw [calledRoot_same (by rw [is])]; exact root, request, (popped _ waits).resolve_left nofun, lies⟩)

/-- What any move of the closure carries. -/
theorem carried_moves {m m' : Metered.Metered} {a : Metered.Action} (carried : Carried ctx m.state) (move : Metered.Moves Registry.hooks (Schedules.general ctx) m a m') :
    Carried ctx m'.state := by
  letI : Waits := calm
  obtain ⟨key, left, step, same⟩ := Proofs.Concurrency.Schedules.general_moves move
  have extras := keep_extras wired.plain wired.nested
  have closing := Proofs.Concurrency.Absence.absent_phases.toClosurePhases
  have next := Laws.Step.fireStep_carries Proofs.Concurrency.Absence.absent_contract closing Proofs.State.stateFacts Proofs.Concurrency.Absence.absent_complete
    wired.concludes.framing (fun _ _ kept => kept.1) carried.1.1 carried.1.2 step
  rw [same]
  exact ⟨⟨closing.unreport _ _ next.1, next.2.untabled, next.2.seed, next.2.seeded⟩, extras.cleared _ (extras.steps _ _ _ carried.2 carried.1.2 step)⟩

/-- A calm closure stays calm. -/
theorem calm_moves {m m' : Metered.Metered} {a : Metered.Action} (carried : Carried ctx m.state) (rests : @Rests calm ctx m.state)
    (move : Metered.Moves Registry.hooks (Schedules.general ctx) m a m') : @Rests calm ctx m'.state := by
  letI mode : Waits := calm
  obtain ⟨key, left, step, same⟩ := Proofs.Concurrency.Schedules.general_moves move
  have next := wired.lane.step wired.idles wired.concludes Proofs.Concurrency.Absence.absent_complete Proofs.Concurrency.Absence.absent_phases.toClosurePhases
    carried.1.1 carried.1.2 rests ((keep_extras wired.plain wired.nested).stands _ carried.2 rests.batches.1) (fun none_ => none_.elim) step
  rw [same]
  exact ⟨next.settled.same rfl rfl rfl rfl rfl fun _ inside => inside, next.drained, next.sorts.same rfl rfl rfl rfl, next.batches⟩

/-- **A falling batch falls on, or is spent.** -/
theorem falling_moves {m m' : Metered.Metered} {a : Metered.Action} {k : UnitKey} (carried : Carried ctx m.state) (falling : Falling ctx m k)
    (move : Metered.Moves Registry.hooks (Schedules.general ctx) m a m') : Stage ctx m' := by
  letI : Waits := calm
  obtain ⟨at_, _, there, lies, key₀, write₀, rfl⟩ := falling.shot
  have offers := fun idle => offered (d := m.draining) (idle := idle) falling.plain falling.drains there lies
  cases move with
  | join running next spends ran =>
    rcases next with later | ⟨-, rest, -⟩
    · rw [falling.round] at later; cases later
    · exact absurd rest (offers _).1
  | @unit e key after running empty picked spends ran =>
    obtain ⟨unit, next, rfl, queued, batch, least⟩ := (offers _).2 _ picked
    obtain ⟨j, unitIs, sort⟩ := falling.placed queued batch
    obtain ⟨i, atIs, -⟩ := falling.placed there lies
    obtain ⟨fires, write, rfl⟩ : Shot next := sort.resolve_right fun ⟨id, release⟩ => by
      subst release unitIs atIs
      exact least there lies (siblings_lt k (falling.ordered there ⟨_, _, rfl⟩ queued))
    obtain ⟨rfl, stepped⟩ := Laws.Step.runEnabled_signal ran
    obtain ⟨rests, sigs, behaved⟩ := falls wired carried falling.rests queued stepped
    have apart : key ≠ k := unitIs ▸ signalUnit_ne k j
    have old : ∀ {other signal}, after.queuedSignals[other]? = some signal → batchOf other = k → m.state.queuedSignals[other]? = some signal := fun found same => by
      rcases behaved.old found with stood | ⟨index, is, -⟩
      · exact (erased.mp stood).1
      · rw [is, Laws.Step.batchOf_signalUnit] at same; exact absurd same apart
    have kept : ∀ {other signal}, m.state.queuedSignals[other]? = some signal → batchOf other = k → other ≠ key → after.queuedSignals[other]? = some signal := fun found same other =>
      behaved.kept (erased.mpr ⟨found, other⟩) fun index is => by rw [is, Laws.Step.batchOf_signalUnit] at same; exact apart same
    have due : ∀ other, (Due m.state k other ∧ other ≠ fires) → Due after k other := fun other ⟨⟨unit, reads, found, same⟩, differs⟩ =>
      ⟨unit, reads, kept found same fun is => by subst is; rw [queued] at found; cases found; exact differs rfl, same⟩
    have ungrouped : ∀ {other signal}, after.queuedSignals[other]? = some signal → Schedules.groupRoot other = false := fun found => by
      rcases behaved.old found with stood | ⟨index, is, -⟩
      · exact falling.plain (erased.mp stood).1
      · rw [is]; exact Proofs.Concurrency.Schedules.not_grouped_push
    by_cases more : ∃ other signal, after.queuedSignals[other]? = some signal ∧ batchOf other = k ∧ Shot signal
    · refine .falling k ⟨Rests.mode (one := .only fun other => Due m.state k other ∧ other ≠ fires) (two := .only (Due after k)) (fun other _ named _ => due other named)
        (fun _ _ => Sorted.mode (one := .only fun other => Due m.state k other ∧ other ≠ fires) (two := .only (Due after k)) id)
        (@Rests.unreport _ _ (.only fun other => Due m.state k other ∧ other ≠ fires) rests), rfl, ungrouped, .inl ?_, fun found same => falling.placed (old found same) same,
        fun first shot second => falling.ordered (old first (Laws.Step.batchOf_signalUnit _ _)) shot (old second (Laws.Step.batchOf_signalUnit _ _)), more⟩
      show (if Schedules.groupRoot key then none else some (batchOf key)) = some k
      rw [falling.plain queued, batch]; rfl
    · refine .calm (Rests.mode (one := .only fun other => Due m.state k other ∧ other ≠ fires) (two := calm) (fun other _ named _ => ?_)
        (fun _ _ => Sorted.mode (one := .only fun other => Due m.state k other ∧ other ≠ fires) (two := calm) id)
        (@Rests.unreport _ _ (.only fun other => Due m.state k other ∧ other ≠ fires) rests))
      obtain ⟨unit, reads, found, same⟩ := due other named
      exact more ⟨unit, _, found, same, other, reads, rfl⟩

/-- **The unit of a begin that is queued alone.** Where all it queues are firings, they withdraw what its writes left stale, and its batch falls; where it queues
anything else, it leaves nothing stale. -/
theorem loading_moves {m m' : Metered.Metered} {a : Metered.Action} (carried : Carried ctx m.state) (loading : Loading ctx m)
    (move : Metered.Moves Registry.hooks (Schedules.general ctx) m a m') : Stage ctx m' := by
  letI : Waits := calm
  obtain ⟨at_, request, there, ungrouped, alone⟩ := loading.alone
  have offers := fun idle => offered (s := m.state) (d := m.draining) (idle := idle) (k := batchOf at_) (fun found => by rw [alone found]; exact ungrouped)
    (.inr fun found => by rw [alone found]) there rfl
  cases move with
  | join running next spends ran =>
    rcases next with later | ⟨-, rest, -⟩
    · rw [loading.round] at later; cases later
    · exact absurd rest (offers _).1
  | @unit e key after running empty picked spends ran =>
    obtain ⟨unit, next, rfl, queued, -, -⟩ := (offers _).2 _ picked
    obtain rfl := alone queued
    cases there.symm.trans queued
    obtain ⟨rfl, stepped⟩ := Laws.Step.runEnabled_signal ran
    have opened := Laws.Step.microStep_ok stepped
    obtain ⟨next, mid, dispatched, absorbed, concluded⟩ := opened.2.2
    have facts := Proofs.State.stateFacts
    have closing := Proofs.Concurrency.Absence.absent_phases.toClosurePhases
    have formed : WellFormed ctx.program m.state := carried.1.1.1
    have enters := closing.enterUnit _ _ _ carried.1.1 opened.1 opened.2.1 carried.1.2
    have framed : Laws.Step.Framed WellFormed { m.state with issuing := key, issueNext := 0 } ctx.program { m.state with issuing := key, issueNext := 0 } :=
      ⟨Proofs.Step.registered_framing.phases.enterUnit _ _ _ formed opened.1 opened.2.1 carried.1.2, ⟨rfl, rfl⟩, .refl _, .refl _, .refl _⟩
    have pipeline := Proofs.Concurrency.Absence.absent_complete
    have batches := (@Rests.batches (.only (fun _ => False) True) _ _ loading.rests).1
    have standing := ((keep_extras wired.plain wired.nested).stands _ carried.2 batches).enters key 0
    have quiet : allSignals { m.state with queuedSignals := m.state.queuedSignals.erase key, issuing := key, issueNext := 0 } = [] := by
      refine List.eq_nil_iff_forall_not_mem.mpr fun signal inside => ?_
      rcases List.mem_append.mp inside with keyed | batch
      · obtain ⟨other, found⟩ := mem_values.mp keyed
        exact (erased.mp found).2 (alone (erased.mp found).1)
      · change signal ∈ m.state.batchSignals at batch; rw [batches] at batch; cases batch
    have rested : ∀ mode : Waits, ((∀ signal ∈ allSignals next, Shot signal) → mode.carries) → @Rests mode ctx after := fun mode carries => by
      have lane := @Wired.lane _ mode wired
      have settled : @Settled mode ctx { m.state with issuing := key, issueNext := 0 } :=
        Settled.mode (one := .only (fun _ => False) True) (fun _ _ none_ _ => none_.elim)
          (@Settled.same _ _ _ (.only (fun _ => False) True) (@Rests.settled (.only (fun _ => False) True) _ _ loading.rests) rfl rfl rfl rfl rfl fun _ inside => inside)
      have sorts := @Rests.sorts (.only (fun _ => False) True) _ _ loading.rests
      have sorted : @Sorts mode ctx { m.state with queuedSignals := m.state.queuedSignals.erase key, issuing := key, issueNext := 0 } :=
        Sorts.mode (one := .only (fun _ => False) True) (fun signal inside => by rw [quiet] at inside; cases inside)
          (@Sorts.taken _ _ _ (.only (fun _ => False) True) sorts (allSignals_unqueue (s := m.state)) (fun _ inside => inside) rfl (fun _ inside => inside) (.of rfl) rfl)
      refine @Lane.unit _ { m.state with queuedSignals := m.state.queuedSignals.erase key } mode _ _ _ _ _ _ _ _ lane wired.concludes _ _ _ _ _ _ _ formed rfl
        (fun left made => ⟨Laws.Step.signal_keeps lane.contract lane.phases facts pipeline enters rfl queued made,
          Laws.Step.signal_keeps (pick := .free) (Proofs.Step.registered_framing.contract _) (Proofs.Step.registered_framing.body _) facts
            (Proofs.Step.registered_framing.pipeline _) framed rfl queued made, ?_⟩) stepped
      cases dispatched.symm.trans made
      refine @Lane.signal _ _ _ mode _ _ _ _ _ _ _ _ lane _ _ _ enters settled (@Rests.drained (.only (fun _ => False) True) ctx m.state loading.rests) sorted
        (Fits.mode (one := .only (fun _ => False) True) (two := .all) (fun _ => trivial) (@Sorts.signals (.only (fun _ => False) True) _ _ sorts _ (mem_allSignals_of queued)))
        (fun _ _ => .inr fun shots => carries fun signal inside => (shots signal inside).resolve_left fun old => by rw [quiet] at old; cases old)
        standing rfl queued rfl dispatched
    by_cases shots : ∀ signal ∈ allSignals next, Shot signal
    · have framedN := Laws.Step.signal_keeps (pick := .free) (Proofs.Step.registered_framing.contract _) (Proofs.Step.registered_framing.body _) facts
        (Proofs.Step.registered_framing.pipeline _) framed rfl queued dispatched
      have batched : ∀ signal ∈ next.batchSignals, Shot signal := fun signal inside => shots signal (List.mem_append_right _ inside)
      obtain rfl : mid = next := by
        rcases Laws.Step.absorb_ok absorbed with same | ⟨id, leave, writes, rule, only, -⟩
        · exact same
        · obtain ⟨_, _, same⟩ := batched (.complete id leave writes rule) (List.mem_of_mem_drop (only ▸ List.mem_singleton_self _)); cases same
      have none_ : ∀ {other signal}, mid.queuedSignals[other]? ≠ some signal := fun {other signal} found => by
        have was := framedN.2.2.1.2.1 _ _ found
        obtain rfl := alone was
        cases was.symm.trans queued
        obtain ⟨_, _, same⟩ := shots _ (mem_allSignals_of found); cases same
      obtain ⟨fired, releases, grouped, made⟩ := conclude_queues wired.concludes wired.lane.signals.written framedN concluded
      have kinds : ∀ {index signal}, (mid.batchSignals ++ fired ++ releases)[index]? = some signal →
          Shot signal ∧ index < (mid.batchSignals ++ fired).length ∨ (∃ id, signal = .release id) ∧ (mid.batchSignals ++ fired).length ≤ index := fun {index signal} found => by
        by_cases first : index < (mid.batchSignals ++ fired).length
        · rw [List.getElem?_append_left first] at found
          exact .inl ⟨(List.mem_append.mp (List.mem_of_getElem? found)).elim (batched _) (made.shots _), first⟩
        · rw [List.getElem?_append_right (Nat.le_of_not_lt first)] at found
          exact .inr ⟨made.held _ (List.mem_of_getElem? found), Nat.le_of_not_lt first⟩
      have behaved := made.behaved (s := mid) rfl fun index => by
        cases found : grouped index with
        | none => rfl
        | some root =>
          exfalso
          rcases made.roots _ _ found with ⟨id, leave, writes, rule, at_, -⟩ | ⟨scope, trigger, ordinal, at_⟩ <;>
            rcases kinds at_ with ⟨⟨_, _, same⟩, -⟩ | ⟨⟨_, same⟩, -⟩ <;> cases same
      have own : ∀ {other signal}, after.queuedSignals[other]? = some signal → ∃ index, other = key.signalUnit index ∧ (mid.batchSignals ++ fired ++ releases)[index]? = some signal :=
        fun found => (behaved.old found).resolve_left none_
      have placed : ∀ {index signal}, after.queuedSignals[key.signalUnit index]? = some signal → (mid.batchSignals ++ fired ++ releases)[index]? = some signal := fun found => by
        obtain ⟨index, is, at_⟩ := own found
        rwa [(Laws.State.UnitKey.signalUnit_inj.mp is).2]
      have batch : ∀ {other signal}, after.queuedSignals[other]? = some signal → batchOf other = key := fun found => by
        obtain ⟨index, is, -⟩ := own found; rw [is, Laws.Step.batchOf_signalUnit]
      have rests := rested .all fun _ => trivial
      have due : ∀ other write, Signal.fire other (.condition write) ∈ allSignals after → Due after key other := fun other write inside => by
        rw [allSignals, (@Rests.batches .all _ _ rests).1, List.append_nil] at inside
        obtain ⟨unit, found⟩ := mem_values.mp inside
        exact ⟨unit, write, found, batch found⟩
      have unbegun : ∀ signal ∈ allSignals after, ∀ request, signal ≠ .begin request := fun signal inside request same => by
        rw [allSignals, (@Rests.batches .all _ _ rests).1, List.append_nil] at inside
        obtain ⟨unit, found⟩ := mem_values.mp inside
        obtain ⟨index, -, at_⟩ := own found
        rcases kinds at_ with ⟨⟨_, _, is⟩, -⟩ | ⟨⟨_, is⟩, -⟩ <;> rw [same] at is <;> cases is
      by_cases more : ∃ other signal, after.queuedSignals[other]? = some signal ∧ batchOf other = key ∧ Shot signal
      · refine .falling key ⟨Rests.mode (one := .all) (two := .only (Due after key)) (fun other write _ inside => due other write inside)
          (fun signal inside => Sorted.unbegun (one := .all) (two := .only (Due after key)) (unbegun signal inside)) (@Rests.unreport _ _ .all rests), rfl, fun found => ?_, .inr batch,
          fun found _ => ?_, fun {i j signal id} first shot second => ?_, more⟩
        · obtain ⟨index, is, -⟩ := own found; rw [is]; exact Proofs.Concurrency.Schedules.not_grouped_push
        · obtain ⟨index, is, at_⟩ := own found
          exact ⟨index, is, (kinds at_).imp (·.1) (·.1)⟩
        · obtain ⟨_, _, rfl⟩ := shot
          rcases kinds (placed first) with ⟨-, before⟩ | ⟨⟨_, same⟩, -⟩
          · rcases kinds (placed second) with ⟨⟨_, _, same⟩, -⟩ | ⟨-, behind⟩
            · cases same
            · exact Nat.lt_of_lt_of_le before behind
          · cases same
      · refine .calm (Rests.mode (one := .all) (two := calm) (fun other write _ inside => ?_)
          (fun signal inside => Sorted.unbegun (one := .all) (two := calm) (unbegun signal inside)) (@Rests.unreport _ _ .all rests))
        obtain ⟨unit, reads, found, same⟩ := due other write inside
        exact more ⟨unit, _, found, same, other, reads, rfl⟩
    · exact .calm (@Rests.unreport _ _ calm (rested calm fun all => (shots all).elim))

/-- **Every stage leads to a stage, along any schedule.** -/
theorem stages {m m' : Metered.Metered} {trace : List Metered.Action} (reach : Metered.MReaches Registry.hooks (Schedules.general ctx) m trace m')
    (carried : Carried ctx m.state) (stage : Stage ctx m) : Carried ctx m'.state ∧ Stage ctx m' := by
  induction reach with
  | refl => exact ⟨carried, stage⟩
  | step move _ next =>
    refine next (carried_moves wired carried move) ?_
    cases stage with
    | calm rests => exact .calm (calm_moves wired carried rests move)
    | falling k falling => exact falling_moves wired carried falling move
    | loading loading => exact loading_moves wired carried loading move

end Stages

/-- What a firing dooms, by the key it is queued under. -/
def Dooms (ctx : Ctx) (s : State) (key : UnitKey) (item : OpenItem) : Prop :=
  ∃ fired write, s.queuedSignals[key]? = some (.fire fired (.condition write)) ∧ Removes ctx s fired item

/-- An item is fine if its condition is accurate, or its called process has not begun. -/
def Fine (ctx : Ctx) (s : State) (item : OpenItem) : Prop :=
  ∀ trigger, Feature.Subscriptions.itemCondition? ctx item = some trigger → Accurate ctx s item trigger ∨ Unstarted ctx s item

/-- **Where stale conditions stand**: beside a doomed one, its firing's batch drains or is the only one queued, and no group root is. -/
theorem Stage.beside {m : Metered.Metered} (stage : Stage ctx m) : K5bAlong.Beside m.state m.draining (Fine ctx m.state) (Dooms ctx m.state) := by
  intro item inside
  have quiet : ∀ {mode : Waits}, (∀ key, ¬ mode.may key) → @Settled mode ctx m.state → Fine ctx m.state item := fun none_ settled trigger condition =>
    (settled item inside trigger condition).imp_right fun excused => excused.resolve_left fun ⟨key, _, may, _⟩ => none_ key may
  cases stage with
  | calm rests => exact .inl (quiet (mode := K5bStands.calm) (fun _ => id) (@Rests.settled K5bStands.calm _ _ rests))
  | loading loading => exact .inl (quiet (mode := .only (fun _ => False) True) (fun _ => id) (@Rests.settled (.only (fun _ => False) True) _ _ loading.rests))
  | falling k falling =>
    refine Classical.or_iff_not_imp_left.mpr fun stale => ⟨fun _ _ => falling.plain, ?_⟩
    obtain ⟨trigger, stale⟩ := Classical.not_forall.mp stale
    obtain ⟨condition, stale⟩ := Classical.not_imp.mp stale
    rcases @Rests.settled (.only (Due m.state k)) _ _ falling.rests item inside trigger condition with accurate | ⟨key, _, ⟨unit, write, found, same⟩, -, removes⟩ | waits
    · exact absurd (.inl accurate) stale
    · exact ⟨unit, _, found, ⟨key, write, found, removes⟩, falling.drains.imp (fun drains => by rw [drains, same]) fun only _ _ queued => by rw [only queued, same]⟩
    · exact absurd (.inr waits) stale

/-! ## Every committed input of every program of stage one -/

open Kernel.Laws.AdmissionRegistry (StageOne)

/-- The loops' two invariants of a committed state. -/
theorem commits_loops {program : Program} (commits : Commits program s) : Proofs.MultiInstance.Framed program s ∧ Proofs.Concurrency.Looped.Held program s ∧
    Laws.State.Committed s ∧ Laws.Step.Rested Registry.hooks program s := by
  induction commits with
  | start ran => exact ⟨(Proofs.MultiInstance.framed_start ran).1, Proofs.Concurrency.Looped.step_loops (fun _ none_ => by cases none_) ran⟩
  | input _ ran before =>
    exact ⟨(Proofs.MultiInstance.framed_stepKeeps before.1 before.2.2.1 before.2.2.2 ran).1,
      Proofs.Concurrency.Looped.step_loops (fun _ present => by cases present; exact before.2) ran⟩

/-- An opening micro-step keeps them. -/
theorem opens_loops {unit : UnitKey} {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId} {body : State → Outcome} {start moved : State}
    (instances : Proofs.MultiInstance.Framed ctx.program start) (loops : Proofs.Concurrency.Looped.Held ctx.program start) (between : Laws.Step.Between start)
    (byBody : ∀ {pick : Laws.Step.Pick} (keep : Program → State → Prop), Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites keep →
      Laws.Step.BodyPhases keep pick → keep ctx.program { start with issuing := unit, issueNext := 0 } →
      ∀ next, body { start with issuing := unit, issueNext := 0 } = .ok next → keep ctx.program next)
    (ran : Step.microStep Registry.hooks ctx unit cause element owner body start = .ok moved) :
    Proofs.MultiInstance.Framed ctx.program moved ∧ Proofs.Concurrency.Looped.Held ctx.program moved :=
  ⟨(Laws.Step.microStep_carries Proofs.MultiInstance.framed_contract Proofs.MultiInstance.framed_phases.toClosurePhases framed_complete
      Proofs.Step.registered_framing (fun _ _ kept => kept.1) instances between byBody ran).1,
    (Laws.Step.microStep_carries Proofs.Concurrency.Looped.loops_contract Proofs.Concurrency.Looped.loops_phases.toClosurePhases Proofs.Concurrency.Looped.loops_complete
      Proofs.Step.registered_framing (fun _ _ kept => kept.1) loops between byBody ran).1⟩

/-- A committed state queues nothing, so it hands the same on in every mode. -/
theorem Handed.mode (two : Waits) {one : Waits} (handed : @Handed one ctx s) : @Handed two ctx s := by
  have quiet : allSignals s = [] := by
    simp only [allSignals, (@Handed.committed one _ _ handed).unsignalled, @Handed.unbatched one _ _ handed]; rfl
  exact @Handed.mk two _ _ (fun running => Settled.mode (one := one) (fun _ _ _ inside => by rw [quiet] at inside; cases inside) (@Handed.settled one _ _ handed running))
    (Sorts.mode (one := one) (fun _ inside => by rw [quiet] at inside; cases inside) (@Handed.sorts one _ _ handed)) (@Handed.beside one _ _ handed)
    (@Handed.committed one _ _ handed) (@Handed.unbatched one _ _ handed) (@Handed.rested one _ _ handed)

/-- **An input on a running instance opens its closure calm, or with one begin alone queued.** -/
theorem input_opens (wired : Wired ctx) {before start moved : State} {transition : State → Outcome} {at? : Option Nat} {cause : Cause} (given : @Handed .all ctx before)
    (commits : Commits ctx.program before) (running : before.status = .running) (runs : Laws.Step.RunsTransition Registry.hooks ctx transition)
    (clocked : Step.advanceClock at? (reset before) = .ok start)
    (stepped : Step.microStep Registry.hooks ctx (.ofRoot .input) cause none State.root transition start = .ok moved)
    {m : Metered.Metered} (first : m.state = moved) (round : m.round = []) : Carried ctx m.state ∧ Stage ctx m := by
  letI : Waits := calm
  subst first
  have handed : Handed ctx before := Handed.mode calm given
  obtain ⟨instances, loops, committed, rested⟩ := commits_loops commits
  have inputStart := Laws.Step.reset_inputStart handed.committed handed.rested clocked
  have byBody : ∀ {pick : Laws.Step.Pick} (keep : Program → State → Prop), Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites keep →
      Laws.Step.BodyPhases keep pick → keep ctx.program { start with issuing := .ofRoot .input, issueNext := 0 } →
      ∀ next, transition { start with issuing := .ofRoot .input, issueNext := 0 } = .ok next → keep ctx.program next :=
    fun _ keeps keepPhases kept _ transitioned => Laws.Step.transition_keeps keeps keepPhases runs kept inputStart transitioned
  obtain ⟨based, between, -⟩ := handed.opened wired.plain wired.nested clocked
  have instancesS := Laws.Step.advanceClock_keeps Proofs.MultiInstance.framed_phases.toBodyPhases (Proofs.MultiInstance.framed_reset instances committed) clocked
  have loopsS := Laws.Step.advanceClock_keeps Proofs.Concurrency.Looped.loops_phases.toBodyPhases
    (show Proofs.Concurrency.Looped.Held ctx.program (reset before) from ⟨Laws.State.reset_wellFormed loops.1 committed, loops.2.same rfl rfl rfl⟩) clocked
  have loopsM := opens_loops instancesS loopsS between byBody stepped
  by_cases valued : ∀ next, transition { start with issuing := .ofRoot .input, issueNext := 0 } = .ok next → ∀ item fired,
      Picked Registry.hooks ctx { start with issuing := .ofRoot .input, issueNext := 0 } item fired → item ∈ itemList start.openItems →
      Step.fireItem Registry.hooks ctx item fired { start with issuing := .ofRoot .input, issueNext := 0 } = .ok next →
        Valued Registry.subscriptionsHooks ctx item fired { start with issuing := .ofRoot .input, issueNext := 0 }
  · have opened := wired.lane.enters wired.concludes wired.plain wired.nested wired.inputs (.inr valued) handed running runs clocked stepped
    exact ⟨⟨opened.1.1, opened.2, loopsM.1, loopsM.2⟩, .calm opened.1.2⟩
  · have opened := @Lane.enters _ (.only (fun _ => False) True) _ _ _ _ (@Wired.lane _ (.only (fun _ => False) True) wired) wired.concludes wired.plain wired.nested
      wired.inputs _ _ _ _ _ _ (.inl trivial) (Handed.mode _ given) running runs clocked stepped
    refine ⟨⟨opened.1.1, opened.2, loopsM.1, loopsM.2⟩, .loading ⟨opened.1.2, round, ?_⟩⟩
    obtain ⟨sent, valued⟩ := Classical.not_forall.mp valued
    obtain ⟨transitioned, valued⟩ := Classical.not_imp.mp valued
    obtain ⟨item, valued⟩ := Classical.not_forall.mp valued
    obtain ⟨fired, valued⟩ := Classical.not_forall.mp valued
    obtain ⟨picked, valued⟩ := Classical.not_imp.mp valued
    obtain ⟨-, valued⟩ := Classical.not_imp.mp valued
    obtain ⟨ran, stale⟩ := Classical.not_imp.mp valued
    obtain ⟨keyed, writes, request, batch⟩ := (valued_or_laden wired.inputs wired.lane.signals wired.lane.admits picked ran).resolve_left stale
    obtain ⟨emptyKeys, emptyBatch, emptyWrites⟩ : start.queuedSignals = ∅ ∧ start.batchSignals = [] ∧ start.writes = [] := by
      rcases Laws.Step.advanceClock_ok clocked with rfl | ⟨_, rfl⟩ <;> exact ⟨handed.committed.unsignalled, handed.unbatched, rfl⟩
    dsimp only at keyed writes batch
    rw [emptyKeys] at keyed
    rw [emptyWrites] at writes
    rw [emptyBatch, List.nil_append] at batch
    obtain ⟨unrun, unseeded, next, mid, dispatched, absorbed, concluded⟩ := Laws.Step.microStep_ok stepped
    cases transitioned.symm.trans dispatched
    obtain rfl : mid = sent := by
      rcases Laws.Step.absorb_ok absorbed with same | ⟨id, leave, values, rule, only, -⟩
      · exact same
      · rw [emptyBatch, batch] at only; cases only
    have framing := Proofs.Step.registered_framing
    have framed : Laws.Step.Framed WellFormed { start with issuing := .ofRoot .input, issueNext := 0 } ctx.program { start with issuing := .ofRoot .input, issueNext := 0 } :=
      ⟨framing.phases.enterUnit _ _ _ based.1 unrun unseeded between, ⟨rfl, rfl⟩, .refl _, .refl _, .refl _⟩
    obtain ⟨fires, releases, grouped, made⟩ := conclude_queues wired.concludes wired.lane.signals.written
      (byBody _ (framing.contract _) (framing.body _) framed _ transitioned) concluded
    obtain ⟨rfl, rfl⟩ := made.quiet writes
    have ungrouped : grouped 0 = none := by
      cases found : grouped 0 with
      | none => rfl
      | some root =>
        exfalso
        rcases made.roots _ _ found with ⟨id, leave, values, rule, at_, -⟩ | ⟨scope, trigger, ordinal, at_⟩ <;>
          · rw [batch] at at_; cases at_
    have queue := made.queue
    rw [batch, keyed] at queue
    simp only [List.append_nil, List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, batchKey_none ungrouped] at queue
    refine ⟨_, request, by rw [queue]; exact Std.ExtTreeMap.getElem?_insert_self, Proofs.Concurrency.Schedules.not_grouped_push, fun {key signal} found => ?_⟩
    rw [queue, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · rename_i same; exact (Std.LawfulEqOrd.eq_of_compare same).symm
    · cases found

/-- **A new instance opens its closure calm.** -/
theorem start_opens (wired : Wired ctx) {payload : StartInput} {variables : List (String × Value)} {element : ElementId} {trigger : StartTrigger} {start moved : State}
    (clocked : Step.advanceClock payload.atMs ((State.initial payload.instanceId variables payload.businessKey).queueBatch (.ofRoot .seed)) = .ok start)
    (stepped : Step.microStep Registry.hooks ctx (.ofRoot .input) (.input .start) (some element) State.root (Step.beginRoot Registry.hooks ctx element trigger) start = .ok moved)
    {m : Metered.Metered} (first : m.state = moved) : Carried ctx m.state ∧ Stage ctx m := by
  letI : Waits := calm
  subst first
  have opened := wired.lane.enters_start wired.concludes wired.plain wired.roots clocked stepped
  have between := Laws.Step.advanceClock_between (Proofs.State.initial_between payload.instanceId variables payload.businessKey).1 clocked
  have instances := Laws.Step.advanceClock_keeps Proofs.MultiInstance.framed_phases.toBodyPhases
    (Proofs.MultiInstance.framed_phases.queueBatch _ _ _ _ (Laws.Step.groupsRoots_none _) (Laws.Step.groupsQueued_initial _ _ _) (Laws.State.Journalled.seed _)
      (Proofs.MultiInstance.framed_initial ctx.program payload.instanceId variables payload.businessKey)) clocked
  have loops := Laws.Step.advanceClock_keeps Proofs.Concurrency.Looped.loops_phases.toBodyPhases
    (Proofs.Concurrency.Looped.loops_phases.queueBatch _ _ _ _ (Laws.Step.groupsRoots_none _) (Laws.Step.groupsQueued_initial _ _ _) (Laws.State.Journalled.seed _)
      (show Proofs.Concurrency.Looped.Held ctx.program _ from
        ⟨Proofs.Step.initial_wellFormed _ payload.instanceId variables payload.businessKey, Proofs.Concurrency.Looped.loops_initial payload.instanceId variables payload.businessKey⟩)) clocked
  have kept := opens_loops instances loops between (fun _ keeps keepPhases kept _ begun => Laws.Step.beginRoot_keeps keeps keepPhases Proofs.State.stateFacts kept begun) stepped
  exact ⟨⟨opened.1.1, opened.2, kept.1, kept.2⟩, .calm opened.1.2⟩

theorem Carried.cleared (wired : Wired ctx) (carried : Carried ctx s) : Carried ctx { s with reporting := [] } :=
  letI : Waits := K5bStands.calm
  ⟨⟨Proofs.Concurrency.Absence.absent_phases.toClosurePhases.unreport _ _ carried.1.1, carried.1.2.untabled, carried.1.2.seed, carried.1.2.seeded⟩,
    (keep_extras wired.plain wired.nested).cleared _ carried.2⟩

theorem Stage.cleared {m n : Metered.Metered} (stage : Stage ctx m) (state : n.state = { m.state with reporting := [] }) (round : n.round = [])
    (drains : n.draining = m.draining) : Stage ctx n := by
  obtain ⟨_, _, _, _, _, _, _⟩ := n
  cases state; cases round; cases drains
  cases stage with
  | calm rests => exact .calm (@Rests.unreport _ _ K5bStands.calm rests)
  | falling k falling =>
    exact .falling k ⟨@Rests.unreport _ _ (.only (Due m.state k)) falling.rests, rfl, falling.plain, falling.drains, falling.placed, falling.ordered, falling.shot⟩
  | loading loading => exact .loading ⟨@Rests.unreport _ _ (.only (fun _ => False) True) loading.rests, rfl, loading.alone⟩

/-- A closure that offers two different units is calm. -/
theorem Stage.pair {m : Metered.Metered} (stage : Stage ctx m) {idle : List ScopeOccurrence} {a b : Enabled}
    (one : a ∈ Schedules.enabledFixed m.state m.draining idle) (two : b ∈ Schedules.enabledFixed m.state m.draining idle) (differ : a ≠ b) :
    @Rests K5bStands.calm ctx m.state := by
  cases stage with
  | calm rests => exact rests
  | falling k falling =>
    obtain ⟨key, signal, queued, lies, -⟩ := falling.shot
    refine absurd (K5bAlong.single (fun _ _ found => falling.plain found) queued ?_ one two) differ
    rw [lies]
    exact falling.drains.imp id fun all _ _ found => all found
  | loading loading =>
    obtain ⟨unit, request, queued, ungrouped, alone⟩ := loading.alone
    exact absurd (K5bAlong.single (fun _ _ found => by rw [alone found]; exact ungrouped) queued (.inr fun _ _ found => by rw [alone found]) one two) differ

/-- A calm closure stays calm, whatever runs. -/
theorem calm_reaches (wired : Wired ctx) {m m' : Metered.Metered} {trace : List Metered.Action}
    (reach : Metered.MReaches Registry.hooks (Schedules.general ctx) m trace m') (carried : Carried ctx m.state) (rests : @Rests calm ctx m.state) :
    Carried ctx m'.state ∧ @Rests calm ctx m'.state := by
  induction reach with
  | refl => exact ⟨carried, rests⟩
  | step move _ ih => exact ih (carried_moves wired carried move) (calm_moves wired carried rests move)

theorem calm_fine (rests : @Rests calm ctx s) : ∀ item ∈ itemList s.openItems, Fine ctx s item := fun item inside trigger condition =>
  (@Rests.settled K5bStands.calm _ _ rests item inside trigger condition).imp_right fun excused => excused.resolve_left fun ⟨_, _, may, _⟩ => may

open Laws.Step (inputOpening) in
open Proofs.Concurrency.Agreement (closureCtx) in
/-- Wherever a closure of stage one stands, it is in one of the stages, from where `Agreement.GeneralAgrees` starts. -/
theorem opening_stage {program : Program} (stage : StageOne program) {before : Option State} (commits : ∀ state, before = some state → Commits program state)
    {input : Input} {clocked start : State} (opened : inputOpening Registry.hooks program before input = .ok (clocked, start))
    {m : Metered.Metered} {trace : List Metered.Action}
    (reach : Metered.MReaches Registry.hooks (Schedules.general (closureCtx Registry.hooks program input))
      (Kernel.Proofs.Concurrency.Metered.initial (closureCtx Registry.hooks program input) start) trace m) :
    Carried (closureCtx Registry.hooks program input) m.state ∧ Stage (closureCtx Registry.hooks program input) m := by
  letI : Waits := .all
  have wired := wired_input stage (before := none) (input := input)
  have opens : ∀ {n : Metered.Metered}, n.state = start → n.round = [] →
      Carried (closureCtx Registry.hooks program input) n.state ∧ Stage (closureCtx Registry.hooks program input) n := fun {n} first round => by
    cases Laws.Step.inputOpening_ok opened with
    | start admitted chosen advanced stepped => exact start_opens wired advanced stepped first
    | running running runs advanced stepped =>
      rw [Laws.Step.inputCtx_orderInvariant stage.invariant] at runs stepped
      have commits := commits _ rfl
      exact input_opens wired (commits_rest stage commits _ wired Laws.Step.inputCtx_program) (by rw [Laws.Step.inputCtx_program]; exact commits) running runs
        advanced stepped first round
  obtain ⟨carried, first⟩ := opens (n := { Kernel.Proofs.Concurrency.Metered.initial (closureCtx Registry.hooks program input) start with state := start }) rfl rfl
  exact stages wired reach (carried.cleared wired) (first.cleared rfl rfl rfl)

open Laws.Step (inputOpening) in
open Proofs.Concurrency.Agreement (closureCtx) in
/-- **Q3 with its location clause**: whatever input an instance of a program of stage one takes, and whatever the general schedule runs next, an open
condition is accurate, or its called process has not begun, or a queued firing withdraws it whose batch is the only work offered. -/
theorem opening_beside {program : Program} (stage : StageOne program) {before : Option State} (commits : ∀ state, before = some state → Commits program state)
    {input : Input} {clocked start : State} (opened : inputOpening Registry.hooks program before input = .ok (clocked, start))
    {m : Metered.Metered} {trace : List Metered.Action}
    (reach : Metered.MReaches Registry.hooks (Schedules.general (closureCtx Registry.hooks program input))
      (Kernel.Proofs.Concurrency.Metered.initial (closureCtx Registry.hooks program input) start) trace m) :
    K5bAlong.Beside m.state m.draining (Fine (closureCtx Registry.hooks program input) m.state) (Dooms (closureCtx Registry.hooks program input) m.state) :=
  (opening_stage stage commits opened reach).2.beside

open Laws.Step (inputOpening) in
open Proofs.Concurrency.Agreement (closureCtx) in
/-- **What the pair argument reads**: where the general schedule offers two different units, no open condition is stale, there and wherever the closure goes
from there, so on both paths of a swap. -/
theorem opening_pairs {program : Program} (stage : StageOne program) {before : Option State} (commits : ∀ state, before = some state → Commits program state)
    {input : Input} {clocked start : State} (opened : inputOpening Registry.hooks program before input = .ok (clocked, start))
    {m : Metered.Metered} {trace : List Metered.Action}
    (reach : Metered.MReaches Registry.hooks (Schedules.general (closureCtx Registry.hooks program input))
      (Kernel.Proofs.Concurrency.Metered.initial (closureCtx Registry.hooks program input) start) trace m)
    {a b : Enabled} (one : a ∈ Schedules.enabledFixed m.state m.draining (Step.idleChecks m.state))
    (two : b ∈ Schedules.enabledFixed m.state m.draining (Step.idleChecks m.state)) (differ : a ≠ b)
    {n : Metered.Metered} {later : List Metered.Action} (onward : Metered.MReaches Registry.hooks (Schedules.general (closureCtx Registry.hooks program input)) m later n) :
    ∀ item ∈ itemList n.state.openItems, Fine (closureCtx Registry.hooks program input) n.state item :=
  letI : Waits := .all
  have at_ := opening_stage stage commits opened reach
  calm_fine (calm_reaches (wired_input stage (before := none) (input := input)) onward at_.1 (at_.2.pair one two differ)).2

end K5bStands

#print axioms K5bStands.opening_beside
#print axioms K5bStands.opening_pairs
