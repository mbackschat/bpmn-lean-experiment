module

public import Kernel.Laws.Step.Rested

/-! # Laws of the step function: what the commit takes of the closure's start

`Step.step` keeps `inv` through the commit (`step_keeps`, `running_keeps`): the closure keeps `inv` between micro-steps
(`Kernel.Laws.Step.Keeps`), and beside it a property relative to the state the closure began from (`StartKeeps`), which
`Phases.runOrder` takes, and the commit leaves a committed, rested state (`orderJournal_committed`,
`orderJournal_rested`). It reads no body itself. Nothing executable imports this module.
-/

public section

namespace Kernel.Laws.Step

variable {schedule : BranchSchedule}

open Kernel Kernel.Step

section Walk

variable {hooks : Hooks} {inv : Program → State → Prop} {base : Program → State → Prop}

/-! ## What the commit takes of the closure's start

`Phases.runOrder` compacts a settled closure against the counters of the state the closure began from, so it takes
what the closure keeps relative to that start (`CountersFrom`, DC12), with no running batch and every occurrence under
its own scope occurrence's key. A property relative to the start is carried by its own hook contract and phases, one
for every start (`StartKeeps`), through the same walk as `inv`. -/

/-- What the hooks and `Step`'s phases keep of a property `aux start` relative to the state `start` a closure began
from, for every start. -/
structure StartKeeps (hooks : Hooks) (aux : State → Program → State → Prop) : Prop where
  contract : ∀ start, HookContract hooks (aux start)
  phases : ∀ start, ClosurePhases (aux start)
  pipeline : ∀ start, PipelineKeeps hooks (aux start)

/-- The ordered state reports every idle scope occurrence the settled one does, and every one the queued tokens it drops
kept busy (`Step.idleSeed`): one idle once they are unmarked was idle before or among them (`busyUnmark_idle`). -/
theorem ordered_tracked {log : RunLog} {state : State} (keyed : Laws.State.ScopesKeyed state.scopeMap)
    (tracked : Laws.State.IdleTracked state) : Laws.State.IdleTracked (ordered log state) := by
  intro entry member root idle
  have unmarked : (busyUnmark state.busyCount
      ((state.allTokens.take state.queuedTokens.size).map (·.busyScope))).getD entry.id 0 = 0 := by
    simpa [Laws.State.idle_def] using idle
  have candidate : entry.id ∈ idleCandidates state := by
    rw [Laws.Step.idleCandidates_def]
    refine List.mem_filter.mpr ⟨?_, Std.ExtTreeMap.mem_iff_contains.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr
      (by rw [(Laws.State.mem_scopeList_keyed keyed).mp member]; rfl))⟩
    rcases Laws.State.busyUnmark_idle (marked := []) (by rw [Laws.State.busyMark_nil]; exact unmarked) with before | dropped
    · obtain ⟨unit, reported⟩ := tracked entry member root (by simpa [Laws.State.idle_def] using before)
      exact List.mem_append_left _ (mem_idleReportedScopes reported)
    · exact List.mem_append_right _ dropped
  dsimp only [ordered]
  rw [Laws.State.idleSeed_def]
  refine ⟨.ofRoot .seed, Laws.State.mem_idleReport.mpr (.inr ⟨rfl, List.mem_filter.mpr ⟨candidate, ?_⟩, root⟩)⟩
  simpa using unmarked

/-- A commit keeps every idle scope occurrence reported: a closure that issued nothing commits its state as it is, and
a renaming moves the reports of the scope occurrences it touches (`Laws.State.renameState_tracked`). -/
theorem compact_tracked {start : State} {log : RunLog} {s t : State} (ran : compactSpec schedule start log s = .ok t)
    (covers : CommitCovers schedule start log s) (issued : Laws.State.IssuedBelow s) (rooted : Laws.State.Rooted s)
    (keyed : Laws.State.ScopesKeyed s.scopeMap) (counted : Laws.State.BusyCounted s)
    (seeded : ∀ unit y, y ∈ s.idled.getD unit ∅ → unit = .ofRoot .seed) (tokens : Laws.State.allQueuedTokens s = [])
    (tracked : Laws.State.IdleTracked s) : Laws.State.IdleTracked t := by
  rcases compact_cases ran with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact tracked
  have same := advance_frame (commitRenaming schedule start log s) (assign schedule start log s).2
    (renameState (commitRenaming schedule start log s) (commitPositioning schedule start log s) (commitRekey schedule start log s) s)
  have kept := Laws.State.renameState_tracked covers keyed counted seeded tokens
    (fun _ v found => renamed_parent (renameBy_fixes _)
      (ScopeIssued.layered (issued.scopes v (Laws.State.mem_scopeList.mpr ⟨_, found⟩))))
    (renameScope_root rooted (renameBy_fixes _)) tracked
  unfold compacted
  rw [same]
  exact kept.of_same rfl rfl rfl

/-- A fresh instance queuing its root's arming holds no readiness to group: what the start's batch gives
`State.queueBatch`. -/
theorem groupsQueued_armed (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    GroupsQueued ((State.initial instanceId variables businessKey).signal (.armScope State.root)) fun _ => none :=
  groupsQueued_none fun index _ _ _ => by
    rw [Laws.State.signal_eq, Laws.State.initial_eq]
    rcases index with _ | _ <;> simp

/-- A commit leaves a committed state: no transition (`orderJournal_closed`, DC4), an empty issue table (DC12), from
a settled closure whose occurrences do, every occurrence under its own scope occurrence's key (`orderJournal_keyed`,
DC26), from one that reports every idle scope occurrence, a state that does (`ordered_tracked`, `compact_tracked`), and
no queued signal (`orderJournal_closed`). -/
theorem orderJournal_committed {program : Program} {start settled : State} {log : RunLog} {after : State}
    (ran : orderJournal schedule start (.ok (settled, log)) = .ok after) (formed : Laws.State.WellFormed program settled)
    (counted : Laws.State.CountersFrom start settled) (batches : Unbatched settled)
    (keyed : ∀ occurrence ∈ settled.occurrences, occurrence.id.scope = occurrence.scope)
    (tracked : Laws.State.IdleTracked settled) (issuer : settled.issuing = .ofRoot .seed) : Laws.State.Committed after := by
  have spec := orderJournal_spec formed counted batches ran
  have facts := ordered_facts log formed counted batches
  have seeded : ∀ unit y, y ∈ (ordered log settled).idled.getD unit ∅ → unit = .ofRoot .seed := fun unit y member => by
    dsimp only [ordered] at member
    rw [Laws.State.idleSeed_def] at member
    rcases Laws.State.mem_idleReport.mp member with held | ⟨rfl, -⟩
    · simp at held
    · rfl
  refine ⟨(orderJournal_closed ran).2.2.1, compact_issued spec, ?_, ?_,
    compact_tracked spec (ordered_covers formed counted batches) facts.issued facts.rooted formed.distinct.scopesKeyed
      (Laws.State.unqueueAll_busy formed.busy rfl rfl rfl rfl rfl rfl rfl) seeded facts.quietTokens
      (ordered_tracked formed.distinct.scopesKeyed tracked), (orderJournal_closed ran).2.1, ?_⟩
  · exact orderJournal_keyed ran formed counted batches keyed
  · exact (orderJournal_closed ran).1
  · rcases compact_cases spec with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact issuer
    · rfl

/-- `Step.step` on a running instance settles with no running batch in a state that keeps `inv` and `aux start` of the
state `start` its closure began from, which the commit orders against, when every state that keeps `inv` keeps `aux`
relative to itself, and the input's start of a committed before-state keeps `inv`. -/
theorem running_relative {aux : State → Program → State → Prop} (contract : HookContract hooks inv)
    (phases : ClosurePhases inv) (pipeline : PipelineKeeps hooks inv) (relative : StartKeeps hooks aux)
    (facts : StateFacts) (framing : Framing hooks base) (based : ∀ program s, inv program s → base program s)
    (auxBased : ∀ start program s, aux start program s → base program s)
    (entry : ∀ program s, inv program s → (∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope) →
      aux s program s)
    (queued : ∀ (state : State) unit grouped, Unbatched (state.queueBatch unit grouped)) {program : Program} {before : State}
    {input : Input} {after : State} (committed : Laws.State.Committed before) (rested : Rested hooks program before)
    (holds : inv program { before with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := before.nextOrder })
    (ran : step hooks program (some before) input = .ok after) :
    ∃ (start : State) (settled : State × RunLog), (inv program settled.1 ∧ aux start program settled.1 ∧
      Unbatched settled.1 ∧ Laws.State.IdleTracked settled.1 ∧ settled.1.issuing = .ofRoot .seed ∧
        EndsQuiet hooks program settled) ∧
        orderJournal program.options.branchSchedule start (.ok settled) = .ok after := by
  rcases step_ok ran with ⟨_, _, fresh, _⟩ | ⟨_, _, runs, ran⟩
  · simp at fresh
  · obtain ⟨state, start, moved, rest⟩ := onRunning_ok ran
    obtain ⟨settled, present, running, rest⟩ := rest
    obtain ⟨clocked, stepped, settling, made⟩ := rest
    obtain rfl := Option.some.inj present
    have entered : inv (inputCtx hooks program (some before) input).program
        { before with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := before.nextOrder } := by
      rw [inputCtx_program]
      exact holds
    have started := advanceClock_keeps phases.toBodyPhases entered clocked
    have between := advanceClock_between (reset_between committed) clocked
    have keys : ∀ occurrence ∈ start.occurrences, occurrence.id.scope = occurrence.scope := by
      rcases advanceClock_ok clocked with rfl | ⟨_, rfl⟩ <;> exact committed.keyed
    have first := reset_inputStart committed rested clocked
    have seeded := rested_seeded (before := before) framing.offers (inputCtx_program (hooks := hooks) (before := some before) (input := input))
      (tagged_of_covers (framing.formed _ _ (based _ _ holds)).parkedIndexed) committed.keyed running rested clocked
    rw [settleFrom_settle contract phases facts pipeline framing based started between (reset_unqueued committed clocked)
      seeded (fun _ keeps keepPhases kept _ transitioned => transition_keeps keeps keepPhases runs kept first transitioned)
      stepped] at settling
    have tracked := first_tracked contract phases facts pipeline framing based started between
      (reset_unqueued committed clocked).2.2
      (fun _ keeps keepPhases kept _ transitioned => transition_keeps keeps keepPhases runs kept first transitioned) stepped settling
    have held := input_carries contract phases facts pipeline framing based runs started between first stepped settling
    have done := input_carries (relative.contract start) (relative.phases start) facts (relative.pipeline start) framing
      (auxBased start) runs (entry _ _ started keys) between first stepped settling
    have quiet := settle_quiet settling (first_journalled contract phases facts pipeline framing based started between
      (fun _ keeps keepPhases kept _ transitioned => transition_keeps keeps keepPhases runs kept first transitioned) stepped settling)
    rw [inputCtx_program] at held done made
    exact ⟨start, settled, ⟨held.1, done.1, settle_unbatched queued (microStep_unbatched queued stepped) settling, tracked,
      held.2.seeded, _, inputCtx_program, quiet⟩, made⟩

/-- `Step.step` on a running instance keeps `inv` of the program it runs for hooks that keep their contract, and leaves
a committed, rested state, when the input's start of a committed, rested before-state keeps `inv`. An invariant
relative to the before-state may hold there though not of the before-state itself. -/
theorem running_keeps {aux : State → Program → State → Prop} (contract : HookContract hooks inv) (phases : Phases inv)
    (facts : StateFacts) (pipeline : PipelineKeeps hooks inv) (relative : StartKeeps hooks aux)
    (framing : Framing hooks base) (based : ∀ program s, inv program s → base program s)
    (auxBased : ∀ start program s, aux start program s → base program s)
    (entry : ∀ program s, inv program s → (∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope) →
      aux s program s)
    (counted : ∀ start program s, aux start program s → Laws.State.CountersFrom start s)
    (keyed : ∀ start program s, aux start program s → Unbatched s →
      ∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope)
    (queued : ∀ (state : State) unit grouped, Unbatched (state.queueBatch unit grouped)) {program : Program} {before : State}
    {input : Input} {after : State} (committed : Laws.State.Committed before) (rested : Rested hooks program before)
    (holds : inv program { before with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := before.nextOrder })
    (ran : step hooks program (some before) input = .ok after) :
    inv program after ∧ Laws.State.Committed after ∧ Rested hooks program after := by
  obtain ⟨start, settled, ⟨kept, related, unbatched, tracked, issuer, _, same, quiet⟩, made⟩ := running_relative contract
    phases.toClosurePhases pipeline relative facts framing based auxBased entry queued committed rested holds ran
  exact ⟨phases.runOrder _ _ _ settled.2 kept (counted _ _ _ related) unbatched (keyed _ _ _ related unbatched) _ made,
    orderJournal_committed made (framing.formed _ _ (based _ _ kept)) (counted _ _ _ related) unbatched
      (keyed _ _ _ related unbatched) tracked issuer, orderJournal_rested framing.offers same (framing.formed _ _ (based _ _ kept)) (counted _ _ _ related)
        unbatched (keyed _ _ _ related unbatched) quiet made⟩

/-- A start's first micro-step begins its chosen start event in the process root (`StartRan`), a body every hook
contract and body phases keep, from the fresh instance with its root's Event Sub-Process starts queued for arming. -/
theorem start_body (facts : StateFacts) {program : Program} {payload : StartInput} {after : State}
    (ran : StartRan hooks program payload after) :
    ∃ (start moved : State) (settled : State × RunLog), advanceClock payload.atMs
        (((State.initial payload.instanceId (startVariables program payload) payload.businessKey).signal (.armScope State.root)).queueBatch
          (.ofRoot .seed)) = .ok start ∧
      ∃ (element : Option ElementId) (body : State → Outcome),
      (∀ {pick : Pick} (keep : Program → State → Prop), HookContract hooks keep → BodyPhases keep pick →
        keep (inputCtx hooks program none (.start payload)).program { start with issuing := .ofRoot .input, issueNext := 0 } →
        ∀ next, body { start with issuing := .ofRoot .input, issueNext := 0 } = .ok next →
          keep (inputCtx hooks program none (.start payload)).program next) ∧
      microStep hooks (inputCtx hooks program none (.start payload)) (.ofRoot .input) (.input .start) element State.root body
        start = .ok moved ∧
      settleFrom hooks (inputCtx hooks program none (.start payload))
        (closureBound (inputCtx hooks program none (.start payload))) (closureWorkBound (inputCtx hooks program none (.start payload)))
        (.ofRoot .input) start moved = .ok settled ∧ orderJournal (inputCtx hooks program none (.start payload)).program.options.branchSchedule start (.ok settled) = .ok after := by
  obtain ⟨element, start, moved, rest⟩ := ran.ran
  obtain ⟨settled, clocked, stepped, rest⟩ := rest
  obtain ⟨settling, made, fired, rest⟩ := rest
  obtain ⟨admittedFired, picked⟩ := rest
  rw [admittedStartsFired_eq] at admittedFired
  have firedRoot : hooks.startsFired (inputCtx hooks program none (.start payload)) payload = .ok fired := by
    cases admitting : admitValues (inputCtx hooks program none (.start payload)).program.options.bounds
        (payload.variables.map (·.2)) <;>
      simp_all [SeqRight.seqRight, Except.bind]
  refine ⟨start, moved, settled, clocked, some element, _, fun _ keeps keepPhases kept _ begun => ?_, stepped, settling, made⟩
  exact begin_keeps keeps keepPhases facts kept admitted_fresh
    (.inl ⟨rfl, rfl, .inr ⟨rfl, rfl, keeps.startsFired _ _ _ firedRoot _ (Laws.Hooks.chooseStart_mem picked)⟩⟩) begun

/-- A start settles with no running batch in a state that keeps `inv` and `aux start` of the state `start` its closure
began from, which the commit orders against, when every state that keeps `inv` keeps `aux` relative to itself, from the
fresh instance with its root's Event Sub-Process starts queued for arming, when it keeps `inv`, is `Between`
micro-steps and holds every occurrence under its own scope occurrence's key. -/
theorem start_relative {aux : State → Program → State → Prop} (contract : HookContract hooks inv)
    (phases : ClosurePhases inv) (pipeline : PipelineKeeps hooks inv) (relative : StartKeeps hooks aux)
    (facts : StateFacts) (framing : Framing hooks base) (based : ∀ program s, inv program s → base program s)
    (auxBased : ∀ start program s, aux start program s → base program s)
    (entry : ∀ program s, inv program s → (∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope) →
      aux s program s)
    (queued : ∀ (state : State) unit grouped, Unbatched (state.queueBatch unit grouped)) {program : Program}
    (initial : ∀ instanceId variables businessKey,
      inv program (((State.initial instanceId variables businessKey).signal (.armScope State.root)).queueBatch (.ofRoot .seed)))
    (fresh : ∀ instanceId variables businessKey,
      Between (((State.initial instanceId variables businessKey).signal (.armScope State.root)).queueBatch (.ofRoot .seed)) ∧
        ∀ occurrence ∈ (((State.initial instanceId variables businessKey).signal (.armScope State.root)).queueBatch
          (.ofRoot .seed)).occurrences, occurrence.id.scope = occurrence.scope)
    {input : Input} {after : State} (ran : step hooks program none input = .ok after) :
    ∃ (start : State) (settled : State × RunLog), (inv program settled.1 ∧ aux start program settled.1 ∧
      Unbatched settled.1 ∧ Laws.State.IdleTracked settled.1 ∧ settled.1.issuing = .ofRoot .seed ∧
        EndsQuiet hooks program settled) ∧
        orderJournal program.options.branchSchedule start (.ok settled) = .ok after := by
  rcases step_ok ran with ⟨payload, rfl, _, ran⟩ | ⟨_, _, _, ran⟩
  · obtain ⟨start, moved, settled, rest⟩ := start_body facts ran
    obtain ⟨clocked, _, _, rest⟩ := rest
    obtain ⟨byBody, stepped, settling, made⟩ := rest
    have queuedHolds : inv (inputCtx hooks program none (.start payload)).program
        (((State.initial payload.instanceId (startVariables program payload) payload.businessKey).signal
          (.armScope State.root)).queueBatch (.ofRoot .seed)) := by
      rw [inputCtx_program]
      exact initial _ _ _
    have started := advanceClock_keeps phases.toBodyPhases queuedHolds clocked
    have between := advanceClock_between (fresh _ _ _).1 clocked
    have keys : ∀ occurrence ∈ start.occurrences, occurrence.id.scope = occurrence.scope := by
      rcases advanceClock_ok clocked with rfl | ⟨_, rfl⟩ <;> exact (fresh _ _ _).2
    rw [settleFrom_settle contract phases facts pipeline framing based started between (initial_unqueued clocked)
      (initial_seeded clocked) byBody stepped] at settling
    have tracked := first_tracked contract phases facts pipeline framing based started between
      (initial_unqueued clocked).2.2 byBody stepped settling
    have movedHolds := microStep_carries contract phases pipeline framing based started between byBody stepped
    have held := settle_carries contract phases facts pipeline framing based _ _ _ _ _ movedHolds.1 movedHolds.2 settling
    have movedAux := microStep_carries (relative.contract start) (relative.phases start) (relative.pipeline start)
      framing (auxBased start) (entry _ _ started keys) between byBody stepped
    have done := settle_carries (relative.contract start) (relative.phases start) facts (relative.pipeline start) framing
      (auxBased start) _ _ _ _ _ movedAux.1 movedAux.2 settling
    have quiet := settle_quiet settling
      (first_journalled contract phases facts pipeline framing based started between byBody stepped settling)
    rw [inputCtx_program] at held done made
    exact ⟨start, settled, ⟨held.1, done.1, settle_unbatched queued (microStep_unbatched queued stepped) settling, tracked,
      held.2.seeded, _, inputCtx_program, quiet⟩, made⟩
  · obtain ⟨_, _, rest⟩ := onRunning_ok ran
    obtain ⟨_, _, present, _⟩ := rest
    simp at present

/-- `Step.step` keeps `inv` of the program it runs for hooks that keep their contract and leaves a committed state, from
a committed before-state that keeps it, or, for a start, when a fresh instance with its root's Event Sub-Process starts
queued for arming keeps it; the input's start of a committed state keeps it (`reset`). -/
theorem step_keeps {aux : State → Program → State → Prop} (contract : HookContract hooks inv) (phases : Phases inv)
    (facts : StateFacts) (pipeline : PipelineKeeps hooks inv) (relative : StartKeeps hooks aux)
    (framing : Framing hooks base) (based : ∀ program s, inv program s → base program s)
    (auxBased : ∀ start program s, aux start program s → base program s)
    (entry : ∀ program s, inv program s → (∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope) →
      aux s program s)
    (counted : ∀ start program s, aux start program s → Laws.State.CountersFrom start s)
    (keyed : ∀ start program s, aux start program s → Unbatched s →
      ∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope)
    (queued : ∀ (state : State) unit grouped, Unbatched (state.queueBatch unit grouped))
    (reset : ∀ program state, inv program state → Laws.State.Committed state →
      inv program { state with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := state.nextOrder })
    {program : Program}
    (initial : ∀ instanceId variables businessKey,
      inv program ((State.initial instanceId variables businessKey).signal (.armScope State.root)))
    (fresh : ∀ instanceId variables businessKey,
      Between (((State.initial instanceId variables businessKey).signal (.armScope State.root)).queueBatch (.ofRoot .seed)) ∧
        ∀ occurrence ∈ (((State.initial instanceId variables businessKey).signal (.armScope State.root)).queueBatch
          (.ofRoot .seed)).occurrences, occurrence.id.scope = occurrence.scope)
    {before : Option State} {input : Input} {after : State}
    (held : ∀ state, before = some state → inv program state ∧ Laws.State.Committed state ∧ Rested hooks program state)
    (ran : step hooks program before input = .ok after) :
    inv program after ∧ Laws.State.Committed after ∧ Rested hooks program after := by
  cases before with
  | some state =>
    exact running_keeps contract phases facts pipeline relative framing based auxBased entry counted keyed queued
      (held state rfl).2.1 (held state rfl).2.2 (reset _ _ (held state rfl).1 (held state rfl).2.1) ran
  | none =>
    obtain ⟨start, settled, ⟨kept, related, unbatched, tracked, issuer, _, same, quiet⟩, made⟩ := start_relative contract
      phases.toClosurePhases pipeline relative facts framing based auxBased entry queued
      (fun _ _ _ => phases.queueBatch _ _ _ _ (groupsRoots_none _) (groupsQueued_armed _ _ _) (Laws.State.Journalled.seed _) (initial _ _ _)) fresh ran
    exact ⟨phases.runOrder _ _ _ settled.2 kept (counted _ _ _ related) unbatched (keyed _ _ _ related unbatched) _ made,
      orderJournal_committed made (framing.formed _ _ (based _ _ kept)) (counted _ _ _ related) unbatched
        (keyed _ _ _ related unbatched) tracked issuer, orderJournal_rested framing.offers same (framing.formed _ _ (based _ _ kept)) (counted _ _ _ related)
          unbatched (keyed _ _ _ related unbatched) quiet made⟩

end Walk

end Kernel.Laws.Step
