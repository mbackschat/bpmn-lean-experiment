module

public import Kernel.Laws.Step.Parked
public import Kernel.Laws.Step.Waiting
public import Kernel.Laws.State.Bodied

/-! # Laws of the step function: no waiting Task keys a Multi-Instance record (T84's premise 2)

`Laws.State.RunsBodied` beside `WellFormed` (`BodiedInv`) across `Step`'s own phases (`phases_bodied`), the completion
pipeline (`pipelinePhases_bodied`, so `complete_keeps`) and so a whole closure (`settle_bodied`), from the hook contract
of the pair, the one obligation on the hooks: `HookContract hooks BodiedInv`, one clause per `Hooks` field as
`HookContract` states it. Of the registered hooks only `Feature.MultiInstance`'s, which put a record under its body's key
(`Feature.MultiInstance.setRun`), write a record; the rest keep the records and the roles. The commit's renaming keeps
the form, since it renames no two issued occurrences alike (`compact_runsBodied`).

What the raise path's shape reads of it (`notBody`, DC18 (E)): a waiting Task's occurrence keys no record
(`waiting_unkeyed`), so `Step.finishOf?` groups none of its completions under a body's finish. The lift to `Step.step`
and to the closure relation is the one of `WellFormed`, with these phases, in the lane that discharges the hook
contract for the registered hooks (K5b). Nothing executable imports this module; it reads no hook body.
-/

@[expose] public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step Kernel.Laws.State

/-- `WellFormed` with T84's premise 2 beside it. -/
def BodiedInv (program : Program) (s : State) : Prop := WellFormed program s ∧ RunsBodied s

/-- **T84's premise 2**: no waiting Task's occurrence keys a running Multi-Instance record. -/
theorem waiting_unkeyed {waits : Work → Bool} {program : Program} {s : State} {o : OccurrenceId}
    (bodied : RunsBodied s) (waiting : WaitingTask waits program s o) : s.slots.multiInstanceMap[o]? = none := by
  obtain ⟨occurrence, present, named, kind⟩ := waiting
  subst named
  exact runsBodied_unkeyed bodied present kind.1

/-! ## `Step`'s own phases -/

/-- The phases a micro-step's body runs keep the pair beside `WellFormed`: the reads are `WellFormed`'s, and each state
operation keeps the form by its `Laws.State` law, a begin by `BodyPhases.unrun`. -/
theorem bodyPhases_bodied (phases : BodyPhases WellFormed) : BodyPhases BodiedInv where
  clock _ _ atMs holds := ⟨phases.clock _ _ atMs holds.1, holds.2.same rfl rfl⟩
  offered _ _ count holds := ⟨phases.offered _ _ count holds.1, holds.2.same rfl rfl⟩
  dequeue _ _ signals holds fewer := ⟨phases.dequeue _ _ signals holds.1 fewer, holds.2.same rfl rfl⟩
  unqueue _ _ unit issuer holds := ⟨phases.unqueue _ _ unit issuer holds.1, holds.2.same rfl rfl⟩
  untoken _ _ unit issuer holds :=
    ⟨phases.untoken _ _ unit issuer holds.1, by rw [takeToken_eq]; exact holds.2.same rfl rfl⟩
  queueWrite _ _ scope writes writer holds :=
    ⟨phases.queueWrite _ _ scope writes writer holds.1, by rw [signal_eq]; exact holds.2.same rfl rfl⟩
  queueRemove _ _ scope names source holds :=
    ⟨phases.queueRemove _ _ scope names source holds.1, by rw [signal_eq]; exact holds.2.same rfl rfl⟩
  queueRelease _ _ occurrence holds :=
    ⟨phases.queueRelease _ _ occurrence holds.1, by rw [signal_eq]; exact holds.2.same rfl rfl⟩
  takeHeld _ s id holds := ⟨phases.takeHeld _ _ id holds.1, takeHeld_runsBodied holds.2 id⟩
  holdWrites _ _ id writes holds := ⟨phases.holdWrites _ _ id writes holds.1, holdWrites_runsBodied holds.2 id writes⟩
  recordActivation _ _ occurrence holds :=
    ⟨phases.recordActivation _ _ occurrence holds.1, by rw [recordActivation_eq]; exact holds.2.same rfl rfl⟩
  fireUntimed _ _ key fired holds := phases.fireUntimed _ _ key fired holds.1
  ownsListed _ _ id holds := phases.ownsListed _ _ id holds.1
  endRecorded _ _ status failure holds := phases.endRecorded _ _ status failure holds.1
  admittedSignal _ _ unit request holds := phases.admittedSignal _ _ unit request holds.1
  admittedToken _ _ request popped holds := phases.admittedToken _ _ request popped holds.1
  completeQueued _ _ id leave writes rule holds := phases.completeQueued _ _ id leave writes rule holds.1
  resumable _ _ scope activity trigger leave resume unit holds :=
    phases.resumable _ _ scope activity trigger leave resume unit holds.1
  raisable _ _ raised origin unit holds := phases.raisable _ _ raised origin unit holds.1
  housed _ _ occurrence holds := phases.housed _ _ occurrence holds.1
  issued _ _ occurrence holds := phases.issued _ _ occurrence holds.1
  keyed _ _ holds := phases.keyed _ _ holds.1
  issuer _ _ holds := phases.issuer _ _ holds.1
  bodied _ _ occurrence holds := phases.bodied _ _ occurrence holds.1
  newest _ _ request role sourceType holds := phases.newest _ _ request role sourceType holds.1
  unrun _ _ request role sourceType holds := phases.unrun _ _ request role sourceType holds.1
  unowned _ _ request role sourceType holds := phases.unowned _ _ request role sourceType holds.1
  parkedBegun _ _ waiting occurrence holds := phases.parkedBegun _ _ waiting occurrence holds.1
  endInstance _ le _ status failure holds recorded := by
    refine ⟨phases.endInstance _ le _ status failure holds.1 recorded, ?_⟩
    rw [endInstance_eq]
    exact clearRoot_runsBodied holds.1 holds.2 status failure
  begin _ _ request role sourceType holds stands admitted roled bodied assigned origin :=
    have begun := phases.begin _ _ request role sourceType holds.1 stands admitted roled bodied assigned
      (origin.mono fun _ held => held.1)
    ⟨⟨begun.1, begin_runsBodied holds.1.distinct.occurrencesKeyed holds.2
      (phases.unrun _ _ request role sourceType holds.1 stands admitted)⟩, begun.2⟩
  reserve _ _ element scope holds stands pending popped :=
    have reserved := phases.reserve _ _ element scope holds.1 stands
      (let ⟨held, kept, waiting⟩ := pending; ⟨held, kept.1, waiting⟩)
      (let ⟨leave, writes, rule, rest⟩ := popped; ⟨leave, writes, rule, rest.imp fun _ queued => queued.imp fun _ held => held.1⟩)
    ⟨⟨reserved.1, reserve_runsBodied holds.1 holds.2 element stands.mem⟩, reserved.2⟩
  cancel _ _ _ id holds _ := ⟨cancel_wellFormed holds.1 id, cancelOccurrence_runsBodied holds.1 holds.2 id⟩
  interrupt _ s _ _ holds stands := interruptInside_jobs holds.1 holds.2 stands
    (fun host => holds.2.sub (fun _ member => by rw [disarm_def] at member; exact member)
      fun _ member => (disarm_occurrences s host).subset member)
    (fun _ formed present _ bodied => clearInside_runsBodied formed present _ bodied)
    (fun _ _ bodied => bodied.same rfl rfl) fun _ _ bodied => bodied.same rfl rfl

/-- **The commit's renaming** (`Step.compact`): a renamed record and a renamed occurrence that share a key were one
key before, since the renaming sends no two issued occurrences to one key (`renamed_apart`), and the renaming keeps
roles. -/
theorem compact_runsBodied {schedule : BranchSchedule} {start : State} {log : RunLog} {s t : State}
    (ran : compactSpec schedule start log s = .ok t) (counted : CountersFrom start s) (issued : IssuedBelow s)
    (owned : Owned s) (rooted : Rooted s) (keys : ∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope)
    (bodied : RunsBodied s) (runsIssued : ∀ run ∈ s.slots.multiInstances, OccurrenceIssued s run.occurrence) :
    RunsBodied t := by
  intro run member occurrence present named
  obtain ⟨old, inside, renamed⟩ := compact_bodies ran member
  obtain ⟨original, originalIn, mapped⟩ := compact_occurrence_of ran present
  subst renamed
  rw [mapped.role]
  exact bodied old inside original originalIn
    (renamed_apart counted issued owned rooted keys (runsIssued old inside) originalIn (named.symm.trans mapped.id)).symm

/-- Ordering the journal (`Step.orderJournal`) keeps the form: the ordering keeps the records and the occurrences, and
the renaming keeps the form. -/
theorem orderJournal_runsBodied {program : Program} {schedule : BranchSchedule} {start state : State} {log : RunLog}
    {after : State} (formed : WellFormed program state) (bodied : RunsBodied state) (counted : CountersFrom start state)
    (batches : state.batchSignals = [] ∧ state.batchTokens = [] ∧ state.batchIntents = [])
    (keys : ∀ occurrence ∈ state.occurrences, occurrence.id.scope = occurrence.scope)
    (made : orderJournal schedule start (.ok (state, log)) = .ok after) : RunsBodied after :=
  have facts := ordered_facts log formed counted batches
  compact_runsBodied (orderJournal_spec formed counted batches made) facts.counted facts.issued facts.owned
    facts.rooted keys (bodied.sub (fun _ member => member) fun _ member => member) fun run member => (formed.settled.bodies run member).1

/-- `Step`'s phases keep the pair beside `WellFormed`: the body's by `bodyPhases_bodied`, the rest touching neither
the records nor the occurrences, and the ordering by `orderJournal_runsBodied`. -/
theorem phases_bodied (phases : Phases WellFormed) : Phases BodiedInv :=
  { bodyPhases_bodied phases.toBodyPhases with
    journal := fun _ _ unit transition holds fresh started ended =>
      ⟨phases.journal _ _ unit transition holds.1 fresh started ended, holds.2.same rfl rfl⟩
    queueBatch := fun _ _ unit grouped groups apart journalled holds =>
      ⟨phases.queueBatch _ _ unit grouped groups apart journalled holds.1,
        holds.2.same (by rw [queueBatch_grouped_eq]) (by rw [queueBatch_grouped_eq])⟩
    enterUnit := fun _ _ unit holds unrun unseeded untabled =>
      ⟨phases.enterUnit _ _ unit holds.1 unrun unseeded untabled, holds.2.same rfl rfl⟩
    leaveUnit := fun _ _ holds ran seed => ⟨phases.leaveUnit _ _ holds.1 ran seed, holds.2.same rfl rfl⟩
    unreport := fun _ _ holds => ⟨phases.unreport _ _ holds.1, holds.2.same rfl rfl⟩
    runOrder := fun _ start _ log holds counted batches keys after made =>
      ⟨phases.runOrder _ start _ log holds.1 counted batches keys after made,
        orderJournal_runsBodied holds.1 holds.2 counted batches keys made⟩ }

/-! ## The completion pipeline and the closure -/

/-- The completion pipeline's own phases keep the pair: starting a reservation keeps its role, and removing a record
and journalling an end keep the form. -/
theorem pipelinePhases_bodied (pipeline : PipelinePhases WellFormed) : PipelinePhases BodiedInv where
  startReserved _ state occurrence sourceType holds member free origin :=
    ⟨pipeline.startReserved _ state occurrence sourceType holds.1 member free (origin.mono fun _ held => held.1),
      closeOwnItems_runsBodied (startReserved_runsBodied holds.2 member sourceType) _⟩
  removeOccurrence _ le state occurrence holds member free :=
    have removed := pipeline.removeOccurrence _ le state occurrence holds.1 member free
    ⟨⟨removed.1, removeOccurrence_runsBodied holds.1 holds.2 _⟩, removed.2⟩
  recordEnd _ _ key terminal holds := ⟨pipeline.recordEnd _ _ key terminal holds.1, recordEnd_runsBodied holds.2 key terminal⟩

/-- **A closure keeps the pair** (`Step.settle`): from the hook contract of the pair and the phases of `WellFormed`,
by the walk of `settle_carries`. -/
theorem settle_bodied {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : HookContract hooks hookWrites BodiedInv) (phases : Phases WellFormed)
    (pipeline : PipelinePhases WellFormed) (facts : StateFacts) (framing : Framing hooks hookWrites WellFormed) {ctx : Ctx}
    {fuel work : Nat} {log : RunLog} {round : List SlotKey} {state : State} {after : State × RunLog} (holds : BodiedInv ctx.program state)
    (between : Between state) (ran : settle hooks ctx fuel work log round state = .ok after) :
    BodiedInv ctx.program after.1 ∧ Between after.1 :=
  settle_carries contract (phases_bodied phases).toClosurePhases facts
    (complete_keeps contract (bodyPhases_bodied phases.toBodyPhases) (pipelinePhases_bodied pipeline) facts) framing
    (fun _ _ held => held.1) fuel work log round state after holds between ran

/-- A start's fresh instance keeps the pair. -/
theorem initial_bodied (program : Program) (instanceId : String) (variables : List (String × Value))
    (businessKey : Option String) : BodiedInv program (State.initial instanceId variables businessKey) :=
  ⟨initial_wellFormed instanceId variables businessKey, initial_runsBodied instanceId variables businessKey⟩

end Kernel.Laws.Step
