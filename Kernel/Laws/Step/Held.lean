module

public import Kernel.Laws.Step.Bodied
public import Kernel.Laws.State.Held

/-! # Laws of the step function: a held occurrence is begun, so a begin takes a key no held entry has (K5a)

`Laws.State.HeldBegun` beside `WellFormed` (`HeldInv`) across `Step`'s own phases (`phases_held`), the completion
pipeline (`pipelinePhases_held`, so `complete_keeps`) and so a whole closure (`settle_held`), from what the hooks must
keep (`HeldHooks`); `Proofs.Step.reaches_held` lifts it to every state the closure relation reaches, whichever enabled
unit runs. Under it every begin hands its entry hook an occurrence no held entry names (`begin_unheld`), the absence
fact under which an entry that holds its occurrence adds exactly one held entry (`HeldHooks.arrival_size`,
`Laws.Hooks.hold_size`). The commit's renaming keeps the form, since it renames no two issued occurrences alike
(`compact_heldBegun`). Nothing executable imports this module; it reads no hook body.
-/

@[expose] public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step Kernel.Laws.State

/-- `WellFormed` with the held-record creation law's invariant beside it. -/
def HeldInv (program : Program) (s : State) : Prop := WellFormed program s ∧ HeldBegun s

/-- **The absence fact a held entry's creation needs**: `State.beginOccurrence` of an admitted request, in a scope
occurrence that stands, begins an occurrence no held entry names (`Laws.State.begin_unheld`): the request's reservation
is beginnable, so unbegun. `Step.begin` hands that state and that occurrence to the arrival hook, the one caller of
`State.hold`. -/
theorem begin_unheld {program : Program} {state : State} {request : BeginRequest} (holds : HeldInv program state)
    (role : ActivationRole) (sourceType : String) (stands : ScopeStands state request.scope)
    (admitted : Admitted state request) :
    (state.beginOccurrence request role sourceType).1.slots.heldMap[(state.beginOccurrence request role sourceType).2.id]? =
      none :=
  Laws.State.begin_unheld holds.1 holds.2 role sourceType stands.mem fun id reserved =>
    fun occurrence member named => ((admitted.2.1 id (by simp [names, reserved])).1.2 occurrence member named).1

/-- **What the hooks must keep and do of held entries**, one obligation per `Hooks` field (KD7): the hook contract of
`HeldInv`, and of the hooks of a begin that hold, the entries `Hooks.enterActivity` (an unavailable InputSet, BPMN 2.0.2
§10.4.2, a Call's copied inputs included), `Hooks.enterSubProcess` (a Sub-Process's) and `Hooks.enterBody` (an
unavailable count or collection), that the only held entry they create is their own occurrence's in its scope occurrence, and that they drop none. A
release that holds again needs no obligation: `Step.releaseHeld` then returns the state it started from. Apart from
`HookContract`, so the registered hooks' contract of `WellFormed` stands unchanged. The field `enterSubProcess` is
false of the registered hooks: an interrupting Event Sub-Process clears the held entries of the scope occurrence it
starts in, as it must (docs/kernel/k5b/PILOT-FINDINGS-LEDGER.md, PF6). -/
structure HeldHooks (hooks : Hooks) (hookWrites : Laws.Step.PipelineWrites) : Prop where
  contract : HookContract hooks hookWrites HeldInv
  enterActivity : ∀ ctx header payload occurrence state after result, HeldInv ctx.program state →
    occurrence ∈ state.occurrences → occurrence.begun = true →
    hooks.enterActivity ctx header payload occurrence state = .ok (after, result) →
    after.slots.heldMap = state.slots.heldMap ∨
      after.slots.heldMap = state.slots.heldMap.insert occurrence.id { scope := occurrence.scope }
  enterSubProcess : ∀ ctx header payload occurrence entry state after result, HeldInv ctx.program state →
    occurrence ∈ state.occurrences → occurrence.begun = true →
    hooks.enterSubProcess ctx header payload occurrence entry state = .ok (after, result) →
    after.slots.heldMap = state.slots.heldMap ∨
      after.slots.heldMap = state.slots.heldMap.insert occurrence.id { scope := occurrence.scope }
  enterBody : ∀ ctx header envelope loop occurrence state after result, HeldInv ctx.program state →
    occurrence ∈ state.occurrences → occurrence.begun = true →
    hooks.enterBody ctx header envelope loop occurrence state = .ok (after, result) →
    after.slots.heldMap = state.slots.heldMap ∨
      after.slots.heldMap = state.slots.heldMap.insert occurrence.id { scope := occurrence.scope }

/-- An arrival that holds at most its own unheld occurrence keeps every held entry and grows the held entries by
exactly one when it holds: no entry merges into its occurrence's. -/
theorem arrival_size {before after : HeldMap} {occurrence : Occurrence} (unheld : before[occurrence.id]? = none)
    (kept : after = before ∨ after = before.insert occurrence.id { scope := occurrence.scope }) :
    after.size = before.size ∨ (after[occurrence.id]? = some { scope := occurrence.scope } ∧ after.size = before.size + 1) := by
  rcases kept with rfl | rfl
  · exact .inl rfl
  · refine .inr ⟨Std.ExtTreeMap.getElem?_insert_self, ?_⟩
    rw [Std.ExtTreeMap.size_insert, Std.ExtTreeMap.contains_eq_isSome_getElem?, unheld]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]

/-- **The held-record creation law at an Activity's entry** (K5a): from an occurrence no held entry names, as every
begin hands one over (`begin_unheld`), the entry either holds nothing or adds exactly its occurrence's entry. -/
theorem HeldHooks.enterActivity_size {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (obligations : HeldHooks hooks hookWrites) {ctx : Ctx} {header : Header}
    {payload : ActivityPayload} {occurrence : Occurrence} {state after : State}
    {result : Option (List (String × Value))} (holds : HeldInv ctx.program state)
    (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    (unheld : state.slots.heldMap[occurrence.id]? = none)
    (ran : hooks.enterActivity ctx header payload occurrence state = .ok (after, result)) :
    after.slots.heldMap.size = state.slots.heldMap.size ∨
      (after.slots.heldMap[occurrence.id]? = some { scope := occurrence.scope } ∧
        after.slots.heldMap.size = state.slots.heldMap.size + 1) :=
  arrival_size unheld (obligations.enterActivity _ _ _ _ _ _ _ holds member begun ran)

/-- **The held-record creation law at a Scope's entry**, as at an Activity's. -/
theorem HeldHooks.enterSubProcess_size {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (obligations : HeldHooks hooks hookWrites) {ctx : Ctx} {header : Header}
    {payload : ScopePayload} {occurrence : Occurrence} {entry : ScopeEntry} {state after : State}
    {result : Option ScopeOccurrenceId} (holds : HeldInv ctx.program state) (member : occurrence ∈ state.occurrences)
    (begun : occurrence.begun = true) (unheld : state.slots.heldMap[occurrence.id]? = none)
    (ran : hooks.enterSubProcess ctx header payload occurrence entry state = .ok (after, result)) :
    after.slots.heldMap.size = state.slots.heldMap.size ∨
      (after.slots.heldMap[occurrence.id]? = some { scope := occurrence.scope } ∧
        after.slots.heldMap.size = state.slots.heldMap.size + 1) :=
  arrival_size unheld (obligations.enterSubProcess _ _ _ _ _ _ _ _ holds member begun ran)

/-- **The held-record creation law at a Multi-Instance body's entry** (K5a), as at an Activity's. -/
theorem HeldHooks.enterBody_size {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (obligations : HeldHooks hooks hookWrites) {ctx : Ctx}
    {header : Header} {envelope : Envelope} {loop : MultiInstance} {occurrence : Occurrence} {state after : State}
    {result : Option ScopeOccurrenceId} (holds : HeldInv ctx.program state) (member : occurrence ∈ state.occurrences)
    (begun : occurrence.begun = true) (unheld : state.slots.heldMap[occurrence.id]? = none)
    (ran : hooks.enterBody ctx header envelope loop occurrence state = .ok (after, result)) :
    after.slots.heldMap.size = state.slots.heldMap.size ∨
      (after.slots.heldMap[occurrence.id]? = some { scope := occurrence.scope } ∧
        after.slots.heldMap.size = state.slots.heldMap.size + 1) :=
  arrival_size unheld (obligations.enterBody _ _ _ _ _ _ _ _ holds member begun ran)

/-! ## `Step`'s own phases -/

/-- The phases a micro-step's body runs keep the pair beside `WellFormed`: the reads are `WellFormed`'s, and each state
operation keeps the form by its `Laws.State` law. -/
theorem bodyPhases_held (phases : BodyPhases WellFormed) : BodyPhases HeldInv where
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
  takeHeld _ s id holds := ⟨phases.takeHeld _ _ id holds.1, takeHeld_heldBegun holds.2 id⟩
  holdWrites _ _ id writes holds := ⟨phases.holdWrites _ _ id writes holds.1, holdWrites_heldBegun holds.2 id writes⟩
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
    exact clearRoot_heldBegun holds.1 holds.2 status failure
  begin _ _ request role sourceType holds stands admitted roled bodied assigned origin :=
    have begun := phases.begin _ _ request role sourceType holds.1 stands admitted roled bodied assigned
      (origin.mono fun _ held => held.1)
    ⟨⟨begun.1, begin_heldBegun holds.1.distinct.occurrencesKeyed holds.2 request role sourceType⟩, begun.2⟩
  reserve _ _ element scope holds stands pending popped :=
    have reserved := phases.reserve _ _ element scope holds.1 stands
      (let ⟨held, kept, waiting⟩ := pending; ⟨held, kept.1, waiting⟩)
      (let ⟨leave, writes, rule, rest⟩ := popped; ⟨leave, writes, rule, rest.imp fun _ queued => queued.imp fun _ held => held.1⟩)
    ⟨⟨reserved.1, reserve_heldBegun holds.1 holds.2 element stands.mem⟩, reserved.2⟩
  cancel _ _ _ id holds _ := ⟨cancel_wellFormed holds.1 id, cancelOccurrence_heldBegun holds.1 holds.2 id⟩
  interrupt _ s _ _ holds stands := interruptInside_jobs holds.1 holds.2 stands
    (fun host => holds.2.sub (fun _ member => by rw [disarm_def] at member; exact member)
      fun _ member => (disarm_occurrences s host).subset member)
    (fun _ formed present _ held => clearInside_heldBegun formed present _ held)
    (fun _ _ held => held.same rfl rfl) fun _ _ held => held.same rfl rfl

/-- **The commit's renaming** (`Step.compact`): a renamed held entry and a renamed occurrence that share a key were one
key before, since the renaming sends no two issued occurrences to one key (`renamed_apart`), and the renaming keeps
whether an occurrence is begun. -/
theorem compact_heldBegun {schedule : BranchSchedule} {start : State} {log : RunLog} {s t : State}
    (ran : compactSpec schedule start log s = .ok t) (counted : CountersFrom start s) (issued : IssuedBelow s)
    (owned : Owned s) (rooted : Rooted s) (keys : ∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope)
    (held : HeldBegun s) (heldIssued : ∀ entry ∈ s.slots.held, OccurrenceIssued s entry.occurrence) :
    HeldBegun t := by
  intro entry member occurrence present named
  rw [compact_slots ran] at member
  obtain ⟨old, inside, rfl⟩ := renameSlots_held_of member
  obtain ⟨original, originalIn, mapped⟩ := compact_occurrence_of ran present
  rw [mapped.begun]
  exact held old inside original originalIn
    (renamed_apart counted issued owned rooted keys (heldIssued old inside) originalIn (named.symm.trans mapped.id)).symm

/-- Ordering the journal (`Step.orderJournal`) keeps the form: the ordering keeps the held entries and the occurrences,
and the renaming keeps the form. -/
theorem orderJournal_heldBegun {program : Program} {schedule : BranchSchedule} {start state : State} {log : RunLog}
    {after : State} (formed : WellFormed program state) (held : HeldBegun state) (counted : CountersFrom start state)
    (batches : state.batchSignals = [] ∧ state.batchTokens = [] ∧ state.batchIntents = [])
    (keys : ∀ occurrence ∈ state.occurrences, occurrence.id.scope = occurrence.scope)
    (made : orderJournal schedule start (.ok (state, log)) = .ok after) : HeldBegun after :=
  have facts := ordered_facts log formed counted batches
  compact_heldBegun (orderJournal_spec formed counted batches made) facts.counted facts.issued facts.owned
    facts.rooted keys (held.sub (fun _ member => member) fun _ member => member)
    fun _ member => have ⟨_, found, _⟩ := heldEntry_of member; (formed.covered.held _ _ found).2.2

/-- `Step`'s phases keep the pair beside `WellFormed`: the body's by `bodyPhases_held`, the rest touching neither the
held entries nor the occurrences, and the ordering by `orderJournal_heldBegun`. -/
theorem phases_held (phases : Phases WellFormed) : Phases HeldInv :=
  { bodyPhases_held phases.toBodyPhases with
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
        orderJournal_heldBegun holds.1 holds.2 counted batches keys made⟩ }

/-! ## The completion pipeline and the closure -/

/-- The completion pipeline's own phases keep the pair: starting a reservation begins it, and removing a record and
journalling an end keep the form. -/
theorem pipelinePhases_held (pipeline : PipelinePhases WellFormed) : PipelinePhases HeldInv where
  startReserved _ state occurrence sourceType holds member free origin :=
    ⟨pipeline.startReserved _ state occurrence sourceType holds.1 member free (origin.mono fun _ held => held.1),
      closeOwnItems_heldBegun (startReserved_heldBegun holds.2 sourceType) _⟩
  removeOccurrence _ le state occurrence holds member free :=
    have removed := pipeline.removeOccurrence _ le state occurrence holds.1 member free
    ⟨⟨removed.1, removeOccurrence_heldBegun holds.1 holds.2 _⟩, removed.2⟩
  recordEnd _ _ key terminal holds := ⟨pipeline.recordEnd _ _ key terminal holds.1, recordEnd_heldBegun holds.2 key terminal⟩

/-- **A closure keeps the pair** (`Step.settle`): from the hooks' obligations and the phases of `WellFormed`, by the walk
of `settle_carries`. -/
theorem settle_held {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (obligations : HeldHooks hooks hookWrites) (phases : Phases WellFormed)
    (pipeline : PipelinePhases WellFormed) (facts : StateFacts) (framing : Framing hooks hookWrites WellFormed) {ctx : Ctx}
    {fuel work : Nat} {log : RunLog} {round : List SlotKey} {state : State} {after : State × RunLog} (holds : HeldInv ctx.program state)
    (between : Between state) (ran : settle hooks ctx fuel work log round state = .ok after) :
    HeldInv ctx.program after.1 ∧ Between after.1 :=
  settle_carries obligations.contract (phases_held phases).toClosurePhases facts
    (complete_keeps obligations.contract (bodyPhases_held phases.toBodyPhases) (pipelinePhases_held pipeline) facts)
    framing (fun _ _ held => held.1) fuel work log round state after holds between ran

/-- A start's fresh instance keeps the pair. -/
theorem initial_held (program : Program) (instanceId : String) (variables : List (String × Value))
    (businessKey : Option String) : HeldInv program (State.initial instanceId variables businessKey) :=
  ⟨initial_wellFormed instanceId variables businessKey, initial_heldBegun instanceId variables businessKey⟩

end Kernel.Laws.Step
