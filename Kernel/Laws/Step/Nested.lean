module

public import Kernel.Laws.Step.Held
public import Kernel.Laws.State.Nested

/-! # Laws of the step function: the scope tree and the work in it follow the IL nesting (DC17)

`Laws.State.Nests` beside `WellFormed` (`NestedInv`) across a closure's phases (`closurePhases_nested`) and the
completion pipeline's (`pipelinePhases_nested`, so `complete_keeps`), from the hook contract of the pair, the one
obligation on the hooks: `HookContract hooks NestedInv`, which K5b discharges for the registered hooks with the writer
laws of `Laws.State.Nested` (each scope occurrence a hook enters, flow token it emits, begin or occurrence it queues and
reservation it makes lies where its element's work may). Step's own phases put work only where a queue that kept the
pair placed it: a begin lies where its flow token, its queued begin or the root's top level placed it
(`origin_placed`), and a reservation where its queued occurrence did; every other phase removes or moves work only.
The commit's renaming keeps the pair too (`orderJournal_nests`, so `phases_nested`): it renames keys and keeps elements,
and the queues it leaves are empty. The module
reads no hook body; it reaches `Laws.Step`'s contract through `Laws.Step.Held`, as that module reaches it through
`Laws.Step.Bodied`, since each module on the way has five importers (guard 15). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step Kernel.Laws.State

/-- `WellFormed` with DC17's nesting beside it. -/
def NestedInv (program : Program) (s : State) : Prop := WellFormed program s ∧ Nests program s

/-- Taking a token off the queue (`State.takeToken`) keeps the scope occurrences and the occurrences, and queues
nothing. -/
theorem takeToken_shrinks (s : State) (unit : UnitKey) : Shrinks s (s.takeToken unit) := by
  rw [takeToken_eq]
  refine .of_lists (fun _ inside => inside) (fun _ inside => inside) (fun token inside => ?_) (fun _ inside => inside)
  rcases List.mem_append.mp inside with keyed | batch
  · exact List.mem_append_left _ (mem_values_erase keyed)
  · exact List.mem_append_right _ batch

/-- **Where a begin's work lies**, read off its origin (`BeginOrigin`): the target of the flow token it arrives on, a
queued begin, or a root-process element in the root, which holds no element. -/
theorem origin_placed {pick : Pick} {program : Program} {state : State} {request : BeginRequest}
    (holds : NestedInv program state) (origin : BeginOrigin pick NestedInv program state request) :
    BeginPlaced program state request := by
  rcases origin with ⟨_, unreserved, fresh⟩ | ⟨queue, held, dequeued, -⟩
  · have reserved : ∀ o ∈ state.occurrences, request.reserved = some o.id → o.element = request.element :=
      fun _ _ named => by rw [unreserved] at named; cases named
    rcases fresh with fromFlow | ⟨rooted, _, top⟩
    · obtain ⟨flow, left, ⟨target, _⟩, ⟨queue, popped, held, ⟨taken, scopes, -, still⟩⟩⟩ := fromFlow
      obtain ⟨unit, found, made⟩ := taken.found
      subst made
      have placed := held.2.2.flows flow request.scope left (mem_allQueuedTokens_of found) request.element target
      refine ⟨placed.shrink (fun entry inside => (takeToken_shrinks queue unit).scopes entry (scopes ▸ inside)) ?_, reserved⟩
      -- The owner stood when the token was taken and stands still, so it is the one that owned it then.
      rintro entry inside ⟨body, present, owns, role⟩
      obtain ⟨owner, was, named, _⟩ := held.1.owned.scopeOwners entry
        ((takeToken_shrinks queue unit).scopes entry (scopes ▸ inside)) body.id owns
      have stays := still owner (by rw [takeToken_eq]; exact was)
      cases nodup_map_eq holds.1.distinct.occurrences stays present named
      exact ⟨_, was, owns, role⟩
    · refine ⟨fun holder member named => ⟨.lies (.top (holds.2.2.root holder member (named.trans rooted)) top), ?_⟩, reserved⟩
      -- The root has no parent, so no occurrence owns it.
      rintro ⟨body, present, owns, _⟩
      have link := holds.1.ownedBelow holder member body present owns
      rw [(holds.1.rooted.2.1 holder member).mpr (named.trans rooted)] at link; cases link
  · rcases dequeued with ⟨unit, picked, made⟩ | taken
    · subst made
      exact (held.2.2.queued request (.inl (mem_allSignals_of picked.queued))).shrink (fun _ inside => inside)
        fun _ inside => inside
    · obtain ⟨unit, found, made⟩ := taken.found
      subst made
      have shrinks := takeToken_shrinks queue unit
      exact (held.2.2.queued request (.inr (mem_allQueuedTokens_of found))).shrink shrinks.scopes shrinks.occurrences

/-- Where a reservation's work lies, read off the queued occurrence it was taken from (`Laws.State.Popped`). -/
theorem popped_placed {program : Program} {state : State} {element : ElementId} {scope : ScopeOccurrenceId}
    {leave : Leave} {writes : List (String × Value)} {rule : WriteRule} {offers : List WriteEvent}
    (popped : Popped (NestedInv program) (.occur element scope leave writes rule offers) state) :
    PlacedAt program state scope element := by
  obtain ⟨queue, unit, rest⟩ := popped
  obtain ⟨held, found, made⟩ := rest
  subst made
  exact (held.2.2.occurs element scope leave writes rule offers (mem_allSignals_of found)).shrink (fun _ inside => inside)
    fun _ _ holds => holds.shrink fun _ inside => inside

/-! ## `Step`'s own phases -/

/-- The phases a micro-step's body runs keep the pair beside `WellFormed`: the reads are `WellFormed`'s, a begin and a
reservation put work where its origin placed it, and every other phase removes or moves work only. -/
theorem bodyPhases_nested (phases : BodyPhases WellFormed) : BodyPhases NestedInv where
  clock _ _ atMs holds := ⟨phases.clock _ _ atMs holds.1, holds.2.same rfl rfl rfl rfl⟩
  offered _ _ count holds := ⟨phases.offered _ _ count holds.1, holds.2.same rfl rfl rfl rfl⟩
  dequeue _ _ signals holds fewer := ⟨phases.dequeue _ _ signals holds.1 fewer,
    holds.2.shrink (.of_lists (fun _ inside => inside) (fun _ inside => inside) (fun _ inside => inside)
      fun _ inside => (List.mem_append.mp inside).elim (List.mem_append_left _)
        fun batch => List.mem_append_right _ (fewer.sublist.subset batch))⟩
  unqueue _ _ unit issuer holds := ⟨phases.unqueue _ _ unit issuer holds.1,
    holds.2.shrink (.of_lists (fun _ inside => inside) (fun _ inside => inside) (fun _ inside => inside)
      fun _ inside => allSignals_unqueue _ inside)⟩
  untoken _ state unit issuer holds := ⟨phases.untoken _ _ unit issuer holds.1, holds.2.shrink (takeToken_shrinks state unit)⟩
  queueWrite _ _ scope writes writer holds := ⟨phases.queueWrite _ _ scope writes writer holds.1,
    signal_nests holds.2 (fun _ made => by cases made) fun _ _ _ _ _ _ made => by cases made⟩
  queueRemove _ _ scope names source holds := ⟨phases.queueRemove _ _ scope names source holds.1,
    signal_nests holds.2 (fun _ made => by cases made) fun _ _ _ _ _ _ made => by cases made⟩
  queueRelease _ _ occurrence holds := ⟨phases.queueRelease _ _ occurrence holds.1,
    signal_nests holds.2 (fun _ made => by cases made) fun _ _ _ _ _ _ made => by cases made⟩
  takeHeld _ _ id holds :=
    ⟨phases.takeHeld _ _ id holds.1, by rw [takeHeld_def, dropHeld_eq]; exact holds.2.same rfl rfl rfl rfl⟩
  holdWrites _ _ id writes holds :=
    ⟨phases.holdWrites _ _ id writes holds.1, by rw [holdWrites_eq]; exact holds.2.same rfl rfl rfl rfl⟩
  recordActivation _ _ occurrence holds :=
    ⟨phases.recordActivation _ _ occurrence holds.1, by rw [recordActivation_eq]; exact holds.2.same rfl rfl rfl rfl⟩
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
  endInstance _ le state status failure holds recorded := by
    refine ⟨phases.endInstance _ le _ status failure holds.1 recorded, ?_⟩
    rw [endInstance_eq]
    have cleared := clearInside_cleared (le := le) holds.1 holds.1.rooted.1 []
    exact (holds.2.shrink (.of_lists (fun entry inside => ((cleared.scopes entry).mp inside).1)
      (fun o inside => ((cleared.occurrences o).mp inside).1) (fun token inside => ((cleared.tokens token).mp inside).1)
      fun _ inside => cleared.signals ▸ inside)).same rfl rfl rfl rfl
  begin _ _ request role sourceType holds stands admitted roled bodied assigned origin :=
    have begun := phases.begin _ _ request role sourceType holds.1 stands admitted roled bodied assigned
      (origin.mono fun _ held => held.1)
    ⟨⟨begun.1, begin_nests holds.1 holds.2 stands.mem (origin_placed holds origin) admitted.2.1 role sourceType⟩, begun.2⟩
  reserve _ _ element scope holds stands pending popped :=
    have reserved := phases.reserve _ _ element scope holds.1 stands
      (let ⟨held, kept, waiting⟩ := pending; ⟨held, kept.1, waiting⟩)
      (let ⟨leave, writes, rule, rest⟩ := popped; ⟨leave, writes, rule, rest.imp fun _ queued => queued.imp fun _ held => held.1⟩)
    have placed := let ⟨_, _, _, rest⟩ := popped; let ⟨_, queued⟩ := rest; popped_placed queued
    ⟨⟨reserved.1, reserve_nests holds.1 holds.2 stands.mem placed⟩, reserved.2⟩
  cancel _ _ _ id holds _ := ⟨cancel_wellFormed holds.1 id, cancelOccurrence_nests holds.1 holds.2 id⟩

/-- A closure's phases keep the pair beside `WellFormed`: the body's by `bodyPhases_nested`, the rest touching neither
the scope occurrences nor the occurrences, and moving a micro-step's batches into the queues adds no queued work. -/
theorem closurePhases_nested (phases : ClosurePhases WellFormed) : ClosurePhases NestedInv :=
  { bodyPhases_nested phases.toBodyPhases with
    journal := fun _ _ unit transition holds fresh started ended =>
      ⟨phases.journal _ _ unit transition holds.1 fresh started ended, holds.2.same rfl rfl rfl rfl⟩
    queueBatch := fun _ state unit grouped groups apart journalled holds =>
      ⟨phases.queueBatch _ _ unit grouped groups apart journalled holds.1,
        holds.2.shrink (.of_lists (fun _ inside => by rw [queueBatch_grouped_eq] at inside; exact inside)
          (fun _ inside => by rw [queueBatch_grouped_eq] at inside; exact inside)
          (fun _ inside => (allQueuedTokens_queueBatch state unit grouped).subset inside)
          fun _ inside => (allSignals_queueBatch state unit grouped).subset inside)⟩
    enterUnit := fun _ _ unit holds unrun unseeded untabled =>
      ⟨phases.enterUnit _ _ unit holds.1 unrun unseeded untabled, holds.2.same rfl rfl rfl rfl⟩
    leaveUnit := fun _ _ holds ran seed => ⟨phases.leaveUnit _ _ holds.1 ran seed, holds.2.same rfl rfl rfl rfl⟩
    unreport := fun _ _ holds => ⟨phases.unreport _ _ holds.1, holds.2.same rfl rfl rfl rfl⟩ }

/-! ## The completion pipeline and the closure -/

/-- The completion pipeline's own phases keep the pair: starting a reservation keeps it where it stood, and removing a
record and journalling an end remove work only. -/
theorem pipelinePhases_nested (pipeline : PipelinePhases WellFormed) : PipelinePhases NestedInv where
  startReserved _ state occurrence sourceType holds member free origin :=
    ⟨pipeline.startReserved _ state occurrence sourceType holds.1 member free (origin.mono fun _ held => held.1),
      closeOwnItems_nests (startReserved_nests holds.1 holds.2 member sourceType) _⟩
  removeOccurrence _ le state occurrence holds member free :=
    have removed := pipeline.removeOccurrence _ le state occurrence holds.1 member free
    ⟨⟨removed.1, removeOccurrence_nests holds.1 holds.2 _⟩, removed.2⟩
  recordEnd _ _ key terminal holds := ⟨pipeline.recordEnd _ _ key terminal holds.1, recordEnd_nests holds.2 key terminal⟩

/-- **A closure keeps the pair** (`Step.settle`): from the hook contract of the pair and the phases of `WellFormed`,
by the walk of `settle_carries`. -/
theorem settle_nested {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (contract : HookContract hooks hookWrites NestedInv) (phases : ClosurePhases WellFormed)
    (bodyPhases : BodyPhases WellFormed) (pipeline : PipelinePhases WellFormed) (facts : StateFacts)
    (framing : Framing hooks hookWrites WellFormed) {ctx : Ctx} {fuel work : Nat} {log : RunLog} {round : List SlotKey} {state : State}
    {after : State × RunLog} (holds : NestedInv ctx.program state) (between : Between state)
    (ran : settle hooks ctx fuel work log round state = .ok after) : NestedInv ctx.program after.1 ∧ Between after.1 :=
  settle_carries contract (closurePhases_nested phases) facts
    (complete_keeps contract (bodyPhases_nested bodyPhases) (pipelinePhases_nested pipeline) facts) framing
    (fun _ _ held => held.1) fuel work log round state after holds between ran

/-! ## The commit -/

/-- The settled state the commit orders keeps the pair: the ordering keeps the scope occurrences and the occurrences,
and empties the queues. -/
theorem ordered_nests {program : Program} {start state : State} (log : RunLog) (formed : WellFormed program state)
    (counted : CountersFrom start state)
    (batches : state.batchSignals = [] ∧ state.batchTokens = [] ∧ state.batchIntents = []) (nests : Nests program state) :
    Nests program (ordered log state) :=
  have facts := ordered_facts log formed counted batches
  nests.shrink (.of_lists (fun _ member => member) (fun _ member => member)
    (fun _ member => by rw [facts.quietTokens] at member; cases member)
    (fun _ member => by rw [facts.quietSignals] at member; cases member))

/-- **The commit's renaming keeps the pair** (DC12): it renames each scope occurrence's key and keeps its element and
whether it is a called root, renames no two standing keys alike, and renames a parent link with its child; the queues
it leaves are empty. -/
theorem compact_nests {program : Program} {schedule : BranchSchedule} {start : State} {log : RunLog} {s t : State}
    (ran : compactSpec schedule start log s = .ok t) (counted : CountersFrom start s) (issued : IssuedBelow s)
    (owned : Owned s) (rooted : Rooted s) (quiet : allSignals s = [] ∧ allQueuedTokens s = []) (nests : Nests program s) :
    Nests program t := by
  obtain ⟨H, history⟩ := historic_of issued rooted
  have fixes : Fixes (commitRenaming schedule start log s) := renameBy_fixes _
  have layered : ∀ x ∈ standingKeys s, Layered x.segments := fun x standing =>
    history.layered x (history.standing_key standing)
  have apart := standing_apart (schedule := schedule) (log := log) counted rooted issued
  have quiet' := compact_quiet ran quiet
  have holders : ∀ {x id}, x ∈ standingKeys s → PlacedAt program s x id →
      PlacedAt program t (renameScope (commitRenaming schedule start log s) x) id := by
    intro x id standing placed holder member named
    obtain ⟨old, inside, rfl⟩ := compact_scopeRecord_of ran member
    have same := apart old.id (List.mem_map_of_mem inside) x standing named
    refine ⟨PlacedIn.congr (holder := old) rfl (by simp) (placed old inside same).1, ?_⟩
    -- A renamed scope occurrence's owner is its owner renamed, in the same role.
    rintro ⟨body, present, owns, role⟩
    obtain ⟨was, wasIn, mapped⟩ := compact_occurrence_of ran present
    obtain ⟨id, isOwner, sameId⟩ := Option.map_eq_some_iff.mp owns
    obtain ⟨owner, ownerIn, rfl, _⟩ := owned.scopeOwners old inside id isOwner
    have one := renamed_apart (schedule := schedule) (log := log) counted issued owned rooted owned.occurrenceKeys
      (issued.occurrences owner ownerIn) wasIn (sameId.trans mapped.id)
    exact (placed old inside same).2 ⟨was, wasIn, isOwner.trans (congrArg some one), mapped.role ▸ role⟩
  obtain ⟨key, placed⟩ := nests
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro child childIn holder holderIn linked
    obtain ⟨c, cIn, rfl⟩ := compact_scopeRecord_of ran childIn
    obtain ⟨h, hIn, rfl⟩ := compact_scopeRecord_of ran holderIn
    have link : (renameScope (commitRenaming schedule start log s) c.id).parent? =
        some (renameScope (commitRenaming schedule start log s) h.id) := linked
    rw [renamed_parent fixes (layered c.id (List.mem_map_of_mem cIn))] at link
    obtain ⟨p, up, same⟩ := Option.map_eq_some_iff.mp link
    have stands : p ∈ standingKeys s := parent_mem rooted cIn up
    have named := apart p stands h.id (List.mem_map_of_mem hIn) same
    obtain ⟨entered, element, lies⟩ := key c cIn h hIn (by rw [ScopeOccurrence.parent_eq, up, named])
    exact ⟨entered, element, PlacedIn.congr (holder := h) rfl (by simp) lies⟩
  · intro holder member named
    obtain ⟨old, inside, rfl⟩ := compact_scopeRecord_of ran member
    have oldLayered := layered old.id (List.mem_map_of_mem inside)
    exact placed.root old inside ((renamed_root rooted fixes oldLayered).mp named)
  · intro occurrence member
    obtain ⟨old, inside, mapped⟩ := compact_occurrence_of ran member
    rw [mapped.scope, mapped.element]
    exact holders (owned.occurrenceScopes old inside) (placed.occurrences old inside)
  · intro _ _ _ member
    rw [quiet'.2] at member
    cases member
  · intro _ queued
    rcases queued with signal | token
    · rw [quiet'.1] at signal; cases signal
    · rw [quiet'.2] at token; cases token
  · intro _ _ _ _ _ _ member
    rw [quiet'.1] at member
    cases member

/-- **Ordering the journal keeps the pair** (`Step.orderJournal`), in the form `Phases.runOrder` takes it. -/
theorem orderJournal_nests {schedule : BranchSchedule} {program : Program} {start state after : State} {log : RunLog}
    (formed : WellFormed program state) (counted : CountersFrom start state)
    (batches : state.batchSignals = [] ∧ state.batchTokens = [] ∧ state.batchIntents = [])
    (made : orderJournal schedule start (.ok (state, log)) = .ok after) (nests : Nests program state) :
    Nests program after :=
  have facts := ordered_facts log formed counted batches
  compact_nests (orderJournal_spec formed counted batches made) facts.counted facts.issued facts.owned facts.rooted
    ⟨facts.quietSignals, facts.quietTokens⟩ (ordered_nests log formed counted batches nests)

/-- `Step`'s phases keep the pair beside `WellFormed`: the closure's by `closurePhases_nested`, the commit's by
`orderJournal_nests`. -/
theorem phases_nested (phases : Phases WellFormed) : Phases NestedInv :=
  { closurePhases_nested phases.toClosurePhases with
    runOrder := fun _ start _ log holds counted batches keys after made =>
      ⟨phases.runOrder _ start _ log holds.1 counted batches keys after made,
        orderJournal_nests holds.1 counted batches made holds.2⟩ }

/-- Resetting a committed state's journal for the next input keeps the pair. -/
theorem reset_nested {program : Program} {state : State} (holds : NestedInv program state) (committed : Committed state) :
    NestedInv program { state with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅,
                                   draft := {}, writes := [], completionBase := state.nextOrder } :=
  ⟨reset_wellFormed holds.1 committed, holds.2.same rfl rfl rfl rfl⟩

end Kernel.Laws.Step
