module

public import Kernel.Laws.MultiInstance
public import Kernel.Proofs.MultiInstance.Records

/-! # Proofs: what Multi-Instance's hooks keep and enter

What `Hooks.enterBody`, `Hooks.behaveBody`, `Hooks.instanceCompleted` and `Hooks.instanceEnded` keep, enter, queue and read, derived through the
operations record `Laws.MultiInstance.MultiInstanceOps` from what `Laws.MultiInstance` proves each does
(`enterBody_spec`, `behaveBody_spec`, `instanceCompleted_spec`, `beginInstances_spec`, `finish_spec`): the invariant they keep,
each instance they enter anew holding its `loopCounter` (`SlotsCounted`), the signals an instance's completion queues
(`instanceLeft_queues`), the output collection its completion of the last instance writes
(`instanceCompleted_collects`) and the counters it found held. Nothing here sees a feature body. Nothing executable imports
this module.
-/

@[expose] public section

namespace Kernel.Proofs.MultiInstance

variable {le : Issue → Issue → Bool}

open Kernel
open Kernel.Laws.MultiInstance (MultiInstanceOps Entering Begun SlotsCounted EndsInstance Stands Awaits recorded leftWith
  setRun_eq beginInstances_spec enterBody_spec behaveBody_spec instanceCompleted_spec InstanceLeft finish_spec LoopOf)

variable {program : Program} {inv : State → Prop} {settled : State → OccurrenceId → Prop}

/-! ## The invariant -/

/-- Entering and queuing a body's instances below its scope occurrence keeps `inv`, given that a body some slot of
which no longer waits is held and opens by its element's loop, and that any record held under the body's key is the
body's. -/
theorem opened_keeps (ops : MultiInstanceOps program inv settled)
    {ctx : Ctx} {loop : MultiInstance} {run : MultiInstanceRun} {state queued : State} {instances : List Iteration}
    {count : Nat} {running : ActiveIndex} (begun : Laws.MultiInstance.Opened inv settled ctx loop state run queued instances count running)
    (linked : (∃ slot ∈ run.instances, slot ≠ .waiting) →
      run ∈ state.slots.multiInstances ∧ LoopOf program run.element loop)
    (stored : ∀ other ∈ state.slots.multiInstances, other.occurrence = run.occurrence → other = run) :
    inv (Feature.MultiInstance.setRun queued (Laws.MultiInstance.begunRun run instances count running)) := by
  refine (ops.runs queued run (Laws.MultiInstance.begunRun run instances count running) loop begun.entering.1
    begun.entering.2.1
    (begun.entering.2.2.2.1.of_instances (by rw [Laws.MultiInstance.begunRun_instances, Laws.State.instances_mk_slotsOf])
      rfl) begun.coherent begun.opens begun.entering.anchored
    (fun waiting => ⟨begun.slots ▸ (linked waiting).1, (linked waiting).2⟩) ?_
    fun other member same => stored other (begun.slots ▸ member) same).1
  rcases begun.entering.2.2.2.2.2 with held | ⟨entry, member, facts⟩
  · exact ops.linked _ run begun.entering.1 held
  · exact ⟨entry, member, facts.1, facts.2.2.2⟩

/-- Generating a body's instances below its scope occurrence, beginning or staging them, keeps `inv`, given that a body
some slot of which no longer waits is held, for the loop of the body's element, and that any record held under the
body's key is the body's. -/
theorem generate_keeps {ctx : Ctx} (ops : MultiInstanceOps ctx.program inv settled)
    {loop : MultiInstance} {items : Array Value} {run : MultiInstanceRun} {priorities : List (Option Int)} {state : State}
    (coherent : Laws.State.Coherent run) (entering : Entering inv settled run state run.instances [])
    (looping : LoopOf ctx.program run.element loop)
    (linked : (∃ slot ∈ run.instances, slot ≠ .waiting) → run ∈ state.slots.multiInstances)
    (stored : ∀ other ∈ state.slots.multiInstances, other.occurrence = run.occurrence → other = run) :
    inv (Feature.MultiInstance.generate ctx loop items run priorities state) := by
  cases staged : ctx.program.stagesInstances run.element
  · obtain ⟨queued, instances, count, tail⟩ := beginInstances_spec (ctx := ctx) (loop := loop)
      (items := items) ops coherent entering staged
    obtain ⟨running, ran, begun⟩ := tail
    rw [Laws.MultiInstance.generate_begins ctx loop items run priorities state staged, ran]
    exact opened_keeps ops begun.toOpened (fun moved => ⟨linked moved, looping⟩) stored
  · obtain ⟨queued, instances, count, tail⟩ :=
      Laws.MultiInstance.stageInstances_spec (items := items) (priorities := priorities) ops coherent entering staged
    obtain ⟨running, ran, opened⟩ := tail
    rw [ran]
    exact opened_keeps ops opened (fun moved => ⟨linked moved, looping⟩) stored

/-- Writing the body's counters keeps what the body keeps while it enters. -/
theorem written_entering (ops : MultiInstanceOps program inv settled)
    {run : MultiInstanceRun} {state : State} (entering : Entering inv settled run state run.instances [])
    (scope : ScopeOccurrenceId) (writes : List (String × Value)) (writer : Writer) (offered : writer.offered = true) :
    Entering inv settled run (state.signal (.write scope writes writer)) run.instances [] := by
  obtain ⟨kept, carry⟩ := ops.write state scope writes writer entering.1 offered
  exact entering.frame kept (carry _ entering.2.1) (by rw [Laws.State.signal_eq])
    (by rw [Laws.State.signal_eq]; exact .refl _) (by rw [Laws.State.signal_eq])

/-- Recording the journal facts of what its instances are entered with keeps what the body keeps while it enters. -/
theorem recorded_entering (ops : MultiInstanceOps program inv settled)
    {run : MultiInstanceRun} {state : State} {instances : List Iteration} (entering : Entering inv settled run state instances [])
    (facts : List WriteFact) : Entering inv settled run (state.recordWrites facts) instances [] := by
  obtain ⟨kept, carry⟩ := ops.recordWrites state facts entering.1
  exact entering.frame kept (carry _ entering.2.1) (by rw [Laws.State.recordWrites_eq])
    (by rw [Laws.State.recordWrites_eq]; exact .refl _) (by rw [Laws.State.recordWrites_eq])

/-- A body whose instances are done completes its occurrence. -/
theorem finish_keeps (ops : MultiInstanceOps program inv settled)
    {ctx : Ctx} {loop : MultiInstance} {run : MultiInstanceRun} {state : State}
    (entering : Entering inv settled run state run.instances []) :
    inv (Feature.MultiInstance.finish ctx loop run state) := by
  obtain ⟨_, same, _⟩ := finish_spec ctx loop run state
  rw [same]
  exact ops.complete _ _ _ _ _ entering.1 entering.2.1 fun _ same => by cases same

/-- A body's completion takes no position. -/
theorem finish_issue (ctx : Ctx) (loop : MultiInstance) (run : MultiInstanceRun) (state : State) :
    (Feature.MultiInstance.finish ctx loop run state).nextOrder = state.nextOrder := by
  obtain ⟨_, same, _⟩ := finish_spec ctx loop run state
  rw [same, Laws.State.signal_eq]

/-- `Hooks.completeBody` keeps `inv`: an idle body completes its run's occurrence. -/
theorem completeBody_keeps (ops : MultiInstanceOps program inv settled)
    {ctx : Ctx} {header : Header} {envelope : Envelope} {loop : MultiInstance} {occurrence : Occurrence}
    {state after : State} (holds : inv state)
    (ran : Feature.MultiInstance.completeBody ctx header envelope loop occurrence state = .ok after) : inv after := by
  obtain ⟨run, found, rfl⟩ := Laws.MultiInstance.completeBody_spec ran
  obtain ⟨_, finished, -⟩ := Laws.MultiInstance.finish_spec ctx loop run state
  rw [finished]
  exact ops.complete _ _ _ _ _ holds (ops.bodies _ _ holds (Laws.MultiInstance.found_mem found)) fun _ same => by
    cases same

/-- Entering the body's scope occurrence of a begun occurrence's own element below its scope keeps `inv`: the element
is anchored where the occurrence stands. -/
theorem enterBody_enters (ops : MultiInstanceOps program inv settled) {occurrence : Occurrence} {state : State}
    (holds : inv state) (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true) {element : ElementId}
    (named : element = occurrence.element) (unowned : Laws.Flow.OwnsNone state occurrence.id) (locals : List (String × Value)) :
    inv (state.enterScope element occurrence.scope locals (some occurrence.id)).1 ∧
      ∀ id, settled state id → settled (state.enterScope element occurrence.scope locals (some occurrence.id)).1 id :=
  have ⟨entered, carry, _⟩ := ops.enter state element occurrence.scope locals (some occurrence.id) holds
    (ops.housed _ _ holds member) (.inl ⟨occurrence, member, rfl, begun, named.symm, rfl, unowned⟩)
    (named ▸ Laws.Flow.Anchored.occurrence member)
  ⟨entered, carry⟩

/-- `Hooks.enterBody` keeps `inv`, as `Laws.MultiInstance.enterBody_spec` says what it does. -/
theorem enterBody_keeps {ctx : Ctx} (ops : MultiInstanceOps ctx.program inv settled) {header : Header}
    {envelope : Envelope} {loop : MultiInstance} {occurrence : Occurrence} {state after : State}
    {result : Option ScopeOccurrenceId} (holds : inv state)
    (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true) (named : header.id = occurrence.element)
    (unowned : Laws.Flow.OwnsNone state occurrence.id)
    (ran : Feature.MultiInstance.enterBody ctx header envelope loop occurrence state = .ok (after, result)) :
    inv after := by
  rcases enterBody_spec ran with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact ops.hold _ _ holds member begun
  · exact (enterBody_enters ops holds member begun named unowned []).1

/-- What a body's behaviour begins its instances from when its count is positive: the run of `count` waiting slots in
the scope occurrence `Hooks.enterBody` entered, and the state with its counters bound there, which keeps what a body
keeps while it enters, and the bodies' slot records of the begun state. -/
structure BodyEntered (inv : State → Prop) (settled : State → OccurrenceId → Prop) (run : MultiInstanceRun)
    (count : Nat) (begunState start : State) : Prop where
  entering : Entering inv settled run start run.instances []
  coherent : Laws.State.Coherent run
  waiting : ∀ slot ∈ List.replicate count Iteration.waiting, slot = .waiting
  runs : start.slots.multiInstances = begunState.slots.multiInstances

/-- What a body's behaviour starts from (`BodyEntered`): the scope occurrence `Hooks.enterBody` entered from the begun
state `begunState`, on a state that keeps `inv`, holds the body, and has the scope occurrences of the state the entry
left and its bodies' slot records, with the counters `locals` bound there and the entry's journal facts recorded. -/
theorem behaveBody_entering {ctx : Ctx} (ops : MultiInstanceOps ctx.program inv settled) {header : Header}
    {envelope : Envelope} {loop : MultiInstance} {occurrence : Occurrence} {scope : ScopeOccurrenceId}
    {begunState entered state : State}
    (entry : Feature.MultiInstance.enterBody ctx header envelope loop occurrence begunState = .ok (entered, some scope))
    (holds : inv state) (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    (scopes : state.scopes = entered.scopes) (runs : state.slots.multiInstances = entered.slots.multiInstances)
    (locals : List (String × Value)) (strings : Bool) (count : Nat) (items : Array Value) (facts : List WriteFact)
    (counters : ctx.program.options.multiInstanceCounters = .none → locals = []) :
    BodyEntered inv settled
      { scope, element := header.id, occurrence := occurrence.id, members := items, strings,
        iterations := Iteration.slotsOf (List.replicate count .waiting) } count begunState
      ((state.bindLocals scope locals).recordWrites facts) := by
  rcases enterBody_spec entry with ⟨_, none_⟩ | ⟨rfl, same⟩
  · cases none_
  cases same
  have waiting : ∀ slot ∈ List.replicate count Iteration.waiting, slot = .waiting := fun _ inside =>
    List.eq_of_mem_replicate inside
  have idle : ∀ (current : State) (run : MultiInstanceRun),
      Laws.State.Placed current { run with iterations := Iteration.slotsOf (List.replicate count .waiting) } :=
    fun _ _ scope active => by
      simp only [Laws.State.instances_mk_slotsOf] at active
      cases waiting _ active
  have parented : some occurrence.scope = some occurrence.id.scope := by rw [ops.keys _ _ holds member]
  have same := Laws.State.bindLocals_same state (begunState.enterScope header.id occurrence.scope [] (some occurrence.id)).2
    locals
  rw [Laws.State.enterScope_eq] at scopes runs
  have opened : ∃ entry ∈ (state.bindLocals (begunState.enterScope header.id occurrence.scope [] (some occurrence.id)).2 locals).scopes, entry.id = (begunState.enterScope header.id
      occurrence.scope [] (some occurrence.id)).2 ∧ entry.element = some header.id ∧ (entry.calledInstance = none ∧ entry.frame = false) ∧
      entry.parent = some occurrence.id.scope ∧ entry.occurrence = some occurrence.id := by
    rw [same.scopes, scopes, Laws.State.enterScope_eq]
    exact ⟨_, Laws.State.mem_scopeList_insert_self, rfl, rfl, ⟨rfl, rfl⟩, by
      simpa only [Laws.State.ScopeOccurrence.parent_eq, Laws.State.ScopeOccurrenceId.parent?_child] using parented, rfl⟩
  obtain ⟨found, inside, named, ⟨element, uncalled, parent, owned⟩⟩ := opened
  have present : (begunState.enterScope header.id occurrence.scope [] (some occurrence.id)).2 ∈
      Laws.State.scopeIds state := by
    rw [Laws.State.scopeIds, ← same.scopes]
    exact List.mem_map.mpr ⟨found, inside, named⟩
  obtain ⟨bound, carry⟩ := ops.bind state _ locals holds present counters
  have member' : occurrence ∈ (state.bindLocals (begunState.enterScope header.id occurrence.scope [] (some occurrence.id)).2 locals).occurrences := by rw [same.occurrences]; exact member
  refine ⟨?_, Laws.State.waiting_coherent waiting rfl rfl rfl rfl rfl rfl, waiting, ?_⟩
  · exact recorded_entering ops (Entering.view (⟨bound, carry _ (ops.begun _ _ holds member begun), List.mem_map.mpr ⟨found, inside, named⟩,
      idle _ _, fun _ absent => (by cases absent), .inr ⟨found, inside, named, element, uncalled, parent, owned⟩⟩ :
      Entering inv settled
        { scope := (begunState.enterScope header.id occurrence.scope [] (some occurrence.id)).2,
          element := header.id, occurrence := occurrence.id, members := items, strings,
          iterations := Iteration.slotsOf (List.replicate count .waiting) }
        (state.bindLocals (begunState.enterScope header.id occurrence.scope [] (some occurrence.id)).2 locals)
        (List.replicate count .waiting) []) Laws.State.instances_mk_slotsOf) facts
  · rw [Laws.State.recordWrites_eq]
    exact (congrArg (·.multiInstances) same.slots).trans runs

/-- `Hooks.behaveBody` keeps `inv` on a state that keeps `inv`, holds the body, and has the scope occurrences of the
state the body's entry left and its bodies' slot records (R-69's opening of its boundaries keeps both), none of them
the body's: it completes an empty body, or generates the instances of the run it binds the counters of. -/
theorem behaveBody_keeps {ctx : Ctx} (ops : MultiInstanceOps ctx.program inv settled) {header : Header}
    {envelope : Envelope} {loop : MultiInstance} {occurrence : Occurrence} {scope : ScopeOccurrenceId}
    {begunState entered state after : State} (looping : LoopOf ctx.program header.id loop)
    (entry : Feature.MultiInstance.enterBody ctx header envelope loop occurrence begunState = .ok (entered, some scope))
    (holds : inv state) (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    (scopes : state.scopes = entered.scopes) (runs : state.slots.multiInstances = entered.slots.multiInstances)
    (unrun : ∀ run ∈ begunState.slots.multiInstances, run.occurrence ≠ occurrence.id)
    (ran : Feature.MultiInstance.behaveBody ctx header envelope loop occurrence scope state = .ok after) : inv after := by
  rcases behaveBody_spec ran with ⟨writes, rfl⟩ | ⟨locals, strings, rest⟩
  · exact ops.complete _ _ _ _ _ holds (ops.begun _ _ holds member begun) fun _ same => by cases same
  obtain ⟨count, items, ⟨-, counters⟩, ⟨facts, priorities, rfl⟩⟩ := rest
  have entered := behaveBody_entering ops entry holds member begun scopes runs locals strings count items facts counters
  exact generate_keeps ops entered.coherent entered.entering looping (fun ⟨slot, inside, moved⟩ =>
    absurd (entered.waiting slot (by simpa only [Laws.State.instances_mk_slotsOf] using inside)) moved)
    fun other member same => absurd same (unrun other (entered.runs ▸ member))

/-- An instance's completion leaves the position counter where it was. -/
theorem leftWith_position (state : State) (scope : ScopeOccurrenceId) (next : MultiInstanceRun) :
    (leftWith le state scope next).nextOrder = state.nextOrder := by
  rw [leftWith, setRun_eq]
  show (state.leaveScope le scope).nextOrder = state.nextOrder
  rw [(Laws.State.leaveScope_eq state scope).1]
  exact (Laws.State.clearInside_shrinks state scope []).2

/-- A signal takes no position. -/
theorem signal_position (state : State) (signal : Signal) : (state.signal signal).nextOrder = state.nextOrder := by
  rw [Laws.State.signal_eq]

/-- Recording an instance's slot in a scope occurrence that stands, and writing the body's counters or not (`counted`),
leaves a state where the recorded body keeps what it keeps while it enters, recorded, taking no position. -/
theorem counted_entering {ctx : Ctx} (ops : MultiInstanceOps ctx.program inv settled) {body : OccurrenceId}
    {scope : ScopeOccurrenceId} {state after counted : State} {run : MultiInstanceRun} {loop : MultiInstance}
    {index : Nat} {how : Laws.State.InstanceEnd} {results : List String} (holds : inv state)
    (stands : scope ∈ Laws.State.scopeIds state) (done : EndsInstance ctx body scope state after run loop index how)
    (left : Laws.MultiInstance.Counted le state scope (recorded run index how results) counted) :
    Entering inv settled (recorded run index how results) counted (recorded run index how results).instances [] ∧
      counted.nextOrder = state.nextOrder ∧ recorded run index how results ∈ counted.slots.multiInstances := by
  obtain ⟨kept, carried, standing, placed⟩ := ops.record le state run index scope how results holds
    (Laws.MultiInstance.found_mem done.found) (done.slot (ops.coherent _ _ holds (Laws.MultiInstance.found_mem done.found)))
    stands done.fits
  have base : Entering inv settled (recorded run index how results)
      (leftWith le state scope (recorded run index how results)) (recorded run index how results).instances [] :=
    ⟨kept, carried, standing, placed.of_instances Laws.State.instances_mk_slotsOf rfl, fun _ none => (by cases none),
      .inl (setRun_mem _ _)⟩
  rcases left with ⟨facts, rfl | ⟨target, written, rule, offered, rfl⟩⟩
  · refine ⟨recorded_entering ops base facts, ?_, ?_⟩ <;> rw [Laws.State.recordWrites_eq]
    · exact leftWith_position _ _ _
    · exact setRun_mem _ _
  · refine ⟨recorded_entering ops (written_entering ops base _ _ _ offered) facts, ?_, ?_⟩ <;> rw [Laws.State.recordWrites_eq]
    · exact (signal_position _ _).trans (leftWith_position _ _ _)
    · rw [Laws.State.signal_eq]
      exact setRun_mem _ _

/-- What `counted_entering` leaves, for the state an ended instance was recorded in. -/
theorem endsInstance_entering {ctx : Ctx} (ops : MultiInstanceOps ctx.program inv settled) {body : OccurrenceId}
    {scope : ScopeOccurrenceId} {state after : State} {run : MultiInstanceRun} {loop : MultiInstance} {index : Nat}
    {how : Laws.State.InstanceEnd} (holds : inv state) (stands : scope ∈ Laws.State.scopeIds state)
    (done : EndsInstance ctx body scope state after run loop index how) :
    ∃ results counted, Entering inv settled (recorded run index how results) counted
        (recorded run index how results).instances [] ∧ counted.nextOrder = state.nextOrder ∧
      recorded run index how results ∈ counted.slots.multiInstances ∧
      (after = Feature.MultiInstance.finish ctx loop (recorded run index how results) counted ∨
        ∃ items priorities, after = Feature.MultiInstance.generate ctx loop items (recorded run index how results)
          priorities counted) := by
  obtain ⟨results, counted, left, ended⟩ := done.ends
  obtain ⟨entering, issue, present⟩ := counted_entering ops holds stands done left
  exact ⟨results, counted, entering, issue, present, ended⟩

/-! ## An instance's `asyncAfter` job stood (R-04) -/

/-- Standing an instance's `asyncAfter` job queues nothing. -/
theorem stand_signals (run : MultiInstanceRun) (index : Nat) (scope : ScopeOccurrenceId) (writes : List (String × Value))
    (priority : Option Int) (state : State) :
    Laws.State.allSignals (Feature.MultiInstance.stand run index scope writes priority state) = Laws.State.allSignals state := by
  rw [Laws.MultiInstance.stand_eq, (Laws.State.openInstanceAfterJob_moves _ _ _ _ _ _).2.1, setRun_eq]
  rfl

/-- Standing an instance's `asyncAfter` job adds only its anchor, continuing into the body, and queues nothing; it keeps
the scope occurrences and the slots but the body's record. -/
theorem stand_moves (run : MultiInstanceRun) (index : Nat) (scope : ScopeOccurrenceId) (writes : List (String × Value))
    (priority : Option Int) (state : State) :
    (∀ o ∈ (Feature.MultiInstance.stand run index scope writes priority state).occurrences,
        o ∈ state.occurrences ∨ o.continuation = .multiInstance run.occurrence) ∧
      (∀ o ∈ state.occurrences, o ∈ (Feature.MultiInstance.stand run index scope writes priority state).occurrences) ∧
      Laws.State.allQueuedTokens (Feature.MultiInstance.stand run index scope writes priority state) =
        Laws.State.allQueuedTokens state ∧
      (Feature.MultiInstance.stand run index scope writes priority state).scopes = state.scopes ∧
      (Feature.MultiInstance.stand run index scope writes priority state).slots =
        (Feature.MultiInstance.setRun state { run with awaiting := run.awaiting.insert index writes }).slots := by
  rw [Laws.MultiInstance.stand_eq]
  have moves := Laws.State.openInstanceAfterJob_moves
    (Feature.MultiInstance.setRun state { run with awaiting := run.awaiting.insert index writes })
    state.logicalTimeMs priority run.element scope run.occurrence
  have frame := Laws.State.openInstanceAfterJob_frame
    (Feature.MultiInstance.setRun state { run with awaiting := run.awaiting.insert index writes })
    state.logicalTimeMs priority run.element scope run.occurrence
  rw [setRun_eq] at moves frame ⊢
  exact ⟨moves.1, fun _ present => Laws.State.openInstanceAfterJob_mem_of _ _ _ _ _ _ present, moves.2.2, frame.1, frame.2.1⟩

/-- The record whose slot keeps an instance's writes lists the run's instances. -/
theorem awaiting_instances (run : MultiInstanceRun) (index : Nat) (writes : List (String × Value)) :
    ({ run with awaiting := run.awaiting.insert index writes } : MultiInstanceRun).instances = run.instances :=
  Laws.State.instances_congr rfl

/-- Keeping the writes of a running instance keeps a record coherent. -/
theorem awaiting_coherent {run : MultiInstanceRun} (coherent : Laws.State.Coherent run) {index : Nat}
    {scope : ScopeOccurrenceId} (running : run.iterations[index]? = some (.active scope))
    (writes : List (String × Value)) :
    Laws.State.Coherent { run with awaiting := run.awaiting.insert index writes } :=
  ⟨coherent.dense, coherent.waiting, coherent.running, coherent.compact,
    by rw [awaiting_instances]; exact coherent.counted, by rw [awaiting_instances]; exact coherent.ended,
    by rw [awaiting_instances]; exact coherent.begun, coherent.under,
    fun i kept => by
      rcases Std.ExtTreeMap.mem_insert.mp kept with same | kept
      · exact ⟨scope, Std.LawfulEqCmp.eq_of_compare same ▸ running⟩
      · exact coherent.awaits i kept⟩

/-- Standing an instance's `asyncAfter` job keeps the bodies' records but the one whose slot keeps the writes. -/
theorem stand_runs {run other : MultiInstanceRun} {index : Nat} {scope : ScopeOccurrenceId}
    {writes : List (String × Value)} {priority : Option Int} {state : State}
    (member : other ∈ (Feature.MultiInstance.stand run index scope writes priority state).slots.multiInstances) :
    (other ∈ state.slots.multiInstances ∧ other.occurrence ≠ run.occurrence) ∨
      other = { run with awaiting := run.awaiting.insert index writes } := by
  rw [Laws.MultiInstance.stand_eq, (Laws.State.openInstanceAfterJob_frame _ _ _ _ _ _).2.1] at member
  exact mem_setRun member

/-- Standing an instance's `asyncAfter` job leaves the instance awaiting it. -/
theorem stand_awaits (run : MultiInstanceRun) (index : Nat) (scope : ScopeOccurrenceId) (writes : List (String × Value))
    (priority : Option Int) (state : State) : Awaits (Feature.MultiInstance.stand run index scope writes priority state) run.occurrence index := by
  refine ⟨{ run with awaiting := run.awaiting.insert index writes }, ?_, rfl, ?_⟩
  · rw [Laws.MultiInstance.stand_eq, (Laws.State.openInstanceAfterJob_frame _ _ _ _ _ _).2.1]
    exact setRun_mem _ _
  · simp only [Std.ExtTreeMap.getElem?_insert_self, Option.isSome_some]

/-- The element of a body is anchored at an instance's scope occurrence, entered for it below the body's (`Placed`),
once the body's record keeps the instance's writes: what `MultiInstanceOps.standAfter` reserves the anchor under. -/
theorem stand_anchored {program : Program} {state : State} {run : MultiInstanceRun} {index : Nat}
    {scope : ScopeOccurrenceId} {writes : List (String × Value)} (placed : Laws.State.Placed state run)
    (slot : run.instances[index]? = some (.active scope)) (stands : scope ∈ Laws.State.scopeIds state) :
    Laws.Flow.Anchored inv program
      (Feature.MultiInstance.setRun state { run with awaiting := run.awaiting.insert index writes }) run.element scope := by
  obtain ⟨entry, inside, named⟩ := List.mem_map.mp stands
  have entered := (placed scope (List.mem_of_getElem? slot)).2 entry inside named
  rw [Laws.MultiInstance.setRun_eq]
  exact ⟨run.element, .inl rfl, .inl (.inr (.inl ⟨entry, inside, entered.2.1, .inr ⟨named, entered.2.2.1, entered.2.2.2.2⟩⟩))⟩

/-- An instance's completion, its counters written or not, holds the record it sets under the body's key. -/
theorem counted_stored {state counted : State} {scope : ScopeOccurrenceId} {next : MultiInstanceRun}
    (left : Laws.MultiInstance.Counted le state scope next counted) :
    ∀ other ∈ counted.slots.multiInstances, other.occurrence = next.occurrence → other = next := fun other member same => by
  have kept : other ∈ (leftWith le state scope next).slots.multiInstances := by
    rcases left with ⟨_, rfl | ⟨_, _, _, -, rfl⟩⟩ <;> rw [Laws.State.recordWrites_eq] at member
    · exact member
    · rwa [Laws.State.signal_eq] at member
  rcases mem_setRun (state := state.leaveScope le scope) kept with ⟨_, apart⟩ | named
  · exact absurd same apart
  · exact named

/-- `Hooks.instanceCompleted` and `Hooks.instanceEnded` keep `inv` for an instance in a scope occurrence that stands:
they record its slot, leaving its scope occurrence, then complete the body or begin the next instances, or stand the
instance's `asyncAfter` job (R-04). -/
theorem instanceLeft_keeps {ctx : Ctx} (ops : MultiInstanceOps ctx.program inv settled) {body : OccurrenceId}
    {scope : ScopeOccurrenceId} {state after : State} (holds : inv state) (stands : scope ∈ Laws.State.scopeIds state)
    (left : InstanceLeft ctx body scope state after) : inv after := by
  rcases left with ⟨run, loop, index, found⟩ | ⟨run, loop, index, stood⟩
  rotate_left
  · obtain ⟨kept, priority, rfl⟩ := stood.stood
    have member := Laws.MultiInstance.found_mem stood.found
    have slot := (ops.coherent _ _ holds member).slot_of stood.named
    exact (ops.standAfter state run index scope kept priority holds member stood.named stands
      (stand_anchored (ops.placed _ _ holds member) slot stands)).2.1
  obtain ⟨how, done⟩ := found
  obtain ⟨_, _, left, ended⟩ := done.ends
  obtain ⟨entering, _, present⟩ := counted_entering ops holds stands done left
  rcases ended with rfl | ⟨items, priorities, rfl⟩
  · exact finish_keeps ops entering
  · exact generate_keeps ops
      (done.recorded_coherent (ops.coherent _ _ holds (Laws.MultiInstance.found_mem done.found)) _) entering
      done.looped (fun _ => present) (counted_stored left)

/-! ## Counters entered -/

/-- A state whose bodies hold only instances issued by an earlier state enters no instance anew since it. -/
theorem nothingCounted {state after : State}
    (issued : ∀ other ∈ after.slots.multiInstances, ∀ scope, Iteration.active scope ∈ other.instances →
      Laws.State.ScopeIssued state scope) : SlotsCounted state after :=
  fun run member _ scope slot fresh => absurd (issued run member scope (List.mem_of_getElem? slot)) fresh

/-- An instance's completion, its counters written or not, keeps only the bodies it had and the one it records. -/
theorem counted_bodies {state counted : State} {scope : ScopeOccurrenceId} {next other : MultiInstanceRun}
    (left : Laws.MultiInstance.Counted le state scope next counted) (member : other ∈ counted.slots.multiInstances) :
    other ∈ state.slots.multiInstances ∨ other = next := by
  have kept : other ∈ (leftWith le state scope next).slots.multiInstances := by
    rcases left with ⟨_, rfl | ⟨_, _, _, -, rfl⟩⟩ <;> rw [Laws.State.recordWrites_eq] at member
    · exact member
    · rwa [Laws.State.signal_eq] at member
  rcases mem_setRun (state := state.leaveScope le scope) kept with ⟨held, _⟩ | same
  · rw [(Laws.State.leaveScope_slots state scope).2.1] at held
    obtain ⟨_, made⟩ := Laws.State.clearInside_eq (le := le) state scope []
    rw [made, Laws.State.multiInstances_mk, Laws.State.mem_multiInstanceList] at held
    exact .inl (Laws.State.mem_multiInstanceList.mpr (Laws.State.clearRuns_sub _ held))
  · exact .inr same

/-- Setting the body's slot record in a state that keeps the feature slots, each opened slot entered anew holding its
counter (`Laws.MultiInstance.Opened.counted`), enters each instance anew holding its counter, under `cibLocals` and an
item local not named `loopCounter`, when every slot active before was issued before `before`. -/
theorem begun_counted {ctx : Ctx} {loop : MultiInstance}
    {state queued : State} {run : MultiInstanceRun} {instances : List Iteration} {count : Nat}
    {running : ActiveIndex} (slots : queued.slots = state.slots)
    (counted : ∀ index scope, instances[index]? = some (.active scope) → run.instances[index]? = some (.active scope) ∨
      ¬ Laws.State.ScopeIssued state scope ∧ Laws.MultiInstance.CounterIn ctx loop queued index scope) (before : State)
    (others : ∀ other ∈ state.slots.multiInstances, ∀ scope, Iteration.active scope ∈ other.instances →
      Laws.State.ScopeIssued before scope)
    (old : ∀ scope, Iteration.active scope ∈ run.instances → Laws.State.ScopeIssued before scope)
    (cib : ctx.program.options.multiInstanceCounters = .cibLocals)
    (apart : Feature.MultiInstance.itemName ctx loop ≠ some "loopCounter") :
    SlotsCounted before (Feature.MultiInstance.setRun queued (Laws.MultiInstance.begunRun run instances count running)) := by
  intro other member index scope slot fresh
  rcases mem_setRun member with ⟨held, _⟩ | rfl
  · rw [slots] at held
    exact absurd (others other held scope (List.mem_of_getElem? slot)) fresh
  · rw [Laws.MultiInstance.begunRun_instances] at slot
    rcases counted index scope slot with earlier | ⟨_, counter⟩
    · exact absurd (old scope (List.mem_of_getElem? earlier)) fresh
    · obtain ⟨entries, present, entry⟩ := counter cib apart
      exact ⟨entries, by rw [setRun_eq]; exact present, entry⟩

/-- Generating a body's instances, beginning or staging them, enters each anew holding its counter, as `begun_counted`
says. -/
theorem generate_counted {ctx : Ctx} (ops : MultiInstanceOps ctx.program inv settled) {loop : MultiInstance}
    {items : Array Value} {run : MultiInstanceRun} {priorities : List (Option Int)} {state before : State} (coherent : Laws.State.Coherent run)
    (entering : Entering inv settled run state run.instances [])
    (others : ∀ other ∈ state.slots.multiInstances, ∀ scope, Iteration.active scope ∈ other.instances →
      Laws.State.ScopeIssued before scope)
    (old : ∀ scope, Iteration.active scope ∈ run.instances → Laws.State.ScopeIssued before scope)
    (cib : ctx.program.options.multiInstanceCounters = .cibLocals)
    (apart : Feature.MultiInstance.itemName ctx loop ≠ some "loopCounter") :
    SlotsCounted before (Feature.MultiInstance.generate ctx loop items run priorities state) := by
  cases staged : ctx.program.stagesInstances run.element
  · obtain ⟨queued, instances, count, tail⟩ := Laws.MultiInstance.beginInstances_shape (ctx := ctx) (loop := loop)
      (items := items) ops coherent entering
    obtain ⟨running, ran, shaped⟩ := tail
    rw [Laws.MultiInstance.generate_begins ctx loop items run priorities state staged, ran]
    exact begun_counted shaped.slots shaped.counted before others old cib apart
  · obtain ⟨queued, instances, count, tail⟩ :=
      Laws.MultiInstance.stageInstances_shape (items := items) (priorities := priorities) ops coherent entering staged
    obtain ⟨running, ran, shaped⟩ := tail
    rw [ran]
    exact begun_counted shaped.slots shaped.counted before others old cib apart

/-- Under `cibLocals` and an item local not named `loopCounter`, `Hooks.behaveBody` enters each instance of the run
it begins holding its counter, on a state that keeps `inv`, holds the body, and has the scope occurrences of the state
`Hooks.enterBody` left and its bodies' slot records; an empty body enters none. -/
theorem behaveBody_counted {ctx : Ctx} (ops : MultiInstanceOps ctx.program inv settled) {header : Header}
    {envelope : Envelope} {loop : MultiInstance} {occurrence : Occurrence} {scope : ScopeOccurrenceId}
    {begunState entered state after : State}
    (entry : Feature.MultiInstance.enterBody ctx header envelope loop occurrence begunState = .ok (entered, some scope))
    (holds : inv state) (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    (scopes : state.scopes = entered.scopes) (runs : state.slots.multiInstances = entered.slots.multiInstances)
    (cib : ctx.program.options.multiInstanceCounters = .cibLocals)
    (apart : Feature.MultiInstance.itemName ctx loop ≠ some "loopCounter")
    (ran : Feature.MultiInstance.behaveBody ctx header envelope loop occurrence scope state = .ok after) :
    SlotsCounted state after := by
  rcases behaveBody_spec ran with ⟨writes, rfl⟩ | ⟨locals, strings, rest⟩
  · intro run held index scope active fresh
    rw [Laws.State.signal_eq] at held
    exact absurd (ops.placed state run holds held scope (List.mem_of_getElem? active)).1 fresh
  obtain ⟨count, items, ⟨-, counters⟩, ⟨facts, priorities, rfl⟩⟩ := rest
  have entered := behaveBody_entering ops entry holds member begun scopes runs locals strings count items facts counters
  exact generate_counted ops entered.coherent entered.entering
    (fun other held running active => by
      rw [Laws.State.recordWrites_eq] at held
      change other ∈ (state.bindLocals scope locals).slots.multiInstances at held
      rw [congrArg (·.multiInstances) (Laws.State.bindLocals_same state scope locals).slots] at held
      exact (ops.placed state other holds held running active).1)
    (fun scope active => by
      simp only [Laws.State.instances_mk_slotsOf] at active
      cases entered.waiting _ active) cib apart

/-- Under `cibLocals` and loops whose item locals are not named `loopCounter`, `Hooks.instanceCompleted` and
`Hooks.instanceEnded` enter each next instance holding its counter. -/
theorem instanceLeft_counted {ctx : Ctx} (ops : MultiInstanceOps ctx.program inv settled) {body : OccurrenceId}
    {scope : ScopeOccurrenceId} {state after : State} (holds : inv state) (stands : scope ∈ Laws.State.scopeIds state)
    (cib : ctx.program.options.multiInstanceCounters = .cibLocals)
    (apart : ∀ element loop, Laws.MultiInstance.LoopOf ctx.program element loop →
      Feature.MultiInstance.itemName ctx loop ≠ some "loopCounter")
    (left : InstanceLeft ctx body scope state after) : SlotsCounted state after := by
  rcases left with ⟨run, loop, index, found⟩ | ⟨run, loop, index, stood⟩
  rotate_left
  · obtain ⟨kept, priority, rfl⟩ := stood.stood
    refine nothingCounted fun other member scope active => ?_
    rcases stand_runs member with ⟨old, _⟩ | rfl
    · exact (ops.placed state other holds old scope active).1
    · rw [Laws.State.instances_congr (run := { run with awaiting := run.awaiting.insert index kept }) (other := run) rfl]
        at active
      exact (ops.placed state run holds (Laws.MultiInstance.found_mem stood.found) scope active).1
  obtain ⟨how, done⟩ := found
  obtain ⟨results, counted, left, ended⟩ := done.ends
  obtain ⟨entering, -⟩ := counted_entering ops holds stands done left
  have coherent := ops.coherent _ _ holds (Laws.MultiInstance.found_mem done.found)
  have recordedIssued : ∀ scope, Iteration.active scope ∈ (recorded run index how results).instances →
      Laws.State.ScopeIssued state scope := fun scope active => by
    rw [done.recorded_instances coherent results] at active
    exact (ops.placed state run holds (Laws.MultiInstance.found_mem done.found) scope
      ((List.mem_or_eq_of_mem_set active).resolve_right fun eq => how.slot_ne_active _ eq.symm)).1
  have earlier : ∀ other ∈ counted.slots.multiInstances, ∀ scope, Iteration.active scope ∈ other.instances →
      Laws.State.ScopeIssued state scope := fun other member scope active => by
    rcases counted_bodies left member with old | rfl
    · exact (ops.placed state other holds old scope active).1
    · exact recordedIssued scope active
  rcases ended with rfl | ⟨items, priorities, rfl⟩
  · refine nothingCounted fun other member scope active => earlier other ?_ scope active
    obtain ⟨_, same, _⟩ := Laws.MultiInstance.finish_spec ctx loop (recorded run index how results) counted
    rwa [same, Laws.State.signal_eq] at member
  · exact generate_counted ops (done.recorded_coherent coherent _) entering earlier
      recordedIssued cib (apart _ _ done.looped)

/-! ## Completions queued -/

/-- Recording an instance's slot queues nothing. -/
theorem leftWith_signals (state : State) (scope : ScopeOccurrenceId) (next : MultiInstanceRun) :
    Laws.State.allSignals (leftWith le state scope next) = Laws.State.allSignals state := by
  rw [leftWith, setRun_eq]
  exact Laws.State.allSignals_leaveScope state scope

/-- A body's slot record whose filled slots fit its loop still does once one slot ended, filled with an output that fits
or terminated. -/
theorem recorded_fits {program : Program} {run : MultiInstanceRun} {loop : MultiInstance} {index : Nat}
    {how : Laws.State.InstanceEnd} {results : List String} (fits : Laws.MultiInstance.OutputsFit run loop)
    (fresh : Laws.MultiInstance.OutputFits program run how) (looped : LoopOf program run.element loop)
    (view : (recorded run index how results).instances = run.instances.set index how.slot) :
    Laws.MultiInstance.OutputsFit (recorded run index how results) loop := by
  intro filled member
  rw [view] at member
  rcases List.mem_or_eq_of_mem_set member with old | new
  · exact fits filled old
  · cases how with
    | terminated => cases new
    | completed output =>
      obtain rfl := Iteration.completed.inj new
      exact ⟨(fresh _ rfl).1 loop looped, (fresh _ rfl).2⟩

/-- What an instance's completion queues before it completes or continues its body: writes of its body's counters,
over the slot record `leftWith` sets (`Laws.MultiInstance.Counted`). -/
theorem counted_signals {state counted : State} {scope : ScopeOccurrenceId} {next : MultiInstanceRun}
    (left : Laws.MultiInstance.Counted le state scope next counted) :
    ∃ counts : List Signal, Laws.State.allSignals counted = Laws.State.allSignals state ++ counts ∧
      (∀ signal ∈ counts, ∃ target counts rule, signal = .write target counts rule) ∧
      counted.slots = (leftWith le state scope next).slots := by
  obtain ⟨facts, left⟩ := left
  have queues : ∀ s : State, Laws.State.allSignals (s.recordWrites facts) = Laws.State.allSignals s ∧
      (s.recordWrites facts).slots = s.slots := fun s => by rw [Laws.State.recordWrites_eq]; exact ⟨rfl, rfl⟩
  rcases left with rfl | ⟨target, counts, rule, -, rfl⟩ <;> rw [(queues _).1, (queues _).2]
  · exact ⟨[], by rw [leftWith_signals, List.append_nil], fun _ none => (by cases none), rfl⟩
  · exact ⟨[.write target counts rule], by rw [Laws.State.signal_eq, Laws.State.allSignals_append, leftWith_signals],
      fun _ inside => ⟨target, counts, rule, List.mem_singleton.mp inside⟩, by rw [Laws.State.signal_eq]⟩

/-- What a committed `Hooks.instanceCompleted` or `Hooks.instanceEnded` newly queues: writes of its body's counters, begins of its next
instances, or its body's completion, which writes what `Laws.MultiInstance.WritesCollection` allows of the slot record
it recorded, the one record of the body the after-state holds; nothing when it stood the instance's `asyncAfter` job
(R-04). -/
theorem instanceLeft_queues {ctx : Ctx} {body : OccurrenceId} {scope : ScopeOccurrenceId} {state after : State}
    (left : InstanceLeft ctx body scope state after) :
    (∃ run loop index how, EndsInstance ctx body scope state after run loop index how ∧
      ∃ results new, Laws.State.allSignals after = Laws.State.allSignals state ++ new ∧ ∀ signal ∈ new,
        (∃ target counts rule, signal = .write target counts rule) ∨ (∃ request, signal = .begin request) ∨
        ∃ written, signal = .complete body .outgoing (.values written) .outward ∧
          Laws.MultiInstance.WritesCollection ctx.program loop (recorded run index how results) written ∧
          ∀ other ∈ after.slots.multiInstances, other.occurrence = body → other = recorded run index how results) ∨
      Laws.State.allSignals after = Laws.State.allSignals state := by
  rcases left with ⟨run, loop, index, found⟩ | ⟨run, loop, index, stood⟩
  rotate_left
  · obtain ⟨kept, priority, rfl⟩ := stood.stood
    exact .inr (stand_signals _ _ _ _ _ _)
  obtain ⟨how, done⟩ := found
  refine .inl ⟨run, loop, index, how, done, ?_⟩
  obtain ⟨results, counted, left, ended⟩ := done.ends
  obtain rfl := Laws.MultiInstance.found_occurrence done.found
  obtain ⟨counts, queued, counters, slots⟩ := counted_signals left
  refine ⟨results, ?_⟩
  rcases ended with rfl | ⟨items, priorities, rfl⟩
  · obtain ⟨written, same, collects⟩ := finish_spec ctx loop (recorded run index how results) counted
    refine ⟨counts ++ [.complete run.occurrence .outgoing (.values written) .outward], ?_, fun signal inside => ?_⟩
    · rw [same, Laws.State.signal_eq, Laws.State.allSignals_append, queued, List.append_assoc]
      rfl
    · rcases List.mem_append.mp inside with old | new
      · exact .inl (counters signal old)
      · refine .inr (.inr ⟨written, List.mem_singleton.mp new, collects, fun other member named => ?_⟩)
        rw [same, Laws.State.signal_eq] at member
        change other ∈ counted.slots.multiInstances at member
        rw [slots, leftWith] at member
        rcases mem_setRun member with ⟨_, differs⟩ | same
        · exact absurd named differs
        · exact same
  · obtain ⟨begins, same, kept, _⟩ := Laws.MultiInstance.generate_signals ctx loop items
      (recorded run index how results) priorities counted
    refine ⟨counts ++ begins.map .begin, ?_, fun signal inside => ?_⟩
    · rw [← List.append_assoc, ← queued]
      simp only [Laws.State.allSignals, same, kept, List.append_assoc]
    rcases List.mem_append.mp inside with old | new
    · exact .inl (counters signal old)
    · obtain ⟨request, _, rfl⟩ := List.mem_map.mp new
      exact .inr (.inl ⟨request, rfl⟩)

/-- Under `MultiInstanceOutputs.aggregates` a committed instance completion that fills the last unfilled slot of its
body, whose loop names an output collection, queues the body's completion writing that collection, or stands the
instance's `asyncAfter` job (R-04), given one record per body occurrence and an instance's scope occurrence in one
slot. -/
theorem instanceCompleted_collects {ctx : Ctx} {body : OccurrenceId} {occurrence : Occurrence} {writes : List (String × Value)}
    {state after : State} {run : MultiInstanceRun} {loop : MultiInstance} {index : Nat} {name : String}
    (keyed : Laws.MultiInstance.RunsKeyed state) (owned : Laws.MultiInstance.Owned state run)
    (coherent : Laws.State.Coherent run)
    (ran : Feature.MultiInstance.instanceCompleted ctx body occurrence writes .counted state = .ok after)
    (member : run ∈ state.slots.multiInstances) (owns : run.occurrence = body) (looped : LoopOf ctx.program run.element loop)
    (slot : run.instances[index]? = some (.active occurrence.scope))
    (others : ∀ other filled, run.instances[other]? = some filled → other ≠ index → ∃ output, filled = .completed output)
    (aggregates : ctx.program.options.multiInstanceOutputs = .aggregates) (named : loop.outputCollection = some name) :
    (∃ new, Laws.State.Queues state after new ∧
      ∃ written value, Signal.complete body .outgoing (.values written) .outward ∈ new ∧ (name, value) ∈ written) ∨
      Awaits after body index := by
  subst owns
  rcases instanceCompleted_spec ran with ⟨found, other, at_, rest⟩ | ⟨found, other, at_, stood⟩
  rotate_left
  · obtain rfl := Laws.MultiInstance.runOf?_keyed keyed stood.found member rfl
    obtain rfl := owned.ownScopes at_ index occurrence.scope (coherent.slot_of stood.named) slot
    obtain ⟨kept, priority, rfl⟩ := stood.stood
    exact .inr (stand_awaits _ _ _ _ _ _)
  obtain ⟨output, done⟩ := rest
  refine .inl ?_
  obtain rfl := Laws.MultiInstance.runOf?_keyed keyed done.found member rfl
  obtain rfl : other = loop := Option.some.inj ((done.looped : _ = some other).symm.trans looped)
  obtain rfl := owned.ownScopes at_ index occurrence.scope (done.slot coherent) slot
  have filled : ∀ slot ∈ found.instances.set at_ (.completed output), ∃ output, slot = .completed output :=
    fun filled inside => by
      obtain ⟨position, at'⟩ := List.mem_iff_getElem?.mp inside
      by_cases same : position = at_
      · subst same
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp slot).1] at at'
        exact ⟨output, (Option.some.inj at').symm⟩
      · rw [List.getElem?_set_ne (Ne.symm same)] at at'
        exact others position filled at' same
  obtain ⟨results, counted, left, finished⟩ := done.exhausted coherent fun slot inside =>
    let ⟨output, eq⟩ := filled slot inside; ⟨.completed output, eq⟩
  obtain ⟨counts, queued, -, -⟩ := counted_signals left
  obtain ⟨written, value, same, present⟩ :=
    Laws.MultiInstance.finish_collects ctx (recorded found at_ (.completed output) results) counted aggregates named
      (by rw [done.recorded_instances coherent results]; exact filled)
  subst finished
  refine ⟨counts ++ [.complete found.occurrence .outgoing (.values written) .outward], ?_, written, value,
    List.mem_append_right _ (List.mem_singleton_self _), present⟩
  rw [Laws.State.Queues, same, Laws.State.signal_eq, Laws.State.allSignals_append, queued, List.append_assoc]
  rfl

/-! ## Counters read -/

/-- Under `cibLocals`, a committed instance completion found the counters it reads held: its scope occurrence's
`loopCounter` and its body's counts (`CountersHeld`), or read none and stood the instance's `asyncAfter` job (R-04),
given one record per body occurrence and an instance's scope occurrence in one slot. -/
theorem instanceCompleted_countersHeld {ctx : Ctx} {body : OccurrenceId} {occurrence : Occurrence}
    {writes : List (String × Value)} {state after : State} {run : MultiInstanceRun} {loop : MultiInstance} {index : Nat}
    (keyed : Laws.MultiInstance.RunsKeyed state) (owned : Laws.MultiInstance.Owned state run)
    (coherent : Laws.State.Coherent run) (cib : ctx.program.options.multiInstanceCounters = .cibLocals)
    (ran : Feature.MultiInstance.instanceCompleted ctx body occurrence writes .counted state = .ok after)
    (member : run ∈ state.slots.multiInstances) (owns : run.occurrence = body) (looped : LoopOf ctx.program run.element loop)
    (slot : run.instances[index]? = some (.active occurrence.scope)) :
    Laws.MultiInstance.CountersHeld (state.ownVariables occurrence.scope) (state.ownVariables run.scope) run loop index ∨
      Awaits after body index := by
  rcases instanceCompleted_spec ran with ⟨found, other, at_, rest⟩ | ⟨found, other, at_, stood⟩
  rotate_left
  · obtain rfl := Laws.MultiInstance.runOf?_keyed keyed stood.found member owns
    obtain rfl := owned.ownScopes at_ index occurrence.scope (coherent.slot_of stood.named) slot
    obtain ⟨kept, priority, rfl⟩ := stood.stood
    exact .inr (owns ▸ stand_awaits _ _ _ _ _ _)
  obtain ⟨_, done⟩ := rest
  refine .inl ?_
  obtain rfl := Laws.MultiInstance.runOf?_keyed keyed done.found member owns
  obtain rfl : other = loop := Option.some.inj ((done.looped : _ = some other).symm.trans looped)
  obtain rfl := owned.ownScopes at_ index occurrence.scope (done.slot coherent) slot
  obtain ⟨bodyHeld, instanceHeld⟩ := done.intact ⟨_, rfl⟩
  obtain ⟨instanceCounts, bodyCounts⟩ := Laws.MultiInstance.counts_eq other found at_ coherent
  rw [instanceCounts] at instanceHeld
  rw [bodyCounts] at bodyHeld
  have held := @Laws.MultiInstance.holdsCounts_lookup ctx
  exact ⟨held cib instanceHeld (by simp), held cib bodyHeld (by simp), held cib bodyHeld (by simp),
    held cib bodyHeld (by simp)⟩

end Kernel.Proofs.MultiInstance
