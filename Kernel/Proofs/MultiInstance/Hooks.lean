module

public import Kernel.Laws.MultiInstance
public import Kernel.Proofs.MultiInstance.Records

/-! # Proofs: what Multi-Instance's hooks keep and enter

What `Hooks.enterBody`, `Hooks.behaveBody` and `Hooks.instanceCompleted` keep, enter, queue and read, derived through the
operations record `Laws.MultiInstance.MultiInstanceOps` from what `Laws.MultiInstance` proves each does
(`enterBody_spec`, `instanceCompleted_spec`, `beginInstances_spec`, `finish_spec`): the invariant they keep,
each instance they enter anew holding its `loopCounter` (`SlotsCounted`), the signals an instance's completion queues
(`instanceCompleted_queues`), the output collection its completion of the last instance writes
(`instanceCompleted_collects`) and the counters it found held. Nothing here sees a feature body. Nothing executable imports
this module.
-/

@[expose] public section

namespace Kernel.Proofs.MultiInstance

variable {le : Issue → Issue → Bool}

open Kernel
open Kernel.Laws.MultiInstance (MultiInstanceOps Entering Begun SlotsCounted Completes recorded leftWith setRun_eq
  beginInstances_spec enterBody_spec behaveBody_eq instanceCompleted_spec finish_spec LoopOf)

variable {program : Program} {inv : State → Prop} {settled : State → OccurrenceId → Prop}

/-! ## The invariant -/

/-- Entering and queuing a body's instances below its scope occurrence keeps `inv`, given that a body some slot of
which no longer waits is held and opens by its element's loop. -/
theorem opened_keeps (ops : MultiInstanceOps program inv settled)
    {ctx : Ctx} {loop : MultiInstance} {run : MultiInstanceRun} {state queued : State} {instances : List Iteration}
    {count : Nat} {running : ActiveIndex} (begun : Laws.MultiInstance.Opened inv settled ctx loop state run queued instances count running)
    (linked : (∃ slot ∈ run.instances, slot ≠ .waiting) →
      run ∈ state.slots.multiInstances ∧ LoopOf program run.element loop) :
    inv (Feature.MultiInstance.setRun queued (Laws.MultiInstance.begunRun run instances count running)) := by
  refine (ops.runs queued run (Laws.MultiInstance.begunRun run instances count running) loop begun.entering.1
    begun.entering.2.1
    (begun.entering.2.2.2.1.of_instances (by rw [Laws.MultiInstance.begunRun_instances, Laws.State.instances_mk_slotsOf])
      rfl) begun.coherent begun.opens begun.entering.anchored
    (fun waiting => ⟨begun.slots ▸ (linked waiting).1, (linked waiting).2⟩) ?_).1
  rcases begun.entering.2.2.2.2.2 with held | ⟨entry, member, facts⟩
  · exact ops.linked _ run begun.entering.1 held
  · exact ⟨entry, member, facts.1, facts.2.2.2⟩

/-- Generating a body's instances below its scope occurrence, beginning or staging them, keeps `inv`, given that a body
some slot of which no longer waits is held, for the loop of the body's element. -/
theorem generate_keeps {ctx : Ctx} (ops : MultiInstanceOps ctx.program inv settled)
    {loop : MultiInstance} {items : Array Value} {run : MultiInstanceRun} {state : State}
    (coherent : Laws.State.Coherent run) (entering : Entering inv settled run state run.instances [])
    (looping : LoopOf ctx.program run.element loop)
    (linked : (∃ slot ∈ run.instances, slot ≠ .waiting) → run ∈ state.slots.multiInstances) :
    inv (Feature.MultiInstance.generate ctx loop items run state) := by
  cases staged : ctx.program.stagesInstances run.element
  · obtain ⟨queued, instances, count, tail⟩ := beginInstances_spec (ctx := ctx) (loop := loop)
      (items := items) ops coherent entering staged
    obtain ⟨running, ran, begun⟩ := tail
    rw [Laws.MultiInstance.generate_begins ctx loop items run state staged, ran]
    exact opened_keeps ops begun.toOpened fun moved => ⟨linked moved, looping⟩
  · obtain ⟨queued, instances, count, tail⟩ :=
      Laws.MultiInstance.stageInstances_spec (items := items) ops coherent entering staged
    obtain ⟨running, ran, opened⟩ := tail
    rw [ran]
    exact opened_keeps ops opened fun moved => ⟨linked moved, looping⟩

/-- Writing the body's counters keeps what the body keeps while it enters. -/
theorem written_entering (ops : MultiInstanceOps program inv settled)
    {run : MultiInstanceRun} {state : State} (entering : Entering inv settled run state run.instances [])
    (scope : ScopeOccurrenceId) (writes : List (String × Value)) (rule : WriteRule) :
    Entering inv settled run (state.signal (.write scope writes rule)) run.instances [] := by
  obtain ⟨kept, carry⟩ := ops.write state scope writes rule entering.1
  exact entering.frame kept (carry _ entering.2.1) (by rw [Laws.State.signal_eq])
    (by rw [Laws.State.signal_eq]; exact .refl _) (by rw [Laws.State.signal_eq])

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
    (named : element = occurrence.element) (locals : List (String × Value)) :
    inv (state.enterScope element occurrence.scope locals (some occurrence.id)).1 ∧
      ∀ id, settled state id → settled (state.enterScope element occurrence.scope locals (some occurrence.id)).1 id :=
  have ⟨entered, carry, _⟩ := ops.enter state element occurrence.scope locals (some occurrence.id) holds
    (ops.housed _ _ holds member) (fun _ same => ⟨occurrence, member, Option.some.inj same, begun, rfl⟩)
    (named ▸ Laws.Flow.Anchored.occurrence member)
  ⟨entered, carry⟩

/-- Entering the body's scope occurrence below a begun occurrence's own, which it owns, and arming its boundaries or not,
leaves a state where the body, every slot waiting, keeps what it keeps while it enters, with the feature slots of
`state` and a position counter that grew. -/
theorem enterBody_entering (ops : MultiInstanceOps program inv settled) {occurrence : Occurrence} {state : State}
    (holds : inv state) (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true) (element : ElementId)
    (enters : ∀ locals, inv (state.enterScope element occurrence.scope locals (some occurrence.id)).1 ∧
      ∀ id, settled state id → settled (state.enterScope element occurrence.scope locals (some occurrence.id)).1 id)
    (armed : ∀ current, inv current → occurrence ∈ current.occurrences →
      inv (current.signal (.arm occurrence.id element occurrence.scope)) ∧
        ∀ id, settled current id → settled (current.signal (.arm occurrence.id element occurrence.scope)) id)
    (locals : List (String × Value)) (unarmed : Bool) (members : Array Value) (strings : Bool) (instances : List Iteration)
    (waiting : ∀ slot ∈ instances, slot = .waiting) :
    Entering inv settled
      { scope := (state.enterScope element occurrence.scope locals (some occurrence.id)).2, element,
        occurrence := occurrence.id, members, strings, iterations := Iteration.slotsOf instances }
      (if unarmed then (state.enterScope element occurrence.scope locals (some occurrence.id)).1
        else (state.enterScope element occurrence.scope locals (some occurrence.id)).1.signal
          (.arm occurrence.id element occurrence.scope)) instances [] ∧
      (if unarmed then (state.enterScope element occurrence.scope locals (some occurrence.id)).1
        else (state.enterScope element occurrence.scope locals (some occurrence.id)).1.signal
          (.arm occurrence.id element occurrence.scope)).slots = state.slots ∧
      state.nextOrder ≤ (if unarmed then (state.enterScope element occurrence.scope locals (some occurrence.id)).1
        else (state.enterScope element occurrence.scope locals (some occurrence.id)).1.signal
          (.arm occurrence.id element occurrence.scope)).nextOrder := by
  obtain ⟨entered, carry⟩ := enters locals
  have carried := carry _ (ops.begun _ _ holds member begun)
  rw [Laws.State.enterScope_eq] at entered carried ⊢
  have none : ∀ (current : State) (run : MultiInstanceRun),
      Laws.State.Placed current { run with iterations := Iteration.slotsOf instances } := fun _ _ scope active => by
    simp only [Laws.State.instances_mk_slotsOf] at active
    cases waiting _ active
  have parented : some occurrence.scope = some occurrence.id.scope := by rw [ops.keys _ _ holds member]
  cases unarmed
  · have present : occurrence ∈ (_ : State).occurrences := member
    obtain ⟨armed, carryArm⟩ := armed _ entered present
    refine ⟨⟨armed, carryArm _ carried, ?_, none _ _, fun _ none => (by cases none), ?_⟩, ?_, ?_⟩ <;>
      rw [Laws.State.signal_eq]
    · exact List.mem_map_of_mem Laws.State.mem_scopeList_insert_self
    · exact .inr ⟨_, Laws.State.mem_scopeList_insert_self, rfl, rfl, rfl, by
      simpa only [Laws.State.ScopeOccurrence.parent_eq, Laws.State.ScopeOccurrenceId.parent?_child] using parented, rfl⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Nat.le_refl _
  · exact ⟨⟨entered, carried, List.mem_map_of_mem Laws.State.mem_scopeList_insert_self, none _ _,
      fun _ none => (by cases none), .inr ⟨_, Laws.State.mem_scopeList_insert_self, rfl, rfl, rfl, by
      simpa only [Laws.State.ScopeOccurrence.parent_eq, Laws.State.ScopeOccurrenceId.parent?_child] using parented, rfl⟩⟩, rfl,
      Nat.le_refl _⟩

/-- Entering the body's scope occurrence below a begun occurrence's own, which it owns, arming its boundaries or not, and
beginning the instances below it, every slot waiting, keeps `inv`. -/
theorem enterBody_keeps {ctx : Ctx} (ops : MultiInstanceOps ctx.program inv settled)
    {loop : MultiInstance} {items : Array Value} {occurrence : Occurrence} {state : State} (holds : inv state)
    (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true) (element : ElementId)
    (named : element = occurrence.element) (locals : List (String × Value)) (unarmed : Bool) (members : Array Value) (strings : Bool)
    (instances : List Iteration) (looping : LoopOf ctx.program element loop)
    (waiting : ∀ slot ∈ instances, slot = .waiting) :
    inv (Feature.MultiInstance.generate ctx loop items
      { scope := (state.enterScope element occurrence.scope locals (some occurrence.id)).2, element,
        occurrence := occurrence.id, members, strings, iterations := Iteration.slotsOf instances }
      (if unarmed then (state.enterScope element occurrence.scope locals (some occurrence.id)).1
        else (state.enterScope element occurrence.scope locals (some occurrence.id)).1.signal
          (.arm occurrence.id element occurrence.scope))) :=
  generate_keeps ops (Laws.State.waiting_coherent waiting rfl rfl rfl rfl) ((enterBody_entering ops holds member
    begun element (enterBody_enters ops holds member begun named)
    (fun current kept present => ops.arm current occurrence element kept present begun named) locals unarmed members strings instances
    waiting).1.view Laws.State.instances_mk_slotsOf) looping fun ⟨slot, inside, moved⟩ =>
      absurd (waiting slot (by simpa only [Laws.State.instances_mk_slotsOf] using inside)) moved

/-- `Hooks.enterBody` keeps `inv`, as `Laws.MultiInstance.enterBody_spec` says what it does. -/
theorem enterBody_keeps' {ctx : Ctx} (ops : MultiInstanceOps ctx.program inv settled) {header : Header}
    {envelope : Envelope} {loop : MultiInstance} {occurrence : Occurrence} {state after : State}
    {result : Option MultiInstanceRun} (holds : inv state)
    (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true) (named : header.id = occurrence.element)
    (ran : Feature.MultiInstance.enterBody ctx header envelope loop occurrence state = .ok (after, result)) :
    inv after := by
  rcases enterBody_spec ran with ⟨rfl, _⟩ | ⟨writes, rfl, _⟩ | ⟨locals, _, _, ⟨_, _, rfl, _⟩⟩
  · exact ops.hold _ _ holds member
  · exact ops.complete _ _ _ _ _ holds (ops.begun _ _ holds member begun) fun _ same => by cases same
  · exact (enterBody_enters ops holds member begun named locals).1

/-- What a body's behaviour starts from: the run `Hooks.enterBody` answered from the begun state `begunState`, of at
least one instance, every slot waiting, which keeps what it keeps while it enters on any state that keeps `inv`, holds
the body, and has the scope occurrences of the state the entry left and its bodies' slot records. -/
theorem behaveBody_entering {ctx : Ctx} (ops : MultiInstanceOps ctx.program inv settled) {header : Header}
    {envelope : Envelope} {loop : MultiInstance} {occurrence : Occurrence} {run : MultiInstanceRun}
    {begunState entered state : State}
    (entry : Feature.MultiInstance.enterBody ctx header envelope loop occurrence begunState = .ok (entered, some run))
    (holds : inv state) (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    (scopes : state.scopes = entered.scopes) (runs : state.slots.multiInstances = entered.slots.multiInstances) :
    ∃ locals strings count items, 0 < count ∧
      entered = (begunState.enterScope header.id occurrence.scope locals (some occurrence.id)).1 ∧
      run =
        { scope := (begunState.enterScope header.id occurrence.scope locals (some occurrence.id)).2,
          element := header.id, occurrence := occurrence.id, members := items, strings,
          iterations := Iteration.slotsOf (List.replicate count .waiting) } ∧
      Entering inv settled run state run.instances [] ∧ Laws.State.Coherent run ∧
      (∀ slot ∈ List.replicate count Iteration.waiting, slot = .waiting) ∧
      state.slots.multiInstances = begunState.slots.multiInstances := by
  rcases enterBody_spec entry with ⟨_, none_⟩ | ⟨_, _, none_⟩ | ⟨locals, strings, count, ⟨items, positive, rfl, same⟩⟩
  · cases none_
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
  rw [Laws.State.enterScope_eq] at scopes runs
  have opened : ∃ entry ∈ state.scopes, entry.id = (begunState.enterScope header.id occurrence.scope locals
      (some occurrence.id)).2 ∧ entry.element = some header.id ∧ entry.calledInstance = none ∧
      entry.parent = some occurrence.id.scope ∧ entry.occurrence = some occurrence.id := by
    rw [scopes, Laws.State.enterScope_eq]
    exact ⟨_, Laws.State.mem_scopeList_insert_self, rfl, rfl, rfl, by
      simpa only [Laws.State.ScopeOccurrence.parent_eq, Laws.State.ScopeOccurrenceId.parent?_child] using parented, rfl⟩
  obtain ⟨found, inside, named, ⟨element, uncalled, parent, owned⟩⟩ := opened
  have entering : Entering inv settled
      { scope := (begunState.enterScope header.id occurrence.scope locals (some occurrence.id)).2,
        element := header.id, occurrence := occurrence.id, members := items, strings,
        iterations := Iteration.slotsOf (List.replicate count .waiting) }
      state (List.replicate count .waiting) [] :=
    ⟨holds, ops.begun _ _ holds member begun, List.mem_map.mpr ⟨found, inside, named⟩, idle _ _,
      fun _ absent => (by cases absent), .inr ⟨found, inside, named, element, uncalled, parent, owned⟩⟩
  exact ⟨locals, strings, count, items, positive, rfl, rfl, entering.view Laws.State.instances_mk_slotsOf,
    Laws.State.waiting_coherent waiting rfl rfl rfl rfl, waiting, runs⟩

/-- `Hooks.behaveBody` keeps `inv` on a state that keeps `inv`, holds the body, and has the scope occurrences of the
state the body's entry left and its bodies' slot records (R-69's opening of its boundaries keeps both). -/
theorem behaveBody_keeps {ctx : Ctx} (ops : MultiInstanceOps ctx.program inv settled) {header : Header}
    {envelope : Envelope} {loop : MultiInstance} {occurrence : Occurrence} {run : MultiInstanceRun}
    {begunState entered state after : State} (looping : LoopOf ctx.program header.id loop)
    (entry : Feature.MultiInstance.enterBody ctx header envelope loop occurrence begunState = .ok (entered, some run))
    (holds : inv state) (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    (scopes : state.scopes = entered.scopes) (runs : state.slots.multiInstances = entered.slots.multiInstances)
    (ran : Feature.MultiInstance.behaveBody ctx header envelope loop run state = .ok after) : inv after := by
  rw [behaveBody_eq] at ran
  cases ran
  obtain ⟨_, _, _, ⟨_, _, _, ⟨rfl, entering, coherent, ⟨waiting, _⟩⟩⟩⟩ :=
    behaveBody_entering ops entry holds member begun scopes runs
  exact generate_keeps ops coherent entering looping fun ⟨slot, inside, moved⟩ =>
    absurd (waiting slot (by simpa only [Laws.State.instances_mk_slotsOf] using inside)) moved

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
    {index : Nat} {output : Option Value} {results : List String} (holds : inv state)
    (stands : scope ∈ Laws.State.scopeIds state) (done : Completes ctx body scope state after run loop index output)
    (left : Laws.MultiInstance.Counted le state scope (recorded run index output results) counted) :
    Entering inv settled (recorded run index output results) counted (recorded run index output results).instances [] ∧
      counted.nextOrder = state.nextOrder ∧ recorded run index output results ∈ counted.slots.multiInstances := by
  obtain ⟨kept, carried, standing, placed⟩ := ops.record le state run index scope output results holds
    (Laws.MultiInstance.found_mem done.found) (done.slot (ops.coherent _ _ holds (Laws.MultiInstance.found_mem done.found)))
    stands done.fits
  have base : Entering inv settled (recorded run index output results)
      (leftWith le state scope (recorded run index output results)) (recorded run index output results).instances [] :=
    ⟨kept, carried, standing, placed.of_instances Laws.State.instances_mk_slotsOf rfl, fun _ none => (by cases none),
      .inl (setRun_mem _ _)⟩
  refine ⟨?_, ?_, ?_⟩ <;> rcases left with rfl | ⟨target, written, rule, rfl⟩
  · exact base
  · exact written_entering ops base _ _ _
  · exact leftWith_position _ _ _
  · exact (signal_position _ _).trans (leftWith_position _ _ _)
  · exact setRun_mem _ _
  · rw [Laws.State.signal_eq]
    exact setRun_mem _ _

/-- What `counted_entering` leaves, for the state a committed `Hooks.instanceCompleted` recorded its instance in. -/
theorem instanceCompleted_entering {ctx : Ctx} (ops : MultiInstanceOps ctx.program inv settled) {body : OccurrenceId}
    {scope : ScopeOccurrenceId} {state after : State} {run : MultiInstanceRun} {loop : MultiInstance} {index : Nat}
    {output : Option Value} (holds : inv state) (stands : scope ∈ Laws.State.scopeIds state)
    (done : Completes ctx body scope state after run loop index output) :
    ∃ results counted, Entering inv settled (recorded run index output results) counted
        (recorded run index output results).instances [] ∧ counted.nextOrder = state.nextOrder ∧
      recorded run index output results ∈ counted.slots.multiInstances ∧
      (after = Feature.MultiInstance.finish ctx loop (recorded run index output results) counted ∨
        ∃ items, after = Feature.MultiInstance.generate ctx loop items (recorded run index output results)
          counted) := by
  obtain ⟨results, counted, left, ended⟩ := done.ends
  obtain ⟨entering, issue, present⟩ := counted_entering ops holds stands done left
  exact ⟨results, counted, entering, issue, present, ended⟩

/-- `Hooks.instanceCompleted` keeps `inv` for an instance in a scope occurrence that stands: it records its slot,
leaving its scope occurrence, then completes the body or begins the next instances. -/
theorem instanceCompleted_keeps {ctx : Ctx} (ops : MultiInstanceOps ctx.program inv settled) {body : OccurrenceId}
    {occurrence : Occurrence} {writes : List (String × Value)} {state after : State} (holds : inv state)
    (stands : occurrence.scope ∈ Laws.State.scopeIds state)
    (ran : Feature.MultiInstance.instanceCompleted ctx body occurrence writes state = .ok after) : inv after := by
  obtain ⟨run, loop, index, found⟩ := instanceCompleted_spec ran
  obtain ⟨output, done⟩ := found
  obtain ⟨_, counted, recorded⟩ := instanceCompleted_entering ops holds stands done
  obtain ⟨entering, _, present, ended⟩ := recorded
  rcases ended with rfl | ⟨items, rfl⟩
  · exact finish_keeps ops entering
  · exact generate_keeps ops
      (done.recorded_coherent (ops.coherent _ _ holds (Laws.MultiInstance.found_mem done.found)) _) entering
      done.looped fun _ => present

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
    rcases left with rfl | ⟨_, _, _, rfl⟩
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
theorem generate_counted (ops : MultiInstanceOps program inv settled) {ctx : Ctx} {loop : MultiInstance}
    {items : Array Value} {run : MultiInstanceRun} {state before : State} (coherent : Laws.State.Coherent run)
    (entering : Entering inv settled run state run.instances [])
    (others : ∀ other ∈ state.slots.multiInstances, ∀ scope, Iteration.active scope ∈ other.instances →
      Laws.State.ScopeIssued before scope)
    (old : ∀ scope, Iteration.active scope ∈ run.instances → Laws.State.ScopeIssued before scope)
    (cib : ctx.program.options.multiInstanceCounters = .cibLocals)
    (apart : Feature.MultiInstance.itemName ctx loop ≠ some "loopCounter") :
    SlotsCounted before (Feature.MultiInstance.generate ctx loop items run state) := by
  cases staged : ctx.program.stagesInstances run.element
  · obtain ⟨queued, instances, count, tail⟩ := Laws.MultiInstance.beginInstances_shape (ctx := ctx) (loop := loop)
      (items := items) ops coherent entering
    obtain ⟨running, ran, shaped⟩ := tail
    rw [Laws.MultiInstance.generate_begins ctx loop items run state staged, ran]
    exact begun_counted shaped.slots shaped.counted before others old cib apart
  · obtain ⟨queued, instances, count, tail⟩ :=
      Laws.MultiInstance.stageInstances_shape (items := items) ops coherent entering staged
    obtain ⟨running, ran, shaped⟩ := tail
    rw [ran]
    exact begun_counted shaped.slots shaped.counted before others old cib apart

/-- Entering a body and its first instances enters each holding its counter. -/
theorem enterBody_counted (ops : MultiInstanceOps program inv settled)
    {ctx : Ctx} {loop : MultiInstance} {items : Array Value} {occurrence : Occurrence} {state : State} (holds : inv state)
    (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true) (element : ElementId)
    (enters : ∀ locals, inv (state.enterScope element occurrence.scope locals (some occurrence.id)).1 ∧
      ∀ id, settled state id → settled (state.enterScope element occurrence.scope locals (some occurrence.id)).1 id)
    (armed : ∀ current, inv current → occurrence ∈ current.occurrences →
      inv (current.signal (.arm occurrence.id element occurrence.scope)) ∧
        ∀ id, settled current id → settled (current.signal (.arm occurrence.id element occurrence.scope)) id)
    (locals : List (String × Value)) (unarmed : Bool) (members : Array Value) (strings : Bool)
    (instances : List Iteration)
    (waiting : ∀ slot ∈ instances, slot = .waiting) (cib : ctx.program.options.multiInstanceCounters = .cibLocals)
    (apart : Feature.MultiInstance.itemName ctx loop ≠ some "loopCounter") :
    SlotsCounted state (Feature.MultiInstance.generate ctx loop items
      { scope := (state.enterScope element occurrence.scope locals (some occurrence.id)).2, element,
        occurrence := occurrence.id, members, strings, iterations := Iteration.slotsOf instances }
      (if unarmed then (state.enterScope element occurrence.scope locals (some occurrence.id)).1
        else (state.enterScope element occurrence.scope locals (some occurrence.id)).1.signal
          (.arm occurrence.id element occurrence.scope))) := by
  obtain ⟨entering, slots, _⟩ := enterBody_entering ops holds member begun element enters armed locals unarmed members strings
    instances waiting
  exact generate_counted ops (Laws.State.waiting_coherent waiting rfl rfl rfl rfl)
    (entering.view Laws.State.instances_mk_slotsOf) (fun other held scope active => by
      rw [slots] at held
      exact (ops.placed state other holds held scope active).1)
    (fun scope active => by
      simp only [Laws.State.instances_mk_slotsOf] at active
      cases waiting _ active) cib apart

/-- Under `cibLocals` and an item local not named `loopCounter`, `Hooks.behaveBody` enters each instance of the run
`Hooks.enterBody` answered holding its counter, on a state that keeps `inv`, holds the body, and has the scope
occurrences of the state the entry left and its bodies' slot records. -/
theorem behaveBody_counted {ctx : Ctx} (ops : MultiInstanceOps ctx.program inv settled) {header : Header}
    {envelope : Envelope} {loop : MultiInstance} {occurrence : Occurrence} {run : MultiInstanceRun}
    {begunState entered state after : State}
    (entry : Feature.MultiInstance.enterBody ctx header envelope loop occurrence begunState = .ok (entered, some run))
    (holds : inv state) (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    (scopes : state.scopes = entered.scopes) (runs : state.slots.multiInstances = entered.slots.multiInstances)
    (cib : ctx.program.options.multiInstanceCounters = .cibLocals)
    (apart : Feature.MultiInstance.itemName ctx loop ≠ some "loopCounter")
    (ran : Feature.MultiInstance.behaveBody ctx header envelope loop run state = .ok after) :
    SlotsCounted state after := by
  rw [behaveBody_eq] at ran
  cases ran
  obtain ⟨_, _, _, ⟨_, _, _, ⟨rfl, entering, coherent, ⟨waiting, _⟩⟩⟩⟩ :=
    behaveBody_entering ops entry holds member begun scopes runs
  exact generate_counted ops coherent entering
    (fun other held scope active => (ops.placed state other holds held scope active).1)
    (fun scope active => by
      simp only [Laws.State.instances_mk_slotsOf] at active
      cases waiting _ active) cib apart

/-- Under `cibLocals` and loops whose item locals are not named `loopCounter`, `Hooks.instanceCompleted` enters each
next instance holding its counter. -/
theorem instanceCompleted_counted {ctx : Ctx} (ops : MultiInstanceOps ctx.program inv settled) {body : OccurrenceId}
    {occurrence : Occurrence} {writes : List (String × Value)} {state after : State} (holds : inv state)
    (stands : occurrence.scope ∈ Laws.State.scopeIds state)
    (cib : ctx.program.options.multiInstanceCounters = .cibLocals)
    (apart : ∀ element loop, Laws.MultiInstance.LoopOf ctx.program element loop →
      Feature.MultiInstance.itemName ctx loop ≠ some "loopCounter")
    (ran : Feature.MultiInstance.instanceCompleted ctx body occurrence writes state = .ok after) :
    SlotsCounted state after := by
  obtain ⟨run, loop, index, found⟩ := instanceCompleted_spec ran
  obtain ⟨output, done⟩ := found
  obtain ⟨results, counted, left, ended⟩ := done.ends
  obtain ⟨entering, -⟩ := counted_entering ops holds stands done left
  have coherent := ops.coherent _ _ holds (Laws.MultiInstance.found_mem done.found)
  have recordedIssued : ∀ scope, Iteration.active scope ∈ (recorded run index output results).instances →
      Laws.State.ScopeIssued state scope := fun scope active => by
    rw [done.recorded_instances coherent results] at active
    exact (ops.placed state run holds (Laws.MultiInstance.found_mem done.found) scope
      ((List.mem_or_eq_of_mem_set active).resolve_right (by simp))).1
  have earlier : ∀ other ∈ counted.slots.multiInstances, ∀ scope, Iteration.active scope ∈ other.instances →
      Laws.State.ScopeIssued state scope := fun other member scope active => by
    rcases counted_bodies left member with old | rfl
    · exact (ops.placed state other holds old scope active).1
    · exact recordedIssued scope active
  rcases ended with rfl | ⟨items, rfl⟩
  · refine nothingCounted fun other member scope active => earlier other ?_ scope active
    obtain ⟨_, same, _⟩ := Laws.MultiInstance.finish_spec ctx loop (recorded run index output results) counted
    rwa [same, Laws.State.signal_eq] at member
  · exact generate_counted ops (done.recorded_coherent coherent _) entering earlier
      recordedIssued cib (apart _ _ done.looped)

/-! ## Completions queued -/

/-- Recording an instance's slot queues nothing. -/
theorem leftWith_signals (state : State) (scope : ScopeOccurrenceId) (next : MultiInstanceRun) :
    Laws.State.allSignals (leftWith le state scope next) = Laws.State.allSignals state := by
  rw [leftWith, setRun_eq]
  exact Laws.State.allSignals_leaveScope state scope

/-- A body's slot record whose filled slots fit its loop still does once one slot is filled with an output that fits. -/
theorem recorded_fits {program : Program} {run : MultiInstanceRun} {loop : MultiInstance} {index : Nat}
    {output : Option Value} {results : List String} (fits : Laws.MultiInstance.OutputsFit run loop)
    (fresh : Laws.MultiInstance.OutputFits program run output) (looped : LoopOf program run.element loop)
    (view : (recorded run index output results).instances = run.instances.set index (.completed output)) :
    Laws.MultiInstance.OutputsFit (recorded run index output results) loop := by
  intro filled member
  rw [view] at member
  rcases List.mem_or_eq_of_mem_set member with old | new
  · exact fits filled old
  · obtain rfl := Iteration.completed.inj new
    exact ⟨fresh.1 loop looped, fresh.2⟩

/-- What an instance's completion queues before it completes or continues its body: writes of its body's counters,
over the slot record `leftWith` sets (`Laws.MultiInstance.Counted`). -/
theorem counted_signals {state counted : State} {scope : ScopeOccurrenceId} {next : MultiInstanceRun}
    (left : Laws.MultiInstance.Counted le state scope next counted) :
    ∃ counts : List Signal, Laws.State.allSignals counted = Laws.State.allSignals state ++ counts ∧
      (∀ signal ∈ counts, ∃ target counts rule, signal = .write target counts rule) ∧
      counted.slots = (leftWith le state scope next).slots := by
  rcases left with rfl | ⟨target, counts, rule, rfl⟩
  · exact ⟨[], by rw [leftWith_signals, List.append_nil], fun _ none => (by cases none), rfl⟩
  · exact ⟨[.write target counts rule], by rw [Laws.State.signal_eq, Laws.State.allSignals_append, leftWith_signals],
      fun _ inside => ⟨target, counts, rule, List.mem_singleton.mp inside⟩, by rw [Laws.State.signal_eq]⟩

/-- What a committed `Hooks.instanceCompleted` newly queues: writes of its body's counters, begins of its next
instances, or its body's completion, which writes what `Laws.MultiInstance.WritesCollection` allows of the slot record
it recorded, the one record of the body the after-state holds. -/
theorem instanceCompleted_queues {ctx : Ctx} {body : OccurrenceId} {occurrence : Occurrence} {writes : List (String × Value)}
    {state after : State} (ran : Feature.MultiInstance.instanceCompleted ctx body occurrence writes state = .ok after) :
    ∃ run loop index output, Completes ctx body occurrence.scope state after run loop index output ∧
      ∃ results new, Laws.State.allSignals after = Laws.State.allSignals state ++ new ∧ ∀ signal ∈ new,
        (∃ target counts rule, signal = .write target counts rule) ∨ (∃ request, signal = .begin request) ∨
        ∃ written, signal = .complete body .outgoing written .outward ∧
          Laws.MultiInstance.WritesCollection ctx.program loop (recorded run index output results) written ∧
          ∀ other ∈ after.slots.multiInstances, other.occurrence = body → other = recorded run index output results := by
  obtain ⟨run, loop, index, found⟩ := instanceCompleted_spec ran
  obtain ⟨output, done⟩ := found
  refine ⟨run, loop, index, output, done, ?_⟩
  obtain ⟨results, counted, left, ended⟩ := done.ends
  obtain rfl := Laws.MultiInstance.found_occurrence done.found
  obtain ⟨counts, queued, counters, slots⟩ := counted_signals left
  refine ⟨results, ?_⟩
  rcases ended with rfl | ⟨items, rfl⟩
  · obtain ⟨written, same, collects⟩ := finish_spec ctx loop (recorded run index output results) counted
    refine ⟨counts ++ [.complete run.occurrence .outgoing written .outward], ?_, fun signal inside => ?_⟩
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
      (recorded run index output results) counted
    refine ⟨counts ++ begins.map .begin, ?_, fun signal inside => ?_⟩
    · rw [← List.append_assoc, ← queued]
      simp only [Laws.State.allSignals, same, kept, List.append_assoc]
    rcases List.mem_append.mp inside with old | new
    · exact .inl (counters signal old)
    · obtain ⟨request, _, rfl⟩ := List.mem_map.mp new
      exact .inr (.inl ⟨request, rfl⟩)

/-- Under `MultiInstanceOutputs.aggregates` a committed instance completion that fills the last unfilled slot of its
body, whose loop names an output collection, queues the body's completion writing that collection, given one record per
body occurrence and an instance's scope occurrence in one slot. -/
theorem instanceCompleted_collects {ctx : Ctx} {body : OccurrenceId} {occurrence : Occurrence} {writes : List (String × Value)}
    {state after : State} {run : MultiInstanceRun} {loop : MultiInstance} {index : Nat} {name : String}
    (keyed : Laws.MultiInstance.RunsKeyed state) (owned : Laws.MultiInstance.Owned state run)
    (coherent : Laws.State.Coherent run)
    (ran : Feature.MultiInstance.instanceCompleted ctx body occurrence writes state = .ok after)
    (member : run ∈ state.slots.multiInstances) (owns : run.occurrence = body) (looped : LoopOf ctx.program run.element loop)
    (slot : run.instances[index]? = some (.active occurrence.scope))
    (others : ∀ other filled, run.instances[other]? = some filled → other ≠ index → ∃ output, filled = .completed output)
    (aggregates : ctx.program.options.multiInstanceOutputs = .aggregates) (named : loop.outputCollection = some name) :
    ∃ new, Laws.State.Queues state after new ∧
      ∃ written value, Signal.complete body .outgoing written .outward ∈ new ∧ (name, value) ∈ written := by
  subst owns
  obtain ⟨found, other, at_, rest⟩ := instanceCompleted_spec ran
  obtain ⟨output, done⟩ := rest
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
  obtain ⟨results, counted, left, finished⟩ := done.exhausted coherent filled
  obtain ⟨counts, queued, -, -⟩ := counted_signals left
  obtain ⟨written, value, same, present⟩ :=
    Laws.MultiInstance.finish_collects ctx (recorded found at_ output results) counted aggregates named
      (by rw [done.recorded_instances coherent results]; exact filled)
  subst finished
  refine ⟨counts ++ [.complete found.occurrence .outgoing written .outward], ?_, written, value,
    List.mem_append_right _ (List.mem_singleton_self _), present⟩
  rw [Laws.State.Queues, same, Laws.State.signal_eq, Laws.State.allSignals_append, queued, List.append_assoc]
  rfl

/-! ## Counters read -/

/-- Under `cibLocals`, a committed instance completion found the counters it reads held: its scope occurrence's
`loopCounter` and its body's counts (`CountersHeld`), given one record per body occurrence and an instance's scope
occurrence in one slot. -/
theorem instanceCompleted_countersHeld {ctx : Ctx} {body : OccurrenceId} {occurrence : Occurrence}
    {writes : List (String × Value)} {state after : State} {run : MultiInstanceRun} {loop : MultiInstance} {index : Nat}
    (keyed : Laws.MultiInstance.RunsKeyed state) (owned : Laws.MultiInstance.Owned state run)
    (coherent : Laws.State.Coherent run) (cib : ctx.program.options.multiInstanceCounters = .cibLocals)
    (ran : Feature.MultiInstance.instanceCompleted ctx body occurrence writes state = .ok after)
    (member : run ∈ state.slots.multiInstances) (owns : run.occurrence = body) (looped : LoopOf ctx.program run.element loop)
    (slot : run.instances[index]? = some (.active occurrence.scope)) :
    Laws.MultiInstance.CountersHeld (state.ownVariables occurrence.scope) (state.ownVariables run.scope) run loop index := by
  obtain ⟨found, other, at_, rest⟩ := instanceCompleted_spec ran
  obtain ⟨_, done⟩ := rest
  obtain rfl := Laws.MultiInstance.runOf?_keyed keyed done.found member owns
  obtain rfl : other = loop := Option.some.inj ((done.looped : _ = some other).symm.trans looped)
  obtain rfl := owned.ownScopes at_ index occurrence.scope (done.slot coherent) slot
  obtain ⟨bodyHeld, instanceHeld⟩ := done.intact
  obtain ⟨instanceCounts, bodyCounts⟩ := Laws.MultiInstance.counts_eq other found at_ coherent
  rw [instanceCounts] at instanceHeld
  rw [bodyCounts] at bodyHeld
  have held := @Laws.MultiInstance.holdsCounts_lookup ctx
  exact ⟨held cib instanceHeld (by simp), held cib bodyHeld (by simp), held cib bodyHeld (by simp),
    held cib bodyHeld (by simp)⟩

end Kernel.Proofs.MultiInstance
