module

public import Kernel.Laws.Registry
public import Kernel.Proofs.Step
public import Kernel.Proofs.MultiInstance.Formed
public import Kernel.Proofs.MultiInstance.BeginsLog
public import Kernel.Proofs.MultiInstance.Instances
public import Kernel.Proofs.MultiInstance.Since
public import Kernel.Proofs.MultiInstance.Awaited

/-! # Proofs: the Multi-Instance lane under the registered hooks

Under the registered hooks `WellFormed` and the lane's slot invariant but its numbering (`Framed`) hold through every
committed input: the other feature records follow from `WellFormed`'s and `FrameAlongside`
(`Proofs.Cancellation.featureOps_frame`), and the Multi-Instance hooks keep it by what `Laws.MultiInstance` proves each
does (`multiInstanceKeeps_framed`). Beside it they keep the numbering under a program whose identifiers are unique
(`Composed`), which supplies the numbering (`registered_numberingKept`); the lane's statements that read the slot
invariant whole follow from it and from the registered hooks keeping the reservations of looping elements unmade
(`registered_unbegunKept`), `RunsFramed.formed` composing them; the same relation gives `BeginOrder`
(`Kernel.Proofs.MultiInstance.Begins`). `RunsGenerated` follows from what an input keeps of its start's bodies
(`Kernel.Proofs.MultiInstance.Since`), carried from the input's reset start. This is the lane's one module that imports
the registry's Laws module, since it composes the registered hooks, and so stays in every feature's rebuild cone
(guard 15). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.MultiInstance

variable {le : Issue → Issue → Bool}

open Kernel
open Kernel.Step (RunLog orderJournal roleOf)
open Kernel.Laws.State (WellFormed Within scopeIds)
open Kernel.Laws.MultiInstance (LoopOf Owned BodyOwns InstancesUnowned RunsKeyed NumberedInOrder
  InstancesPlaced BeginsQueued IdsUnique SequentialSlots OutputsFit)
open Kernel.Laws.Step (OccurPending)
open Kernel.Proofs.Cancellation (featureOps_frame compensationKeeps_frame multiInstanceOps_alongside)
open Kernel.Proofs.Frame (phases_alongside closurePhases_alongside bodyPhases_alongside Alongside ClosureAlongside FrameAlongside
  StoresAlongside OccursAlongside)

/-- A body's instances, entered and queued, or staged where the element stages them (R-01), from a state that keeps the
invariant and places the body, its loop the one its element carries and its slots of a sequential body's shape, keep
the invariant once their slot record is set. -/
theorem generate_framed {ctx : Ctx} {loop : MultiInstance} {items : Array Value} {state : State}
    {base : MultiInstanceRun} (coherent : Laws.State.Coherent base)
    (entering : Laws.MultiInstance.Entering (WellFormed ctx.program) Laws.State.Settled base state base.instances [])
    (framed : RunsFramed ctx.program state) (placed : RunPlaced state base)
    (sequential : loop.mode = .sequential → SequentialSlots base) (fits : OutputsFit base loop)
    (looped : LoopOf ctx.program base.element loop) :
    RunsFramed ctx.program (Feature.MultiInstance.generate ctx loop items base state) := by
  have ops := Proofs.Step.registeredOps_wellFormed.multiInstance ctx.program
  obtain ⟨queued, instances, rest⟩ : ∃ queued instances, ∃ count running,
      Feature.MultiInstance.generate ctx loop items base state =
        Feature.MultiInstance.setRun queued (Laws.MultiInstance.begunRun base instances count running) ∧
      Laws.MultiInstance.Shaped ctx loop state base queued instances count running ∧
      ∀ o ∈ state.occurrences, o ∈ queued.occurrences := by
    cases staged : ctx.program.stagesInstances base.element
    · rw [Laws.MultiInstance.generate_begins _ _ _ _ _ staged]
      obtain ⟨queued, instances, rest⟩ :=
        Laws.MultiInstance.beginInstances_spec (items := items) ops coherent entering staged
      obtain ⟨count, running, ran, begun⟩ := rest
      exact ⟨queued, instances, count, running, ran, begun.toShaped, fun _ present => begun.occurrences ▸ present⟩
    · obtain ⟨current, requests, rest⟩ :=
        Laws.MultiInstance.stageInstances_staged (items := items) ops coherent entering staged
      obtain ⟨instances, count, running, rest⟩ := rest
      exact ⟨_, instances, count, running, rest.1, rest.2.shaped, fun _ present =>
        Laws.MultiInstance.stageRequests_mem_of _ _ _ (rest.2.occurrences ▸ present)⟩
  obtain ⟨count, running, ran, rest⟩ := rest
  obtain ⟨begun, grown⟩ := rest
  rw [ran]
  have queuedFramed := begun_framed entering.1 framed begun grown
  refine setRun_framed queuedFramed.keyed (fun run inside _ => queuedFramed.framed run inside)
    ((begun_placed entering.1 begun grown placed).framed fun other otherLooped => ?_)
  obtain rfl : other = loop := Option.some.inj (otherLooped.symm.trans looped)
  exact opens_shaped begun.opens (Laws.MultiInstance.Coherent.indexed coherent) sequential fits

/-- Entering a body's scope occurrence below its begun occurrence's own, which it owns, with no locals, keeps the
invariant and places the body, every slot waiting. -/
theorem enterBody_placed {program : Program} {occurrence : Occurrence} {state : State} (formed : WellFormed program state)
    (framed : RunsFramed program state) (member : occurrence ∈ state.occurrences)
    (body : occurrence.role = .multiInstanceBody) (element : ElementId) (named : occurrence.element = element)
    (members : Array Value) (strings : Bool) (count : Nat) :
    RunsFramed program (state.enterScope element occurrence.scope [] (some occurrence.id)).1 ∧
      RunPlaced (state.enterScope element occurrence.scope [] (some occurrence.id)).1
        { scope := (state.enterScope element occurrence.scope [] (some occurrence.id)).2, element,
          occurrence := occurrence.id, members, strings,
          iterations := Iteration.slotsOf (List.replicate count .waiting) } := by
  have entered := (runsFramed_frameAlongside program).enterScope state element occurrence.scope []
    (some occurrence.id) formed (formed.owned.occurrenceScopes occurrence member)
    (named ▸ Laws.Flow.Anchored.occurrence member) framed
  have none : ∀ (run : MultiInstanceRun), run.iterations = Iteration.slotsOf (List.replicate count .waiting) →
      ∀ scope, Iteration.active scope ∉ run.instances := fun run keyed _ active => by
    cases run
    simp only at keyed
    subst keyed
    rw [Laws.State.instances_mk_slotsOf] at active
    cases List.eq_of_mem_replicate active
  refine ⟨entered, ?_⟩
  rw [Laws.State.enterScope_eq]
  refine ⟨⟨⟨occurrence, member, rfl, named, body⟩, List.mem_map.mpr ⟨_, Laws.State.mem_scopeList_insert_self, rfl⟩,
    fun _ scope slot =>
    absurd (List.mem_of_getElem? slot) (none _ rfl scope), fun _ _ scope one _ =>
    absurd (List.mem_of_getElem? one) (none _ rfl scope)⟩, fun entry inside same => ?_,
    fun scope active => absurd active (none _ rfl scope), fun scope active => absurd active (none _ rfl scope)⟩
  rcases Laws.State.mem_scopeList_insert_cases inside with old | rfl
  · exact absurd same (Laws.State.scopes_fresh formed entry old)
  · rfl

/-- `Hooks.enterBody` keeps the invariant: it holds the occurrence, or enters the body's scope occurrence. -/
theorem enterBody_framed {ctx : Ctx} {header : Header} {envelope : Envelope} {loop : MultiInstance}
    {occurrence : Occurrence} {state after : State} {result : Option ScopeOccurrenceId} (formed : WellFormed ctx.program state)
    (framed : RunsFramed ctx.program state) (member : occurrence ∈ state.occurrences)
    (body : occurrence.role = .multiInstanceBody) (named : header.id = occurrence.element)
    (ran : Feature.MultiInstance.enterBody ctx header envelope loop occurrence state = .ok (after, result)) :
    RunsFramed ctx.program after := by
  rcases Laws.MultiInstance.enterBody_spec ran with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · have same := Laws.Hooks.hold_eq state occurrence
    rw [Laws.State.putHeld_eq] at same
    exact framed.carry (.equal (by rw [same]) (by rw [same]) (by rw [same]))
  · exact (enterBody_placed formed framed member body header.id named.symm #[] false 0).1

/-- `Hooks.behaveBody` keeps the invariant: it completes an empty body, or sets the slot record of the body its entry
entered, every slot waiting, and whose loop its element carries, on a state the begin's stages reached from the entry's
(`Laws.Step.BeginFrame`), its counters bound. -/
theorem behaveBody_framed {ctx : Ctx} {header : Header} {envelope : Envelope} {loop : MultiInstance}
    {occurrence : Occurrence} {scope : ScopeOccurrenceId} {begunState entered state after : State}
    (formed : WellFormed ctx.program state) (framed : RunsFramed ctx.program state)
    (begunFormed : WellFormed ctx.program begunState) (begunFramed : RunsFramed ctx.program begunState)
    (member : occurrence ∈ begunState.occurrences) (present : occurrence ∈ state.occurrences)
    (begun : occurrence.begun = true)
    (body : occurrence.role = .multiInstanceBody) (named : header.id = occurrence.element)
    (looped : LoopOf ctx.program header.id loop)
    (entry : Feature.MultiInstance.enterBody ctx header envelope loop occurrence begunState = .ok (entered, some scope))
    (frame : Laws.Step.BeginFrame entered state)
    (ran : Feature.MultiInstance.behaveBody ctx header envelope loop occurrence scope state = .ok after) :
    RunsFramed ctx.program after := by
  have ops := Proofs.Step.registeredOps_wellFormed.multiInstance ctx.program
  rcases Laws.MultiInstance.behaveBody_spec ran with ⟨writes, rfl⟩ | ⟨locals, strings, rest⟩
  · have same := Laws.State.signal_eq state (.complete occurrence.id .outgoing writes .outward)
    exact framed.carry (.equal (by rw [same]) (by rw [same]) (by rw [same]))
  obtain ⟨count, items, _, rfl⟩ := rest
  have entered := behaveBody_entering ops entry formed present begun frame.scopes
    (congrArg (·.multiInstances) frame.slots) locals strings count items
  have same := Laws.State.bindLocals_same state scope locals
  have bound : RunsFramed ctx.program (state.bindLocals scope locals) := by
    rw [Laws.State.bindLocals_eq]; exact (runsFramed_frameAlongside ctx.program).frame _ _ .same framed
  have placed := (enterBody_placed begunFormed begunFramed member body header.id named.symm items strings count).2
  rcases Laws.MultiInstance.enterBody_spec entry with ⟨_, none_⟩ | ⟨rfl, some_⟩
  · cases none_
  cases some_
  exact generate_framed entered.coherent entered.entering bound
    ((placed.grow frame.scopes frame.occurrences).grow same.scopes
      fun _ inside => same.occurrences ▸ inside)
    (fun _ => ⟨[], [], List.replicate count .waiting, by simp, by simp, by simp, by simp, entered.waiting⟩)
    (fun _ inside => by simp only [Laws.State.instances_mk_slotsOf] at inside; cases entered.waiting _ inside) looped

/-- `Hooks.completeBody` keeps the invariant: it queues the body's completion. -/
theorem completeBody_framed {ctx : Ctx} {header : Header} {envelope : Envelope} {loop : MultiInstance}
    {occurrence : Occurrence} {state after : State} (framed : RunsFramed ctx.program state)
    (ran : Feature.MultiInstance.completeBody ctx header envelope loop occurrence state = .ok after) :
    RunsFramed ctx.program after := by
  obtain ⟨run, _, rfl⟩ := Laws.MultiInstance.completeBody_spec ran
  obtain ⟨writes, same, _⟩ := Laws.MultiInstance.finish_spec ctx loop run state
  have frame := Laws.State.signal_eq state (.complete run.occurrence .outgoing writes .outward)
  rw [same]
  exact framed.carry (.equal (by rw [frame]) (by rw [frame]) (by rw [frame]))

/-- `Hooks.instanceCompleted` keeps the invariant for an instance in a scope occurrence that stands: it records the
instance's slot, leaving its scope occurrence (`leftWith_framed`), writes the body's counters or not, then completes the
body or begins or stages its next instances (`generate_framed`). -/
theorem instanceCompleted_framed {ctx : Ctx} {body : OccurrenceId} {occurrence : Occurrence} {writes : List (String × Value)}
    {state after : State} (formed : WellFormed ctx.program state) (framed : RunsFramed ctx.program state)
    (stands : occurrence.scope ∈ scopeIds state)
    (ran : Feature.MultiInstance.instanceCompleted ctx body occurrence writes state = .ok after) :
    RunsFramed ctx.program after := by
  have ops := Proofs.Step.registeredOps_wellFormed.multiInstance ctx.program
  rcases Laws.MultiInstance.instanceCompleted_spec ran with ⟨run, loop, index, found⟩ | ⟨run, loop, index, stood⟩
  rotate_left
  · obtain ⟨writes', rfl⟩ := stood.stood
    have member := Laws.MultiInstance.found_mem stood.found
    have set := setRun_framed framed.keyed (fun other inside _ => framed.framed other inside)
      ((framed.framed run member).awaiting index writes')
    obtain ⟨-, grown, -, frame⟩ := stand_moves run index occurrence.scope writes' state
    refine set.carry (.grow (fun entry inside => .inl ?_) (fun entry inside => ?_) (by rw [frame.2])
      fun o present => grown o ?_)
    · rw [frame.1] at inside; rwa [Laws.MultiInstance.setRun_eq]
    · rw [frame.1]; rwa [Laws.MultiInstance.setRun_eq] at inside
    · rwa [Laws.MultiInstance.setRun_eq] at present
  obtain ⟨output, done⟩ := found
  obtain ⟨results, counted, left, ended⟩ := done.ends
  have member := Laws.MultiInstance.found_mem done.found
  have coherent := formed.settled.coherent run member
  obtain ⟨entering, _, present⟩ := counted_entering ops formed stands done left
  have countedFramed : RunsFramed ctx.program counted := by
    have leftFramed := leftWith_framed (le := ctx.positionLe) (results := results) formed framed member
      (done.slot coherent) done.fits
    rcases left with rfl | ⟨target, counts, rule, rfl⟩
    · exact leftFramed
    · have same := Laws.State.signal_eq (Laws.MultiInstance.leftWith ctx.positionLe state occurrence.scope
        (Laws.MultiInstance.recorded run index output results)) (.write target counts rule)
      exact leftFramed.carry (.equal (by rw [same]) (by rw [same]) (by rw [same]))
  have recordedFramed := countedFramed.framed _ present
  rcases ended with rfl | ⟨items, rfl⟩
  · obtain ⟨written, same, _⟩ := Laws.MultiInstance.finish_spec ctx loop
      (Laws.MultiInstance.recorded run index output results) counted
    rw [same]
    exact countedFramed.carry (.equal (by rw [Laws.State.signal_eq]) (by rw [Laws.State.signal_eq])
      (by rw [Laws.State.signal_eq]))
  · have shaped := recordedFramed.shaped loop done.looped
    exact generate_framed (done.recorded_coherent coherent results) entering countedFramed recordedFramed.placed
      shaped.1 shaped.2.2 done.looped

/-! ## Under the registered hooks -/


/-- The registered Multi-Instance hooks keep `Framed`: its `WellFormed` half by `Laws.MultiInstance.MultiInstanceOps`,
its `RunsFramed` half by what each hook does. -/
theorem multiInstanceKeeps_framed : Proofs.Step.MultiInstanceKeeps Framed where
  enter ctx header envelope loop occurrence state after result holds member begun body named looped newest unrun ran :=
    ⟨(Proofs.Step.multiInstanceKeeps_of Proofs.Step.registeredOps_wellFormed.multiInstance).enter ctx header envelope
      loop occurrence state after result holds.1 member begun body named looped newest unrun ran,
      enterBody_framed holds.1 holds.2 member body named ran⟩
  behave ctx header envelope loop occurrence run begunState entered state after holds member begun body named looped
      begunHolds begunMember newest unrun entry frame ran :=
    ⟨(Proofs.Step.multiInstanceKeeps_of Proofs.Step.registeredOps_wellFormed.multiInstance).behave ctx header envelope
      loop occurrence run begunState entered state after holds.1 member begun body named looped begunHolds.1 begunMember
      newest unrun entry frame ran,
      behaveBody_framed holds.1 holds.2 begunHolds.1 begunHolds.2 begunMember member begun body named looped entry frame
        ran⟩
  completeBody ctx header envelope loop occurrence state after holds member ran :=
    ⟨(Proofs.Step.multiInstanceKeeps_of Proofs.Step.registeredOps_wellFormed.multiInstance).completeBody ctx header
      envelope loop occurrence state after holds.1 member ran, completeBody_framed holds.2 ran⟩
  instanceCompleted ctx body occurrence writes state after holds stands ran :=
    ⟨(Proofs.Step.multiInstanceKeeps_of Proofs.Step.registeredOps_wellFormed.multiInstance).instanceCompleted ctx body
      occurrence writes state after holds.1 stands ran, instanceCompleted_framed holds.1 holds.2 stands ran⟩

/-- The registered hooks keep `Framed`. -/
theorem framed_contract : Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites Framed :=
  Proofs.Step.registered_contract_of
    (featureOps_frame Proofs.Step.registeredOps_wellFormed.toFeatureOps
      (fun program => (runsFramed_frameAlongside program).toFrameAlongside) runsFramed_occursAlongside)
    multiInstanceKeeps_framed
    (compensationKeeps_frame Proofs.Step.registeredOps_wellFormed runsFramed_frameAlongside runsFramed_occursAlongside)
    Proofs.State.stateFacts

/-- `Step`'s phases keep `Framed`. -/
theorem framed_phases : Laws.Step.Phases Framed :=
  phases_alongside Proofs.Step.phases runsFramed_stepAlongside fun _ _ _ kept => kept.carry (.equal rfl rfl rfl)

/-- Clearing an input's journal, intents, draft and writes keeps `Framed`. -/
theorem framed_reset {program : Program} {s : State} (holds : Framed program s) (committed : Laws.State.Committed s) :
    Framed program { s with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := s.nextOrder } :=
  ⟨Laws.State.reset_wellFormed holds.1 committed, holds.2.carry (.equal rfl rfl rfl)⟩

/-- A start's fresh instance runs no body. -/
theorem framed_initial (program : Program) (instanceId : String) (variables : List (String × Value))
    (businessKey : Option String) :
    Framed program (State.initial instanceId variables businessKey) := by
  have none := Laws.State.initial_bodies instanceId variables businessKey
  refine ⟨Proofs.Step.initial_wellFormed program instanceId variables businessKey, ⟨?_, fun run member => ?_⟩⟩
  · rw [RunsKeyed]
    simp [none]
  · simp [none] at member

/-- A committed input on a running instance keeps `Framed` under the registered hooks. -/
theorem framed_stepKeeps {program : Program} {input : Input}
    {before after : State} (holds : Framed program before) (committed : Laws.State.Committed before)
    (rested : Laws.Step.Rested Registry.hooks program before) (ran : Step.step Registry.hooks program (some before) input = .ok after) :
    Framed program after ∧ Laws.State.Committed after ∧ Laws.Step.Rested Registry.hooks program after :=
  Proofs.State.running_keeps framed_contract framed_phases (Laws.Step.complete_keeps framed_contract
      framed_phases.toBodyPhases (runsFramed_pipelinePhases Proofs.Step.pipelinePhases) Proofs.State.stateFacts)
    Proofs.Step.registered_framing Proofs.Step.registered_keysAux (fun _ _ holds => holds.1) committed rested
    (framed_reset holds committed) ran

/-- A committed start makes a `Framed` state under the registered hooks. -/
theorem framed_start {program : Program} {input : Input}
    {after : State} (ran : Step.step Registry.hooks program none input = .ok after) :
    Framed program after ∧ Laws.State.Committed after ∧ Laws.Step.Rested Registry.hooks program after :=
  Proofs.State.step_keeps framed_contract framed_phases (Laws.Step.complete_keeps framed_contract
      framed_phases.toBodyPhases (runsFramed_pipelinePhases Proofs.Step.pipelinePhases) Proofs.State.stateFacts)
    Proofs.Step.registered_framing Proofs.Step.registered_keysAux (fun _ _ holds => holds.1) (fun _ _ => framed_reset)
    (framed_initial program) (fun _ given => by simp at given) ran

/-! ## The reservations of looping elements and the order instances begin in -/

/-- Moving the running batch under a unit key leaves none running (`Laws.State.queueBatch_unbatched`), what the walks
read of the commit's settled state. -/
theorem queued_unbatched (state : State) (unit : UnitKey) (grouped : Nat → Option UnitKey) :
    Laws.Step.Unbatched (state.queueBatch unit grouped) :=
  Laws.State.queueBatch_unbatched state unit grouped

/-- The registered hooks keep `BeginsKept` of each snapshot of the transitions beside `WellFormed`. -/
theorem beginsKept_contract (T : TreeMap UnitKey Transition compare) (log : RunLog) (unit : UnitKey) :
    Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites fun program s => WellFormed program s ∧ BeginsKept program T log unit s :=
  Proofs.Step.registered_contract_of
    (featureOps_frame Proofs.Step.registeredOps_wellFormed.toFeatureOps
      (fun program => (beginsKept_alongside program T log unit).toFrameAlongside)
      fun program => beginsKept_occursAlongside program T log unit)
    (Proofs.Step.multiInstanceKeeps_of fun program =>
      multiInstanceOps_alongside (beginsKept_alongside program T log unit)
        ((beginsKept_alongside program T log unit).toFrameAlongside.stages (beginsKept_occursAlongside program T log unit))
        ((beginsKept_alongside program T log unit).toFrameAlongside.stands (beginsKept_occursAlongside program T log unit))
        (Proofs.Step.registeredOps_wellFormed.multiInstance program))
    (compensationKeeps_frame Proofs.Step.registeredOps_wellFormed (fun program => beginsKept_stores program T log unit)
      fun program => beginsKept_occursAlongside program T log unit)
    Proofs.State.stateFacts

/-- The phases a micro-step's body runs keep `BeginsKept` of each snapshot of the transitions beside `WellFormed`. -/
theorem beginsKept_phases (T : TreeMap UnitKey Transition compare) (log : RunLog) (unit : UnitKey) :
    Laws.Step.BodyPhases fun program s => WellFormed program s ∧ BeginsKept program T log unit s :=
  bodyPhases_alongside Proofs.Step.phases.toBodyPhases fun program => beginsKept_bodyAlongside program T log unit

/-- The registered hooks keep the reservations of looping elements unmade. -/
theorem registered_unbegunKept : UnbegunKept Registry.hooks :=
  unbegunKept_of beginsKept_contract beginsKept_phases (beginsKept_pipelinePhases Proofs.Step.pipelinePhases)
    (Proofs.Step.registered_contract Proofs.Step.registeredOps_wellFormed Proofs.State.stateFacts)
    Proofs.Step.phases.toClosurePhases Proofs.Step.pipelinePhases Proofs.Step.registered_framing Proofs.State.stateFacts
    Proofs.Step.registered_keysAux (fun _ _ _ held => held.1) (fun _ _ formed keys => ⟨formed, .refl _, keys⟩)
    queued_unbatched Proofs.Step.initial_wellFormed Proofs.State.initial_between fun _ _ _ held => held.2.1

/-! ## The numbering under the registered hooks

Beside `Framed` the registered hooks keep the numbering under a program whose identifiers are unique
(`FramedNumbered`): the state operations by what `Kernel.Proofs.MultiInstance.Numbered` proves each keeps, reading the
slot invariant's ownership off `RunsFramed`; a reservation or a queued reservation names no looping element, from its
feature record (`Proofs.Frame.OccursAlongside`) or from the numbering of the state that queued it
(`BeginsQueued.occurs`); and the Multi-Instance hooks by `Kernel.Proofs.MultiInstance.Instances`. `Step`'s begin phase
reads the step's own program, which places a body's begun occurrence by its element's loop, so the phases are proved
here rather than through `Proofs.Frame.phases_alongside`, whose begin may read another. -/

/-- The slot invariant but its numbering, and the numbering under a program whose identifiers are unique. -/
def Numbering (below : Issue → Issue → Prop) (program : Program) (s : State) : Prop :=
  RunsFramed program s ∧ (IdsUnique program → NumberedBy below program s)

/-- `Numbering` and the continuations (`Continued`), which the commit's numbering reads. -/
def FramedNumbered (below : Issue → Issue → Prop) (program : Program) (s : State) : Prop :=
  Numbering below program s ∧ Continued s

/-- `WellFormed`, the slot invariant but its numbering, and the numbering under a program whose identifiers are
unique. -/
def Composed (below : Issue → Issue → Prop) (program : Program) (s : State) : Prop :=
  WellFormed program s ∧ FramedNumbered below program s

/-- What the numbering reads of the slot invariant. -/
theorem RunsFramed.owns {program : Program} {s : State} (framed : RunsFramed program s) : SlotsOwned s :=
  ⟨framed.keyed, fun run member => (framed.framed run member).owned,
    fun run member => (framed.framed run member).bodyOwns, fun run member => (framed.framed run member).unowned⟩

/-- The lane's slot invariant numbers its bodies' instances. -/
theorem RunsFormed.numbered {program : Program} {s : State} (formed : RunsFormed program s) : Numbered program s :=
  ⟨fun run member => ⟨by
    obtain ⟨loop, looped⟩ := formed.queued.looped run member
    exact ((formed.formed run member).shaped loop looped).2.2.2, (formed.formed run member).placed⟩, formed.queued⟩

/-- Queuing a signal that queues no begin and reserves only elements that do not loop keeps `Numbered`. -/
theorem NumberedBy.signalPending {below : Issue → Issue → Prop} {program : Program} {s : State} {signal : Signal}
    (quiet : Laws.Step.beginsOf [signal] = [])
    (unlooped : ∀ element ∈ Laws.Step.occursOf [signal], ∀ loop, ¬ LoopOf program element loop)
    (held : NumberedBy below program s) : NumberedBy below program (s.signal signal) := by
  rw [Laws.State.signal_eq]
  exact held.unmoved rfl rfl rfl (by rw [Laws.Step.beginsOf_append, quiet, List.append_nil]) rfl rfl rfl
    fun element pending => (Laws.Step.occurPending_append pending).imp_right (unlooped element)

/-- A reservation a queued `Signal.occur` or compensation resume names, a boundary or one pending in a state that kept
the numbering, is of no looping element. -/
theorem source_unlooped {below : Issue → Issue → Prop} {program : Program} {element : ElementId} (apart : IdsUnique program)
    (source : Laws.IL.BoundaryOf program element ∨ Laws.Step.PendingIn (Numbering below program) element) :
    ∀ loop, ¬ LoopOf program element loop :=
  source.elim (boundaryOf_unlooped apart) (PendingIn.unlooped fun _ kept => (kept.2 apart).2.occurs)

/-- The state operations the hooks apply keep the numbering beside the slot invariant. -/
theorem numbering_frameAlongside {below : Issue → Issue → Prop} (program : Program) :
    StoresAlongside program (Numbering below program) where
  frame s t moved kept := ⟨(runsFramed_frameAlongside program).frame s t moved kept.1, fun apart =>
    (kept.2 apart).unmoved moved.scopes moved.occurrences moved.multiInstances moved.begins moved.deferred
      moved.queuedSignals moved.queuedTokens fun element pending => .inl (moved.pending element pending)⟩
  emit s occurrence flows formed stands continues kept :=
    ⟨(runsFramed_frameAlongside program).emit s occurrence flows formed stands
      (continues.mono fun _ held => ⟨held.1, held.2.1⟩) kept.1, fun apart => by
      rw [Laws.State.emit_eq]
      exact (kept.2 apart).unmoved rfl rfl rfl rfl
        (by rw [Laws.Step.deferredOf_append, Laws.Step.deferredOf_flows, List.append_nil]) rfl rfl
        fun _ pending => .inl pending⟩
  complete s id leave writes rule source kept :=
    ⟨(runsFramed_frameAlongside program).complete s id leave writes rule (source.mono fun _ held => held.1) kept.1,
      fun apart => (kept.2 apart).signalOther Laws.Step.complete_apart⟩
  park s waiting formed waits kept := ⟨(runsFramed_frameAlongside program).park s waiting formed waits kept.1,
    fun apart => by
      rw [Laws.State.park_eq]; exact (kept.2 apart).unmoved rfl rfl rfl rfl rfl rfl rfl fun _ pending => .inl pending⟩
  raise s raised origin formed cancel hosted kept :=
    ⟨(runsFramed_frameAlongside program).raise s raised origin formed cancel hosted kept.1,
      fun apart => (kept.2 apart).signalOther ⟨fun _ => nofun, fun _ _ _ _ _ => nofun, fun _ _ _ _ _ => nofun⟩⟩
  signalBegin s request formed fits anchored kept := ⟨(runsFramed_frameAlongside program).signalBegin s
    request formed fits (anchored.mono fun _ held => ⟨held.1, held.2.1⟩) kept.1,
    fun apart => (kept.2 apart).signalBegin kept.1.owns (fits.elim (fun other => .other other.1 other.2) fun released => by
      obtain ⟨held, inside, named, rest⟩ := released.2
      obtain ⟨staged, -, scope, rest⟩ := rest
      obtain ⟨-, continued, -⟩ := rest
      exact .release held.id named fun o member same => by
        obtain rfl := Laws.State.nodup_map_eq formed.distinct.occurrences member inside same
        exact ⟨staged, scope.symm, continued⟩)⟩
  enterScope s element parent locals owner formed stands anchored kept :=
    ⟨(runsFramed_frameAlongside program).enterScope s element parent locals owner formed stands
      (anchored.mono fun _ held => ⟨held.1, held.2.1⟩) kept.1,
      fun apart => (kept.2 apart).enterScope formed kept.1.owns element parent locals owner stands⟩
  reserve s element scope formed stands pending _ kept :=
    ⟨reserve_runsFramed s element scope kept.1, fun apart =>
      (kept.2 apart).reserve formed
        (.inl ⟨rfl, fun _ => PendingIn.unlooped (fun _ kept => (kept.2 apart).2.occurs) pending⟩) stands.mem⟩
  leaveScope le s scope formed present leaves kept :=
    ⟨(runsFramed_frameAlongside program).leaveScope le s scope formed present leaves kept.1,
      fun apart => (kept.2 apart).leaveScope le formed kept.1.owns present⟩
  clearInside le s scope keep formed present outside kept :=
    ⟨(runsFramed_frameAlongside program).clearInside le s scope keep formed present outside kept.1,
      fun apart => (kept.2 apart).clearInside le formed kept.1.owns present keep⟩
  disarm s host formed kept :=
    ⟨(runsFramed_frameAlongside program).disarm s host formed kept.1, fun apart => (kept.2 apart).disarm host⟩
  setVariable s target name value formed kept :=
    ⟨(runsFramed_frameAlongside program).setVariable s target name value formed kept.1,
      fun apart => (kept.2 apart).setVariable target name value⟩
  removeVariable s target name formed kept :=
    ⟨(runsFramed_frameAlongside program).removeVariable s target name formed kept.1,
      fun apart => (kept.2 apart).removeVariable target name⟩
  storeRuns s compensation formed resumes provenance kept reporting reported :=
    ⟨(runsFramed_frameAlongside program).storeRuns s compensation formed
      (fun run member element at_ leave resumed => (resumes run member element at_ leave resumed).imp_right
        fun ⟨held, kept, queued⟩ => ⟨held, kept.1, queued⟩) (provenance.weaken fun _ held => ⟨held.1, held.2.1⟩)
      kept.1 reporting reported,
      fun apart => (kept.2 apart).storeRuns compensation fun run member element at_ leave resumed =>
        (resumes run member element at_ leave resumed).imp_right
          (PendingIn.unlooped fun _ kept => (kept.2 apart).2.occurs)⟩

/-- Subscriptions' reservations and queued occurrences keep the numbering beside the slot invariant: each names a
reservable element, a boundary or one pending in a state that kept it, none looping. -/
theorem numbering_occursAlongside {below : Issue → Issue → Prop} (program : Program) : OccursAlongside program (Numbering below program) where
  reserve s element scope role continuation formed stands on anchored kept :=
    ⟨(runsFramed_occursAlongside program).reserve s element scope role continuation formed stands on
      (anchored.mono fun _ held => ⟨held.1, held.2.1⟩) kept.1,
      fun apart => (kept.2 apart).reserve formed (by
        rcases on with ⟨roled, flows, reservable⟩ | ⟨job, flows, anchorable⟩ | ⟨-, ⟨body, into, -⟩, -, unslotted⟩ |
          ⟨job, ⟨body, into, -⟩, -⟩
        · exact .inl ⟨flows, reservableOn_unlooped apart (.inl ⟨roled, reservable⟩)⟩
        · exact .inl ⟨flows, reservableOn_unlooped apart (.inr ⟨job, anchorable⟩)⟩
        · exact .inr (.inl ⟨⟨body, into⟩, unslotted⟩)
        · exact .inr (.inr ⟨job, body, into⟩)) stands.mem⟩
  occur s element scope leave writes rule formed source anchored kept :=
    ⟨(runsFramed_occursAlongside program).occur s element scope leave writes rule formed
      (source.imp_right fun ⟨held, kept, queued⟩ => ⟨held, kept.1, queued⟩) (anchored.mono fun _ held => ⟨held.1, held.2.1⟩) kept.1, fun apart =>
      (kept.2 apart).signalPending rfl fun named inside => by
        rw [List.mem_singleton.mp inside]
        exact source_unlooped apart source⟩
  compensate s scope activity trigger leave element at_ resumed source rolls anchored kept :=
    ⟨(runsFramed_occursAlongside program).compensate s scope activity trigger leave element at_ resumed
      (source.imp_right fun ⟨held, kept, queued⟩ => ⟨held, kept.1, queued⟩)
      (rolls.imp fun _ => Exists.imp fun _ => And.imp_right (And.imp_right (And.imp_right
        (Laws.State.RollsBack.imp fun _ => And.imp_right And.left)))) (anchored.mono fun _ held => ⟨held.1, held.2.1⟩) kept.1, fun apart =>
      (kept.2 apart).signalPending rfl fun named inside => by
        rw [List.mem_singleton.mp inside]
        exact source_unlooped apart source⟩
  throwCompensate s occurrence scope activity trigger leave formed begunFrom named unnamed kept :=
    ⟨(runsFramed_occursAlongside program).throwCompensate s occurrence scope activity trigger leave formed
      (begunFrom.imp fun _ => And.imp_right And.left) named unnamed kept.1, fun apart =>
      (kept.2 apart).signalPending rfl fun _ inside => absurd inside List.not_mem_nil⟩
  raise s raised occurrence formed raises kept :=
    ⟨(runsFramed_occursAlongside program).raise s raised occurrence formed
      (raises.imp fun _ => And.imp_right And.left) kept.1, fun apart =>
      (kept.2 apart).signalPending rfl fun _ inside => absurd inside List.not_mem_nil⟩
  enterCalled s call variables definition businessKey formed member begun role activity unowned kept :=
    ⟨(runsFramed_occursAlongside program).enterCalled s call variables definition businessKey formed member begun role activity
      unowned kept.1,
      fun apart => (kept.2 apart).enterCalled formed kept.1.owns program call variables definition businessKey
        (formed.owned.occurrenceScopes call member)⟩

/-- Dropping a record that owns no scope occurrence keeps the numbering beside the slot invariant. -/
theorem numbering_withoutRecord {below : Issue → Issue → Prop} {program : Program} (t : State) (id : OccurrenceId)
    (keyed : Laws.State.OccurrencesKeyed t.occurrenceMap) (unowned : ∀ entry ∈ t.scopes, entry.occurrence ≠ some id)
    (kept : Numbering below program t) : Numbering below program (State.withoutRecord t id) :=
  ⟨withoutRecord_carries keyed unowned kept.1, fun apart => (kept.2 apart).withoutRecord id⟩

/-- A queued begin that begins no instance names no reservation of a body's element in one of its instances' scope
occurrences, as the numbering of the queue it left holds: such a reservation is a staged instance it would continue as
(R-01). -/
theorem reservedApart_of_dequeued {below : Issue → Issue → Prop} {pick : Laws.Step.Pick} {program : Program} {queue s : State}
    {request : BeginRequest} (held : NumberedBy below program queue) (dequeued : Laws.Step.Dequeued pick program queue request s)
    (other : ∀ body, request.continuation ≠ .multiInstance body) :
    ReservedApart s request := by
  have queuedHere : Laws.State.Queued queue request := by
    rcases dequeued.queued with ⟨unit, found, _⟩ | ⟨unit, found, _⟩
    · exact .inl (List.mem_append_left _ (Laws.State.mem_values.mpr ⟨unit, found⟩))
    · exact .inr (List.mem_append_left _ (Laws.State.mem_values.mpr ⟨unit, found⟩))
  intro reserved inside named unbegun run member active element role
  rcases dequeued.queued with ⟨_, _, popped⟩ | ⟨_, _, popped⟩ <;> try rw [Laws.State.takeToken_eq] at popped
  all_goals
    subst popped
    obtain ⟨⟨-, -, body, on⟩, same⟩ := held.2.reserved request queuedHere run member active _ named reserved inside rfl element
      role unbegun
    exact other body (same.trans on)

/-- `Step`'s begin keeps the numbering: a fresh begin continues by its flows and names no reservation, a queued one
begins an instance or not as it continues, and its role is the step's program's (`roleOf`). -/
theorem numbered_begin {below : Issue → Issue → Prop} {program : Program} {s : State} {request : BeginRequest} {role : ActivationRole}
    {sourceType : String} (apart : IdsUnique program) (formed : WellFormed program s)
    (stands : Laws.Step.ScopeStands s request.scope) (admitted : Laws.Step.Admitted s request)
    (assigned : role = roleOf program request)
    (origin : Laws.Step.BeginOrigin .settle (Composed below) program s request) (kept : Numbering below program s)
    (nextAbove : ∀ o ∈ s.occurrences, ∀ index, s.issueNext ≤ index → below o.activation (.fresh s.issuing index)) :
    NumberedBy below program (s.beginOccurrence request role sourceType).1 := by
  rcases origin with ⟨flows, fresh, _⟩ | ⟨queue, held, dequeued, acting⟩
  · have other : ∀ body, request.continuation ≠ .multiInstance body := fun body same =>
      Laws.Step.flow_ne_multiInstance body (flows ▸ same)
    exact (kept.2 apart).beginOther formed stands.mem admitted (fun looping => assigned.trans (roleOf_other other looping)) other
      (fun _ _ named => by rw [fresh] at named; cases named)
  · by_cases instance_ : ∃ body, request.continuation = .multiInstance body
    · obtain ⟨body, on⟩ := instance_
      cases reserved : request.reserved with
      | none =>
        obtain ⟨entry, inside, named⟩ := stands
        exact NumberedBy.beginInstance formed kept.1.owns (List.mem_map.mpr ⟨entry, inside, named⟩)
          (assigned.trans (roleOf_instance on)) on (held.2.1.2 apart) nextAbove dequeued reserved
      | some id =>
        exact NumberedBy.beginRelease formed (held.2.1.2 apart) dequeued admitted reserved on
          (acting body id on reserved)
    · have other : ∀ body, request.continuation ≠ .multiInstance body := fun body same => instance_ ⟨body, same⟩
      exact (kept.2 apart).beginOther formed stands.mem admitted (fun looping => assigned.trans (roleOf_other other looping))
        other (reservedApart_of_dequeued (held.2.1.2 apart) dequeued other)

/-- A change that moves nothing the slot invariant and the numbering read keeps them. -/
theorem numbering_unmoved {below : Issue → Issue → Prop} {program : Program} {s t : State} (kept : Numbering below program s)
    (scopes : t.scopes = s.scopes) (occurrences : t.occurrences = s.occurrences) (slots : t.slots = s.slots)
    (signals : t.batchSignals = s.batchSignals) (tokens : t.batchTokens = s.batchTokens) (queuedSignals : t.queuedSignals = s.queuedSignals)
    (queuedTokens : t.queuedTokens = s.queuedTokens) : Numbering below program t :=
  ⟨kept.1.carry (.equal scopes occurrences (congrArg (·.multiInstances) slots)), fun apart => (kept.2 apart).unmoved scopes occurrences
    (congrArg (·.multiInstances) slots) (congrArg _ signals) (congrArg _ tokens) queuedSignals queuedTokens
    fun _ pending => .inl (Laws.Step.occurPending_kept (.of_eq signals tokens queuedSignals queuedTokens)
      (.same slots) pending)⟩

/-- The state operations the hooks apply keep the numbering and the continuations. -/
theorem framedNumbered_frameAlongside {below : Issue → Issue → Prop} (program : Program) : StoresAlongside program (FramedNumbered below program) :=
  Proofs.Frame.storesAlongside_both (numbering_frameAlongside program) (continued_stores program)

/-- Subscriptions' reservations and queued occurrences keep the numbering and the continuations. -/
theorem framedNumbered_occursAlongside {below : Issue → Issue → Prop} (program : Program) : OccursAlongside program (FramedNumbered below program) :=
  Proofs.Frame.occursAlongside_both (numbering_occursAlongside program) (continued_occursAlongside program)

/-- Dropping a record that owns no scope occurrence keeps the numbering and the continuations. -/
theorem framedNumbered_withoutRecord {below : Issue → Issue → Prop} {program : Program} (t : State) (id : OccurrenceId)
    (keyed : Laws.State.OccurrencesKeyed t.occurrenceMap) (unowned : ∀ entry ∈ t.scopes, entry.occurrence ≠ some id)
    (kept : FramedNumbered below program t) : FramedNumbered below program (State.withoutRecord t id) :=
  ⟨numbering_withoutRecord t id keyed unowned kept.1, kept.2.withoutRecord id⟩

/-- A change that moves nothing the numbering and the continuations read keeps them. -/
theorem framedNumbered_unmoved {below : Issue → Issue → Prop} {program : Program} {s t : State} (kept : FramedNumbered below program s)
    (scopes : t.scopes = s.scopes := by exact rfl) (occurrences : t.occurrences = s.occurrences := by exact rfl)
    (slots : t.slots = s.slots := by exact rfl) (signals : t.batchSignals = s.batchSignals := by exact rfl)
    (tokens : t.batchTokens = s.batchTokens := by exact rfl) (queuedSignals : t.queuedSignals = s.queuedSignals := by exact rfl)
    (queuedTokens : t.queuedTokens = s.queuedTokens := by exact rfl)
    (issued : Laws.State.OccurrenceGrows s t := by exact fun _ held => held) : FramedNumbered below program t :=
  ⟨numbering_unmoved kept.1 scopes occurrences slots signals tokens queuedSignals queuedTokens,
    kept.2.same issued occurrences (by simp only [Laws.State.allSignals, signals, queuedSignals])
      (by simp only [Laws.State.allQueuedTokens, tokens, queuedTokens])⟩

/-- `Step`'s begin keeps the numbering and the continuations beside the slot invariant. -/
theorem framedNumbered_begin {below : Issue → Issue → Prop} {program : Program} {s : State} {request : BeginRequest} {role : ActivationRole}
    {sourceType : String} (holds : Composed below program s) (stands : Laws.Step.ScopeStands s request.scope)
    (admitted : Laws.Step.Admitted s request) (assigned : role = roleOf program request)
    (origin : Laws.Step.BeginOrigin .settle (Composed below) program s request)
    (nextAbove : IdsUnique program →
      ∀ o ∈ s.occurrences, ∀ index, s.issueNext ≤ index → below o.activation (.fresh s.issuing index)) :
    FramedNumbered below program (s.beginOccurrence request role sourceType).1 :=
  ⟨⟨(runsFramed_stepAlongside _).begin s request role sourceType holds.1 stands admitted assigned
      (origin.free.mono fun _ held => ⟨held.1, held.2.1.1⟩) holds.2.1.1,
      fun apart => numbered_begin apart holds.1 stands admitted assigned origin holds.2.1 (nextAbove apart)⟩,
    (continued_stepAlongside _).begin s request role sourceType holds.1 stands admitted assigned
      (origin.free.mono fun _ held => ⟨held.1, held.2.2⟩) holds.2.2⟩

/-- Moving the running batch under a unit key keeps `Composed`. -/
theorem composed_queueBatch {below : Issue → Issue → Prop} {program : Program} {s : State} (unit : UnitKey)
    (grouped : Nat → Option UnitKey) (groups : Laws.Step.GroupsRoots s grouped) (queued : Laws.Step.GroupsQueued s grouped)
    (journalled : Laws.State.Journalled s unit) (holds : Composed below program s) :
    Composed below program (s.queueBatch unit grouped) :=
  ⟨Proofs.Step.phases.queueBatch _ _ unit grouped groups queued journalled holds.1,
    ⟨(runsFramed_stepAlongside _).queueBatch s unit grouped groups holds.1 holds.2.1.1,
      fun apart => (holds.2.1.2 apart).queueBatch unit grouped groups⟩,
    (continued_stepAlongside _).queueBatch s unit grouped groups holds.1 holds.2.2⟩

/-- The commit turns a settled closure's numbering in run order into the law's (`orderJournal_numbered`), and keeps
`WellFormed`, the slot invariant and the continuations. -/
theorem composed_runOrder {program : Program} {start s after : State} {log : RunLog}
    (holds : Composed (RunBelow log) program s) (counted : Laws.State.CountersFrom start s)
    (batches : s.batchSignals = [] ∧ s.batchTokens = [] ∧ s.batchIntents = [])
    (keys : ∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope)
    (made : orderJournal program.options.branchSchedule start (.ok (s, log)) = .ok after) :
    Composed Laws.MultiInstance.CommittedBelow program after :=
  ⟨Proofs.Step.phases.runOrder _ start s log holds.1 counted batches keys after made,
    ⟨(runsFramed_stepAlongside _).runOrder start s log holds.1 holds.2.1.1 counted batches keys after made,
      fun apart => orderJournal_numbered holds.1 counted batches keys (fun run member =>
        let ⟨o, present, named, _⟩ := (holds.2.1.1.framed run member).owned.body; ⟨o, present, named⟩)
        (fun run member => (holds.2.1.1.framed run member).uncalled) holds.2.2.occurrences holds.2.1.1.owns
        (holds.2.1.2 apart) made⟩,
    (continued_stepAlongside _).runOrder start s log holds.1 holds.2.2 counted batches keys after made⟩

/-- The completion pipeline's own phases keep `Composed`. -/
theorem composed_pipelinePhases {below : Issue → Issue → Prop} : Laws.Step.PipelinePhases (Composed below) :=
  have pipeline := runsFramed_pipelinePhases Proofs.Step.pipelinePhases
  have continued := continued_pipelinePhases Proofs.Step.pipelinePhases
  { startReserved := fun _ s occurrence sourceType holds member unnamed =>
      have started := pipeline.startReserved _ s occurrence sourceType ⟨holds.1, holds.2.1.1⟩ member unnamed
      ⟨started.1, ⟨started.2, fun apart => by
        rw [Laws.State.closeOwnItems_def]
        exact ((holds.2.1.2 apart).startReserved sourceType member unnamed.1).unmoved rfl rfl rfl rfl rfl rfl rfl
          fun _ pending => .inl pending⟩,
        (continued.startReserved _ s occurrence sourceType ⟨holds.1, holds.2.2⟩ member unnamed).2⟩
    removeOccurrence := fun _ le _ occurrence holds member free =>
      have removed := Proofs.Step.pipelinePhases.removeOccurrence _ le _ occurrence holds.1 member free
      ⟨⟨removed.1, (framedNumbered_frameAlongside _).removeOccurrence le framedNumbered_withoutRecord holds.1 holds.2⟩,
        removed.2⟩
    recordEnd := fun _ s key terminal holds =>
      have recorded := pipeline.recordEnd _ s key terminal ⟨holds.1, holds.2.1.1⟩
      ⟨recorded.1, ⟨recorded.2, fun apart => by
        rw [Laws.State.recordEnd_eq]
        exact (holds.2.1.2 apart).unmoved rfl rfl rfl rfl rfl rfl rfl fun _ pending => .inl pending⟩,
        (continued.recordEnd _ s key terminal ⟨holds.1, holds.2.2⟩).2⟩ }

/-- The registered Multi-Instance hooks issue no fewer keys than their before-state (`grown_alongside`), which
`Continued` reads through them (`enterBody_continued`, `behaveBody_continued`, `instanceCompleted_continued`). -/
theorem grown_keeps (s0 : State) :
    Proofs.Step.MultiInstanceKeeps fun program s => WellFormed program s ∧ Laws.State.OccurrenceGrows s0 s :=
  Proofs.Step.multiInstanceKeeps_of fun program =>
    multiInstanceOps_alongside (grown_alongside s0 program)
      (fun _ dueMs element scope body formed _ _ _ _ _ kept => kept.trans
        (Laws.State.openInstanceJob_staged formed.issuer formed.activations dueMs element scope body).2.2.1)
      (fun _ dueMs element scope body formed _ _ _ _ _ kept => kept.trans
        (Laws.State.openInstanceAfterJob_grows formed.issuer dueMs element scope body))
      (Proofs.Step.registeredOps_wellFormed.multiInstance program)

/-- `Hooks.behaveBody` issues no fewer keys than the state it runs on, as `grown_keeps` reads it. -/
theorem behaveBody_grown (s0 : State) {ctx : Ctx} {header : Header} {envelope : Envelope} {loop : MultiInstance}
    {occurrence : Occurrence} {scope : ScopeOccurrenceId} {begunState entered state after : State}
    (looped : LoopOf ctx.program header.id loop)
    (entry : Feature.MultiInstance.enterBody ctx header envelope loop occurrence begunState = .ok (entered, some scope))
    (holds : WellFormed ctx.program state ∧ Laws.State.OccurrenceGrows s0 state) (member : occurrence ∈ state.occurrences)
    (begun : occurrence.begun = true) (frame : Laws.Step.BeginFrame entered state)
    (unrun : ∀ run ∈ begunState.slots.multiInstances, run.occurrence ≠ occurrence.id)
    (ran : Feature.MultiInstance.behaveBody ctx header envelope loop occurrence scope state = .ok after) :
    Laws.State.OccurrenceGrows s0 after :=
  (MultiInstance.behaveBody_keeps (multiInstanceOps_alongside (grown_alongside s0 ctx.program)
      (fun _ dueMs element scope body formed _ _ _ _ _ kept => kept.trans
        (Laws.State.openInstanceJob_staged formed.issuer formed.activations dueMs element scope body).2.2.1)
      (fun _ dueMs element scope body formed _ _ _ _ _ kept => kept.trans
        (Laws.State.openInstanceAfterJob_grows formed.issuer dueMs element scope body))
      (Proofs.Step.registeredOps_wellFormed.multiInstance ctx.program)) looped entry holds member begun frame.scopes
    (congrArg (·.multiInstances) frame.slots) unrun ran).2

/-- The registered Multi-Instance hooks keep `Composed`: `Framed` by `multiInstanceKeeps_framed`, and the numbering by
what `Kernel.Proofs.MultiInstance.Instances` proves each hook keeps, reading the slot invariant's ownership after each
step it takes off `RunsFramed`, for a relation `below` that orders the issuer's fresh activations by index, as staged
instances are numbered (R-01). -/
theorem multiInstanceKeeps_composed {below : Issue → Issue → Prop}
    (fresh : ∀ unit i j, i < j → below (.fresh unit i) (.fresh unit j)) : Proofs.Step.MultiInstanceKeeps (Composed below) where
  enter ctx header envelope loop occurrence state after result holds member begun body named looped newest unrun ran :=
    have framed := multiInstanceKeeps_framed.enter ctx header envelope loop occurrence state after result
      ⟨holds.1, holds.2.1.1⟩ member begun body named looped newest unrun ran
    ⟨framed.1, ⟨framed.2, fun apart => numbered_enterBody holds.1 holds.2.1.1.owns (holds.2.1.2 apart) member ran⟩,
      enterBody_continued holds.2.2
        ((grown_keeps state).enter ctx header envelope loop occurrence state after result
          ⟨holds.1, fun _ issued => issued⟩ member begun body named looped newest unrun ran).2 ran⟩
  behave ctx header envelope loop occurrence run begunState entered state after holds member begun body named looped
      begunHolds begunMember newest unrun entry frame ran :=
    have framed := multiInstanceKeeps_framed.behave ctx header envelope loop occurrence run begunState entered state after
      ⟨holds.1, holds.2.1.1⟩ member begun body named looped ⟨begunHolds.1, begunHolds.2.1.1⟩ begunMember newest unrun
      entry frame ran
    ⟨framed.1, ⟨framed.2, fun apart => numbered_behaveBody (Proofs.Step.registeredOps_wellFormed.multiInstance ctx.program)
      holds.1 holds.2.1.1.owns (holds.2.1.2 apart) member begun looped unrun entry frame fresh ran⟩,
      behaveBody_continued Proofs.Step.registeredOps_wellFormed.multiInstance holds.1 holds.2.2
        (behaveBody_grown state looped entry ⟨holds.1, fun _ issued => issued⟩ member begun frame unrun ran) member begun entry
        frame ran⟩
  completeBody ctx header envelope loop occurrence state after holds member ran :=
    have framed := multiInstanceKeeps_framed.completeBody ctx header envelope loop occurrence state after
      ⟨holds.1, holds.2.1.1⟩ member ran
    ⟨framed.1, ⟨framed.2, fun apart => numbered_completeBody (holds.2.1.2 apart) ran⟩, completeBody_continued holds.2.2 ran⟩
  instanceCompleted ctx body occurrence writes state after holds stands ran :=
    have framed := multiInstanceKeeps_framed.instanceCompleted ctx body occurrence writes state after
      ⟨holds.1, holds.2.1.1⟩ stands ran
    ⟨framed.1, ⟨framed.2, fun apart => numbered_instanceCompleted
      (Proofs.Step.registeredOps_wellFormed.multiInstance ctx.program) holds.1 holds.2.1.1.owns (holds.2.1.2 apart) stands
      (fun _ _ _ _ member slot fits => (leftWith_framed holds.1 holds.2.1.1 member slot fits).owns)
      (fun run member loop looped parallel => ((holds.2.1.1.framed run member).shaped loop looped).2.1 parallel)
      fresh ran⟩,
      instanceCompleted_continued Proofs.Step.registeredOps_wellFormed.multiInstance holds.1 holds.2.2
        ((grown_keeps state).instanceCompleted ctx body occurrence writes state after ⟨holds.1, fun _ issued => issued⟩
          stands ran).2 stands ran⟩

/-- The registered hooks keep `Composed`, for a relation `below` that orders the issuer's fresh activations by index. -/
theorem composed_contract {below : Issue → Issue → Prop}
    (fresh : ∀ unit i j, i < j → below (.fresh unit i) (.fresh unit j)) :
    Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites (Composed below) :=
  Proofs.Step.registered_contract_of
    (featureOps_frame Proofs.Step.registeredOps_wellFormed.toFeatureOps
      (fun program => (framedNumbered_frameAlongside program).toFrameAlongside) framedNumbered_occursAlongside)
    (multiInstanceKeeps_composed fresh)
    (compensationKeeps_frame Proofs.Step.registeredOps_wellFormed framedNumbered_frameAlongside
      framedNumbered_occursAlongside)
    Proofs.State.stateFacts

/-- Clearing an input's journal, intents, draft and writes keeps `Composed`. -/
theorem composed_reset {below : Issue → Issue → Prop} {program : Program} {s : State} (holds : Composed below program s) (committed : Laws.State.Committed s) :
    Composed below program { s with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := s.nextOrder } :=
  ⟨Laws.State.reset_wellFormed holds.1 committed, ⟨holds.2.1.1.carry (.equal rfl rfl rfl), fun apart =>
    (holds.2.1.2 apart).unmoved rfl rfl rfl rfl rfl rfl rfl fun _ pending => .inl pending⟩,
    holds.2.2.same (fun _ issued => issued) rfl rfl rfl⟩

/-- A start's fresh instance keeps `Composed`. -/
theorem composed_initial {below : Issue → Issue → Prop} (program : Program) (instanceId : String) (variables : List (String × Value))
    (businessKey : Option String) :
    Composed below program (State.initial instanceId variables businessKey) :=
  have framed := framed_initial program instanceId variables businessKey
  ⟨framed.1, ⟨framed.2, fun _ => numbered_initial program instanceId variables businessKey⟩,
    continued_initial instanceId variables businessKey⟩

/-! ## The numbering in run order along the closure

The numbering rides the log-aware walk of `Kernel.Proofs.MultiInstance.Begins` (`RidesLog`): a begin issues after every
activation the closure made, which `BeginsKept` places in run order (`beginsKept_nextAbove`), and a conclusion records
its unit after every unit that made a pending activation (`sided_conclude`). -/

/-- `BeginsKept` of a micro-step's snapshot of the transitions, its run log and its unit beside `WellFormed`, and the
numbering in run order under that log (`RunBelow`) with the slot invariant and the continuations. -/
abbrev Sided (T : TreeMap UnitKey Transition compare) (log : RunLog) (unit : UnitKey) (program : Program)
    (s : State) : Prop :=
  WellFormed program s ∧ (BeginsKept program T log unit s ∧ FramedNumbered (RunBelow log) program s)

/-- Under `BeginsKept` an issue at or above the running unit's next index lies `RunBelow` every occurrence's activation
(`ranBefore_next`). -/
theorem beginsKept_nextAbove {program : Program} {T : TreeMap UnitKey Transition compare} {log : RunLog}
    {unit : UnitKey} {s : State} (formed : WellFormed program s) (kept : BeginsKept program T log unit s)
    (apart : IdsUnique program) :
    ∀ o ∈ s.occurrences, ∀ index, s.issueNext ≤ index → RunBelow log o.activation (.fresh s.issuing index) := by
  obtain ⟨unlooped, issuing, frame⟩ := kept apart
  have framed : LogFrame log s.issuing s.transitions := by
    rw [issuing, unlooped.transitions]
    exact frame
  exact fun o oIn index above => ⟨committedBelow_fresh _ _ _, ranBefore_next formed framed oIn above⟩

/-- The phases a micro-step's body runs keep `Sided` under `Step.settle`'s order, whose order of a body's queued
instance begins the numbering reads (`NumberedBy.beginInstance`): `BeginsKept` beside `WellFormed` by its own phases,
and the numbering, the slot invariant and the continuations by what each operation keeps, a begin issuing above every
activation (`beginsKept_nextAbove`). -/
theorem sided_bodyPhases (T : TreeMap UnitKey Transition compare) (log : RunLog) (unit : UnitKey) :
    Laws.Step.BodyPhases (Sided T log unit) .settle where
  clock _ s atMs holds := ⟨((beginsKept_phases T log unit).clock _ s atMs ⟨holds.1, holds.2.1⟩).1,
    ((beginsKept_phases T log unit).clock _ s atMs ⟨holds.1, holds.2.1⟩).2, framedNumbered_unmoved holds.2.2⟩
  offered _ s count holds := ⟨((beginsKept_phases T log unit).offered _ s count ⟨holds.1, holds.2.1⟩).1,
    ((beginsKept_phases T log unit).offered _ s count ⟨holds.1, holds.2.1⟩).2, framedNumbered_unmoved holds.2.2⟩
  issuer _ _ holds := holds.1.issuer
  dequeue _ s signals holds fewer :=
    have left := (beginsKept_phases T log unit).dequeue _ s signals ⟨holds.1, holds.2.1⟩ fewer
    ⟨left.1, left.2, ⟨(runsFramed_stepAlongside _).dequeue s signals holds.1 fewer.sublist holds.2.2.1.1,
      fun apart => (holds.2.2.1.2 apart).dequeue fewer.sublist (.refl _)⟩,
      (continued_stepAlongside _).dequeue s signals holds.1 fewer.sublist holds.2.2.2⟩
  unqueue _ s queued issuer holds :=
    have left := (beginsKept_phases T log unit).unqueue _ s queued issuer ⟨holds.1, holds.2.1⟩
    ⟨left.1, left.2, ⟨(runsFramed_stepAlongside _).unqueue s queued holds.1 holds.2.2.1.1,
      fun apart => (holds.2.2.1.2 apart).unqueue queued⟩, (continued_stepAlongside _).unqueue s queued holds.1 holds.2.2.2⟩
  untoken _ s queued issuer holds :=
    have left := (beginsKept_phases T log unit).untoken _ s queued issuer ⟨holds.1, holds.2.1⟩
    ⟨left.1, left.2, ⟨(runsFramed_stepAlongside _).untoken s queued issuer holds.1 holds.2.2.1.1,
      fun apart => (holds.2.2.1.2 apart).untoken queued⟩, (continued_stepAlongside _).untoken s queued issuer holds.1 holds.2.2.2⟩
  queueWrite _ s scope writes rule holds :=
    have left := (beginsKept_phases T log unit).queueWrite _ s scope writes rule ⟨holds.1, holds.2.1⟩
    ⟨left.1, left.2, (framedNumbered_frameAlongside _).signal holds.2.2 _⟩
  queueRemove _ s scope names holds :=
    have left := (beginsKept_phases T log unit).queueRemove _ s scope names ⟨holds.1, holds.2.1⟩
    ⟨left.1, left.2, (framedNumbered_frameAlongside _).signal holds.2.2 _⟩
  queueRelease _ s occurrence holds :=
    have left := (beginsKept_phases T log unit).queueRelease _ s occurrence ⟨holds.1, holds.2.1⟩
    ⟨left.1, left.2, (framedNumbered_frameAlongside _).signal holds.2.2 _⟩
  takeHeld _ s id holds :=
    have left := (beginsKept_phases T log unit).takeHeld _ s id ⟨holds.1, holds.2.1⟩
    ⟨left.1, left.2, (framedNumbered_frameAlongside _).takeHeld holds.2.2 id⟩
  recordActivation _ s occurrence holds :=
    have left := (beginsKept_phases T log unit).recordActivation _ s occurrence ⟨holds.1, holds.2.1⟩
    ⟨left.1, left.2, (framedNumbered_frameAlongside _).recordActivation holds.2.2 occurrence⟩
  fireUntimed _ _ key fired holds := Proofs.Step.phases.fireUntimed _ _ key fired holds.1
  ownsListed _ _ id holds := Proofs.Step.phases.ownsListed _ _ id holds.1
  endRecorded _ _ status failure holds := Proofs.Step.phases.endRecorded _ _ status failure holds.1
  admittedSignal _ _ request rest holds := Proofs.Step.phases.admittedSignal _ _ request rest holds.1
  admittedToken _ _ request rest holds := Proofs.Step.phases.admittedToken _ _ request rest holds.1
  completeQueued _ _ id leave writes rule holds := Proofs.Step.phases.completeQueued _ _ id leave writes rule holds.1
  resumable _ _ scope activity trigger leave resume rest holds :=
    Proofs.Step.phases.resumable _ _ scope activity trigger leave resume rest holds.1
  raisable _ _ raised origin rest holds := Proofs.Step.phases.raisable _ _ raised origin rest holds.1
  housed _ _ occurrence holds := Proofs.Step.phases.housed _ _ occurrence holds.1
  issued _ _ occurrence holds := Proofs.Step.phases.issued _ _ occurrence holds.1
  keyed _ _ holds := Proofs.Step.phases.keyed _ _ holds.1
  bodied _ _ occurrence holds := Proofs.Step.phases.bodied _ _ occurrence holds.1
  newest _ _ request role sourceType holds := Proofs.Step.phases.newest _ _ request role sourceType holds.1
  unrun _ _ request role sourceType holds := Proofs.Step.phases.unrun _ _ request role sourceType holds.1
  unowned _ _ request role sourceType holds := Proofs.Step.phases.unowned _ _ request role sourceType holds.1
  parkedBegun _ _ waiting occurrence holds := Proofs.Step.phases.parkedBegun _ _ waiting occurrence holds.1
  endInstance _ le s status failure holds recorded := by
    have left := (beginsKept_phases T log unit).endInstance _ le s status failure ⟨holds.1, holds.2.1⟩ recorded
    refine ⟨left.1, left.2, ?_⟩
    rw [Laws.Step.endInstance_eq]
    exact framedNumbered_unmoved ((framedNumbered_frameAlongside _).clearInside le s State.root [] holds.1 holds.1.rooted.1
      (fun _ _ none => by cases none) holds.2.2)
  begin _ s request role sourceType holds stands admitted roled bodied assigned origin :=
    have begun := (beginsKept_phases T log unit).begin _ _ request role sourceType ⟨holds.1, holds.2.1⟩ stands admitted roled bodied assigned
      (origin.free.mono fun _ held => ⟨held.1, held.2.1⟩)
    ⟨⟨begun.1.1, begun.1.2, framedNumbered_begin ⟨holds.1, holds.2.2⟩ stands admitted assigned
      (origin.mono fun _ held => ⟨held.1, held.2.2⟩) (beginsKept_nextAbove holds.1 holds.2.1)⟩, begun.2⟩
  reserve _ s element scope holds stands pending popped :=
    have reserved := (beginsKept_phases T log unit).reserve _ _ element scope ⟨holds.1, holds.2.1⟩ stands
      (pending.imp fun _ => And.imp_left fun held => ⟨held.1, held.2.1⟩)
      (popped.imp fun _ => Exists.imp fun _ => Exists.imp fun _ queued => queued.imp fun _ held => ⟨held.1, held.2.1⟩)
    ⟨⟨reserved.1.1, reserved.1.2, (framedNumbered_frameAlongside _).reserve s element scope holds.1 stands
      (pending.imp fun _ => And.imp_left fun held => held.2.2)
      (popped.imp fun _ => Exists.imp fun _ => Exists.imp fun _ queued => queued.imp fun _ held => ⟨held.1, held.2.2⟩)
      holds.2.2⟩, reserved.2⟩
  cancel _ le s id holds popped :=
    have left := (beginsKept_phases T log unit).cancel _ le _ id ⟨holds.1, holds.2.1⟩
      (popped.imp fun _ held => ⟨held.1, held.2.1⟩)
    ⟨left.1, left.2, (framedNumbered_frameAlongside _).cancelOccurrence le framedNumbered_withoutRecord
      (fun _ _ _ kept => framedNumbered_unmoved kept) holds.1 holds.2.2⟩

/-- Multi-Instance hooks that keep two properties beside `WellFormed` keep them together. -/
theorem multiInstanceKeeps_both {A B : Program → State → Prop}
    (a : Proofs.Step.MultiInstanceKeeps fun program s => WellFormed program s ∧ A program s)
    (b : Proofs.Step.MultiInstanceKeeps fun program s => WellFormed program s ∧ B program s) :
    Proofs.Step.MultiInstanceKeeps fun program s => WellFormed program s ∧ (A program s ∧ B program s) where
  enter ctx header envelope loop occurrence state after result holds member begun body named looped newest unrun ran :=
    have left := a.enter ctx header envelope loop occurrence state after result ⟨holds.1, holds.2.1⟩ member begun body
      named looped newest unrun ran
    ⟨left.1, left.2, (b.enter ctx header envelope loop occurrence state after result ⟨holds.1, holds.2.2⟩ member begun
      body named looped newest unrun ran).2⟩
  behave ctx header envelope loop occurrence run begunState entered state after holds member begun body named looped
      begunHolds begunMember newest unrun entry frame ran :=
    have left := a.behave ctx header envelope loop occurrence run begunState entered state after ⟨holds.1, holds.2.1⟩
      member begun body named looped ⟨begunHolds.1, begunHolds.2.1⟩ begunMember newest unrun entry frame ran
    ⟨left.1, left.2, (b.behave ctx header envelope loop occurrence run begunState entered state after
      ⟨holds.1, holds.2.2⟩ member begun body named looped ⟨begunHolds.1, begunHolds.2.2⟩ begunMember newest unrun entry
      frame ran).2⟩
  completeBody ctx header envelope loop occurrence state after holds member ran :=
    have left := a.completeBody ctx header envelope loop occurrence state after ⟨holds.1, holds.2.1⟩ member ran
    ⟨left.1, left.2, (b.completeBody ctx header envelope loop occurrence state after ⟨holds.1, holds.2.2⟩ member ran).2⟩
  instanceCompleted ctx body occurrence writes state after holds stands ran :=
    have left := a.instanceCompleted ctx body occurrence writes state after ⟨holds.1, holds.2.1⟩ stands ran
    ⟨left.1, left.2, (b.instanceCompleted ctx body occurrence writes state after ⟨holds.1, holds.2.2⟩ stands ran).2⟩

/-- The registered hooks keep `Sided`. -/
theorem sided_contract (T : TreeMap UnitKey Transition compare) (log : RunLog) (unit : UnitKey) :
    Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites (Sided T log unit) :=
  Proofs.Step.registered_contract_of
    (featureOps_frame Proofs.Step.registeredOps_wellFormed.toFeatureOps
      (fun program => Proofs.Frame.frameAlongside_both (beginsKept_alongside program T log unit).toFrameAlongside
        (framedNumbered_frameAlongside program).toFrameAlongside)
      fun program => Proofs.Frame.occursAlongside_both (beginsKept_occursAlongside program T log unit)
        (framedNumbered_occursAlongside program))
    (multiInstanceKeeps_both
      (Proofs.Step.multiInstanceKeeps_of fun program =>
        multiInstanceOps_alongside (beginsKept_alongside program T log unit)
          ((beginsKept_alongside program T log unit).toFrameAlongside.stages
            (beginsKept_occursAlongside program T log unit))
          ((beginsKept_alongside program T log unit).toFrameAlongside.stands
            (beginsKept_occursAlongside program T log unit))
          (Proofs.Step.registeredOps_wellFormed.multiInstance program))
      (multiInstanceKeeps_composed runBelow_fresh))
    (compensationKeeps_frame Proofs.Step.registeredOps_wellFormed
      (fun program => Proofs.Frame.storesAlongside_both (beginsKept_stores program T log unit)
        (framedNumbered_frameAlongside program))
      fun program => Proofs.Frame.occursAlongside_both (beginsKept_occursAlongside program T log unit)
        (framedNumbered_occursAlongside program))
    Proofs.State.stateFacts

/-- A micro-step's conclusion keeps the numbering under the run log that records its unit: its hooks keep `Sided`,
under which every pending activation is the unit's or of a unit that ran (`activation_logged`), so recording the unit
keeps their order (`NumberedBy.record`); moving the batches and the issuer keeps the rest. -/
theorem sided_conclude {ctx : Ctx} {log : RunLog} {unit : UnitKey} {cause : Cause} {element : Option ElementId}
    {owner : ScopeOccurrenceId} {before mid after : State} (holds : Sided before.transitions log unit ctx.program mid)
    (framed : Laws.Step.Framed WellFormed { before with issuing := unit, issueNext := 0 } ctx.program mid)
    (unrun : before.transitions.contains unit = false)
    (order : IdsUnique ctx.program → LogOrder ctx.program log before.transitions)
    (formedAfter : WellFormed ctx.program after)
    (ran : Step.conclude Registry.hooks ctx unit cause element owner mid = .ok after) :
    Composed (RunBelow (log.record unit)) ctx.program after := by
  obtain ⟨-, ⟨transitions, -⟩, -⟩ := framed
  obtain ⟨notified, written, grouped, rest⟩ := Laws.Step.conclude_ok ran
  obtain ⟨notifying, writing, ⟨groups, queued⟩, made⟩ := rest
  subst made
  have fresh : mid.transitions.contains unit = false := by rw [transitions]; exact unrun
  let transition : Transition := ⟨cause, element, owner, mid.draft.started, mid.draft.ended, mid.draft.ready,
    mid.draft.activated, mid.draft.instances⟩
  have journalled : Sided (mid.transitions.insert unit transition) log unit ctx.program
      { mid with transitions := mid.transitions.insert unit transition, offerRounds := mid.offerCounted unit, draft := {}, writes := [] } :=
    ⟨Proofs.Step.phases.journal _ mid unit transition holds.1 (Laws.State.getElem?_of_contains fresh)
      (by simp [transition]) (by simp [transition]), holds.2.1.journal transition (Laws.State.getElem?_of_contains fresh),
      framedNumbered_unmoved holds.2.2⟩
  have kept := writing.keeps (P := Sided (mid.transitions.insert unit transition) log unit ctx.program)
    (fun _ wrote => (sided_contract _ log unit).written _ _ _ _ (Laws.Step.foldlM_keeps
      (inv := Sided (mid.transitions.insert unit transition) log unit)
      (fun _ _ _ kept ran => (sided_contract _ _ _).cancelled _ _ _ _ kept ran) _ _ _ journalled notifying) wrote)
    fun _ _ kept => (sided_bodyPhases _ log unit).queueRelease _ _ _ kept
  have recorded : FramedNumbered (RunBelow (log.record unit)) ctx.program written :=
    ⟨⟨kept.2.2.1.1, fun apart => by
      obtain ⟨settled, issuing, frame⟩ := kept.2.1 apart
      have logFrame : LogFrame log written.issuing written.transitions := by
        rw [issuing, settled.transitions]
        exact frame
      exact (kept.2.2.1.2 apart).record frame.running (order apart).bounded fun o oIn other index pending =>
        (activation_logged kept.1 logFrame oIn other index pending).imp_left (·.trans issuing)⟩, kept.2.2.2⟩
  exact ⟨formedAfter, framedNumbered_unmoved (composed_queueBatch unit grouped groups queued
    (Proofs.Step.registered_framing.journalled journalled.1 notifying writing) ⟨kept.1, recorded⟩).2⟩

/-- The numbering in run order rides the log-aware walk beside `BeginsKept` under the registered hooks. -/
theorem composed_ridesLog : RidesLog Registry.hooks Proofs.Step.registeredWrites (fun log => Composed (RunBelow log)) Sided where
  contract := sided_contract
  phases := sided_bodyPhases
  pipeline T log unit := Proofs.Frame.pipelinePhases_both
    (beginsKept_pipelinePhases Proofs.Step.pipelinePhases T log unit) composed_pipelinePhases
  kept _ _ _ _ _ held := ⟨held.1, held.2.1⟩
  clock _ _ s atMs held := ⟨Proofs.Step.phases.clock _ s atMs held.1, framedNumbered_unmoved held.2⟩
  unreport _ _ s held := ⟨Proofs.Step.phases.unreport _ s held.1, framedNumbered_unmoved held.2⟩
  enter _ _ _ _ held entered := ⟨entered.1, entered.2, framedNumbered_unmoved held.2⟩
  conclude _ _ _ _ _ _ _ _ _ holds framed unrun order formedAfter ran :=
    sided_conclude holds framed unrun order formedAfter ran

/-- A state whose issue table is empty holds only committed activations, which every run order places as the law
does. -/
theorem composed_runBelow {program : Program} {s : State} {log : RunLog}
    (holds : Composed Laws.MultiInstance.CommittedBelow program s) (empty : s.issued = ∅) :
    Composed (RunBelow log) program s :=
  ⟨holds.1, ⟨holds.2.1.1, fun apart => (holds.2.1.2 apart).imp fun earlier present _ _ below => ⟨below, by
    cases pending : earlier.activation with
    | committed _ => trivial
    | fresh _ _ =>
      have tabled := pending_tabled holds.1 present pending
      rw [empty] at tabled
      simp at tabled⟩⟩, holds.2.2⟩

/-- A committed input on a running instance keeps `Composed` under the registered hooks, from a well-formed committed
state that keeps the lane's slot invariant: the closure settles with the numbering in run order, which the commit
turns into the law's (`composed_runOrder`). -/
theorem composed_stepKeeps {program : Program} {input : Input} {before after : State}
    (rest : Laws.Step.AtRest Registry.hooks program before) (runs : RunsFormed program before)
    (ran : Step.step Registry.hooks program (some before) input = .ok after) :
    Composed Laws.MultiInstance.CommittedBelow program after ∧ Laws.State.Committed after := by
  obtain ⟨formed, committed, rested⟩ := rest
  obtain ⟨_, _, ⟨-, kept⟩, more⟩ := logged_running beginsKept_contract beginsKept_phases
    (Proofs.Step.registered_contract Proofs.Step.registeredOps_wellFormed Proofs.State.stateFacts)
    Proofs.Step.phases.toClosurePhases Proofs.Step.pipelinePhases Proofs.Step.registered_framing Proofs.State.stateFacts
    composed_ridesLog Proofs.Step.registered_keysAux (fun _ _ _ held => held.1)
    (fun _ _ formed keys => ⟨formed, .refl _, keys⟩) queued_unbatched ⟨formed, committed, rested⟩
    (fun _ => runs.unbegun) (fun _ => runs.queued.occurs)
    (composed_runBelow (composed_reset ⟨formed, ⟨runs.framed, fun _ => runs.numbered⟩, runs.continued⟩ committed)
      committed.issued) ran
  obtain ⟨related, unbatched, tracked, settled⟩ := more
  obtain ⟨issuer, made⟩ := settled
  exact ⟨composed_runOrder kept related.2.1 unbatched (related.2.2) made,
    Laws.Step.orderJournal_committed made related.1 related.2.1 unbatched related.2.2 tracked issuer⟩

/-- A committed start makes a `Composed` state under the registered hooks. -/
theorem composed_start {program : Program} {input : Input} {after : State}
    (ran : Step.step Registry.hooks program none input = .ok after) :
    Composed Laws.MultiInstance.CommittedBelow program after ∧ Laws.State.Committed after := by
  obtain ⟨_, _, ⟨-, kept⟩, more⟩ := logged_start beginsKept_contract beginsKept_phases
    (Proofs.Step.registered_contract Proofs.Step.registeredOps_wellFormed Proofs.State.stateFacts)
    Proofs.Step.phases.toClosurePhases Proofs.Step.pipelinePhases Proofs.Step.registered_framing Proofs.State.stateFacts
    composed_ridesLog Proofs.Step.registered_keysAux (fun _ _ _ held => held.1)
    (fun _ _ formed keys => ⟨formed, .refl _, keys⟩) queued_unbatched Proofs.Step.initial_wellFormed
    Proofs.State.initial_between (fun program instanceId variables businessKey =>
      composed_queueBatch _ _ (Laws.Step.groupsRoots_none _) (Laws.Step.groupsQueued_initial _ _ _) (Laws.State.Journalled.seed _) (composed_initial program instanceId variables businessKey))
    ran
  obtain ⟨related, unbatched, tracked, settled⟩ := more
  obtain ⟨issuer, made⟩ := settled
  exact ⟨composed_runOrder kept related.2.1 unbatched (related.2.2) made,
    Laws.Step.orderJournal_committed made related.1 related.2.1 unbatched related.2.2 tracked issuer⟩

/-- The registered hooks keep the numbering: the numbering lane's supply. -/
theorem registered_numberingKept : NumberingKept Registry.hooks :=
  ⟨fun _ _ _ _ apart rest runs ran => (composed_stepKeeps rest runs ran).1.2.1.2 apart,
    fun _ _ _ apart ran => (composed_start ran).1.2.1.2 apart⟩

/-! ## The lane's statements -/

/-- The registered hooks keep every running body's instances `Apart`. -/
theorem registered_instancesApart :
    InstancesApart Registry.hooks := fun _ _ _ run ⟨⟨formed, committed, rested⟩, runs, _, ran⟩ member =>
  have after := (framed_stepKeeps ⟨formed, runs.framed⟩ committed rested ran).1
  owned_apart after.1 (after.2.framed run member).owned

/-- The registered hooks keep the lane's slot invariant through a committed input. -/
theorem registered_runsFormed {program : Program} {input : Input}
    {before after : State} (apart : IdsUnique program) (rest : Laws.Step.AtRest Registry.hooks program before)
    (runs : RunsFormed program before) (ran : Step.step Registry.hooks program (some before) input = .ok after) :
    (WellFormed program after ∧ RunsFormed program after) ∧ Laws.State.Committed after ∧ Laws.Step.Rested Registry.hooks program after :=
  have framed := framed_stepKeeps ⟨rest.formed, runs.framed⟩ rest.committed rest.rested ran
  ⟨⟨framed.1.1, framed.1.2.formed framed.1.1 (registered_numberingKept.step _ _ _ _ apart rest runs ran)
    (registered_unbegunKept.step _ _ _ _ apart rest runs.unbegun runs.queued.occurs ran)
    (composed_stepKeeps rest runs ran).1.2.2⟩, framed.2⟩

/-- A committed start keeps the lane's slot invariant under the registered hooks. -/
theorem registered_runsFormedAtStart : RunsFormedAtStart Registry.hooks :=
    fun _ _ _ apart ran =>
  have framed := (framed_start ran).1
  framed.2.formed framed.1 (registered_numberingKept.start _ _ _ apart ran)
    (registered_unbegunKept.start _ _ _ apart ran) (composed_start ran).1.2.2

/-- Every instance a committed population run holds keeps the lane's slot invariant under the registered hooks. -/
theorem registered_runsFormedInPopulation :
    RunsFormedInPopulation Registry.hooks := fun _ _ _ ran member inside =>
  (Laws.Population.runStimuli_held
    (good := fun program s => (Framed program s ∧ (IdsUnique program → RunsFormed program s)) ∧ Laws.State.Committed s ∧
      Laws.Step.Rested Registry.hooks program s)
    ⟨fun _ _ _ _ holds stepped => ⟨⟨(framed_stepKeeps holds.1.1 holds.2.1 holds.2.2 stepped).1, fun apart =>
      (registered_runsFormed apart ⟨holds.1.1.1, holds.2.1, holds.2.2⟩ (holds.1.2 apart) stepped).1.2⟩,
        (framed_stepKeeps holds.1.1 holds.2.1 holds.2.2 stepped).2⟩,
      fun _ _ _ ran => ⟨⟨(framed_start ran).1, fun apart => registered_runsFormedAtStart _ _ _ apart ran⟩,
        (framed_start ran).2⟩⟩
    ran member inside).1.2

/-- Every running body after a committed input is `Shaped` by its loop under the registered hooks. -/
theorem registered_runsShaped : RunsShaped Registry.hooks :=
  fun _ _ _ run loop apart ⟨rest, runs, _, ran⟩ member looped =>
    ((registered_runsFormed apart rest runs ran).1.2.formed run member).shaped loop looped

/-- Within a committed input's journal the instances of a Multi-Instance element begin in generation order under the
registered hooks and `declarationDepthFirst`. -/
theorem registered_beginOrder : BeginOrder Registry.hooks :=
    fun _ _ _ _ _ processInstance apart depthFirst ⟨rest, runs, _, ran⟩ looped =>
  beginsInOrder_of beginsKept_contract beginsKept_phases (beginsKept_pipelinePhases Proofs.Step.pipelinePhases)
    (Proofs.Step.registered_contract Proofs.Step.registeredOps_wellFormed Proofs.State.stateFacts)
    Proofs.Step.phases.toClosurePhases Proofs.Step.pipelinePhases Proofs.Step.registered_framing Proofs.State.stateFacts
    Proofs.Step.registered_keysAux (fun _ _ _ held => held.1) (fun _ _ formed keys => ⟨formed, .refl _, keys⟩)
    queued_unbatched processInstance apart rest runs.unbegun runs.queued.occurs ran looped
    depthFirst fun _ _ _ held => held.2.1

/-- **One body's instances begun in one closure are numbered in item order on every schedule** (KD5): under
`orderInvariant`, in every state the closure relation reaches from a closure's start under the registered hooks,
whichever enabled unit ran at each step, of two pending instances of one running body the one in the earlier slot is
numbered below the other by the commit's renaming, so by the commit of a complete run (`renamed_instances`), from
`Framed`, which the registered hooks and `Step`'s phases keep whichever unit runs, and the counters
`Proofs.State.KeysAux` carries. It reads no journal: under `orderInvariant` the journal lists transitions in the
schedule's run order, and the order-invariant observation compares its start facts as a multiset
(`Concurrency.Alike.started`), so `BeginOrder`, which reads journal order, stays a `declarationDepthFirst` statement.
An instance is stated as `Laws.MultiInstance.numbered_of_placed` states it, an occurrence of the body's element under
the element role continuing into the body; that every occurrence continuing into the body in an active slot's scope
occurrence is one is `BeginsQueued.continued`, carried beside clauses that read the queues in `Step.settle`'s order. -/
theorem reaches_instancesNumbered {ctx : Ctx} {d' : Option UnitKey} {log log' : RunLog} {start state after : State}
    (invariant : ctx.program.options.branchSchedule = .orderInvariant)
    (reach : Concurrency.Reaches Registry.hooks ctx none log state d' log' after) (framed : Framed ctx.program state)
    (keys : Proofs.State.KeysAux start ctx.program state) (between : Laws.Step.Between state) {run : MultiInstanceRun}
    (runIn : run ∈ after.slots.multiInstances) {first second : Nat} {fs ss : ScopeOccurrenceId} (lower : first < second)
    (one : run.instances[first]? = some (.active fs)) (two : run.instances[second]? = some (.active ss))
    {e l : Occurrence} (eIn : e ∈ after.occurrences) (lIn : l ∈ after.occurrences) (eAt : e.scope = fs)
    (lAt : l.scope = ss) (eOn : e.continuation = .multiInstance run.occurrence)
    (lOn : l.continuation = .multiInstance run.occurrence) (eElement : e.element = run.element)
    (lElement : l.element = run.element) (eRole : e.role = .element) (lRole : l.role = .element) {ue ul : UnitKey}
    {ie il : Nat} (he : e.activation = .fresh ue ie) (hl : l.activation = .fresh ul il) :
    ∃ ne nl, Laws.Step.commitRenaming ctx.program.options.branchSchedule start log' (Laws.Step.ordered log' after) e.activation =
        .committed ne ∧
      Laws.Step.commitRenaming ctx.program.options.branchSchedule start log' (Laws.Step.ordered log' after) l.activation =
        .committed nl ∧ ne < nl := by
  have carried := (Concurrency.reaches_carries framed_contract framed_phases.toClosurePhases Proofs.State.stateFacts
    (Laws.Step.complete_keeps framed_contract framed_phases.toBodyPhases
      (runsFramed_pipelinePhases Proofs.Step.pipelinePhases) Proofs.State.stateFacts)
    Proofs.Step.registered_framing (fun _ _ held => held.1) reach framed between).1
  have counted := (Concurrency.reaches_carries (Proofs.Step.registered_keysAux.contract start)
    (Proofs.Step.registered_keysAux.phases start) Proofs.State.stateFacts (Proofs.Step.registered_keysAux.pipeline start)
    Proofs.Step.registered_framing (fun _ _ held => held.1) reach keys between).1.2.1
  rw [invariant]
  exact renamed_instances carried.1 counted carried.2.owns runIn (carried.2.framed run runIn).uncalled lower one two eIn
    lIn eAt lAt eOn lOn eElement lElement eRole lRole he hl

/-- A committed input keeps its well-formed before-state's scope occurrences under the registered hooks. -/
theorem registered_stepKeepsScopes : Proofs.Cancellation.StepKeepsScopes Registry.hooks :=
  Proofs.Cancellation.stepKeepsScopes (Proofs.Cancellation.keepsScopesWalk_registered
    Proofs.Step.registeredOps_wellFormed Proofs.Step.phases Proofs.Step.pipelinePhases)

/-- A body whose occurrence goes takes its instances with it under the registered hooks: no slot record of it stays,
since each running body's occurrence stands; its instances' scope occurrences go, since a standing one would keep its
parent, the body's scope occurrence, whose owner is the body's occurrence; and so does what lay in them
(`Proofs.Cancellation.outside_removed`). -/
theorem registered_endsWithInstances :
    EndsWithInstances Registry.hooks := by
  intro program before after run index scope ⟨rest, runs, input, ran⟩ member gone slot
  obtain ⟨formed, committed, rested⟩ := rest
  have framed := (framed_stepKeeps ⟨formed, runs.framed⟩ committed rested ran).1
  have kept := registered_stepKeepsScopes program input before after ⟨formed, committed, rested⟩ ran
  have each := runs.formed run member
  have removed : scope ∉ scopeIds after := fun stands => by
    obtain ⟨entry, inside, named⟩ := List.mem_map.mp stands
    obtain ⟨placed, placedIn, placedNamed, link⟩ := each.owned.instanceScopes index scope slot
    have old := kept.2 entry inside (named ▸ List.mem_map.mpr ⟨placed, placedIn, placedNamed⟩)
    have same := Laws.State.scope_unique formed.distinct old placedIn (named.trans placedNamed.symm)
    subst same
    obtain ⟨body, bodyIn, bodyNamed⟩ := List.mem_map.mp (Proofs.Cancellation.parent_stands framed.1 inside link)
    have bodyOld := kept.2 body bodyIn (bodyNamed ▸ each.owned.bodyScope)
    obtain ⟨owner, present, ownerNamed, _⟩ :=
      framed.1.owned.scopeOwners body bodyIn _ (each.bodyOwns body bodyOld bodyNamed)
    exact gone (List.mem_map.mpr ⟨owner, present, ownerNamed⟩)
  refine ⟨fun other inside same => ?_, removed, fun occurrence inside =>
    Proofs.Cancellation.outside_removed formed framed.1 kept removed (framed.1.owned.occurrenceScopes occurrence inside)⟩
  obtain ⟨o, present, named, _⟩ := (framed.2.framed other inside).owned.body
  exact gone (List.mem_map.mpr ⟨o, present, named.trans same⟩)

/-! ## A running body's snapshot through an input

The registered hooks keep `Since` of an input's start (`Kernel.Proofs.MultiInstance.Since`): its `Unstarted` part
through the Multi-Instance hooks by their feature record, its `Snapshots` part by what each sets, beside `RunsFramed`
(`SinceFramed`), whose running bodies' occurrences ordering the journal reads. The draft is emptied at each input's
start, so the walk starts from that reset (`since_stepKeeps`). -/

section Since

open Kernel.Laws.State (key)
open Kernel.Laws.MultiInstance (SnapshotFixed recorded)

/-! ### The Multi-Instance hooks -/

/-- `WellFormed` and `Unstarted` through the Multi-Instance hooks, by their feature record. -/
theorem unstarted_keeps (b : State) :
    Proofs.Step.MultiInstanceKeeps fun program s => WellFormed program s ∧ Unstarted b s :=
  Proofs.Step.multiInstanceKeeps_of fun program =>
    Proofs.Cancellation.multiInstanceOps_alongside (unstarted_alongside b program)
      (fun _ dueMs element scope body formed _ stands _ _ _ kept =>
        (unstarted_alongside b program).toFrameAlongside.openInstanceJob formed dueMs element scope body
          (kept.reserve formed stands.mem .element (.multiInstance body)))
      (fun _ dueMs element scope body formed _ stands _ _ _ kept =>
        (unstarted_alongside b program).toFrameAlongside.openInstanceAfterJob formed dueMs element scope body
          (kept.reserve formed stands.mem .job (.multiInstance body)))
      (Proofs.Step.registeredOps_wellFormed.multiInstance program)

/-- The registered Multi-Instance hooks keep `SinceFramed`: its `WellFormed` and `Unstarted` parts by their feature
record, its `Snapshots` part by what each hook sets, its `RunsFramed` part as they keep `Framed`. -/
theorem since_multiInstanceKeeps (b : State) : Proofs.Step.MultiInstanceKeeps (SinceFramed b) where
  enter ctx header envelope loop occurrence state after result holds member begun body named looped newest unrun ran :=
    have first := (unstarted_keeps b).enter ctx header envelope loop occurrence state after result
      ⟨holds.1, holds.2.1.1⟩ member begun body named looped newest unrun ran
    ⟨first.1, ⟨first.2, enterBody_snapshots holds.2.1.2 ran⟩, (multiInstanceKeeps_framed.enter ctx header
        envelope loop occurrence state after result ⟨holds.1, holds.2.2⟩ member begun body named looped newest unrun
        ran).2⟩
  behave ctx header envelope loop occurrence run begunState entered state after holds member begun body named looped
      begunHolds begunMember newest unrun entry frame ran :=
    have first := (unstarted_keeps b).behave ctx header envelope loop occurrence run begunState entered state after
      ⟨holds.1, holds.2.1.1⟩ member begun body named looped ⟨begunHolds.1, begunHolds.2.1.1⟩ begunMember newest unrun
      entry frame ran
    ⟨first.1, ⟨first.2, behaveBody_snapshots Proofs.Step.registeredOps_wellFormed.multiInstance holds.1 holds.2.1.2
      begunHolds.2.1.1 begunMember member begun newest entry frame ran⟩,
      (multiInstanceKeeps_framed.behave ctx header envelope loop occurrence run begunState entered state after
        ⟨holds.1, holds.2.2⟩ member begun body named looped ⟨begunHolds.1, begunHolds.2.2⟩ begunMember newest unrun entry
        frame ran).2⟩
  completeBody ctx header envelope loop occurrence state after holds member ran :=
    have first := (unstarted_keeps b).completeBody ctx header envelope loop occurrence state after ⟨holds.1, holds.2.1.1⟩
      member ran
    ⟨first.1, ⟨first.2, completeBody_snapshots holds.2.1.2 ran⟩, (multiInstanceKeeps_framed.completeBody ctx header
      envelope loop occurrence state after ⟨holds.1, holds.2.2⟩ member ran).2⟩
  instanceCompleted ctx body occurrence writes state after holds stands ran :=
    have first := (unstarted_keeps b).instanceCompleted ctx body occurrence writes state after ⟨holds.1, holds.2.1.1⟩
      stands ran
    ⟨first.1, ⟨first.2, instanceCompleted_snapshots Proofs.Step.registeredOps_wellFormed.multiInstance
      holds.1 holds.2.1.2 stands ran⟩, (multiInstanceKeeps_framed.instanceCompleted ctx body occurrence writes state
        after ⟨holds.1, holds.2.2⟩ stands ran).2⟩

/-! ### Through an input -/

/-- The registered hooks keep `SinceFramed`. -/
theorem since_contract (b : State) : Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites (SinceFramed b) :=
  have stores := fun program => Proofs.Frame.storesAlongside_both (since_frameAlongside b program)
    (runsFramed_frameAlongside program)
  have occurs := fun program => Proofs.Frame.occursAlongside_both (since_occursAlongside b program)
    (runsFramed_occursAlongside program)
  Proofs.Step.registered_contract_of
    (featureOps_frame Proofs.Step.registeredOps_wellFormed.toFeatureOps (fun program => (stores program).toFrameAlongside)
      occurs)
    (since_multiInstanceKeeps b) (compensationKeeps_frame Proofs.Step.registeredOps_wellFormed stores occurs)
    Proofs.State.stateFacts

/-- `Step`'s phases keep `SinceFramed` of a committed, well-formed `b` whose bodies stand in its scope occurrences. -/
theorem since_phases {programBefore : Program} {b : State} (formedBefore : WellFormed programBefore b)
    (committed : Laws.State.Committed b) (bodyScopes : ∀ earlier ∈ b.slots.multiInstances, earlier.scope ∈ scopeIds b) :
    Laws.Step.Phases (SinceFramed b) :=
  phases_alongside Proofs.Step.phases (sinceFramed_stepAlongside formedBefore committed bodyScopes) fun _ _ _ kept =>
    ⟨⟨kept.1.1.move (.same rfl rfl rfl (.refl _) rfl), kept.1.2.same rfl⟩, kept.2.carry (.equal rfl rfl rfl)⟩

/-- A committed input on a running instance keeps `Since` of its before-state under the registered hooks, from the
input's start, which `Since` holds of though the before-state's draft may not be empty. -/
theorem since_stepKeeps {program : Program} {input : Input} {b after : State}
    (rest : Laws.Step.AtRest Registry.hooks program b) (framed : RunsFramed program b)
    (ran : Step.step Registry.hooks program (some b) input = .ok after) : Since b program after :=
  let ⟨formed, committed, rested⟩ := rest
  have phases := since_phases formed committed fun earlier member => (framed.framed earlier member).owned.bodyScope
  have pipeline := Proofs.Frame.pipelinePhases_both (since_pipelinePhases b Proofs.Step.pipelinePhases)
    (runsFramed_pipelinePhases Proofs.Step.pipelinePhases)
  have reset := since_reset formed committed framed.keyed
  have kept := (Proofs.State.running_keeps (since_contract b) phases (Laws.Step.complete_keeps (since_contract b)
      phases.toBodyPhases pipeline Proofs.State.stateFacts)
    Proofs.Step.registered_framing Proofs.Step.registered_keysAux (fun _ _ holds => holds.1) committed rested
    ⟨reset.1, reset.2, (framed_reset ⟨formed, framed⟩ committed).2⟩ ran).1
  ⟨kept.1, kept.2.1⟩

/-- A body begun by a committed input has at least one slot, and a body running before and after it keeps its
snapshot, slot count and filled slots, under the registered hooks. -/
theorem registered_runsGenerated : RunsGenerated Registry.hooks :=
  fun _ _ _ run ⟨rest, runs, _, ran⟩ member =>
    have since := since_stepKeeps rest runs.framed ran
    ⟨since.2.2.generatedOf member, fun earlier inside same => since.2.2.fixed earlier inside run member same.symm⟩

end Since

/-! ## An instance's `asyncAfter` anchor (R-04) -/

/-- The registered hooks keep `AnchorsAwait` beside `WellFormed`, the Multi-Instance hooks by `anchorsAwait_ops`. -/
theorem anchors_contract : Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites
    fun program s => WellFormed program s ∧ AnchorsAwait s :=
  Proofs.Step.registered_contract_of
    (featureOps_frame Proofs.Step.registeredOps_wellFormed.toFeatureOps anchorsAwait_frame anchorsAwait_occursAlongside)
    (Proofs.Step.multiInstanceKeeps_of fun program =>
      anchorsAwait_ops (Proofs.Step.registeredOps_wellFormed.multiInstance program))
    (compensationKeeps_frame Proofs.Step.registeredOps_wellFormed anchorsAwait_stores anchorsAwait_occursAlongside)
    Proofs.State.stateFacts

/-- `Step`'s phases keep `AnchorsAwait` beside `WellFormed`, the commit reading the state it leaves well-formed. -/
theorem anchors_phases : Laws.Step.Phases fun program s => WellFormed program s ∧ AnchorsAwait s :=
  { closurePhases_alongside Proofs.Step.phases.toClosurePhases anchorsAwait_closureAlongside
      (fun _ _ _ held => held.same (Eq.refl _) (Eq.refl _)) with
    runOrder := fun _ start s log holds counted batches keys after made =>
      have formedAfter := Proofs.Step.phases.runOrder _ start s log holds.1 counted batches keys after made
      ⟨formedAfter, anchorsAwait_runOrder holds.1 formedAfter holds.2 counted batches made⟩ }

/-- **Every registered step keeps `AnchorsAwait`**, from a committed before-state keeping it or a fresh instance. -/
theorem registered_anchorsAwait {program : Program} {before : Option State} {input : Input} {after : State}
    (entry : ∀ state, before = some state → (WellFormed program state ∧ AnchorsAwait state) ∧
      Laws.State.Committed state ∧ Laws.Step.Rested Registry.hooks program state)
    (ran : Step.step Registry.hooks program before input = .ok after) :
    (WellFormed program after ∧ AnchorsAwait after) ∧ Laws.State.Committed after ∧
      Laws.Step.Rested Registry.hooks program after :=
  Proofs.State.step_keeps anchors_contract anchors_phases (Laws.Step.complete_keeps anchors_contract
      anchors_phases.toBodyPhases (anchorsAwait_pipelinePhases Proofs.Step.pipelinePhases) Proofs.State.stateFacts)
    Proofs.Step.registered_framing Proofs.Step.registered_keysAux (fun _ _ holds => holds.1)
    (fun _ _ holds committed => ⟨Laws.State.reset_wellFormed holds.1 committed, holds.2.same (Eq.refl _) (Eq.refl _)⟩)
    (fun instanceId variables businessKey => ⟨Proofs.Step.initial_wellFormed program instanceId variables businessKey,
      anchorsAwait_initial instanceId variables businessKey⟩) entry ran

/-- Every instance a committed population run holds keeps `AnchorsAwait` under the registered hooks. -/
theorem registered_anchorsAwaitInPopulation {admission : Program → Option String} {stimuli : List Population.Stimulus}
    {result : Population.Result} (ran : Population.runStimuli Registry.hooks admission stimuli = .ok result) :
    ∀ instance_ ∈ result.instances, WellFormed instance_.deployment.program instance_.state ∧ AnchorsAwait instance_.state :=
  fun member inside =>
    (Laws.Population.runStimuli_held (good := fun program s => (WellFormed program s ∧ AnchorsAwait s) ∧
      Laws.State.Committed s ∧ Laws.Step.Rested Registry.hooks program s)
      ⟨fun _ _ _ _ holds stepped => registered_anchorsAwait (fun _ given => by cases given; exact holds) stepped,
        fun _ _ _ stepped => registered_anchorsAwait (fun _ given => by cases given) stepped⟩ ran member inside).1

/-- The registered pipeline hooks write no Multi-Instance slot: the premise `continues_awaited` takes, discharged here
against the registry's write set rather than fixed in `Laws.Step.PipelineWrites`, which names no feature's slot. -/
theorem registeredWrites_multiInstance : Laws.State.Part.multiInstanceMap ∉ Proofs.Step.registeredWrites.parts := by
  decide +kernel

/-- **`instance-anchor-not-awaiting` is unreachable under the registered hooks**: from a well-formed state keeping
`AnchorsAwait`, a completion of an `asyncAfter` anchor (R-04) that reaches its continuation (`Laws.Step.Continues`,
whose outcome `Laws.Step.complete_continues` says the completion's is) finds the anchor's instance awaiting, so
`Hooks.instanceCompleted` counts it with the writes its slot kept (`Laws.MultiInstance.instanceCompleted_awaited`) and
never takes the failing branch. Each completion a registered step runs starts from both (`registered_anchorsAwait`). -/
theorem registered_anchor_counts {ctx : Ctx} {id : OccurrenceId} {leave : Leave} {writes : List (String × Value)}
    {rule : WriteRule} {state : State} {o : Occurrence} {sourceType : String} {left written retained : State}
    {selected : Leave} {mid : State} {body : OccurrenceId} (formed : WellFormed ctx.program state)
    (awaits : AnchorsAwait state)
    (reaches : Laws.Step.Continues Registry.hooks ctx id leave writes rule state o sourceType left written retained
      selected mid)
    (job : o.role = .job) (into : o.continuation = .multiInstance body) :
    ∃ run index kept, Feature.MultiInstance.runOf? mid body = some run ∧ run.activeIndex o.scope = some index ∧
      run.awaiting[index]? = some kept ∧ ∀ loop, Feature.MultiInstance.loopOf? ctx run = some loop →
        Registry.hooks.instanceCompleted ctx body { o with begun := true } writes mid =
          Feature.MultiInstance.countInstance ctx loop run index o.scope kept mid := by
  obtain ⟨run, inRuns, owns, rest⟩ := continues_awaited
    (Proofs.Step.registered_contract Proofs.Step.registeredOps_wellFormed Proofs.State.stateFacts)
    Proofs.Step.pipelinePhases Proofs.State.stateFacts registeredWrites_multiInstance formed awaits reaches job into
  obtain ⟨index, indexed, present⟩ := rest
  obtain ⟨kept, awaited⟩ := Option.isSome_iff_exists.mp present
  have found := owns ▸ Laws.MultiInstance.runOf?_of_mem inRuns
  refine ⟨run, index, kept, found, indexed, awaited, fun loop looped => ?_⟩
  rw [Laws.Registry.hooks_instanceCompleted]
  exact Laws.MultiInstance.instanceCompleted_awaited (occurrence := { o with begun := true }) job found looped indexed
    awaited

/-- `registered_anchor_counts` from every instance a committed population run holds (`registered_anchorsAwaitInPopulation`). -/
theorem registered_anchor_countsInPopulation {admission : Program → Option String} {stimuli : List Population.Stimulus}
    {result : Population.Result} (held : Population.runStimuli Registry.hooks admission stimuli = .ok result)
    {member : Population.Instance} (inside : member ∈ result.instances) {ctx : Ctx} (program : ctx.program =
      member.deployment.program) {id : OccurrenceId} {leave : Leave} {writes : List (String × Value)} {rule : WriteRule}
    {o : Occurrence} {sourceType : String} {left written retained mid : State} {selected : Leave} {body : OccurrenceId}
    (reaches : Laws.Step.Continues Registry.hooks ctx id leave writes rule member.state o sourceType left written retained
      selected mid) (job : o.role = .job) (into : o.continuation = .multiInstance body) :
    ∃ run index kept, Feature.MultiInstance.runOf? mid body = some run ∧ run.activeIndex o.scope = some index ∧
      run.awaiting[index]? = some kept ∧ ∀ loop, Feature.MultiInstance.loopOf? ctx run = some loop →
        Registry.hooks.instanceCompleted ctx body { o with begun := true } writes mid =
          Feature.MultiInstance.countInstance ctx loop run index o.scope kept mid :=
  registered_anchor_counts (program ▸ (registered_anchorsAwaitInPopulation held member inside).1)
    (registered_anchorsAwaitInPopulation held member inside).2 reaches job into

end Kernel.Proofs.MultiInstance
