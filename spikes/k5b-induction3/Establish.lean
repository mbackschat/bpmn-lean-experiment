import Kernel.Proofs.Concurrency
import Kernel.Proofs.Step
import Kernel.Laws.Work.Waits

/-! # Spike (K5b gate 2c): discharging `Establishing` (M16), first kinds

`Proofs.Concurrency.Establishing` asks, at every unit the closure relation runs at a reachable state, `Laws.Step.Establishes`:
every waiting completion `after` holds that the unit did not carry holds its item, in `Shape` and `Before`. This file
measures its discharge:

- `establishes_of_carried`: the reduction every non-establishing kind goes through: a unit that leaves only carried
  waiting completions establishes (E) vacuously.
- `not_waiting_of_event`: an occurrence of an element the program declares an Event is no waiting Task.
- `resumed_not_waiting`: the completion a compensation run's end queues (`Feature.Compensation.advance`,
  `.resume (some (.complete occurrence leave))`) names no waiting Task, by `WellFormed.resumesEvent` (`69817c36f`) and
  `Owned.occurrenceElements`: M16's parentless-root case is vacuous.
- `reached_resumed_not_waiting`: its C9 application at every state the registered closure reaches from a well-formed
  state (`Proofs.Step.reaches_wellFormed`).

Run from the repository root: `./scripts/lake.sh env lean spikes/k5b-induction3/Establish.lean`. -/

namespace K5bInd3

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Laws.State

/-- **The reduction**: a unit whose every waiting completion in `after` was queued before at the same key, other than
its own, of a Task waiting then, establishes (E) vacuously. -/
theorem establishes_of_carried {waits : Work → Bool} {program : Program} {s after : State} {key : UnitKey}
    {d : Option UnitKey}
    (carried : ∀ k o, CompletionAt after k o → WaitingTask waits program after o →
      CompletionAt s k o ∧ WaitingTask waits program s o ∧ k ≠ key) :
    Establishes waits program s key d after :=
  fun k o queued waiting fresh => absurd (carried k o queued waiting) fresh

/-- An occurrence of an element the program declares an Event is no waiting Task. -/
theorem not_waiting_of_event {waits : Work → Bool} {program : Program} {s : State} {o : OccurrenceId}
    (elements : ∀ occurrence ∈ s.occurrences, occurrence.id.element = occurrence.element)
    (event : ((program.element? o.element).bind (·.event?)).isSome = true) : ¬ WaitingTask waits program s o := by
  rintro ⟨occurrence, member, same, -, header, payload, found, -⟩
  rw [← same, elements occurrence member, found] at event
  simp [Element.event?] at event

/-- **M16's parentless root is vacuous**: the completion a compensation run's end queues names no waiting Task, in any
state whose occurrences carry their identity's element, from the run's resume (`ResumesEvent.runs`). -/
theorem resumed_not_waiting {waits : Work → Bool} {program : Program} {s t : State}
    (resumes : ResumesEvent program s) {run : CompensationRun} (member : run ∈ s.slots.compensation.runs)
    {o : OccurrenceId} {leave : Leave} (resume : run.resume = some (.complete o leave))
    (elements : ∀ occurrence ∈ t.occurrences, occurrence.id.element = occurrence.element) :
    ¬ WaitingTask waits program t o :=
  not_waiting_of_event elements (resumes.runs run member o leave resume)

/-- **C9**: at every state the registered closure relation reaches from a well-formed state, no compensation run's
completing resume names a waiting Task of that state: both premises of `resumed_not_waiting` come from `WellFormed`,
which `Proofs.Step.reaches_wellFormed` carries. -/
theorem reached_resumed_not_waiting {waits : Work → Bool} {ctx : Ctx} {d d' : Option UnitKey}
    {log log' : RunLog} {start s : State}
    (reach : Proofs.Concurrency.Reaches Registry.hooks ctx d log start d' log' s)
    (formed : WellFormed ctx.program start) (between : Between start)
    {run : CompensationRun} (member : run ∈ s.slots.compensation.runs) {o : OccurrenceId} {leave : Leave}
    (resume : run.resume = some (.complete o leave)) : ¬ WaitingTask waits ctx.program s o :=
  have reached := (Proofs.Step.reaches_wellFormed reach formed between).1
  resumed_not_waiting reached.resumesEvent member resume reached.owned.occurrenceElements

/-- **C9 at the unit**: a unit the registered closure runs at a reachable state, whatever it is, leaves no waiting Task
of its successor named by the completing resume of a run its start state held: the completion
`Feature.Compensation.advance` queues when that run ends, in the micro-step of a `compensationReady` unit, is never one
`Establishes` asks about. Both states are reached (`Proofs.Concurrency.reaches_snoc`), so both are well-formed. -/
theorem fired_resumed_not_waiting {waits : Work → Bool} {ctx : Ctx} {d d' : Option UnitKey}
    {log log' : RunLog} {start s after : State} {unit : Proofs.Concurrency.ClosureUnit} {keys : List UnitKey}
    (reach : Proofs.Concurrency.Reaches Registry.hooks ctx d log start d' log' s) (running : s.status = .running)
    (fired : Proofs.Concurrency.fire Registry.hooks ctx d' unit s = some (.ok (keys, after)))
    (formed : WellFormed ctx.program start) (between : Between start)
    {run : CompensationRun} (member : run ∈ s.slots.compensation.runs) {o : OccurrenceId} {leave : Leave}
    (resume : run.resume = some (.complete o leave)) : ¬ WaitingTask waits ctx.program after o :=
  have here := (Proofs.Step.reaches_wellFormed reach formed between).1
  have there := (Proofs.Step.reaches_wellFormed (Proofs.Concurrency.reaches_snoc reach running fired) formed between).1
  resumed_not_waiting here.resumesEvent member resume there.owned.occurrenceElements

end K5bInd3

#print axioms K5bInd3.establishes_of_carried
#print axioms K5bInd3.reached_resumed_not_waiting
#print axioms K5bInd3.fired_resumed_not_waiting
