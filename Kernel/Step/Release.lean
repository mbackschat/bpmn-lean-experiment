module

public import Kernel.IL.Reads
public import Kernel.Step.Jobs
public import Kernel.Step.Begin

/-! # Step: releasing held occurrences

A held occurrence waits in BPMN's Ready state until its InputSet is available
([BPMN 2.0.2 §10.4.2](../../docs/reference/bpmn-2.0.2/README.md): implementations "wait for the sources of data
associations to become available and then re-evaluate the InputSets"). A micro-step that writes a variable, a deletion
included, queues one `Signal.release` per held occurrence the write may make available, behind the Conditional firings
the same writes queued (`queueReleases`); the signal's unit runs the occurrence's begin pipeline again (`releaseHeld`), so
the InputSet is read when the occurrence is released, its boundaries are armed then, and the arrival's failure is the
writing input's. `Kernel.Step` applies them; none matches a guarded type.
-/

public section

namespace Kernel.Step

/-- Whether a write of `name` may change the availability of a held occurrence of `element`: `name` is among what its
InputSet's availability reads when it is evaluated again (`releaseReads`), exactly the Data Association sources and a
held body's count or collection (`Laws.Step.triggers_iff`). A write of no such name releases nothing; one of such a name
releases the occurrence even where the result cannot change, an empty release. -/
def triggers (program : Program) (element : ElementId) (name : String) : Bool :=
  (program.element? element).any fun element => (releaseReads program element).meets { names := [name] }

/-- The held occurrences the writes `writes` may release, each once, in position order (`Ctx.positionLe`, DC25): those
held at or below a write's scope occurrence with no called instance's root between (`State.inSubtree`), whose element
reads the written name (`triggers`). A held Multi-Instance body is never released: its arrival's contract reads the
body's start as the draft's newest (`Laws.Step.HookContract.enterBody`), which a release cannot give
(PLAN:A5b). -/
def releases (ctx : Ctx) (writes : List WriteEvent) (state : State) : List Occurrence :=
  let held := (writes.flatMap fun write =>
    ((state.heldWithin write.scope).filter fun held =>
      state.inSubtree write.scope held.scope && triggers ctx.program held.occurrence.element write.name).map (·.occurrence))
  ((held.eraseDups.filterMap state.occurrence?).filter (·.role == .element)).mergeSort
    fun a b => ctx.positionLe a.position b.position

/-- Queue a `release` for each occurrence `releases` finds, behind what the micro-step queued already. -/
def queueReleases (ctx : Ctx) (writes : List WriteEvent) (state : State) : State :=
  (releases ctx writes state).foldl (fun state occurrence => state.signal (.release occurrence.id)) state

/-- Record that `occurrence` moved from Ready to Active in the micro-step (`Transition.activated`): the one writer of
the list. -/
def recordActivation (state : State) (occurrence : Occurrence) : State :=
  { state with draft := { state.draft with activated := state.draft.activated ++ [state.keyOf occurrence] } }

/-- The begin pipeline a released occurrence runs again (`Step.runStages`): an Activity's or a
Scope's, the only elements whose entry holds (`Feature.Work.enterActivity`, `Feature.Scopes.enterSubProcess`), so the
subscriptions its entry creates are opened only once it is released. A held Event Sub-Process enters with the start
values `writes` its hold kept and no reservation, which its hold cancelled (`Feature.Scopes.heldStart`), so its start
begins afresh; its Error stays the one the state records, and an interrupting one's clearing again finds its scope
occurrence cleared already (R-24). -/
def rearrive (hooks : Hooks) (ctx : Ctx) (occurrence : Occurrence) (writes : List (String × Value)) (state : State) :
    Outcome :=
  match (ctx.program.element? occurrence.element).bind (·.activity?),
      (ctx.program.element? occurrence.element).bind (·.scope?) with
  | some (header, payload), _ => runStages hooks ctx occurrence (activityEntry hooks ctx header payload occurrence) state
  | none, some (header, payload) =>
    runStages hooks ctx occurrence (scopeEntry hooks ctx header payload occurrence { handled := state.handledError } writes) state
  | none, none => .error (.semanticFailure .invariant "held-occurrence-unarrivable")

/-- The unit of `Signal.release`. An occurrence no longer held, withdrawn by an interruption or released already, changes
nothing. A held one, begun, of the element role and owning no scope occurrence as every hold leaves it, runs its
arrival again (`rearrive`) from the state without its held entry, past the boundary its begin crossed (`deferred`, as
`Step.begin`): an arrival that holds it again leaves the state the unit started from, so no second Ready is journalled;
otherwise it is activated. Ownership is asked of the owner index (`State.ownedBy`), one lookup, never a pass over the
scope occurrences. -/
def releaseHeld (hooks : Hooks) (ctx : Ctx) (id : OccurrenceId) (state : State) : Outcome := do
  let some held := state.slots.heldMap[id]? | .ok state
  let some occurrence := state.occurrence? id | .error (.semanticFailure .invariant "held-occurrence-gone")
  if !occurrence.begun || occurrence.role != .element || !(state.ownedBy id).isEmpty then
    .error (.semanticFailure .invariant "held-occurrence-unready")
  else
    let next ← deferred ctx.program state (rearrive hooks ctx occurrence held.writes (state.takeHeld id))
    .ok (if next.slots.heldMap.contains id then state else recordActivation next occurrence)

end Kernel.Step
