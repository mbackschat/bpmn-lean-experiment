module

public import Kernel.Hooks
public import Kernel.Step.Commit

/-! # Step: where a begin goes

What a begin request makes of its occurrence before `Kernel.Step.begin` begins it: the counter it numbers on
(`roleOf`), the feature it is handed to, or for a Multi-Instance body the Multi-Instance hook (`dispatch`), and the
occurrence a queued begin acts on (`beginActs`). Every begin, queued or deferred, reaches its feature through
`dispatch` (R-69). Split from `Kernel.Step` along that contract (guard 10).
-/

public section

namespace Kernel.Step

/-- The loop characteristics of a body occurrence, read from any element's envelope. -/
def bodyLoop? (element : Element) (occurrence : Occurrence) : Option (Envelope × MultiInstance) :=
  if occurrence.role == .multiInstanceBody then
    element.envelope?.bind fun envelope => envelope.multiInstance.map (envelope, ·)
  else none

/-- Dispatch a begun occurrence to its element's feature. The body of a Multi-Instance element goes to the
Multi-Instance hook; each of its instances runs as an ordinary occurrence of the element. -/
def dispatch (hooks : Hooks) (ctx : Ctx) (occurrence : Occurrence) (entry : ScopeEntry) (trigger : StartTrigger)
    (state : State) : Outcome :=
  let toElement (element : Element) : Outcome :=
    match element with
    | .activity header payload => hooks.arriveActivity ctx header payload occurrence state
    | .scope header payload => hooks.arriveScope ctx header payload occurrence entry state
    | .gateway header payload => hooks.arriveGateway ctx header payload occurrence state
    | .start header payload =>
      if occurrence.incoming.isSome then .error (.semanticFailure .invariant "flow-into-start-event")
      else hooks.arriveStart ctx header payload trigger occurrence state
    | .event header payload =>
      match payload.role with
      | .catch subscription => hooks.arriveCatch ctx header payload subscription occurrence state
      | .throw thrown => hooks.arriveThrow ctx header payload thrown occurrence state
      | .linkCatch _ => hooks.arriveLink ctx header payload occurrence state
      | .linkThrow _ => hooks.arriveLink ctx header payload occurrence state
  match ctx.program.element? occurrence.element with
  | none => .error (.semanticFailure .invariant "begin-without-element")
  | some element =>
    match bodyLoop? element occurrence with
    | some (envelope, loop) => hooks.arriveMultiInstance ctx element.header envelope loop occurrence state
    | none => toElement element

/-- The counter an occurrence numbers under: a Multi-Instance Activity's body apart from its instances. -/
def roleOf (program : Program) (request : BeginRequest) : ActivationRole :=
  let loops := (((program.element? request.element).bind (·.envelope?)).bind (·.multiInstance)).isSome
  if request.continuation.body?.isSome then .element else if loops then .multiInstanceBody else .element

/-- The occurrence a begin acts on (`SignalWork.acts`): a staged instance's release (R-01) begins its reservation where it
stands, as a completion completes its occurrence, so it runs only while that reservation stands (`gone`); any other begin
acts on none, beginning a reservation it names where it finds it, or a fresh occurrence (`State.beginOccurrence`). -/
def beginActs (request : BeginRequest) : List OccurrenceId :=
  if request.continuation.body?.isSome then request.reserved.toList else []

end Kernel.Step
