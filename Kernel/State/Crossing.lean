module

public import Kernel.State

/-! # Crossing a transaction boundary inside an input

The `asyncBefore` and `asyncAfter` marks no job stands for (`marks`), whether an occurrence begins behind its own
(`behind`) and whether the input in progress crossed one (`crossed`), which the kernel reads where a failure or an issuer
meets such a boundary (`Kernel.Step.deferred`, `Kernel.Ctx.recordedIssuer`) and where a Signal is thrown
(`Kernel.Feature.Propagation.Throws.throwSignal`). Part of the State layer, above `Kernel.State`; `Kernel.Hooks` re-exports it. Under every
profile the only such mark an admitted program carries is an effect host's `asyncBefore`
(`Laws.AdmissionRegistry.effectHostMarked_of_admit`), and under `BranchSchedule.orderInvariant` none
(`Laws.AdmissionRegistry.unmarked_of_admit`).
-/

public section

namespace Kernel

/-- What a transaction boundary does to an occurrence: its `asyncBefore` (`before`) and `asyncAfter` (`after`) marks no
job stands for. -/
structure BoundaryMarks where
  before : Bool
  after : Bool

/-- An occurrence no boundary touches. -/
def BoundaryMarks.none : BoundaryMarks := { before := false, after := false }

/-- The one reading of the boundaries of an occurrence of `element` by its role and the element's loop (guard 18's single
dispatch owner; `boundaryMarks` and `crossable` read it).

The marks its closure crosses: a Multi-Instance Activity's envelope marks its body, and its loop characteristics mark
each instance (CIB-EXT-0027, `BpmnParse.java:2412-2426`). A mark a job stands for (PLAN:J design D) is none: an instance
that stands its own `asyncBefore` job is staged behind it and begins only in the job's run (`Program.stagesInstances`), an arrival
by a flow leaves the `asyncBefore` job in place of the begin, its body's for a looping element, so the element begins
only in the job's run, and a completion leaves the `asyncAfter` jobs, one per flow it leaves by or, with no outgoing
flow, its `finish` job, so nothing past it runs in the closure; the job's run is a transaction of its own. An element with
no incoming flow begins without a job, so its `asyncBefore` stays. A compensation handler's marks are none: CIB begins a handler
without asking its marks and ends it without them, so it stands no job and runs inside the command that throws the
compensation (CIB-LIM-0042); a looping Sub-Process handler's instances stand their loop's marks as jobs
(`Element.instanceStanding`), so none crosses one. An intermediate or End Event's marks read as an Activity's: its jobs
stand for them (`Element.jobBefore`, `Element.jobAfter`), so only an `asyncBefore` of an Event its scope begins without a
flow would stay, which admission refuses (`job.asynchronous.implicitStart`). -/
def roleMarks (element : Element) (role : ActivationRole) : BoundaryMarks :=
  -- A job's anchor and an Error exit's trigger carry no asynchronous mark of their element.
  if role.isElement then
    match element.envelope? with
    | none =>
      match element.event? with
      | some (_, payload) =>
        { before := payload.envelope.asyncBefore && !(element.jobBefore && !element.incoming.isEmpty),
          after := payload.envelope.asyncAfter && !element.jobAfter }
      | none => .none
    | some envelope =>
      if element.isCompensationActivity then .none else
      match envelope.multiInstance with
      -- An instance's `asyncAfter` stands its job (R-04, `Feature.MultiInstance.instanceCompleted`).
      | some loop => { before := loop.asyncBefore && !element.instanceStanding, after := false }
      -- A Compensation Event Sub-Process's `asyncBefore` stands its job in its handler context, and the handler
      -- begins only in that job's run (R-07, `Element.standsHandler`).
      | none =>
        { before := envelope.asyncBefore && !(element.jobBefore && !element.incoming.isEmpty) && !element.standsHandler &&
            !element.standsParent,
          after := envelope.asyncAfter && !element.jobAfter }
  else if role.isBody then
    match element.envelope? with
    -- An Event has no body, and only a looping element has one: a body key naming another names no mark.
    | none => .none
    | some envelope =>
      if element.isCompensationActivity then .none else
      match envelope.multiInstance with
      | some _ =>
        { before := envelope.asyncBefore && !(element.jobBefore && !element.incoming.isEmpty),
          after := envelope.asyncAfter && !element.jobAfter }
      | none => .none
  else .none

/-- What the boundaries of the occurrence `key` do to it (`roleMarks`). -/
def boundaryMarks (program : Program) (key : OccurrenceKey) : BoundaryMarks :=
  match program.element? key.element with
  | none => .none
  | some element => roleMarks element key.role

/-- The `asyncBefore` and `asyncAfter` marks of the occurrence `key` that its closure crosses (`boundaryMarks`). -/
def marks (program : Program) (key : OccurrenceKey) : Bool × Bool :=
  let read := boundaryMarks program key
  (read.before, read.after)

/-- Whether the occurrence `key` runs past an `asyncBefore` boundary of its own that no job of the kernel stands for: in
an admitted program an effect host's, its own or its loop's, whose effect's wait stands for CIB's job (CIB-EXT-0001).
An effect it opens records no issuer (`Ctx.recordedIssuer`), as CIB's job runs unauthenticated
(`ExecuteJobsCmd.java:92-101`), and the crossing of a non-looping host's own mark numbers that job (`State.crossJob`). -/
def behind (program : Program) (key : OccurrenceKey) : Bool :=
  (boundaryMarks program key).before

/-- The begun occurrence `occurrence` crossing its own `asyncBefore` (`behind`) numbers CIB's job for it on its element's
job counter, in the process instance of its scope occurrence, as `Feature.Flow.openJob` numbers a job that stands: CIB
creates that `async-before` job where the occurrence begins, in an admitted program an effect host's whose effect's wait
stands for it (CIB-EXT-0001), and ranks it among every continuation job of the element (CIB-OP-0008), so an
`asyncAfter` job the completion leaves numbers after it. An instance's mark, its loop's, is CIB's job at the inner
activity, which ranks apart from the Multi-Instance body's jobs the element's job counter holds, so it numbers none; nor
does any occurrence with no mark crossed, every one under `BranchSchedule.orderInvariant`
(`Laws.State.crossJob_unmarked`). -/
def State.crossJob (program : Program) (state : State) (occurrence : Occurrence) : State :=
  let looping := ((program.element? occurrence.element).bind (·.envelope?)).any (·.multiInstance.isSome)
  if behind program (state.keyOf occurrence) && !looping then
    (state.activate (state.instanceOf occurrence.scope) occurrence.element .job).1
  else state

/-- Whether any occurrence of `program` could carry a mark no job stands for (`roleMarks`). -/
def crossable (program : Program) : Bool :=
  let marked (read : BoundaryMarks) := read.before || read.after
  program.elements.any fun element => marked (roleMarks element .element) || marked (roleMarks element .multiInstanceBody)

/-- Whether the input in progress has crossed a transaction boundary: begun an occurrence marked `asyncBefore`, or
completed one marked `asyncAfter`, by a mark no job stands for (`marks`), in a transition of the closure or the
micro-step's draft. The kernel reads the marks only here and where an effect host opens its effect (`behind`). A program
no occurrence of which could carry one is answered without the scan (`crossable`, `Laws.State.crossed_scans`), which grows
with the closure and would run again at every Signal throw of it. -/
def crossed (program : Program) (state : State) : Bool :=
  let marked (started : List StartedFact) (ended : List (OccurrenceKey × Terminal)) :=
    started.any (fun fact => (marks program fact.occurrence).1) ||
      ended.any fun (key, terminal) => terminal == .completed && (marks program key).2
  crossable program && (state.transitions.any (fun _ transition => marked transition.started transition.ended) ||
    marked state.draft.started state.draft.ended)

end Kernel
