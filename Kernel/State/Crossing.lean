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

/-- The one reading of the occurrence `key`'s boundaries by its role and its element's loop (guard 18's single dispatch
owner; `marks` and `behind` read its fields).

The marks its closure crosses: a Multi-Instance Activity's envelope marks its body, and its loop characteristics mark
each instance (CIB-EXT-0027, `BpmnParse.java:2412-2426`). A mark a job stands for (PLAN:J design D) is none: an arrival
by a flow leaves the `asyncBefore` job in place of the begin, its body's for a looping element, so the element begins
only in the job's run, and a completion leaves the `asyncAfter` jobs, one per flow it leaves by or, with no outgoing
flow, its `finish` job, so nothing past it runs in the closure; the job's run is a transaction of its own. An element with
no incoming flow begins without a job, so its `asyncBefore` stays. A compensation handler's marks are none: CIB begins a handler
without asking its marks and ends it without them, so it stands no job and runs inside the command that throws the
compensation (CIB-LIM-0042); admission refuses a looping handler's. An intermediate or End Event's marks read as an
Activity's: its jobs stand for them (`Element.jobBefore`, `Element.jobAfter`), so only an `asyncBefore` of an Event its
scope begins without a flow would stay, which admission refuses (`job.asynchronous.implicitStart`). -/
def boundaryMarks (program : Program) (key : OccurrenceKey) : BoundaryMarks :=
  match program.element? key.element with
  | none => .none
  | some element =>
    match element.envelope? with
    | none =>
      match element.event?, key.role with
      | some (_, payload), .element =>
        { before := payload.envelope.asyncBefore && !(element.jobBefore && !element.incoming.isEmpty),
          after := payload.envelope.asyncAfter && !element.jobAfter }
      -- An Event has no body, and a job's anchor carries no asynchronous mark of its element.
      | some _, .multiInstanceBody => .none
      | some _, .job => .none
      | none, _ => .none
    | some envelope =>
      if element.isCompensationActivity then .none else
      match key.role, envelope.multiInstance with
      | .multiInstanceBody, some _ =>
        { before := envelope.asyncBefore && !(element.jobBefore && !element.incoming.isEmpty),
          after := envelope.asyncAfter && !element.jobAfter }
      -- Only a looping element has a body; a body key naming another names no mark.
      | .multiInstanceBody, none => .none
      | .element, some loop => { before := loop.asyncBefore, after := loop.asyncAfter }
      | .element, none =>
        { before := envelope.asyncBefore && !(element.jobBefore && !element.incoming.isEmpty),
          after := envelope.asyncAfter && !element.jobAfter }
      -- A job's anchor carries no asynchronous mark of its element.
      | .job, _ => .none

/-- The `asyncBefore` and `asyncAfter` marks of the occurrence `key` that its closure crosses (`boundaryMarks`). -/
def marks (program : Program) (key : OccurrenceKey) : Bool × Bool :=
  let read := boundaryMarks program key
  (read.before, read.after)

/-- Whether the occurrence `key` runs past an `asyncBefore` boundary of its own that no job of the kernel stands for: in
an admitted program an effect host's, its own or its loop's, whose effect's wait stands for CIB's job (CIB-EXT-0001).
An effect it opens records no issuer (`Ctx.recordedIssuer`), as CIB's job runs unauthenticated
(`ExecuteJobsCmd.java:92-101`). -/
def behind (program : Program) (key : OccurrenceKey) : Bool :=
  (boundaryMarks program key).before

/-- Whether the input in progress has crossed a transaction boundary: begun an occurrence marked `asyncBefore`, or
completed one marked `asyncAfter`, by a mark no job stands for (`marks`), in a transition of the closure or the
micro-step's draft. The kernel reads the marks only here and where an effect records its issuer (`behind`). -/
def crossed (program : Program) (state : State) : Bool :=
  let marked (started : List StartedFact) (ended : List (OccurrenceKey × Terminal)) :=
    started.any (fun fact => (marks program fact.occurrence).1) ||
      ended.any fun (key, terminal) => terminal == .completed && (marks program key).2
  state.transitions.any (fun _ transition => marked transition.started transition.ended) ||
    marked state.draft.started state.draft.ended

end Kernel
