module

public import Kernel.State

/-! # Crossing a transaction boundary inside an input

The `asyncBefore` and `asyncAfter` marks no job stands for (`marks`) and whether the input in progress crossed one
(`crossed`), which the kernel reads where a failure or an issuer meets such a boundary (`Kernel.Step.deferred`,
`Kernel.Ctx.recordedIssuer`) and where an effect records whether a crossed mark's job runs it (`crossedRun`). Part of the State layer, above `Kernel.State`; `Kernel.Hooks` re-exports it. Under
`BranchSchedule.orderInvariant` no admitted program carries such a mark (`Laws.AdmissionRegistry.unmarked_of_admit`).
-/

public section

namespace Kernel

/-- What a transaction boundary does to an occurrence: its `asyncBefore` (`before`) and `asyncAfter` (`after`) marks no
job stands for, and whether it is an instance its Multi-Instance body's job begins (`bodyJob`). -/
structure BoundaryMarks where
  before : Bool
  after : Bool
  bodyJob : Bool

/-- An occurrence no boundary touches. -/
def BoundaryMarks.none : BoundaryMarks := { before := false, after := false, bodyJob := false }

/-- The one reading of the occurrence `key`'s boundaries by its role and its element's loop (guard 18's single dispatch
owner; `marks`, `behind` and `crossedRun` read its fields).

The marks its closure crosses: a Multi-Instance Activity's envelope marks its body, and its loop characteristics mark
each instance (CIB-EXT-0027, `BpmnParse#parseMultiInstanceLoopCharacteristics`). A mark a job stands for (PLAN:J design
D) is none: an arrival by a flow leaves the `asyncBefore` job in place of the begin, so the element begins only in the
job's run, and a completion that leaves by a flow leaves the `asyncAfter` jobs, so nothing past it runs in the closure;
the job's run is a transaction of its own. An element with no incoming flow begins without a job, and one with no
outgoing flow leaves none, so their marks stay.

An instance's `bodyJob`: its body is marked `asyncBefore` and its loop marks no instance `asyncBefore`, so CIB begins the
body and its instances in the body's job (`BpmnParse#parseMultiInstanceLoopCharacteristics`), which runs the instance's
delegate and fails when it fails (`ExecuteJobHelper.java:56-64`). The kernel crosses the body's mark, so such an
instance's effect records no issuer (`behind`) and runs in a crossed mark's job (`crossedRun`). -/
def boundaryMarks (program : Program) (key : OccurrenceKey) : BoundaryMarks :=
  match program.element? key.element with
  | none => .none
  | some element =>
    match element.envelope? with
    | none => .none
    | some envelope =>
      match key.role, envelope.multiInstance with
      | .multiInstanceBody, some _ => { before := envelope.asyncBefore, after := envelope.asyncAfter, bodyJob := false }
      -- Only a looping element has a body; a body key naming another names no mark.
      | .multiInstanceBody, none => .none
      -- CIB skips loop marks on a compensation handler (`BpmnParse.java:2416`); admission refuses a Multi-Instance
      -- handler (`compensation.handlerMultiInstance`).
      | .element, some loop =>
        { before := loop.asyncBefore, after := loop.asyncAfter, bodyJob := envelope.asyncBefore && !loop.asyncBefore }
      | .element, none =>
        { before := envelope.asyncBefore && !(element.jobBefore && !element.incoming.isEmpty),
          after := envelope.asyncAfter && !(element.jobAfter && !element.outgoing.isEmpty), bodyJob := false }
      -- A job's anchor carries no asynchronous mark of its element.
      | .job, _ => .none

/-- The `asyncBefore` and `asyncAfter` marks of the occurrence `key` that its closure crosses (`boundaryMarks`). -/
def marks (program : Program) (key : OccurrenceKey) : Bool × Bool :=
  let read := boundaryMarks program key
  (read.before, read.after)

/-- Whether the occurrence `key` runs past an `asyncBefore` boundary that begins it: its own mark, or its body's when it
is an instance its body's job begins (`boundaryMarks`). An effect it opens records no issuer (`Ctx.recordedIssuer`), as
CIB's job runs unauthenticated (`ExecuteJobsCmd.java:92-101`). -/
def behind (program : Program) (key : OccurrenceKey) : Bool :=
  let read := boundaryMarks program key
  read.before || read.bodyJob

/-- Whether the input in progress has crossed a transaction boundary: begun an occurrence marked `asyncBefore`, or
completed one marked `asyncAfter`, by a mark no job stands for (`marks`), in a transition of the closure or the
micro-step's draft. The kernel reads the marks only here and where an effect records its issuer
(`behind`) or its run (`crossedRun`). -/
def crossed (program : Program) (state : State) : Bool :=
  let marked (started : List StartedFact) (ended : List (OccurrenceKey × Terminal)) :=
    started.any (fun fact => (marks program fact.occurrence).1) ||
      ended.any fun (key, terminal) => terminal == .completed && (marks program key).2
  state.transitions.any (fun _ transition => marked transition.started transition.ended) ||
    marked state.draft.started state.draft.ended

/-- Whether CIB runs the occurrence `key`, which the input in progress reaches, inside the job of a mark the kernel
crosses other than its own `asyncBefore`: its Multi-Instance body's (`bodyJob`), or one the input crossed before it
(`crossed`), on its path or on a parallel one, which the kernel does not tell apart. A synchronous failure there fails
that job in CIB, so an effect records it (`EffectDetail.crossedRun`) and its failure is `unsupported`
(`Feature.Work.effectResult`, CIB-LIM-0145). Its own `asyncBefore` begins a job of its own, whose run a failure fails
alone, as the kernel's effect incident does. -/
def crossedRun (program : Program) (state : State) (key : OccurrenceKey) : Bool :=
  let read := boundaryMarks program key
  !read.before && (read.bodyJob || crossed program state)

end Kernel
