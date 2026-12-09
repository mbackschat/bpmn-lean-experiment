module

public import Kernel.State

/-! # Crossing a transaction boundary inside an input

The `asyncBefore` and `asyncAfter` marks no job stands for (`marks`) and whether the input in progress crossed one
(`crossed`), which the kernel reads where a failure or an issuer meets such a boundary (`Kernel.Step.deferred`,
`Kernel.Ctx.recordedIssuer`). Part of the State layer, above `Kernel.State`; `Kernel.Hooks` re-exports it. Under
`BranchSchedule.orderInvariant` no admitted program carries such a mark (`Laws.AdmissionRegistry.unmarked_of_admit`).
-/

public section

namespace Kernel

/-- The `asyncBefore` and `asyncAfter` marks of the occurrence `key` that its closure crosses: a Multi-Instance
Activity's envelope marks its body, and its loop characteristics mark each instance (CIB-EXT-0027,
`BpmnParse#parseMultiInstanceLoopCharacteristics`). A mark a job stands for (PLAN:J design D) is none: an arrival by a
flow leaves the `asyncBefore` job in place of the begin, so the element begins only in the job's run, and a completion
that leaves by a flow leaves the `asyncAfter` jobs, so nothing past it runs in the closure; the job's run is a
transaction of its own. An element with no incoming flow begins without a job, and one with no outgoing flow leaves
none, so their marks stay. -/
def marks (program : Program) (key : OccurrenceKey) : Bool × Bool :=
  match program.element? key.element with
  | none => (false, false)
  | some element =>
    match element.envelope? with
    | none => (false, false)
    | some envelope =>
      match key.role, envelope.multiInstance with
      | .multiInstanceBody, some _ => (envelope.asyncBefore, envelope.asyncAfter)
      -- Only a looping element has a body; a body key naming another names no mark.
      | .multiInstanceBody, none => (false, false)
      -- CIB skips loop marks on a compensation handler (`BpmnParse.java:2416`); admission refuses a Multi-Instance
      -- handler (`compensation.handlerMultiInstance`).
      | .element, some loop => (loop.asyncBefore, loop.asyncAfter)
      | .element, none =>
        (envelope.asyncBefore && !(element.jobBefore && !element.incoming.isEmpty),
          envelope.asyncAfter && !(element.jobAfter && !element.outgoing.isEmpty))
      -- A job's anchor carries no asynchronous mark of its element.
      | .job, _ => (false, false)

/-- Whether the occurrence `key` is an instance of a Multi-Instance body marked `asyncBefore` whose loop marks no instance
`asyncBefore`: CIB begins the body and its instances in the body's job (`BpmnParse#parseMultiInstanceLoopCharacteristics`),
which runs the instance's delegate and fails when it fails (`ExecuteJobHelper.java:56-64`). The kernel crosses the body's
mark (`marks`), so such an instance's effect records no issuer (`behind`) and its failure, which would fail the body's
job, is `unsupported` (`Feature.Work.effectResult`, PLAN:J's body job). -/
def bodyJobInstance (program : Program) (key : OccurrenceKey) : Bool :=
  match program.element? key.element with
  | none => false
  | some element =>
    match element.envelope? with
    | none => false
    | some envelope =>
      match key.role, envelope.multiInstance with
      | .element, some loop => envelope.asyncBefore && !loop.asyncBefore
      | .element, none | .multiInstanceBody, _ | .job, _ => false

/-- Whether the occurrence `key` runs past an `asyncBefore` boundary that begins it: its own mark (`marks`), or its
body's when it is an instance (`bodyJobInstance`). An effect it opens records no issuer (`Ctx.recordedIssuer`), as CIB's
job runs unauthenticated (`ExecuteJobsCmd.java:92-101`). -/
def behind (program : Program) (key : OccurrenceKey) : Bool :=
  (marks program key).1 || bodyJobInstance program key

/-- Whether the input in progress has crossed a transaction boundary: begun an occurrence marked `asyncBefore`, or
completed one marked `asyncAfter`, by a mark no job stands for (`marks`), in a transition of the closure or the
micro-step's draft. The kernel reads the marks only here and where an effect records its issuer
(`behind`). -/
def crossed (program : Program) (state : State) : Bool :=
  let marked (started : List StartedFact) (ended : List (OccurrenceKey × Terminal)) :=
    started.any (fun fact => (marks program fact.occurrence).1) ||
      ended.any fun (key, terminal) => terminal == .completed && (marks program key).2
  state.transitions.any (fun _ transition => marked transition.started transition.ended) ||
    marked state.draft.started state.draft.ended

end Kernel
