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

/-- Whether the input in progress has crossed a transaction boundary: begun an occurrence marked `asyncBefore`, or
completed one marked `asyncAfter`, by a mark no job stands for (`marks`), in a transition of the closure or the
micro-step's draft. The kernel reads the marks only here and where an effect records its issuer
(`Feature.Work.asyncBefore`). -/
def crossed (program : Program) (state : State) : Bool :=
  let marked (started : List StartedFact) (ended : List (OccurrenceKey × Terminal)) :=
    started.any (fun fact => (marks program fact.occurrence).1) ||
      ended.any fun (key, terminal) => terminal == .completed && (marks program key).2
  state.transitions.any (fun _ transition => marked transition.started transition.ended) ||
    marked state.draft.started state.draft.ended

end Kernel
