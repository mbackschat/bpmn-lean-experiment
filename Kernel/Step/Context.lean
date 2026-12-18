module

public import Kernel.Step.Commit

/-! # Step: the context

The `Ctx` every hook of a program reads, its queries filled from `Hooks`: the evaluator and the structured-value
constructor, both fixed to the running input's issuer for the input's closure, and the scope role read from the slots.
`Kernel.Step` builds one per input (`issuerContext`), the population per publication, broadcast or evaluation.
-/

public section

namespace Kernel.Step

/-- `Ctx.scopeRole`: read from the slots, since the occurrences that ended there may be gone when an event arrives. -/
def scopeRole (state : State) (scope : ScopeOccurrenceId) : ScopeRole :=
  let ownedByInstance := (((state.scopeOf? scope).bind (·.occurrence)).bind state.occurrence?).any fun owner =>
    owner.continuation.body?.isSome
  if state.slots.compensation.held scope then .compensationHandler
  else if ownedByInstance || instanceRunning (fun body => (state.scopeOf? body).bind (·.occurrence))
      state.slots.multiInstanceMap scope then .multiInstanceInstance
  else .ordinary

/-- The context every hook of `program` reads, its queries filled from `hooks`, for an unauthenticated call. -/
def context (hooks : Hooks) (program : Program) : Ctx :=
  { program, evaluate := hooks.evaluate none, construct := hooks.construct none, catches := hooks.catches,
    eventStart := hooks.eventStart, scopeRole }

/-- `context` for a call `issuer` makes with the script `answers` its input carries: the evaluator reads both, so
`Ctx.evaluate` keeps its type and every law over it holds for every issuer and answer set. The one place answers enter
evaluation: it sets them on every context a hook evaluates in, so no hook passes or drops them. -/
def issuerContext (hooks : Hooks) (program : Program) (issuer : Option Issuer) (answers : Answers) : Ctx :=
  { context hooks program with
    issuer
    answers
    evaluate := fun reads => hooks.evaluate issuer { reads with answers }
    construct := fun reads => hooks.construct issuer { reads with answers } }

/-- Whether an occurrence other than a job's anchor began in the running input's closure so far: a start a transition the
closure journalled records, or the running micro-step's draft. Every element entry, process start and flow take of the
closure begins one (a take's token begins its target), and a resumption at a command's top and the completions it
cascades to begin none; a job's anchor begins at its run (`Feature.Subscriptions.fireJob`) without running its element. -/
def startedInClosure (state : State) : Bool :=
  state.draft.started.any (!·.occurrence.role.isJob) ||
    state.transitions.any fun _ transition => transition.started.any (!·.occurrence.role.isJob)

/-- The occurrences whose completion continues `occurrence`'s resumption at the command's top, `occurrence` first: when
it leaves by no flow, the owner of its scope occurrence (a Sub-Process, an Event Sub-Process, a Call Activity by its called
root), which completes when it was the last inside; when it is an instance, its Multi-Instance body, which finishes when
it was the last instance. CIB ends a scope in the operation that ends its last execution
(`PvmAtomicOperationActivityEnd.java:75-106`), outside any loop when that execution ended outside one. A compensation
handler's context has no owner, so the chain stops there. `fuel` bounds the walk by the scope occurrences. -/
def resumptionChain (program : Program) (state : State) : Nat → Occurrence → List OccurrenceId
  | 0, _ => []
  | fuel + 1, occurrence =>
    let next := match occurrence.continuation.body? with
      | some body => state.occurrence? body
      | none =>
        if (program.outgoing? occurrence.element).any List.isEmpty then
          ((state.scopeOf? occurrence.scope).bind (·.occurrence)).bind state.occurrence?
        else none
    occurrence.id :: (next.map (resumptionChain program state fuel)).getD []

/-- Whether the job `item` stands for ends its element's path once it runs: a job of an element or boundary with an
`asyncAfter` mark and no outgoing flow, whose only job after its completion is the `finish` job, CIB's deferred
`ACTIVITY_END`, which runs at the job's command top since it is not asynchronous-capable
(`PvmAtomicOperationActivityEnd.java:45-47`). Its `asyncBefore` job, where it has one, begins the element, so its chain
reaches no completion before an element entry. -/
def endsPathAtTop (program : Program) (item : OpenItem) : Bool :=
  item.kind.view.job.isSome && (program.outgoing? item.element).any List.isEmpty &&
    ((program.element? item.element).any (·.jobAfter) || (program.boundary? item.element).any (·.2.envelope.asyncAfter))

/-- The occurrence a command resumes from outside, at the command's top: the User Task's it completes
(`TaskEntity.java:345-348`); none for every other command, which completes no occurrence of its own. -/
def commandResumed? (ctx : Ctx) (state : State) (data : CommandInput) : Option Occurrence :=
  match data.action, data.subject with
  | .completeUserTask _, .occurrence ref => (item? ctx state ref (·.userTask)).bind (state.occurrence? ·.id.occurrence)
  | .completeUserTask _, .processInstance _ | .retryIncident .., _ | .cancelIncidentProcess _, _ | .setVariables .., _
    | .removeVariables .., _ | .raiseError .., _ | .raiseEscalation .., _ | .suspend, _ | .activate, _ | .modify .., _
    | .setJobDuedate .., _ | .recalculateJobDuedate _, _ | .deleteJob, _ | .createIncident .., _ | .resolveIncident _, _
    | .updateUserTask _, _ | .migrate _, _ => none

/-- The occurrence a delivery or a Timer or job firing of `item` resumes from outside, at the command's top: the begun
occurrence whose own wait the item is (`EventHandlerImpl.java:73-74`, `TimerCatchIntermediateEventJobHandler.java:42-44`),
never a boundary's, an Event-Based Gateway arm's or an Event Sub-Process start's reservation, which CIB begins in an
element entry (`EventHandlerImpl.java:83`); or the anchor of a job that ends its element's path (`endsPathAtTop`). -/
def firedResumed? (ctx : Ctx) (state : State) (item : OpenItem) : Option Occurrence :=
  (state.occurrence? item.id.occurrence).filter fun occurrence => occurrence.begun || endsPathAtTop ctx.program item

/-- The open item a Timer or job firing of `occurrence` names: its deadline's, its job's, or its Timer's. A Timer whose
incident is open names no deadline; its lookup reaches `trigger`, which refuses it as exhausted. -/
def timerItem? (ctx : Ctx) (state : State) (occurrence : OccurrenceRef) : Option OpenItem :=
  (item? ctx state occurrence (·.deadlineMs) <|> item? ctx state occurrence (·.job)) <|> item? ctx state occurrence (·.timer)

/-- The occurrence a delivery resumes from outside (`firedResumed?`): that of the item a Message or a targeted Signal
fires. A broadcast receiver's delivery resumes none: CIB runs an outside broadcast's receivers each at its command's
top (`SignalEventReceivedCmd.java:158-162`), but a thrown Signal's receivers in other instances inline in the thrower's
command, inside its loop (`ThrowSignalEventActivityBehavior.java:57-60`), and the population delivers both alike
(`Population.reachOccurrence`), so the catch the delivery fires leaves `undecided`. Telling them apart needs the
delivery's origin. -/
def deliveredResumed? (hooks : Hooks) (ctx : Ctx) (data : DeliveryInput) (state : State) : Option Occurrence :=
  match data.trigger, hooks.delivered ctx data state with
  | .signal _ .broadcast, _ | .signal _ .scheduled, _ => none
  | .message _, .ok (item, _) | .signal _ .targeted, .ok (item, _) => firedResumed? ctx state item
  | .message _, .error _ | .signal _ .targeted, .error _ => none

/-- The occurrence an effect result resumes: the host whose effect item it answers. CIB runs a delegate's work inside
the command that reached the host, and completes an external task outside any loop (`ExternalTaskEntity.java:390`);
the result carries no word of which, so the host's chain leaves `declared` (`work.service.externalOutflows` refuses an
external task whose completion could take two or more flows). -/
def effectResumed? (ctx : Ctx) (state : State) (data : EffectInput) : Option Occurrence :=
  (item? ctx state data.occurrence (·.effect)).bind (state.occurrence? ·.id.occurrence)

/-- `ctx` for an input's closure with its `Ctx.takeOrder` (CIB-EXT-0027, CIB-OP-0016): under `declarationDepthFirst`, on
the state `before` the input found, the occurrences of the chain of `resumed`, the occurrence the input resumes
(`resumptionChain`), leave in `chain`: `lastFirst` for a command, a delivery or a Timer or job firing, which CIB runs
at a command's top, `declared` for an effect result. Any other occurrence begun before the input leaves `undecided`
while no element entry, start or take of the closure has begun one (`startedInClosure`): a Conditional catch the
input's own write fires, a compensation thrower its handler's completion resumes, a join a quiescent closure offers
again, a catch a broadcast delivery fires, which CIB may leave at the command's top as further resumptions of the input,
each running its branches before the next (R-71), or inside a loop; every other leave, and every leave under
`orderInvariant`, whose profiles claim no take order, is `declared`. A start, which CIB runs in `PROCESS_START`, and a
cancellation keep the default, `declared`. -/
def withTakeOrder (ctx : Ctx) (before : Option State) (chain : TakeOrder) (resumed : State → Option Occurrence) : Ctx :=
  match ctx.program.options.branchSchedule, before with
  | .orderInvariant, _ | .declarationDepthFirst, none => ctx
  | .declarationDepthFirst, some entered =>
    let members := ((resumed entered).map (resumptionChain ctx.program entered (entered.scopes.length + 1))).getD []
    { ctx with takeOrder := fun state id =>
        if members.contains id then chain
        else if (entered.occurrence? id).any (·.begun) && !startedInClosure state then .undecided
        else .declared }

end Kernel.Step
