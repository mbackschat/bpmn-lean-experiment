module

public import Kernel.IL.Moment
public import Kernel.IL.Types
public import Kernel.Admission.Work.Decision

/-! # Admission of Activities. A refusal carries a stable code.

Boundaries are admitted by `Kernel.Admission.Subscriptions` through the admission registry. Input and output
mappings are admitted only on the work kinds whose item carries the evaluated inputs (a User Task's published inputs,
an effect's arguments) and whose completion submits the values the outputs read (a User Task's submission, an
effect's result patch); elsewhere `Kernel.Feature.Work` would evaluate a mapping and drop its binding. A plain Task's
completion submits nothing, so its output parameters are admitted only where they read the Task's own scope
(`readsOwnScope`).
-/

public section

namespace Kernel.Admission.Work

/-- What admission reads of a work kind, read in one place (`traits`): whether the work carries mappings (a plain
Task's only where `readsOwnScope` holds; a decision task's, since `Kernel.Feature.Work.evaluateDecision` writes its
result and maps its outputs, PC-AUTO-08), whether it may be a compensation subject (a User Task, Service Task or
Call Activity, single or Multi-Instance, whose body's completion retains one record, §13.5.5), what one
Multi-Instance instance submits (`instanceBody`), whether an occurrence no token began may do it
(`beginsWithoutToken`), whether its run may raise an Error or
Escalation in the closure that completes it (an effect's business failure, a called instance's raise), which
`Kernel.Admission.Flow`'s closure walk follows, and the delegate token it binds. -/
structure Traits where
  mapsData : Bool := false
  plainTask : Bool := false
  compensable : Bool := false
  instanceBody : Option Bool := none
  beginsWithoutToken : Bool := false
  raises : Bool := false
  delegateRoot : Option String := none

/-- The targets of the mappings CIB itself performs: every one except a BPMN Data Association, which it never runs. -/
def writtenTargets (mappings : List Mapping) : List String :=
  (mappings.filter (·.dialect != .dataAssociation)).map (·.target)

/-- A User Task submits the loop's output data item; a Service Task's effect result is the empty OutputSet, since a
Multi-Instance Activity has no mappings (PC-MI-02); a Receive Task's instance submits no output data item (PC-HUM-06),
and its own mappings are the payload outputs `receive` admits; a Script Task's result is its result variable, which it
writes as `execution.setVariable` does (PC-AUTO-06); a Call returns through its output mappings, which write from the
instance (PC-MI-03, `CallableElementActivityBehavior.java:132-139`). The Multi-Instance shape itself is admitted by
`Kernel.Admission.MultiInstance`. -/
def traits : Work → Traits
  | .none => { plainTask := true, beginsWithoutToken := true }
  | .manual => { beginsWithoutToken := true }
  | .user _ =>
    { mapsData := true, compensable := true, instanceBody := some true, beginsWithoutToken := true }
  | .receive _ => { mapsData := true, instanceBody := some false }
  | .service work =>
    { mapsData := true, compensable := true, instanceBody := some false, beginsWithoutToken := true, raises := true
      delegateRoot := work.delegateRoot }
  | .send work => { raises := true, delegateRoot := work.delegateRoot }
  | .script _ => { instanceBody := some false }
  | .rule _ => { mapsData := true }
  | .call _ => { compensable := true, instanceBody := some false, raises := true }

/-- The names CIB installs from a work: its results (`Work.results`) and a Call's mapping targets, those of its input
mappings among them, which the called instance receives. -/
def workNames (work : Work) : List String :=
  work.results ++ ((work.call?).map fun call => writtenTargets (copiedMappings (call.inputs ++ call.outputs))).getD []

/-- The work one instance of a Multi-Instance Activity may do: `some submits`, where `submits` says whether its
completion submits the loop's output data item, or `none` for work no instance may do. -/
def instanceBody (work : Work) : Option Bool := (traits work).instanceBody

/-- The work an occurrence no token began may do: a task without work, a User Task or a Service Task. -/
def beginsWithoutToken (work : Work) : Bool := (traits work).beginsWithoutToken

/-- A plain Task completes with the empty submission, so its outputs have a source only under
`OutputContext.activityScope` (CIB-EXT-0031), and only as `camunda:outputParameter`s: CIB parses those on any task
(`BpmnParse.java:4825-4831`), makes the Task a scope (`:4801-4815`) and runs them when its execution ends
(`ExecutionEntity.java:521-525`), as for a User or Service Task. -/
def readsOwnScope (options : ProfileOptions) (outputs : List Mapping) : Bool :=
  options.outputContext == .activityScope && outputs.all (·.dialect == .ioParameter)

def workEnvelope (options : ProfileOptions) (work : Traits) (envelope : Envelope) : Option String :=
  if !envelope.inputs.isEmpty && !work.mapsData then some "activity.inputMappings"
  else if !envelope.outputs.isEmpty && !work.mapsData && !(work.plainTask && readsOwnScope options envelope.outputs) then
    some "activity.outputMappings"
  else if envelope.multiInstance.isSome && work.instanceBody.isNone then some "activity.multiInstanceBody"
  else if !envelope.compensationHandlers.isEmpty && !work.compensable then some "activity.compensationHandler"
  else none

/-- An element's or a process's `camunda:jobPriority` and `camunda:taskPriority`, which CIB evaluates when it creates a
job or an external task (`DefaultJobPriorityProvider.java:38-46`, `DefaultPriorityProvider.java:106-131`), are refused
while carried (S15): the kernel evaluates no priority, and its job, Timer and effect details hold none yet. -/
def priorityRefusal (carried : Priorities) : Option String :=
  if carried.job.isSome then some "job.priority"
  else if carried.task.isSome then some "work.taskPriority"
  else none

/-- An Activity or Scope compensates through one handler. BPMN 2.0.2 states no limit; CIB keeps one per Activity or
scope (`BpmnParse.java:913-920`, `:1199-1201`, `:1754`). -/
def handlerCount (envelope : Envelope) : Option String :=
  if envelope.compensationHandlers.length > 1 then some "compensation.handlerCount" else none

/-- A retry cycle's refusal: an expression, which the kernel evaluates at a failed run (`Hooks.retryCycleOf`) but does not
admit yet (`job.retryCycleExpression`, R-44), or a literal text `admits` does not read (`job.retryCycle`). -/
def retryCycleRefusal (admits : String → Bool) (source : ValueSource) : Option String :=
  match source.literal? with
  | some text => if admits text then none else some "job.retryCycle"
  | none => some "job.retryCycleExpression"

/-- The settings of the jobs an asynchronous continuation creates, on the element and on its loop's instances: CIB's
`camunda:exclusive` (`BpmnParse.java:4750-4752`), which the kernel does not read and so refuses while carried (AD3), and
`camunda:failedJobRetryTimeCycle` (`DefaultFailedJobParseListener.java:158-178`), refused where `admits` does not read it
(`Admission.Subscriptions.retryCycleAdmitted`, which `Kernel.AdmissionRegistry` passes, as no admission module imports
another); a second cycle on one element, which CIB refuses at parse (`Element.java:109-111`), is refused first; then a
priority, which the kernel neither evaluates nor publishes yet (`priorityRefusal`). -/
def jobs (admits : String → Bool) (envelope : Envelope) : Option String :=
  let loopExclusive := (envelope.multiInstance.bind (·.exclusive)).isSome
  let cycles := [envelope.retryCycles, (envelope.multiInstance.map (·.retryCycles)).getD []]
  if cycles.any (·.length > 1) then some "job.retryCycleRepeated"
  else if envelope.exclusive.isSome || loopExclusive then some "job.exclusive"
  else if let some code := cycles.flatten.findSome? (retryCycleRefusal admits) then some code
  else priorityRefusal envelope.priorities

/-- What `deferredPosition` reads of an element's site beyond the element, which `Kernel.AdmissionRegistry` fills from the
other admissions, as no admission module imports another: of an intermediate or End Event, whether an
Event-Based Gateway arms the Event (`eventBasedTarget`), whether it throws what only an End throws, an Error, a
Terminate or a Cancel (`endOnly`, `Admission.Propagation.Thrown.endOnly`); of an Activity or Scope, its compensation
boundaries; of a Scope, whether it holds an Event Sub-Process. Every other element's site is the
default. -/
structure EventSite where
  eventBasedTarget : Bool := false
  endOnly : Bool := false
  /-- Whether CIB keeps a scope execution for the element (`Program.keepsScope`), which holds its subscriptions, jobs,
  locals and pending output parameters past the completion until an `asyncAfter` with no outgoing flow runs its deferred
  `ACTIVITY_END` (`PvmAtomicOperationActivityEnd.java:60-69`, `ExecutionEntity.java:518-560`). -/
  keepsScope : Bool := false
  /-- The element's compensation boundaries (`Admission.Subscriptions.compensates`), whose `asyncAfter` no job stands for. -/
  compensationBoundaries : List ElementId := []
  /-- Whether the Scope holds an Event Sub-Process among its children, whose start CIB keeps in the Scope's execution
  until that execution is destroyed. -/
  eventSubProcesses : Bool := false

/-- The position of a boundary's mark no job stands for (R-36, R-37), under every profile, as the standards profile reads
the marks as the same extension jobs (CIB-EXT-0027): its `asyncBefore` (`boundary`), whose job CIB stands after the
firing's interruption or concurrent execution, where no flow arrival places it, until R-37's flowless entry job; and a
compensation boundary's `asyncAfter` (`compensationBoundary`), whose mark is inert in CIB, inferred: CIB parses the
boundary with no behaviour (`BpmnParse.java:1748-1759`) and runs its handler through its association (`:870-879`), so
nothing ever leaves the boundary. Any other boundary's `asyncAfter` stands a job per flow it leaves by on the boundary's
own job counter, or with no outgoing flow its `finish` job (`Feature.Flow.leavesByJobs`), as CIB keeps no boundary as a
scope (`BpmnParse.java:3280-3302`), so its jobs number in the flows' order, as single-scenario probes against CIB Seven
`2.2.0` answered for an interrupting and a non-interrupting Message boundary with two flows (2026-12-11, not
retained). -/
def boundaryPosition (site : EventSite) (boundary : Boundary) : Option String :=
  if boundary.envelope.asyncBefore then some "job.asynchronous.boundary"
  else if boundary.envelope.asyncAfter && site.compensationBoundaries.contains boundary.id then
    some "job.asynchronous.compensationBoundary"
  else none

/-- The first position of the element whose mark no job stands for (`marks` in `Kernel.State.Crossing`), except, where
`inPlace` holds, an effect host's `asyncBefore`, whose effect's wait stands for the job (`Element.effectHost`), and a
compensation handler's marks, which CIB never stands as a job (CIB-LIM-0042): a Multi-Instance body's `asyncBefore` no
job stands for, as where no flow arrives (`multiInstanceBody`); an instance's `asyncBefore` that stands no job of the
instance's own (`Element.instanceStanding`, `multiInstanceInstance`), an effect host's but in place; an instance's
`asyncAfter` on a Scope holding an Event Sub-Process (`instanceEventSubProcess`, a forward-compatible restriction): the
instance has no transition, so CIB defers its `ACTIVITY_END`, whose `destroy` of the instance's scope execution removes
the Event Sub-Process's start subscriptions and Timer jobs, to the job (`PvmAtomicOperationActivityEnd.java:41-43, 60-62`,
`ExecutionEntity.java:518-560`), and they can fire while it waits, where the kernel's completion leaves the Scope's
occurrence with its items (`Kernel.Step.complete`); a compensation
handler's mark; an Event Sub-Process's; the `asyncBefore` of an
element its scope begins without a flow; an `asyncAfter` no job stands for, which no admitted position reaches since every
other `asyncAfter` stands a job, kept as the premise `marks` needs; an `asyncAfter` with no outgoing flow on an element
CIB keeps as a scope (`EventSite.keepsScope`), whose `finish` job's run would destroy state the kernel does not hold, or
beside a compensation boundary, the timing of whose subscription is unprobed there; any other `asyncBefore` no job stands
for, an effect host's. A looping handler is refused whole before (`compensation.handlerMultiInstance`).

An intermediate or End Event's marks each stand a job on the Event's job counter (`Element.jobBefore`,
`Element.jobAfter`), so its arms are the positions those jobs cannot stand at or CIB reads otherwise, under every
profile, as the standards profile reads the marks as the same extension jobs (CIB-EXT-0027): either mark of a Link
throw or catch (`link`), as CIB never parses a throw's (`BpmnParse.java:1616-1628`) and stands the catch's jobs, while
the kernel's link arrival begins the catch without a flow; either mark of an Error, Terminate or Cancel End (`event`,
per kind: a Terminate or Cancel End interrupts its flow scope at the take, before its `asyncBefore` job stands
(`AbstractPvmAtomicOperationTransitionNotifyListenerTake.java:43-45`), and an Error End's `asyncAfter` stands a job only
when the Error is uncaught); the `asyncBefore` of an Event-Based Gateway's target (`eventBasedTarget`), whose job CIB
stands without a flow at the firing, after the payload write and the gateway's cancellation
(`PvmAtomicOperationActivityStartCancelScope.java:38-41`), where no flow arrival places it; the `asyncBefore` of an Event
no flow arrives at (`implicitStart`), which no job stands for (`Laws.State.EventsMarkedByJobs`), an Event its scope would
begin refused before (`scope.implicitStart`) and one beside a start Event never begun; an `asyncAfter` with no
outgoing flow on an Event CIB keeps as a scope (`EventSite.keepsScope`, `noOutflowScope`); and an `asyncAfter` with more than
one outgoing flow on such an Event (`scopeOutflows`). CIB numbers a leave's jobs last flow first where the leave runs
at its command's top, outside any loop, and in the flows' order otherwise (CIB-EXT-0027); the kernel follows it
(`Ctx.takeOrder`, `Feature.Flow.leaveBy`), as the witnesses of `scenarios/open-rows/after-flow-order` confirm for
Activities, but the refusal stays: no retained witness observes an Event's jobs there, and its scope premise is not
CIB's criterion (single-scenario probes against CIB Seven `2.2.0`, 2026-12-11, not retained: a Message catch and a User
Task with a boundary, each with two flows resumed from outside, numbered the second flow's job first, while a Task and
an Event-Based Gateway's target, each left inside the chain, numbered the first flow's first).

A boundary's marks are its host's positions (`boundaryPosition`), read first. A Gateway's marks each stand a job on the
Gateway's own job counter (R-36): its `asyncBefore` one per arrival, which runs the Gateway, a join's arrival included,
whose reach reads the waiting job as standing at the join (`Feature.Flow.positionFlows`); its `asyncAfter` one per flow it
takes. CIB keeps no Gateway but the Event-Based one as a scope (`BpmnParse.java:2099`), whose `asyncAfter` is refused before
(`gateway.eventBased.asyncAfter`), and numbers a Parallel or Inclusive split's and a Parallel join's jobs in the flows'
order (single-scenario probes against CIB Seven `2.2.0`, 2026-12-11, not retained), so its one arm is the
`asyncBefore` of a Gateway no flow arrives at (`implicitStart`), as an Event's. -/
def deferredPosition (inPlace : Bool) (site : EventSite) (element : Element) : Option String :=
  match element.envelope?, element.event? with
  | some envelope, _ =>
    if let some code := envelope.boundaries.findSome? (boundaryPosition site) then some code else
    let loop := envelope.multiInstance
    -- An instance's `asyncAfter` stands its job (R-04, `Feature.MultiInstance.stand`), and a body's its jobs (R-02).
    let after := envelope.asyncAfter
    -- An effect host's `asyncBefore` stands no job of its own (`Element.jobStanding`), so only the last arm refuses it.
    let standing := envelope.asyncBefore && element.jobStanding
    let unstood := envelope.asyncBefore && !(element.jobBefore && !element.incoming.isEmpty)
    let hostWaits := inPlace && element.effectHost && !element.isCompensationActivity
    let eventSubProcess := ((element.scope?).bind fun (_, payload) => payload.kind.start?).isSome
    if loop.isSome && unstood then some "job.asynchronous.multiInstanceBody"
    -- An instance that stands its own job (`Element.instanceStanding`) is staged behind it (`Program.stagesInstances`).
    else if loop.any (·.asyncBefore) && !hostWaits && !element.instanceStanding then
      some "job.asynchronous.multiInstanceInstance"
    else if loop.any (·.asyncAfter) && site.eventSubProcesses then some "job.asynchronous.instanceEventSubProcess"
    else if element.isCompensationActivity && inPlace then none
    else if element.isCompensationActivity && (standing || after) then some "job.asynchronous.compensationHandler"
    -- A Compensation Event Sub-Process's `asyncBefore` stands its job in its handler context (R-07,
    -- `Element.standsHandler`), and a Message, Signal, Conditional or Timer one's in the scope occurrence it fires in
    -- (R-06, `Element.standsParent`); an Error or Escalation one's mark and every `asyncAfter` stay refused.
    else if eventSubProcess && (envelope.asyncBefore && !element.standsHandler && !element.standsParent || after) then
      some "job.asynchronous.eventSubProcess"
    else if standing && element.beginsImplicitly then some "job.asynchronous.implicitStart"
    -- This arm and the effect host's read what `marks` reads: a non-looping element's marks are no job's only where these
    -- hold.
    -- guard-exception(12): no admitted position reaches it, as every asyncAfter the arms above pass stands a job.
    else if after && !element.jobAfter then some "job.asynchronous.noOutflow"
    else if after && element.outgoing.isEmpty && (site.keepsScope || !site.compensationBoundaries.isEmpty) then some "job.asynchronous.noOutflowScope"
    else if unstood && !hostWaits && !element.standsHandler && !element.standsParent then some "job.asynchronous.effectHost"
    else none
  | none, some (_, payload) =>
    let before := payload.envelope.asyncBefore
    let after := payload.envelope.asyncAfter
    if !(before || after) then none
    else if payload.linkCatch?.isSome || payload.linkThrow?.isSome then some "job.asynchronous.link"
    else if site.endOnly then some "job.asynchronous.event"
    else if before && site.eventBasedTarget then some "job.asynchronous.eventBasedTarget"
    else if before && element.beginsImplicitly then some "job.asynchronous.implicitStart"
    else if after && element.outgoing.isEmpty && site.keepsScope then
      some "job.asynchronous.noOutflowScope"
    else if after && element.outgoing.length > 1 && site.keepsScope then
      some "job.asynchronous.scopeOutflows"
    else none
  -- A Gateway's marks, or none: a start Event's are read before (`startPosition`).
  | none, none => if element.jobBefore && element.beginsImplicitly then some "job.asynchronous.implicitStart" else none

/-- An asynchronous continuation no job stands for, which the kernel would run inside the input that reaches it
(CIB-EXT-0027, CIB-LIM-0139), is refused, so under every profile the only crossed mark of an admitted program is an
effect host's `asyncBefore` (`Laws.AdmissionRegistry.effectHostMarked_of_admit`). Under `orderInvariant` that one is
refused too (DC8, owner decision 2026-12-09; root decision OD-1, T53: the kernel still crosses it inside the input), as
are a compensation handler's marks, so no admitted program there carries a mark `marks` reads
(`Laws.AdmissionRegistry.unmarked_of_admit`). Under `declarationDepthFirst` an effect host's `asyncBefore` keeps its
effect's wait (PLAN:J design D), and a plain compensation handler's marks are inert, as in CIB (CIB-LIM-0042). A loop
whose instances stand their own `asyncBefore` jobs is admitted under both schedules (R-01): each instance is staged behind
its job (`Program.stagesInstances`), whose run begins it as the input's first work, so no input crosses its mark and
neither schedule reads a run order there. The jobs the refused positions need meet a hub (`FrameAlongside.signalBegin`, the Multi-Instance ordering laws; root decision
2026-12-10, CIB-LIM-0139). -/
def deferredContinuation (schedule : BranchSchedule) (site : EventSite) (element : Element) : Option String :=
  match schedule with
  | .declarationDepthFirst => deferredPosition true site element
  | .orderInvariant => deferredPosition false site element

/-- A start Event's marks (R-37), each its position's code or none: its `asyncBefore` stands its job where the scope
occurrence its instance or Scope entered declares it, the root's (`Program.standingStart?`), an Event Sub-Process's or a
Sub-Process's (`Program.standingScopeStart?`), where `job-unplaced` is proved unreachable
(`Proofs.Step.registered_startPlaced`, `registered_scopeStartPlaced`); a called process's start (`calledLevel`) stands its
job in the called root (`Program.startStands`), whose placement no proof covers yet (`job.asynchronous.calledStart`); and
its `asyncAfter` leaves by jobs whose placement is the debt of every element's (`job.asynchronous.start`). -/
def startPosition (calledLevel : Bool) (envelope : EventEnvelope) : Option String :=
  if envelope.asyncAfter then some "job.asynchronous.start"
  else if calledLevel then some "job.asynchronous.calledStart"
  else none

/-- What an Event's or Gateway's envelope carries (`EventEnvelope`), each refused while carried (AD3), since the kernel
reads none of it but an Event's inputs (`Kernel.Feature.Work.enterEvent`), whose admission is a stage of its own (R-16): an End's output parameters, which CIB refuses at deployment (`BpmnParse.java:4851-4853`), first
(`event.inputOutput.endOutput`); then any parameter (`event.inputOutput`), which would make the Event a variable scope
(`:4800-4815`), whatever its source, so a structured one gets this code before any mapping rule reads it, and whose
lifting widens `Ctx.rerunsOutputs` (CIB-LIM-0006) to an intermediate Event with outputs, which CIB admits (`:4829`);
then the job settings in `jobs`' order, a retry cycle refused where `admits` does not read it; then an asynchronous
continuation, refused as `asynchronous` names it for the element's position (`job.asynchronous.<position>`), a start's,
or, with `asynchronous` none, an intermediate or End Event's, a boundary's or a Gateway's, which stands a job and is left
to `deferredPosition`, the one owner of a mark's position. -/
def eventEnvelope (admits : String → Bool) (asynchronous : Option String) (finish : Bool) (envelope : EventEnvelope) :
    Option String :=
  if finish && !envelope.outputs.isEmpty then some "event.inputOutput.endOutput"
  else if !(envelope.inputs.isEmpty && envelope.outputs.isEmpty) then some "event.inputOutput"
  else if envelope.retryCycles.length > 1 then some "job.retryCycleRepeated"
  else if envelope.exclusive.isSome then some "job.exclusive"
  else if let some code := envelope.retryCycles.findSome? (retryCycleRefusal admits) then some code
  else if let some code := priorityRefusal envelope.priorities then some code
  else if envelope.asyncBefore || envelope.asyncAfter then asynchronous
  else none

/-- The names CIB installs from the model as variables an expression may read: every element's parameter targets and
loop item names, and its work's names (`workNames`). A process-level item is none, since CIB parses no Property, Data
Object or process I/O specification (`BpmnParse.java:726`). -/
def declaredNames (program : Program) : List String :=
  program.elements.flatMap fun element =>
    let loop := (element.envelope?).bind (·.multiInstance)
    ((element.envelope?).map (fun envelope => writtenTargets (envelope.inputs ++ envelope.outputs))).getD [] ++
      ((loop.map fun loop => loop.elementVariable.toList ++ loop.inputDataItem.toList ++
        loop.inputDataItemName.toList).getD []) ++
      ((element.activity?).map (fun (_, payload) => workNames payload.work)).getD []

/-- CIB resolves a delegate token against the variables before its beans (`JuelExpressionManager.java:144-150`), so a
declared name equal to it shadows the handler and the job fails (CIB-LIM-0017). -/
def delegateRoot (program : Program) : Option String → Option String
  | none => none
  | some token => if (declaredNames program).contains token then some "work.handlerKeyName" else none

/-- An instantiating Receive Task starts its Process (BPMN 2.0.2 §10.3.3, Table 10.10), which pinned CIB never reads
(CIB-LIM-0008) (PC-BASIC-04). A Data Output of a Receive Task with a Message must be equivalent to the Message's
ItemDefinition (§10.4.1, "Receive Task Mapping"); equivalence is read narrowly as the same ItemDefinition identifier,
both absent included, and any other pair is refused (`work.receive.dataOutputItem`), a forward-compatible restriction
the carried identifiers keep open. The task has "at most outputSet set and at most one Data Output" (§10.4.1), so a
second of either is refused (`work.receive.dataOutputs`). Its payload reaches scope only through Data Associations that
read its Data Output (`Kernel.Feature.Work.triggerActivity`); an input mapping, or an output mapping of another kind
or source, is refused as on work that maps no data (`activity.inputMappings`, `activity.outputMappings`). Under name
addressing a Receive Task with a Message subscribes by its name as a Message Event does (`BpmnParse.java:2753-2759`),
so a missing or blank name is refused (CIB-LIM-0022). -/
def receive (options : ProfileOptions) (work : ReceiveWork) (envelope : Envelope) : Option String :=
  let unnamed := options.messageNames == .addresses && work.message.messageRef.isSome
  let readsDataOutput (mapping : Mapping) : Bool :=
    mapping.dialect == .dataAssociation && mapping.source.expression?.any fun
      | .variable name => work.dataOutputs.any (·.id == name)
      | .juel _ => false
      | .simpleBoolean _ => false
      | .literal _ => false
      | .foreign _ _ => false
      | .unread _ => false
      | .script _ _ => false
  if work.instantiate then some "work.receive.instantiate"
  else if !work.message.correlation.isEmpty then some "work.receive.correlation"
  else if work.message.messageRef.isSome && work.dataOutputs.any (·.itemRef != work.message.itemRef) then
    some "work.receive.dataOutputItem"
  else if work.dataOutputs.length > 1 || work.outputSets > 1 then some "work.receive.dataOutputs"
  else if !envelope.inputs.isEmpty then some "activity.inputMappings"
  else if !envelope.outputs.all readsDataOutput then some "activity.outputMappings"
  else
    match work.message.name with
    | none => if unnamed then some "message.unnamed" else none
    | some (.literal text) => if unnamed && text.toList.all (· ≤ ' ') then some "message.unnamed" else none
    | some (.expression _) => some "work.receive.messageExpression"

/-- The called process's Data Associations correspond to the Call's by position (BPMN 2.0.2 §10.3.6): the kernel reads
exactly one input and one output Data Association, the scalar interface the reader resolves; anything else, or a mix
with CIB variable mappings, has no correspondence it could read. -/
def dataCorrespondence (work : CallWork) : Option String :=
  let isData (mapping : Mapping) : Bool := mapping.dialect == .dataAssociation
  let inputs := copiedMappings work.inputs
  let outputs := copiedMappings work.outputs
  let mappings := inputs ++ outputs
  if mappings.any isData && (inputs.length != 1 || outputs.length != 1 || !mappings.all isData) then
    some "work.call.dataCorrespondence"
  else none

/-- CIB drops a Call output whose target is a Multi-Instance counter before writing it
(`CallableElementActivityBehavior.java:48,135,160-166`); the counters belong to the loop (BPMN 2.0.2 Table 10.30)
(PC-SCOPE-04). `loopCounter` is not among them: CIB's list holds only the three instance counts. -/
def multiInstanceCounters : List String := multiInstanceCounterNames.erase "loopCounter"

/-- A Call binds the latest version in every profile; under `cibKey` also its caller's own `deployment` and a literal
`version` or `versionTag` (CIB-EXT-0045), each resolved when its caller is deployed. CIB resolves a version or tag an
expression gives at each invocation (`CallableElementUtil.java:75-103`), which binding at deployment cannot
(CIB-LIM-0032). -/
def callBinding (resolution : CalledElementResolution) (binding : CallBinding) : Option String :=
  match resolution, binding with
  | _, .latest => none
  | .qualifiedName, _ => some "work.call.binding"
  | .cibKey, .deployment => none
  | .cibKey, .version (.literal _) => none
  | .cibKey, .versionTag (.literal _) => none
  | .cibKey, .version (.expression _) => some "work.call.bindingExpression"
  | .cibKey, .versionTag (.expression _) => some "work.call.bindingExpression"

/-- The carried process a Call on `header`'s element binds, when its selector admits exactly one. -/
def boundProcess (program : Program) (header : Header) (work : CallWork) : Option CalledProcess :=
  match program.calledProcessFor program.options.calledElementResolution (program.caller header) work with
  | [process] => some process
  | _ => none

/-- The carried processes the Calls on `process`'s elements bind. -/
def callees (program : Program) (process : CalledProcess) : List CalledProcess :=
  program.elements.filterMap fun element =>
    if ((program.processOf element.header).map (·.definition)) == some process.definition then
      element.activity?.bind fun (header, payload) => payload.work.call?.bind (boundProcess program header ·)
    else none

/-- Whether `origin` is in `frontier` or among the processes its Calls bind, transitively. Each process is expanded
once (`seen`), so the search is linear in the carried processes, which also bound its rounds (`fuel`). -/
def callsInto (program : Program) (origin : DefinitionRef) : Nat → List DefinitionRef → List CalledProcess → Bool
  | 0, _, _ => false
  | fuel + 1, seen, frontier =>
    let fresh := (frontier.filter (!seen.contains ·.definition)).eraseDupsBy (·.definition == ·.definition)
    fresh.any (·.definition == origin) ||
      (!fresh.isEmpty && callsInto program origin fuel (seen ++ fresh.map (·.definition)) (fresh.flatMap (callees program)))

/-- A Call invokes its called process at a None Start Event (BPMN 2.0.2 §10.5.2, `BPMN-2.0.2.md:7348`, `:7374`), the start
`Feature.Work.Call.invoke` begins (`Program.calledStart?`), so a bound process with none is refused, whatever its
triggered starts. CIB starts such
a process at its one start, triggered or not, and at no start if it has several (`BpmnParse.java:985-1003`,
`PvmExecutionImpl.java:223`), which no profile selects (CIB-LIM-0199). -/
def calledStart (program : Program) (header : Header) (work : CallWork) : Option String :=
  match boundProcess program header work with
  | some process => if (program.calledStart? process).isSome then none else some "work.call.calledWithoutNoneStart"
  | none => none

/-- A Call on a carried process whose callee leads back to that process is recursion, which CIB runs as a new instance
per invocation and assembly-time binding refuses (CIB-LIM-0034), as a call of the root process is. -/
def cycle (program : Program) (header : Header) (work : CallWork) : Option String :=
  match program.processOf header, boundProcess program header work with
  | some own, some callee =>
    if callsInto program own.definition (program.processes.length + 1) [] [callee] then some "work.call.cycle" else none
  | _, _ => none

/-- A Call's Data Associations correspond to its callee's by position (BPMN 2.0.2 §10.3.6), which the reader resolves
only within the caller's document; a callee of another deployment has no correspondence the program carries
(CIB-LIM-0035). -/
def dataAcrossDeployments (program : Program) (header : Header) (work : CallWork) : Option String :=
  let deployment := (program.caller header).deployment
  if (copiedMappings (work.inputs ++ work.outputs)).any (·.dialect == .dataAssociation) &&
      ((boundProcess program header work).map (·.definition.deployment)).any (· != deployment) then
    some "work.call.dataAcrossDeployments"
  else none

/-- A Call names a called process literally that the program carries, not the root process, binds as its profile
admits (`callBinding`), carries no business key or tenant and maps its data explicitly; its mappings live in `CallWork`,
never in the envelope. Under `CalledElementResolution.qualifiedName` the literal is a QName, and one whose prefix has no
namespace binding names nothing (`Semantic.xsd:149`). A carried process eligible for the Call's caller must answer the
name before the binding is read, and exactly one the whole selector (`Program.calledProcessFor`); a Call on a carried
process binds at that process's deployment and tenant (`Program.caller`, PC-SCOPE-03). -/
def call (program : Program) (header : Header) (work : CallWork) : Option String :=
  let resolution := program.options.calledElementResolution
  let caller := program.caller header
  let element : Option String :=
    match work.calledElement with
    | .literal _ =>
      if resolution == .qualifiedName && work.calledQName.isNone then some "work.call.calledElementUnbound"
      else if program.callsRoot resolution work then some "work.call.rootProcess"
      else if program.processes.any (fun process =>
          process.definition.eligibleFor caller.deployment && work.namesDefinition resolution process.definition) then none
      else some "work.call.calledProcessMissing"
    | .expression _ => some "work.call.calledElementExpression"
  let selected : Option String :=
    match program.calledProcessFor resolution caller work with
    | [_] => none
    | [] => some "work.call.calledProcessMissing"
    | _ :: _ :: _ => some "work.call.ambiguous"
  element <|> callBinding resolution work.binding <|> selected <|> calledStart program header work <|>
    cycle program header work <|>
    (if (copiedMappings work.outputs).any (multiInstanceCounters.contains ·.target) then
       some "work.call.multiInstanceCounterOutput"
     else if !work.businessKeys.isEmpty && program.options.calledBusinessKey == .refused then some "work.call.businessKey"
     else if work.businessKeys.length > 1 then some "work.call.businessKeyRepeated"
     else if work.tenant.isSome then some "work.call.tenant"
     else if (allVariables (work.inputs ++ work.outputs)).any id then some "mapping.local"
     else if !(allVariables (work.inputs ++ work.outputs)).isEmpty then some "work.call.propagateAll"
     else dataCorrespondence work <|> dataAcrossDeployments program header work)

/-- A Business Rule Task names a decision among the DMN resources deployed with its own document, which a copy of
another deployment's process does not carry (CIB-LIM-0036). -/
def ruleAcrossDeployments (program : Program) (header : Header) : Option String :=
  if (program.processOf header).any (·.definition.deployment.any (some · != program.identity.deployment)) then
    some "work.rule.acrossDeployments"
  else none

/-- A User Task field under the profile's evaluator: a literal `admitted` reads, or under `Evaluator.juel` an expression
the Task fields level reads (`reading`), which `Kernel.Feature.Work.userTaskDetail` evaluates when the task opens; under
Simple Boolean an expression is refused as `refusal`. -/
def taskField (options : ProfileOptions) (reading : Expression → Option String) (refusal : String)
    (admitted : String → Bool) : Option ValueSource → Option String
  | none => none
  | some (.literal value) => if admitted value then none else some refusal
  | some (.expression body) => if options.evaluator == .juel then reading body else some refusal

/-- CIB's built-in form field types without configuration (`ProcessEngineConfigurationImpl#initFormTypes`); an `enum`
field's values are not carried. CIB refuses a field without an id or type at deployment
(`DefaultFormHandler#parseFormField`, `FormTypes#parseFormPropertyType`). -/
def formFieldTypes : List String := ["string", "long", "boolean", "date"]

/-- The codes one form holder's refusals carry. -/
structure FormCodes where
  key : String
  ref : String
  field : String

def userFormCodes : FormCodes := { key := "work.user.formKey", ref := "work.user.formRef", field := "work.user.formField" }
def startFormCodes : FormCodes := { key := "start.formKey", ref := "start.formRef", field := "start.formField" }

/-- The one rule for a form, on a User Task and on an initial start alike, since CIB reads both with one
`DefaultFormHandler` (`DefaultFormHandler.java:76-200`): an expression-valued key waits for the Task fields JUEL level, a
reference names a deployed form the kernel has none of (OD6), and a field needs an id and one of `formFieldTypes`. -/
def form (codes : FormCodes) (metadata : FormMetadata) : Option String :=
  if metadata.key.any (·.literal?.isNone) then some codes.key
  else if metadata.ref.isSome then some codes.ref
  else if metadata.fields.any (fun (key, type) => key.isEmpty || !formFieldTypes.contains type) then some codes.field
  else none

/-- Where a start's `camunda:initiator` sits: on a process-level start (`processLevel`), of a process only a Call starts
(`called`, a carried process), beside the names its level's starts give (`named`). -/
structure InitiatorPlace where
  processLevel : Bool
  called : Bool
  named : List String

/-- A Start Event's `camunda:initiator`, which names the variable CIB sets to the starting user and keeps on the process
definition from whichever start names it (`BpmnParse.java:1006-1012`). An empty name is refused first, under every
profile (`start.initiator.blank`): CIB reads the attribute untrimmed and would install a variable named `""`, which no
witness shows. CIB reads it on a process-level start only and ignores it on a Sub-Process's or an Event Sub-Process's
(`BpmnParse.java:955-959`), which every profile refuses (`start.initiatorScope`); on a process-level start it is admitted
only under `Initiator.installsActor` (`start.initiator`). A called process's is refused (`start.initiator.called`): CIB
installs the user of whichever command reaches the Call, which the kernel splits across inputs. Two starts of one process
naming different variables are refused (`start.initiator.conflicting`), since CIB keeps whichever it parses last. -/
def initiator (options : ProfileOptions) (place : InitiatorPlace) : Option String → Option String
  | none => none
  | some name =>
    if name.isEmpty then some "start.initiator.blank"
    else if !place.processLevel then some "start.initiatorScope"
    else if options.initiator == .refused then some "start.initiator"
    else if place.called then some "start.initiator.called"
    else if place.named.any (· != name) then some "start.initiator.conflicting"
    else none

/-- A Start Event's `camunda:initiator` (`initiator`) and its form. CIB reads a start's form only on its process's initial
start (`initial`, `Admission.Flow.initialStart`) and drops any other without a trace, which every profile refuses
(`start.form.notInitial`). An initial start's form follows the User Task form's rule (`form`) and is admitted only under
`StartForm.initialMetadata` (`start.form`). -/
def startExtensions (options : ProfileOptions) (place : InitiatorPlace) (initial : Bool) (payload : StartPayload) : Option String :=
  if let some code := initiator options place payload.initiator then some code
  else if payload.form.declaresForm && !initial then some "start.form.notInitial"
  else if let some code := form startFormCodes payload.form then some code
  else if payload.form.declaresForm && options.startForm == .refused then some "start.form"
  else none

/-- The refusal of a User Task's task listeners (`TaskListener`): a `timeout` listener first, whose Timer the kernel opens
beside the task (R-N4) and whose body it cannot run (`work.user.timeoutListener`), then a script listener, which needs a
script host (`listener.task.script`, R-67), then every other (`listener.task.profile`): the kernel runs no task listener
until R-18 gives one a body. -/
def taskListenerRefusal (listeners : List TaskListener) : Option String :=
  if listeners.any (·.event == some "timeout") then some "work.user.timeoutListener"
  else if listeners.any (·.implementation.any ListenerImplementation.scripted) then some "listener.task.script"
  else if listeners.isEmpty then none
  else some "listener.task.profile"

/-- The User Task fields (PC-HUM-02), each a literal or, at the Task fields level, an expression (`taskField`); a
literal date outside `Moment.taskDate?` and a literal priority outside `taskPriority?` stay refused. The name is one of them:
pinned CIB evaluates it (`BpmnParse.java:2829-2831`), and so is the description under `TaskDescription.published`
(CIB-EXT-0050), which is inert otherwise. A literal candidate entry CIB splits into an empty entry, one Java's `trim` left
empty included, CIB publishes as a candidate with the empty ID, which the canonical result cannot hold (CIB-EXT-0011).
A literal assignee, and each user or group a literal candidate entry names, is at most `Bounds.keyBytes` UTF-8 bytes, as a
computed one is (`Ctx.identifier`); PostgreSQL keeps 255 characters of each for CIB.
Its task listeners are refused (`taskListenerRefusal`): a timeout listener's Timer runs, but no listener has a body to
run yet (R-18).
A property that writes is refused (`work.user.property`) until the reader reads one (R-51); one without a write only makes
the task a scope (`Work.scopeInLoop`). -/
def userTask (options : ProfileOptions) (reading : Bool → Expression → Option String) (task : UserWork) : Option String :=
  let always (_ : String) : Bool := true
  let names (value : String) : Bool := value.utf8ByteSize ≤ options.bounds.keyBytes
  let named (value : String) : Bool := (candidateSplit value).all names
  let readableDate (value : String) : Bool := (Moment.taskDate? value).isSome
  let field := taskField options (reading false)
  let date (refusal : String) := taskField options (reading true) refusal readableDate
  let splitsEmpty : ValueSource → Bool := fun
    | .literal value => (candidateSplit value).any String.isEmpty
    | .expression _ => false
  let assignee := field "work.user.assignee" names task.assignee
  let users := task.candidateUsers.findSome? (field "work.user.candidateUsers" named ∘ some)
  let dueDate := date "work.user.dueDate" task.dueDate
  let followUpDate := date "work.user.followUpDate" task.followUpDate
  let priority := field "work.user.priority" (fun value => (taskPriority? value).isSome) task.priority
  let groups := task.candidateGroups.findSome? (field "work.user.candidateGroupExpression" named ∘ some)
  let description := if options.taskDescription == .published then
    field "work.user.description" always task.description else none
  if assignee.isSome then assignee
  else if (task.candidateUsers ++ task.candidateGroups).any splitsEmpty then some "work.user.emptyCandidate"
  else if users.isSome then users
  else if let some code := form userFormCodes task.form then some code
  else if dueDate.isSome then dueDate
  else if followUpDate.isSome then followUpDate
  else if priority.isSome then priority
  else if groups.isSome then groups
  else if description.isSome then description
  else if let some code := taskListenerRefusal task.taskListeners then some code
  else if !task.propertyWrites.isEmpty then some "work.user.property"
  else field "work.user.name" always task.name

/-- The `scriptFormat` names CIB runs on its JavaScript engine, compared ignoring ASCII case: `javascript` and `ecmascript`
by name (`DefaultScriptEngineResolver.java:76-89`), `js` by the engine's own (probe P1, 2026-11-12). -/
def javascriptFormats : List String := ["javascript", "ecmascript", "js"]

/-- Whether `format` names CIB's JavaScript engine; the host's evaluator asks this, so admission owns the list. -/
def isJavascriptFormat (format : String) : Bool := javascriptFormats.contains format.toLower

/-- A source CIB evaluates as a JUEL expression before it runs the value as the script: its text after the characters
Java's `trim` drops starts with `${` or `#{` (`ScriptUtil.java:89-93,192-194`, `StringUtil.java:58-61`). -/
def sourceExpression (source : String) : Bool :=
  let text := source.dropWhile (· ≤ ' ')
  text.startsWith "${" || text.startsWith "#{"

/-- A Script Task ([script semantics](../../docs/kernel/semantics/SCRIPT-SEMANTICS-SPEC.md)). The standards profile
names no script language and refuses every one. Under `ScriptTask.javascript` it is admitted as an inline JavaScript
source; a Script referenced by `camunda:resource` has no source in the program, and one with neither a source nor a
resource CIB refuses at deployment (`ScriptUtil.java:66-75`). -/
def script (options : ProfileOptions) (work : ScriptWork) : Option String :=
  if work.resource.isSome then some "work.script.resource"
  else match options.scriptTask with
    | .refused => some "work.script"
    | .javascript =>
      if !work.format.any isJavascriptFormat then some "work.script.language"
      else match work.source with
        | none => some "work.script.source"
        | some source => if sourceExpression source then some "work.script.sourceExpression" else none

/-- A declared implementation's text, which OD1 makes the opaque handler key: one Java's `trim` leaves empty names no
handler (CIB ignores a blank `class` or `expression` and refuses the task, and fails a blank delegate expression when it
runs, `BpmnParse.java:2286-2304`); one over `Bounds.keyBytes` would not fit the host's identifiers; an external task
whose topic is not the literal its text keys, an expression CIB evaluates per execution (`BpmnParse.java:2468-2478`,
`:4870-4876`), a routing the host does not model, a forward-compatible restriction. -/
def declaredImplementation (bounds : Bounds) (declared : DeclaredImplementation) : Option String :=
  if declared.text.toList.all (· ≤ ' ') then some "work.service.blankImplementation"
  else if declared.text.utf8ByteSize > bounds.keyBytes then some "work.service.implementationTooLong"
  else if declared.family == .externalTask && (declared.topic.bind (·.literal?)) != some declared.text then
    some "work.service.topicExpression"
  else none

/-- An external task's error definition, which `Kernel.Feature.Work.definedError` evaluates on its worker's report
(CIB-EXT-0066): its expression under `Evaluator.juel` as the Task fields level reads it (`reading`), refused under Simple
Boolean, which CIB does not read; and its `camunda:errorCodeVariable` or `errorMessageVariable`, which CIB parses and
nothing on the throwing side reads (`BpmnParse.java:3365-3386`), so a model carrying one expects what CIB does not do, a
forward-compatible restriction (R-N3 E5). -/
def errorDefinition (options : ProfileOptions) (reading : Expression → Option String)
    (definition : ExternalErrorDefinition) : Option String :=
  if definition.codeVariable.isSome || definition.messageVariable.isSome then
    some "work.service.externalErrorDefinition.variables"
  else definition.expression.bind fun body =>
    if options.evaluator == .juel then reading body else some "work.service.externalErrorDefinition.expression"

/-- A declared implementation's `camunda:properties`, read only by an external task's worker. -/
def externalProperties (family : ImplementationFamily) (properties : List ExtensionProperty) : Option String :=
  match family with
  | .externalTask => if properties.isEmpty then none else some "work.service.externalProperties"
  | .javaClass => none
  | .delegateExpression => none
  | .expression => none

/-- Service work without a binding has no handler to invoke (CIB-LIM-0051), and so has one whose descriptor the
declared implementation keys unless the profile selects `ImplementationKeys.opaque` (OD1). The work of a Task carrying the
`bpmnLean:taskDefinition` extension is refused under `ConfiguredTask.refused`, since CIB ignores the extension and passes
the Task through (CIB-LIM-0011). A result variable is read only beside a `camunda:expression`: CIB refuses one beside a
class or delegate expression and drops one beside an external task (`BpmnParse.java:2287-2297`, `2553-2561`). Field
injection is not modeled (scope row 76). CIB hands an external task's `camunda:properties` to its worker
(`LockedExternalTaskImpl.java:184`), an input the handler contract does not carry (O-A2-1), so an external task with
properties is refused (`work.service.externalProperties`); beside every other family CIB reads them nowhere, so they are
admitted and run nothing (CIB-AGR-0037). A `camunda:connector` is refused first (`work.service.connector`): CIB runs it
in place of any implementation, a call whose effect contract is not designed (R-39). -/
def service (options : ProfileOptions) (reading : Expression → Option String) (work : ServiceWork) : Option String :=
  if work.connector.isSome then some "work.service.connector"
  else if work.taskDefinition && options.configuredTask == .refused then some "work.configuredTask"
  else if work.keyed && options.implementationKeys == .refused then some "work.service.unboundImplementation"
  else (work.declared.bind (declaredImplementation options.bounds)) <|>
    (work.declared.bind fun declared => declared.errorDefinitions.findSome? (errorDefinition options reading)) <|>
    (work.declared.bind fun declared => externalProperties declared.family work.properties) <|>
    (if work.resultVariable.isSome && (work.declared.map (·.family)) != some .expression then some "work.service.resultVariable"
    else if !work.fields.isEmpty then some "work.field"
    else if work.protocol.isEmpty || work.operation.isEmpty then some "work.service.unboundImplementation" else none)

/-- Under `declarationDepthFirst`, an external task whose completion could take two or more flows: CIB completes one from
outside any loop (`ExternalTaskEntity.java:390`), so its leave takes its flows last first, and so does the leave of a
scope its completion ends (CIB-EXT-0027); the kernel delivers every effect result as a delegate's, whose work CIB runs
inside the command that reached it, and takes them in declaration order. Refused are two or more outgoing flows, and
none, whose completion may end its scope, unless an `asyncAfter` marks it, which `job.asynchronous.noOutflowScope` then
refuses, as an external task holds a scope. A single flow orders nothing. A forward-compatible restriction until an effect result carries its resumption's class; under `orderInvariant`
no order is claimed. -/
def externalOutflows (options : ProfileOptions) (envelope : Envelope) (work : ServiceWork) : Option String :=
  match options.branchSchedule with
  | .orderInvariant => none
  | .declarationDepthFirst =>
    if work.declared.any (·.family == .externalTask) &&
        (envelope.outgoing.length > 1 || (envelope.outgoing.isEmpty && !envelope.asyncAfter)) then
      some "work.service.externalOutflows"
    else none

/-- A looping Call's input Data Associations: the reader reads the loop's item association as the Call's own input from
the `inputDataItem`, while each instance holds the item under the Data Input that association feeds (BPMN 2.0.2
Table 10.29, §10.3.6), and it reads the collection's association as a second input, so the called instance would not
receive the item and the Call would wait held for an input no write supplies. A forward-compatible restriction; CIB
performs no Data Association (CIB-LIM-0013). -/
def loopedCallInputs (envelope : Envelope) (work : CallWork) : Option String :=
  if envelope.multiInstance.isSome && (copiedMappings work.inputs).any (·.dialect == .dataAssociation) then
    some "work.call.multiInstanceDataInput"
  else none

/-- `reading` is how the Task fields level reads an expression at the element's site (`Kernel.Admission.Data.loopAt`),
which `Kernel.AdmissionRegistry` passes, since admission modules do not import each other. -/
def activity (program : Program) (header : Header) (payload : ActivityPayload) (reading : Bool → Expression → Option String) :
    Option String :=
  let work : Option String :=
    match payload.work with
    | .none => none
    | .manual => none
    | .user task => userTask program.options reading task
    | .receive work => receive program.options work payload.envelope
    | .service work => service program.options (reading false) work <|> externalOutflows program.options payload.envelope work
    | .send _ => some "work.send"
    | .script work => script program.options work
    | .rule work => ruleAcrossDeployments program header <|> Decision.task program header work payload.envelope
    | .call work => loopedCallInputs payload.envelope work <|> call program header work
  let read := traits payload.work
  work <|> delegateRoot program read.delegateRoot <|> workEnvelope program.options read payload.envelope

end Kernel.Admission.Work
