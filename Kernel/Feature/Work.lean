module

public import Kernel.Hooks
public import Kernel.Feature.Work.Call
public import Kernel.Feature.Work.UserTask

/-! # Work: what an Activity does

Owns matching on `Work`. An Activity's input mappings are evaluated once, when its occurrence begins, against the
variables visible from its scope occurrence; they become the Activity's local values (a User Task's published inputs,
an effect's arguments). A task without work completes at once; a User Task, a Service or Script Task's effect and a
Receive Task's Message open one item each, and the input that closes the item completes the Activity through the
pipeline. The boundaries of a Multi-Instance Activity belong to its body, so an instance arms none.

A BPMN error an effect reports leaves the Activity `raised`, then raises from it, so the catcher, which may be a
boundary of this Activity, finds nothing of the Activity left to interrupt. A technical failure turns the effect's item
into an incident with the same identity and attachments, which a retry turns back.
-/

public section

namespace Kernel.Feature.Work

/-- The sub-features Work joins through its own hooks record, since features never import each other
(ARCHITECTURE-SPEC "Modules and build shape"); `Kernel.Registry` fills it. `runDecision` is `Kernel.Feature.Decision.runDecision`:
the writes a decision task makes against the variables visible from its scope occurrence, and its evaluation, the
decision selected for its caller's deployment (`Program.decisionFor?`). `criteriaHold` is
`Kernel.Feature.Correlation.criteriaHold`: whether a delivery's API criteria hold for a Receive Task waiting in a scope
occurrence (CIB-EXT-0025). -/
structure WorkHooks where
  runDecision : Program → CallerRef → RuleWork → List (String × Value) →
      Except Failure (List (String × Value) × DecisionEvaluation) :=
    fun _ _ _ _ => .error (.semanticFailure .invariant "work-rule") -- a registry without the hook
  criteriaHold : State → ScopeOccurrenceId → List CorrelationMatch → Except Failure Bool :=
    fun _ _ _ => .error (.semanticFailure .invariant "work-criteria") -- a registry without the hook
  /-- `Kernel.Feature.Subscriptions.payloadBindings`: what a Message payload writes through the outputs that read it. -/
  payloadBindings : Ctx → Nat → List Mapping → Value → Except Failure (List (String × Value)) :=
    fun _ _ _ _ => .error (.semanticFailure .invariant "work-payload") -- a registry without the hook
  /-- `Kernel.Feature.Subscriptions.timerDetail`, of a Timer that may repeat, its job's priority the task's. -/
  timeoutDetail : Ctx → EvalContext → ElementId → TimerTrigger → Except Failure TimerDetail :=
    fun _ _ _ _ => .error (.semanticFailure .invariant "work-timeout") -- a registry without the hook
  /-- `Kernel.Feature.Listeners.calledListen`: the listeners for an event of the process a Call called, at the called root;
  a notification, so a registry without it runs none. -/
  calledListen : Ctx → CalledProcess → ListenerEvent → ScopeOccurrenceId → State → Outcome := fun _ _ _ _ state => .ok state
  /-- `Kernel.Feature.Subscriptions.openStarts`: open the Event Sub-Process starts of a Call's called root. -/
  openCalled : Ctx → ScopeOccurrenceId → State → Outcome :=
    fun _ _ _ => .error (.semanticFailure .invariant "work-open-called") -- a registry without the hook
  /-- What a Call stands in its called root for the called process's start marked `asyncBefore` (R-37): the start's job
  (`Kernel.Feature.Flow.standBefore`). -/
  standCalled : Ctx → ElementId → ScopeOccurrenceId → State → Outcome :=
    fun _ _ _ _ => .error (.semanticFailure .invariant "work-stand-called") -- a registry without the hook

/-- A Script Task's arguments: every variable visible from `scope`, one entry per name, its nearest owner's, in name
order ([script semantics](../../docs/kernel/semantics/SCRIPT-SEMANTICS-SPEC.md), item 3). The kernel cannot know
which names a script reads, so it commits them all when the effect opens. -/
def scriptSnapshot (program : Program) (state : State) (scope : ScopeOccurrenceId) : List (String × Value) :=
  ((state.visible program scope).foldl (fun (kept : Variables) entry => kept.insertIfNew entry.1 entry.2) ∅).toList

/-- Enter an Activity's or Event's frame, a scope occurrence of its own holding its inputs (CIB-EXT-0015): where it has
inputs, and where `framed` says it has one without any (`Program.framesElement`). The completion pipeline disposes of it
with the occurrence. -/
def enterInputs (framed : Bool) (header : Header) (inputs : List (String × Value)) (occurrence : Occurrence) (state : State) :
    State :=
  if inputs.isEmpty && !framed then state
  else ((state.recordOwned occurrence inputs).enterScope header.id occurrence.scope inputs (some occurrence.id) (frame := true)).1

/-- Whether an instance of a looping Activity is its own frame (R-49, clause 3): its scope occurrence holds its locals beside
its item, so the completion condition reads them (CIB-EXT-0018) and a submission naming one stays with the instance. CIB
makes the inner Activity no scope for its mappings, since the loop body isolates its instances already
(`BpmnParse.java:4801-4815`), but one whose work is a scope (`Work.scopeInLoop`) has its own below. A looping Call is left
out only so that every Call enters its frame in one way (`Laws.Work.enterLocal_call`): it has no inputs of its own
(`activity.inputMappings`). -/
def instanceFrames (payload : ActivityPayload) : Bool :=
  payload.envelope.multiInstance.isSome && !payload.work.scopeInLoop && payload.work.call?.isNone

/-- Enter the Activity's frame with its inputs: an instance's own scope occurrence, entered before it
(`instanceFrames`), else the Activity's (`enterInputs`). -/
def enterLocal (program : Program) (header : Header) (payload : ActivityPayload) (inputs : List (String × Value))
    (occurrence : Occurrence) (state : State) : State :=
  if instanceFrames payload then
    (state.recordWrites (state.bindingFacts occurrence.scope inputs (state.occurrenceSource occurrence.id))).bindLocals
      occurrence.scope inputs
  else enterInputs (program.framesElement (.activity header payload)) header inputs occurrence state

/-- A decision task (PC-AUTO-07, PC-AUTO-08) reads its inputs, which CIB holds as locals of the task's scope
(`BpmnParse.java:2357-2360`), and writes the mapped result outward from that scope, as `setVariable` on the task's
execution does (`DecisionEvaluationUtil.java:86`), so a task-local of the result's name holds it. The write is its
own signal ahead of the completion, so the outgoing conditions read it whatever the condition order; the outputs read
the result where that write left it, behind an earlier output's write of its name unless a task-local holds it
(`Ctx.outputReads`), and a result no output reads is no error. A loop instance's write applies at once through `write`
(`Data.writeOutputs`), so its completion offers it before the loop goes on (`Step.continueAfter`). -/
def evaluateDecision (hooks : WorkHooks) (write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome) (ctx : Ctx) (header : Header) (work : RuleWork) (occurrence : Occurrence)
    (state : State) : Outcome := do
  ctx.requireFrame state occurrence.element occurrence.id
  let scope := state.ownScope occurrence.id occurrence.scope
  let (writes, evaluation) ←
    hooks.runDecision ctx.program (ctx.program.caller header) work (state.evalContext ctx.program scope).variables
  let state := state.recordDecision { occurrence := state.keyOf occurrence, evaluation }
  let writer : Writer := { rule := .outward, source := .occurrence (state.keyOf occurrence) }
  let result ← if writes.isEmpty then .ok state
    else if occurrence.continuation.body?.isSome then write ctx scope writes writer state
    else .ok (state.signal (.write scope writes writer))
  .ok (result.signal (.complete occurrence.id .outgoing (.activity .activityLocals writes []) .outward))

/-- Whether the Activity occurrence `occurrence` begins past an `asyncBefore` boundary of its own, its loop's for an
instance (`behind`), where CIB runs its delegate in a job, so its effect records no issuer (`Ctx.recordedIssuer`). -/
def asyncBefore (ctx : Ctx) (state : State) (occurrence : Occurrence) : Bool :=
  behind ctx.program (state.keyOf occurrence)

/-- A User Task's properties as its entry writes them (R-51): each in document order, its source read where the task
stands and its value set outward from there with the task as writer, as CIB's `VariableDeclaration.initialize` runs each
one's non-local `setVariable` as the task's scope is created, before its input mappings (`VariableDeclaration.java:44-75`,
`ExecutionEntity.java:394-398`), so a later property reads an earlier one's write. An absent source rolls the command
back (`:49-52`), as an `ioParameter` mapping's does. Each write applies at once through `write`, since the inputs
evaluated next may read it. -/
def enterProperties (write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome) (ctx : Ctx)
    (occurrence : Occurrence) (properties : List Mapping) (state : State) : Outcome :=
  properties.foldlM (init := state) fun state property => do
    let values ← ctx.requireMappings (state.evalContext ctx.program occurrence.scope) [property]
    write ctx occurrence.scope values { rule := .outward, source := .occurrence (state.keyOf occurrence) } state

/-- An Activity's occurrence began. An input mapping whose source is unavailable, its own or a Call's copied one
(`Call.inputsUnavailable`, read in the frame the Call's invocation copies from, its inputs entered), makes the InputSet unavailable, and the occurrence waits for it ([BPMN 2.0.2 §10.4.2](../../docs/reference/bpmn-2.0.2/README.md)), held in
`FeatureSlots.held` until its scope occurrence is cleared, whether a token, a Scope's implicit start or a compensation
run began it (#104). A handler and a Multi-Instance instance count as begun by a token, so they may receive a Message or call a process; another
occurrence no token began may do a task without work, a User Task or a Service Task (`scope.implicitStart` at
admission). A `camunda:inputParameter`, whose unresolved expression is no unavailable Data Input, rolls the command back
instead of holding (`Ctx.evaluateMappings`). A User Task with properties that write decides its hold on its Data Input
Associations alone, the only mappings that hold, on the state the entry found; one that proceeds writes the properties
through `write` (`enterProperties`) and only then evaluates its inputs, which may read them, so a held occurrence has
written nothing and its release writes once (R-51). A property admission lets pass never feeds a Data Input
Association, so the inputs find every source the hold found. -/
def enterActivity (write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome) (ctx : Ctx)
    (header : Header) (payload : ActivityPayload) (occurrence : Occurrence) (state : State) :
    Except Failure (State × Option (List (String × Value))) := do
  let found := state.evalContext ctx.program occurrence.scope
  let properties := (payload.work.user?.map (·.propertyWrites)).getD []
  if properties.isEmpty then
    let some inputs ← ctx.evaluateMappings found payload.envelope.inputs | .ok (state.hold occurrence, none)
    let entered := enterLocal ctx.program header payload inputs occurrence state
    if payload.work.call?.any (Call.inputsUnavailable ctx · occurrence entered) then .ok (state.hold occurrence, none) else
    .ok (entered, some inputs)
  else
    let associations := payload.envelope.inputs.filter fun mapping => decide (mapping.dialect = .dataAssociation)
    let some _ ← ctx.evaluateMappings found associations | .ok (state.hold occurrence, none)
    let written ← enterProperties write ctx occurrence properties state
    let some inputs ← ctx.evaluateMappings (written.evalContext ctx.program occurrence.scope) payload.envelope.inputs
      | .error (.semanticFailure .invariant "property-made-inputs-unavailable")
    .ok (enterLocal ctx.program header payload inputs occurrence written, some inputs)

/-- `Hooks.enterEvent`: an Event's frame with its inputs (R-16), which read the enclosing scope occurrence as an
Activity's do. An Event has no InputSet to wait for, so a source without a value fails the command
(`Ctx.requireMappings`). -/
def enterEvent (ctx : Ctx) (header : Header) (payload : EventPayload) (occurrence : Occurrence) (state : State) : Outcome := do
  let inputs ← ctx.requireMappings (state.evalContext ctx.program occurrence.scope) payload.envelope.inputs
  .ok (enterInputs (ctx.program.framesElement (.event header payload)) header inputs occurrence state)

/-- Open the item an Activity of a waiting kind waits on (`Laws.Work.Waits`). -/
def openWork (kind : OpenKind) (occurrence : Occurrence) (state : State) : State :=
  state.openItem kind occurrence

/-- `Hooks.openTimers`: the Timers of a User Task's timeout listeners (R-N4), each on the task's job counter and hanging on
the task, opened by its begin after its boundaries, in declaration order (`ExecutionEntity.java:417-425`). -/
def openTimers (hooks : WorkHooks) (ctx : Ctx) (payload : ActivityPayload) (occurrence : Occurrence) (state : State) :
    Outcome :=
  ((payload.work.user?.map (·.timeouts)).getD []).foldlM (init := state) fun state timeout => do
    let context := state.evalContext ctx.program (state.ownScope occurrence.id occurrence.scope)
    let detail ← hooks.timeoutDetail ctx context occurrence.element timeout.trigger
    .ok (state.openSubscription (.timer detail) occurrence.element occurrence.scope (.timeout occurrence.id timeout.id)).1

/-- A timeout listener's Timer ran (R-N4): its item closes and its anchor completes by no flow, a repeating one opening its
next occurrence first; the task keeps waiting (`TimerTaskListenerJobHandler.java:38-54`). One without retries left is
refused first, as `Feature.Subscriptions.retriesExhausted` refuses any other Timer. The listener's body is R-18's. -/
def fireTimeout (item : OpenItem) (timer : TimerDetail) (at_ : Nat) (state : State) : Outcome :=
  if timer.incidentOpen then .error (.rejected "job-retries-exhausted")
  else if at_ == timer.deadlineMs && timer.deadlineMs ≤ state.logicalTimeMs then
    let closed := state.closeItem item.id
    let state := match timer.followUp with
      | none => closed
      | some next => (closed.openSubscription (.timer next) item.element item.scope item.site).1
    .ok (state.signal (.complete item.id.occurrence (.flows []) (.values []) .outward))
  else .error (.rejected "timer-not-due")

/-- What a Receive Task waits with. Its Message's name is a literal (`work.receive.messageExpression`), kept as a
subscription's is for an engine-wide publication under `MessageNames.addresses` (CIB-LIM-0022): CIB declares a Receive
Task's Message like any other subscription's (`BpmnParse.java:2745-2760`). -/
def receiveDetail (ctx : Ctx) (work : ReceiveWork) : MessageWaitDetail :=
  { channel := work.message.channel
    payload := !work.dataOutputs.isEmpty
    name := match ctx.program.options.messageNames with
      | .addresses => work.message.name.bind ValueSource.literal?
      | .description => none }

/-- `Hooks.behaveActivity`: what an Activity whose entry `enterActivity` made does, run on the state `state` its begin's
earlier stages left, from the state `arrived` its begin started from, with the inputs `inputs`; its begin opened its
boundaries. -/
def behaveActivity (hooks : WorkHooks) (write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome)
    (ctx : Ctx) (header : Header) (payload : ActivityPayload)
    (occurrence : Occurrence) (inputs : List (String × Value)) (arrived state : State) : Outcome := do
  let handler := scopeRole arrived occurrence.scope == .compensationHandler
  -- An instance of a Multi-Instance body, the only occurrence of a looping Activity this hook sees, follows the token
  -- its body began on; admission refuses a looping compensation handler (`compensation.handlerMultiInstance`).
  let begunByToken := occurrence.incoming.isSome || payload.envelope.multiInstance.isSome || handler
  match payload.work with
  | .none | .manual => do
    -- A plain or Manual Task completes with the empty submission; its output parameters, which admission admits only
    -- where they read the Task's own scope (`activity.outputMappings`), are written as it leaves (CIB-EXT-0031), as CIB
    -- runs any activity's (`BpmnParse.java:4828-4831`).
    .ok (state.signal (.complete occurrence.id .outgoing (.activity .outputSet [] []) .outward))
  | .user task => do
    let detail ← userTaskDetail ctx (state.evalContext ctx.program (state.ownScope occurrence.id occurrence.scope)) task inputs
    .ok (openWork (.userTask detail) occurrence state)
  | .receive work => do
    if !begunByToken then .error (.unsupported "scope-implicit-start") else
    .ok (openWork (.message (receiveDetail ctx work)) occurrence state)
  -- An effect host crosses its `asyncBefore` here (CIB-EXT-0001): CIB stands that mark as an `async-before` job, run as
  -- the effect, so the crossing numbers that job on the element's job counter before the effect opens
  -- (`State.crossJob`, CIB-OP-0008). An external task's priority is evaluated as CIB creates it, from the task's own
  -- frame (`Hooks.jobPriority`, `Program.taskPrioritySource`); any other effect is no job or external task of CIB's.
  | .service work => do
    let issuer ← ctx.recordedIssuer state (asyncBefore ctx state occurrence)
    let priority ← if work.declared.any (·.family == .externalTask) then
        jobPriority ctx (state.evalContext ctx.program (state.ownScope occurrence.id occurrence.scope))
          (ctx.program.taskPrioritySource occurrence.element)
      else .ok none
    let detail : EffectDetail :=
      { protocol := work.protocol, operation := work.operation, arguments := inputs, issuer, priority }
    .ok (openWork (.effect detail) occurrence (state.crossJob ctx.program occurrence))
  -- Admission refuses it (`work.send`).
  | .send _ => .error (.unsupported "work-send")
  | .script _ => do
    let issuer ← ctx.recordedIssuer state (asyncBefore ctx state occurrence)
    let detail : EffectDetail :=
      { protocol := scriptProtocol, operation := "javascript", arguments :=
        scriptSnapshot ctx.program state (state.ownScope occurrence.id occurrence.scope)
        issuer }
    .ok (openWork (.effect detail) occurrence (state.crossJob ctx.program occurrence))
  | .rule work => evaluateDecision hooks write ctx header work occurrence state
  | .call work =>
    if !begunByToken then .error (.unsupported "scope-implicit-start")
    else Call.invoke ctx header work occurrence (hooks.openCalled ctx) (hooks.standCalled ctx) state

/-- One Multi-Instance instance submits exactly its output data item, written locally to the instance. -/
def instanceOutput (loop : MultiInstance) (values : List (String × Value)) : Except Failure Unit :=
  match loop.outputDataItem, values with
  | some name, [(submittedName, _)] => if submittedName != name then .error (.rejected "undeclared-output") else .ok ()
  | some _, [] => .error (.rejected "output-unavailable")
  | _, _ => .error (.rejected "undeclared-output")

/-- The loop whose instance submits exactly its output data item: a Multi-Instance Activity's, unless the submission
installs variables (CIB-EXT-0005) and the loop declares none or `MultiInstanceOutputs.none` reads none (CIB-LIM-0001).
There CIB's `TaskService.complete` sets the instance's submission through its task execution as for any task. -/
def submittedItem (options : ProfileOptions) (envelope : Envelope) : Option MultiInstance :=
  envelope.multiInstance.filter fun loop => options.submission == .outputSet ||
    (options.multiInstanceOutputs == .aggregates && loop.outputDataItem.isSome)

/-- The frame an open item's outputs read (`Ctx.activityScope`): CIB evaluates an output parameter in the Activity's
execution (`OutputParameter.java:47`). -/
def outputScope (ctx : Ctx) (state : State) (item : OpenItem) : List (String × Value) × List (String × Value) :=
  ctx.activityScope state item.id.occurrence item.scope

/-- Under CIB's counters (`MultiInstanceCounters.cibLocals`, CIB-INT-0018) an instance's installed submission naming a
counter would rewrite CIB's loop state, which the kernel computes rather than holds: the body execution's `loopCounter`
and `nrOfInstances` that the next sequential instance reads (`SequentialMultiInstanceActivityBehavior.java:48-59`), or
the parallel body's `nrOfActiveInstances` and `nrOfCompletedInstances` that end it
(`ParallelMultiInstanceActivityBehavior.java:84-87,123`). The input data item is the instance's own local, which no
later step reads, so it is no such name. `Kernel.Feature.MultiInstance` refuses a result so named with the same code. -/
def shadowsCounter (ctx : Ctx) (envelope : Envelope) (values : List (String × Value)) : Bool :=
  envelope.multiInstance.isSome && ctx.program.options.multiInstanceCounters == .cibLocals &&
    values.any fun (name, _) => multiInstanceCounterNames.contains name

/-- Under a profile whose submission installs variables (CIB-EXT-0005) the completion first writes every submitted
value from the task's own local scope occurrence, as `TaskService.complete` sets it through the task's execution
(`AbstractVariableScope#setVariable`): a name the task holds as a local stays there and ends with the task, any other
reaches its nearest owner or the root. The write is its own signal ahead of the completion, so the outgoing conditions
read it even when they precede the outputs (CIB-INT-0011). The outputs then read the submitted values where that write
left them (`Ctx.outputReads`), a value no mapping reads being no error. Otherwise the submission is the task's OutputSet (`Ctx.completionOutputs`), which for a task without
outputs admits only the empty submission. A Multi-Instance instance submits its output data item instead where the
profile reads one (`submittedItem`); a name its loop's counters own is `unsupported` (`shadowsCounter`). A loop instance's write applies at
once through `write` (`Data.writeOutputs`), so the instance's completion offers it before the loop goes on
(`Step.continueAfter`). The scope-chain rule, when the profile selects it, applies first, from the task's own frame, so
the task's own locals are names it may submit (UTL-TASK-01; `Submission`). -/
def completeUserTask (write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome) (ctx : Ctx) (_ : Header) (payload : ActivityPayload) (item : OpenItem)
    (values : List (String × Value)) (state : State) : Outcome := do
  admitValues ctx.program.options.bounds (values.map (·.2))
  if let some limit := ctx.program.options.scopeChainSubmissionBytes then
    Submission.check ctx state (state.ownScope item.id.occurrence item.scope) limit values
  match submittedItem ctx.program.options payload.envelope with
  | some loop =>
    instanceOutput loop values
    -- A submission that installs variables also reaches the name's nearest owner or the root (CIB-EXT-0005); the slot
    -- keeps BPMN 2.0.2 §13.3.7.
    let installed ← if ctx.program.options.submission == .installsVariables then
        write ctx item.scope values { rule := .outward, source := state.occurrenceSource item.id.occurrence } state else .ok state
    .ok (installed.signal (.complete item.id.occurrence .outgoing (.values values) .own))
  | none =>
    match ctx.program.options.submission with
    | .installsVariables =>
      -- dynamic-only(extension CIB-LIM-0020): a submission's names are the run's data.
      if shadowsCounter ctx payload.envelope values then .error (.unsupported "multiInstance.resultShadowsInstance")
      ctx.requireFrame state item.element item.id.occurrence
      let scope := state.ownScope item.id.occurrence item.scope
      let writer : Writer := { rule := .outward, source := state.occurrenceSource item.id.occurrence }
      let installed ← if (state.occurrence? item.id.occurrence).any (·.continuation.body?.isSome) then write ctx scope values writer state
        else .ok (state.signal (.write scope values writer))
      .ok (installed.signal (.complete item.id.occurrence .outgoing (.activity .activityLocals values []) .outward))
    | .outputSet =>
      .ok (state.signal (.complete item.id.occurrence .outgoing (.activity .outputSet [] values) .outward))

/-- `Hooks.updateUserTask`: the task's item takes the detail `updatedTask` makes (`State.rekindItem`). -/
def updateUserTask (ctx : Ctx) (item : OpenItem) (task : UserTaskDetail) (update : UserTaskUpdate) (state : State) :
    Outcome := do
  let next ← updatedTask ctx task update (state.instanceSuspended item.scope)
  .ok (state.rekindItem item.id (.userTask next))

/-- Where the local values of an Activity's or throw Event's occurrence live (`localPlace`). -/
inductive LocalPlace where
  /-- The scope occurrence of the loop instance itself (`instanceFrames`). -/
  | instance
  /-- A frame of the occurrence's own, `none` once it no longer stands: a cancelled occurrence's, whose end listener's
  own operations go with it (R-18). -/
  | frame (scope : Option ScopeOccurrenceId)
  /-- The enclosing scope occurrence, in which no other path is live. -/
  | enclosing
  /-- The concurrent execution CIB runs the path on, which the kernel has no occurrence for (CIB-LIM-0099). -/
  | besidePath

/-- The one owner of which of R-49's clauses holds an occurrence's local values: the program says whether the element has a
frame (clauses 3 to 5), never the state. A frame that does not stand is `.frame none`, which `localTarget` answers by
its use. An element
without a frame takes clause 6: its enclosing scope occurrence `scope` while its path is the last there (`Ctx.lastPath`),
where CIB runs the path on the scope's own execution. -/
def localPlace (ctx : Ctx) (element : ElementId) (occurrence : OccurrenceId) (scope : ScopeOccurrenceId) (state : State) :
    LocalPlace :=
  let entry := ctx.program.element? element
  if entry.any ctx.program.framesElement then .frame (state.localScope? occurrence)
  else if (entry.bind (·.activity?)).any (instanceFrames ·.2) then .instance
  else if ctx.lastPath state scope occurrence then .enclosing
  else .besidePath

/-- Who asks `localTarget` where local values land: a completion, for its locals, or a host-run script or listener, for
its own operations (`VariableOp.setLocal`, `VariableOp.removeLocal`). -/
inductive LocalUse where
  | completion
  | operation

/-- The scope occurrence the local values of an occurrence in `scope` at `place` land in, the one owner of that choice
for a completion's locals (`localWrites`), a raised Call's (`raisedLocalTarget`) and a script's or listener's own
operations (`ownTarget`): its frame, or the enclosing `scope`; none for an instance's completion, whose locals are its
completion's own (`effectCompletion`). A frame that no longer stands drops an operation's local, R-18's meaning for a
cancelled occurrence's end listener, whose frame went with the removal; for a completion it is an invariant failure, a
begun occurrence of a framed element keeping its frame until its removal (R-49). An instance's own operation is refused: CIB runs a sequential
instance on the body's execution, which keeps the local for the next instance, and a parallel one on a concurrent
execution of its own (`SequentialMultiInstanceActivityBehavior.java:38-60`, `ParallelMultiInstanceActivityBehavior.java:73-79`;
retained `local-in-sequential-instances`, `local-in-parallel-instances`). A join drops a concurrent execution's locals and
the last path left merges them (`PvmExecutionImpl.java:1042-1051`, `:577-609`), so beside another path the value would
be lost or misplaced, and the command is refused. -/
def localTarget (place : LocalPlace) (scope : ScopeOccurrenceId) (use : LocalUse := .completion) :
    Except Failure (Option ScopeOccurrenceId) :=
  match place, use with
  | .instance, .completion => .ok none
  -- dynamic-only(mechanism PLAN:G): which instance runs is the run's; the body's or the instance's scope occurrence holds it
  | .instance, .operation => .error (.unsupported "local-operation-multi-instance")
  | .frame frame, .operation => .ok frame
  | .frame (some frame), .completion => .ok (some frame)
  | .frame none, .completion => .error (.semanticFailure .invariant "completion-frame-gone")
  | .enclosing, _ => .ok (some scope)
  -- dynamic-only(extension CIB-LIM-0099): whether another path is live is the run's
  | .besidePath, _ => .error (.unsupported "local-variable-beside-path")

/-- `ListenersHooks.ownTarget`: where the own operations of a listener at the element occurrence `occurrence` of
`element`, standing in `scope`, act (`localPlace`, `localTarget`); with no occurrence, a flow's take in `scope`, whose
path is CIB's scope execution while nothing else stands there and a concurrent execution otherwise. -/
def ownTarget (ctx : Ctx) (at_ : Option (ElementId × OccurrenceId)) (scope : ScopeOccurrenceId) (state : State) :
    Except Failure (Option ScopeOccurrenceId) :=
  match at_ with
  | some (element, occurrence) => localTarget (localPlace ctx element occurrence scope state) scope .operation
  | none => localTarget (if state.idle scope then .enclosing else .besidePath) scope .operation

/-- The local writes an occurrence in `scope` makes as it completes, queued where `localTarget` places them. -/
def localWrites (place : LocalPlace) (source : WriteSource) (scope : ScopeOccurrenceId) (locals : List (String × Value))
    (state : State) (offered : Bool := true) : Outcome :=
  if locals.isEmpty then .ok state
  else do
    match ← localTarget place scope with
    | none => .ok state
    | some target => .ok (state.signal (.write target locals { rule := .own, source, offered }))

/-- `localWrites`, but a loop instance's (`inLoop`) apply at once through `write` (`Data.writeOutputs`), so its completion
offers them before the loop goes on (`Step.continueAfter`, CIB-INT-0042). Their target stands as `localTarget`'s does for
a completion, the frame of a begun occurrence or its enclosing scope occurrence (`completion-frame-gone`). -/
def completionLocals (write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome) (ctx : Ctx)
    (inLoop : Bool) (place : LocalPlace) (source : WriteSource) (scope : ScopeOccurrenceId) (locals : List (String × Value))
    (state : State) : Outcome :=
  if !inLoop || locals.isEmpty then localWrites place source scope locals state
  else do
    match ← localTarget place scope with
    | none => .ok state
    | some target =>
      if state.stands target then write ctx target locals { rule := .own, source } state
      else .error (.semanticFailure .invariant "completion-frame-gone")

/-- A delivery's local values queued into its receiver's frame (`Ctx.frameWrite`), but a loop instance's applied there at
once through `write` (`Data.writeOutputs`), as its completion locals are (`completionLocals`), so its completion is its
only signal and offers them before the loop goes on (`Step.continueAfter`, CIB-INT-0042). -/
def deliveryLocals (write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome) (ctx : Ctx)
    (owner : OccurrenceId) (values : List (String × Value)) (state : State) : Outcome :=
  if !(state.occurrence? owner).any (·.continuation.body?.isSome) || values.isEmpty then ctx.frameWrite owner values state
  else do write ctx (← ctx.deliveryFrame owner state) values { rule := .own, source := state.occurrenceSource owner } state

/-- Where a raised Call's pass writes the local map `own` that reached the called root `root`: where the Call's return
writes it (`localPlace`, `localTarget`, R-50), a frame's staying with the Call, which a non-interrupting catch keeps;
`none` for nothing to write. -/
def raisedLocalTarget (ctx : Ctx) (root : ScopeOccurrence) (own : List (String × Value)) (state : State) :
    Except Failure (Option ScopeOccurrenceId) :=
  match root.element, root.occurrence, root.parent with
  | some element, some call, some caller =>
    if own.isEmpty then .ok none else localTarget (localPlace ctx element call caller state) caller
  | _, _, _ => .ok none

/-- What `PropagationHooks.callOutputs` writes when a raised Error or Escalation reaches the called root `root`
(`Call.raisedOutputs`): the outward map from the Call's own frame, then the local map at `raisedLocalTarget`, as CIB's
pass sets the two on the Call's execution in that order (`OutputVariablesPropagator.java:36-42`,
`CallableElementActivityBehavior.java:138-139`). Both apply at once through `write`, instead of a queued `Signal.write`,
since an outer Call's outputs read what an inner pass wrote; the local map's scope occurrence is looked up, as a queued
write's `requires` would check it stands, which the pass at a standing called root ensures
(`Proofs.Step.raisedCallLocals_stand`). -/
def raisedCallOutputs (write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome)
    (ctx : Ctx) (root : ScopeOccurrence) (state : State) : Outcome := do
  let ((scope, outward, source), own) ← Call.raisedOutputs ctx root state
  let written ← write ctx scope outward { rule := .outward, source } state
  match ← raisedLocalTarget ctx root own state with
  | none => .ok written
  | some target =>
    match state.scopeOf? target with
    | some entry => write ctx entry.id own { rule := .own, source } written
    | none => .error (.semanticFailure .invariant "raised-call-locals-without-scope")

/-- The local writes an Activity in `scope` makes before it raises a business Error, as CIB's delegate sets them on the
execution it throws on: without a frame, into the enclosing scope occurrence, where an Event Sub-Process that catches the
Error, the outputs of the Sub-Process it leaves and the path's unhandled end read them. Beside another path they go with
that path's concurrent execution, which an interruption deletes and `end(true)` removes, merging nothing
(`BpmnExceptionHandler.java:129-154`). A frame's or an instance's leave with it (`mappedErrorOutputs` reads
`Origin.patch`). -/
def raisedLocals (write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome) (ctx : Ctx)
    (place : LocalPlace) (source : WriteSource) (scope : ScopeOccurrenceId) (locals : List (String × Value))
    (state : State) : Outcome :=
  match place with
  | .instance => .ok state
  | .frame _ => .ok state
  | .enclosing => if locals.isEmpty then .ok state else write ctx scope locals { rule := .own, source } state
  | .besidePath => .ok state

/-- An effect's successful completion. Under `LocalValues.activityLocals` an instance that is its own frame
(`LocalPlace.instance`) writes its result values as locals of its scope occurrence, which stays until its completion
condition has run, so the condition reads them (CIB-EXT-0015; EXPRESSION-SEMANTICS-SPEC "Multi-Instance level", result
locals); every other completion writes its outputs outward. -/
def effectCompletion (place : LocalPlace) (rule : LocalValues) (occurrence : OccurrenceId)
    (own patch : List (String × Value)) : Signal :=
  let outward : Signal := .complete occurrence .outgoing (.activity rule own patch) .outward
  match place, rule with
  | .instance, .activityLocals => .complete occurrence .outgoing (.values patch) .own
  | .instance, .outputSet => outward
  | .frame _, _ => outward
  | .enclosing, _ => outward
  | .besidePath, _ => outward

/-- What an Activity that raised a business Error writes as it leaves, once the search for its catcher has decided:
`Kernel.Feature.Propagation` calls it through `PropagationHooks` with the values `installed` through the Activity's
frame, its own boundary's catch variables, or none when the search went on outward and any catch variables are already
written. Under `ErrorPathOutputs.mapped` CIB sets those on the task's execution before `deleteCascade` destroys it and
runs its output parameters (`BpmnExceptionHandler.java:146-154`, `PvmAtomicOperationCancelActivity.java:60`,
`PvmExecutionImpl.java:613-626`, `ExecutionEntity.java:521-525`). An installed value of a name the frame holds, an input
local or a value reported as a local, whoever reported it, is that local and ends with the Activity; any other is
written outward from the frame first, so an output of its name is written after it. The outputs read the result
`origin.patch` as a completion's do (`Ctx.completionOutputs`), an installed value in place of the reported one of its
name: CIB's `setVariable` replaces the local it meets (`AbstractVariableScope.java:327-346`), so the two are one value,
which only the outputs read before it is lost with the task, a peculiarity of CIB (CIB-EXT-0028). Both writes apply at
once through `write` (`Data.writeOutputs`), so that the interrupted host's outputs the search evaluates next read them;
the Activity's removal is Propagation's to queue (`hostLeaves`). -/
def mappedErrorOutputs (write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome)
    (ctx : Ctx) (origin : Origin) (installed : List (String × Value)) (state : State) : Outcome := do
  let some host := origin.host | .error (.semanticFailure .invariant "error-exit-without-host")
  ctx.requireFrame state origin.element host
  let envelope := (ctx.program.element? origin.element).bind (·.envelope?)
  let frame := state.localScope? host
  let held := (origin.patch ++ (frame.map state.ownVariables).getD []).map (·.1)
  let outward := installed.filter fun (name, _) => !held.contains name
  let reported := origin.patch.map fun (name, value) => (name, (installed.lookup name).getD value)
  let unreported := installed.filter fun (name, _) => !(origin.patch.map (·.1)).contains name
  let mappings := (envelope.map (·.outputs)).getD []
  let frameReads := ctx.activityScope state host origin.scope
  let written ← match ctx.program.options.errorPathOutputs with
    | .mapped => ctx.completionOutputs state.logicalTimeMs ctx.program.options.localValues mappings frameReads unreported reported
    | .none => .ok []
  let writer : Writer := { rule := .outward, source := state.occurrenceSource host }
  let state ← if outward.isEmpty then .ok state else write ctx (frame.getD origin.scope) outward writer state
  write ctx origin.scope written writer state

/-- Raise the business Error `code` from the effect `item`: `variables` written outward from it first, as CIB sets an
external task worker's report before it raises a matching error definition (`ExternalTaskEntity.java:402-417`,
`:519-530`, R-N3 E2) or the Error the worker names (`:424-441`), then `patch`, the values the Activity holds as it raises, which its frame or instance carries to the
Error path (`Origin.patch`) and one without them writes beside it (`raisedLocals`). Both writes apply at once through
`write` (`Data.writeOutputs`) and ride on the raise (`State.raiseCarrying`), offered where its catcher begins: CIB
delays their variable events on the instance (`PvmExecutionImpl.java:1999-2012`) and dispatches them only at the
catcher's activity start, after the catch has interrupted or cancelled its event scope, whose Conditional subscriptions
go with it (CIB-EXT-0066, CIB-EXT-0028). Queued ahead of the raise instead, a write's interrupting firing queued the
host's cancellation behind the raise that removes the host (`queued-work-occurrence-gone`). -/
def raiseFrom (write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome) (ctx : Ctx) (item : OpenItem) (place : LocalPlace) (code : String) (message : Option String)
    (variables patch : List (String × Value)) (state : State) : Outcome := do
  match ctx.program.options.errorPathOutputs with
  | .mapped => .ok ()
  | .none => if !patch.isEmpty then .error (.rejected "error-path-outputs-not-accepted")
  let some owner := state.occurrence? item.id.occurrence
    | .error (.semanticFailure .invariant "effect-result-without-occurrence")
  ctx.requireFrame state item.element item.id.occurrence
  let source := state.occurrenceSource item.id.occurrence
  let written ← if variables.isEmpty then .ok state
    else write ctx (state.ownScope item.id.occurrence item.scope) variables { rule := .outward, source } state
  let locals := if ctx.program.options.localValues == .outputSet then [] else patch
  let placed ← raisedLocals write ctx place source owner.scope locals written
  .ok (placed.raiseCarrying (.error code message)
    { element := item.element, scope := item.scope, activation := owner.activation, thrower := some item.id.occurrence,
      host := some item.id.occurrence, patch })

/-- The code of the first of an external task's error definitions that holds, read by `context` (R-N3 E5): one without
an `errorRef` is skipped, one without an expression never holds, and only `true` holds, as CIB's `Boolean.TRUE.equals`
reads it (`ExternalTaskEntity.java:533-545`). A failing evaluation rolls the worker's completion back, and is no match on
its failure report (`lenient`), where CIB logs it and goes on. One that holds for an Error without an `errorCode` rolls
either report back: CIB raises `new BpmnError(null)`, whose constructor throws outside that leniency
(`BpmnError.java:75-77`). -/
def definedError (ctx : Ctx) (context : EvalContext) (lenient : Bool) :
    List ExternalErrorDefinition → Except Failure (Option String)
  | [] => .ok none
  | definition :: rest =>
    match definition.errorRef, definition.expression with
    | some _, some expression =>
      match ctx.evaluate context expression with
      | .value value => do
        match ← value.asBool with
        | some holds =>
          if !holds then definedError ctx context lenient rest
          else match definition.code with
            | some code => .ok (some code)
            | none => .error (.rolledBack "error-definition-without-code")
        | none => definedError ctx context lenient rest
      | .failure failure => if lenient then definedError ctx context lenient rest else .error (.rolledBack failure)
      | .unsupported unsupported => .error (.unsupported unsupported)
      | .request request => .error (.request request)
    | none, _ | some _, none => definedError ctx context lenient rest

/-- What an external task's error definitions read on a worker's report (R-N3 E6): the report's locals over its
variables over the task's own frame, or its scope's chain without one, as CIB reads them after it set the report on the
task's execution, where a name the chain holds took the new value. -/
def workerReads (ctx : Ctx) (state : State) (item : OpenItem) (variables locals : List (String × Value)) : EvalContext :=
  let frame := (state.localScope? item.id.occurrence).getD item.scope
  { variables := locals ++ variables ++ state.visible ctx.program frame, nowMs := state.logicalTimeMs
    bounds := ctx.program.options.bounds }

/-- An effect's technical failure without a worker's report: refused unless the profile opens an incident, else one
failed run of the effect's job (`effectResult`). -/
def technicalFailure (ctx : Ctx) (item : OpenItem) (message : Option String) (state : State) : Outcome :=
  match ctx.program.options.technicalFailure, item.kind.view.effect with
  -- dynamic-only(mechanism PLAN:P2): a host failure is an input; no admission can tell whether it will arrive.
  | .hostFailure, _ => .error (.unsupported "effect-technical-failure")
  | .incident, none => .error (.semanticFailure .invariant "effect-result-without-effect")
  | .incident, some detail => do
    -- One failed run of the effect's job lowers its retries and may move its next run (`failedRun`); the effect waits
    -- for that run until none is left, when its incident opens as the next incident generation of the occurrence, so
    -- a command its issuer took from an earlier incident is stale (CIB-EXT-0013; `fulfilment-repeated-incident`
    -- publishes generation 2).
    match failedRun ctx.program.options.defaultJobRetries (← retryCycleOf ctx state item) detail.retries
      state.logicalTimeMs with
    -- dynamic-only(capacity): the next run's due time passes `Timer.maxDeadlineMs`, counted from the input's logical time
    | none => .error (.unsupported "job-retry-due")
    | some (retries, dueMs) =>
    let detail := { detail with retries := some retries, dueMs := dueMs.or detail.dueMs }
    if retries != 0 then .ok (state.rekindItem item.id (.effect detail)) else
    let effect := { detail with failures := detail.failures + 1 }
    .ok (state.rekindItem item.id
      (.incident { subject := .effect effect, generation := effect.failures
                   cancellable := ctx.program.options.incidentProcessCancellation, cause := message.map cutCause }))

/-- What a successful result writes before its locals, from the scope occurrence `start`: a Script Task's operations
and then its result `values`, applied in place through `apply` (R-48), else the result as one outward write, applied in
place through `write` for a loop instance (`inLoop`), whose completion offers it before the loop goes on (`Step.continueAfter`),
and queued otherwise. -/
def installResult (apply : Ctx → ScopeOccurrenceId → (Unit → Except Failure (Option ScopeOccurrenceId)) → WriteSource →
      List VariableOp → State → Outcome) (write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome)
    (ctx : Ctx) (script inLoop : Bool) (start : ScopeOccurrenceId) (own : Unit → Except Failure (Option ScopeOccurrenceId))
    (source : WriteSource) (operations : List VariableOp) (values : List (String × Value)) (state : State) : Outcome :=
  if script then apply ctx start own source (operations ++ values.map fun (name, value) => .set name value) state
  else if values.isEmpty then .ok state
  else if inLoop then write ctx start values { rule := .outward, source } state
  else .ok (state.signal (.write start values { rule := .outward, source }))

/-- An effect's result patch is the work's own result, the names `Work.results` gives (a Script Task's result variable),
which is written to the nearest scope holding each name before the Activity leaves, as `execution.setVariable` does
(`ScriptTaskActivityBehavior.java:56-59`), and its OutputSet, the rest. A BPMN error raises from the Activity with the
occurrence as host, which leaves only once its catcher is known (`mappedErrorOutputs`): it writes no outputs (BPMN 2.0.2
§13.3.2) unless the profile maps them on the error path (CIB-EXT-0004, -0009, -0016). A technical failure has no BPMN
meaning (§13.3.3 defines only a fault) and refuses unless the profile opens an incident (CIB-EXT-0013, CIB-CFG-0008),
the effect's own even where a job's run reached it, whose run CIB fails (CIB-EXT-0049). An unsupported result ends the
input as `unsupported` with the host's code. A Script Task's script ran through CIB's `execution` (R-48): its operations
apply at once, in order, through `apply` (`Feature.Data.applyOps`), then its result as `setVariable`, as CIB's behaviour
runs the script, sets the result variable and leaves (`ScriptTaskActivityBehavior.java:54-60`); `Step` then offers all
of them together, before the leave. A result with operations off a Script Task is rejected. -/
def effectResult (apply : Ctx → ScopeOccurrenceId → (Unit → Except Failure (Option ScopeOccurrenceId)) → WriteSource →
      List VariableOp → State → Outcome)
    (write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome) (ctx : Ctx) (item : OpenItem) (outcome : EffectOutcome) (state : State) : Outcome :=
  -- A throw Event's effect has no envelope and so no output mappings (PC-MESSAGE-09): every result value it returns is a
  -- local of the throw, or the OutputSet's and so refused, as the profile says for an Activity's (CIB-EXT-0015, R-16).
  let envelope := (ctx.program.element? item.element).bind (·.envelope?)
  let mappings := (envelope.map (·.outputs)).getD []
  let activity := ((ctx.program.element? item.element).bind (·.activity?)).map (·.2)
  let rule := ctx.program.options.localValues
  let place := localPlace ctx item.element item.id.occurrence item.scope state
  let locals (values : List (String × Value)) := if rule == .outputSet then [] else values
  let declared := (activity.bind (·.work.service?)).bind (·.declared)
  let definitions := declared.elim [] (·.errorDefinitions)
  -- Only an external task's worker reports beyond the result (CIB-EXT-0066): a report on another effect would give it a
  -- meaning CIB has none for, so the input is rejected.
  let external := declared.any (·.family == .externalTask)
  let script := (activity.bind (·.work.reader?)).any Sum.isLeft
  match outcome with
  | .success patch workerLocals operations => do
    if !workerLocals.isEmpty && !external then .error (.rejected "effect-worker-report-not-external")
    if !operations.isEmpty && !script then .error (.rejected "effect-operations-not-script")
    admitValues ctx.program.options.bounds ((patch ++ workerLocals).map (·.2))
    if let some code ← definedError ctx (workerReads ctx state item patch workerLocals) false definitions then
      return ← raiseFrom write ctx item place code (item.kind.view.effect.bind (·.errorMessage)) patch workerLocals state
    let results := (activity.map (·.work.results)).getD []
    -- An external task's worker reports variables, which CIB writes outward from the task's execution before the
    -- report's locals (`setVariables`, `setVariablesLocal`; `ExternalTaskEntity.java:509-517`, R-N3 E1): they are all the
    -- work's own result, and only the locals take the locals' place (`localPlace`). The OutputSet reading keeps every
    -- value the outputs' to consume. Any other effect's report has no locals.
    let (own, rest) := if external && rule == .activityLocals then (patch, workerLocals)
      else (patch.partition fun (name, _) => results.contains name).map id
        fun rest => rest.filter (fun (name, _) => !workerLocals.any (·.1 == name)) ++ workerLocals
    -- The outputs read a local before the variable of its name, whichever scope occurrence the variable was written to.
    let shown := own.filter fun (name, _) => !workerLocals.any (·.1 == name)
    -- An instance that is its own frame writes no outputs under `activityLocals` (`effectCompletion`), but a failure
    -- of theirs still fails the result, so they are evaluated here for it.
    if (place matches .instance) && rule == .activityLocals then
      discard <| ctx.completionOutputs state.logicalTimeMs rule mappings (outputScope ctx state item) shown rest
    let source := state.occurrenceSource item.id.occurrence
    ctx.requireFrame state item.element item.id.occurrence
    let start := state.ownScope item.id.occurrence item.scope
    let inLoop := (state.occurrence? item.id.occurrence).any (·.continuation.body?.isSome)
    let installed ← installResult apply write ctx script inLoop start (fun _ => localTarget place item.scope .operation) source
      operations own state
    let installed ← completionLocals write ctx inLoop place source item.scope (locals rest) installed
    .ok (installed.signal (effectCompletion place rule item.id.occurrence shown rest))
  | .businessFailure code message patch => do
    admitValues ctx.program.options.bounds (patch.map (·.2))
    -- A worker's Error writes the variables reported with it outward too (`ExternalTaskEntity.java:434-437`).
    let (variables, held) := if external && rule == .activityLocals then (patch, []) else ([], patch)
    raiseFrom write ctx item place code message variables held state
  -- A worker's failure report writes its variables, then its locals, where a success would, but its task stays and no
  -- Conditional item is offered the writes (`Writer.offered`); it stores its message and sets the task's retries to its
  -- absolute count, opening the incident at 0 (`ExternalTaskEntity.java:402-422`, `:443-453`; R-N3 E3, E4, E7).
  | .technicalFailure message (some worker) _ => do
    if !external then .error (.rejected "effect-worker-report-not-external")
    match ctx.program.options.technicalFailure with
    -- dynamic-only(mechanism PLAN:P2): a host failure is an input; no admission can tell whether it will arrive.
    | .hostFailure => .error (.unsupported "effect-technical-failure")
    | .incident =>
      admitValues ctx.program.options.bounds ((worker.variables ++ worker.locals).map (·.2))
      let some detail := item.kind.view.effect | .error (.semanticFailure .invariant "effect-result-without-effect")
      -- A matching definition raises with the message just stored; its raise runs on, so its writes are offered.
      if let some code ← definedError ctx (workerReads ctx state item worker.variables worker.locals) true definitions then
        return ← raiseFrom write ctx item place code (message.map cutCause) worker.variables worker.locals state
      let source := state.occurrenceSource item.id.occurrence
      ctx.requireFrame state item.element item.id.occurrence
      let written := if worker.variables.isEmpty then state
        else state.signal (.write (state.ownScope item.id.occurrence item.scope) worker.variables
          { rule := .outward, source, offered := false })
      -- A loop instance that is its own frame takes the locals the completion would carry (`effectCompletion`).
      let place := if place matches .instance then .frame (some item.scope) else place
      let written ← localWrites place source item.scope worker.locals written false
      let detail := { detail with errorMessage := message.map cutCause }
      if worker.retries != 0 then .ok (written.rekindItem item.id (.effect { detail with retries := some worker.retries }))
      else
        let effect := { detail with failures := detail.failures + 1 }
        .ok (written.rekindItem item.id
          (.incident { subject := .effect effect, generation := effect.failures
                       cancellable := ctx.program.options.incidentProcessCancellation, cause := effect.errorMessage }))
  -- An external task's result is its worker's client command, not a job's run: CIB rolls the command back on a failed
  -- continuation, the task stays locked and no retry is spent (`HandleExternalTaskCmd.java:21-23`, CIB-DEV-0018).
  | .technicalFailure _ none (.continuation code) =>
    if external then .error (.rolledBack code)
    else technicalFailure ctx item none state
  | .technicalFailure message none .reported => technicalFailure ctx item message state

  -- What a host could not represent is known only once the effect ran.
  | .unsupported code => .error (.unsupported code)

/-- A retry reopens the failed effect with the same occurrence and one run left (CIB-EXT-0013); cancelling the
incident's process ends the whole instance as cancelled, keeping its root's Process variables, under a profile that
selects it (CIB-EXT-0014, CIB-OP-0009). An incident inside a called instance cancels the root too: the operator deletes the root
Process instance, which deletes its called instances with it (`CibSevenCommandExecutor`, `deleteProcessInstance(root)`).
`Step.command` has refused a stale generation and an uncancellable incident first, for an incident item and a failed
job or Timer alike. -/
def retryIncident (_ : Ctx) (item : OpenItem) (incident : IncidentDetail) (state : State) : Outcome :=
  match incident.subject with
  -- `Step.command` admits a retry of one run only (`incident-retry-count`), CIB's `setJobRetries(1)`.
  | .effect effect => .ok (state.rekindItem item.id (.effect { effect with retries := some 1 }))

/-- See `retryIncident`. -/
def cancelIncidentProcess (_ : Ctx) (state : State) : Outcome :=
  .ok (state.signal (.endInstance .cancelled none))

/-- A delivery completes a Receive Task in the order a Message catch checks one
(`Kernel.Feature.Subscriptions.admitFiring`): its payload's domain, its channel, its correlation, then its payload
against the task's one Data Output (BPMN 2.0.2 §13.3.3; §10.4.1 "Receive Task Mapping"). A task with a Data Output
requires a payload (`message-payload-required`) and writes it through its outputs (`WorkHooks.payloadBindings`); a task
without one rejects a payload (`message-payload-not-accepted`), where BPMN lets it "not flow" (§10.4.1), account P1's
restriction. The wait models no key, since admission refuses a Receive Task correlation (`work.receive.correlation`), so
a criterion is an API criterion: `unsupported` under `modeledKey`, which does not select one, and checked in the task's
own scope under `apiCriteria` (`WorkHooks.criteriaHold`), as a Message subscription checks it. The delivery's own
variables follow the mapped outputs among the completion's writes, as on a catch (CIB-EXT-0025); `Hooks.delivered`
admits them only under `DeliveryVariables.installs`. Its local ones land in the task's frame first (`deliveryLocals`): a
Receive Task with a Message is its own CIB scope and event scope (`BpmnParse.java:2753-2756`). CIB keeps its
triggered-scope ones in a map no later operation of the task reads (`EventHandlerImpl.java:64-69`, CIB-LIM-0197), so
they are refused. A delivery waits for its item (`Laws.State.FiredFits`), so `activity-message-without-message` is
unreachable from a well-formed state (`Laws.Work.triggerActivity_message`); the check stays. A Timer's fire is a timeout
listener's (`fireTimeout`): its site stands at an Activity and holds a Timer, so neither `activity-timer-without-timer`
nor `Feature.Subscriptions.trigger`'s arm at that site is reachable on either path a fire takes
(`Proofs.Step.timerFire_activity`, `Proofs.Step.dispatchFire_activity`). -/
def triggerActivity (hooks : WorkHooks) (write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome)
    (ctx : Ctx) (_ : Header) (payload : ActivityPayload) (item : OpenItem) (fired : Fired) (state : State) : Outcome :=
  match fired with
  | .timer at_ =>
    match item.kind.view.timer with
    | some timer => fireTimeout item timer at_ state
    | none => .error (.semanticFailure .invariant "activity-timer-without-timer")
  | .signal _ => .error (.semanticFailure .invariant "activity-signal-without-signal")
  | .condition _ => .error (.semanticFailure .invariant "activity-condition-without-condition")
  | .message delivery =>
    match item.kind.view.channel with
    | none => .error (.semanticFailure .invariant "activity-message-without-message")
    | some channel =>
      if delivery.payload.any (!inValueDomain ctx.program.options.bounds ·) then .error (.rejected "value-outside-domain")
      else if delivery.trigger.channel? != some channel then .error (.rejected "message-channel-mismatch")
      else do
        let accepted ← match ctx.program.options.messageCorrelation with
          -- dynamic-only(capacity): a delivery's criteria are its caller's.
          | .modeledKey => if delivery.correlation.isEmpty then .ok true else .error (.unsupported "profile-message-correlation-api-criteria")
          | .apiCriteria => hooks.criteriaHold state (state.ownScope item.id.occurrence item.scope) delivery.correlation
        if !accepted then .error (.rejected "message-correlation-mismatch")
        else do
          let mapped ← match item.kind.view.payload, delivery.payload with
            | true, some value => hooks.payloadBindings ctx state.logicalTimeMs payload.envelope.outputs value
            | true, none => .error (.rejected "message-payload-required")
            | false, some _ => .error (.rejected "message-payload-not-accepted")
            | false, none => .ok []
          admitValues ctx.program.options.bounds (delivery.variables.map (·.2))
          if !delivery.triggeredScopeVariables.isEmpty then
            -- dynamic-only(extension CIB-LIM-0197): a delivery's lists are its caller's
            .error (.unsupported "delivery-variables-triggered-scope-receive-task")
          else
            let state ← deliveryLocals write ctx item.id.occurrence delivery.localVariables state
            .ok (state.signal (.complete item.id.occurrence .outgoing (.values (mapped ++ delivery.variables)) .outward))

/-- `Hooks.completeCall`: only a Call Activity starts a called instance. -/
def completeCall (hooks : WorkHooks) (write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome)
    (ctx : Ctx) (header : Header) (payload : ActivityPayload) (root : ScopeOccurrence)
    (owner : Occurrence) (state : State) : Outcome :=
  let notCall : Outcome := .error (.semanticFailure .invariant "called-instance-without-call")
  match payload.work with
  | .call work =>
    Call.returnFromCall write ctx header payload work root owner (hooks.calledListen ctx)
      (fun own passed => completionLocals write ctx owner.continuation.body?.isSome (localPlace ctx owner.element owner.id owner.scope passed)
        (passed.occurrenceSource owner.id) owner.scope own passed) state
  | .none => notCall
  | .manual => notCall
  | .user _ => notCall
  | .receive _ => notCall
  | .service _ => notCall
  | .send _ => notCall
  | .script _ => notCall
  | .rule _ => notCall

end Kernel.Feature.Work
