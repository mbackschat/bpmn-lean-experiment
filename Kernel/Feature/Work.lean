module

public import Kernel.Hooks
public import Kernel.Feature.Work.Call
public import Kernel.Feature.Work.Submission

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
  runDecision : Program → Option Nat → RuleWork → List (String × Value) →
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

/-- The neutral descriptor of a Script Task's effect
([script semantics](../../docs/kernel/semantics/SCRIPT-SEMANTICS-SPEC.md), item 3). -/
def scriptProtocol : String := "urn:bpmn-lean:effect-protocol:script-v1"

/-- A Script Task's arguments: every variable visible from `scope`, one entry per name, its nearest owner's, in name
order ([script semantics](../../docs/kernel/semantics/SCRIPT-SEMANTICS-SPEC.md), item 3). The kernel cannot know
which names a script reads, so it commits them all when the effect opens. -/
def scriptSnapshot (program : Program) (state : State) (scope : ScopeOccurrenceId) : List (String × Value) :=
  ((state.visible program scope).foldl (fun (kept : Variables) entry => kept.insertIfNew entry.1 entry.2) ∅).toList

/-- A User Task field's value when the task opens: a literal's text, or an expression's value read from the task's own
scope after its input mappings (`UserTaskActivityBehavior.java:54-63`, `TaskDecorator#decorate`). A failing evaluation
throws in CIB, which rolls back the input that opened the task. -/
def fieldValue (ctx : Ctx) (context : EvalContext) : ValueSource → Except Failure Value
  | .literal text => .ok (.string text)
  | .expression body =>
    match ctx.evaluate context body with
    | .value value => .ok value
    | .failure code => .error (.rolledBack code)
    | .unsupported code => .error (.unsupported code)
    | .request request => .error (.request request)

/-- An optional field read by `field`; an absent one is unset. -/
def declaredField {α : Type} (ctx : Ctx) (context : EvalContext) (field : Value → Except Failure (Option α)) :
    Option ValueSource → Except Failure (Option α)
  | none => .ok none
  | some source => do field (← fieldValue ctx context source)

/-- The name or the assignee, which CIB casts to a String (`TaskDecorator.java:66-72`, `:154-158`): `null` leaves it
unset, and another type throws a `ClassCastException`, which rolls back the input that opened the task. -/
def textField (code : String) : Value → Except Failure (Option String)
  | .string text => .ok (some text)
  | .null _ => .ok none
  -- dynamic-only(mechanism PLAN:A3): admission refuses every Double and Date source (`value.double`, `value.date`)
  | .double _ | .date _ => .error (.unsupported "value-kind")
  | .bool _ | .int _ _ | .decimal _ _ | .stringList _ | .list _ | .map _ => .error (.rolledBack code)

/-- A due or follow-up date (`TaskDecorator.java:82-119`): CIB resolves a String through `DueDateBusinessCalendar`, of
which the kernel publishes only the `utcInstant` form, which CIB reads as that same instant; `null` leaves the date
unset, and a value neither a String nor a `Date` throws, which rolls back the input that opened the task. -/
def dateField (code : String) : Value → Except Failure (Option String)
  | .string text =>
    -- dynamic-only(extension CIB-LIM-0092): a duration from now or a zoned form, resolved against CIB's clock and zone, which a literal date
    -- states statically (`work.user.dueDate`, `work.user.followUpDate`)
    if utcInstant text then .ok (some text) else .error (.unsupported "task-date-text")
  | .null _ => .ok none
  -- dynamic-only(mechanism PLAN:A3): admission refuses every Double and Date source (`value.double`, `value.date`)
  | .double _ | .date _ => .error (.unsupported "value-kind")
  | .bool _ | .int _ _ | .decimal _ _ | .stringList _ | .list _ | .map _ => .error (.rolledBack code)

/-- The priority (`TaskDecorator.java:121-143`): CIB reads a String through `Integer.parseInt` (`taskPriority?`) and a
Number through `intValue`, which truncates and wraps outside `int`; a failing parse and a value neither a String nor a
Number throw, which rolls back the input that opened the task. -/
def priorityField (value : Value) : Except Failure (Option Int) :=
  let within (n : Int) : Except Failure (Option Int) :=
    -- dynamic-only(extension CIB-LIM-0093): CIB's `intValue` keeps the low 32 bits, a wrapped priority the kernel does not publish
    if withinJavaInt n then .ok (some n) else .error (.unsupported "task-priority-range")
  match value with
  | .string text =>
    -- dynamic-only(extension CIB-LIM-0093): `Integer.parseInt` reads Unicode digits the kernel does not decide
    if !isAscii text then .error (.unsupported "task-priority-text")
    else match taskPriority? text, parseJavaInt? text with
      | some n, _ => .ok (some n)
      -- dynamic-only(extension CIB-LIM-0093): a `+` sign Java reads and the kernel refuses, as for a literal (`work.user.priority`)
      | none, some _ => .error (.unsupported "task-priority-sign")
      | none, none => .error (.rolledBack "task-priority-text")
  | .int n _ => within n
  | .decimal coefficient scale =>
    -- dynamic-only(extension CIB-LIM-0093): CIB's `BigDecimal.intValue` truncates a fraction
    if coefficient % 10 ^ scale != 0 then .error (.unsupported "task-priority-fraction")
    else within (coefficient / 10 ^ scale)
  -- dynamic-only(extension CIB-LIM-0093): CIB keeps its own default priority, which the kernel does not publish
  | .null _ => .error (.unsupported "task-priority-default")
  -- dynamic-only(mechanism PLAN:A3): admission refuses every Double and Date source (`value.double`, `value.date`)
  | .double _ | .date _ => .error (.unsupported "value-kind")
  | .bool _ | .stringList _ | .list _ | .map _ => .error (.rolledBack "task-priority-type")

/-- One member of a candidate Collection, which CIB casts to a String as it adds it (`TaskEntity.java:797-813`). -/
def candidateMember : Value → Except Failure String
  | .string text => .ok text
  -- dynamic-only(interpretation CIB-LIM-0094): the cast passes `null`, which CIB adds as an identity link naming neither a user nor a group
  | .null _ => .error (.unsupported "task-candidate-null")
  -- dynamic-only(mechanism PLAN:A3): admission refuses every Double and Date source (`value.double`, `value.date`)
  | .double _ | .date _ => .error (.unsupported "value-kind")
  | .bool _ | .int _ _ | .decimal _ _ | .stringList _ | .list _ | .map _ => .error (.rolledBack "task-candidate-type")

/-- One candidate entry's identifiers (`TaskDecorator.java:162-200`): a String split by `candidateSplit`, a Collection
taken member by member; `null` and any other value throw, which rolls back the input that opened the task. -/
def candidateField (value : Value) : Except Failure (List String) :=
  match value with
  | .string text => .ok (candidateSplit text)
  | .stringList items => .ok items
  | .list items => items.mapM candidateMember
  -- dynamic-only(mechanism PLAN:A3): admission refuses every Double and Date source (`value.double`, `value.date`)
  | .double _ | .date _ => .error (.unsupported "value-kind")
  | .null _ | .bool _ | .int _ _ | .decimal _ _ | .map _ => .error (.rolledBack "task-candidate-type")

/-- Every candidate entry's identifiers, in entry order. -/
def candidates (ctx : Ctx) (context : EvalContext) (entries : List ValueSource) : Except Failure (List String) := do
  let found ← entries.mapM fun entry => do candidateField (← fieldValue ctx context entry)
  let found := found.flatten
  -- dynamic-only(interpretation CIB-LIM-0094): CIB publishes an empty entry as a candidate with the empty ID, which the canonical result cannot
  -- hold, as for a literal (`work.user.emptyCandidate`, CIB-EXT-0011)
  if found.any String.isEmpty then .error (.unsupported "task-candidate-empty") else .ok found

/-- What an open User Task publishes, with the inputs it was given: each field read in CIB's order
(`TaskDecorator.java:48-64`, `:145-152`), from `context`, the task's own scope. The description is read only where the
profile publishes it (`TaskDescription.published`, CIB-EXT-0050); an informational one is never evaluated. -/
def userTaskDetail (ctx : Ctx) (context : EvalContext) (task : UserWork) (inputs : List (String × Value)) :
    Except Failure UserTaskDetail := do
  let name ← declaredField ctx context (textField "task-name-type") task.name
  let description ← match ctx.program.options.taskDescription with
    | .published => declaredField ctx context (textField "task-description-type") task.description
    | .informational => .ok none
  let dueDate ← declaredField ctx context (dateField "task-date-type") task.dueDate
  let followUpDate ← declaredField ctx context (dateField "task-date-type") task.followUpDate
  let priority ← declaredField ctx context priorityField task.priority
  let assignee ← declaredField ctx context (textField "task-assignee-type") task.assignee
  let candidateUsers ← candidates ctx context task.candidateUsers
  let candidateGroups ← candidates ctx context task.candidateGroups
  .ok
    { name := name, assignee := assignee, candidateUsers := candidateUsers, candidateGroups := candidateGroups
      formKey := task.form.key.bind ValueSource.literal?, formFields := task.form.fields
      dueDate := dueDate, followUpDate := followUpDate, priority := priority, inputs := inputs, description := description }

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
(`Ctx.outputReads`), and a result no output reads is no error. -/
def evaluateDecision (hooks : WorkHooks) (ctx : Ctx) (header : Header) (work : RuleWork) (occurrence : Occurrence)
    (state : State) : Outcome := do
  let scope := state.ownScope occurrence.id occurrence.scope
  let (writes, evaluation) ←
    hooks.runDecision ctx.program (ctx.program.callerDeployment header) work (state.evalContext ctx.program scope).variables
  let state := state.recordDecision { occurrence := state.keyOf occurrence, evaluation }
  let result := if writes.isEmpty then state
    else state.signal (.write scope writes { rule := .outward, source := .occurrence (state.keyOf occurrence) })
  .ok (result.signal (.complete occurrence.id .outgoing (.activity .activityLocals writes []) .outward))

/-- Whether the Activity occurrence `occurrence` begins past an `asyncBefore` boundary of its own, its loop's for an
instance (`behind`), where CIB runs its delegate in a job, so its effect records no issuer (`Ctx.recordedIssuer`). -/
def asyncBefore (ctx : Ctx) (state : State) (occurrence : Occurrence) : Bool :=
  behind ctx.program (state.keyOf occurrence)

/-- An Activity's occurrence began. An input mapping whose source is unavailable, its own or a Call's copied one
(`Call.inputsUnavailable`), makes the InputSet unavailable, and the occurrence waits for it ([BPMN 2.0.2 §10.4.2](../../docs/reference/bpmn-2.0.2/README.md)), held in
`FeatureSlots.held` until its scope occurrence is cleared, whether a token, a Scope's implicit start or a compensation
run began it (#104). A handler and a Multi-Instance instance count as begun by a token, so they may receive a Message or call a process; another
occurrence no token began may do a task without work, a User Task or a Service Task (`scope.implicitStart` at
admission). A `camunda:inputParameter`, whose unresolved expression is no unavailable Data Input, rolls the command back
instead of holding (`Ctx.evaluateMappings`). -/
def enterActivity (ctx : Ctx) (header : Header) (payload : ActivityPayload) (occurrence : Occurrence) (state : State) :
    Except Failure (State × Option (List (String × Value))) := do
  let some inputs ← ctx.evaluateMappings (state.evalContext ctx.program occurrence.scope) payload.envelope.inputs
    | .ok (state.hold occurrence, none)
  if payload.work.call?.any (Call.inputsUnavailable ctx · occurrence state) then .ok (state.hold occurrence, none) else
  .ok (enterLocal ctx.program header payload inputs occurrence state, some inputs)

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

/-- `Hooks.behaveActivity`: what an Activity whose entry `enterActivity` made does, run on the state `state` its begin's
earlier stages left, from the state `arrived` its begin started from, with the inputs `inputs`; its begin opened its
boundaries. -/
def behaveActivity (hooks : WorkHooks) (ctx : Ctx) (header : Header) (payload : ActivityPayload)
    (occurrence : Occurrence) (inputs : List (String × Value)) (arrived state : State) : Outcome := do
  let handler := ctx.scopeRole arrived occurrence.scope == .compensationHandler
  -- An instance of a Multi-Instance body, the only occurrence of a looping Activity this hook sees, follows the token
  -- its body began on; admission refuses a looping compensation handler (`compensation.handlerMultiInstance`).
  let begunByToken := occurrence.incoming.isSome || payload.envelope.multiInstance.isSome || handler
  let complete (state : State) : State := state.signal (.complete occurrence.id .outgoing (.values []) .outward)
  match payload.work with
  | .none => do
    -- A plain Task completes with the empty submission; its output parameters, which admission admits only where they
    -- read the Task's own scope (`activity.outputMappings`), are written as it leaves (CIB-EXT-0031).
    .ok (state.signal (.complete occurrence.id .outgoing (.activity .outputSet [] []) .outward))
  | .manual => .ok (complete state)
  | .user task => do
    let detail ← userTaskDetail ctx (state.evalContext ctx.program (state.ownScope occurrence.id occurrence.scope)) task inputs
    .ok (openWork (.userTask detail) occurrence state)
  | .receive work => do
    if !begunByToken then .error (.unsupported "scope-implicit-start") else
    .ok (openWork (.message { channel := work.message.channel, payload := !work.dataOutputs.isEmpty }) occurrence state)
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
      { protocol := scriptProtocol, operation := "javascript", arguments := scriptSnapshot ctx.program state occurrence.scope
        issuer }
    .ok (openWork (.effect detail) occurrence (state.crossJob ctx.program occurrence))
  | .rule work => evaluateDecision hooks ctx header work occurrence state
  | .call work =>
    if !begunByToken then .error (.unsupported "scope-implicit-start")
    else Call.invoke ctx header work occurrence state

/-- One Multi-Instance instance submits exactly its output data item, written locally to the instance. -/
def instanceOutput (loop : MultiInstance) (values : List (String × Value)) : Except Failure Unit :=
  match loop.outputDataItem, values with
  | some name, [(submittedName, _)] => if submittedName != name then .error (.rejected "undeclared-output") else .ok ()
  | some _, [] => .error (.rejected "output-unavailable")
  | _, _ => .error (.rejected "undeclared-output")

/-- The loop whose instance submits exactly its output data item: a Multi-Instance Activity's, unless the loop declares
none and the submission installs variables (CIB-EXT-0005), where CIB's `TaskService.complete` sets the instance's
submission through its task execution as for any task. -/
def submittedItem (submission : SubmissionRule) (envelope : Envelope) : Option MultiInstance :=
  envelope.multiInstance.filter fun loop => loop.outputDataItem.isSome || submission == .outputSet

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
outputs admits only the empty submission. A Multi-Instance instance submits its output data item instead
(`submittedItem`); a name its loop's counters own is `unsupported` (`shadowsCounter`). The scope-chain rule, when the profile selects it, applies first, from the task's own frame, so
the task's own locals are names it may submit (UTL-TASK-01; `Submission`). -/
def completeUserTask (ctx : Ctx) (_ : Header) (payload : ActivityPayload) (item : OpenItem)
    (values : List (String × Value)) (state : State) : Outcome := do
  admitValues ctx.program.options.bounds (values.map (·.2))
  if let some limit := ctx.program.options.scopeChainSubmissionBytes then
    Submission.check ctx state (state.ownScope item.id.occurrence item.scope) limit values
  match submittedItem ctx.program.options.submission payload.envelope with
  | some loop =>
    instanceOutput loop values
    -- CIB reads no `outputDataItem` (CIB-LIM-0001) and sets the submission through the instance's task execution
    -- (CIB-EXT-0005), so it also reaches its nearest owner or the root; the slot keeps BPMN 2.0.2 §13.3.7.
    let installed := if ctx.program.options.submission == .installsVariables then
        state.signal (.write item.scope values { rule := .outward, source := state.occurrenceSource item.id.occurrence }) else state
    .ok (installed.signal (.complete item.id.occurrence .outgoing (.values values) .own))
  | none =>
    match ctx.program.options.submission with
    | .installsVariables =>
      -- dynamic-only(extension CIB-LIM-0020): a submission's names are the run's data.
      if shadowsCounter ctx payload.envelope values then .error (.unsupported "multiInstance.resultShadowsInstance")
      let installed := state.signal (.write (state.ownScope item.id.occurrence item.scope) values
        { rule := .outward, source := state.occurrenceSource item.id.occurrence })
      .ok (installed.signal (.complete item.id.occurrence .outgoing (.activity .activityLocals values []) .outward))
    | .outputSet =>
      .ok (state.signal (.complete item.id.occurrence .outgoing (.activity .outputSet [] values) .outward))

/-- What an update makes of a task's detail, as CIB's `TaskService` call of its name changes the task
(`UserTaskUpdate`). Refused under a profile without `TaskOperations.taskService` (`task-operations`). A task of a
suspended instance rejects every update that sets its assignee or owner, as `TaskEntity.setAssignee` and `setOwner`
check (`ensureTaskActive`, `TaskEntity.java:898-947`); a claim by the user who holds the task sets nothing and passes
(`ClaimTaskCmd.java:55-61`). A claim of a task another user holds is rejected (`task-claimed`,
`TaskAlreadyClaimedException`), and so is an owner of `null` (`task-owner-null`,
`AbstractAddIdentityLinkCmd.java:74-82`). A delegation makes the assignee the owner when there is none and assigns the
delegate; a resolution assigns the owner back (`TaskEntity.java:393-404`); CIB asks for no pending delegation before
either, nor before a completion. A resolution's variables, which CIB writes to the execution as a completion's, are
refused (`task-resolve-variables`). The task's own variables change no execution's, so they fire no Conditional Event
(`TaskEntity.java:565-569`); removing a name the task holds none of is no error. No task listener runs, since admission
refuses every one but a timeout's (CIB-LIM-0178). -/
def updatedTask (ctx : Ctx) (task : UserTaskDetail) (update : UserTaskUpdate) (suspended : Bool) :
    Except Failure UserTaskDetail :=
  let active : Except Failure Unit := if suspended then .error (.rejected "task-suspended") else .ok ()
  match ctx.program.options.taskOperations, update with
    -- dynamic-only(extension CIB-EXT-0065): an input, which no admission sees; the standards profile has no task operation
    | .refused, _ => .error (.unsupported "task-operations")
    | .taskService, .assign user => active *> .ok { task with assignee := user }
    | .taskService, .claim (some user) =>
      if task.assignee == some user then .ok task
      else if task.assignee.isSome then .error (.rejected "task-claimed")
      else active *> .ok { task with assignee := some user }
    | .taskService, .claim none => active *> .ok { task with assignee := none }
    | .taskService, .setOwner none => .error (.rejected "task-owner-null")
    | .taskService, .setOwner (some user) => active *> .ok { task with owner := some user }
    | .taskService, .delegate user =>
      active *> .ok { task with delegation := some .pending, owner := task.owner <|> task.assignee, assignee := user }
    | .taskService, .resolve variables =>
      -- dynamic-only(extension CIB-EXT-0065): an input, which no admission sees; a resolution writes no variable yet
      if !variables.isEmpty then .error (.unsupported "task-resolve-variables")
      else active *> .ok { task with delegation := some .resolved, assignee := task.owner }
    | .taskService, .setLocals values =>
      admitValues ctx.program.options.bounds (values.map (·.2)) *>
        .ok { task with locals := task.locals.filter (fun (name, _) => !values.any (·.1 == name)) ++ values }
    | .taskService, .removeLocals names => .ok { task with locals := task.locals.filter fun (name, _) => !names.contains name }

/-- `Hooks.updateUserTask`: the task's item takes the detail `updatedTask` makes (`State.rekindItem`). -/
def updateUserTask (ctx : Ctx) (item : OpenItem) (task : UserTaskDetail) (update : UserTaskUpdate) (state : State) :
    Outcome := do
  let next ← updatedTask ctx task update (state.instanceSuspended item.scope)
  .ok (state.rekindItem item.id (.userTask next))

/-- Where the local values of an Activity's or throw Event's occurrence live (`localPlace`). -/
inductive LocalPlace where
  /-- The scope occurrence of the loop instance itself (`instanceFrames`). -/
  | instance
  /-- A frame of the occurrence's own, `none` once it no longer stands, whose locals went with it (R-18). -/
  | frame (scope : Option ScopeOccurrenceId)
  /-- The enclosing scope occurrence, in which no other path is live. -/
  | enclosing
  /-- The concurrent execution CIB runs the path on, which the kernel has no occurrence for (CIB-LIM-0099). -/
  | besidePath

/-- The one owner of which of R-49's clauses holds an occurrence's local values: the program says whether the element has a
frame (clauses 3 to 5), never the state, so a frame that does not stand loses a local and cannot misplace one. An element
without a frame takes clause 6: its enclosing scope occurrence `scope` while its path is the last there (`Ctx.lastPath`),
where CIB runs the path on the scope's own execution. -/
def localPlace (ctx : Ctx) (element : ElementId) (occurrence : OccurrenceId) (scope : ScopeOccurrenceId) (state : State) :
    LocalPlace :=
  let entry := ctx.program.element? element
  if entry.any ctx.program.framesElement then .frame (state.localScope? occurrence)
  else if (entry.bind (·.activity?)).any (instanceFrames ·.2) then .instance
  else if ctx.lastPath state scope occurrence then .enclosing
  else .besidePath

/-- The local writes an occurrence in `scope` makes as it completes, an instance's being its completion's own
(`effectCompletion`). A join drops a concurrent execution's locals and the last path left merges them
(`PvmExecutionImpl.java:1042-1051`, `:577-609`), so beside another path the value would be lost or misplaced, and the
command is refused. -/
def localWrites (place : LocalPlace) (source : WriteSource) (scope : ScopeOccurrenceId) (locals : List (String × Value))
    (state : State) (offered : Bool := true) : Outcome :=
  if locals.isEmpty then .ok state
  else match place with
    | .instance => .ok state
    | .frame none => .ok state
    | .frame (some frame) => .ok (state.signal (.write frame locals { rule := .own, source, offered }))
    | .enclosing => .ok (state.signal (.write scope locals { rule := .own, source, offered }))
    -- dynamic-only(extension CIB-LIM-0099): whether another path is live is the run's
    | .besidePath => .error (.unsupported "local-variable-beside-path")

/-- The local writes an Activity in `scope` makes before it raises a business Error, as CIB's delegate sets them on the
execution it throws on: without a frame, into the enclosing scope occurrence, where an Event Sub-Process that catches the
Error, the outputs of the Sub-Process it leaves and the path's unhandled end read them. Beside another path they go with
that path's concurrent execution, which an interruption deletes and `end(true)` removes, merging nothing
(`BpmnExceptionHandler.java:129-154`). A frame's or an instance's leave with it (`mappedErrorOutputs` reads
`Origin.patch`). -/
def raisedLocals (place : LocalPlace) (source : WriteSource) (scope : ScopeOccurrenceId) (locals : List (String × Value))
    (state : State) : State :=
  match place with
  | .instance => state
  | .frame _ => state
  | .enclosing => if locals.isEmpty then state else state.signal (.write scope locals { rule := .own, source })
  | .besidePath => state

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
local or a result value the delegate set with `setVariableLocal`, is that local and ends with the Activity; any other
is written outward from the frame first, so an output of its name is written after it. The outputs read the result
`origin.patch` as a completion's do (`Ctx.completionOutputs`). Both writes apply at once through `write` (`Data.writeOutputs`),
so that the interrupted host's outputs the search evaluates next read them; the Activity's removal is Propagation's to
queue (`hostLeaves`). -/
def mappedErrorOutputs (write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome)
    (ctx : Ctx) (origin : Origin) (installed : List (String × Value)) (state : State) : Outcome := do
  let some host := origin.host | .error (.semanticFailure .invariant "error-exit-without-host")
  let envelope := (ctx.program.element? origin.element).bind (·.envelope?)
  let frame := state.localScope? host
  let held := (origin.patch ++ (frame.map state.ownVariables).getD []).map (·.1)
  let outward := installed.filter fun (name, _) => !held.contains name
  let mappings := (envelope.map (·.outputs)).getD []
  let frameReads := ctx.activityScope state host origin.scope
  let written ← match ctx.program.options.errorPathOutputs with
    | .mapped => ctx.completionOutputs state.logicalTimeMs ctx.program.options.localValues mappings frameReads installed origin.patch
    | .none => .ok []
  let writer : Writer := { rule := .outward, source := state.occurrenceSource host }
  let state ← if outward.isEmpty then .ok state else write ctx (frame.getD origin.scope) outward writer state
  write ctx origin.scope written writer state

/-- Raise the business Error `code` from the effect `item`: `variables` written outward from it first, as CIB sets an
external task worker's report before it raises a matching error definition (`ExternalTaskEntity.java:402-417`,
`:519-530`, R-N3 E2), then `patch`, the values the Activity holds as it raises, which its frame or instance carries to the
Error path (`Origin.patch`) and one without them writes beside it (`raisedLocals`). -/
def raiseFrom (ctx : Ctx) (item : OpenItem) (place : LocalPlace) (code : String) (message : Option String)
    (variables patch : List (String × Value)) (state : State) : Outcome := do
  match ctx.program.options.errorPathOutputs with
  | .mapped => .ok ()
  | .none => if !patch.isEmpty then .error (.rejected "error-path-outputs-not-accepted")
  let some owner := state.occurrence? item.id.occurrence
    | .error (.semanticFailure .invariant "effect-result-without-occurrence")
  let source := state.occurrenceSource item.id.occurrence
  let written := if variables.isEmpty then state
    else state.signal (.write (state.ownScope item.id.occurrence item.scope) variables { rule := .outward, source })
  let locals := if ctx.program.options.localValues == .outputSet then [] else patch
  .ok ((raisedLocals place source item.scope locals written).signal (.raise (.error code message)
    { element := item.element, scope := item.scope, activation := owner.activation, thrower := some item.id.occurrence,
      host := some item.id.occurrence, patch }))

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
      | .value value =>
        match value with
        | .bool holds =>
          if !holds then definedError ctx context lenient rest
          else match definition.code with
            | some code => .ok (some code)
            | none => .error (.rolledBack "error-definition-without-code")
        -- dynamic-only(mechanism PLAN:A3): admission refuses every Double and Date source (`value.double`, `value.date`)
        | .double _ | .date _ => .error (.unsupported "value-kind")
        | .null _ | .int _ _ | .decimal _ _ | .string _ | .stringList _ | .list _ | .map _ =>
          definedError ctx context lenient rest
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

/-- An effect's result patch is the work's own result, the names `Work.results` gives (a Script Task's result variable),
which is written to the nearest scope holding each name before the Activity leaves, as `execution.setVariable` does
(`ScriptTaskActivityBehavior.java:56-59`), and its OutputSet, the rest. A BPMN error raises from the Activity with the
occurrence as host, which leaves only once its catcher is known (`mappedErrorOutputs`): it writes no outputs (BPMN 2.0.2
§13.3.2) unless the profile maps them on the error path (CIB-EXT-0004, -0009, -0016). A technical failure has no BPMN
meaning (§13.3.3 defines only a fault) and refuses unless the profile opens an incident (CIB-EXT-0013, CIB-CFG-0008),
the effect's own even where a job's run reached it, whose run CIB fails (CIB-EXT-0049). An unsupported result ends the
input as `unsupported` with the host's code. -/
def effectResult (ctx : Ctx) (item : OpenItem) (outcome : EffectOutcome) (state : State) : Outcome :=
  -- A throw Event's effect has no envelope and so no output mappings (PC-MESSAGE-09): every result value it returns is a
  -- local of the throw, or the OutputSet's and so refused, as the profile says for an Activity's (CIB-EXT-0015, R-16).
  let envelope := (ctx.program.element? item.element).bind (·.envelope?)
  let mappings := (envelope.map (·.outputs)).getD []
  let activity := ((ctx.program.element? item.element).bind (·.activity?)).map (·.2)
  let rule := ctx.program.options.localValues
  let place := localPlace ctx item.element item.id.occurrence item.scope state
  let locals (values : List (String × Value)) := if rule == .outputSet then [] else values
  let definitions := ((activity.bind (·.work.service?)).bind (·.declared)).elim [] (·.errorDefinitions)
  match outcome with
  | .success patch workerLocals => do
    admitValues ctx.program.options.bounds ((patch ++ workerLocals).map (·.2))
    if let some code ← definedError ctx (workerReads ctx state item patch workerLocals) false definitions then
      return ← raiseFrom ctx item place code (item.kind.view.effect.bind (·.errorMessage)) patch workerLocals state
    let results := (activity.map (·.work.results)).getD []
    -- A worker's locals follow the result's other values, which take the same place (`localPlace`), so a local
    -- replaces the value of its name, as CIB writes its `localVariables` after its `variables`
    -- (`ExternalTaskEntity.java:509-517`, R-N3 E1).
    let (own, rest) := (patch.partition fun (name, _) => results.contains name).map id
      fun rest => rest.filter (fun (name, _) => !workerLocals.any (·.1 == name)) ++ workerLocals
    -- An instance that is its own frame writes no outputs under `activityLocals` (`effectCompletion`), but a failure
    -- of theirs still fails the result, so they are evaluated here for it.
    if (place matches .instance) && rule == .activityLocals then
      discard <| ctx.completionOutputs state.logicalTimeMs rule mappings (outputScope ctx state item) own rest
    let installed := if own.isEmpty then state
      else state.signal (.write (state.ownScope item.id.occurrence item.scope) own
        { rule := .outward, source := state.occurrenceSource item.id.occurrence })
    let installed ← localWrites place (state.occurrenceSource item.id.occurrence) item.scope (locals rest) installed
    .ok (installed.signal (effectCompletion place rule item.id.occurrence own rest))
  | .businessFailure code message patch => do
    admitValues ctx.program.options.bounds (patch.map (·.2))
    raiseFrom ctx item place code message [] patch state
  -- A worker's failure report writes its variables, then its locals, where a success would, but its task stays and no
  -- Conditional item is offered the writes (`Writer.offered`); it stores its message and sets the task's retries to its
  -- absolute count, opening the incident at 0 (`ExternalTaskEntity.java:402-422`, `:443-453`; R-N3 E3, E4, E7).
  | .technicalFailure message (some worker) _ => do
    match ctx.program.options.technicalFailure with
    -- dynamic-only(mechanism PLAN:P2): a host failure is an input; no admission can tell whether it will arrive.
    | .hostFailure => .error (.unsupported "effect-technical-failure")
    | .incident =>
      admitValues ctx.program.options.bounds ((worker.variables ++ worker.locals).map (·.2))
      let some detail := item.kind.view.effect | .error (.semanticFailure .invariant "effect-result-without-effect")
      -- A matching definition raises with the message just stored; its raise runs on, so its writes are offered.
      if let some code ← definedError ctx (workerReads ctx state item worker.variables worker.locals) true definitions then
        return ← raiseFrom ctx item place code (message.map cutCause) worker.variables worker.locals state
      let source := state.occurrenceSource item.id.occurrence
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
    if (activity.bind (·.work.service?)).any (·.declared.any (·.family == .externalTask)) then .error (.rolledBack code)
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
restriction. The wait models no key, since admission refuses a Receive Task correlation (`work.receive.correlation`),
so a criterion is an API criterion: `unsupported` under `modeledKey`, which does not select one, and checked in the
task's own scope under `apiCriteria` (`WorkHooks.criteriaHold`), as a Message subscription checks it. The delivery's own
variables follow the mapped outputs among the completion's writes, as on a catch (CIB-EXT-0025); `Hooks.delivered`
admits them only under `DeliveryVariables.installs`. A delivery waits for its item (`Laws.State.FiredFits`), so
`activity-message-without-message` is unreachable from a well-formed state (`Laws.Work.triggerActivity_message`); the
check stays. A Timer's fire is a timeout listener's (`fireTimeout`): its site stands at an Activity and holds a Timer, so
neither `activity-timer-without-timer` nor `Feature.Subscriptions.trigger`'s arm at that site is reachable on either path
a fire takes (`Proofs.Step.timerFire_activity`, `Proofs.Step.dispatchFire_activity`). -/
def triggerActivity (hooks : WorkHooks) (ctx : Ctx) (_ : Header) (payload : ActivityPayload) (item : OpenItem)
    (fired : Fired) (state : State) : Outcome :=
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
          .ok (state.signal (.complete item.id.occurrence .outgoing (.values (mapped ++ delivery.variables)) .outward))

/-- `Hooks.completeCall`: only a Call Activity starts a called instance. -/
def completeCall (ctx : Ctx) (header : Header) (payload : ActivityPayload) (root : ScopeOccurrence)
    (owner : Occurrence) (state : State) : Outcome :=
  let notCall : Outcome := .error (.semanticFailure .invariant "called-instance-without-call")
  match payload.work with
  | .call work => Call.returnFromCall ctx header payload work root owner state
  | .none => notCall
  | .manual => notCall
  | .user _ => notCall
  | .receive _ => notCall
  | .service _ => notCall
  | .send _ => notCall
  | .script _ => notCall
  | .rule _ => notCall

end Kernel.Feature.Work
