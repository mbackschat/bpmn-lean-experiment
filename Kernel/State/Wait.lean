module

public import Kernel.State.Key
public import Kernel.IL.Timer

/-! # Open-wait details

What an open item publishes besides its identity: one typed detail per `OpenKind`, and `WaitView`, the
uniform reading of an open wait. Part of `Kernel.State`, which re-exports it.
-/

public section

namespace Kernel

/-- A task's delegation as CIB records it (`DelegationState`, CIB-EXT-0065): `pending` once delegated, `resolved` once
resolved. -/
inductive Delegation where
  | pending
  | resolved

/-- What an open User Task publishes besides its identity. Metadata is published only when the task carries
candidate groups; form fields are `(key, type)` pairs. `description` is CIB's task description, which only a profile
publishing it fills (`TaskDescription.published`, CIB-EXT-0050), and a task without one publishes no `description`
member. `owner`, `delegation` and `locals`, the task's own variables, only a host's update sets
(`Feature.Work.updateUserTask`), and each is published only when set; the locals end with the item, as CIB deletes a
task's variables with the task (`TaskManager.java:88-90`). -/
structure UserTaskDetail where
  name : Option String
  assignee : Option String := none
  candidateUsers : List String := []
  candidateGroups : List String := []
  formKey : Option String := none
  formFields : List (String × String) := []
  dueDate : Option String := none
  followUpDate : Option String := none
  priority : Option Int := none
  inputs : List (String × Value) := []
  description : Option String := none
  owner : Option String := none
  delegation : Option Delegation := none
  locals : List (String × Value) := []

/-- A Message address: the Message's identifier and, when the model routes it through an Operation, that
Operation. `messageId = none` is an unspecified Message. -/
structure MessageChannel where
  messageId : Option String
  interfaceRef : Option String := none
  operationRef : Option String := none
  deriving DecidableEq

structure MessageWaitDetail where
  channel : MessageChannel
  /-- The delivery carries a payload the wait writes. -/
  payload : Bool := false
  /-- The correlation keys a delivery must match: such a wait is published as a definition-scoped correlated
  publication, never as a directly addressed delivery
  ([specification](../../docs/kernel/semantics/SUBSCRIPTIONS-SEMANTICS-SPEC.md)). -/
  criteria : List String := []
  /-- The Message name the subscription resolved when it opened, under `MessageNames.addresses` (CIB-LIM-0022), which
  an engine-wide publication addresses; `none` otherwise. -/
  name : Option String := none

/-- A Signal address: the Signal's QName under `SignalNames.identifier` (BPMN 2.0.2 Table 10.100), its evaluated name
under `SignalNames.addresses`. -/
inductive SignalAddress where
  | qualified (ref : QName)
  | named (name : String)
  deriving DecidableEq

/-- The one match of a Signal delivery, intent or start trigger against a subscription: an equal address of the same
kind, so a name never reaches a QName subscription or the reverse. -/
def SignalAddress.matches (delivered subscribed : SignalAddress) : Bool :=
  decide (delivered = subscribed)

structure SignalWaitDetail where
  address : SignalAddress
  payload : Bool := false

/-- `lastValue` is the most recent evaluation under `conditionalRetrigger.edge`; `none` under `eachWrite`, where every
passing write is its own fact (PC-CONDITION-01). -/
structure ConditionalWaitDetail where
  variableName : Option String := none
  variableEvents : List String := []
  lastValue : Option Bool := none

/-- Whether a process instance or a job is suspended: CIB excludes a suspended execution from Signal broadcast and
Message correlation and acquires no suspended job (`EventSubscription.xml:144,155,170`,
`DefaultCorrelationHandler.java:131`), so a population fan-out reads it. Every instance and job is `active` until the
owner scopes suspension's behaviour (O-S-2, recommended for P2); the shape is here so that scope changes no state shape. -/
inductive SuspensionState where
  | active
  | suspended
  deriving DecidableEq

/-- What a failed run left on its job or Timer: the activity that failed, the failure's
stable code, in place of CIB's exception message, and the logical time of the run. CIB keeps the message on the job, also while retries are left, and freezes it on the
`failedJob` incident it opens at none (`JobEntity.java:381-383`); both read it here, since nothing but a failed run
changes it. Stored and unpublished (CIB-LIM-0131). -/
structure JobFailure where
  /-- The element whose micro-step failed, CIB's failed activity of the job (`Step.locate`); the item's own when the
  firing itself failed. -/
  activity : ElementId
  code : String
  atMs : Nat

/-- A failed run as it lowers a job's or a Timer's retries (`Step.jobFailure`): the time its retry cycle moved the next
run to, `none` without a cycle, and its failure. -/
structure FailedRun where
  dueMs : Option Nat
  failure : JobFailure

/-- A Timer, which CIB fires in a job of its own (`TimerEntity` is a `JobEntity`), so a firing that fails fails that job
(`Step.jobRun`): `retries` the executions left once one failed (`none` before the first failure, CIB's default of three
then counting down, `Feature.Subscriptions.setJobRetries`), `failures` its incidents, `suspension` whether its job is
suspended, as a job's (`JobDetail.suspension`), and `cancellable` fixed when its incident opens, as a
job's (`JobDetail`). A failed Timer stays this item, at its deadline, and its incident is read from
it (`TimerDetail.incidentOpen`). A cycle's next occurrence is armed once per Timer (`TimerDetail.followUp`):
by its first failure, or else by its firing. -/
structure TimerDetail where
  deadlineMs : Nat
  recurrence : Option TimerRecurrence := none
  retries : Option Nat := none
  failures : Nat := 0
  suspension : SuspensionState := .active
  /-- The priority CIB evaluates when it creates the job (`DefaultJobPriorityProvider.java:38-46`), `none` until
  admission admits a priority (`job.priority`, S15). -/
  priority : Option Int := none
  cancellable : Bool := false
  /-- The last failed run's failure, `none` before the first. -/
  lastFailure : Option JobFailure := none

/-- A failed Timer's incident is open while it has no retries left, as a job's is (`JobDetail.incidentOpen`). -/
def TimerDetail.incidentOpen (timer : TimerDetail) : Bool := timer.retries == some 0

/-- A cycle Timer's next occurrence (`Timer.successor`: one period, or the next Cron match, after the deadline it fired
at, never after the firing's own time), `none` once its count is spent or for a Timer that failed before, whose first
failure armed it already, as CIB arms the next cycle's job when a cycle's job first fails
(`RepeatingFailedJobListener.java:57-70`) and marks the failed one so its later run arms none (`TimerEntity.java:85-86`).
The next occurrence keeps the Timer's priority and suspension, as CIB copies the job it follows
(`TimerEntity.java:64-80`) and evaluates no priority again. -/
def TimerDetail.followUp (timer : TimerDetail) : Option TimerDetail :=
  match timer.retries, timer.recurrence with
  | none, some recurrence =>
    (Timer.successor timer.deadlineMs recurrence).map fun (next, followed) =>
      { deadlineMs := next, recurrence := some { recurrence with remaining := followed.remaining },
        priority := timer.priority, suspension := timer.suspension }
  | some _, _ | none, none => none

/-- What a Send Task's or throwing Message's effect addresses (PC-AUTO-04, PC-MESSAGE-09). -/
structure SendDescriptor where
  recipient : Option String := none
  correlation : List (String × Value) := []

/-- The user a CIB call is authenticated as (`IdentityService#setAuthentication`): its user and, when the caller states
them, its groups, where `none` and `[]` differ as CIB's null and empty lists do (`CommandContextFunctions.java:31-46`).
An input carries one as `issuer`, absent for an unauthenticated call; `Kernel.Step` rejects one it does not admit
(`admitHead`). -/
structure Issuer where
  userId : String
  groupIds : Option (List String) := none
  deriving DecidableEq

/-- `failures` counts the incidents this effect occurrence has had; a retry reopens it with the same activation.
`issuer` is the issuer of the unit that opened it (`Ctx.recordedIssuer`), as CIB runs a synchronous delegate and its
continuation in the command that reached it (CIB-OP-0002), while the kernel commits at the effect; nothing reads it.
`retries` is the runs of the effect's job left once one failed, as CIB counts a job's retries, none before the first
failure, when the job has `defaultJobRetries` or its retry cycle's (`Feature.Work.effectResult`), and `dueMs` the time
its next run is due once a retry cycle moved it (`failedRun`): the host starts that run no earlier, and a result before
it is refused (`Step.deliverEffectResult`).
`suspension` is whether its job or external task is suspended, as CIB keeps a suspension
state on both (`JobEntity`, `ExternalTaskEntity`).
-/
structure EffectDetail where
  protocol : String
  operation : String
  arguments : List (String × Value) := []
  failures : Nat := 0
  send : Option SendDescriptor := none
  issuer : Option Issuer := none
  retries : Option Nat := none
  dueMs : Option Nat := none
  suspension : SuspensionState := .active
  /-- The priority CIB evaluates when it creates the job (`DefaultJobPriorityProvider.java:38-46`), `none` until
  admission admits a priority (`job.priority`, S15). -/
  priority : Option Int := none
  /-- The message of the external task worker's last failure report, cut as CIB cuts it (`Hooks.cutCause`), which a
  later report replaces and an Error definition's match raises with (`ExternalTaskEntity.java:305-309`, R-N3 E3). -/
  errorMessage : Option String := none

/-- Which side of its element an asynchronous continuation's job stands on, and the flow it resumes by: `before` stands
in place of an element's begin, which its job input makes afresh, arriving by `incoming`, the flow whose arrival opened
it, or by none, as a root start's does (`Program.standingStart?`); `after` stands once the element's occurrence
completed, and its job input moves a fresh token on `flow`, one job per flow the completion left by (CIB-EXT-0027);
`finish` stands once the occurrence of an element with no outgoing flow completed, and its job input ends the path
there, as CIB's `asyncAfter` defers `ACTIVITY_END` (`PvmAtomicOperationActivityEnd.java:41-43`).
Identifying data only: none carries a request or a continuation. -/
inductive JobPhase where
  | before (incoming : Option FlowId)
  | after (flow : FlowId)
  | finish
  /-- A Multi-Instance instance's `asyncBefore` job (R-01): it stands on the instance's own reservation on its element's
  counter, staged at the instance's generation in item order (`State.openInstanceJob`), and its run begins that
  reservation; it resumes by no flow. -/
  | staged
  /-- A Multi-Instance instance's `asyncAfter` job (R-04): it stands on an anchor reservation on the element's job
  counter in the instance's scope occurrence, continuing into the body, opened once the instance completed
  (`State.openInstanceAfterJob`); its run completes the anchor by no flow, whose continuation counts the instance
  (`Hooks.instanceCompleted`). -/
  | counted
  /-- A Compensation Event Sub-Process's `asyncBefore` job (R-07): it stands on an anchor reservation on the handler's job
  counter in the handler's context, the scope occurrence `Feature.Compensation.beginHandler` entered for it, whose key is
  the handler's child key of the run's scope occurrence (`State.openHandlerJob`); its run completes the anchor by no flow
  and begins the handler afresh there, continuing into the run its context's key names. CIB stands it on the
  compensating execution before it creates the Event Sub-Process's scope (`CompensationEventHandler.java:70-71`,
  `PvmAtomicOperationActivityStartCreateScope.java:30`). -/
  | handler
  /-- A Signal delivery job (R-35) at the `delivery` site of its catch or Event-Based Gateway: it stands on an anchor
  reservation on the catch's job counter, and its run completes the anchor by no flow and fires the Signal item it
  delivers to with no variables (`Feature.Subscriptions.fireDelivery`), as CIB's `ProcessEventJobHandler` calls
  `eventReceived(null, false)` (`ProcessEventJobHandler.java:36-46`). -/
  | delivery

/-- What a job's phase says to publication, the retry cycle and the committed flow, read in one place. -/
structure JobPhaseView where
  /-- The side of its element the job stands on, by the name publication gives it (`Run.jobFields`). -/
  side : String
  /-- The flow the job's token is committed to, which its element's completion chose. -/
  flow : Option FlowId
  /-- Whether the job stands for a Multi-Instance instance, not its body, though its anchor numbers on the job counter
  (`Hooks.retryCycleOf`). -/
  countsInstance : Bool
  /-- The kind of the job definition the job is created under, and whether it is a looping element's instance
  definition, CIB's inner activity's (`BpmnParse.java:2412-2426`), not its body's or a plain element's: the phase-to-kind
  mapping `Host.jobDefinitions` publishes (R-31). `none` for a Signal delivery job, whose `event` job definition the
  kernel does not publish. -/
  definition : Option (JobDefinitionKind × Bool)
  /-- Whether the job's run begins its element afresh where the job stood (`Feature.Subscriptions.fireJob`,
  `fireInstance`), not completing an anchor that left already: where an admission walk of the run's closure lands
  (`AdmissionRegistry.jobLanding`). -/
  beginsAfresh : Bool

def JobPhase.view : JobPhase → JobPhaseView
  | .before _ =>
    { side := "before", flow := none, countsInstance := false, definition := some (.asyncBefore, false), beginsAfresh := true }
  | .after flow =>
    { side := "after", flow := some flow, countsInstance := false, definition := some (.asyncAfter, false), beginsAfresh := false }
  | .finish =>
    { side := "finish", flow := none, countsInstance := false, definition := some (.asyncAfter, false), beginsAfresh := false }
  | .staged =>
    { side := "instance", flow := none, countsInstance := false, definition := some (.asyncBefore, true), beginsAfresh := true }
  | .counted =>
    { side := "instanceAfter", flow := none, countsInstance := true, definition := some (.asyncAfter, true), beginsAfresh := false }
  | .handler =>
    { side := "before", flow := none, countsInstance := false, definition := some (.asyncBefore, false), beginsAfresh := true }
  | .delivery => { side := "delivery", flow := none, countsInstance := false, definition := none, beginsAfresh := false }

/-- What a phase may fix of where its job stands (`JobPhase.Stands`): the counter its anchor numbers on, whether the
anchor continues into a Multi-Instance body, and the element its scope occurrence was entered for, `none` in the process
root. The commit's renaming keeps each, so a job's clause survives it with no case on the phase. -/
structure JobPlace where
  role : ActivationRole
  intoBody : Bool
  entered : Option ElementId

/-- Where a job of each phase stands at `element`, one arm per phase, so an opener states its own phase's alone and a new
phase adds an arm (hub class H7). An instance's `asyncBefore` job stands on the instance's own reservation; every other on
its element's job counter: a `before` job where its flow, if any, ends, a `finish` job where none leaves, an instance's
`asyncAfter` job continuing into its body, a Compensation Event Sub-Process's job in the scope occurrence entered for
it. `Feature.Subscriptions.fireJob` checks an `after` job's flow.
It is defined beside the type, and `JobPlace` with it, since a `Laws` module defining it would be one more owner of
`JobPhase` (guard 1). -/
def JobPhase.Stands (program : Program) (element : ElementId) (place : JobPlace) : JobPhase → Prop
  | .before incoming => place.role = .job ∧ ∀ flow, incoming = some flow → program.target? flow = some element
  | .after _ => place.role = .job
  | .finish => place.role = .job ∧ (program.outgoing? element).any (·.isEmpty) = true
  | .staged =>
    place.role = .element ∧ place.intoBody = true ∧ program.stagesInstances element = true ∧
      ((program.element? element).bind (·.start?)).isSome = false
  | .counted => place.role = .job ∧ place.intoBody = true
  | .handler => place.role = .job ∧ place.entered = some element
  | .delivery => place.role = .job

/-- The phase with each flow it names replaced by `f`'s, as publication names a flow as its author wrote it
(`Host.publicJob`). -/
def JobPhase.mapFlows (f : FlowId → FlowId) : JobPhase → JobPhase
  | .before incoming => .before (incoming.map f)
  | .after flow => .after (f flow)
  | .finish => .finish
  | .staged => .staged
  | .counted => .counted
  | .handler => .handler
  | .delivery => .delivery

/-- The job of an asynchronous continuation no effect stands for, which the kernel runs as an input of its own (AD8):
an open item on its element's job counter (`ActivationRole.job`) standing at `phase`, due at `dueMs`, with `retries`
the executions left once one failed (`none` before the first failure, CIB's default of three then counting down,
`Feature.Subscriptions.setJobRetries`), `failures` its incidents and `suspension` whether it is suspended.

A failed job stays this item: its incident is read from it (`JobDetail.incidentOpen`), never an incident item, so the
item keeps waiting for its trigger on its unbegun anchor (`Laws.State.AwaitsTrigger`). `cancellable` is fixed when its
incident opens, as an effect incident's is (`IncidentDetail.cancellable`). `incidentHeld` is CIB's failed job whose
retries an operator raised by job definition, which leaves its incident open (`setJobRetriesByJobDefinitionId`,
`SetJobRetriesCmd` updates only the jobs' retries); `Step.command` admits no such command, so it is never set. -/
structure JobDetail where
  phase : JobPhase
  dueMs : Nat
  retries : Option Nat := none
  failures : Nat := 0
  suspension : SuspensionState := .active
  /-- The priority CIB evaluates when it creates the job (`DefaultJobPriorityProvider.java:38-46`), `none` until
  admission admits a priority (`job.priority`, S15). -/
  priority : Option Int := none
  cancellable : Bool := false
  incidentHeld : Bool := false
  /-- The last failed run's failure, `none` before the first. -/
  lastFailure : Option JobFailure := none

/-- Whether a job's incident is open (owner decision 2026-12-09, K2 option d): CIB opens a failed job's incident when
its retries reach zero and resolves it when they rise above zero (`JobEntity.java:319-329`), and an operator's raise by
job definition holds it open (`incidentHeld`). The one reading of a job's incident; publication and the incident
commands derive it from here (`WaitView.openIncident?`). -/
def JobDetail.incidentOpen (job : JobDetail) : Bool := job.retries == some 0 || job.incidentHeld

/-- What an incident item's failure belongs to: an effect. A failed job is no incident item but the job's own item, an
asynchronous continuation's (`JobDetail.incidentOpen`) or a Timer's (`TimerDetail.incidentOpen`). -/
inductive IncidentSubject where
  | effect (detail : EffectDetail)

/-- `cancellable` publishes the `cancelIncidentProcess` interaction beside `retryIncident`. `cause` is the failure's
message as its host reported it (`EffectOutcome.technicalFailure`), CIB's incident message, published as the incident's
`cause` (`Run.incidentFields`) and cut to CIB's length by `Hooks.cutCause`. -/
structure IncidentDetail where
  subject : IncidentSubject
  generation : Nat := 1
  cancellable : Bool := false
  cause : Option String := none

/-- Guarded type: only `OpenKind.view` and the codec match on it. Each kind carries the typed detail its public
observation needs, filled by the feature that opens the item. -/
inductive OpenKind where
  | userTask (detail : UserTaskDetail)
  | message (detail : MessageWaitDetail)
  | signal (detail : SignalWaitDetail)
  | conditional (detail : ConditionalWaitDetail)
  | timer (detail : TimerDetail)
  | effect (detail : EffectDetail)
  | incident (detail : IncidentDetail)
  | job (detail : JobDetail)

/-- The inputs a host can submit; `Kernel.Step.step` dispatches on `Input`, which has one constructor per tag. -/
inductive InputTag where
  | start
  | command
  | deliver
  | timerFire
  | effectResult
  | cancelInstance
  deriving DecidableEq

/-- An input that a caller closes a wait with. -/
inductive CallerInput where
  | command
  | deliver
  deriving DecidableEq

def CallerInput.tag : CallerInput → InputTag
  | .command => .command
  | .deliver => .deliver

/-- The run a host owes a Timer or a job: when it is due, and which attempt it is, the incidents the work has had and
the runs left once one failed. -/
structure Firing where
  dueMs : Nat
  failures : Nat
  retries : Option Nat

def TimerDetail.firing (timer : TimerDetail) : Firing :=
  { dueMs := timer.deadlineMs, failures := timer.failures, retries := timer.retries }

def JobDetail.firing (job : JobDetail) : Firing :=
  { dueMs := job.dueMs, failures := job.failures, retries := job.retries }

/-- Guarded type: how an open wait ends, and for a wait its host ends, which attempt is owed and when. The one source a
host arms, starts, holds and releases work by, so a Timer or a job whose incident is open, which a command closes, names
no run at all (R3). It keeps the run and not the whole detail of a Timer or job, since a view's detail changes where the
run does not: publication renames a job's flow (`Host.publicJob`) and a suspended definition suspends a new Timer
(`OpenKind.created`). -/
inductive Closing where
  /-- A variable write closes it. -/
  | write
  | caller (input : CallerInput)
  | timer (firing : Firing)
  | job (firing : Firing)
  | effect (detail : EffectDetail)

/-- The input that closes a wait, `none` for one a variable write closes. -/
def Closing.input : Closing → Option InputTag
  | .write => none
  | .caller input => some input.tag
  | .timer _ | .job _ => some .timerFire
  | .effect _ => some .effectResult

/-- The deadline of a Timer its host fires, `none` for a job, whose due time publication would take for a Timer's. -/
def Closing.deadlineMs : Closing → Option Nat
  | .timer firing => some firing.dueMs
  | .write | .caller _ | .job _ | .effect _ => none

/-- One open wait, read uniformly: how it ends, how publication names it, and its typed detail. No consumer matches
`OpenKind`; each reads the field it is about. -/
structure WaitView where
  closing : Closing
  published : Option (String × Nat) := none
  recurrence : Option TimerRecurrence := none
  channel : Option MessageChannel := none
  payload : Bool := false
  criteria : List String := []
  name : Option String := none
  signal : Option SignalWaitDetail := none
  conditional : Option ConditionalWaitDetail := none
  userTask : Option UserTaskDetail := none
  effect : Option EffectDetail := none
  incident : Option IncidentDetail := none
  job : Option JobDetail := none
  timer : Option TimerDetail := none

/-- `Closing.input` of the wait. -/
def WaitView.input (view : WaitView) : Option InputTag := view.closing.input

/-- `Closing.deadlineMs` of the wait. -/
def WaitView.deadlineMs (view : WaitView) : Option Nat := view.closing.deadlineMs

def OpenKind.view : OpenKind → WaitView
  | .userTask detail => { closing := .caller .command, published := some ("userTask", 0), userTask := some detail }
  | .message detail =>
    { closing := .caller .deliver, published := some ("message", 1), channel := some detail.channel, payload := detail.payload
      criteria := detail.criteria, name := detail.name }
  | .signal detail => { closing := .caller .deliver, signal := some detail, payload := detail.payload }
  | .conditional detail => { closing := .write, conditional := some detail }
  -- A Timer whose incident is open publishes as a job's does, and no due time, so nothing fires it (R3).
  | .timer detail =>
    if detail.incidentOpen then { closing := .caller .command, published := some ("incident", 4), timer := some detail }
    else
      { closing := .timer detail.firing, published := some ("timer", 2), recurrence := detail.recurrence
        timer := some detail }
  | .effect detail => { closing := .effect detail, published := some ("effect", 3), effect := some detail }
  | .incident detail => { closing := .caller .command, published := some ("incident", 4), incident := some detail }
  -- A job's due time is its arrival's or a later one a retry cycle set. A job whose incident is open publishes as an
  -- incident, closed by an incident command, at an incident's place (R4), and no firing, as CIB acquires no job without
  -- retries (R3).
  | .job detail =>
    if detail.incidentOpen then { closing := .caller .command, published := some ("incident", 4), job := some detail }
    else { closing := .job detail.firing, published := some ("job", 5), job := some detail }

/-- The suspension state of the job a wait stands for, `none` for a wait no job stands for: an asynchronous
continuation's, a Timer's, an effect's, or the failed effect's an incident item holds, since CIB suspends a job and an
external task alike (`JobEntity`, `ExternalTaskEntity`). The one reading of a job's suspension; the suspension commands
address a job through it. -/
def WaitView.jobSuspension? (view : WaitView) : Option SuspensionState :=
  (view.job.map (·.suspension)) <|> (view.timer.map (·.suspension)) <|> (view.effect.map (·.suspension)) <|>
    view.incident.map fun incident => match incident.subject with | .effect detail => detail.suspension

/-- A job definition of the program as the state names it (R-31): the element it sits on, by its internal identifier,
which is unique across the processes one program carries, so no definition key is needed; its kind; and whether it is a
looping element's instance definition (`JobPhaseView.definition`). A host translates a published `JobDefinitionKey` of
a deployed definition into it. -/
structure JobDefinitionRef where
  element : ElementId
  kind : JobDefinitionKind
  inner : Bool
  deriving DecidableEq

/-- `kind`, whose job is `detail`, as a job created for `element`: suspended where `suspended` holds for the definition
its phase names (`JobPhaseView.definition`), kept where its phase names none, a Signal delivery job's. -/
def OpenKind.createdJob (suspended : JobDefinitionRef → Bool) (element : ElementId) (detail : JobDetail) (kind : OpenKind) :
    OpenKind :=
  match detail.phase.view.definition with
  | some (definition, inner) =>
    if suspended { element, kind := definition, inner } then .job { detail with suspension := .suspended } else kind
  | none => kind

/-- `kind`, whose Timer is `armed`, as a Timer created for `element`: suspended where its Timer job definition is. -/
def OpenKind.createdTimer (suspended : JobDefinitionRef → Bool) (element : ElementId) (armed : TimerDetail) (kind : OpenKind) :
    OpenKind :=
  if suspended { element, kind := .timer, inner := false } then .timer { armed with suspension := .suspended } else kind

/-- `kind` as a job created for `element` under a suspended job definition: its job or Timer suspended, as CIB's
`JobDeclaration.createJobInstance` takes the definition's suspension state (`JobDeclaration.java:90-104`). It reads the
kind through its view and leaves each wait kind's change to its own function (`createdJob`, `createdTimer`), so no
claim about it relates two kinds (KD8). Any other kind is kept as it is: an effect, CIB's external task, names no job
definition and is created active (`ExternalTaskEntity.java:568-587`). -/
def OpenKind.created (suspended : JobDefinitionRef → Bool) (element : ElementId) (kind : OpenKind) : OpenKind :=
  match kind.view.job, kind.view.timer with
  | some detail, _ => OpenKind.createdJob suspended element detail kind
  | none, some armed => OpenKind.createdTimer suspended element armed kind
  | none, none => kind

/-- The open incident a wait publishes and the incident commands address, as its generation and whether it publishes
`cancelIncidentProcess`: an incident item's, or a job's or a Timer's whose incident is open (`JobDetail.incidentOpen`,
`TimerDetail.incidentOpen`). A generation counts the incidents of the failing work, an effect's
(`EffectDetail.failures`), a job's (`JobDetail.failures`) or a Timer's (`TimerDetail.failures`). -/
def WaitView.openIncident? (view : WaitView) : Option (Nat × Bool) :=
  (view.incident.map fun incident => (incident.generation, incident.cancellable)) <|>
    (view.job.bind fun job => if job.incidentOpen then some (job.failures, job.cancellable) else none) <|>
    view.timer.bind fun timer => if timer.incidentOpen then some (timer.failures, timer.cancellable) else none

end Kernel
