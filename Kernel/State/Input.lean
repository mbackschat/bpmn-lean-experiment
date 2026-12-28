module

public import Kernel.State.Wait
public import Kernel.State.Request

/-! # Kernel inputs

The inputs a host submits, the occurrence identities they name and the start triggers and deliveries they carry, and
the Signal broadcasts an instance hands the host to deliver to the population. Part of `Kernel.State`, which re-exports
it.
-/

public section

namespace Kernel

/-- The public identity of an occurrence: its process instance, the element, its activation number and the counter
that numbered it, so a Multi-Instance body and its first instance, which share element and activation, stay apart. -/
structure OccurrenceRef where
  processInstanceId : String
  element : ElementId
  activation : Nat
  role : ActivationRole
  deriving DecidableEq

/-- The public identity of the occurrence `name` names in a committed state, whose names are its identifiers. -/
def OccurrenceName.toRef (name : OccurrenceName) : OccurrenceRef :=
  { processInstanceId := name.processInstanceId.text, element := name.element, activation := name.activation.number
    role := name.role }

/-- The name of the occurrence a public identity names in a committed state. -/
def OccurrenceRef.toName (ref : OccurrenceRef) : OccurrenceName :=
  { processInstanceId := .named ref.processInstanceId, element := ref.element, activation := .committed ref.activation
    role := ref.role }

inductive StartTrigger where
  -- guard-exception(3): the start input's own statement of how it fired, not a second dispatch over `Trigger`.
  | none
  | timer (logicalTimeMs : Nat)
  | message (channel : MessageChannel) (payload : Option Value)
  | signal (address : SignalAddress) (variables : List (String × Value))
  | condition

/-- How a Signal delivery reached its occurrence. Only the population's fan-out builds `broadcast`; the scenario wire and
every external ingress decode to `targeted`, so no caller can set it (PC-SIGNAL-04). -/
inductive SignalReach where
  /-- A request naming one occurrence, admitted only under `signalDelivery = occurrenceTargeted` (CIB-EXT-0042). -/
  | targeted
  /-- One receiver of a broadcast or of a thrown Signal's intent, taken from the population's snapshot. -/
  | broadcast
  /-- A receiver in the thrower's own instance of a Signal thrown with `camunda:async` (R-35): an intermediate catch or an
  Event-Based Gateway arm takes a delivery job instead (`Feature.Subscriptions.scheduleDelivery`), as CIB schedules one
  for each subscription that declares one (`EventSubscriptionEntity.java:108-121`); a boundary and an Event Sub-Process
  start, which declare none, fire at once with the payload. Only a throw builds it. -/
  | scheduled
  deriving DecidableEq

/-- What a delivery delivers. An addressless Receive stays a delivery on the unspecified channel (CIB-INT-0004). -/
inductive DeliveryTrigger where
  | message (channel : MessageChannel)
  | signal (address : SignalAddress) (reach : SignalReach)

inductive CriterionTarget where
  | processVariable (name : String)
  | localVariable (name : String)
  | businessKey
  | processInstance
  deriving DecidableEq

/-- One entry of an input's ranking of the Conditional items its closure finds true at one evaluation: a public
element identity, as an occurrence names it. Every payload carries the ranking as `conditionChoices` (`Input`). -/
structure ConditionChoice where
  element : ElementId
  deriving DecidableEq

/-- A present null matches only a present null; an absent name matches nothing (PC-MESSAGE-08). -/
structure CorrelationMatch where
  target : CriterionTarget
  expected : Value

/-- Which of an input's variable lists a mark names: its one list, whatever its form calls it, or one of the two further
targets of a correlation, the first of them a modification's start's too. -/
inductive VariableTarget where
  | variables
  | localVariables
  | triggeredScopeVariables
  deriving DecidableEq

/-- A variable an input sets for its transaction alone, as a typed value marked transient does in CIB
(`TypedValue#isTransient`): its name, the list that binds it, and in a modification the position of the instruction that
sets it. Every payload that sets variables carries its marks as `transients`, which `Step.admitHead` rejects until a
profile selects them (`transient-variables-not-admitted`). -/
structure TransientMark where
  name : String
  target : VariableTarget := .variables
  instruction : Option Nat := none

/-- A Message or Signal delivered to the subscription `occurrence` names. `variables` are the delivery's own variables
beside its payload, which CIB installs in the receiving scope (CIB-EXT-0025); `Kernel.Step` rejects a non-empty list
(`delivery-variables-not-admitted`) unless the profile selects `DeliveryVariables.installs`. CIB's three variable
targets are three lists, since one correlation may set all three (`EventHandlerImpl.java:56-70`): `variables` outward
from the receiving execution, `localVariables` on it, and `triggeredScopeVariables` on the scope the firing triggers;
where the last two land is the receiver's (`Feature.Subscriptions.firedTargets`). -/
structure DeliveryInput where
  occurrence : OccurrenceRef
  trigger : DeliveryTrigger
  correlation : List CorrelationMatch := []
  payload : Option Value := none
  variables : List (String × Value) := []
  localVariables : List (String × Value) := []
  triggeredScopeVariables : List (String × Value) := []
  /-- The input's logical time (`Input.atMs`). -/
  atMs : Option Nat := none
  /-- The input's ranking of competing Conditional items (`Input.conditionChoices`). -/
  conditionChoices : List ConditionChoice := []
  /-- The input's issuing user (`Input.issuer`). -/
  issuer : Option Issuer := none
  /-- The host's answers to the script requests of the input's closure (`Input.answers`). -/
  answers : Answers := []
  /-- The variables the input sets for its transaction alone (`TransientMark`). -/
  transients : List TransientMark := []

/-- What a Signal firing hands the item it fires: the delivery's trigger, payload and variables. The item is the
firing's own (`Signal.fire`), so the firing names no occurrence, and a throw within a closure stores no number its commit
may still change (KD5). -/
structure SignalFiring where
  trigger : DeliveryTrigger
  payload : Option Value := none
  variables : List (String × Value) := []

/-! ## Inputs -/

/-- Where a modification or a deferred token places a begin: before an element, which enters it; after one, on its one
outgoing flow; or on a flow. -/
inductive PlacementSite where
  | before (element : ElementId)
  | after (element : ElementId)
  | flow (flow : FlowId)

/-- One instruction of a modification (`CommandAction.modify`) or of a start at chosen elements
(`StartInput.instructions`). `start` is CIB's `startBeforeActivity`, `startAfterActivity` and `startTransition` with the
ancestor instance they may name, its `variables` and `locals` what `setVariables` and `setVariablesLocal` set on it.
`cancel` is `cancelActivityInstance` and `cancelTransitionInstance`, whose job's occurrence carries the job's role. `cancelAll` is `cancelAllForActivity`: the occurrences there when the
instruction runs, those that earlier instructions started included, or under `current` the ones from before the command,
which only the modification of many instances asks for (`ProcessInstanceModificationCmd.java:114-134`). -/
inductive ModifyInstruction where
  | start (site : PlacementSite) (ancestor : Option OccurrenceRef) (variables locals : List (String × Value))
  | cancel (occurrence : OccurrenceRef)
  | cancelAll (element : ElementId) (current : Bool)

/-- A start of an instance. `instructions` are CIB's instantiation instructions
(`ProcessInstantiationBuilder#startBeforeActivity`, `startAfterActivity`, `startTransition`), which start the instance at
the elements they name in place of its start Event, and `skipCustomListeners` and `skipIoMappings` the options of their
execution (`ProcessInstantiationBuilder#execute(boolean, boolean)`); CIB refuses either option without an instruction
(`ProcessInstantiationBuilderImpl.java:152-156`). A restart is such a start, whose instructions, variables and business
key the host rebuilds from the historic instance (`RestartProcessInstancesCmd.java:102-116`), so it has no input of its
own. `Step.admittedStartsFired` refuses the instructions until they run (R-N1) and the options by their own codes (R-26). -/
structure StartInput where
  instanceId : String
  startEvent : Option ElementId := none
  variables : List (String × Value) := []
  trigger : StartTrigger := .none
  businessKey : Option String := none
  /-- The input's logical time (`Input.atMs`). -/
  atMs : Option Nat := none
  /-- The input's ranking of competing Conditional items (`Input.conditionChoices`). -/
  conditionChoices : List ConditionChoice := []
  /-- The input's issuing user (`Input.issuer`). -/
  issuer : Option Issuer := none
  /-- The host's answers to the script requests of the input's closure (`Input.answers`). -/
  answers : Answers := []
  /-- The variables the input sets for its transaction alone (`TransientMark`). -/
  transients : List TransientMark := []
  instructions : List ModifyInstruction := []
  skipCustomListeners : Bool := false
  skipIoMappings : Bool := false

/-- A host's change of an open User Task (`CommandAction.updateUserTask`), each as CIB's `TaskService` call of its name:
`assign` is `setAssignee`, `claim` is `claim` and `none` its release, `setOwner` is `setOwner`, `delegate` is
`delegateTask`, `resolve` is `resolveTask` with its variables, and `setLocals` and `removeLocals` are
`setVariablesLocal` and `removeVariablesLocal` on the task. Only `Feature.Work.updateUserTask` reads it. -/
inductive UserTaskUpdate where
  | assign (user : Option String)
  | claim (user : Option String)
  | setOwner (user : Option String)
  | delegate (user : Option String)
  | resolve (variables : List (String × Value))
  | setLocals (values : List (String × Value))
  | removeLocals (names : List String)

/-- One instruction of a migration plan, CIB's `MigrationInstruction`: the occurrences of the source definition's
`source` move to the target definition's `target`, and `updateEventTrigger` re-arms an Event's subscription from the
target's definition. -/
structure MigrationInstruction where
  source : ElementId
  target : ElementId
  updateEventTrigger : Bool := false

/-- A migration plan with its execution's options, CIB's `MigrationPlan` and `MigrationPlanExecutionBuilder`: the
definitions it maps from and to, its instructions, the variables it sets on the instance's scope after the migration,
and whether the migration skips custom listeners and input/output mappings (`MigrationPlan.java`,
`MigrationPlanExecutionBuilder.java:53-58`). -/
structure MigrationPlan where
  source : DefinitionRef
  target : DefinitionRef
  instructions : List MigrationInstruction
  variables : List (String × Value) := []
  skipCustomListeners : Bool := false
  skipIoMappings : Bool := false

/-- An incident command names the incident's `generation` (`IncidentDetail.generation`) beside its occurrence, so a
command issued against an incident that has since been resolved or reopened is rejected rather than applied to another
one. A retry carries the retries CIB's `setJobRetries` sets and the due date it may move the job to; only one retry
and no due date are accepted (`Step.command`), since the kernel holds no job's retry count or due date (AD8).

A variable command's `isLocal` is CIB's `setVariablesLocal`/`removeVariablesLocal` (`AbstractVariableScope.java:327-345`
is the non-local search): a local write targets the addressed occurrence's own scope occurrence, never a per-path frame.
`raiseError` and `raiseEscalation` are CIB's `TaskService.handleBpmnError`/`handleEscalation` on a User Task, which set
`variables` on the task's execution and then throw from it (`TaskEntity.java:1771-1805`). `Step.command` refuses both
until their stage (H3), and a local variable command at an occurrence (CIB-LIM-0214).

`suspend` and `activate` are CIB's suspension of a process instance or a job and its reverse
(`RuntimeService#suspendProcessInstanceById`, `ManagementService#suspendJobById`), which `SuspensionState` records;
`Step.command` refuses both until the owner scopes suspension's behaviour (O-S-2, recommended for P2).

`modify` is CIB's modification of a process instance (`RuntimeService#createProcessInstanceModification`), its
instructions run in order, each to its waits; `Step.command` refuses it until they run (R-N1). `skipCustomListeners`
and `skipIoMappings` are its execution's options (`ProcessInstanceModificationBuilder#execute`, `:174`), refused by
their own codes until their stage (R-26). `cancellationSourceExternal` is the builder's mark of an external
cancellation (`:143`), which CIB passes as `externallyTerminated` into each cancelled scope's `clearScope` and
`deleteCascade` (`ModifyProcessInstanceCmd.java:78`, `:89`): it fires the end listeners of an inactive scope execution
too (`PvmExecutionImpl.java:364`) and marks the history it ends externally terminated; refused by its own code until R-18
runs listeners.

The job and incident operations of an operator (R-32) keep CIB's arguments and are refused by `Step.command`:
`setJobDuedate` is `ManagementService#setJobDuedate`, `dueMs` its date, `none` CIB's `null`, and `cascade` whether a
cycle Timer's later occurrences move with it (`SetJobDuedateCmd`); `recalculateJobDuedate` re-resolves a Timer's due date
from now or, under `creationDateBased`, from the job's creation (`RecalculateJobDuedateCmd`); `deleteJob` removes a job
(`DeleteJobCmd`); `createIncident` opens an incident of a free type on an execution at an activity (`CreateIncidentCmd`),
and `resolveIncident` resolves one, by the incident's `generation` as the other incident commands name it
(`ResolveIncidentCmd`).
`migrate` is CIB's migration of a process instance to another definition (`RuntimeService#newMigration`);
`Step.command` refuses it whatever its plan until the migration's re-key is designed (R-N5). -/
inductive CommandAction where
  | completeUserTask (values : List (String × Value))
  | retryIncident (generation : Nat) (retries : Nat := 1) (dueMs : Option Nat := none)
  | cancelIncidentProcess (generation : Nat)
  | setVariables (values : List (String × Value)) (isLocal : Bool := false)
  | removeVariables (names : List String) (isLocal : Bool := false)
  | raiseError (code : String) (message : Option String) (variables : List (String × Value))
  | raiseEscalation (code : String) (variables : List (String × Value))
  | suspend
  | activate
  | modify (instructions : List ModifyInstruction) (skipCustomListeners : Bool := false) (skipIoMappings : Bool := false)
      (cancellationSourceExternal : Bool := false)
  | setJobDuedate (dueMs : Option Nat) (cascade : Bool)
  | recalculateJobDuedate (creationDateBased : Bool)
  | deleteJob
  | createIncident (incidentType : String) (configuration message : Option String)
  | resolveIncident (generation : Nat)
  | updateUserTask (update : UserTaskUpdate)
  | migrate (plan : MigrationPlan)

/-- What a command addresses: a process instance, as CIB's runtime calls name one by its process instance's ID, or one
occurrence by its public identity, as they name an execution, task or job. Only the variable and suspension commands
and a modification, which names nothing else, act on an instance, and `Step.command` refuses that form until its stage;
every other action names an occurrence. -/
inductive CommandSubject where
  | processInstance (processInstanceId : String)
  | occurrence (ref : OccurrenceRef)

structure CommandInput where
  subject : CommandSubject
  action : CommandAction
  /-- The input's logical time (`Input.atMs`). -/
  atMs : Option Nat := none
  /-- The input's ranking of competing Conditional items (`Input.conditionChoices`). -/
  conditionChoices : List ConditionChoice := []
  /-- The input's issuing user (`Input.issuer`). -/
  issuer : Option Issuer := none
  /-- The host's answers to the script requests of the input's closure (`Input.answers`). -/
  answers : Answers := []
  /-- The variables the input sets for its transaction alone (`TransientMark`). -/
  transients : List TransientMark := []

structure TimerInput where
  occurrence : OccurrenceRef
  logicalTimeMs : Nat
  /-- The input's logical time (`Input.atMs`). -/
  atMs : Option Nat := none
  /-- The input's ranking of competing Conditional items (`Input.conditionChoices`). -/
  conditionChoices : List ConditionChoice := []
  /-- The input's issuing user (`Input.issuer`). -/
  issuer : Option Issuer := none
  /-- The host's answers to the script requests of the input's closure (`Input.answers`). -/
  answers : Answers := []

/-- An external task's worker's failure report beside its message (CIB's `ExternalTaskEntity.failed`, R-N3): `retries` is
the absolute retry count the worker sets, never a decrement, and `variables` and `locals` the variables it writes, as a
completion's outputs and locals. -/
structure WorkerReport where
  retries : Nat
  variables : List (String × Value) := []
  locals : List (String × Value) := []

/-- Who failed an effect: its host or worker (`reported`), or the kernel, which under `ContinuationFailure.incident`
turns a failed continuation of a success or business-failure result into the effect's technical failure (`continuation`,
with the continuation's code; `Step.effectContinuation`). Only the kernel sets `continuation`; no codec reads it, so a
feature that owns the effect's work tells a job's failed run from a client command's (CIB-DEV-0018). -/
inductive FailureCause where
  | reported
  | continuation (code : String)

/-- An effect's result as its host reports it. `unsupported` reports a value or behavior the effect produced or needed that
the portable domain cannot represent, such as a result outside the value domain; the kernel ends the input as the
semantic outcome `unsupported` with that code and the state unchanged, for every effect kind alike. A host never
reports a transport or infrastructure failure through it: those are host outcomes, kept apart from semantic ones. -/
inductive EffectOutcome where
  /-- `locals` are an external task's worker's local variables (`complete(variables, localVariables)`, R-N3);
  `operations` are what a Script Task's script did through `execution` before it returned (R-48), which a business failure
  never carries, since a script reaches no `BpmnError` (SCRIPT-SEMANTICS-SPEC item 7). -/
  | success (outputs : List (String × Value)) (locals : List (String × Value) := [])
      (operations : List VariableOp := [])
  | businessFailure (code : String) (message : Option String) (outputs : List (String × Value))
  /-- `worker` is an external task's worker's own report of the failure (`failed(..., retries, ..., variables,
  localVariables)`, R-N3); `none` for a host's failure of the effect. -/
  | technicalFailure (message : Option String := none) (worker : Option WorkerReport := none)
      (cause : FailureCause := .reported)
  | unsupported (code : String)

structure EffectInput where
  occurrence : OccurrenceRef
  outcome : EffectOutcome
  /-- The input's logical time (`Input.atMs`). -/
  atMs : Option Nat := none
  /-- The input's ranking of competing Conditional items (`Input.conditionChoices`). -/
  conditionChoices : List ConditionChoice := []
  /-- The input's issuing user (`Input.issuer`). -/
  issuer : Option Issuer := none
  /-- The host's answers to the script requests of the input's closure (`Input.answers`). -/
  answers : Answers := []
  /-- The variables the input sets for its transaction alone (`TransientMark`). -/
  transients : List TransientMark := []

/-- General cancellation of the process instance `processInstanceId` names (HD4, CIB-EXT-0077): an input of its own, since
an instance holding no published wait has no occurrence a command could address. `skipSubprocesses` is CIB's
`deleteProcessInstance(..., skipSubprocesses = true)`, which detaches each called instance to run on as a root
(`PvmAtomicOperationDeleteCascade.java:57-59`); `Step` refuses it by its own code until the split of a called subtree
into its own instance is designed (R-66). `skipCustomListeners` and `skipIoMappings` are the
same call's options that skip the custom listeners and the input/output mappings of what the cancellation ends
(`RuntimeService.java:940`); `Step` refuses each by its own code until their stage (R-26). `externallyTerminated` is the
same call's mark of an external cancellation, `false` in its overloads without it (`RuntimeServiceImpl.java:176-178`,
`:246-248`), which CIB passes into the instance's `deleteCascade` and into the cancellation of a called instance's Call
(`AbstractDeleteProcessInstanceCmd.java:87-89`, `:100-103`), where it fires the end listeners of an inactive scope
execution too (`PvmExecutionImpl.java:364`), and records as the history's terminated state. CIB's REST interface always
sets it (`ProcessInstanceResourceImpl.java:69-81`), and only its `true` reads as cancelled in CIB's history, so `Step`
admits that value alone and refuses `false`, the default here as in CIB's Java overloads, by its own code. -/
structure CancelInstanceInput where
  processInstanceId : String
  skipSubprocesses : Bool := false
  skipCustomListeners : Bool := false
  skipIoMappings : Bool := false
  externallyTerminated : Bool := false
  /-- The input's logical time (`Input.atMs`). -/
  atMs : Option Nat := none
  /-- The input's ranking of competing Conditional items (`Input.conditionChoices`). -/
  conditionChoices : List ConditionChoice := []
  /-- The input's issuing user (`Input.issuer`). -/
  issuer : Option Issuer := none
  /-- The host's answers to the script requests of the input's closure (`Input.answers`). -/
  answers : Answers := []

/-- Guarded type: `Kernel.Step` owns matching on it. Every payload carries `atMs`, the input's logical time in
milliseconds: the clock advances to it before the input's transition, so a timer armed by the input counts from it, and
`none` leaves the clock where it is. Logical time is an explicit input, never a wall clock.

Every payload also carries `conditionChoices`, the explicit ranking by which the input decides Conditional items its
closure finds true together at one evaluation where firing one withdraws another (SUBSCRIPTIONS-SPEC "Conditions",
CIB-LIM-0053): the order of firings is a choice neither BPMN nor CIB makes, so the input states it; `[]` decides no such
contest, which stays `unsupported`.

Every payload also carries `issuer`, the user the call is authenticated as (`Issuer`), `none` for an unauthenticated
call. `Kernel.Step` rejects it on a Timer firing and an effect result (`issuer-not-admitted`): CIB fires a Timer in a
job, which runs unauthenticated, and continues a synchronous delegate in the command that reached it, whose issuer the
effect records (`EffectDetail.issuer`).

Every payload also carries `answers`, its host's answers to the script requests its closure made (`HostRequest`),
which only the host's request loop authors: the run evaluates them through `Step.issuerContext` alone. -/
inductive Input where
  | start (payload : StartInput)
  | command (payload : CommandInput)
  | deliver (payload : DeliveryInput)
  | timerFire (payload : TimerInput)
  | effectResult (payload : EffectInput)
  | cancelInstance (payload : CancelInstanceInput)

/-- What an expression reads: the variables in view and the logical time, never a wall clock. -/
structure EvalContext where
  variables : List (String × Value)
  nowMs : Nat
  /-- The program's value bounds (`ProfileOptions.bounds`), which a JUEL result's portable-domain check reads. -/
  bounds : Bounds
  /-- Whether a JUEL result passes the portable-domain check before the site sees it; the Multi-Instance count and
  collection sites read it first (EXPRESSION-SEMANTICS-SPEC "Multi-Instance level", Results). -/
  domainChecked : Bool := true
  /-- The input's answers to script requests (`Input.answers`): `Step.issuerContext` sets them on every evaluation of the
  input's closure, whatever a hook leaves here. -/
  answers : Answers := []

/-- A Signal thrown to the population, which the host publishes after the input commits (PC-SIGNAL-01, PC-SIGNAL-04). -/
structure BroadcastIntent where
  address : SignalAddress
  variables : List (String × Value) := []
  businessKey : Option String := none
  origin : OccurrenceName
  /-- The issuer of the unit that threw it (`Ctx.recordedIssuer`), `none` for an asynchronous Signal, whose receivers
  CIB reaches in jobs; the population passes it to the deliveries and starts of its cascade, which CIB runs in the
  throwing command. -/
  issuer : Option Issuer := none

end Kernel
