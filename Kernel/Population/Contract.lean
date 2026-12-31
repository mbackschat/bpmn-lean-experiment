module

public import Kernel.Population.InstanceNames
public import Kernel.State

/-! # Population: contract

The data a population run reads and answers: deployments, stimuli, commands, their resolutions and the run's
result ([specification](../../docs/kernel/semantics/POPULATION-SEMANTICS-SPEC.md)).
-/

public section

namespace Kernel.Population

/-- The source overlay a definition was compiled with. -/
structure Overlay where
  id : String
  sha256 : String
  deriving DecidableEq

/-- A deployed definition's identity as a publication addresses it: definitions whose local identifiers agree but
whose source, overlay or profile differ are distinct (specification, global command). -/
structure DeploymentRef where
  sourceId : String
  sourceSha256 : String
  overlay : Option Overlay
  profile : String
  deriving DecidableEq

/-- One deploy event of a scenario definition. `deploymentId` is its deploy ordinal across the population, from 1; `key`
its root process id; `versions` gives each process key it contains 1 + the number of earlier deployments containing
that key. -/
structure Deployment where
  deploymentId : Nat
  definitionRef : String
  ref : DeploymentRef
  key : String
  versions : List (String × Nat)
  deployedAtMs : Nat
  program : Program

/-- The current deployment of a process key, or one exact deployment. -/
inductive DefinitionSelector where
  | processKey (key : String)
  | deployment (deploymentId : Nat)

inductive MessageAddress where
  | channel (channel : MessageChannel)
  | name (name : String)

inductive PublishMode where
  | any
  | executionsOnly
  | startOnly
  deriving DecidableEq

/-- How many receivers a publication correlates: exactly one, or every one it reaches (CIB's `correlateAll`). -/
inductive PublicationCardinality where
  | exactlyOne
  | all
  deriving DecidableEq

/-- Which tenants a command reaches (R-N2): `withoutTenant` the definitions and instances without one, `tenant id` that
tenant's; a command without a selector reaches every tenant's (`MessageCorrelationBuilderImpl.java:214-228`,
`SignalEventReceivedBuilderImpl.java:69-84`, `ConditionEvaluationBuilderImpl.java:107-118`). The population has one
tenant, so every selector is refused until multi-tenancy lands (CIB-LIM-0033). -/
inductive TenantSelector where
  | withoutTenant
  | tenant (id : String)
  deriving DecidableEq

/-- A Message publication; `criteria` are read as the profile's `messageCorrelation` says. `variables`,
`localVariables` and `triggeredScopeVariables` are CIB's three variable targets, as a delivery carries them
(`DeliveryInput`); the last two and `cardinality := .all` are refused until H2 (`publicationFormRefusal`). -/
structure Publication where
  commandId : String
  definition : Option DefinitionSelector
  message : MessageAddress
  criteria : List CorrelationMatch
  payload : Option Value
  variables : List (String × Value)
  businessKey : Option String
  mode : PublishMode
  /-- The publisher's issuing user (`Input.issuer`), which every delivery and start the publication causes carries. -/
  issuer : Option Issuer := none
  localVariables : List (String × Value) := []
  triggeredScopeVariables : List (String × Value) := []
  cardinality : PublicationCardinality := .exactlyOne
  /-- The variables the publication marks transient (`TransientMark`), rejected until a profile selects them. -/
  transients : List TransientMark := []
  tenant : Option TenantSelector := none

/-- A receiver of a fan-out: a waiting occurrence, or a start Event of a deployment. -/
inductive Receiver where
  | occurrence (ref : OccurrenceRef)
  | start (deploymentId : Nat) (startEvent : String)

/-- An API Signal broadcast; `order`, when given, is the discovery order its receivers are reached in. -/
structure Broadcast where
  commandId : String
  address : SignalAddress
  variables : List (String × Value)
  order : Option (List Receiver)
  /-- The broadcaster's issuing user (`Input.issuer`), which every delivery and start of the broadcast carries. -/
  issuer : Option Issuer := none
  /-- The variables the broadcast marks transient, as `Publication.transients`. -/
  transients : List TransientMark := []
  tenant : Option TenantSelector := none

structure ConditionEvaluation where
  commandId : String
  definition : Option DefinitionSelector
  variables : List (String × Value)
  businessKey : Option String
  order : Option (List Receiver)
  /-- The evaluator's issuing user (`Input.issuer`), which every start of the evaluation carries. -/
  issuer : Option Issuer := none
  /-- The variables the evaluation marks transient, as `Publication.transients`. -/
  transients : List TransientMark := []
  tenant : Option TenantSelector := none

/-- A Timer-start occurrence, named by its due instant; the command's logical time is its firing time. -/
structure TimerStart where
  commandId : String
  deploymentId : Nat
  startEvent : String
  dueMs : Nat

/-- CIB's overriding priority of a deployment's job definition (`ManagementService.java:1102`, `:1132`, `:1150`):
`priority` the decimal text of a Java `long`, `none` clearing the override, and `cascade` setting the definition's
existing jobs' priority too. The population answers it `unsupported` (`job-priority-override`) until the kernel
evaluates priorities (CIB-LIM-0173); the command fixes the shape a program's `jobPriorityOverrides` is written from. -/
structure JobPriorityOverrideCommand where
  commandId : String
  deploymentId : Nat
  definition : JobDefinitionKey
  priority : Option String
  cascade : Bool

inductive Command where
  | publish (publication : Publication)
  | broadcast (broadcast : Broadcast)
  | evaluateConditions (evaluation : ConditionEvaluation)
  | timerStart (timerStart : TimerStart)
  | overrideJobPriority (command : JobPriorityOverrideCommand)

def Command.commandId : Command → String
  | .publish sent => sent.commandId
  | .broadcast sent => sent.commandId
  | .evaluateConditions sent => sent.commandId
  | .timerStart sent => sent.commandId
  | .overrideJobPriority sent => sent.commandId

/-- One receiver of a fan-out, each its own unit of commitment; `skipped` was gone before its turn. -/
inductive FanOutEntry where
  | delivered (target : OccurrenceRef)
  | started (instanceId : String) (deploymentId version : Nat) (startEvent : String)
  | skipped (target : OccurrenceRef)
  | failed (target : Receiver) (failure : RecordedFailure)

inductive Resolution where
  /-- Delivered to its sole receiver; `cascade` is the fan-out of the intents that step left, delivered after it. -/
  | committed (target : OccurrenceRef) (cascade : List FanOutEntry)
  /-- The sole candidate refused the delivery; nothing changed. -/
  | failed (target : OccurrenceRef) (failure : RecordedFailure)
  | fanOut (entries : List FanOutEntry)
  | noMatch
  | ambiguous
  | rejected (code : String)
  | unsupported (code : String)

/-- A command's result; `ordinal` numbers the commands in arrival order, from 1. -/
structure StepResult where
  commandId : String
  ordinal : Nat
  atMs : Nat
  resolution : Resolution

/-- A command the population answered, under the digest of its content
(docs/kernel/semantics/POPULATION-SEMANTICS-SPEC.md#message-key-correlation). -/
structure LedgerEntry where
  commandId : String
  digest : String
  result : StepResult

/-- A consumed Timer-start occurrence. -/
structure TimerOccurrence where
  deploymentId : Nat
  startEvent : String
  dueMs : Nat

inductive DeploymentOutcome where
  | deployed
  | refused (code : String)

structure DeploymentResult where
  deploymentId : Nat
  definitionRef : String
  versions : List (String × Nat)
  outcome : DeploymentOutcome

/-- What a withdrawal answers: the deployment withdrawn, or why it is refused. -/
inductive WithdrawalOutcome where
  | withdrawn
  | rejected (code : String)
  | unsupported (code : String)

structure WithdrawalResult where
  deploymentId : Nat
  atMs : Nat
  outcome : WithdrawalOutcome

structure Instance where
  deployment : Deployment
  state : State

/-- One population scenario stimulus, in scenario order: a deployment, an input for the instance `instanceId` (one the
input starts, or one a step or a command started before), or a command with its logical time and the digest of its
content, which the harness computes. -/
inductive Stimulus where
  | deploy (definitionRef : String) (ref : DeploymentRef) (program : Program) (atMs : Nat)
  /-- A deployment whose program the reader or the assembly refused with `code`. -/
  | deployRefused (definitionRef : String) (ref : DeploymentRef) (code : String) (atMs : Nat)
  | input (instanceId : String) (definitionRef : String) (commandId : String) (input : Input)
  | command (command : Command) (atMs : Nat) (digest : String)
  /-- The withdrawal of the registered deployment `deploymentId` at `atMs`, CIB's deletion of a deployment
  (`RepositoryService#deleteDeployment`): the registry then restores the previous deployment of each key it was current
  for, with its Message, Signal and Conditional starts, a restored Timer start counting from `atMs`, and numbers later
  versions by the highest remaining one (`AbstractDefinitionDeployer.java:322-328`). Refused until P2
  (`Population.apply`). -/
  | withdraw (deploymentId : Nat) (atMs : Nat)

structure Result where
  deployments : List DeploymentResult
  steps : List StepResult
  /-- Ordered by process instance identifier, whatever order they started in. -/
  instances : List Instance
  /-- The instance inputs that did not commit, with their failures. -/
  inputFailures : List (String × RecordedFailure)
  /-- The committed instance inputs whose intents reached a receiver, with the fan-out of those intents. -/
  inputCascades : List (String × List FanOutEntry)
  /-- Every withdrawal in scenario order. -/
  withdrawals : List WithdrawalResult := []

/-- `part` after its UTF-8 byte length, `<len>:<part>`, as `State.calledInstanceId` writes a part. -/
def lengthPrefixed (part : String) : String := toString part.utf8ByteSize ++ (":" ++ part)

/-- What started the instance a command starts at `startEvent` of a deployment, spelled out:
`start:<len>:<commandId>:<len>:<deploymentId>:<len>:<startEvent>`. -/
def startText (commandId : String) (deploymentId : Nat) (startEvent : String) : String :=
  "start:" ++ (lengthPrefixed commandId ++
    (":" ++ (lengthPrefixed (toString deploymentId) ++ (":" ++ lengthPrefixed startEvent))))

/-- What a throw adds to `startText`: its own occurrence `emitter` as one length-prefixed key
`<len>:<processInstanceId>:<len>:<publicElementId>:<activation>`, written as `State.calledInstanceId` writes an
occurrence, and `:multiInstanceBody` after it for a body's identity, as the wire spells the element's own counter by
absence. -/
def emitterText (emitter : OccurrenceRef) : String :=
  let role := (emitter.role.spelled?.map (":" ++ ·)).getD ""
  ":" ++ lengthPrefixed s!"{lengthPrefixed emitter.processInstanceId}:{lengthPrefixed emitter.element.value}:{emitter.activation}{role}"

/-- The identity of the instance a command starts at `startEvent` of a deployment
(docs/kernel/semantics/POPULATION-SEMANTICS-SPEC.md#message-key-correlation): `startText`, by its digest when it is long
(`derivedInstanceId`), so a command starts at most one instance per deployment and start Event and a retried command can
never start a second one. -/
def startedInstanceId (commandId : String) (deploymentId : Nat) (startEvent : String) : String :=
  derivedInstanceId (startText commandId deploymentId startEvent) deploymentId

/-- The identity of the instance a thrown Signal's intent starts at `startEvent` of a deployment, in the cascade the
command `commandId` began (docs/kernel/semantics/POPULATION-SEMANTICS-SPEC.md#signal-broadcasts): `startText`, then the
throw's own occurrence (`emitterText`), so two throws of one cascade never start the same instance; by its digest when it
is long (`derivedInstanceId`), so a chain of instances that start one another goes on without end. -/
def cascadeInstanceId (commandId : String) (deploymentId : Nat) (startEvent : String) (emitter : OccurrenceRef) :
    String :=
  derivedInstanceId (startText commandId deploymentId startEvent ++ emitterText emitter) deploymentId

end Kernel.Population
