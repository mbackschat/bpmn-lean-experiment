module

public import Kernel.IL.Timer
public import Kernel.Population.Contract

/-! # Population: deployments

Deploy ordinals, versions per process key and the copies of other deployments' processes a deployment may
carry ([specification](../../docs/kernel/semantics/POPULATION-SEMANTICS-SPEC.md#deployments)).
-/

public section

namespace Kernel.Population

/-- Whether a carried process is the deploying document's own: unstamped, or stamped with `deploymentId` itself;
any other stamp is a copy `bpmn-source`'s assembly made from that deployment. -/
def ownProcess (deploymentId : Nat) (process : CalledProcess) : Bool :=
  process.definition.deployment.all (· == deploymentId)

/-- The process keys a deployment contains: its root and its own document's processes. -/
def ownKeys (deploymentId : Nat) (program : Program) : List String :=
  program.identity.processId :: ((program.processes.filter (ownProcess deploymentId)).map (·.definition.key))

/-- The version a registered deployment gave `key`. -/
def Deployment.version? (deployment : Deployment) (key : String) : Option Nat :=
  (deployment.versions.find? (·.1 == key)).map (·.2)

/-- The namespace a registered deployment declares `key` in: its root's, or its own process's. -/
def Deployment.namespace? (deployment : Deployment) (key : String) : Option (Option String) :=
  if deployment.key == key then some deployment.program.identity.«namespace»
  else ((deployment.program.processes.filter (ownProcess deployment.deploymentId)).find? (·.definition.key == key)).map
    (·.definition.«namespace»)

/-- The current deployment of `key`: the last registered deployment whose root it is; redeploying a key supersedes its
earlier versions' start subscriptions (`BpmnDeployer.java:232-292`). -/
def current (registry : List Deployment) (key : String) : Option Deployment :=
  (registry.filter (·.key == key)).getLast?

/-- The current deployment of every key, in deploy order. -/
def currentDeployments (registry : List Deployment) : List Deployment :=
  registry.filter fun deployment => (current registry deployment.key).any (·.deploymentId == deployment.deploymentId)

/-- The program without the carried processes `drop` refuses: each process, every element whose top-level ancestor it
lists, and every flow touching one of them. -/
def withoutCarried (program : Program) (drop : CalledProcess → Bool) : Program :=
  let removed := (program.elements.filter fun element => (program.processOf element.header).any drop).map (·.header.id)
  { program with
    processes := program.processes.filter (!drop ·)
    elements := program.elements.filter (!removed.contains ·.header.id)
    flows := program.flows.filter fun flow => !removed.contains flow.source && !removed.contains flow.target }

/-- Stamp a carried process with its version, or refuse its stamp. The deploying document's own process takes this
deployment and `versions`; a copy must name a registered deployment that contains its key in its namespace from its
source (`population.callee.stamp` otherwise), whose version it takes. -/
def stampCarried (registry : List Deployment) (deploymentId : Nat) (versions : List (String × Nat))
    (process : CalledProcess) : Except String CalledProcess :=
  let definition := process.definition
  if ownProcess deploymentId process then
    let version := (versions.find? (·.1 == definition.key)).map (·.2)
    .ok { process with definition := { definition with deployment := some deploymentId, version } }
  else
    let source := registry.find? fun deployment => definition.deployment == some deployment.deploymentId
    match source.bind fun deployment => (deployment.version? definition.key).map (deployment, ·) with
    | some (deployment, version) =>
      if deployment.namespace? definition.key == some definition.«namespace» &&
          definition.sourceSha256.all (· == deployment.program.identity.sourceSha256) then
        .ok { process with definition := { definition with version := some version } }
      else .error "population.callee.stamp"
    | none => .error "population.callee.stamp"

/-- A program's root Message starts with their triggers, in document order. -/
def messageStarts (program : Program) : List (Header × MessageTrigger) :=
  ((program.children none).filterMap Element.start?).filterMap fun (header, start) =>
    (start.subscription.bind (·.trigger.message?)).map (header, ·)

/-- The literal names of a program's root Message starts. -/
def messageStartNames (program : Program) : List String :=
  (messageStarts program).filterMap fun (_, trigger) => trigger.name.bind ValueSource.literal?

/-- A program's root Timer starts whose schedule resolves to what a host arms, in document order. -/
def timerStarts (program : Program) : List (Header × Timer.Resolved) :=
  ((program.children none).filterMap Element.start?).filterMap fun (header, start) =>
    (start.subscription.bind (·.trigger.timer?)).bind fun trigger =>
      (Timer.resolve trigger.schedule).toOption.map (header, ·)

/-- What registering a deployment and firing its Timer starts read of it, as plain data a host keeps without the
program: its deploy ordinal, root key and own keys with their versions, its deploy time, whether Message names address
its starts (CIB-LIM-0022), its Message correlation reading, which a publication's criteria must pass
(`criteriaRefusal`), its root Message start names and its root Timer starts by public identifier. -/
structure DeploymentSummary where
  deploymentId : Nat
  key : String
  keys : List String
  versions : List (String × Nat) := []
  deployedAtMs : Nat := 0
  namesAddress : Bool
  messageCorrelation : MessageCorrelation
  messageStartNames : List String
  timerStarts : List (String × Timer.Resolved)

/-- The summary of `program`, not yet registered: its ordinal is the deployment its identity names, 0 for none, and it
has no versions and the deploy time 0 until it is registered. -/
def deploymentSummary (program : Program) : DeploymentSummary :=
  let deploymentId := program.identity.deployment.getD 0
  { deploymentId, key := program.identity.processId, keys := ownKeys deploymentId program
    namesAddress := program.options.messageNames == .addresses, messageCorrelation := program.options.messageCorrelation
    messageStartNames := messageStartNames program
    timerStarts := (timerStarts program).map fun (header, resolved) => ((program.publicId header.id).value, resolved) }

/-- A registered deployment's summary. -/
def Deployment.summary (deployment : Deployment) : DeploymentSummary :=
  { deploymentSummary deployment.program with
    deploymentId := deployment.deploymentId, versions := deployment.versions, deployedAtMs := deployment.deployedAtMs }

/-- What the compact registry keeps of a current deployment: its ordinal, its root key and its root Message start
names, which registering another deployment and checking a Timer start read; the rest of its summary stays with the host's
copy of the deployment. -/
structure CurrentEntry where
  deploymentId : Nat
  key : String
  messageStartNames : List String

/-- A summary's current entry. -/
def DeploymentSummary.entry (summary : DeploymentSummary) : CurrentEntry :=
  { deploymentId := summary.deploymentId, key := summary.key, messageStartNames := summary.messageStartNames }

/-- The compact registry (HD2): what a host keeps of its registered deployments in place of their summaries, which grow
with every redeploy and with every key. Registering a deployment reads each key's count and the current deployments'
Message start names, a Timer start reads its key's current deployment, and a publication's criteria read every reading
registered; `Kernel.Laws.Population.Deploy` proves each equal to its reading of the summaries in registration order. -/
structure CompactRegistry where
  /-- Each key with the number of registered deployments containing it, in the order the keys were first registered. -/
  counts : List (String × Nat) := []
  /-- The current deployment of each root key, its last registered one, in registration order. -/
  current : List CurrentEntry := []
  /-- The Message correlation reading of every registered deployment, each once, in the order first registered. -/
  readings : List MessageCorrelation := []

namespace CompactRegistry

/-- The number of registered deployments containing `key`. -/
def count (registry : CompactRegistry) (key : String) : Nat :=
  ((registry.counts.find? (·.1 == key)).map (·.2)).getD 0

/-- The current deployment of `key`: its last registered deployment; redeploying a key supersedes its earlier versions'
start subscriptions (`BpmnDeployer.java:232-292`). -/
def current? (registry : CompactRegistry) (key : String) : Option CurrentEntry :=
  registry.current.find? (·.key == key)

/-- `counts` with one more deployment containing each of `keys`: a held key counts once more, however often `keys`
lists it, and a new key starts at one. -/
def bump (counts : List (String × Nat)) (keys : List String) : List (String × Nat) :=
  counts.map (fun (held, count) => (held, if keys.contains held then count + 1 else count)) ++
    (keys.eraseDups.filter fun key => !counts.any (·.1 == key)).map (·, 1)

/-- The registry once `summary` is registered after every deployment it holds. -/
def withSummary (registry : CompactRegistry) (summary : DeploymentSummary) : CompactRegistry :=
  { counts := bump registry.counts (summary.versions.map (·.1))
    current := registry.current.filter (·.key != summary.key) ++ [summary.entry]
    readings := if registry.readings.contains summary.messageCorrelation then registry.readings
      else registry.readings ++ [summary.messageCorrelation] }

/-- The registry of `summaries`, registered in order. -/
def of (summaries : List DeploymentSummary) : CompactRegistry :=
  summaries.foldl withSummary {}

/-- The part of `registry` a host reads to register a deployment of `keys` subscribing the Message start `names`, or to
check a Timer start of a key in `keys`: the counts of `keys`, the current entries of `keys` and of every key whose
current entry subscribes one of `names`, and every reading. A host that keeps its keys apart reads only this part;
every registry reading the ingress makes answers alike over it (`Kernel.Laws.Population.Deploy.registerSummary_agrees`,
`Kernel.Laws.Population.timerStartCheck_agrees`). -/
def project (registry : CompactRegistry) (keys names : List String) : CompactRegistry :=
  { counts := registry.counts.filter fun (key, _) => keys.contains key
    current := registry.current.filter fun entry => keys.contains entry.key || entry.messageStartNames.any names.contains
    readings := registry.readings }

end CompactRegistry

/-- The version each key of `candidate` takes: 1 + the number of registered deployments containing that key. -/
def summaryVersions (registry : CompactRegistry) (candidate : DeploymentSummary) : List (String × Nat) :=
  candidate.keys.map fun key => (key, 1 + registry.count key)

/-- Under `MessageNames.addresses` a root Message start name is unique across the current deployments of other keys:
CIB refuses deploying one another key's current deployment already subscribes (`BpmnDeployer.java:328-363`,
CIB-LIM-0028). -/
def summaryClash (registry : CompactRegistry) (candidate : DeploymentSummary) : Option String :=
  let taken := (registry.current.filter (·.key != candidate.key)).flatMap (·.messageStartNames)
  if candidate.namesAddress && candidate.messageStartNames.any taken.contains then some "deployment.messageStartName"
  else none

/-- Register `candidate` as `deploymentId` in `registry`: its versions, or the refusal of a Message start name another
key's current deployment subscribes. -/
def registerSummary (registry : CompactRegistry) (deploymentId : Nat) (candidate : DeploymentSummary) :
    Except String (Nat × List (String × Nat)) :=
  match summaryClash registry candidate with
  | some code => .error code
  | none => .ok (deploymentId, summaryVersions registry candidate)

/-- Deploy `program` as `deploymentId` at `atMs` (docs/kernel/semantics/POPULATION-SEMANTICS-SPEC.md#deployments,
PC-SCOPE-03). Each key it contains takes 1 + the number of registered deployments containing that key, so a refused
deployment numbers nothing, as CIB registers none. A copy of another deployment's process stays only if that deployment
is registered and no later than this one: a copy of a later or a refused deployment is removed, so no Call binds a
callee deployed after its caller or never deployed. The rest are stamped (`stampCarried`), and so is every DMN file, which
is always this deployment's own (CIB-LIM-0036), so that a decision bound by deployment is found; then admission runs, then
the Message start names are checked. -/
def deploy (admission : Program → Option String) (registry : List Deployment) (refused : List Nat) (deploymentId : Nat)
    (definitionRef : String) (ref : DeploymentRef) (program : Program) (atMs : Nat) :
    DeploymentResult × Option Deployment :=
  let refusal (code : String) : DeploymentResult × Option Deployment :=
    ({ deploymentId, definitionRef, versions := [], outcome := .refused code }, none)
  let summaries := CompactRegistry.of (registry.map (·.summary))
  let candidate := deploymentSummary { program with identity := { program.identity with deployment := some deploymentId } }
  let versions := summaryVersions summaries candidate
  let unreachable (process : CalledProcess) : Bool :=
    process.definition.deployment.any fun source => source > deploymentId || refused.contains source
  let carried := withoutCarried program unreachable
  match carried.processes.mapM (stampCarried registry deploymentId versions) with
  | .error code => refusal code
  | .ok processes =>
    let decisionResources := carried.decisionResources.map fun entry => { entry with deployment := some deploymentId }
    let stamped := { carried with
      processes, decisionResources, identity := { carried.identity with deployment := some deploymentId } }
    match admission stamped <|> summaryClash summaries candidate with
    | some code => refusal code
    | none =>
      ({ deploymentId, definitionRef, versions, outcome := .deployed },
        some { deploymentId, definitionRef, ref, key := program.identity.processId, versions, deployedAtMs := atMs,
               program := stamped })

end Kernel.Population
