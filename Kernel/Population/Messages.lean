module

public import Kernel.Population.Deploy
public import Kernel.State.Criteria
public import Kernel.Step

/-! # Population: Message publications

Routing a Message publication across the population with exact cardinality: to a waiting subscription, else to a root
Message start ([specification](../../docs/kernel/semantics/POPULATION-SEMANTICS-SPEC.md)).
-/

public section

namespace Kernel.Population

def occurrence (program : Program) (state : State) (item : OpenItem) : OccurrenceRef :=
  { processInstanceId := (state.instanceOf item.scope).text, element := program.publicId item.element
    activation := ((state.occurrence? item.id.occurrence).map (·.activation.number)).getD 0
    role := ((state.occurrence? item.id.occurrence).map (·.role)).getD .element }

/-- The code a refusal carries; a request is no refusal and carries none. -/
def refusalCode (failure : Failure) : Option String := failure.code?

/-- The first request a scan reached, before any refusal, so a publication that asks the host is left to `refusalOf`'s
harness failure whatever else it refuses; otherwise the refusal with the least code in the codes' string order, so the
code a publication reports never depends on the order its candidates are scanned in. Of two refusals with one code the
first is kept, which only a scan's refusal kinds could tell apart, and a scan refuses only as `unsupported`. -/
def leastRefusal (refusals : List Failure) : Option Failure :=
  match refusals.find? fun failure => (refusalCode failure).isNone with
  | some request => some request
  | none => refusals.foldl (init := none) fun least failure => match least with
    | some kept => match refusalCode failure, refusalCode kept with
      | some code, some keptCode => if code < keptCode then some failure else some kept
      | _, _ => some kept
    | none => some failure

/-- The open Message subscriptions of one instance of `program` a publication reaches, each with the channel its
delivery names: those on the publication's channel, or, for a name, those that resolved that name when they opened
(only under `MessageNames.addresses`, CIB-LIM-0022), that belong, when the publication carries a business key, to an
instance with that key, a called instance's own (CIB `processInstanceBusinessKey`), and that accept the criteria
(`Hooks.correlates`). A reached subscription whose acceptance is refused, a modeled key outside the key domain, refuses
the publication with the least such refusal (`leastRefusal`): the refusal is the command's, never read as no match.
Criteria `criteriaRefusal` refuses are the command's refusal too, which the caller decides before this scan. -/
def messageReceivers (hooks : Hooks) (program : Program) (state : State) (publication : Publication) :
    Except Failure (List (OccurrenceRef × MessageChannel)) :=
  -- A publication carries no answers: a population-level script needs the host's request loop over publications first
  -- (SCRIPT-SEMANTICS-SPEC "Host-evaluated values inside a transition", item 9), so a scan's request is unanswerable.
  let ctx := Step.issuerContext hooks program publication.issuer []
  let verdicts := (itemsInOrder ctx.positionLe state.openItems).filterMap fun item =>
    let view := item.kind.view
    let channel? := match publication.message with
      | .channel channel => some channel
      | .name name => if view.name == some name then view.channel else none
    let keyed := publication.businessKey.all fun key =>
      (state.slots.instances[state.instanceRoot item.scope]?.bind (·.businessKey)) == some key
    -- A wait the business key excludes is not reached, so its key is never evaluated.
    channel?.bind fun channel => if keyed then
      some (occurrence program state item, channel, hooks.correlates ctx item channel publication.criteria state)
      else none
  let refusals := verdicts.filterMap fun (_, _, verdict) => match verdict with
    | .error failure => some failure
    | .ok _ => none
  match leastRefusal refusals with
  | some failure => .error failure
  | none => .ok (verdicts.filterMap fun (target, channel, verdict) => match verdict with
    | .ok true => some (target, channel)
    | .ok false | .error _ => none)

/-- The root Message starts of `program` a publication of `message` reaches, in document order, each with its channel:
those on the channel, or, for a name, those whose literal name it is under the program's `MessageNames.addresses`
(CIB-LIM-0022). -/
def messageStartCandidates (program : Program) (message : MessageAddress) :
    List (ElementId × MessageChannel) :=
  (messageStarts program).filterMap fun ((header, trigger) : Header × MessageTrigger) =>
    let reached : Bool := match message with
      | .channel channel => trigger.channel == channel
      | .name name => program.options.messageNames == .addresses && (trigger.name.bind ValueSource.literal?) == some name
    if reached then some (header.id, trigger.channel) else none

/-- The root Message starts a publication reaches in `scope`, or, without one, in the current deployment of every key
(CIB-INT-0031), each with its deployment and channel: those on the publication's channel, or, for a name, those whose
literal name it is under the deployment's `MessageNames.addresses` (CIB-LIM-0022). -/
def startCandidates (registry : List Deployment) (scope : Option Deployment) (message : MessageAddress) :
    List (Deployment × ElementId × MessageChannel) :=
  let deployments : List Deployment := match scope with
    | some deployment => [deployment]
    | none => (registry.map (·.key)).eraseDups.filterMap (current registry)
  deployments.flatMap fun deployment =>
    (messageStartCandidates deployment.program message).map fun (startEvent, channel) =>
      (deployment, startEvent, channel)

/-- The deployment a selector names: the current deployment of a key, or one registered deployment; `some none` for
no selector, `none` for a selector naming no registered deployment. -/
def selected (registry : List Deployment) : Option DefinitionSelector → Option (Option Deployment)
  | none => some none
  | some (.processKey key) => (current registry key).map some
  | some (.deployment deploymentId) => (registry.find? (·.deploymentId == deploymentId)).map some

/-- Start an instance of `deployment` with `input`, which names its start Event `publicStart` by its public identifier and
carries the instance's derived identity: the started instance and its `started` entry; or, when the start step refuses
it, no instance and the `failed` entry. -/
def startInstance (hooks : Hooks) (deployment : Deployment) (publicStart : String) (input : StartInput) :
    Except String (Option Instance × FanOutEntry) := do
  let some version := deployment.version? deployment.key | throw "deployment-without-version"
  match Step.step hooks deployment.program none (.start input) with
  | .ok state => pure (some { deployment, state }, .started input.instanceId deployment.deploymentId version publicStart)
  | .error failure => pure (none, .failed (.start deployment.deploymentId publicStart) (← failure.recorded))

/-- Start `deployment`'s instance at `startEvent` for a publication at `atMs`: the start input names the start, so the
start step rechecks its channel, and carries the payload, variables and business key. -/
def startFor (hooks : Hooks) (instances : List Instance) (publication : Publication) (atMs : Nat)
    (deployment : Deployment) (startEvent : ElementId) (channel : MessageChannel) :
    Except String (List Instance × Resolution) := do
  let publicStart := (deployment.program.publicId startEvent).value
  let (started, entry) ← startInstance hooks deployment publicStart
    { instanceId := startedInstanceId publication.commandId deployment.deploymentId publicStart
      startEvent := some startEvent, variables := publication.variables
      trigger := .message channel publication.payload, businessKey := publication.businessKey, atMs := some atMs
      issuer := publication.issuer }
  pure (instances ++ started.toList, .fanOut [entry])

/-- A publication's form that CIB's correlation builder offers and no stage admits yet: correlating every receiver it
reaches (`correlateAll`), or variables set locally, on the triggered scope or for the transaction alone. Refused before anything else, since the
form decides what the rest of the publication means. -/
def publicationFormRefusal (publication : Publication) : Option Failure :=
  if !publication.transients.isEmpty then some (.rejected "transient-variables-not-admitted")
  else if publication.cardinality == .all then
    -- dynamic-only(mechanism PLAN:H3): a command, which no admission sees; correlating every receiver needs a reviewed contract
    some (.unsupported "publication-correlate-all")
  else if !publication.localVariables.isEmpty then
    -- dynamic-only(mechanism PLAN:H3): a command, which no admission sees; a publication's local variables are H3's
    some (.unsupported "publication-variables-local")
  else if !publication.triggeredScopeVariables.isEmpty then
    -- dynamic-only(mechanism PLAN:H3): a command, which no admission sees; a triggered scope's variables are H3's
    some (.unsupported "publication-variables-triggered-scope")
  else if publication.tenant.isSome then
    -- dynamic-only(extension CIB-LIM-0033): a command, which no admission sees; the population has one tenant
    some (.unsupported "command-tenant-selector")
  else none

/-- A publication's command-level refusal as its resolution: its criteria's (`criteriaRefusal`, `startCriteriaRefusal`)
or a reached subscription's (`messageReceivers`). Each only rejects or refuses as unsupported, so another failure is a
harness defect. -/
def refusalOf (failure : Failure) : Except String Resolution :=
  match failure.recorded with
  | .ok (.rejected code _) => pure (.rejected code)
  | .ok (.unsupported code) => pure (.unsupported code)
  | .ok (.rolledBack _) | .ok (.semanticFailure _ _) => throw "publication-refusal-not-command-level"
  | .error _ => throw "publication-request-unanswered"

/-- Route one publication at `atMs` (PC-MESSAGE-02, PC-MESSAGE-08): unless start-only, deliver to its sole receiver
among the instances of its selected deployment, or of every deployment without a selector; when there is none and it
is not executions-only, start its sole start candidate. The delivery or start takes the command's logical time, so the
step it causes evaluates `now` and arms Timers from it. Zero is `noMatch` and several are `ambiguous`, either leaving
every instance unchanged; candidate order never picks a winner. A form `publicationFormRefusal` refuses refuses the
command first. Criteria `criteriaRefusal` refuses under the reading
of any registered deployment refuse the command before any receiver or start is sought (`rejected criteria-duplicate`
or `criteria-start-only`, or `unsupported`, which CIB answers by rolling the correlation back), a selector naming no
registered deployment `rejected definition-not-deployed`, and a reached subscription whose modeled key lies outside the
key domain `unsupported` with the least code any instance's scan refuses with (`messageReceivers`, `leastRefusal`),
whatever the instances' order; the sole start candidate it falls through to starts only if
`startCriteriaRefusal` admits the criteria under that deployment's reading. A delivery also answers its receiver's root instance, whose committed step's intents
cascade next. -/
def publish (hooks : Hooks) (registry : List Deployment) (instances : List Instance) (atMs : Nat)
    (publication : Publication) : Except String (List Instance × Resolution × Option String) := do
  if let some failure := publicationFormRefusal publication then return (instances, ← refusalOf failure, none)
  let readings := registry.map (·.program.options.messageCorrelation)
  if let some failure := criteriaRefusal readings (publication.mode == .startOnly) publication.criteria then
    return (instances, ← refusalOf failure, none)
  let some scope := selected registry publication.definition | return (instances, .rejected "definition-not-deployed", none)
  let scans : List (Except Failure (List (Nat × OccurrenceRef × MessageChannel))) :=
    if publication.mode == .startOnly then [] else
    instances.zipIdx.map fun (member, index) =>
      if scope.any (·.deploymentId != member.deployment.deploymentId) then .ok []
      else (·.map (index, ·)) <$> messageReceivers hooks member.deployment.program member.state publication
  if let some failure := leastRefusal (scans.filterMap fun scan => match scan with
      | .error failure => some failure
      | .ok _ => none) then
    return (instances, ← refusalOf failure, none)
  let reached := (scans.filterMap fun scan => match scan with
    | .ok receivers => some receivers
    | .error _ => none).flatten
  match reached with
  | [(index, target, channel)] =>
    let delivery : Input := .deliver { occurrence := target, trigger := .message channel
                                       correlation := publication.criteria, payload := publication.payload
                                       variables := publication.variables
                                       localVariables := publication.localVariables
                                       triggeredScopeVariables := publication.triggeredScopeVariables
                                       atMs := some atMs, issuer := publication.issuer }
    match instances[index]? with
    | none => throw "candidate-without-instance"
    | some member =>
      match Step.step hooks member.deployment.program (some member.state) delivery with
      | .ok state => pure (instances.set index { member with state }, .committed target [], some state.instanceId)
      | .error failure => pure (instances, .failed target (← failure.recorded), none)
  | _ :: _ :: _ => pure (instances, .ambiguous, none)
  | [] =>
    if publication.mode == .executionsOnly then return (instances, .noMatch, none)
    match startCandidates registry scope publication.message with
    | [] => pure (instances, .noMatch, none)
    | [(deployment, startEvent, channel)] =>
      if let some failure := startCriteriaRefusal deployment.program.options.messageCorrelation publication.criteria then
        return (instances, ← refusalOf failure, none)
      let (instances, resolution) ← startFor hooks instances publication atMs deployment startEvent channel
      pure (instances, resolution, none)
    | _ :: _ :: _ => pure (instances, .ambiguous, none)

end Kernel.Population
