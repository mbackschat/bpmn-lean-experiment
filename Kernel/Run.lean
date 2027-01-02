module

public import Kernel.Step
public import Kernel.Publish
public import Kernel.Host
public import Kernel.Population
public import Kernel.Registry
public import Kernel.AdmissionRegistry
public import Kernel.IL.Codec
public import Kernel.IL.Codec.Stimulus
public import Kernel.Run.Population
public import Kernel.Run.Fixture

/-! # Kernel scenario runner

`kernelRun <program.json> <scenario.json>` prints the [canonical result](../contracts/schemas/canonical-result.schema.json).
Trace rules: a committed input, or a rejected one that is not last, adds its command and state observation and the run
continues; any other outcome adds them and ends the run with that outcome. A program the admission registry refuses
yields only an unsupported deployment carrying the refusal code. A command observation of an input that did not commit
carries the failure's code.

A state observation's open waits are `Kernel.Host.hostView`'s, in the schema's canonical order: process instance,
element, activation, then detail kind, so the order an implementation opens them in is never published.

`kernelRun --host-view <program.json> <scenario.json>` prints `{result, hostRequirements, definitionCapabilities,
hostViews}`, one host view per committed input, with the input's variable writes and opened items beside it (`runViewJson`),
which the host does not read.

`kernelRun --population <digests.json> <program.json>... <population-scenario.json>` prints the
[engine-population result](../contracts/schemas/engine-population-result.schema.json) for a
[population scenario](../contracts/schemas/engine-population-scenario.schema.json), one deployment source per
deployment in deploy order (`Kernel.Run.Population`) and one digest of its content per step, which the
harness computes: a digest of a scenario's content needs its canonical JSON, which the kernel does not hold. The one
digest the kernel computes itself is that of a long started instance's name (`Kernel.Population.InstanceNames`). Its
entry lives here because this is the one module that may import both registries; `Kernel.Run.Population` reads the
scenario and renders the result. A source the reader or admission
refuses is a refused deployment, a result; a malformed population scenario is a harness error with a stable code.

`kernelRun --decode <program.json>...` prints, per program in argument order, `{fixture, refusal}`: `null` when the strict
codec decodes it, else the codec's refusal. It runs nothing, so guard 21 holds every row fixture to the Lean codec in one
process; an unreadable file is a harness error.

`kernelRun --fixture <fixture.json>...` prints, per kernel fixture in argument order, `{fixture, answer}`: the answer of
one host-facing function no scenario run reaches (`fixtureAnswer`), applied to the fixture's admitted programs and input.
A fixture never carries its expected answer; the comparing test reads that from a separate file. A malformed fixture is
a harness error with a stable `fixture-` code.

`kernelRun --batch <cases.json>` prints, per case of the array in order, `{answer}` or `{error}`: the answer of the mode
its `entry` names over inline documents (`batchAnswer`), so the TypeScript kernel's unit cases replay against this kernel
in one process. Besides the modes above it answers `ungated` (`ungatedRun`), `evaluate` (`evaluationAnswer`) and
`stimulus` (the stimulus codec's refusal).

`kernelRun --key-order` prints, per scope-led key order, whether a map keyed by it lists its keys in the opposite of the
order as written (`keyOrderProbe`): only the opposite-key-order test build answers `true`.
-/

public section

namespace Kernel.Run

open Lean (Json toJson)

def inputTagName : InputTag → String
  | .start => "start"
  | .command => "command"
  | .deliver => "deliver"
  | .timerFire => "timerFire"
  | .effectResult => "effectResult"
  | .cancelInstance => "cancelInstance"

def definitionRefJson (ref : DefinitionRef) : Json :=
  Json.mkObj [("key", Json.str ref.key), ("version", nullable ref.version toJson),
    ("versionTag", nullable ref.versionTag Json.str), ("deployment", nullable ref.deployment toJson),
    ("tenant", nullable ref.tenant Json.str), ("sourceSha256", nullable ref.sourceSha256 Json.str)]

def effectFields (effect : EffectDetail) : List (String × Json) :=
  [("protocol", Json.str effect.protocol), ("operation", Json.str effect.operation),
    ("arguments", Codec.bindingsToJson effect.arguments), ("failures", toJson effect.failures),
    ("send", nullable effect.send fun send => Json.mkObj [("recipient", nullable send.recipient Json.str),
      ("correlation", Codec.bindingsToJson send.correlation)])]

/-- A job publishes its side of its element (`JobPhaseView.side`), an `asyncAfter` job its flow (`JobPhaseView.flow`),
and its due time, as CIB's job definition, handler configuration and due date expose them; its retries and failures are
not observed (AD8). A `before` job publishes no flow: CIB stores the arrival transition only on the `asyncBefore` job
of an element also marked `asyncAfter` (`MessageJobDeclaration.java:74-81` keys on `isAsyncAfter`), which the CIB runner
does not read. A `finish` job publishes none either: CIB's `activity-end` job stores no transition, as its completion
cleared it (`PvmAtomicOperationActivityInstanceEnd.java:60`). -/
def jobFields (job : JobDetail) : List (String × Json) :=
  [("phase", Json.str job.phase.view.side), ("flow", nullable job.phase.view.flow fun flow => Json.str flow.value),
    ("dueMs", toJson job.dueMs)]

/-- A Timer wait's due time and, for a cycle, its recurrence. -/
def timerFields (deadlineMs : Nat) (recurrence : Option TimerRecurrence) : List (String × Json) :=
  [("deadlineMs", toJson deadlineMs),
    ("recurrence", nullable recurrence fun recurrence => Json.mkObj [
      ("periodMs", nullable (Timer.periodMs? recurrence) toJson), ("cron", nullable (Timer.cron? recurrence) Json.str),
      ("remaining", nullable recurrence.remaining toJson)])]

/-- What an incident item's failure belongs to, published under its own member: `effect`. -/
def subjectFields : IncidentSubject → List (String × Json)
  | .effect effect => [("effect", Json.mkObj (effectFields effect))]

/-- An open incident's record (`WaitView.openIncident?`), built alike for an incident item and for a job or a Timer
whose incident is open, which publishes its job under `job` and its Timer under `timer`: what failed, the generation,
whether it publishes `cancelIncidentProcess` and, when its host reported one, the failure's message as `cause`. A job's
or a Timer's incident has none: its failure is the model's own, whose Java exception text the kernel does not model. -/
def incidentFields (view : WaitView) (generation : Nat) (cancellable : Bool) : List (String × Json) :=
  ((view.incident.map (subjectFields ·.subject)) <|> (view.job.map fun job => [("job", Json.mkObj (jobFields job))]) <|>
    (view.timer.map fun timer => [("timer", Json.mkObj (timerFields timer.deadlineMs timer.recurrence))])).getD [] ++
    [("generation", toJson generation), ("cancellable", toJson cancellable)] ++
    ((view.incident.bind (·.cause)).map fun cause => ("cause", Json.str cause)).toList

def userTaskFields (task : UserTaskDetail) : List (String × Json) :=
  [("name", nullable task.name Json.str)] ++ (task.description.map fun text => ("description", Json.str text)).toList ++
  [("assignee", nullable task.assignee Json.str),
    ("candidateUsers", toJson task.candidateUsers), ("candidateGroups", toJson task.candidateGroups),
    ("formKey", nullable task.formKey Json.str),
    ("formFields", Json.arr (task.formFields.map fun (key, type) =>
      Json.mkObj [("key", Json.str key), ("type", Json.str type)]).toArray),
    ("dueDate", nullable task.dueDate Json.str), ("followUpDate", nullable task.followUpDate Json.str),
    -- A Java `int` may be negative, which a wire number is only as an Integer value (`contracts/README.md`, exact
    -- scalar boundary).
    ("priority", nullable task.priority fun priority => Json.str (toString priority)),
    ("inputs", Codec.bindingsToJson task.inputs)] ++
  -- Published only when an update set them, so a task no host changed keeps its published shape.
  (task.owner.map fun owner => ("owner", Json.str owner)).toList ++
  (task.delegation.map fun delegation => ("delegationState", Json.str (match delegation with
    | .pending => "pending"
    | .resolved => "resolved"))).toList ++
  (if task.locals.isEmpty then [] else [("locals", Codec.bindingsToJson task.locals)])

/-- A wait's detail kind and fields, read from the one view field its kind sets (`OpenKind.view`). -/
def detail (view : WaitView) : Option (String × List (String × Json)) :=
  (view.userTask.map fun task => ("userTask", userTaskFields task)) <|>
  (view.openIncident?.map fun (generation, cancellable) => ("incident", incidentFields view generation cancellable)) <|>
  (view.job.map fun job => ("job", jobFields job)) <|>
  (view.effect.map fun effect => ("effect", effectFields effect)) <|>
  (view.signal.map fun signal => ("signal", Codec.signalAddressToJson signal.address ++ [("payload", toJson signal.payload)])) <|>
  (view.conditional.map fun condition => ("conditional", [("variableName", nullable condition.variableName Json.str),
    ("variableEvents", toJson condition.variableEvents), ("lastValue", nullable condition.lastValue toJson)])) <|>
  (view.deadlineMs.map fun deadline => ("timer", timerFields deadline view.recurrence)) <|>
  -- The resolved name is `messageName`, not `name`: the observation policy classifies a path for every kind writing it.
  (view.channel.map fun channel => ("message", [("channel", Codec.channelToJson channel),
    ("payload", toJson view.payload), ("criteria", toJson view.criteria)] ++
    (view.name.map fun name => ("messageName", Json.str name)).toList))

/-- One rendered open wait with the key of the canonical order. -/
structure PublishedWait where
  id : OccurrenceRef
  kind : String
  json : Json

/-- A wait's detail kind and its rendered detail. -/
def detailJson (view : WaitView) : String × Json :=
  -- Every view sets exactly one detail field, so the empty fallback never renders.
  let (kind, fields) := (detail view).getD ("", [])
  (kind, Json.mkObj (("kind", Json.str kind) :: fields))

def renderWait (wait : Host.OpenWait) : PublishedWait :=
  let (kind, shown) := detailJson wait.view
  { id := wait.id, kind
    json := Json.mkObj [("id", referenceJson wait.id), ("definition", nullable wait.definition definitionRefJson),
      ("input", nullable wait.view.closing.inputTag fun tag => Json.str (inputTagName tag)),
      ("detail", shown)] }

/-- The schema's canonical order: process instance, element (both in `String` order), activation, role (the element's
own counter, which the wire spells by absence, first), detail kind. -/
def PublishedWait.canonicalLe (left right : PublishedWait) : Bool :=
  let (l, r) := (left.id, right.id)
  decide (l.processInstanceId < r.processInstanceId) || (l.processInstanceId == r.processInstanceId &&
    (decide (l.element.value < r.element.value) || (l.element.value == r.element.value &&
      (l.activation < r.activation || (l.activation == r.activation &&
        (l.role.roleRank < r.role.roleRank || (l.role.roleRank == r.role.roleRank && decide (left.kind ≤ right.kind))))))))

/-- A Signal an input threw to the population: kernel-only, since an observer sees an intent only through its
receivers (PC-SIGNAL-01). -/
def broadcastJson (intent : BroadcastIntent) : Json :=
  Json.mkObj (Codec.signalAddressToJson intent.address ++ [("variables", Codec.bindingsToJson intent.variables)] ++
    (intent.businessKey.map fun key => ("businessKey", Json.str key)).toList ++ [("origin", referenceJson intent.origin.toRef)])

/-- `broadcasts` when the input threw a Signal to the population, else nothing. -/
def broadcastsJson (intents : List BroadcastIntent) : List (String × Json) :=
  if intents.isEmpty then [] else [("broadcasts", Json.arr (intents.map broadcastJson).toArray)]

def failureJson (failure : InstanceFailure) : Json :=
  Json.mkObj [("code", Json.str failure.code), ("message", nullable failure.message Json.str),
    ("occurrence", referenceJson failure.occurrence.toRef),
    ("related", Json.arr (failure.related.map fun (role, name) =>
      Json.mkObj [("name", Json.str role), ("occurrence", referenceJson name.toRef)]).toArray)]

def scopeJson (scope : Publish.PublishedScope) : Json :=
  let place : List (String × Json) := match scope.element with
    | some element => [("elementId", Json.str element.value), ("activation", toJson scope.activation)]
    | none => []
  Json.mkObj [("scope", Json.mkObj ([("processInstanceId", Json.str scope.processInstanceId),
      ("role", Json.str (Publish.scopeRoleName scope.role))] ++ place)),
    ("variables", Codec.bindingsToJson scope.variables)]

/-- The state observation; `failure` appears only in a failed state, `broadcasts` only after an input that threw a
Signal to the population. A state whose scopes cannot be published (`Publish.publishedScopes`) has none: its invariant
failure is the answer. `view` is `Host.hostView program state`, which a host-view run keeps (`observedStep`). -/
def observationOf (program : Program) (state : State) (view : Host.View) : Except Failure Json := do
  let scopes ← Publish.publishedScopes program state
  let waits := (view.openWaits.map renderWait).mergeSort PublishedWait.canonicalLe
  let fields : List (String × Json) := [("kind", "state"), ("instanceId", Json.str state.instanceId),
    ("status", Json.str view.status.statusName), ("logicalTimeMs", toJson state.logicalTimeMs),
    ("variables", Codec.bindingsToJson (Publish.variables state)),
    ("scopes", Json.arr (scopes.map scopeJson).toArray),
    ("openWaits", Json.arr (waits.map (·.json)).toArray)]
  .ok (Json.mkObj (fields ++
    (view.failure.map fun failure => ("failure", failureJson failure)).toList ++ broadcastsJson view.broadcasts))

def observationJson (program : Program) (state : State) : Except Failure Json :=
  observationOf program state (Host.hostView program state)

/-- What the open User Task `task` shows under each of `names` (`Host.taskValues`), `null` where no such task is open. -/
def taskValuesJson (program : Program) (state : State) (task : OccurrenceRef) (names : List String) : Json :=
  nullable (Host.taskValues program state task names) Codec.bindingsToJson

/-- `code` appears only on an input that did not commit. -/
def commandJson (commandId outcome : String) (code : Option String) : Json :=
  let fields : List (String × Json) := [("kind", "command"), ("commandId", Json.str commandId),
    ("outcome", Json.str outcome)]
  Json.mkObj (fields ++
    code.toList.map fun code => ("code", Json.str code))

/-- The step of a single-instance run: a stimulus stating a Timer firing (`Codec.firingStimulusFromJson`) is refused
before the step unless it is on time in the degenerate population (`Population.onTimeRefusal`). A host that serves one
instance per chain steps every input through it with the firing its stimulus stated, so its verdicts are the
runner's. The codec reads the firing from the stimulus, so nothing outside `Kernel.Step` matches the input. -/
def runStep (program : Program) (state : Option State) (input : Input) (firing : Option Codec.TimerFiring) :
    Except Failure State :=
  match firing.bind fun firing => Population.onTimeRefusal program firing.startEvent firing.dueMs with
  | some code => .error (.rejected code)
  | none => Step.step Registry.hooks program state input

/-- `Population.messageReceivers` under the registered hooks: a host scans an instance for a publication's receivers
through the run layer, which alone supplies the hooks record. -/
def runMessageReceivers (program : Program) (state : State) (publication : Population.Publication) :
    Except Failure (List (OccurrenceRef × MessageChannel)) :=
  Population.messageReceivers Registry.hooks program state publication

/-- `Population.reachOccurrence` under the registered hooks: a host reaches one broadcast receiver through the run
layer. -/
def runReachOccurrence (program : Program) (state : State) (address : SignalAddress) (variables : List (String × Value))
    (issuer : Option Issuer) (target : OccurrenceRef) (atMs : Nat) : Population.OccurrenceReach :=
  Population.reachOccurrence Registry.hooks program state address variables issuer target atMs

/-- `Population.signalStartReceivers` under the registered hooks: the root Signal starts a broadcast fires, for a host's
fan-out. -/
def runSignalStartReceivers (deploymentId : Nat) (program : Program) (address : SignalAddress)
    (variables : List (String × Value)) : List Population.Receiver :=
  Population.signalStartReceivers Registry.hooks deploymentId program address variables

/-- `Population.conditionalStartVerdict` under the registered hooks: a host decides a Conditional root start before
starting the instance with the same input. -/
def runConditionalStartVerdict (program : Program) (input : StartInput) : Except Failure Bool :=
  Population.conditionalStartVerdict Registry.hooks program input

/-- A scenario stimulus: its command identifier, its input and the Timer firing it states. -/
abbrev RunStimulus := String × Input × Option Codec.TimerFiring

/-- A committed input as a run shows it: what a host reads (`Host.View`), and the input's variable writes, opened
items and decisions, which it does not (`Host.publishedWrites`, `Host.publishedOpened`, `Host.publishedDecisions`). -/
structure RunView where
  view : Host.View
  writes : List WriteFact
  opened : List (OccurrenceKey × WaitView)
  decisions : List DecisionFact

/-- `runStep`, then the committed state's observation and host view, whose failure (`observationOf`) fails the input as
the step's would. -/
def observedStep (program : Program) (state : Option State) (input : Input) (firing : Option Codec.TimerFiring) :
    Except Failure (State × Json × RunView) := do
  let next ← runStep program state input firing
  let view := Host.hostView program next
  .ok (next, ← observationOf program next view,
    { view, writes := Host.publishedWrites program next, opened := Host.publishedOpened program next
      decisions := Host.publishedDecisions program next })

/-- The trace after deployment, the scenario outcome and every committed input's host view; `shown` is the observation
of the state reached so far, which a rejected input repeats. One pass yields the trace and the views, so a host-view
run steps each input once (2026-12-07: stepping twice took `automatic-loop-tail-at-closure-bound` from 2.3 s to 4.4 s
user). A request no host answered is a harness failure, never a recorded outcome (`Failure.recorded`). -/
def execute (program : Program) :
    Option State → List Json → List RunStimulus → Except String (List Json × String × List RunView)
  | _, _, [] => pure ([], "committed", [])
  | state, shown, (commandId, input, firing) :: rest =>
    match observedStep program state input firing with
    | .ok (next, observed, view) => do
      let (trace, outcome, views) ← execute program (some next) [observed] rest
      pure (commandJson commandId "committed" none :: observed :: trace, outcome, view :: views)
    | .error failure => do
      let recorded ← failure.recorded
      let name := Codec.failureName recorded
      let observed := commandJson commandId name (some (Codec.failureCode recorded)) :: shown
      match recorded, rest with
      | .rejected _ _, _ :: _ =>
        let (trace, outcome, views) ← execute program state shown rest
        pure (observed ++ trace, outcome, views)
      | _, _ => pure (observed, name, [])

/-- `code` appears only on a refused deployment. -/
def deploymentJson (outcome : String) (code : Option String) : Json :=
  let fields : List (String × Json) := [("kind", "deployment"), ("outcome", Json.str outcome)]
  Json.mkObj (fields ++ code.toList.map fun code => ("code", Json.str code))

/-- The result and every committed input's host view, none when admission refuses the program. -/
def resultAndViews (program : Program) (stimuli : List RunStimulus) : Except String (Json × List RunView) :=
  let semantic (outcome : String) := Json.mkObj [("kind", "semantic"), ("outcome", Json.str outcome)]
  match AdmissionRegistry.admit program with
  | some code =>
    pure (Json.mkObj [("outcome", semantic "unsupported"), ("trace", Json.arr #[deploymentJson "unsupported" (some code)])],
      [])
  | none => do
    let (trace, outcome, views) ← execute program none [] stimuli
    pure (Json.mkObj [("outcome", semantic outcome), ("trace", Json.arr (deploymentJson "committed" none :: trace).toArray)],
      views)

def result (program : Program) (stimuli : List RunStimulus) : Except String Json :=
  (·.1) <$> resultAndViews program stimuli

/-- A scenario's stimuli, decoded by the stimulus codec with the Timer firing each states. -/
def stimuliFromJson (json : Json) : Except String (List RunStimulus) := do
  (← json.getObjValAs? (Array Json) "stimuli").toList.mapM Codec.firingStimulusFromJson

def run (programPath scenarioPath : String) : IO Json := do
  let program ← orFail programPath (Codec.programFromJson (← readJson programPath))
  if let some code := AdmissionRegistry.admit program then IO.eprintln s!"admission refused: {code}"
  let stimuli ← orFail scenarioPath (stimuliFromJson (← readJson scenarioPath))
  orFail scenarioPath (result program stimuli)

/-! ## Host-view mode -/

def roleName (role : ActivationRole) : String := role.spelled?.getD "element"

def keyJson (key : OccurrenceKey) : Json :=
  Json.mkObj [("processInstanceId", Json.str key.processInstanceId.text), ("elementId", Json.str key.element.value),
    ("activation", toJson key.activation.number), ("role", Json.str (roleName key.role))]

def terminalName : Terminal → String
  | .completed => "completed"
  | .cancelled => "cancelled"

/-- A transition's cause and occurrence facts, public fields only (PD2): the kernel's scope-occurrence ordinals
(`Transition.owner`, an idle cause's scope) are internal identities and never published; a started fact's parent is
published as the parent occurrence's public key. -/
def causeJson : Cause → Json
  | .input tag => Json.mkObj [("kind", "input"), ("input", Json.str (inputTagName tag))]
  | .signal name => Json.mkObj [("kind", "signal"), ("signal", Json.str name)]
  | .arrive flow => Json.mkObj [("kind", "arrive"), ("flow", Json.str flow.value)]
  | .idle _ => Json.mkObj [("kind", "idle")]

/-- A variable scope by its published identities. -/
def scopeNameJson : ScopeName → Json
  | .instance name => Json.mkObj [("kind", "instance"), ("processInstanceId", Json.str name.text)]
  | .occurrence owner => Json.mkObj [("kind", "occurrence"), ("occurrence", keyJson owner)]
  | .item body index => Json.mkObj [("kind", "item"), ("body", keyJson body), ("index", toJson index)]
  | .context subject => Json.mkObj [("kind", "context"), ("subject", keyJson subject)]

/-- A write's writer; a take names its flow alone, since the scope occurrence it carries is no published identity. -/
def writeSourceJson : WriteSource → Json
  | .occurrence writer => Json.mkObj [("kind", "occurrence"), ("occurrence", keyJson writer)]
  | .take flow _ => Json.mkObj [("kind", "take"), ("flow", Json.str flow.value)]
  | .instance name => Json.mkObj [("kind", "instance"), ("processInstanceId", Json.str name.text)]
  | .command => Json.mkObj [("kind", "command")]

/-- `value` is absent for a removal. -/
def writeJson (fact : WriteFact) : Json :=
  Json.mkObj ([("scope", scopeNameJson fact.scope), ("name", Json.str fact.name), ("kind", Json.str fact.kind.name)] ++
    (fact.value.map fun value => ("value", toJson value)).toList ++ [("source", writeSourceJson fact.source)])

/-- `ready` is absent when empty, so a run that holds nothing publishes what it published before PD2. -/
def transitionJson (transition : Transition) : Json :=
  Json.mkObj ([("cause", causeJson transition.cause),
    ("element", match transition.element with | some element => Json.str element.value | none => Json.null),
    ("started", Json.arr (transition.started.map fun fact =>
      Json.mkObj [("occurrence", keyJson fact.occurrence),
        ("parent", nullable fact.parent keyJson),
        ("sourceType", Json.str fact.sourceType)]).toArray),
    ("ended", Json.arr (transition.ended.map fun (key, terminal) =>
      Json.mkObj [("occurrence", keyJson key), ("terminal", Json.str (terminalName terminal))]).toArray)] ++
    (if transition.ready.isEmpty then [] else [("ready", Json.arr (transition.ready.map keyJson).toArray)]) ++
    (if transition.activated.isEmpty then [] else [("activated", Json.arr (transition.activated.map keyJson).toArray)]) ++
    (if transition.instances.isEmpty then [] else [("instances", Json.arr (transition.instances.map fun fact =>
      Json.mkObj [("processInstanceId", Json.str fact.processInstanceId.text), ("definition", nullable fact.definition toJson),
        ("businessKey", nullable fact.businessKey Json.str), ("caller", nullable fact.caller keyJson)]).toArray)]) ++
    (if transition.dropped.isEmpty then [] else [("dropped", Json.arr (transition.dropped.map fun fact =>
      Json.mkObj [("occurrence", keyJson fact.occurrence), ("interruptedBy", keyJson fact.interruptedBy)]).toArray)]))

/-- How a wait ends, as a host reads it: by a variable write, by a caller's input, or by work of the host's own, with the
input that work brings, when it is due and which attempt it is. A `timerFire` input must name that due time. -/
def closingJson (closing : Closing) : Json :=
  let ends (who : String) (fields : List (String × Json)) : Json :=
    Json.mkObj ([("by", Json.str who)] ++ (closing.inputTag.map fun tag => ("input", Json.str (inputTagName tag))).toList ++
      fields)
  match closing with
  | .write => ends "write" []
  | .caller _ => ends "caller" []
  | .timer firing | .job firing => ends "host" [("dueMs", toJson firing.dueMs), ("failures", toJson firing.failures),
      ("retries", nullable firing.retries toJson)]
  | .effect effect => ends "host" [("effect", Json.mkObj [("protocol", Json.str effect.protocol),
      ("operation", Json.str effect.operation), ("arguments", Codec.bindingsToJson effect.arguments),
      ("failures", toJson effect.failures), ("retries", nullable effect.retries toJson),
      ("dueMs", nullable effect.dueMs toJson)])]

/-- `lastFailure` is a failed job's or Timer's, which the state observation leaves out (CIB-LIM-0131). -/
def waitJson (wait : Host.OpenWait) : Json :=
  let view := wait.view
  let optional {α : Type} (name : String) (value : Option α) (encode : α → Json) : List (String × Json) :=
    (value.map fun value => (name, encode value)).toList
  Json.mkObj ([("id", referenceJson wait.id)] ++
    optional "definition" wait.definition toJson ++
    [("ends", closingJson view.closing)] ++
    optional "period" (view.recurrence.bind Timer.periodMs?) toJson ++
    optional "channel" view.channel Codec.channelToJson ++
    (if view.criteria.isEmpty then [] else [("criteria", Json.arr (view.criteria.map Json.str).toArray)]) ++
    optional "lastFailure" ((view.job.bind (·.lastFailure)) <|> (view.timer.bind (·.lastFailure))) (fun failure => Json.mkObj
      [("activity", toJson failure.activity), ("code", Json.str failure.code), ("atMs", toJson failure.atMs)]) ++
    optional "incident" view.openIncident? (fun (generation, cancellable) => Json.mkObj [("generation", toJson generation),
      ("cancellable", toJson cancellable)]) ++
    optional "userTask" view.userTask (fun task => Json.mkObj (
      [("name", match task.name with | some name => Json.str name | none => Json.null)] ++
      optional "description" task.description Json.str ++
      [("inputs", Codec.bindingsToJson task.inputs)])))

def failureViewJson (failure : InstanceFailure) : Json :=
  Json.mkObj [("code", Json.str failure.code),
    ("message", match failure.message with | some message => Json.str message | none => Json.null),
    ("occurrence", referenceJson failure.occurrence.toRef),
    ("related", Json.mkObj (failure.related.map fun (role, name) => (role, referenceJson name.toRef)))]

def addressJson (address : Host.WaitAddress) : Json :=
  Json.mkObj ([("occurrence", referenceJson address.occurrence)] ++
    (address.message.map fun (channel, name) => ("message", Json.mkObj ([("channel", Codec.channelToJson channel)] ++
      (name.map fun name => ("name", Json.str name)).toList))).toList ++
    (address.signal.map fun signal => ("signal", Json.mkObj (Codec.signalAddressToJson signal))).toList)

/-- `addresses` appears only when an open wait has one; the scenario contract's `waitJson` stays as it is. -/
def hostViewJson (view : Host.View) : Json :=
  Json.mkObj ([("status", Json.str view.status.statusName),
    ("openWaits", Json.arr (view.openWaits.map waitJson).toArray),
    ("journal", Json.arr (view.journal.map transitionJson).toArray)] ++
    (view.failure.map fun failure => ("failure", failureViewJson failure)).toList ++ broadcastsJson view.broadcasts ++
    (if view.addresses.isEmpty then [] else [("addresses", Json.arr (view.addresses.map addressJson).toArray)]))

def evaluationJson (evaluation : DecisionEvaluation) : Json :=
  Json.mkObj ([("decision", Json.str evaluation.decision),
    ("inputs", Json.arr (evaluation.inputs.map Codec.valueToJson).toArray),
    ("matched", Json.arr (evaluation.matched.map fun rule => Json.mkObj [("ruleId", Json.str rule.ruleId),
      ("outputs", Json.arr (rule.outputs.map Codec.valueToJson).toArray)]).toArray)] ++
    (evaluation.collectResult.map fun value => ("collectResult", Codec.valueToJson value)).toList)

def decisionJson (fact : DecisionFact) : Json :=
  Json.mkObj ([("occurrence", keyJson fact.occurrence), ("evaluation", evaluationJson fact.evaluation)] ++
    (if fact.required.isEmpty then [] else [("required", Json.arr (fact.required.map evaluationJson).toArray)]))

/-- `hostViewJson` with the input's `writes`, `opened` items and `decisions` beside it, each absent when it made none. -/
def runViewJson (shown : RunView) : Json :=
  let view := hostViewJson shown.view
  let view := if shown.writes.isEmpty then view else view.setObjVal! "writes" (Json.arr (shown.writes.map writeJson).toArray)
  let view := if shown.opened.isEmpty then view else view.setObjVal! "opened" (Json.arr (shown.opened.map fun (occurrence, opened) =>
    Json.mkObj [("occurrence", keyJson occurrence), ("detail", (detailJson opened).2)]).toArray)
  if shown.decisions.isEmpty then view else view.setObjVal! "decisions" (Json.arr (shown.decisions.map decisionJson).toArray)

def requirementsJson (requirements : Host.Requirements) : Json :=
  Json.mkObj [("timers", toJson requirements.timers), ("messages", toJson requirements.messages),
    ("effects", toJson requirements.effects), ("userTasks", toJson requirements.userTasks),
    ("calls", toJson requirements.calls), ("requests", toJson requirements.requests),
    ("maxConcurrentWaits", match requirements.maxConcurrentWaits with | some value => toJson value | none => Json.null)]

/-- A resolved Timer schedule: `{durationMs}`, `{instantMs}`, `{cron}`, or `{cycle: {periodMs, repetitions}}`,
`repetitions` null when unbounded; `periodMs` is null only for an interval the kernel does not compute
(`Timer.periodMs?`), which `Timer.resolve` never offers. -/
def resolvedTimerJson : Timer.Resolved → Json
  | .duration ms => Json.mkObj [("durationMs", toJson ms)]
  | .date instantMs => Json.mkObj [("instantMs", toJson instantMs)]
  | .cycle recurrence =>
    match Timer.cron? recurrence with
    | some text => Json.mkObj [("cron", Json.str text)]
    | none => Json.mkObj [("cycle", Json.mkObj [("periodMs", nullable (Timer.periodMs? recurrence) toJson),
        ("repetitions", nullable recurrence.remaining toJson)])]

def correlatedChannelJson (group : Host.CorrelatedChannel) : Json :=
  Json.mkObj [("channel", Codec.channelToJson group.channel),
    ("catches", Json.arr (group.catches.map fun entry => Json.mkObj [("elementId", Json.str entry.element.value),
      ("criteria", Json.arr (entry.criteria.map fun criterion =>
        Json.mkObj [("key", Json.str criterion.key), ("value", toJson criterion.value)]).toArray)]).toArray)]

/-- A start's trigger as the engine API offers it: its kind, the vocabulary's `startTrigger` name, and for a Message
start its channel and literal name. -/
def startTriggerJson (start : Host.StartCapability) : Json :=
  match start.channel with
  | some channel => Json.mkObj ([("kind", Json.str "message"), ("channel", Codec.channelToJson channel)] ++
      (start.messageName.map fun name => ("messageName", Json.str name)).toList)
  | none =>
    Json.mkObj [("kind", Json.str (if start.schedule.isSome then "timer" else if start.signal then "signal"
      else if start.condition then "condition" else "none"))]

def jobDefinitionJson (definition : JobDefinitionKey) : Json :=
  Json.mkObj [("elementId", Json.str definition.element),
    ("subject", Json.str (match definition.subject with | .element => "element" | .multiInstanceBody => "multiInstanceBody")),
    ("kind", Json.str (match definition.kind with
      | .asyncBefore => "asyncBefore" | .asyncAfter => "asyncAfter" | .timer => "timer"))]

def capabilitiesJson (capabilities : Host.Capabilities) : Json :=
  Json.mkObj [("starts", Json.arr (capabilities.starts.map fun start =>
      Json.mkObj ([("startEventId", Json.str start.startEventId.value), ("trigger", startTriggerJson start)] ++
        (start.schedule.map fun schedule => ("schedule", resolvedTimerJson schedule)).toList)).toArray),
    ("correlatedChannels", Json.arr (capabilities.correlatedChannels.map correlatedChannelJson).toArray),
    ("jobDefinitions", Json.arr (capabilities.jobDefinitions.map jobDefinitionJson).toArray),
    ("relations", Json.arr (capabilities.relations.map Json.str).toArray)]

/-- The host-view run of `stimuli` over `program`: its result, host requirements, definition capabilities and the host
view of every committed input, none when admission refuses the program. -/
def hostViewRun (program : Program) (stimuli : List RunStimulus) : Except String Json := do
  let (outcome, views) ← resultAndViews program stimuli
  pure <| Json.mkObj [("result", outcome),
    ("hostRequirements", requirementsJson (Host.hostRequirements program)),
    ("definitionCapabilities", capabilitiesJson (Host.definitionCapabilities program)),
    ("hostViews", Json.arr (views.map runViewJson).toArray)]

def runHostView (programPath scenarioPath : String) : IO Json := do
  let program ← orFail programPath (Codec.programFromJson (← readJson programPath))
  let stimuli ← orFail scenarioPath (stimuliFromJson (← readJson scenarioPath))
  orFail scenarioPath (hostViewRun program stimuli)

/-! ## Population mode -/

/-- The population result of `scenario` over the read deployment sources and the steps' digests. -/
def populationRun (scenario : Json) (sources : List DeploymentSource) (digests : List String) : Except String Json := do
  let scenarioId ← scenario.getObjValAs? String "id"
  let profile ← scenario.getObjValAs? String "profile"
  let declared ← (← scenario.getObjValAs? (Array Json) "definitions").toList.mapM fun resource => do
    pure ({ definitionRef := ← resource.getObjValAs? String "definitionRef"
            ref := ← definitionRefFromJson (← resource.getObjVal? "bpmn") profile } : Declared)
  let stimuli ← stimuliOfPopulation declared sources (← scenario.getObjValAs? (Array Json) "steps").toList digests
  let result ← Population.runStimuli Registry.hooks AdmissionRegistry.admit stimuli
  match populationResultJson observationJson scenarioId result with
  | .ok rendered => pure rendered
  | .error failure => throw s!"population scenario: {failureText failure}"

/-- `kernelRun --population <digests.json> <source.json>... <population-scenario.json>`: one deployment source per
deployment, in deploy order, and one digest per step. A program the admission registry refuses is a refused
deployment. -/
def runPopulation (digestsPath : String) (sourcePaths : List String) (scenarioPath : String) : IO Json := do
  let scenario ← readJson scenarioPath
  let digests ← orFail digestsPath (Lean.fromJson? (α := List String) (← readJson digestsPath))
  let sources ← sourcePaths.mapM fun sourcePath => do orFail sourcePath (deploymentSourceFromJson (← readJson sourcePath))
  orFail scenarioPath (populationRun scenario sources digests)

/-- The strict codec's answer for each program file: `refusal` is `null` when it decodes, else the codec's message. -/
def decodePrograms (paths : List String) : IO Json := do
  let answers ← paths.mapM fun (path : String) => do
    let text ← IO.FS.readFile path
    let refusal := match Codec.parseStrict text >>= Codec.programFromJson with
      | .ok _ => Json.null
      | .error message => Json.str message
    pure (Json.mkObj [("fixture", Json.str path), ("refusal", refusal)])
  pure (Json.arr answers.toArray)

/-! ## Fixture mode -/

/-- A fixture's programs, each decoded and admitted: the host applies these functions only to admitted programs. -/
def fixturePrograms (fixture : Json) : Except String (List Program) := do
  (← fixture.getObjValAs? (Array Json) "programs").toList.mapM fun programJson => do
    let program ← Codec.programFromJson programJson
    match AdmissionRegistry.admit program with
    | some code => throw s!"fixture-program-refused: {code}"
    | none => pure program

def onlyProgram : List Program → Except String Program
  | [program] => pure program
  | _ => throw "fixture-program-count"

/-- The program a fixture commits its instances under and the one it then reads them under: the same one, or, where a
fixture names two, the second. A step leaves no wait open whose key this kernel cannot use (`Step.usableKeys`), so a
state with such a wait is made by reading an instance under a program that models another key than its own. -/
def madeAndRead : List Program → Except String (Program × Program)
  | [program] => pure (program, program)
  | [made, read] => pure (made, read)
  | _ => throw "fixture-program-count"

/-- The instance state after `stimuli`, each of which must commit; a fixture's population question is asked of a
committed state only. -/
def committedState (program : Program) (stimuli : List Json) : Except String State := do
  let mut current : Option State := none
  for stimulus in stimuli do
    let (commandId, input) ← Codec.stimulusFromJson stimulus
    match Step.step Registry.hooks program current input with
    | .ok next => current := some next
    | .error failure => throw s!"fixture-stimulus-not-committed: {commandId} {failureText failure}"
  match current with
  | some state => pure state
  | none => throw "fixture-without-instance"

/-- Each program's summary (`deploymentSummary`) registered in order as `deploymentIds` names it, in the compact registry
of the summaries registered before it, as the host's deployment ingress does: its own ordinal, then the versions or the
refusal. When `projected`, each registers over only the part of that registry a host keeping its keys apart reads
(`projectedPart`). -/
def registrations (programs : List Program) (deploymentIds : List Nat) (projected : Bool) : Except String Json := do
  unless programs.length == deploymentIds.length do throw "fixture-deployment-count"
  let (_, answers) := (programs.zip deploymentIds).foldl (init := (({} : Population.CompactRegistry), ([] : List Json)))
    fun (registry, answers) (program, deploymentId) =>
      let candidate := Population.deploymentSummary program
      let ordinal := ("ordinal", toJson candidate.deploymentId)
      let read := if projected then projectedPart registry (candidate.key :: candidate.keys) candidate.messageStartNames else registry
      match Population.registerSummary read deploymentId candidate with
      | .ok (registered, versions) =>
        (registry.withSummary { candidate with deploymentId := registered, versions },
          answers ++ [Json.mkObj [ordinal, ("deploymentId", toJson registered), ("versions", toJson versions)]])
      | .error code => (registry, answers ++ [Json.mkObj [ordinal, ("refused", Json.str code)]])
  pure (Json.arr answers.toArray)

/-- Each program's `timerOccurrences` for every start Event `startEvents` names, its summary deployed at `deployedAtMs`. -/
def occurrenceAnswers (programs : List Program) (input : Json) : Except String Json := do
  let deployedAtMs ← input.getObjValAs? Nat "deployedAtMs"
  let fromMs ← input.getObjValAs? Nat "fromMs"
  let limit ← input.getObjValAs? Nat "limit"
  let startEvents ← input.getObjValAs? (List String) "startEvents"
  pure (Json.arr (programs.map fun program =>
    let summary := { Population.deploymentSummary program with deployedAtMs }
    Json.arr (startEvents.map fun startEvent =>
      toJson (Population.timerOccurrences summary startEvent fromMs limit)).toArray).toArray)

/-- One refusal as a fixture answers it: its code, element, related elements and refused property. -/
def refusalJson (refusal : AdmissionRegistry.AdmissionRefusal) : Json :=
  Json.mkObj [("code", Json.str refusal.code), ("element", (refusal.element.map Json.str).getD Json.null),
    ("related", Json.arr (refusal.related.map Json.str).toArray),
    ("property", (refusal.property.map fun name => Json.mkObj [("namespace", (name.namespace.map Json.str).getD Json.null),
      ("localName", Json.str name.localName)]).getD Json.null)]

/-- The located refusal (`AdmissionRegistry.admitLocated`) of a fixture's one program, decoded but not admitted, since
the refusal is the answer: `null` when admitted, else the refusal (`refusalJson`). -/
def admitLocatedAnswer (fixture : Json) : Except String Json := do
  let programs ← (← fixture.getObjValAs? (Array Json) "programs").toList.mapM Codec.programFromJson
  pure <| ((AdmissionRegistry.admitLocated (← onlyProgram programs)).map refusalJson).getD Json.null

/-- Every refusal of a fixture's one program (`AdmissionRegistry.admitAll`), and the skipped checks as their positions
in `Check.sequence`, so the answer names no check by a second spelling. -/
def admitAllAnswer (fixture : Json) : Except String Json := do
  let programs ← (← fixture.getObjValAs? (Array Json) "programs").toList.mapM Codec.programFromJson
  let report := AdmissionRegistry.admitAll (← onlyProgram programs)
  pure <| Json.mkObj [("refusals", Json.arr (report.refusals.map refusalJson).toArray),
    ("skipped", Json.arr (report.skipped.map fun check => Json.num (AdmissionRegistry.Check.sequence.idxOf check)).toArray)]

/-- What a closure walk over a fixture's program costs (`AdmissionRegistry.closureCost`). -/
def closureVisitsAnswer (program : Program) : Json :=
  let (visits, tasks, checked) := AdmissionRegistry.closureCost program
  Json.mkObj [("visits", Json.num visits), ("tasks", Json.num tasks), ("checked", Json.bool checked)]

/-- The answer of the host-facing function a fixture's `entry` names: `admitLocated`, `admitAll`, `closureVisits`,
`rootStarts`, `refusesSignalVariables`, `publishedReferences`, `publishedNames`,
`registerSummary` or
`definitionCapabilities` (as the host view renders it), `taskValues` or `timerOccurrences`, or one of the population functions of
`Kernel.Run.Fixture`, the Signal address codec's round trip (`signalAddress`) and the ranking a stimulus decodes to
(`conditionChoices`). -/
def fixtureAnswer (fixture : Json) : Except String Json := do
  let input ← fixture.getObjVal? "input"
  match ← fixture.getObjValAs? String "entry" with
  | "admitLocated" => admitLocatedAnswer fixture
  | "admitAll" => admitAllAnswer fixture
  | "closureVisits" => pure (closureVisitsAnswer (← onlyProgram (← fixturePrograms fixture)))
  | "rootStarts" =>
    let starts := Host.rootStarts (← onlyProgram (← fixturePrograms fixture))
    pure (Json.arr (starts.map fun (publicId, own) => Json.arr #[Json.str publicId, Json.str own.value]).toArray)
  | "refusesSignalVariables" => pure (Json.bool (Host.refusesSignalVariables (← onlyProgram (← fixturePrograms fixture))))
  | "publishedReferences" =>
    let references := Host.publishedReferences (← onlyProgram (← fixturePrograms fixture))
    pure (Json.arr (references.map Json.str).toArray)
  | "publishedNames" =>
    let names := Host.publishedNames (← onlyProgram (← fixturePrograms fixture))
    pure (Json.arr (names.map Json.str).toArray)
  | "registerSummary" =>
    let projected := (← nullableAt input "projected" Json.getBool?).getD false
    registrations (← fixturePrograms fixture) (← input.getObjValAs? (List Nat) "deploymentIds") projected
  | "definitionCapabilities" =>
    pure (capabilitiesJson (Host.definitionCapabilities (← onlyProgram (← fixturePrograms fixture))))
  | "taskValues" =>
    let program ← onlyProgram (← fixturePrograms fixture)
    let state ← committedState program (← input.getObjValAs? (List Json) "stimuli")
    let task ← Codec.occurrenceFromJson (← input.getObjVal? "task")
    pure (taskValuesJson program state task (← input.getObjValAs? (List String) "names"))
  | "timerOccurrences" => occurrenceAnswers (← fixturePrograms fixture) input
  | "timerStartCheck" => timerChecks (← fixturePrograms fixture) input
  | "signalReceivers" =>
    let program ← onlyProgram (← fixturePrograms fixture)
    signalReceiversAnswer program (← committedState program (← input.getObjValAs? (List Json) "stimuli")) input
  | "reachOccurrence" =>
    let program ← onlyProgram (← fixturePrograms fixture)
    reachAnswers Registry.hooks program (← committedState program (← input.getObjValAs? (List Json) "stimuli")) input
  | "transientWrites" =>
    let program ← onlyProgram (← fixturePrograms fixture)
    let state ← committedState program (← input.getObjValAs? (List Json) "stimuli")
    let (_, stimulus) ← Codec.stimulusFromJson (← input.getObjVal? "stimulus")
    transientWritesAnswer (Step.step (← transientHooks Registry.hooks input) program (some state) stimulus)
  | "messageReceivers" =>
    let (made, read) ← madeAndRead (← fixturePrograms fixture)
    messageReceiversAnswer Registry.hooks read (← committedState made (← input.getObjValAs? (List Json) "stimuli")) input
  | "step" =>
    let (made, read) ← madeAndRead (← fixturePrograms fixture)
    let state ← committedState made (← input.getObjValAs? (List Json) "stimuli")
    let (_, stimulus) ← Codec.stimulusFromJson (← input.getObjVal? "stimulus")
    transientWritesAnswer (Step.step Registry.hooks read (some state) stimulus)
  | "publish" =>
    let (made, read) ← madeAndRead (← fixturePrograms fixture)
    let states ← (← input.getObjValAs? (List (List Json)) "instances").mapM (committedState made)
    publishAnswer Registry.hooks read states input
  | "signalStartReceivers" =>
    let address ← Codec.signalAddressFromJson (← input.getObjVal? "address")
    let receivers := Population.signalStartReceivers Registry.hooks (← input.getObjValAs? Nat "deploymentId")
      (← onlyProgram (← fixturePrograms fixture)) address (← Codec.bindingsAt input "variables")
    pure (Json.arr (receivers.map receiverJson).toArray)
  | "messageStartCandidates" => startCandidatesAnswer (← onlyProgram (← fixturePrograms fixture)) input
  | "conditionalStartVerdict" => conditionalVerdictAnswer Registry.hooks (← onlyProgram (← fixturePrograms fixture)) input
  | "linearizeReceivers" => linearizedAnswer input
  | "fanOut" => fanOutScript input
  | "instanceId" => instanceIdAnswer input
  | "nameDigest" => nameDigestAnswer input
  | "listenerKeys" => pure listenerKeysAnswer
  | "signalAddress" => signalAddressJson <$> Codec.signalAddressFromJson (← input.getObjVal? "address")
  | "conditionChoices" =>
    let (_, decoded, _) ← Codec.firingStimulusFromJson (← input.getObjVal? "stimulus")
    pure (Codec.conditionChoicesToJson (Step.inputHead decoded).2.2.1)
  | other => throw s!"fixture-entry-unknown: {other}"

def runFixtures (paths : List String) : IO Json := do
  let answers ← paths.mapM fun (path : String) => do
    pure (Json.mkObj [("fixture", Json.str path), ("answer", ← orFail path (fixtureAnswer (← readJson path)))])
  pure (Json.arr answers.toArray)

/-! ## Batch mode -/

/-- The run of `stimuli` over `program` without the admission gate, with the admission refusal beside it. It exists
only to pair the TypeScript kernel's unit cases that step a program admission refuses (a profile option admission does
not admit yet); no product path runs a refused program. It steps through the one `runStep`. -/
def ungatedRun (program : Program) (stimuli : List RunStimulus) : Except String Json := do
  let (trace, outcome, views) ← execute program none [] stimuli
  pure <| Json.mkObj [("admission", nullable (AdmissionRegistry.admit program) Json.str), ("outcome", Json.str outcome),
    ("trace", Json.arr trace.toArray),
    ("hostViews", Json.arr (views.map runViewJson).toArray)]

/-- The registry's evaluator, the one `Step` uses, applied to an IL expression over wire bindings and the optional
script `answers` a stimulus carries. -/
def evaluationAnswer (case : Json) : Except String Json := do
  let expression ← Codec.strictly (Lean.fromJson? (α := Expression)) toJson (← case.getObjVal? "expression")
  let variables ← Codec.bindingsFromJson (← case.getObjVal? "variables")
  let context : EvalContext :=
    { variables, nowMs := ← case.getObjValAs? Nat "nowMs", bounds := {}, answers := ← Codec.answersFromJson case }
  pure <| match Registry.hooks.evaluate none context expression with
    | .value result => Json.mkObj [("value", Codec.valueToJson result)]
    | .failure code => Json.mkObj [("failure", Json.str code)]
    | .unsupported code => Json.mkObj [("unsupported", Json.str code)]
    | .request request => Json.mkObj [("request", Codec.hostRequestToJson request)]

/-- One rule of `Kernel.Double` over operands written as text: a double as the unsigned decimal number of its bits, a
`BigDecimal` as its coefficient and its scale. The answer is text too, a `BigDecimal` a pair of them, `null` where Java
throws `NumberFormatException`. -/
def doubleAnswer (case : Json) : Except String Json := do
  let bits (text : String) : Except String UInt64 :=
    let value := decimalNumber text.toList
    if !text.isEmpty && text.all Char.isDigit && value < 2 ^ 64 then .ok value.toUInt64
    else .error s!"double-operand: {text}"
  let number (text : String) : Except String Int := (signedDigits? text.toList).elim (.error s!"decimal-operand: {text}") .ok
  let result (value : UInt64) : Json := Json.str (toString value)
  match ← case.getObjValAs? String "operation", ← case.getObjValAs? (List String) "operands" with
  | "add", [left, right] => return result (Double.addDoubles (← bits left) (← bits right))
  | "subtract", [left, right] => return result (Double.subtractDoubles (← bits left) (← bits right))
  | "multiply", [left, right] => return result (Double.multiplyDoubles (← bits left) (← bits right))
  | "divide", [left, right] => return result (Double.divideDoubles (← bits left) (← bits right))
  | "remainder", [left, right] => return result (Double.remainderDoubles (← bits left) (← bits right))
  | "negate", [value] => return result (Double.negateDouble (← bits value))
  | "order", [left, right] => return Json.str <| match Double.orderDoubles? (← bits left) (← bits right) with
    | some .lt => "less"
    | some .eq => "equal"
    | some .gt => "greater"
    | none => "unordered"
  | "read", [text] => return nullable (Double.doubleOfText? text) result
  | "write", [value] => return Json.str (Double.textOfDouble (← bits value))
  | "ofDecimal", [coefficient, scale] => return result (Double.doubleOfDecimal (← number coefficient) (← number scale))
  | "toDecimal", [value] =>
    return nullable (Double.decimalOfDouble? (← bits value)) fun (coefficient, scale) =>
      Json.arr #[Json.str (toString coefficient), Json.str (toString scale)]
  | "whole", [value, bound] =>
    return Json.str (toString (Double.wholeOfDouble (← bits value) (← number bound).toNat))
  | operation, _ => throw s!"double-operation-unknown: {operation}"

/-- The strict codecs' answer for a program text: its refusal, or `null` and the program's canonical encoding. -/
def decodeAnswer (text : String) : Json :=
  match Codec.parseStrict text >>= Codec.programFromJson with
  | .ok program => Json.mkObj [("refusal", Json.null), ("encoded", toJson program)]
  | .error message => Json.mkObj [("refusal", Json.str message), ("encoded", Json.null)]

/-- What the IL's accounts say each element of a program reads: as it runs through (`Footprint.footprint`) and through
the subscriptions it holds (`Footprint.heldReads`). -/
def readsAnswer (program : Program) : Json :=
  let named (reads : NameSet) : Json := Json.mkObj [("names", toJson reads.names), ("all", Json.bool reads.all)]
  Json.arr (program.elements.map fun element => Json.mkObj [("run", named (footprint program element).reads),
    ("held", named (heldReads element))]).toArray

/-- The answer of one batch case, by its `entry`: a mode of this runner over inline documents. -/
def batchAnswer (case : Json) : Except String Json := do
  let stimuli := fun (_ : Unit) => do stimuliFromJson (← case.getObjVal? "scenario")
  let program := fun (_ : Unit) => do Codec.programFromJson (← case.getObjVal? "program")
  match ← case.getObjValAs? String "entry" with
  | "hostView" => hostViewRun (← program ()) (← stimuli ())
  | "ungated" => ungatedRun (← program ()) (← stimuli ())
  | "population" =>
    let sources ← (← case.getObjValAs? (Array Json) "sources").toList.mapM deploymentSourceFromJson
    populationRun (← case.getObjVal? "scenario") sources (← case.getObjValAs? (List String) "digests")
  | "decode" => pure (decodeAnswer (← case.getObjValAs? String "text"))
  | "stimulus" =>
    pure <| match Codec.firingStimulusFromJson (← case.getObjVal? "stimulus") with
      | .ok _ => Json.mkObj [("refusal", Json.null)]
      | .error message => Json.mkObj [("refusal", Json.str message)]
  | "evaluate" => evaluationAnswer case
  | "double" => doubleAnswer case
  | "reads" => pure (readsAnswer (← program ()))
  | "fixture" => fixtureAnswer (← case.getObjVal? "fixture")
  | other => throw s!"batch-entry-unknown: {other}"

/-- Each case's `{answer}`, or `{error}` with the harness error that case raised, in file order. The array and its cases
only wrap documents, so the file is not read as one (`readJson`): a document nested as deep as `Codec.jsonDepthLimit`
admits would exceed the limit inside them, and one too deep would end every other case. Each document meets the limit in
its own decoder. -/
def runBatch (path : String) : IO Json := do
  let cases ← orFail path (Json.parse (← IO.FS.readFile path) >>= Json.getArr?)
  pure (Json.arr (cases.map fun case => match batchAnswer case with
    | .ok answer => Json.mkObj [("answer", answer)]
    | .error message => Json.mkObj [("error", Json.str message)]))

/-! ## Key-order probe -/

/-- Whether a map keyed by `α` holding `earlier` and `later` alone lists `later` first, though `α`'s order as written puts
`earlier` first. -/
def listsReversed {α : Type} [Ord α] [Std.TransOrd α] [DecidableEq α] (earlier later : α) : Bool :=
  (((∅ : TreeMap α Unit compare).insert earlier ()).insert later ()).keys.head? == some later

/-- Each scope-led key order and whether a map keyed by it lists two keys reversed (`listsReversed`), the keys differing
in the part the order orients (`orientCmp`). It reads maps and comparisons as this module and the key modules compiled
them, never `keyOrderOpposite`, so the opposite-key-order test build (`checkKeyOrientation` in
`packages/differential/test/kernel-targets.ts`) answers an order reversed only if its change reached that order's
compiled comparison, which an executable that merely differs does not show. Nothing a scenario, result or observation
reads. -/
def keyOrderProbe : Json :=
  let root : ScopeOccurrenceId := default
  let occurrence : OccurrenceId := { scope := root, element := ⟨"a"⟩, ordinal := 0 }
  let name (activation : Issue) : OccurrenceName := { processInstanceId := default, element := ⟨"a"⟩, activation, role := .element }
  Json.mkObj [
    ("scopeOccurrence", Json.bool (listsReversed root (root.child ⟨"a"⟩ 0))),
    ("scopeSlot", Json.bool (listsReversed ({ parent := root, element := ⟨"a"⟩ } : ScopeSlot) { parent := root, element := ⟨"b"⟩ })),
    ("occurrence", Json.bool (listsReversed occurrence { occurrence with ordinal := 1 })),
    ("item", Json.bool (listsReversed ({ occurrence, role := .wait, ordinal := 0 } : ItemKey) { occurrence, role := .wait, ordinal := 1 })),
    ("run", Json.bool (listsReversed ({ scope := root, trigger := name 0 } : RunKey) { scope := root, trigger := name 1 }))]

end Kernel.Run

def main (args : List String) : IO UInt32 := do
  match args with
  | "--decode" :: paths@(_ :: _) =>
    IO.println (← Kernel.Run.decodePrograms paths).compress
    pure 0
  | "--fixture" :: paths@(_ :: _) =>
    IO.println (← Kernel.Run.runFixtures paths).compress
    pure 0
  | ["--batch", path] =>
    IO.println (← Kernel.Run.runBatch path).compress
    pure 0
  | "--population" :: digestsPath :: paths@(_ :: _ :: _) =>
    IO.println (← Kernel.Run.runPopulation digestsPath paths.dropLast paths.getLast!).compress
    pure 0
  | ["--host-view", programPath, scenarioPath] =>
    IO.println (← Kernel.Run.runHostView programPath scenarioPath).compress
    pure 0
  | ["--key-order"] =>
    IO.println Kernel.Run.keyOrderProbe.compress
    pure 0
  | [programPath, scenarioPath] =>
    IO.println (← Kernel.Run.run programPath scenarioPath).compress
    pure 0
  | _ =>
    IO.eprintln ("usage: kernelRun <program.json> <scenario.json>\n" ++
      "       kernelRun --host-view <program.json> <scenario.json>\n" ++
      "       kernelRun --population <digests.json> <source.json>... <population-scenario.json>\n" ++
      "       kernelRun --decode <program.json>...\n" ++
      "       kernelRun --fixture <fixture.json>...\n" ++
      "       kernelRun --batch <cases.json>\n" ++
      "       kernelRun --key-order")
    pure 64
