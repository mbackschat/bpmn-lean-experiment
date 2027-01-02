module

public import Kernel.IL.Codec
public import Kernel.IL.Double

/-! # Scenario stimulus codecs

The scenario contract's input side ([schema](../../../contracts/schemas/scenario.schema.json)): Message channels,
occurrence identities and the six stimulus forms, each decoded into the kernel input of the same name, and the name
of each failure outcome; and an input's issuing user. A stimulus outside these forms refuses the scenario. Every object is read strictly: a key
outside its form, a missing required key or a `null` member refuses it with a `Kernel.Codec` strict-decoding code.
-/

public section

namespace Kernel.Codec

open Lean (Json)

/-- Refuse `json` unless it is an object whose keys are all of `required` and some of `optional`. -/
def fields (json : Json) (required : List String) (optional : List String := []) : Except String Unit := do
  let .obj members := json | throw s!"{malformedCode}: object expected"
  if let some key := members.keys.find? (fun key => !(required.contains key || optional.contains key)) then
    throw s!"{unknownField}: {key}"
  if let some key := required.find? (fun key => !(members.keys.contains key)) then
    throw s!"{missingField}: {key}"

/-- The `kind` of a tagged object, after checking it has its form's keys. -/
def kindOf (json : Json) : Except String String := do
  let .obj _ := json | throw s!"{malformedCode}: object expected"
  match json.getObjVal? "kind" with
  | .ok kind => kind.getStr?
  | .error _ => throw s!"{missingField}: kind"

/-- The scenario contract's `messageChannel`: an operation, a direct or an unspecified Message. -/
def channelFromJson (json : Json) : Except String MessageChannel := do
  match ← kindOf json with
  | "operationMessage" =>
    fields json ["kind", "messageId", "interfaceId", "interfaceOperationId"]
    pure { messageId := some (← json.getObjValAs? String "messageId")
           interfaceRef := some (← json.getObjValAs? String "interfaceId")
           operationRef := some (← json.getObjValAs? String "interfaceOperationId") }
  | "directMessage" =>
    fields json ["kind", "messageId"]
    pure { messageId := some (← json.getObjValAs? String "messageId") }
  | "unspecifiedMessage" =>
    fields json ["kind"]
    pure { messageId := none }
  | other => throw s!"unknown message channel kind {other}"

/-- An operation channel needs all three identifiers; otherwise a Message identifier makes a direct channel. -/
def channelToJson (channel : MessageChannel) : Json :=
  match channel.messageId, channel.interfaceRef, channel.operationRef with
  | some message, some interface, some operation =>
    Json.mkObj [("kind", "operationMessage"), ("interfaceId", Json.str interface),
      ("interfaceOperationId", Json.str operation), ("messageId", Json.str message)]
  | some message, _, _ => Json.mkObj [("kind", "directMessage"), ("messageId", Json.str message)]
  | none, _, _ => Json.mkObj [("kind", "unspecifiedMessage")]

/-- An `occurrenceId` object, by process instance, element, activation and the optional `role`: absent is the element's
own counter, which has no name, so the wire spells each role one way. -/
def occurrenceFromJson (json : Json) : Except String OccurrenceRef := do
  fields json ["processInstanceId", "elementId", "activation"] ["role"]
  let role ← match ← ((json.getObjVal? "role").toOption.mapM (·.getStr?)) with
    | none => pure ActivationRole.element
    | some "multiInstanceBody" => pure .multiInstanceBody
    | some "job" => pure .job
    -- An Error exit's counter (`errorExit`) numbers a compensation run's trigger, which no stimulus addresses.
    | some other => throw s!"unknown occurrence role {other}"
  pure { processInstanceId := ← json.getObjValAs? String "processInstanceId"
         element := ⟨← json.getObjValAs? String "elementId"⟩, activation := ← json.getObjValAs? Nat "activation", role }

/-- `field` when present; the contract's optional members, which are never `null`. -/
def optionalField (json : Json) (field : String) : Option Json :=
  (json.getObjVal? field).toOption

def optionalString (json : Json) (field : String) : Except String (Option String) :=
  (optionalField json field).mapM (·.getStr?)

def valueAt (json : Json) : Except String Value :=
  strictly valueFromJson valueToJson json

def bindingsAt (json : Json) (field : String) : Except String (List (String × Value)) := do
  strictly bindingsFromJson bindingsToJson (← json.getObjVal? field)

/-- A Signal address: `name` for a named one, `signalRef` (`{id, namespace?}`) for a QName; a stimulus gives exactly
one. -/
def signalAddressFromJson (json : Json) : Except String SignalAddress := do
  match optionalField json "name", optionalField json "signalRef" with
  | some name, none => SignalAddress.named <$> name.getStr?
  | none, some ref =>
    fields ref ["id"] ["namespace"]
    pure (.qualified { «namespace» := ← optionalString ref "namespace", localName := ← ref.getObjValAs? String "id" })
  | some _, some _ => throw s!"{malformedCode}: a Signal address is a name or a signalRef, not both"
  | none, none => throw s!"{missingField}: name"

/-- The members `signalAddressFromJson` reads back. -/
def signalAddressToJson : SignalAddress → List (String × Json)
  | .named name => [("name", Json.str name)]
  | .qualified ref =>
    [("signalRef", Json.mkObj ((ref.«namespace».map fun uri => ("namespace", Json.str uri)).toList ++
      [("id", Json.str ref.localName)]))]

def startTriggerFromJson (json : Json) : Except String StartTrigger := do
  match ← kindOf json with
  | "none" => fields json ["kind"]; pure .none
  | "timer" => fields json ["kind", "logicalTimeMs"]; pure (.timer (← json.getObjValAs? Nat "logicalTimeMs"))
  | "message" =>
    fields json ["kind", "channel"] ["payload"]
    pure (.message (← channelFromJson (← json.getObjVal? "channel")) (← (optionalField json "payload").mapM valueAt))
  | "signal" =>
    fields json ["kind", "variables"] ["name", "signalRef"]
    pure (.signal (← signalAddressFromJson json) (← bindingsAt json "variables"))
  | "condition" => fields json ["kind"]; pure .condition
  | other => throw s!"unknown start trigger kind {other}"

/-- The Boolean at `field`: absent is `false`. -/
def optionalFlag (json : Json) (field : String) : Except String Bool :=
  match optionalField json field with
  | none => pure false
  | some flag => flag.getBool?

/-- Optional bindings at `field`: absent is `[]`. -/
def optionalBindings (json : Json) (field : String) : Except String (List (String × Value)) :=
  if (optionalField json field).isSome then bindingsAt json field else pure []

def placementSiteFromJson (json : Json) : Except String PlacementSite := do
  match ← kindOf json with
  | "before" => fields json ["kind", "elementId"]; pure (.before ⟨← json.getObjValAs? String "elementId"⟩)
  | "after" => fields json ["kind", "elementId"]; pure (.after ⟨← json.getObjValAs? String "elementId"⟩)
  | "flow" => fields json ["kind", "flowId"]; pure (.flow ⟨← json.getObjValAs? String "flowId"⟩)
  | other => throw s!"unknown placement site kind {other}"

/-- A modification's instruction; a start's `ancestor`, `variables` and `localVariables` and a cancellation's `current`
are optional, absent as none, `[]`, `[]` and `false`. -/
def modifyInstructionFromJson (json : Json) : Except String ModifyInstruction := do
  match ← kindOf json with
  | "start" =>
    fields json ["kind", "site"] ["ancestor", "variables", "localVariables"]
    pure (.start (← placementSiteFromJson (← json.getObjVal? "site")) (← (optionalField json "ancestor").mapM occurrenceFromJson)
      (← optionalBindings json "variables") (← optionalBindings json "localVariables"))
  | "cancel" =>
    fields json ["kind", "occurrence"]
    pure (.cancel (← occurrenceFromJson (← json.getObjVal? "occurrence")))
  | "cancelAll" =>
    fields json ["kind", "elementId"] ["current"]
    pure (.cancelAll ⟨← json.getObjValAs? String "elementId"⟩ (← optionalFlag json "current"))
  | other => throw s!"unknown modification instruction kind {other}"

/-- A User Task update: `user` absent is CIB's `null`. -/
def userTaskUpdateFromJson (json : Json) : Except String UserTaskUpdate := do
  match ← kindOf json with
  | "assign" => fields json ["kind"] ["user"]; pure (.assign (← optionalString json "user"))
  | "claim" => fields json ["kind"] ["user"]; pure (.claim (← optionalString json "user"))
  | "setOwner" => fields json ["kind"] ["user"]; pure (.setOwner (← optionalString json "user"))
  | "delegate" => fields json ["kind"] ["user"]; pure (.delegate (← optionalString json "user"))
  | "resolve" => fields json ["kind"] ["variables"]; pure (.resolve (← optionalBindings json "variables"))
  | "setLocals" => fields json ["kind", "values"]; pure (.setLocals (← bindingsAt json "values"))
  | "removeLocals" =>
    fields json ["kind", "names"]
    pure (.removeLocals (← json.getObjValAs? (List String) "names"))
  | other => throw s!"unknown user task update kind {other}"

/-- A definition a migration plan names: its key, and the optional version, version tag, deployment, tenant and source
digest that pin it. -/
def migrationDefinitionFromJson (json : Json) : Except String DefinitionRef := do
  fields json ["key"] ["version", "versionTag", "deployment", "tenant", "sourceSha256"]
  let version ← if (optionalField json "version").isSome then some <$> json.getObjValAs? Nat "version" else pure none
  let deployment ← if (optionalField json "deployment").isSome then some <$> json.getObjValAs? Nat "deployment" else pure none
  pure { key := ← json.getObjValAs? String "key", version, versionTag := ← optionalString json "versionTag", deployment
         tenant := ← optionalString json "tenant", sourceSha256 := ← optionalString json "sourceSha256" }

/-- A migration plan's instruction; `updateEventTrigger` is optional, absent as `false`. -/
def migrationInstructionFromJson (json : Json) : Except String MigrationInstruction := do
  fields json ["sourceElementId", "targetElementId"] ["updateEventTrigger"]
  pure { source := ⟨← json.getObjValAs? String "sourceElementId"⟩, target := ⟨← json.getObjValAs? String "targetElementId"⟩
         updateEventTrigger := ← optionalFlag json "updateEventTrigger" }

def commandActionFromJson (json : Json) : Except String CommandAction := do
  match ← kindOf json with
  | "completeUserTask" => fields json ["kind", "values"]; pure (.completeUserTask (← bindingsAt json "values"))
  | "retryIncident" =>
    fields json ["kind", "generation"] ["retries", "dueMs"]
    let generation ← json.getObjValAs? Nat "generation"
    -- Read through the bounded `FromJson Nat` (guard 11), only when the member is present.
    let retries ← if (optionalField json "retries").isSome then json.getObjValAs? Nat "retries" else pure 1
    let dueMs ← if (optionalField json "dueMs").isSome then some <$> json.getObjValAs? Nat "dueMs" else pure none
    pure (.retryIncident generation retries dueMs)
  | "cancelIncidentProcess" =>
    fields json ["kind", "generation"]
    pure (.cancelIncidentProcess (← json.getObjValAs? Nat "generation"))
  | "setVariables" =>
    fields json ["kind", "values"] ["local"]
    pure (.setVariables (← bindingsAt json "values") (← optionalFlag json "local"))
  | "removeVariables" =>
    fields json ["kind", "names"] ["local"]
    pure (.removeVariables (← json.getObjValAs? (List String) "names") (← optionalFlag json "local"))
  | "raiseError" =>
    fields json ["kind", "code"] ["message", "variables"]
    pure (.raiseError (← json.getObjValAs? String "code") (← optionalString json "message")
      (← optionalBindings json "variables"))
  | "raiseEscalation" =>
    fields json ["kind", "code"] ["variables"]
    pure (.raiseEscalation (← json.getObjValAs? String "code") (← optionalBindings json "variables"))
  | "suspend" => fields json ["kind"]; pure .suspend
  | "activate" => fields json ["kind"]; pure .activate
  | "modify" =>
    fields json ["kind", "instructions"] ["skipCustomListeners", "skipIoMappings", "cancellationSourceExternal"]
    pure (.modify (← (← (← json.getObjVal? "instructions").getArr?).toList.mapM modifyInstructionFromJson)
      (← optionalFlag json "skipCustomListeners") (← optionalFlag json "skipIoMappings")
      (← optionalFlag json "cancellationSourceExternal"))
  | "setJobDuedate" =>
    fields json ["kind"] ["dueMs", "cascade"]
    -- An absent `dueMs` is CIB's `null` date; read through the bounded `FromJson Nat` (guard 11) only when present.
    let dueMs ← if (optionalField json "dueMs").isSome then some <$> json.getObjValAs? Nat "dueMs" else pure none
    pure (.setJobDuedate dueMs (← optionalFlag json "cascade"))
  | "recalculateJobDuedate" =>
    fields json ["kind"] ["creationDateBased"]
    pure (.recalculateJobDuedate (← optionalFlag json "creationDateBased"))
  | "deleteJob" => fields json ["kind"]; pure .deleteJob
  | "createIncident" =>
    fields json ["kind", "incidentType"] ["configuration", "message"]
    pure (.createIncident (← json.getObjValAs? String "incidentType") (← optionalString json "configuration")
      (← optionalString json "message"))
  | "resolveIncident" =>
    fields json ["kind", "generation"]
    pure (.resolveIncident (← json.getObjValAs? Nat "generation"))
  | "updateUserTask" =>
    fields json ["kind", "update"]
    pure (.updateUserTask (← userTaskUpdateFromJson (← json.getObjVal? "update")))
  | "migrate" =>
    fields json ["kind", "source", "target", "instructions"] ["variables", "skipCustomListeners", "skipIoMappings"]
    pure (.migrate { source := ← migrationDefinitionFromJson (← json.getObjVal? "source")
                     target := ← migrationDefinitionFromJson (← json.getObjVal? "target")
                     instructions := ← (← (← json.getObjVal? "instructions").getArr?).toList.mapM migrationInstructionFromJson
                     variables := ← optionalBindings json "variables"
                     skipCustomListeners := ← optionalFlag json "skipCustomListeners"
                     skipIoMappings := ← optionalFlag json "skipIoMappings" })
  | other => throw s!"unknown command action kind {other}"

/-- A command's subject: its `occurrence` or its `processInstanceId`, exactly one. -/
def commandSubjectFromJson (json : Json) : Except String CommandSubject := do
  match optionalField json "occurrence", optionalField json "processInstanceId" with
  | some occurrence, none => .occurrence <$> occurrenceFromJson occurrence
  | none, some _ => .processInstance <$> json.getObjValAs? String "processInstanceId"
  | some _, some _ => throw s!"{malformedCode}: a command names an occurrence or a processInstanceId, not both"
  | none, none => throw s!"{missingField}: occurrence"

def deliveryTriggerFromJson (json : Json) : Except String DeliveryTrigger := do
  match ← kindOf json with
  | "message" => fields json ["kind", "channel"]; pure (.message (← channelFromJson (← json.getObjVal? "channel")))
  | "signal" => fields json ["kind"] ["name", "signalRef"]; pure (.signal (← signalAddressFromJson json) .targeted)
  | other => throw s!"unknown delivery trigger kind {other}"

def criterionTargetFromJson (json : Json) : Except String CriterionTarget := do
  match ← kindOf json with
  | "processVariable" => fields json ["kind", "name"]; pure (.processVariable (← json.getObjValAs? String "name"))
  | "localVariable" => fields json ["kind", "name"]; pure (.localVariable (← json.getObjValAs? String "name"))
  | "businessKey" => fields json ["kind"]; pure .businessKey
  | "processInstance" => fields json ["kind"]; pure .processInstance
  | other => throw s!"unknown correlation target kind {other}"

def correlationFromJson (json : Json) : Except String CorrelationMatch := do
  fields json ["target", "expected"]
  pure { target := ← criterionTargetFromJson (← json.getObjVal? "target")
         expected := ← valueAt (← json.getObjVal? "expected") }

/-- A worker's failure report: its absolute `retries`, and the `variables` and `locals` it writes. -/
def workerReportFromJson (json : Json) : Except String WorkerReport := do
  fields json ["retries", "variables", "locals"]
  pure { retries := ← json.getObjValAs? Nat "retries", variables := ← bindingsAt json "variables"
         locals := ← bindingsAt json "locals" }

/-- One variable operation, `{kind, name, value?, activity?}`: `set` and `setLocal` with a `value`, `remove` and
`removeLocal` with none, `setIn` with a `value` and the `activity` CIB's call named. -/
def variableOpFromJson (json : Json) : Except String VariableOp := do
  let kind ← kindOf json
  let name ← json.getObjValAs? String "name"
  match kind with
  | "set" => fields json ["kind", "name", "value"]; pure (.set name (← valueAt (← json.getObjVal? "value")))
  | "setLocal" => fields json ["kind", "name", "value"]; pure (.setLocal name (← valueAt (← json.getObjVal? "value")))
  | "remove" => fields json ["kind", "name"]; pure (.remove name)
  | "removeLocal" => fields json ["kind", "name"]; pure (.removeLocal name)
  | "setIn" =>
    fields json ["kind", "name", "value", "activity"]
    pure (.setIn name (← valueAt (← json.getObjVal? "value")) (← json.getObjValAs? String "activity"))
  | other => throw s!"unknown variable operation kind {other}"

/-- The operations under `field`, in order, repeats kept: their order is the order the script made them in. -/
def operationsAt (json : Json) (field : String) : Except String (List VariableOp) := do
  (← (← json.getObjVal? field).getArr?).toList.mapM variableOpFromJson

def effectOutcomeFromJson (json : Json) : Except String EffectOutcome := do
  match ← kindOf json with
  | "success" =>
    fields json ["kind", "outputs"] ["locals", "operations"]
    pure (.success (← bindingsAt json "outputs") (← if (optionalField json "locals").isSome then bindingsAt json "locals" else pure [])
      (← if (optionalField json "operations").isSome then operationsAt json "operations" else pure []))
  | "businessFailure" =>
    fields json ["kind", "code", "outputs"] ["message"]
    pure (.businessFailure (← json.getObjValAs? String "code") (← optionalString json "message")
      (← bindingsAt json "outputs"))
  | "technicalFailure" =>
    fields json ["kind"] ["message", "worker"]
    pure (.technicalFailure (← optionalString json "message") (← (optionalField json "worker").mapM workerReportFromJson))
  | "unsupported" => fields json ["kind", "code"]; pure (.unsupported (← json.getObjValAs? String "code"))
  | other => throw s!"unknown effect outcome kind {other}"

/-- An input's ranking of competing Conditional items, `conditionChoices`: absent is `[]`; each entry is an object naming
one public element, so a later refinement adds a member without reinterpreting an entry. -/
def conditionChoicesFromJson (json : Json) : Except String (List ConditionChoice) := do
  match optionalField json "conditionChoices" with
  | none => pure []
  | some entries =>
    (← entries.getArr?).toList.mapM fun entry => do
      fields entry ["elementId"]
      pure { element := ⟨← entry.getObjValAs? String "elementId"⟩ }

/-- The members `conditionChoicesFromJson` reads back. -/
def conditionChoicesToJson (choices : List ConditionChoice) : Json :=
  Json.arr (choices.map fun choice => Json.mkObj [("elementId", Json.str choice.element.value)]).toArray

def variableTargetFromJson : String → Except String VariableTarget
  | "variables" => pure .variables
  | "localVariables" => pure .localVariables
  | "triggeredScopeVariables" => pure .triggeredScopeVariables
  | other => throw s!"unknown variable target {other}"

/-- An object's optional `transients`, the variables it sets for its transaction alone, each
`{name, target?, instruction?}`: absent is `[]`, and an absent `target` the object's one list, `variables`. -/
def optionalTransients (json : Json) : Except String (List TransientMark) := do
  match optionalField json "transients" with
  | none => pure []
  | some entries =>
    (← entries.getArr?).toList.mapM fun entry => do
      fields entry ["name"] ["target", "instruction"]
      pure { name := ← entry.getObjValAs? String "name"
             target := ← ((← optionalString entry "target").map variableTargetFromJson).getD (pure .variables)
             instruction := ← (optionalField entry "instruction").mapM fun value => Lean.fromJson? (α := Nat) value }

/-- An input's issuing user, `{userId, groupIds?}` (`Issuer`): absent `groupIds` is `none`, CIB's null groups, apart
from `[]`. -/
def issuerFromJson (json : Json) : Except String Issuer := do
  fields json ["userId"] ["groupIds"]
  pure { userId := ← json.getObjValAs? String "userId"
         groupIds := ← (optionalField json "groupIds").mapM fun ids => Lean.fromJson? (α := List String) ids }

/-- The members `issuerFromJson` reads back. -/
def issuerToJson (issuer : Issuer) : Json :=
  Json.mkObj ([("userId", Json.str issuer.userId)] ++
    (issuer.groupIds.map fun ids => ("groupIds", Json.arr (ids.map Json.str).toArray)).toList)

/-- An object's optional `issuer`: absent is an unauthenticated call. -/
def optionalIssuer (json : Json) : Except String (Option Issuer) :=
  (optionalField json "issuer").mapM issuerFromJson

/-- A script request, `{format, source, bindings}`, its bindings in the canonical `bindings` order. -/
def scriptRequestFromJson (json : Json) : Except String ScriptRequest := do
  fields json ["format", "source", "bindings"]
  pure { format := ← json.getObjValAs? String "format", source := ← json.getObjValAs? String "source"
         bindings := ← bindingsAt json "bindings" }

/-- The members `scriptRequestFromJson` reads back. -/
def scriptRequestToJson (request : ScriptRequest) : Json :=
  Json.mkObj [("format", Json.str request.format), ("source", Json.str request.source),
    ("bindings", bindingsToJson request.bindings)]

/-- A listener event's wire name: `start`, `end`, `cancelledEnd` or `take`. -/
def listenerEventToJson : ListenerEvent → Json
  | .start => "start"
  | .end false => "end"
  | .end true => "cancelledEnd"
  | .take => "take"

/-- The listener event `listenerEventToJson` names. -/
def listenerEventFromJson (json : Json) : Except String ListenerEvent := do
  match ← json.getStr? with
  | "start" => pure .start
  | "end" => pure (.end false)
  | "cancelledEnd" => pure (.end true)
  | "take" => pure .take
  | other => throw s!"unknown listener event {other}"

/-- A listener request, `{key, holder, event, position, bindings}`, its bindings in the canonical `bindings` order. -/
def listenerRequestFromJson (json : Json) : Except String ListenerRequest := do
  fields json ["key", "holder", "event", "position", "bindings"]
  pure { key := ← json.getObjValAs? String "key", holder := ← json.getObjValAs? String "holder"
         event := ← listenerEventFromJson (← json.getObjVal? "event"), position := ← json.getObjValAs? Nat "position"
         bindings := ← bindingsAt json "bindings" }

/-- The members `listenerRequestFromJson` reads back. -/
def listenerRequestToJson (request : ListenerRequest) : Json :=
  Json.mkObj [("key", Json.str request.key), ("holder", Json.str request.holder), ("event", listenerEventToJson request.event),
    ("position", Json.num (request.position : Int)), ("bindings", bindingsToJson request.bindings)]

/-- A host request as a harness reports it, `{kind: "script" | "listener", request}`; an answer echoes it beside the
answer (`answersFromJson`). -/
def hostRequestToJson : HostRequest → Json
  | .script payload => Json.mkObj [("kind", "script"), ("request", scriptRequestToJson payload)]
  | .listener payload => Json.mkObj [("kind", "listener"), ("request", listenerRequestToJson payload)]

/-- Whether an answered value lies in the Script value domain (SCRIPT-SEMANTICS-SPEC, selected contract, item 5): null,
for `undefined` and `null` alike, a Boolean, an Integer in Java's `int` range, a finite Double, or a String. The codec
reads no program, so the site that takes the answer holds it to the program's bounds (`Feature.Data.scriptValue`). -/
def scriptDomain (value : Value) : Bool :=
  match value with
  | .null _ | .bool _ => true
  | .int number _ => withinJavaInt number
  | .string _ => true
  | .double value => Double.finiteDouble value.bits
  | .decimal _ _ | .date _ | .stringList _ | .list _ | .map _ | .opaque _ => false

/-- A host's answer: `{kind: "value", value}` inside the Script value domain, `{kind: "thrown", message}` or
`{kind: "unsupported", code}`. -/
def hostAnswerFromJson (json : Json) : Except String HostAnswer := do
  match ← kindOf json with
  | "value" =>
    fields json ["kind", "value"]
    let value ← valueAt (← json.getObjVal? "value")
    if scriptDomain value then pure (.value value) else throw "script answer outside the Script value domain"
  | "thrown" => fields json ["kind", "message"]; pure (.thrown (← json.getObjValAs? String "message"))
  | "unsupported" => fields json ["kind", "code"]; pure (.unsupported (← json.getObjValAs? String "code"))
  | other => throw s!"unknown script answer kind {other}"

/-- A host's answer to a listener request: `{kind: "ran", operations}`, `{kind: "raised", code, message?, operations}`,
`{kind: "thrown", message}` or `{kind: "unsupported", code}`. -/
def listenerAnswerFromJson (json : Json) : Except String ListenerAnswer := do
  match ← kindOf json with
  | "ran" => fields json ["kind", "operations"]; pure (.ran (← operationsAt json "operations"))
  | "raised" =>
    fields json ["kind", "code", "operations"] ["message"]
    pure (.raised (← json.getObjValAs? String "code") (← optionalString json "message") (← operationsAt json "operations"))
  | "thrown" => fields json ["kind", "message"]; pure (.thrown (← json.getObjValAs? String "message"))
  | "unsupported" => fields json ["kind", "code"]; pure (.unsupported (← json.getObjValAs? String "code"))
  | other => throw s!"unknown listener answer kind {other}"

/-- One answer entry, the request as `hostRequestToJson` reported it with the host's answer beside it:
`{kind, request, answer}`. -/
def answerFromJson (entry : Json) : Except String Answer := do
  fields entry ["kind", "request", "answer"]
  match ← kindOf entry with
  | "script" =>
    pure (.script (← scriptRequestFromJson (← entry.getObjVal? "request")) (← hostAnswerFromJson (← entry.getObjVal? "answer")))
  | "listener" =>
    pure (.listener (← listenerRequestFromJson (← entry.getObjVal? "request"))
      (← listenerAnswerFromJson (← entry.getObjVal? "answer")))
  | other => throw s!"unknown host request kind {other}"

/-- An input's `answers`, `[{kind, request, answer}]`: absent is `[]`. Two answers to one script request
(`ScriptRequest.sameKey`) or to one listener key refuse the input, so the answer a request reads never depends on the
list's order. -/
def answersFromJson (json : Json) : Except String Answers := do
  match optionalField json "answers" with
  | none => pure []
  | some entries =>
    let answers ← (← entries.getArr?).toList.mapM answerFromJson
    let scripts := answers.filterMap Answer.script?
    let listeners := answers.filterMap Answer.listener?
    if scripts.zipIdx.any fun ((request, _), index) => (scripts.drop (index + 1)).any (·.1.sameKey request) then
      throw "two answers to one script request"
    else if listeners.zipIdx.any fun ((request, _), index) => (listeners.drop (index + 1)).any (·.1.key == request.key) then
      throw "two answers to one listener request"
    else pure answers

/-- The firing a start stimulus states when its trigger is a Timer: the start it names, if any, and the due instant its
trigger's logical time gives. A single-instance run checks it before the step (`Run.runStep`). -/
structure TimerFiring where
  startEvent : Option ElementId
  dueMs : Nat

/-- One scenario stimulus: its command identifier, the kernel input and the Timer firing it states. -/
def decodeStimulus (json : Json) : Except String (String × Input × Option TimerFiring) := do
  let kind ← kindOf json
  let common := ["kind", "commandId"]
  match kind with
  | "start" =>
    fields json (common ++ ["instanceId", "variables"])
      ["startEvent", "trigger", "businessKey", "at", "conditionChoices", "issuer", "answers", "transients", "instructions",
       "skipCustomListeners", "skipIoMappings"]
  | "command" =>
    fields json (common ++ ["action"]) ["occurrence", "processInstanceId", "at", "conditionChoices", "issuer", "answers", "transients"]
  | "deliver" =>
    fields json (common ++ ["occurrence", "trigger"])
      ["correlation", "payload", "variables", "localVariables", "triggeredScopeVariables", "at", "conditionChoices", "issuer",
       "answers", "transients"]
  | "timerFire" =>
    fields json (common ++ ["occurrence", "logicalTimeMs"]) ["at", "conditionChoices", "issuer", "answers"]
  | "effectResult" => fields json (common ++ ["occurrence", "outcome"]) ["at", "conditionChoices", "issuer", "answers", "transients"]
  | "cancelInstance" =>
    fields json (common ++ ["processInstanceId"])
      ["skipSubprocesses", "skipCustomListeners", "skipIoMappings", "externallyTerminated", "at", "conditionChoices", "issuer",
       "answers"]
  | _ => pure ()
  let commandId ← json.getObjValAs? String "commandId"
  -- `at`, the input's logical time in milliseconds, is optional; absent or null leaves the clock unchanged.
  let atMs ← (optionalField json "at").mapM fun value => Lean.fromJson? (α := Nat) value
  let conditionChoices ← conditionChoicesFromJson json
  -- `issuer` is decoded on every form, so `Kernel.Step` rejects one a form does not admit (`admitIssuer`).
  let issuer ← optionalIssuer json
  -- `answers` are a recorded input's, which only the host's request loop authors; a scenario carries none.
  let answers ← answersFromJson json
  let transients ← optionalTransients json
  let occurrence : Unit → Except String OccurrenceRef := fun _ => do occurrenceFromJson (← json.getObjVal? "occurrence")
  let (input, firing) : Input × Option TimerFiring ← match kind with
    | "start" =>
      let trigger ← (optionalField json "trigger").mapM startTriggerFromJson
      let startEvent := (← optionalString json "startEvent").map (⟨·⟩)
      let firing := trigger.bind fun
        | .timer dueMs => some { startEvent, dueMs }
        | .none | .message .. | .signal .. | .condition => none
      let instructions ← ((optionalField json "instructions").getD (Json.arr #[])).getArr?
      pure (.start { instanceId := ← json.getObjValAs? String "instanceId", startEvent
                     variables := ← bindingsAt json "variables", trigger := trigger.getD .none
                     businessKey := ← optionalString json "businessKey", atMs, conditionChoices, issuer, answers, transients
                     instructions := ← instructions.toList.mapM modifyInstructionFromJson
                     skipCustomListeners := ← optionalFlag json "skipCustomListeners"
                     skipIoMappings := ← optionalFlag json "skipIoMappings" }, firing)
    | "command" =>
      pure (.command { subject := ← commandSubjectFromJson json, action := ← commandActionFromJson (← json.getObjVal? "action")
                       atMs, conditionChoices, issuer, answers, transients }, none)
    | "deliver" =>
      let entries ← ((optionalField json "correlation").getD (Json.arr #[])).getArr?
      pure (.deliver { occurrence := ← occurrence (), trigger := ← deliveryTriggerFromJson (← json.getObjVal? "trigger")
                       correlation := ← entries.toList.mapM correlationFromJson
                       payload := ← (optionalField json "payload").mapM valueAt
                       variables := ← optionalBindings json "variables"
                       localVariables := ← optionalBindings json "localVariables"
                       triggeredScopeVariables := ← optionalBindings json "triggeredScopeVariables"
                       atMs, conditionChoices, issuer, answers, transients }, none)
    | "timerFire" =>
      pure (.timerFire { occurrence := ← occurrence (), logicalTimeMs := ← json.getObjValAs? Nat "logicalTimeMs"
                         atMs, conditionChoices, issuer, answers }, none)
    | "effectResult" =>
      pure (.effectResult { occurrence := ← occurrence ()
                            outcome := ← effectOutcomeFromJson (← json.getObjVal? "outcome"), atMs, conditionChoices
                            issuer, answers, transients }, none)
    | "cancelInstance" =>
      pure (.cancelInstance { processInstanceId := ← json.getObjValAs? String "processInstanceId"
                              skipSubprocesses := ← optionalFlag json "skipSubprocesses"
                              skipCustomListeners := ← optionalFlag json "skipCustomListeners"
                              skipIoMappings := ← optionalFlag json "skipIoMappings"
                              externallyTerminated := ← optionalFlag json "externallyTerminated", atMs, conditionChoices
                              issuer, answers },
        none)
    | other => throw s!"unknown stimulus kind {other}"
  pure (commandId, input, firing)

/-- One scenario stimulus with the Timer firing it states, every refusal carrying its strict-decoding code. -/
def firingStimulusFromJson (json : Json) : Except String (String × Input × Option TimerFiring) :=
  (decodeStimulus json).mapError coded

/-- One scenario stimulus, every refusal carrying its strict-decoding code. -/
def stimulusFromJson (json : Json) : Except String (String × Input) :=
  (firingStimulusFromJson json).map fun (commandId, input, _) => (commandId, input)

/-- The refusal or failure code a failure carries; the wire carries no cause. -/
def failureCode {σ : Type} : FailureOf σ → String
  | .rejected code _ => code
  | .rolledBack code => code
  | .semanticFailure _ code => code
  | .unsupported code => code

def failureName {σ : Type} : FailureOf σ → String
  | .rejected _ _ => "rejected"
  | .rolledBack _ => "rolledBack"
  | .semanticFailure _ _ => "semanticFailure"
  | .unsupported _ => "unsupported"

end Kernel.Codec
