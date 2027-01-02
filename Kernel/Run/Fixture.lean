module

public import Kernel.Population
public import Kernel.Run.Population

/-! # Kernel fixtures of the population functions

The population functions a host shares with the population runner (ARCHITECTURE-SPEC "Population ingress"), each
answered over a kernel fixture's admitted programs and input, so the TypeScript kernel's unit cases of these functions
are held to this kernel (`kernelRun --fixture`, `kernelRun --batch`). `Kernel.Run.fixtureAnswer` dispatches to them and
passes the registry's hooks and the instance state a fixture's stimuli commit, since only `Kernel.Run` may import the
registries. Each reads its input in the runner's wire forms: occurrences, Signal addresses and bindings as stimuli state
them, receivers and publications as population scenarios do.
-/

public section

namespace Kernel.Run

open Lean (Json toJson)

/-- `key`'s member decoded by `decode`, or `none` when it is JSON null. -/
def nullableAt {α : Type} (json : Json) (key : String) (decode : Json → Except String α) : Except String (Option α) :=
  match json.getObjValD key with
  | .null => pure none
  | value => some <$> decode value

def signalAddressJson (address : SignalAddress) : Json := Json.mkObj (Codec.signalAddressToJson address)

/-- An `issuer` member when there is one: absent for an unauthenticated call, so a fixture without one reads as before. -/
def issuerMember (issuer : Option Issuer) : Json :=
  Json.mkObj (issuer.map fun issuer => ("issuer", Codec.issuerToJson issuer)).toList

/-- A Signal emission: `{address, variables, businessKey, origin, emitter, issuer?}`, `businessKey`, `origin` and
`emitter` nullable, an absent `issuer` an unauthenticated one. -/
def emissionFromJson (json : Json) : Except String Population.Emission := do
  pure { address := ← Codec.signalAddressFromJson (← json.getObjVal? "address")
         variables := ← Codec.bindingsAt json "variables"
         businessKey := ← nullableAt json "businessKey" (·.getStr?)
         origin := ← nullableAt json "origin" Codec.occurrenceFromJson
         emitter := ← nullableAt json "emitter" (·.getStr?)
         issuer := ← Codec.optionalIssuer json }

def emissionJson (emission : Population.Emission) : Json :=
  Json.mkObj [("address", signalAddressJson emission.address), ("variables", Codec.bindingsToJson emission.variables),
    ("businessKey", nullable emission.businessKey Json.str), ("origin", nullable emission.origin referenceJson),
    ("emitter", nullable emission.emitter Json.str)] |>.mergeObj (issuerMember emission.issuer)

/-- A Signal an instance threw: `{address, variables, businessKey, origin, issuer?}`, `businessKey` nullable, an absent
`issuer` an unauthenticated one. -/
def intentFromJson (json : Json) : Except String BroadcastIntent := do
  pure { address := ← Codec.signalAddressFromJson (← json.getObjVal? "address")
         variables := ← Codec.bindingsAt json "variables"
         businessKey := ← nullableAt json "businessKey" (·.getStr?)
         origin := (← Codec.occurrenceFromJson (← json.getObjVal? "origin")).toName
         issuer := ← Codec.optionalIssuer json }

def intentJson (intent : BroadcastIntent) : Json :=
  Json.mkObj [("address", signalAddressJson intent.address), ("variables", Codec.bindingsToJson intent.variables),
    ("businessKey", nullable intent.businessKey Json.str), ("origin", referenceJson intent.origin.toRef)] |>.mergeObj
    (issuerMember intent.issuer)

/-- Work a fan-out still has: `{receiver, emission}` (`emission` nullable for a root receiver) or `{intent, emitter}`. -/
def pendingFromJson (json : Json) : Except String Population.Pending := do
  match json.getObjValD "intent" with
  | .null => pure (.receiver (← nullableAt json "emission" emissionFromJson) (← receiverFromJson (← json.getObjVal? "receiver")))
  | intent => pure (.intent (← json.getObjValAs? String "emitter") (← intentFromJson intent))

/-- A failure by the outcome name and code `failureFields` writes, which carry no cause. -/
def failureFromJson (json : Json) : Except String RecordedFailure := do
  let code ← json.getObjValAs? String "code"
  match ← json.getObjValAs? String "outcome" with
  | "rejected" => pure (.rejected code)
  | "rolledBack" => pure (.rolledBack code)
  | "semanticFailure" => pure (.semanticFailure () code)
  | "unsupported" => pure (.unsupported code)
  | other => throw s!"unknown failure outcome {other}"

/-- A fan-out entry in the form `fanOutEntryJson` writes. -/
def fanOutEntryFromJson (json : Json) : Except String Population.FanOutEntry := do
  match ← json.getObjValAs? String "kind" with
  | "delivered" => .delivered <$> Codec.occurrenceFromJson (← json.getObjVal? "target")
  | "skipped" => .skipped <$> Codec.occurrenceFromJson (← json.getObjVal? "target")
  | "started" => pure (.started (← json.getObjValAs? String "instanceId") (← json.getObjValAs? Nat "deploymentId")
      (← json.getObjValAs? Nat "version") (← json.getObjValAs? String "startEvent"))
  | "failed" => pure (.failed (← receiverFromJson (← json.getObjVal? "target")) (← failureFromJson json))
  | other => throw s!"unknown fan-out entry kind {other}"

def fanOutNextJson : Population.FanOutNext → Json
  | .reach receiver emission =>
    Json.mkObj [("kind", "reach"), ("receiver", receiverJson receiver), ("emission", nullable emission emissionJson)]
  | .snapshot intent emission => Json.mkObj [("kind", "snapshot"), ("intent", intentJson intent), ("emission", emissionJson emission)]
  | .done entries => Json.mkObj [("kind", "done"), ("entries", Json.arr (entries.map fanOutEntryJson).toArray)]

/-- One step of a fan-out script over `machine`: the machine after it and the step's answer. -/
def fanOutOp (machine : Population.FanOutMachine) (op : Json) : Except String (Population.FanOutMachine × Json) := do
  match ← op.getObjValAs? String "op" with
  | "next" => pure (machine, fanOutNextJson (Population.fanOutNext machine))
  | "pass" => pure (Population.fanOutPass machine, Json.null)
  | "record" =>
    let intents ← (← op.getObjValAs? (Array Json) "intents").toList.mapM intentFromJson
    pure (Population.fanOutRecord machine (← fanOutEntryFromJson (← op.getObjVal? "entry")) intents
      (← op.getObjValAs? String "emitter"), Json.null)
  | "snapshot" =>
    let receivers ← (← op.getObjValAs? (Array Json) "receivers").toList.mapM receiverFromJson
    let order ← nullableAt op "order" fun json => do (← json.getArr?).toList.mapM receiverFromJson
    pure <| match Population.fanOutSnapshot machine receivers order with
      | .ok next => (next, Json.mkObj [("ok", Json.bool true)])
      | .error code => (machine, Json.mkObj [("error", Json.str code)])
  | other => throw s!"fixture-fan-out-op-unknown: {other}"

/-- The answers of a fan-out script: a machine begun as `input` states, then each of its `ops` in turn. -/
def fanOutScript (input : Json) : Except String Json := do
  let root ← (← input.getObjValAs? (Array Json) "root").toList.mapM pendingFromJson
  let machine := Population.fanOutBegin (← input.getObjValAs? String "commandId") root (← input.getObjValAs? Nat "budget")
  let (_, answers) ← (← input.getObjValAs? (Array Json) "ops").toList.foldlM (init := (machine, ([] : List Json)))
    fun (machine, answers) op => do
      let (next, answer) ← fanOutOp machine op
      pure (next, answers ++ [answer])
  pure (Json.arr answers.toArray)

/-- `linearizeReceivers` over `{waiting: [{processInstanceId, occurrences}], starts: [{deploymentId, receivers}]}`. -/
def linearizedAnswer (input : Json) : Except String Json := do
  let waiting ← (← input.getObjValAs? (Array Json) "waiting").toList.mapM fun entry => do
    pure (← entry.getObjValAs? String "processInstanceId",
      ← (← entry.getObjValAs? (Array Json) "occurrences").toList.mapM Codec.occurrenceFromJson)
  let starts ← (← input.getObjValAs? (Array Json) "starts").toList.mapM fun entry => do
    pure (← entry.getObjValAs? Nat "deploymentId", ← (← entry.getObjValAs? (Array Json) "receivers").toList.mapM receiverFromJson)
  pure (Json.arr ((Population.linearizeReceivers waiting starts).map receiverJson).toArray)

/-- `signalReceiversOf` an instance's state for `{address, emitter}`, `emitter` nullable. -/
def signalReceiversAnswer (program : Program) (state : State) (input : Json) : Except String Json := do
  let address ← Codec.signalAddressFromJson (← input.getObjVal? "address")
  let emitter ← nullableAt input "emitter" (·.getStr?)
  pure (Json.arr ((Population.signalReceiversOf program state address emitter).map referenceJson).toArray)

/-- Each of `targets` reached in turn with the broadcast `{address, variables, atMs, issuer?}`, a committed reach advancing the
state: `{skipped: true}`, `{outcome: "committed"}` or the failure's `{outcome, code}`. -/
def reachAnswers (hooks : Hooks) (program : Program) (state : State) (input : Json) : Except String Json := do
  let address ← Codec.signalAddressFromJson (← input.getObjVal? "address")
  let variables ← Codec.bindingsAt input "variables"
  let atMs ← input.getObjValAs? Nat "atMs"
  let issuer ← Codec.optionalIssuer input
  let targets ← (← input.getObjValAs? (Array Json) "targets").toList.mapM Codec.occurrenceFromJson
  let (_, answers) ← targets.foldlM (init := (state, ([] : List Json))) fun (state, answers) target =>
    match Population.reachOccurrence hooks program state address variables issuer target atMs with
    | .skipped => pure (state, answers ++ [Json.mkObj [("skipped", Json.bool true)]])
    | .stepped (.ok next) => pure (next, answers ++ [Json.mkObj [("outcome", "committed")]])
    | .stepped (.error failure) => do pure (state, answers ++ [Json.mkObj (failureFields (← failure.recorded))])
  pure (Json.arr answers.toArray)

/-- `hooks` with a writer that holds the bindings `transients` for the transaction alone (`Writer.transients`), which no
input reaches yet (R-41). -/
def transientHooks (hooks : Hooks) (input : Json) : Except String Hooks := do
  let textOf := fun (binding : String × Value) => (Codec.bindingsToJson [binding]).compress
  let marked := (← Codec.bindingsAt input "transients").map textOf
  pure (hooks.marking fun writes writer =>
    { writer with transients := (writes.filter fun binding => marked.contains (textOf binding)).map (·.1) })

/-- What a step left, one under `transientHooks` too: the instance root's variables, the names the journal's writes set and the
open elements, or the failure's `{outcome, code}`. -/
def transientWritesAnswer : Outcome → Except String Json
  | .ok next => pure (Json.mkObj [("variables", Codec.bindingsToJson (next.ownVariables State.root)),
      ("writes", toJson (next.journal.flatMap (·.writes.map (·.name)))),
      ("open", toJson (next.openItems.toList.map (·.2.element.value)))])
  | .error failure => do pure (Json.mkObj (failureFields (← failure.recorded)))

/-- `messageReceivers` of an instance's state for a `publication`: each reached occurrence with its channel, or the
refusal's `{outcome, code}`. -/
def messageReceiversAnswer (hooks : Hooks) (program : Program) (state : State) (input : Json) : Except String Json := do
  let publication ← publicationFromJson (← input.getObjVal? "publication")
  match Population.messageReceivers hooks program state publication with
    | .ok receivers => pure (Json.arr (receivers.map fun (ref, channel) =>
      Json.mkObj [("occurrence", referenceJson ref), ("channel", Codec.channelToJson channel)]).toArray)
    | .error failure => do pure (Json.mkObj (failureFields (← failure.recorded)))

/-- `publish` of a `publication` at time 0 over instances in `states`, all of the one deployment of `program`: its
resolution. -/
def publishAnswer (hooks : Hooks) (program : Program) (states : List State) (input : Json) : Except String Json := do
  let publication ← publicationFromJson (← input.getObjVal? "publication")
  let key := (Population.deploymentSummary program).key
  let deployment : Population.Deployment :=
    { deploymentId := 1, definitionRef := key, key, versions := [(key, 1)], deployedAtMs := 0, program
      ref := { sourceId := key, sourceSha256 := key, overlay := none, profile := key } }
  let (_, resolution, _) ← Population.publish hooks [deployment] (states.map fun state => { deployment, state }) 0 publication
  pure (resolutionJson resolution)

/-- `messageStartCandidates` of a program for the address of a `publication`: each start with its channel. -/
def startCandidatesAnswer (program : Program) (input : Json) : Except String Json := do
  let publication ← publicationFromJson (← input.getObjVal? "publication")
  pure (Json.arr ((Population.messageStartCandidates program publication.message).map fun (startEvent, channel) =>
    Json.mkObj [("startEvent", Json.str startEvent.value), ("channel", Codec.channelToJson channel)]).toArray)

/-- `conditionalStartVerdict` over a Conditional start input `{instanceId, startEvent, variables, businessKey, atMs}`:
`{holds}` or the failure's `{outcome, code}`. -/
def conditionalVerdictAnswer (hooks : Hooks) (program : Program) (input : Json) : Except String Json := do
  let start : StartInput := {
    instanceId := ← input.getObjValAs? String "instanceId", startEvent := some ⟨← input.getObjValAs? String "startEvent"⟩
    variables := ← Codec.bindingsAt input "variables", trigger := .condition
    businessKey := ← nullableAt input "businessKey" (·.getStr?), atMs := some (← input.getObjValAs? Nat "atMs") }
  match Population.conditionalStartVerdict hooks program start with
    | .ok holds => pure (Json.mkObj [("holds", Json.bool holds)])
    | .error failure => do pure (Json.mkObj (failureFields (← failure.recorded)))

/-- The part of `registry` a host that keeps its keys apart reads for `keys` and the Message start `names`
(`CompactRegistry.project`), its lists reversed, since such a host assembles it in no particular order. -/
def projectedPart (registry : Population.CompactRegistry) (keys names : List String) : Population.CompactRegistry :=
  let part := registry.project keys names
  { part with counts := part.counts.reverse, current := part.current.reverse }

/-- `timerStartCheck` over the compact registry of each program's summary registered as `registry` states it (`{deploymentId, versions,
deployedAtMs}`, in program order), for each of `checks` (`{deploymentId, startEvent, dueMs, atMs, consumed}`); when
`projected`, over only the part a host keeping its keys apart reads for the named deployment's key (`projectedPart`). -/
def timerChecks (programs : List Program) (input : Json) : Except String Json := do
  let projected := (← nullableAt input "projected" Json.getBool?).getD false
  let entries ← input.getObjValAs? (Array Json) "registry"
  unless entries.size == programs.length do throw "fixture-deployment-count"
  let registry ← (programs.zip entries.toList).mapM fun (program, entry) => do
    pure { Population.deploymentSummary program with
      deploymentId := ← entry.getObjValAs? Nat "deploymentId", versions := ← entry.getObjValAs? (List (String × Nat)) "versions"
      deployedAtMs := ← entry.getObjValAs? Nat "deployedAtMs" }
  let answers ← (← input.getObjValAs? (Array Json) "checks").toList.mapM fun check => do
    let deploymentId ← check.getObjValAs? Nat "deploymentId"
    let named := registry.find? (·.deploymentId == deploymentId)
    let full := Population.CompactRegistry.of registry
    let read := if projected then projectedPart full (named.map (·.key)).toList [] else full
    pure (nullable (Population.timerStartCheck read named (← check.getObjValAs? String "startEvent") (← check.getObjValAs? Nat "dueMs") (← check.getObjValAs? Nat "atMs")
      (← check.getObjValAs? Bool "consumed")) Json.str)
  pure (Json.arr answers.toArray)

/-- The identity of an instance a population start creates, `startedInstanceId`, or `cascadeInstanceId` when
`emitter`, the throw's occurrence, is not null. -/
def instanceIdAnswer (input : Json) : Except String Json := do
  let commandId ← input.getObjValAs? String "commandId"
  let deploymentId ← input.getObjValAs? Nat "deploymentId"
  let startEvent ← input.getObjValAs? String "startEvent"
  pure <| Json.str <| match ← nullableAt input "emitter" Codec.occurrenceFromJson with
    | some emitter => Population.cascadeInstanceId commandId deploymentId startEvent emitter
    | none => Population.startedInstanceId commandId deploymentId startEvent

/-- The digest a long started instance's name carries, of the text `text` (`Population.sha256`). -/
def nameDigestAnswer (input : Json) : Except String Json := do
  pure (Json.str (Population.sha256 (← input.getObjValAs? String "text")))

/-- The keys of fixed listener holders that cover every form a key writes: each unit root and step, a fresh and a
committed issue, every role, a called instance, every holder, every event, and texts whose UTF-8 and UTF-16 lengths
differ or that hold the encoding's own delimiters (`ListenerHolder.listenerKey`). The TypeScript fixture builds the same
holders, so the unit pairing holds the two encodings equal, and its test pins each key's text and that no two coincide. -/
def listenerKeysAnswer : Json :=
  let segment : CommittedSegment := { element := ⟨"Sub"⟩, ordinal := 1 }
  let committed : CommittedOccurrence := { scope := [segment], element := ⟨"T"⟩, ordinal := 3 }
  let roots : List UnitRoot := [.seed, .input, .idle [segment], .offer committed 2, .finish [segment] ⟨"MI"⟩ 4,
    .ready [segment] none 5, .ready [] (some committed) 6]
  let input := UnitKey.ofRoot .input
  let steps : List UnitStep := [.signal 1, .token 2, .idle 3, .offer 4 5, .finish 6 7, .ready 8 9]
  let deep := (input.push (.signal 0)).push (.token 2)
  let units := roots.map UnitKey.ofRoot ++ steps.map input.push ++ [deep]
  let name (process : InstanceName) (element : String) (activation : Issue) (role : ActivationRole) : OccurrenceName :=
    { processInstanceId := process, element := ⟨element⟩, activation, role }
  let called : InstanceName := .called (.named "I") ⟨"Call"⟩ (.fresh deep 1)
  let plain := ListenerHolder.occurrence (name (.named "I") "T" 3 .element)
  let holders : List ListenerHolder :=
    [plain, .occurrence (name (.named "I") "T" 3 .multiInstanceBody), .occurrence (name (.named "I") "T" 3 .job),
      .occurrence (name (.named "I") "T;1" 3 .element), .occurrence (name (.named "I") "T" 13 .element),
      .occurrence (name (.named "I1:T") "" 3 .element), .occurrence (name (.named "é") "𝔘" 3 .element),
      .occurrence (name called "T" (.fresh deep 2) .element), .process (.named "I"), .process called,
      .taken (name (.named "I") "T" 3 .element) ⟨"F"⟩, .taken (name (.named "I") "T" 3 .element) ⟨"F;1"⟩] ++
    units.map fun unit => .occurrence (name (.named "I") "T" (.fresh unit 0) .element)
  let keys := [plain.listenerKey (ListenerEvent.end false) 0, plain.listenerKey (ListenerEvent.end true) 0, plain.listenerKey .take 0,
    plain.listenerKey .start 12] ++
    holders.map (·.listenerKey .start 0)
  Json.arr (keys.map Json.str).toArray

end Kernel.Run
