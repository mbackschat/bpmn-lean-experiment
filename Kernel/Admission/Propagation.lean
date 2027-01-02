module

public import Kernel.IL.Types
public import Kernel.IL.Values

/-! # Admission of throw Events. A refusal carries a stable code. -/

public section

namespace Kernel.Admission.Propagation

/-- Where a Compensation throw's `activityRef` names an element: at the throw's own level or, from inside a Compensation
Event Sub-Process, at its parent's level, where BPMN 2.0.2 Tables 10.88 and 10.89 make it visible; at the parent's level
of another kind of Event Sub-Process; or elsewhere. -/
inductive ReferenceLevel where
  | visible
  | eventSubProcessParent
  | elsewhere
  deriving DecidableEq

/-- The element a Compensation throw names: where it lies, and whether it is an Activity. -/
structure Reference where
  level : ReferenceLevel
  activity : Bool

/-- What a throw's admission asks of its site, which the registry fills from the other admissions at that site: a
Signal address's refusal (`Kernel.Admission.Subscriptions.signalAddress`, the one rule catches, starts and throws
share), an Events-level expression's refused as the given code, its mappings' refusal, a delegate token's
(`Kernel.Admission.Work.delegateRoot`, CIB-LIM-0017), where a Compensation throw's reference lies, and the throwing
Event's envelope, whose parameters and continuations a Message throw refuses as its own. -/
structure ThrowSite where
  signalAddress : Option QName → Option ValueSource → Option String := fun _ _ => none
  eventsExpression : String → Expression → Option String := fun _ _ => none
  mappings : List Mapping → Option String := fun _ => none
  delegateRoot : Option String → Option String := fun _ => none
  literal : Value → Option String := fun _ => none
  reference : ElementId → Reference := fun _ => { level := .elsewhere, activity := false }
  envelope : EventEnvelope := {}

/-- A CIB business key expression: a literal inside the value domain (a non-String one is CIB's failed cast, which rolls
back), else read at the Events level. -/
def businessKey (site : ThrowSite) : Expression → Option String
  | .literal value => site.literal value
  | other => site.eventsExpression "throw.signal.businessKey" other

/-- A Signal throw (PC-SIGNAL-01). The `camunda:in` copies and business key are CIB's (CIB-EXT-0040), admitted with
the Signal payload CIB installs (`SignalPayload.variables`), refused without it, since BPMN 2.0.2 §10.5.1 fills a
Signal from the throw's Data Input alone. Refused under every profile: `camunda:async`, whose delivery runs in
separate jobs; `local="true"`, whose locals depend on CIB's execution tree; and Data Input Associations, which CIB
never executes. -/
def signalThrow (options : ProfileOptions) (site : ThrowSite) (record : SignalThrow) : Option String :=
  if record.asynchronous then some "throw.signal.asynchronous"
  else if (allVariables record.payload).any id then some "throw.signal.localVariables"
  else if (copiedMappings record.payload).any (·.dialect == .dataAssociation) then some "throw.signal.dataInput"
  else
    let carried := match options.signalPayload with
      | .none =>
        if !record.payload.isEmpty then some "throw.signal.payload"
        else if record.businessKey.isSome then some "throw.signal.businessKey"
        else none
      | .variables => none
    carried <|> site.signalAddress record.signalRef record.name <|> site.mappings (copiedMappings record.payload) <|>
      record.businessKey.bind (businessKey site)

/-- A Message throw (PC-MESSAGE-09). BPMN 2.0.2 Tables 10.88 and 10.89 send a Message and name no transport, so the
standards profile refuses it bound, by a CIB handler attribute, or unbound, where passing on would drop the send;
`MessageThrowForms.cibForms` runs both of CIB's forms (CIB-EXT-0039, CIB-INT-0027). Its Data Input Associations are
refused under every profile: CIB never executes them. CIB resolves a bound throw's delegate token as a Service
Task's, so a declared name equal to it is refused as one (CIB-LIM-0017), and a token no binding matched, which the reader
carries as an empty operation, as an unbound Service Task is (CIB-LIM-0051). What else CIB would run for it, a declared
implementation other than a delegate expression, a result variable, parameters, an asynchronous continuation or a field
injection (`BpmnParse.java:1643-1653`, `3174-3184`), is refused first under every profile, as CIB's runs are not modeled;
its listeners are its Event's (`Kernel.Admission.Listeners`). A `camunda:connector` on its definition, which CIB runs as a
Service Task's (R-39), is refused before any of them (`throw.message.connector`). -/
def messageThrow (options : ProfileOptions) (site : ThrowSite) (record : MessageThrow) : Option String :=
  if record.connector.isSome then some "throw.message.connector"
  else if record.implementation.isSome then some "throw.message.implementation"
  else if record.resultVariable.isSome then some "throw.message.resultVariable"
  else if !(site.envelope.inputs.isEmpty && site.envelope.outputs.isEmpty) then some "throw.message.ioMapping"
  else if site.envelope.asyncBefore || site.envelope.asyncAfter then some "throw.message.asynchronous"
  else if !record.fields.isEmpty then some "throw.message.field"
  else if !record.payload.isEmpty then some "throw.message.payload"
  else match options.messageThrowForms, record.binding with
    | .refused, some _ => some "throw.message.bound"
    | .refused, none => some "throw.message.unbound"
    | .cibForms, some binding =>
      if binding.protocol.isEmpty || binding.operation.isEmpty ||
          (record.keyed && options.implementationKeys == .refused) then some "throw.message.unboundImplementation"
      else site.delegateRoot record.delegateRoot
    | .cibForms, none => site.delegateRoot record.delegateRoot

/-- A Compensation throw's `activityRef` names an Activity visible from the throw (BPMN 2.0.2 §10.7.2, Table 10.94,
Tables 10.88 and 10.89). CIB resolves it from any Event Sub-Process at the parent's level (CIB-EXT-0047), which
`CompensationReferenceScope.eventSubProcessParent` admits, and deploys a reference to a non-Activity of the level, which
compensates nothing (CIB-EXT-0046); every other reference CIB refuses at deployment (`BpmnParse.java:1695-1720`). -/
def compensationReference (options : ProfileOptions) (reference : Reference) : Option String :=
  let resolved := if reference.activity then none else some "throw.compensation.notActivity"
  match reference.level, options.compensationReferenceScope with
  | .visible, _ => resolved
  | .eventSubProcessParent, .eventSubProcessParent => resolved
  | .eventSubProcessParent, .visible => some "throw.compensation.activityLevel"
  | .elsewhere, _ => some "throw.compensation.activityLevel"

/-- Where a throw sits for a Cancel End: not directly in a Transaction, or directly in one with or without a Cancel
boundary. -/
inductive CancelSite where
  | outside
  | uncaught
  | caught

/-- What a throw is read for besides its refusal: whether its raise may reach a catcher (an Error, Escalation or Cancel,
or a bound Message throw, whose effect may fail with a business Error), whether it begins compensation handlers (a
Compensation throw, or a Cancel End, which compensates its Transaction, §10.3.5), the code of the Error it raises
(`Kernel.Admission.Flow.Reading.errorCode`), whether it raises an Escalation, whether CIB starts its End Event by
interrupting the flow scope, ending every execution there, cancelled, before the Event's own listeners run
(`ActivityStartBehavior.INTERRUPT_FLOW_SCOPE`: a Terminate End's, `BpmnParse.java:3173`, and a Cancel End's, `:3166`),
and the refusal of the throw as an intermediate Event, which BPMN 2.0.2 Table 10.89 gives no Error, Terminate or Cancel
and pinned CIB runs as a None throw (`BpmnParse.java:1670-1673`, CIB-LIM-0063). What its receivers install is `Kernel.writes`'s. -/
structure Thrown where
  refusal : Option String := none
  endOnly : Option String := none
  raises : Bool := false
  compensates : Bool := false
  errorCode : Option (Option String) := none
  escalates : Bool := false
  interruptsFlowScope : Bool := false

/-- The refusal of a definition the BPMN 2.0.2 tables do not list for a throw (`UnlistedThrow`), under every profile:
pinned CIB runs a Timer or Conditional throw, and a Link End Event, as a None throw (`BpmnParse.java:1670-1673`,
`:3211-3213`, CIB-LIM-0065); a Link joins an intermediate throw only in a Multiple one (CIB-LIM-0008). -/
def unlistedThrow : UnlistedThrow → String
  | .timer => "throw.timer"
  | .condition => "throw.condition"
  | .link => "throw.link"

/-- The refusal of a thrown Error whose code is empty under `DeploymentErrors.cibDeployment` (CIB-LIM-0121). -/
def emptyCode (options : ProfileOptions) (code : Option String) : Option String :=
  if code == some "" && options.deploymentErrors == .cibDeployment then some "deployment.throw.error.emptyCode" else none

/-- The refusal of a thrown Error's code or literal message, or an Escalation's code, that as a String leaves the value
domain under `bounds` (`throw.error.textOutsideDomain`, `throw.escalation.codeOutsideDomain`): a catcher's code and
message variables write it (CIB-EXT-0028), and a value outside the domain is never written (`Kernel.Feature.Data.write`),
so the static text is refused here rather than where a catch writes it (CIB-LIM-0198). A code is a name as well, so it
stays within `keyBytes` where a text may be longer. -/
def thrownText (bounds : Bounds) (code : String) (message : Option String) (refusal : String) : Option String :=
  if code.utf8ByteSize ≤ bounds.keyBytes && (code :: message.toList).all (inValueDomain bounds <| .string ·) then none
  else some refusal

/-- `cancelSite` says where the throw sits: a Cancel End is used only within a Transaction Sub-Process (BPMN 2.0.2
§10.3.5, §10.5.5 Cancel Event; `BpmnParse#parseEndEvents` refuses it elsewhere), whose Cancel boundary directs the flow
after the cancellation (§10.3.5); CIB deploys one without the boundary and rolls back the command that reaches it
(CIB-LIM-0043) (PC-TX-02). -/
def throwReading (options : ProfileOptions) (site : ThrowSite) (cancelSite : CancelSite) : Throw → Thrown
  | .none => {}
  -- A thrown Error or Escalation without a code, which BPMN 2.0.2 requires of an executable Process's throw (Tables 8.41,
  -- 8.42): the reader carries none when the reference or its code is absent, and for an empty Escalation code, which
  -- CIB-INT-0097 reads as none. CIB refuses deploying an Error End whose code is empty, which CIB-INT-0097 reads as the
  -- code `""` (`BpmnParse.java:3146-3152`, CIB-LIM-0121).
  | .error record =>
    { raises := true, errorCode := some record.code, endOnly := some "throw.intermediate.error"
      refusal := match record.code, record.message with
        | none, _ => some "throw.error.withoutCode"
        | some _, some (.expression _) => some "throw.error.message"
        | some code, some (.literal message) =>
          emptyCode options record.code <|> thrownText options.bounds code (some message) "throw.error.textOutsideDomain"
        | some code, none => emptyCode options record.code <|> thrownText options.bounds code none "throw.error.textOutsideDomain" }
  | .escalation record =>
    { raises := true, escalates := true, refusal := match record.code with
        | none => some "throw.escalation.withoutCode"
        | some code => thrownText options.bounds code none "throw.escalation.codeOutsideDomain" }
  | .terminate => { endOnly := some "throw.intermediate.terminate", interruptsFlowScope := true }
  | .message record => { refusal := messageThrow options site record, raises := record.binding.isSome }
  | .signal record => { refusal := signalThrow options site record }
  | .compensation record =>
    { compensates := true
      refusal := (record.activity.bind fun target => compensationReference options (site.reference target)) <|>
        if !record.waitForCompletion then some "throw.compensation.asynchronous" else none }
  | .cancel =>
    { raises := true, compensates := true, endOnly := some "throw.intermediate.cancel", interruptsFlowScope := true
      refusal := match cancelSite with
        | .outside => some "throw.cancel.outsideTransaction"
        | .uncaught => some "throw.cancel.uncaught"
        | .caught => none }
  | .unlisted form => { refusal := some (unlistedThrow form) }

/-- A throw's refusal where it sits. An intermediate one is refused first for what only an End Event throws, checked on
every definition of a Multiple throw (BPMN 2.0.2 §10.5.1), its `alternatives` included; then a Multiple throw, of which
pinned CIB keeps one definition (`event.multipleDefinitions`, CIB-LIM-0008) (PC-BASIC-04); then its own refusal. -/
def throwRecord (options : ProfileOptions) (site : ThrowSite) (cancelSite : CancelSite) (placement : Placement)
    (record : Throw) (alternatives : List Throw) : Option String :=
  let endOnly (each : Throw) : Option String :=
    if placement == .intermediate then (throwReading options site cancelSite each).endOnly else none
  (record :: alternatives).findSome? endOnly <|>
    (if alternatives.isEmpty then none else some "event.multipleDefinitions") <|>
    (throwReading options site cancelSite record).refusal

end Kernel.Admission.Propagation
