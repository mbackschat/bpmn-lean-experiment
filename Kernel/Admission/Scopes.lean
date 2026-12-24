module

public import Kernel.IL.Types
public import Kernel.IL.Paths

/-! # Admission of Scopes and scope membership. A refusal carries a stable code. -/

public section

namespace Kernel.Admission.Scopes

/-- Whether the Activity is begun by its parent Scope's implicit start. -/
def implicitChild (program : Program) (header : Header) : Bool :=
  match header.parent with
  | none => false
  | some parent =>
    let children := program.children (some parent)
    !children.any (·.start?.isSome) && children.any fun child => child.header.id == header.id && child.beginsImplicitly

/-- A Scope without a none start Event begins its Activities without incoming flow; a Gateway or Event without one would
also begin (§13.3.4), which the kernel has no token for. One with neither a start Event nor a child to begin, as an empty
one, has no entry the clause defines, and `Kernel.Feature.Scopes.behaveSubProcess` begins none
(`scope-without-start-event`). -/
def implicitStart (program : Program) (header : Header) : Option String :=
  let children := program.children (some header.id)
  if children.any (·.start?.isSome) then none
  else if !children.any (·.beginsImplicitly) ||
      children.any fun child => child.beginsImplicitly && child.activity?.isNone && child.scope?.isNone then
    some "scope.implicitStart"
  else none

/-- The Transaction a Scope is, `none` for any other Scope. -/
def transaction? (payload : ScopePayload) : Option TransactionScope :=
  match payload.kind with
  | .transaction record => some record
  | .embedded => none
  | .eventSubProcess _ _ => none

/-- The start subscription of an Event Sub-Process and the `isInterrupting` its start declares, `none` for any other
Scope; whether it interrupts is `Kernel.AdmissionRegistry.eventSubProcessReading?`'s. -/
def eventSubProcess? (payload : ScopePayload) : Option (Subscription × Bool) :=
  match payload.kind with
  | .eventSubProcess start interrupting => some (start, interrupting)
  | .embedded => none
  | .transaction _ => none

/-- A start Event in an embedded Sub-Process or a Transaction waits for nothing: BPMN 2.0.2 Table 10.85 gives a
Sub-Process only a None start, and pinned CIB refuses every trigger there (`BpmnParse.java:1154-1176`). An Event
Sub-Process's start is its trigger. -/
def subProcessStart (program : Program) (header : Header) (payload : StartPayload) : Option String :=
  let plainScope (parent : ElementId) : Bool :=
    (program.element? parent).any fun element => element.scope?.any fun (_, scope) => (eventSubProcess? scope).isNone
  if payload.subscription.isSome && header.parent.any plainScope then some "start.subProcessTrigger" else none

/-- No Sequence Flow enters or leaves an Event Sub-Process (BPMN 2.0.2 §10.3.5, "MUST NOT have any incoming or outgoing
Sequence Flows"), as pinned CIB refuses at parse (`BpmnParse.java:4351-4356`). -/
def eventSubProcessFlow (program : Program) (flow : Flow) : Option String :=
  let handler (id : ElementId) : Bool :=
    (program.element? id).any fun element => element.scope?.any fun (_, payload) => (eventSubProcess? payload).isSome
  if handler flow.source || handler flow.target then some "flow.eventSubProcess" else none

/-- The kernel runs a Transaction's compensate method (BPMN 2.0.2 Table 10.21); `compatibilityAsCompensate` runs the BPMN
1.1 compatibility methods `##Store` and `##Image` as it, as CIB, which reads no method (`BpmnParse.java:3902-3915`,
CIB-INT-0039). A protocol URI names a protocol-controlled Transaction, which PC-TX-01 excludes under every profile. -/
def transaction (methods : TransactionMethods) (payload : ScopePayload) : Option String :=
  (transaction? payload).bind fun record =>
    match record.method, methods with
    | .compensate, _ => none
    | .store, .compatibilityAsCompensate => none
    | .image, .compatibilityAsCompensate => none
    | .store, .compensateOnly => some "scope.transaction.method"
    | .image, .compensateOnly => some "scope.transaction.method"
    | .other _, _ => some "scope.transaction.method"

def isTransaction (payload : ScopePayload) : Bool :=
  (transaction? payload).isSome

/-- An Event Sub-Process is outside normal flow (BPMN 2.0.2 §10.3.5); a boundary on it would lead its exception flow
into the parent's normal flow, which §13.5.4 does not give. -/
def eventSubProcessBoundary (payload : ScopePayload) : Option String :=
  if (eventSubProcess? payload).isSome && !payload.envelope.boundaries.isEmpty then some "scope.eventSubProcess.boundary"
  else none

/-- `camunda:inputOutput` is a CIB extension BPMN 2.0.2 does not define, and CIB refuses it on an Event Sub-Process at
deployment whatever it holds (`BpmnParse.java:4837-4840`), so the kernel refuses its parameters there under every
profile (CIB-LIM-0059). The reader carries them as `ioParameter` mappings and their input targets as locals. -/
def eventSubProcessIoParameter (payload : ScopePayload) : Option String :=
  let mappings := payload.envelope.inputs ++ payload.envelope.outputs
  if (eventSubProcess? payload).isSome &&
      (mappings.any (·.dialect == .ioParameter) || !payload.localVariables.isEmpty) then
    some "scope.eventSubProcess.ioParameter"
  else none

/-- Under `ScopeStart.required` (CIB-LIM-0024) an embedded Sub-Process or Transaction holds a start Event: CIB refuses
deploying a Sub-Process without one (`BpmnParse.java:967-968`) and fails entering such a Transaction, which has no
initial activity (`SubProcessActivityBehavior.java:41-43`). An Event Sub-Process always holds its triggering start.
Under `ScopeStart.implicit` such a Scope begins its Activities without incoming flow (§13.3.4) unless it holds an End
Event: "If there is an End Event, then there MUST be at least one Start Event" at each process level (§10.5.2,
`BPMN-2.0.2.md:7302`, `:7294`), so that form is refused as `scope.endWithoutStart`. -/
def withoutStart (program : Program) (header : Header) (payload : ScopePayload) : Option String :=
  let children := program.children (some header.id)
  if (eventSubProcess? payload).isSome || children.any (·.start?.isSome) then none
  else
    match program.options.scopeStart with
    | .required => some "scope.withoutStart"
    | .implicit =>
      if children.any (·.event?.any fun (_, event) => event.placement == .finish) then some "scope.endWithoutStart"
      else none

/-- A local variable is declared by an input mapping; a declared local without one has no initial value the
kernel could choose. An embedded Sub-Process or Transaction may loop, which `Kernel.Admission.MultiInstance` admits
(PC-MI-04 to PC-MI-06, PC-TX-03); a looping Event Sub-Process, which CIB deploys inert (it never enters the body its triggers are declared on), is
refused under every profile (CIB-LIM-0174). -/
def scope (program : Program) (header : Header) (payload : ScopePayload) : Option String :=
  let declared := payload.envelope.inputs.map (·.target)
  if payload.envelope.multiInstance.isSome && (eventSubProcess? payload).isSome then
    some "scope.multiInstance"
  else if payload.localVariables.any (!declared.contains ·) then some "scope.localVariableWithoutInput"
  else
    eventSubProcessBoundary payload <|> eventSubProcessIoParameter payload <|>
      transaction program.options.transactionMethods payload <|> withoutStart program header payload <|>
      implicitStart program header

/-- Whether the parent chain from `parent` reaches the process level within `fuel` Scopes, each an element of the
program. A chain that runs out of fuel, or names no element, answers false: the check fails closed. -/
def rooted (program : Program) : Nat → Option ElementId → Bool
  | _, none => true
  | 0, some _ => false
  | fuel + 1, some id => (program.element? id).any fun element => rooted program fuel element.header.parent

/-- Every parent is a Scope that lists the element as a child, every child a Scope lists, an element or a boundary of
one, sits in that Scope, and a called process lists only process-level children that no other called process lists: an
element outside its parent's list, or listed by a Scope it does not sit in, would be begun or cleared by one owner and
not the other, and a child two processes list would run in the first that lists it (`Program.processOf`), breaking
`Laws.IL.ReferencesPlaced.processChildren` for the second. No list repeats a child, which would be begun or opened once
per entry (`State.childrenOf`). Every parent chain reaches the process level within
fewer elements than the program holds (`rooted`): a chain longer than that repeats an element, a parent cycle no source
reads to, which Scopes listing each other would otherwise pass, and on which every reader that climbs a parent chain on
a fuel bound of the element count would answer for a chain cut short (`Kernel.Laws.Admission.Scopes`). Where a
compensation handler sits is `Kernel.Admission.Flow.handlerReference`. -/
def membership (program : Program) : Option String :=
  let parentOf (id : ElementId) : Option (Option ElementId) :=
    match program.element? id with
    | some element => some element.header.parent
    | none => (program.boundary? id).map (·.1.header.parent)
  let member (element : Element) : Bool :=
    element.header.parent.all fun parent =>
      ((program.element? parent).bind (·.scope?)).any (·.2.children.contains element.header.id)
  let distinct (children : List ElementId) : Bool := children.all (children.count · == 1)
  let lists (element : Element) : Bool :=
    element.scope?.all fun (header, payload) =>
      distinct payload.children && payload.children.all fun child => parentOf child == some (some header.id)
  let called (process : CalledProcess) : Bool :=
    distinct process.children && process.children.all fun child => parentOf child == some none
  let shared : Bool := program.processes.zipIdx.any fun (process, index) =>
    program.processes.zipIdx.any fun (other, otherIndex) => index != otherIndex && process.children.any other.children.contains
  let acyclic := program.elements.all fun element => rooted program (program.elements.length - 1) element.header.parent
  if program.elements.all member && program.elements.all lists && program.processes.all called && !shared && acyclic then
    none
  else some "il.reference"

/-- The levels whose records a throw in `level` takes, `none` a process level: its own and those outward through Event
Sub-Processes, up to the first level of another kind (COMPENSATION-SEMANTICS-SPEC I2). A Compensation Event Sub-Process
ends the walk: it is its Scope's own handler, whose throws compensate what the Scope kept (§10.7.1). -/
def reachedFrom (program : Program) : Nat → Option ElementId → List (Option ElementId)
  | 0, _ => []
  | _, none => [none]
  | fuel + 1, some id =>
    some id :: match (program.element? id).bind (·.scope?) with
      | some (header, payload) =>
        if (eventSubProcess? payload).any (!·.1.trigger.isCompensation) then reachedFrom program fuel header.parent else []
      | none => []

/-- When a Sub-Process completes, the records retained in it pass to its compensation handler or, without one, to its
parent (BPMN 2.0.2 §13.5.5); that implicit compensation is contradictory while BPMN21-403 is open. A subject is refused
when the Scope retaining it hands its records to the parent occurrence, whose records a throw that begins compensation
takes (`reachedFrom`), unless `ImplicitCompensation.everySubProcess` keeps them there as the Scope's group
(CIB-INT-0036). A throw inside the retaining Scope itself, an Event Sub-Process, finds them only in a later occurrence,
which one that interrupts (`interrupts`) never has. A Scope with a handler keeps them for that handler, whose own throws
compensate them recursively (§10.7.1). `throws` lists the throws that begin compensation handlers: Compensation throws
and Cancel Ends, which compensate their Transaction (§10.5.5 Cancel Event;
`Kernel.Admission.Propagation.throwReading`). -/
def handOn (program : Program) (interrupts : ScopePayload → Bool) (throws : List Element) :
    Nat → Option ElementId → Option String
  | 0, _ => none
  | _, none => none
  | fuel + 1, some scope =>
    match program.element? scope with
    | none => none
    | some retaining =>
      match (retaining.envelope?.map (·.compensationHandlers)).getD [] with
      | [] =>
        match program.options.implicitCompensation with
        | .refused =>
          let once := retaining.scope?.any fun (_, payload) => interrupts payload
          let takes (thrower : Element) : Bool :=
            let levels := reachedFrom program (program.elements.length + 1) thrower.header.parent
            levels.contains retaining.header.parent && !(once && levels.contains (some scope))
          if throws.any takes then some "compensation.implicit"
          else handOn program interrupts throws fuel retaining.header.parent
        | .everySubProcess => handOn program interrupts throws fuel retaining.header.parent
      | _ => none

def nestedCompensation (program : Program) (interrupts : ScopePayload → Bool) (throws : List Element) (header : Header)
    (envelope : Envelope) : Option String :=
  if !envelope.compensationHandlers.isEmpty then handOn program interrupts throws (program.elements.length + 1) header.parent
  else none

/-- BPMN 2.0.2 §13.5.5: "If a Sub-Process A has a boundary Event connected to Activity B, then compensation of B MUST be
performed before compensation of A if that particular Event occurred." Compensation orders B's handler first whenever a
path (`flowReaches`) leads from a boundary of A to B, but B's record shows only that B completed, so it shows the Event
occurred only when every path into B starts at a boundary of A. A path's origin is the element or boundary Event it
starts at, one that `transits` does not pass; a compensable B whose origins include a boundary of a compensable A and
anything else is refused, since its record cannot show which arrival it stems from. -/
def boundaryDependency (program : Program) (header : Header) (envelope : Envelope) : Option String :=
  let origins := (program.elements.flatMap fun element =>
      element.header.id :: ((element.envelope?.map fun envelope => envelope.boundaries.map (·.id)).getD [])).filter
    fun id => !transits program id && flowReaches program [id] header.id
  let hosts := origins.map fun origin => (program.boundary? origin).map (·.1.header.id)
  let compensable (host : ElementId) : Bool :=
    ((program.element? host).bind (·.envelope?)).any fun hostEnvelope => !hostEnvelope.compensationHandlers.isEmpty
  if !envelope.compensationHandlers.isEmpty &&
      hosts.any fun host => host.any compensable && hosts.any (· != host) then
    some "compensation.dependency.boundary"
  else none

end Kernel.Admission.Scopes
