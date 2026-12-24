module

public import Kernel.IL.Paths
public import Kernel.IL.Types

/-! # Admission of starts, gateways, Links and flow references, and where a token goes next along those flows, which the
order checks of `Kernel.Admission.Flow.Closure` and its readers ask. A refusal carries a stable code. A start's trigger is
admitted by `Kernel.Admission.Subscriptions.start`. -/

public section

namespace Kernel.Admission.Flow

/-- Every entry of `list` is distinct. -/
def distinct {α : Type} [DecidableEq α] (list : List α) : Bool :=
  list.eraseDups.length == list.length

/-! ## References -/

/-- Where an element or boundary sits: its parent Scope, and for a process-level element the called process holding
it by its position among the carried processes (`none` for the root process), since one key names every carried version
of a process (PC-SCOPE-03). A boundary sits where its host does. -/
def place (program : Program) (id : ElementId) : Option (Option ElementId × Option Nat) :=
  let located (element : Element) : Option ElementId × Option Nat :=
    (element.header.parent,
      if element.header.parent.isNone then program.processes.findIdx? (·.children.contains element.header.id) else none)
  match program.element? id with
  | some element => some (located element)
  | none => (program.boundary? id).map fun (host, _) => located host

/-- The flows that leave an element or boundary by its own lists. -/
def leaving (program : Program) (id : ElementId) : List FlowId :=
  match program.element? id with
  | some element => element.outgoing
  | none => ((program.boundary? id).map (·.2.outgoing)).getD []

/-- A flow joins two endpoints of one place, enters no start, and is listed by both. -/
def flowReference (program : Program) (flow : Flow) : Bool :=
  match place program flow.source, program.element? flow.target with
  | some source, some target =>
    some source == place program flow.target && target.start?.isNone &&
      (leaving program flow.source).contains flow.id && target.incoming.contains flow.id
  | _, _ => false

/-- An element's own flow lists name flows that end at, or leave, that element; a boundary's flows leave it. -/
def listReference (program : Program) (element : Element) : Bool :=
  let id := element.header.id
  let ends (flow : FlowId) : Bool := ((program.flow? flow).map (·.target)) == some id
  let leaves (source : ElementId) (flow : FlowId) : Bool := ((program.flow? flow).map (·.source)) == some source
  distinct element.incoming && distinct element.outgoing && element.incoming.all ends &&
    element.outgoing.all (leaves id) &&
    (element.envelope?.all fun envelope =>
      envelope.defaultFlow.all element.outgoing.contains &&
      envelope.boundaries.all fun boundary => distinct boundary.outgoing && boundary.outgoing.all (leaves boundary.id))

/-- An element's compensation handlers name elements. -/
def handlerResolves (program : Program) (element : Element) : Bool :=
  ((element.envelope?.map (·.compensationHandlers)).getD []).all fun id => (program.element? id).isSome

/-- An element's compensation handlers are elements in its own place, as the handler its compensation boundary's
Association names is, or its children, as its Compensation Event Sub-Process is, which is the handler of the Scope
containing it alone (BPMN 2.0.2 §13.5.5): named by an element beside it, the throws in it would compensate that element's
restored records from a level they do not lie in (`Laws.Flow.TakenFrom`). `Kernel.Feature.Compensation` begins a
handler in a context inside the scope occurrence its subject completed in, an occurrence of the parent of a handler
beside the subject, and for a Compensation Event Sub-Process a context holding the subject's own variables, so a handler
anywhere else would run outside its Scope; BPMN 2.0.2 gives a handler meaning only within its subject's compensation
visibility scope (§10.3, Table 10.3, `isForCompensation`). CIB links a handler of another process never, and one at
another level of the same process when the Association lies in a scope holding both, where it runs in its own model
scope (`BpmnParse.java:848-901`, CIB-LIM-0060); every other Association is refused first (`associationScope`). -/
def handlerReference (program : Program) (element : Element) : Bool :=
  ((element.envelope?.map (·.compensationHandlers)).getD []).all fun id =>
    (program.element? id).any fun target =>
      (place program id == place program element.header.id &&
          ((target.scope?).bind (·.2.kind.start?)).all fun start => !(triggerView start.trigger).compensation) ||
        target.header.parent == some element.header.id

/-- Whether `container` declares the element `id` at any depth: a Sub-Process every element its parent chain passes
through, a Process every element of it (`Program.processOf`, the root's otherwise). -/
def holds (program : Program) (container : AssociationContainer) (id : ElementId) : Bool :=
  match container with
  | .scope scope =>
    let rec up : Nat → Option ElementId → Bool
      | 0, _ => false
      | _, none => false
      | fuel + 1, some parent => parent == scope || up fuel ((program.element? parent).bind (·.header.parent))
    up program.elements.length ((program.element? id).bind (·.header.parent))
  | .process key =>
    (program.element? id).any fun element =>
      ((program.processOf element.header).map (·.definition.key)).getD program.identity.processId == key

/-- Each of an element's compensation Associations lies in a container holding both the boundary, which stands where
the element does (CIB parses a boundary only beside its host, `BpmnParse.java:3283-3286`), and the handler, which CIB
looks up from that container alone, searching nested Sub-Processes (`BpmnParse.java:848-883`,
`CoreActivity.java:42-54`); it deploys any other unlinked (CIB-LIM-0060). A handler naming no element is
`il.reference`'s. -/
def associationScope (program : Program) (element : Element) : Bool :=
  ((element.envelope?.map (·.compensationAssociations)).getD []).all fun association =>
    holds program association.declaredIn element.header.id &&
      ((program.element? association.handler).isNone || holds program association.declaredIn association.handler)

/-- What the admissions read of a Gateway's kind (`GatewayKind.routes`). -/
def routing (payload : GatewayPayload) : Routing := payload.kind.routes

/-- A gateway's candidates and default are its own outgoing flows, the default not a candidate. -/
def gatewayReference (payload : GatewayPayload) : Bool :=
  (routing payload).conditional.all fun (candidates, default) =>
    candidates.all payload.outgoing.contains && distinct candidates &&
      default.all fun flow => payload.outgoing.contains flow && !candidates.contains flow

/-- Every identifier names exactly one element, boundary or flow, and every flow and compensation handler reference
resolves where it is used: a dangling or misplaced reference would be read as no reference at all (`il.reference`).
Once they resolve, a compensation Association declared where CIB does not link it is `compensation.associationScope`
(`associationScope`), and a compensation handler outside its subject's place and children is
`compensation.handlerPlacement`, a placement restriction on a well-formed program rather than malformed IL. Each is
one refusal: malformed IL names no element, since no source reads to it, and a placement refusal names each element
refused, the handler placements only once every Association is in scope, which `handlerReference` reads. Scope
membership is `Kernel.Admission.Scopes.membership`. -/
def references (program : Program) : List (String × Option String) :=
  let elements := program.elements.map (·.header.id)
  let boundaries := program.elements.flatMap fun element => (element.envelope?.map (·.boundaries.map (·.id))).getD []
  if distinct (elements ++ boundaries) && distinct (program.flows.map (·.id)) &&
      program.flows.all (flowReference program) && program.elements.all (listReference program) &&
      program.elements.all (handlerResolves program) &&
      program.elements.all fun element => element.gateway?.all fun (_, payload) => gatewayReference payload then
    let named (code : String) (elements : List Element) := elements.map fun element => (code, some element.header.id.value)
    let unscoped := program.elements.filter fun element => !associationScope program element
    if !unscoped.isEmpty then named "compensation.associationScope" unscoped
    else named "compensation.handlerPlacement" (program.elements.filter fun element => !handlerReference program element)
  else [("il.reference", none)]

/-! ## Gateways -/

def conditioned (program : Program) (flow : FlowId) : Bool :=
  ((program.flow? flow).bind (·.condition)).isSome

/-- An Event-Based Gateway's arms are catch Events. BPMN 2.0.2 §10.6.6 also admits a Receive Task, which pinned CIB
refuses at parse like every target that is not an intermediate catch (`BpmnParse#parseEventBasedGateway`, :2139), so any
other arm is `receiveArm` (PC-CF-05). §10.6.6 lists Link among the invalid triggers and CIB refuses a catching Link
after the gateway (`BpmnParse:1546`), so a Link arm is `linkArm` (PC-CF-05, PC-BASIC-02). §10.6.6 also requires
"two or more outgoing Sequence Flows", which pinned CIB never checks (CIB-LIM-0062), and forbids an arm "any additional
incoming Sequence Flows": read from its source, not yet run, CIB refuses a flow from elsewhere at parse
(`BpmnParse.java:4346-4350`) and a second flow of the gateway to the same arm by parsing the arm twice
(`ScopeImpl.java:156-157`, "duplicate activity id"). -/
def eventBasedArms (program : Program) (payload : GatewayPayload) : Option String :=
  let arm (flow : FlowId) : Option EventPayload :=
    ((program.target? flow).bind program.element?).bind fun target => target.event?.map (·.2)
  let shared (flow : FlowId) : Bool :=
    (program.target? flow).any fun target => (program.flows.filter (·.target == target)).length ≥ 2
  if payload.outgoing.any fun flow => ((arm flow).bind (·.linkCatch?)).isSome then some "gateway.eventBased.linkArm"
  else if !payload.outgoing.all fun flow => ((arm flow).bind (·.catch?)).isSome then some "gateway.eventBased.receiveArm"
  else if payload.outgoing.length < 2 then some "gateway.eventBased.fewerArms"
  else if payload.outgoing.any shared then some "gateway.eventBased.sharedTarget"
  else none

/-- A diverging Exclusive Gateway routes by its conditions and its default (BPMN 2.0.2 §10.6.2, Table 13.2). A sole
unconditioned non-default flow is a candidate whose condition always holds, tried in declaration order like the others
(the reading CIB-INT-0005 gives an Inclusive output, which CIB's `ExclusiveGatewayActivityBehavior#doLeave` applies);
CIB refuses to parse a second unconditioned flow, an unconditioned flow beside a default, and a sole conditioned flow
without a default (`BpmnParse#validateExclusiveGateway`), forms BPMN gives that meaning, so only a profile selecting CIB's
deployment errors refuses them (`DeploymentErrors.cibDeployment`, CIB-LIM-0080). A gateway without an outgoing flow is
refused under every profile as a restriction: §13.4.2 would raise its exception on every arrival, while §10.5.3 ends a
path at a flow object no flow leaves only in a level without End Events; CIB refuses it too. A converging gateway's one
unconditioned flow is its merge (PC-CF-02). -/
def exclusive (program : Program) (payload : GatewayPayload) (candidates : List FlowId) (default : Option FlowId) :
    Option String :=
  let unconditioned := (candidates.filter (!conditioned program ·)).length
  if payload.outgoing.isEmpty then some "gateway.exclusive.noOutgoingFlow"
  else if program.options.deploymentErrors != .cibDeployment then none
  else if payload.outgoing.length ≥ 2 && (unconditioned ≥ 2 || (default.isSome && unconditioned ≥ 1)) then
    some "gateway.exclusive.unconditionedFlow"
  else if default.isNone && payload.outgoing.length == 1 && candidates.all (conditioned program) &&
      !candidates.isEmpty then
    some "gateway.exclusive.singleConditionWithoutDefault"
  else none

/-- A Gateway "MUST have either multiple incoming Sequence Flows or multiple outgoing Sequence Flows" (BPMN 2.0.2 §10.6.1,
`BPMN-2.0.2.md:8723`), so one with at most one of each is refused unless the profile selects CIB's pass-through
(`GatewayFlows.passThrough`, CIB-EXT-0057), which runs it by its kind's own rule. -/
def mergeOrSplit (options : ProfileOptions) (payload : GatewayPayload) : Option String :=
  if options.gatewayFlows == .mergeOrSplit && payload.incoming.length ≤ 1 && payload.outgoing.length ≤ 1 then
    some "gateway.neitherMergeNorSplit"
  else none

/-- The refusal a Gateway's kind owes. -/
def gatewayKind (program : Program) (payload : GatewayPayload) : Option String :=
  match payload.kind with
  | .exclusive candidates default => exclusive program payload candidates default
  | .parallel => none
  | .inclusive _ _ => if payload.outgoing.isEmpty then some "gateway.inclusive.noOutgoingFlow" else none
  | .eventBased .none => eventBasedArms program payload
  | .eventBased .exclusive => some "gateway.eventBased.instantiate"
  | .eventBased .parallel => some "gateway.eventBased.instantiate"

/-- An Inclusive Gateway joins by `Kernel.Feature.Flow`'s reachability rule wherever it converges, and a split that
selects nothing rolls back (CIB-INT-0012). One without an outgoing flow would consume every token it takes, where CIB
deploys it and rolls back each activation (`InclusiveGatewayActivityBehavior#execute`, `stuckExecutionException`), so it
is refused (PC-CF-04). An instantiating Event-Based Gateway starts its Process (BPMN 2.0.2 §10.6.6), which pinned CIB
never reads (CIB-LIM-0008) (PC-BASIC-04). CIB refuses deploying an Event-Based Gateway marked `asyncAfter`
(`BpmnParse.java:2103-2105`), refused under every profile (`gateway.eventBased.asyncAfter`). A kind's own refusal comes
before `mergeOrSplit`. -/
def gateway (program : Program) (payload : GatewayPayload) : Option String :=
  gatewayKind program payload <|>
    (if (routing payload).waits && payload.envelope.asyncAfter then some "gateway.eventBased.asyncAfter" else none) <|>
    mergeOrSplit program.options payload

/-- A condition is read on a conditional Gateway's candidates and on an Activity's or Scope's flows other than its
default (BPMN 2.0.2 §13.3.1). Elsewhere it is refused: BPMN gives it no meaning on a default (§10.3.1 "SHALL be
ignored"), a Parallel Gateway's flows (§13.4.1 "without checking any conditions"), an Event-Based Gateway's (§10.6.6
"MUST NOT") or a Start Event's (§10.5.2 "MUST be set to None"), and pinned CIB evaluates it on a Start, intermediate or
Boundary Event's flows (`BpmnActivityBehavior#performOutgoingBehavior`), outside the admitted surface: a
restriction, not a reading (PC-CF-07, PC-BASIC-01). A conditional flow from an Activity "MUST" have "at least one other
outgoing Sequence Flow" (§8.4.13, `BPMN-2.0.2.md:3025`), so an Activity's sole outgoing flow is refused conditioned unless the
profile selects CIB's reading (`SoleConditionalOutflow.evaluated`, CIB-EXT-0053). -/
def conditionalOutflow (program : Program) (flow : Flow) : Option String :=
  let refused : Option String := some "flow.conditionalOutflow"
  match flow.condition, program.element? flow.source with
  | none, _ => none
  | some _, none => refused
  | some _, some source =>
    match source.gateway?, source.envelope? with
    | some (_, payload), _ => if (routing payload).conditional.any (·.1.contains flow.id) then none else refused
    | none, some envelope =>
      if envelope.defaultFlow == some flow.id then refused
      else if envelope.outgoing == [flow.id] && program.options.soleConditionalOutflow == .refused then
        some "flow.soleConditionalOutflow"
      else none
    | none, none => refused

/-- A Sequence Flow of an executable Process is immediate: BPMN 2.0.2 reads an absent `isImmediate` as true and
"Executable Processes cannot have a false value" (§10.9, `BPMN-2.0.2.md:9254`; Table 8.51). Pinned CIB never reads the
attribute and deploys a false one (CIB-LIM-0073), so it is refused under every profile. -/
def immediate (flow : Flow) : Option String :=
  if flow.immediate then none else some "flow.notImmediate"

/-- An End Event ends its path: BPMN 2.0.2 §10.5.3 "MUST NOT be a source for Sequence Flows". Pinned CIB deploys one
and never takes the flow (CIB-LIM-0062). -/
def endOutflow (payload : EventPayload) : Option String :=
  if payload.placement == .finish && !payload.outgoing.isEmpty then some "event.end.outgoing" else none

/-- An intermediate Event in normal flow and an End Event "MUST be a target for a Sequence Flow" (BPMN 2.0.2 §10.5.4,
`BPMN-2.0.2.md:7721`; §10.5.3, `:7532`), which the caller asks of no catching Link, whose source is its throwing Link.
Pinned CIB deploys one that no execution from a start runs, so a profile that admitted it would drop an Event the model writes
(CIB-LIM-0062). -/
def isEntered (payload : EventPayload) : Option String :=
  if payload.incoming.isEmpty then some "event.withoutInflow" else none

/-- An Event at a boundary or in normal flow "MUST be a source for a Sequence Flow" (BPMN 2.0.2 §10.5.4,
`BPMN-2.0.2.md:7707`, `:7729`), which the caller asks of no Compensation boundary and no throwing Link, its exceptions.
Pinned CIB ends the path at the Event, as the kernel does, so the form is refused unless the profile selects CIB's reading
(`EventOutflow.endsPath`, CIB-EXT-0054). Under `orderInvariant` the refusal also carries a race check: an interrupting
boundary Event of a Scope's last work ends that Scope, whose way on the closure walk does not follow from the firing
(`Closure.firedVisits`). -/
def continues (options : ProfileOptions) (outgoing : List FlowId) : Option String :=
  if options.eventOutflow == .required && outgoing.isEmpty then some "event.withoutOutflow" else none

/-! ## Concurrent footprints -/

/-- An element a token waits at for a stimulus: a User, Service or Receive Task, a catch Event or an Event-Based
Gateway. -/
def awaitsStimulus (element : Element) : Bool :=
  element.waitsForInput || element.gateway?.any fun (_, payload) => (routing payload).waits

/-- The elements `flows` lead to. -/
def flowTargets (program : Program) (flows : List FlowId) : List Element :=
  flows.filterMap fun flow => (program.target? flow).bind program.element?

/-- A Start Event "MUST be a source for a Sequence Flow" (BPMN 2.0.2 §10.5.2, `BPMN-2.0.2.md:7430`), and "If there is a
Start Event, then there MUST be at least one End Event" at its level, a Process or an expanded Sub-Process (§10.5.3,
`:7490`). Pinned CIB checks neither: a start without an outgoing flow ends its path at once and a level without an End
Event ends each path where no flow leaves (`BpmnActivityBehavior.java:118-127`), as the kernel does, so each form is
refused unless the profile selects CIB's reading (`EventOutflow.endsPath`, CIB-EXT-0054; `LevelEnd.implicit`,
CIB-EXT-0055). -/
def startFlows (program : Program) (header : Header) (payload : StartPayload) : Option String :=
  let here := place program header.id
  let ends := program.elements.any fun element =>
    element.event?.any fun (other, event) => event.placement == .finish && place program other.id == here
  if program.options.eventOutflow == .required && payload.outgoing.isEmpty then some "start.withoutOutflow"
  else if program.options.levelEnd == .required && !ends then some "start.withoutEnd"
  else none

/-- The starts at `header`'s process level or in its Sub-Process, `header`'s own included, in program order. -/
def siblingStarts (program : Program) (header : Header) : List (Header × StartPayload) :=
  let here := place program header.id
  program.elements.filterMap fun element =>
    element.start?.bind fun (other, payload) => if place program other.id == here then some (other, payload) else none

/-- Whether CIB's `selectInitial` can take a start of this kind as its process's initial: a None or a Timer start
(`BpmnParse.java:984-995`; probe 2026-12-07: a Timer start beside an earlier Message start is the initial). -/
def initialKind (payload : StartPayload) : Bool := payload.subscription.all (·.trigger.timer?.isSome)

/-- Pinned CIB parses one initial start per process, a None or Timer Start (`BpmnParse#selectInitial`), and one start
per Sub-Process (`BpmnParse#parseScopeStartEvent`); BPMN 2.0.2 §10.5.2 admits several, which lie outside the target
(PC-BASIC-01). -/
def startCombination (program : Program) (header : Header) : Option String :=
  let siblings := siblingStarts program header
  if header.parent.isSome then (if siblings.length ≥ 2 then some "start.subProcessCombination" else none)
  else if (siblings.filter (initialKind ·.2)).length ≥ 2 then some "start.rootCombination"
  else none

/-- Whether `header` is the start CIB treats as its process level's initial (`BpmnParse#selectInitial`,
`BpmnParse.java:984-1003`), the one start whose form it reads (`parseStartFormHandlers`, `:1052-1074`): the level's
None or Timer start, else its only start. A Sub-Process's or an Event Sub-Process's start never is
(`parseScopeStartEvent` reads no form). -/
def initialStart (program : Program) (header : Header) : Bool :=
  let siblings := siblingStarts program header
  header.parent.isNone &&
    match siblings.filter (initialKind ·.2), siblings with
    | [(initial, _)], _ => initial.id == header.id
    | [], [(only, _)] => only.id == header.id
    | _, _ => false

/-! ## Links -/

/-- A throwing Link has exactly one catching Link of its name among its siblings: BPMN 2.0.2 §10.5.4 (Table 10.89) and
§10.5.5 keep a Link within one Process level and give a name one target there. A second catching Link of one name
anywhere in the definition is refused as a restriction CIB shares, refusing a second catch resource-wide (CIB-AGR-0018);
the standard scopes the name to one Process level, so two levels may each hold one. A catching Link "is not allowed to
have incoming Sequence Flows" (§10.5.2, `BPMN-2.0.2.md:7312`; §10.5.4, `:7739`), so one a flow enters is refused unless
the profile selects CIB's reading (`LinkCatchInflow.passesOn`, CIB-EXT-0056), which passes that token on like any
intermediate Event (PC-BASIC-02). A throwing Link is a flow's target as every intermediate Event is (§10.5.4, `:7721`),
so a flow leaving it would make it both a target and a source (`:7739`); that form is refused under every profile, as CIB
refuses the flow at deployment as an invalid source (CIB-AGR-0018). -/
def link (program : Program) (header : Header) (payload : EventPayload) : Option String :=
  let catches (name : String) (element : Element) : Bool := (element.event?.bind (·.2.linkCatch?)) == some name
  match payload.linkThrow?, payload.linkCatch? with
  | some name, _ =>
    match (program.siblings header).filter (catches name) with
    | [_] => if payload.outgoing.isEmpty then none else some "link.throwWithOutgoing"
    | [] => some "link.catch"
    | _ :: _ :: _ => some "link.catch"
  | none, some name =>
    if (program.elements.filter (catches name)).length ≥ 2 then some "link.duplicateCatch"
    else if program.options.linkCatchInflow == .refused && !payload.incoming.isEmpty then some "link.catchWithIncoming"
    else none
  | none, none => none

/-! ## Where a token goes next -/

/-- The flows a token leaving `id`, an element or a boundary Event, goes on along (`Kernel.Laws.Flow.StepsOn`). -/
def leavingOn (program : Program) (id : ElementId) : List FlowId :=
  match program.element? id with
  | some element => onward program element
  | none => ((program.boundary? id).map (·.2.outgoing)).getD []

/-- The flows a token at `id`, an element or a boundary Event, may leave on next: `leavingOn`'s, and an element's boundary
Events' flows (`Kernel.Laws.Flow.StepsAround`). -/
def around (program : Program) (id : ElementId) : List FlowId :=
  leavingOn program id ++ ((((program.element? id).bind (·.envelope?)).map (·.boundaries)).getD []).flatMap (·.outgoing)

/-- Whether a token leaving one of `sources`, elements or boundary Events, may reach `target` along Sequence Flows, Link
pairs (`onward`) and the flows of the boundary Events of every element it reaches, through any element. Unlike
`Kernel.flowReaches`, which ends a path at an Activity because its record carries the order on, this is every place the
token can go next. A source's own boundary Events are left out: a token has left it. Each round visits only elements
not visited before, so the element count bounds the walk. -/
def reaches (program : Program) (sources : List ElementId) (target : ElementId) : Bool :=
  let rec go : Nat → List ElementId → List ElementId → Bool
    | 0, _, _ => false
    | fuel + 1, seen, next =>
      let fresh := (next.filter (!seen.contains ·)).eraseDups
      next.contains target || (!fresh.isEmpty && go fuel (seen ++ fresh) ((fresh.flatMap (around program)).filterMap program.target?))
  go (program.elements.length + 1) [] ((sources.flatMap (leavingOn program)).filterMap program.target?)

/-- The elements `element`'s outgoing flows and throwing Link lead to. -/
def continuing (program : Program) (element : Element) : List Element :=
  flowTargets program (onward program element)

/-- The elements a token entering `element` begins inside it: a Scope's entered children, none for any other element. -/
def begunInside (program : Program) (element : Element) : List Element :=
  ((element.scope?).map fun (header, _) => program.enteredChildren header.id).getD []

end Kernel.Admission.Flow
