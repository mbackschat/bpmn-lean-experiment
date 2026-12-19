module

public import Kernel.Feature.Flow.Reach

/-! # Flow: starts, gateways and Links

Owns matching on `GatewayKind` and `Leave`, and is the only module that adds flow tokens (guard 17): every occurrence
leaves through `outflow`. Gateway semantics follow [BPMN 2.0.2 §13.4](../../docs/reference/bpmn-2.0.2/README.md):

- Exclusive (§13.4.2): the first true candidate in document order, else the default.
- Parallel (§13.4.1): a gateway with more than one incoming flow waits until every incoming flow holds a token in
  the same scope occurrence, consumes one token from each and emits on every outgoing flow.
- Inclusive (§13.4.3): a join fires once at least one incoming flow holds a token and no token still upstream in
  the same scope occurrence can reach an incoming flow that holds none; it consumes one token from each filled
  flow. A split takes every true candidate, else the default.
- Event-Based (§13.4.4): the gateway's occurrence stays open and its begin opens the arms (`Step.gatewayEntry`); the arm that fires
  completes it.

Each token that reaches a join is its own occurrence, parked in `state.slots.parked` until the join fires; then every
consumed occurrence completes, one with the outgoing flows and the others with none, since a join ends one activity
instance per joined execution (CIB `ParallelGatewayActivityBehavior`, `PvmExecutionImpl.leaveActivityViaTransitions`).

An element's own selection (`ownFlows`) is an inclusive choice over its outgoing flows, which only an Activity's or a
Scope's may condition. A diverging gateway or an Activity that finds no outgoing flow rolls the command back.

A parked Inclusive join also fires when no token arrives at it: Table 13.3 activates it by the state, and `Step.settle`
offers the parked joins again once the closure is otherwise quiescent (`Step.readyJoins`). Under
`BranchSchedule.orderInvariant` every join, Parallel and Inclusive, fires only there, as the join slot's own unit (DC16):
an arrival only parks, so which arrivals a firing consumes never depends on the order the closure ran them in.
-/

public section

namespace Kernel.Feature.Flow

def signalComplete (state : State) (id : OccurrenceId) (leave : Leave) : State :=
  state.signal (.complete id leave (.values []) .outward)

/-- A candidate's condition, read from its Sequence Flow; an unconditioned candidate holds. A failing or non-Boolean
condition rolls the command back, as CIB's `UelExpressionCondition` does (CIB-OP-0004); Simple Boolean never fails. -/
def condition (ctx : Ctx) (context : EvalContext) (candidate : FlowId) : Except Failure Bool :=
  match ctx.program.flow? candidate with
  | none => .error (.semanticFailure .invariant "gateway-candidate-without-flow")
  | some flow =>
    match flow.condition with
    | none => .ok true
    | some condition =>
      match ctx.evaluate context condition with
      | .value result =>
        match result with
        | .bool value => .ok value
        -- dynamic-only(mechanism PLAN:A3): admission refuses every Double and Date source (`value.double`, `value.date`)
        | .double _ | .date _ => .error (.unsupported "value-kind")
        | .null _ | .int _ _ | .decimal _ _ | .string _ | .stringList _ | .list _ | .map _ | .opaque _ =>
          .error (.rolledBack "condition-not-boolean")
      | .failure code => .error (.rolledBack code)
      | .unsupported code => .error (.unsupported code)
      | .request request => .error (.request request)

/-- The candidates whose condition holds, in order; the first failure stops the filter. -/
def holding (ctx : Ctx) (context : EvalContext) : List FlowId → Except Failure (List FlowId)
  | [] => .ok []
  | candidate :: rest => do
    let held ← condition ctx context candidate
    let others ← holding ctx context rest
    .ok (if held then candidate :: others else others)

/-- The flows an inclusive choice takes: every candidate whose condition holds, else the default; with neither the
command rolls back with `noFlow`. A choice without candidates takes all of `outgoing`, which are unconditioned. -/
def inclusiveChoice (ctx : Ctx) (context : EvalContext) (candidates : List FlowId) (default : Option FlowId)
    (outgoing : List FlowId) (noFlow : String) : Except Failure (List FlowId) := do
  if candidates.isEmpty then return outgoing
  let chosen ← holding ctx context candidates
  match chosen, default with
  | [], some flow => .ok [flow]
  | [], none => .error (.rolledBack noFlow)
  | flows, _ => .ok flows

/-- The flows an element's own selection takes. Several outgoing flows of an Activity form a parallel split, conditioned
ones an inclusive split, and a mix of both (BPMN 2.0.2 §13.3.1, Figure 13.1): every flow whose condition holds or that
has none, the default only when no other flow is taken (§10.3.1 `default`), and, when it takes none, Table 13.3's
exception, read as a rollback (CIB-INT-0012; CIB `BpmnActivityBehavior#performOutgoingBehavior`). Admission puts
conditions and a default only on Activities' and Scopes' flows, so every other element takes all its flows. -/
def ownFlows (ctx : Ctx) (element : Element) (context : EvalContext) : Except Failure (List FlowId) :=
  let default := element.envelope?.bind (·.defaultFlow)
  inclusiveChoice ctx context (element.outgoing.filter (some · != default)) default element.outgoing
    "activity-no-outgoing-flow"


/-- The first candidate whose condition holds. -/
def firstTrue (ctx : Ctx) (context : EvalContext) : List FlowId → Except Failure (Option FlowId)
  | [] => .ok none
  | candidate :: rest => do
    if ← condition ctx context candidate then .ok (some candidate) else firstTrue ctx context rest

def exclusive (ctx : Ctx) (candidates : List FlowId) (default : Option FlowId) (occurrence : Occurrence)
    (state : State) : Outcome := do
  let chosen ← firstTrue ctx (state.evalContext ctx.program occurrence.scope) candidates
  match chosen <|> default with
  | some flow => .ok (signalComplete state occurrence.id (.flows [flow]))
  | none => .error (.rolledBack "exclusive-gateway-no-outgoing-flow")

/-- The flows an inclusive split takes. A gateway that lists no candidates is a pure join. -/
def inclusiveFlows (ctx : Ctx) (candidates : List FlowId) (default : Option FlowId) (outgoing : List FlowId)
    (scope : ScopeOccurrenceId) (state : State) : Except Failure (List FlowId) :=
  inclusiveChoice ctx (state.evalContext ctx.program scope) candidates default outgoing "inclusive-gateway-no-outgoing-flow"

/-- `Hooks.select`. Under `ConditionOrder.beforeOutputs` a completion's outgoing conditions are evaluated before its
output writes, from its own scope occurrence (`State.ownScope`), which holds an Activity's locals (CIB-INT-0011) and is
never a called root, whose variables its Call does not see; under BPMN order `outflow` resolves the leave after the
writes. -/
def select (ctx : Ctx) (occurrence : Occurrence) (leave : Leave) (state : State) : Except Failure Leave :=
  match ctx.program.options.conditionOrder, leave with
  | .afterOutputs, _ => .ok leave
  | .beforeOutputs, .flows _ => .ok leave
  | .beforeOutputs, .raised => .ok leave
  | .beforeOutputs, .outgoing =>
    match ctx.program.element? occurrence.element with
    | none => .error (.semanticFailure .invariant "outflow-without-element")
    | some element => do
      let inside := state.ownScope occurrence.id occurrence.scope
      .ok (.flows (← ownFlows ctx element (state.evalContext ctx.program inside)))

/-- The incoming flows holding an arrival parked in `scope`, each one lookup of the reach index, which counts every
parked arrival under its flow's parked key (`Parked.reach`, DC21). -/
def filled (state : State) (incoming : List FlowId) (scope : ScopeOccurrenceId) : List FlowId :=
  let here := state.reachIn.getD scope ∅
  incoming.filter fun flow => here.contains (.parked flow)

/-- The occurrences a firing join consumes, one on each filled flow: the one of least order position (DC14, DC15 (b)),
which under `declarationDepthFirst`, whose order positions are the run order, is the first parked, as CIB takes them.
An arrival waits at its flow's target (`Laws.State.ParkedTargets`), so each flow's arrivals are one bucket of the
parking order index: under `orderInvariant` its least place (`State.leastParked`); under `declarationDepthFirst` its
committed least, which precedes every fresh position, else the least fresh one by the run order, read off the settle
record and the running unit's reports (`State.freshParked`). -/
def consumed (ctx : Ctx) (state : State) (incoming : List FlowId) (scope : ScopeOccurrenceId) : List Parked :=
  incoming.filterMap fun flow => (ctx.program.target? flow).bind fun element =>
    match ctx.program.options.branchSchedule with
    | .orderInvariant => state.leastParked scope element flow
    | .declarationDepthFirst =>
      (state.committedParked scope element flow).or (state.freshParked ctx.parkedRuns ctx.positionLe scope element flow)

/-- The consumed occurrence a firing join continues with, the others ending with none: under `declarationDepthFirst`
the offered `occurrence` when consumed, else the last consumed; under `orderInvariant` the consumed one of greatest
order position (DC16), which no arrival order decides. -/
def continuing (ctx : Ctx) (occurrence : OccurrenceId) (consumed : List Parked) : OccurrenceId :=
  match ctx.program.options.branchSchedule with
  | .declarationDepthFirst =>
    if consumed.any (·.occurrence == occurrence) then occurrence else (consumed.getLast?.map (·.occurrence)).getD occurrence
  | .orderInvariant => ((Parked.leastBy (fun a b => ctx.positionLe b a) consumed).map (·.occurrence)).getD occurrence

/-- Whether an arrival at a join only parks (DC16): under `orderInvariant` every join fires as its slot's own unit, which
`Step.settle` runs once the closure is otherwise quiescent; under `declarationDepthFirst` the arrival that makes the
join ready fires it in place, as CIB continues the arriving execution in its own operation. -/
def parksOnly (ctx : Ctx) : Bool :=
  match ctx.program.options.branchSchedule with
  | .orderInvariant => true
  | .declarationDepthFirst => false

/-- Park the occurrence at a join, unless `Step.offerParked` offers one already parked, and fire when `ready` holds and the
arrival may fire it (`parksOnly`); a gateway with one incoming flow passes it on. When the join fires, the continuing
occurrence (`continuing`) leaves with the flows and the other consumed ones end with none. -/
def join (ctx : Ctx) (occurrence : Occurrence) (incoming : List FlowId) (state : State) (ready : State → Bool)
    (flows : State → Except Failure (List FlowId)) : Outcome := do
  let some flow := occurrence.incoming | .error (.semanticFailure .invariant "gateway-without-flow")
  if incoming.length ≤ 1 then .ok (signalComplete state occurrence.id (.flows (← flows state)))
  else
    let offered := state.slots.parkedMap.contains occurrence.id
    -- An arrival parks on the join its flow leads to, which keys its occurrence, so a join slot is one key range of the
    -- parked arrivals (`Laws.State.ParkedTargets`).
    if !offered && ctx.program.target? flow != some occurrence.id.element then
      .error (.semanticFailure .invariant "join-arrival-off-target")
    else
    let parked := if offered then state else state.park { occurrence := occurrence.id, flow }
    if !offered && parksOnly ctx || !ready parked then .ok parked
    else
      let consumed := consumed ctx parked incoming occurrence.scope
      let unparked := parked.unpark consumed
      let selected ← flows unparked
      let firing := continuing ctx occurrence.id consumed
      let others := (consumed.map (·.occurrence)).filter (· != firing)
      .ok (signalComplete (others.foldl (signalComplete · · (.flows [])) unparked) firing (.flows selected))

/-- What an occurrence runs at its Gateway: an Exclusive Gateway's choice, or a Parallel or Inclusive join; nothing at an
Event-Based Gateway, which waits on its arms: what CIB's behaviour does there, the first evaluation of its Conditional arms
(`EventBasedGatewayActivityBehavior.java:31-46`), is the begin's (`Hooks.evaluateBegun`). The one reading of the kind, so
what opens arms and what runs cannot part. -/
def gatewayRun (ctx : Ctx) (header : Header) (payload : GatewayPayload) (occurrence : Occurrence) : Option (State → Outcome) :=
  let scope := occurrence.scope
  match payload.kind with
  | .exclusive candidates default => some (exclusive ctx candidates default occurrence)
  | .parallel =>
    some fun state => join ctx occurrence payload.incoming state
      (fun parked => (filled parked payload.incoming scope).length == payload.incoming.length)
      (fun _ => .ok payload.outgoing)
  | .inclusive candidates default =>
    some fun state => join ctx occurrence payload.incoming state
      (fun parked =>
        let empty := payload.incoming.filter (!(filled parked payload.incoming scope).contains ·)
        !reaches ctx header.id empty (positions ctx parked header.id scope))
      (inclusiveFlows ctx candidates default payload.outgoing scope)
  -- Admission admits only a non-instantiating gateway (`gateway.eventBased.instantiate`).
  | .eventBased _ => none

/-- `Hooks.opensArms`: a Gateway that runs nothing waits on its arms, which its begin opens. -/
def opensArms (ctx : Ctx) (header : Header) (payload : GatewayPayload) (occurrence : Occurrence) : Bool :=
  (gatewayRun ctx header payload occurrence).isNone

/-- `Hooks.arriveGateway`: what the occurrence runs at its Gateway (`gatewayRun`). -/
def arriveGateway (ctx : Ctx) (header : Header) (payload : GatewayPayload) (occurrence : Occurrence) : State → Outcome :=
  (gatewayRun ctx header payload occurrence).getD .ok

/-- Whether a leave of `takes` flows takes them last first (`Ctx.takeOrder`): an `undecided` order is refused once it
has two or more takes to order, and decides nothing for one. -/
def lastFirst (order : TakeOrder) (takes : Nat) : Except Failure Bool :=
  match order with
  | .declared => .ok false
  | .lastFirst => .ok true
  | .undecided =>
    if takes ≤ 1 then .ok false
    -- dynamic-only(mechanism CIB-EXT-0027): which resumption a leave descends from is known only in the run
    else .error (.unsupported "take-order-undecided")

/-- `items` in the order a leave takes them: reversed when it takes its flows last first. -/
def taking {α : Type} (last : Bool) (items : List α) : List α :=
  if last then items.reverse else items

/-- The order a split's tokens are queued in. `Step.settle` takes the newest token first under
`BranchSchedule.declarationDepthFirst`, so flows taken in declaration order are queued reversed and the first-declared
branch runs first, each to its next wait, join or end, as CIB reverses its outgoing executions for a LIFO queue
(CIB-OP-0016); flows taken last first are queued as declared, so the last-declared branch runs first, as CIB's takes at
a command's top each run their branch before the next take (CIB-EXT-0027). -/
def queued (ctx : Ctx) (last : Bool) (flows : List FlowId) : List FlowId :=
  match ctx.program.options.branchSchedule with
  | .orderInvariant => flows
  | .declarationDepthFirst => taking (!last) flows

/-- Whether `occurrence`, leaving by no flow, ends its instance by a rerun CIB rolls back (`Ctx.rerunsOutputs`): its
element has no outgoing flow, as CIB's `end(true)` requires (`BpmnActivityBehavior.java:118-126`). -/
def endsByRerun (ctx : Ctx) (occurrence : Occurrence) (state : State) : Bool :=
  (ctx.program.element? occurrence.element).any (·.outgoing.isEmpty) &&
    ctx.rerunsOutputs state occurrence.element occurrence.scope occurrence.id

/-- The source a job at `phase` persists on its anchor (`openJob`): `source` for one that releases a flow, none for any
other. -/
def jobSource (source : Option FlowSource) (phase : JobPhase) : Option FlowSource :=
  if phase.view.flow.isSome then source else none

/-- The job of an asynchronous continuation of `element` in `scope` at `phase` (PLAN:J design D): a subscription on the
element's job counter, due on arrival as CIB creates it without a due date. The element is one the scope occurrence's
level declares, or a boundary of one, which leaves in its host's scope occurrence, never the host's own (R-36's D9),
each read off the element the program finds under the child's identity, as every other reading of a boundary's host.
Any other is an invariant failure, never a job placed elsewhere. Its priority is evaluated as it is created
(`Hooks.jobPriority`), in the scope occurrence it stands in, the arriving execution's. A job that releases a flow
(`JobPhase.after`) persists `source` on its anchor (`Occurrence.released`), the occurrence whose completion opened it,
which the token its run releases names (`leaveSource`, R-18's A1); a source the commit could not number
(`State.sourceTabled`) is an invariant failure, as every pending activation is in the issue table (`State.activate`). -/
def openJob (ctx : Ctx) (scope : ScopeOccurrenceId) (source : Option FlowSource) (state : State)
    (job : ElementId × JobPhase) : Outcome :=
  if (state.childrenOf ctx.program scope).any (fun child => (ctx.program.element? child.header.id).any (·.declares job.1)) then do
    if !(jobSource source job.2).all state.sourceTabled then .error (.semanticFailure .invariant "job-source-unnumbered") else
    let priority ← jobPriority ctx (state.evalContext ctx.program scope) (ctx.program.jobPrioritySource job.1 false)
    .ok (state.openSubscription (.job { phase := job.2, dueMs := state.logicalTimeMs, priority }) job.1 scope .job
      (jobSource source job.2)).1
  else .error (.semanticFailure .invariant "job-unplaced")

/-- Whether `occurrence` leaves by its `asyncAfter` jobs (`leaveBy`): an occurrence of an element's own counter whose
element stands them, a looping element's Multi-Instance body, which its marks stand at, and any other element's own,
but no compensation handler's, as CIB ends one without asking its marks (CIB-LIM-0042); and a boundary's own
occurrence where the boundary is marked, whose jobs CIB creates one per transition as an Activity's
(`PvmAtomicOperationTransitionDestroyScope.java:96-135`), on the boundary's own job counter (R-36). -/
def leavesByJobs (ctx : Ctx) (occurrence : Occurrence) : Bool :=
  match ctx.program.element? occurrence.element with
  | some found =>
    found.jobAfter && !found.isCompensationActivity &&
      if found.bodyStanding then occurrence.role.isBody else occurrence.role.isElement
  | none => (ctx.program.boundary? occurrence.element).any (·.2.envelope.asyncAfter) && occurrence.role.isElement

/-- The source a token `occurrence` leaves by carries (`Token.flow`), which its flow's `take` listeners name (R-18): an
element occurrence's or a Multi-Instance body's own activation and role; for an `asyncAfter` job's anchor, the source of
the occurrence whose completion opened the job (`Occurrence.released`), gone since, so CIB's take listener in the job
names that activity instance (`PvmAtomicOperationTransitionNotifyListenerTake.java:27-29`). -/
def leaveSource (occurrence : Occurrence) : Option FlowSource :=
  if occurrence.role.isElement || occurrence.role.isBody then some { activation := occurrence.activation, role := occurrence.role }
  else occurrence.released

/-- The flows `occurrence` leaves by, released in its scope occurrence: an occurrence that leaves by its `asyncAfter`
jobs (`leavesByJobs`) leaves a job per flow instead (`JobPhase.after`), or, where its element or boundary has no
outgoing flow, one `JobPhase.finish` job, CIB's deferred `ACTIVITY_END`; otherwise a token per flow, one into an element
that stands its `asyncBefore` as a job included, whose arrival opens that job (`standBefore`). A job's anchor numbers on
the job counter, so the token its run releases passes the `asyncAfter` it stood for. The jobs open, and the tokens
queue, in the order the leave takes its flows (`Ctx.takeOrder`, `lastFirst`), as CIB creates a take's job when its take
runs (CIB-EXT-0027). -/
def leaveBy (ctx : Ctx) (occurrence : Occurrence) (flows : List FlowId) (state : State) : Outcome := do
  let last ← lastFirst (ctx.takeOrder state occurrence.id) flows.length
  if leavesByJobs ctx occurrence then
    let phases := if flows.isEmpty && (ctx.program.outgoing? occurrence.element).any (·.isEmpty) then [JobPhase.finish]
      else taking last (flows.map .after)
    (phases.map (occurrence.element, ·)).foldlM (openJob ctx occurrence.scope (leaveSource occurrence)) state
  else .ok (state.emit (queued ctx last flows) occurrence.scope (leaveSource occurrence))

/-- `Hooks.standBefore`: `element` stands its `asyncBefore` as a job (`JobPhase.before`) in place of its begin, where a
token taken on `incoming` reached it (`Step.arrive`) or, by no flow, at an instance's start (`Step.standRoot`). CIB creates
a flow's when the take's `TRANSITION_CREATE_SCOPE` runs (`AtomicOperationInvocation.java:102`), after the takes queued before
it ran their branches, and never for a take whose execution an earlier branch ended (`AtomicOperationInvocation.java:78-81`):
a removal clears the token with its scope occurrence, so no number is spent (R-72). -/
def standBefore (ctx : Ctx) (element : ElementId) (incoming : Option FlowId) (scope : ScopeOccurrenceId) (state : State) :
    Outcome :=
  openJob ctx scope none state (element, .before incoming)

/-- `Hooks.outflow`: the only place flow tokens are added. An element's own selection is `ownFlows`, read after the
completion's writes. An element with no outgoing flow ends its path, which rolls the command back where it ends its
instance with output parameters CIB runs again (`Ctx.rerunsOutputs`, CIB-LIM-0006): CIB leaves such an Activity with
`end(true)` (`BpmnActivityBehavior.java:118-126`), a Sub-Process when its interior completes, by a Terminate End
inside under `AbnormalScopeEnd.completesNormally` too (CIB-INT-0007). The leave arrives as `.flows []` where
`ConditionOrder.beforeOutputs` selected before the writes, so both arms check it. -/
def outflow (ctx : Ctx) (occurrence : Occurrence) (leave : Leave) (state : State) : Outcome :=
  match leave with
  | .flows selected =>
    if selected.isEmpty && endsByRerun ctx occurrence state then .error (.rolledBack "instance-end-reruns-outputs")
    else leaveBy ctx occurrence selected state
  | .outgoing =>
    match ctx.program.element? occurrence.element with
    | some element => do
      if element.outgoing.isEmpty && endsByRerun ctx occurrence state then
        .error (.rolledBack "instance-end-reruns-outputs")
      else
      let selected ← ownFlows ctx element (state.evalContext ctx.program occurrence.scope)
      leaveBy ctx occurrence selected state
    | none => .error (.semanticFailure .invariant "outflow-without-element")
  | .raised => .error (.semanticFailure .invariant "outflow-of-raised-occurrence")

/-- A throwing Link continues at the catching Link of the same name in the same process level or Sub-Process
(BPMN 2.0.2 §10.5.6); a catching Link reached by a flow passes the token on. -/
def arriveLink (ctx : Ctx) (header : Header) (payload : EventPayload) (occurrence : Occurrence) (state : State) :
    Outcome :=
  match payload.linkThrow? with
  | some name =>
    match linkCatches ctx.program header name with
    | [(_, target)] => .ok (signalComplete state occurrence.id (.flows target.outgoing))
    | [] => .error (.semanticFailure .invariant "link-without-catch")
    | _ :: _ :: _ => .error (.semanticFailure .invariant "link-ambiguous-catch")
  | none => .ok (signalComplete state occurrence.id .outgoing)

end Kernel.Feature.Flow
