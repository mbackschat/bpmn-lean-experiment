module

public import Kernel.Hooks
public import Kernel.Feature.Subscriptions.Conditions
public import Kernel.Feature.Subscriptions.Delivery

/-! # Subscriptions: catch Events, boundaries, Event Sub-Process starts and Event-Based Gateway arms

Owns matching on `Trigger`; `Kernel.Timer.resolve` owns resolving a `TimerSchedule`. A Timer, Message or Signal trigger
opens one item; the triggers that `Kernel.Feature.Propagation` delivers (Error, Escalation, Compensation, Cancel) open
nothing and are found through `catches`.

Firing rules: a Timer fires only at exactly its deadline, which becomes the logical time; a Message fires only on its
own channel, with a payload exactly when the subscription writes one and its correlation accepted; a Signal fires only
on its own address; either carries variables only where the profile installs them. Anything else is `rejected` and changes nothing.

A subscription's item holds a reservation (`State.openSubscription`) that its firing begins. A boundary item is
attached to its host occurrence; the arms of one Event-Based Gateway are attached to the gateway's occurrence. A
firing that ends other items (a gateway arm its siblings, an interrupting boundary its host's items, an interrupting
Event Sub-Process start its parent scope's) withdraws them in its own micro-step, though the completion or cancellation
that ends them is queued: several Conditional items can be true in one step, and a firing queued after this one must
find them closed (BPMN 2.0.2 §10.5.6: a gateway takes only its first event).
-/

public section

namespace Kernel.Feature.Subscriptions

/-- The Correlation rule a Message firing rechecks, which `Kernel.Registry` fills with
`Kernel.Feature.Correlation.correlationAccepts`, and the job a marked boundary's firing stands (R-37), which it fills with
`Kernel.Feature.Flow.standBefore`, since features never import each other. -/
structure SubscriptionsHooks where
  correlationAccepts : Ctx → State → ScopeOccurrenceId → Trigger → List CorrelationMatch → Except Failure Bool :=
    fun _ _ _ _ _ => .error (.semanticFailure .invariant "subscriptions-correlation") -- a registry without the hook
  standBefore : Ctx → ElementId → Option FlowId → ScopeOccurrenceId → State → Outcome :=
    fun _ _ _ _ _ => .error (.semanticFailure .invariant "subscriptions-standBefore") -- a registry without the hook

/-- Where a subscription is armed: what a Timer value given by an expression reads (`values`), what a Message name
given by an expression reads (`names`), and whether the subscription may fire again (`repeats`: a non-interrupting
boundary or Event Sub-Process start). CIB resolves a Message name when the subscription's scope execution is initialized
(`ExecutionEntity.java:409-413`), before the host's input mappings and a root's start variables, and a Timer value after
them (`PvmExecutionImpl.java:278-292`, `:1304-1318`). -/
structure Arming where
  values : EvalContext
  names : EvalContext := values
  repeats : Bool := false
  /-- The priority source of the job a Timer subscription creates (`Program.jobPrioritySource` of its element),
  evaluated from `values` as the Timer opens (`timerDetail`). Every arming names it, so no site's Timer loses it. -/
  jobPriority : Option ValueSource

/-- A Message name, an expression's resolved once when the subscription opens (PC-MESSAGE-01). The channel addresses the
subscription; the name is kept for an engine-wide publication under `MessageNames.addresses` (CIB-LIM-0022). CIB casts
the value to a String (`EventSubscriptionDeclaration.java:172-184`): a failure or another type rolls the arming back,
and `null` or `""` opens a subscription no name reaches, which the kernel does not claim. -/
def resolveName (ctx : Ctx) (context : EvalContext) : Option ValueSource → Except Failure (Option String)
  | none => .ok none
  | some (.literal text) => .ok (some text)
  | some (.expression body) =>
    match ctx.evaluate context body with
    | .value value =>
      match value with
      -- dynamic-only(extension CIB-INT-0024): the resolved name is the run's data.
      | .string "" | .null _ => .error (.unsupported "message-name-empty")
      | .string text =>
        -- dynamic-only(capacity CIB-LIM-0142): the resolved name is the run's data.
        if nameWithinBound text then .ok (some text) else .error (.unsupported "message-name-bound")
      -- dynamic-only(mechanism PLAN:A3): admission refuses every Double and Date source (`value.double`, `value.date`)
      | .double _ | .date _ => .error (.unsupported "value-kind")
      | .bool _ | .int _ _ | .decimal _ _ | .stringList _ | .list _ | .map _ => .error (.rolledBack "message-name-type")
    | .failure code => .error (.rolledBack code)
    | .unsupported code => .error (.unsupported code)
    | .request request => .error (.request request)

/-- The address a Signal subscription opens with (PC-SIGNAL-02): its `signalRef` under `SignalNames.identifier`, else
its name (CIB-INT-0028), an expression's resolved once when the subscription opens (CIB-EXT-0041). CIB casts the value to
a String as it does a Message name (`EventSubscriptionDeclaration.java:172-184`): a failure or another type rolls the
arming back, and `null` or `""` opens a subscription the kernel does not claim. -/
def signalAddress (ctx : Ctx) (context : EvalContext) (trigger : SignalTrigger) : Except Failure SignalAddress :=
  match ctx.program.options.signalNames, trigger.signalRef, trigger.name with
  | .identifier, some ref, _ => .ok (.qualified ref)
  | .addresses, _, some (.literal text) => .ok (.named text)
  | .addresses, _, some (.expression body) =>
    match ctx.evaluate context body with
    | .value value =>
      match value with
      -- dynamic-only(extension CIB-EXT-0041): the resolved name is the run's data.
      | .string "" | .null _ => .error (.unsupported "signal-name-empty")
      | .string text =>
        -- dynamic-only(capacity CIB-LIM-0142): the resolved name is the run's data.
        if nameWithinBound text then .ok (.named text) else .error (.unsupported "signal-name-bound")
      -- dynamic-only(mechanism PLAN:A3): admission refuses every Double and Date source (`value.double`, `value.date`)
      | .double _ | .date _ => .error (.unsupported "value-kind")
      | .bool _ | .int _ _ | .decimal _ _ | .stringList _ | .list _ | .map _ => .error (.rolledBack "signal-name-type")
    | .failure code => .error (.rolledBack code)
    | .unsupported code => .error (.unsupported code)
    | .request request => .error (.request request)
  -- Admission refuses both (`signal.unspecified`, `signal.unnamed`).
  | .identifier, none, _ => .error (.unsupported "signal-unspecified")
  | .addresses, _, none => .error (.unsupported "signal-unnamed")

/-- The text a Timer value holds when it is armed: a literal's, or an expression's String value, evaluated once
(`TimerDeclarationImpl.java:109-153`, PC-TIMER-03). A failure or a value that is no String is CIB's
`ProcessEngineException` at arming, which rolls back the input that reached it; `true` marks an evaluated value. -/
def timerText (ctx : Ctx) (context : EvalContext) : ValueSource → Except Failure (String × Bool)
  | .literal text => .ok (text, false)
  | .expression body =>
    match ctx.evaluate context body with
    | .value value =>
      match value with
      | .string text => .ok (text, true)
      -- dynamic-only(mechanism PLAN:A3): admission refuses every Double and Date source (`value.double`, `value.date`)
      | .double _ | .date _ => .error (.unsupported "value-kind")
      | .null _ | .bool _ | .int _ _ | .decimal _ _ | .stringList _ | .list _ | .map _ =>
        .error (.rolledBack "timer-value-type")
    | .failure code => .error (.rolledBack code)
    | .unsupported code => .error (.unsupported code)
    | .request request => .error (.request request)

/-- A Timer armed at `context.nowMs`, classified by the one Timer lexeme rule (`Kernel.Timer.classify`), the dialect
of a cycle read from its text as CIB reads it (`CycleBusinessCalendar.java:55`). A lexeme outside the subset is
`unsupported`, statically refused when it is a literal; a malformed one rolls back an evaluated value always and a
literal under `MalformedTimer.rollsBackArming`. A site that fires once keeps only the first occurrence. -/
def timerDetail (ctx : Ctx) (arming : Arming) (trigger : TimerTrigger) : Except Failure TimerDetail := do
  let (kind, value) : Timer.Kind × ValueSource := match trigger.schedule with
    | .duration value => (.duration, value)
    | .date value => (.date, value)
    | .cycle value _ => (.cycle, value)
  let (text, evaluated) ← timerText ctx arming.values value
  match Timer.classify kind text with
  | .admitted parsed =>
    match Timer.armAt arming.values.nowMs parsed with
    | some armed =>
      let priority ← jobPriority ctx arming.values arming.jobPriority
      .ok { deadlineMs := armed.deadlineMs, recurrence := if arming.repeats then armed.recurrence else none, priority }
    -- dynamic-only(capacity CIB-LIM-0003): the deadline depends on the arming instant.
    | none => .error (.unsupported "timer-deadline")
  -- dynamic-only(via Code.dynamic): an evaluated lexeme's code is the run-time twin of its admission refusal
  | .outside code => .error (.unsupported code.dynamic)
  | .malformed code =>
    if evaluated || ctx.program.options.malformedTimer == .rollsBackArming then .error (.rolledBack code.dynamic)
    -- dynamic-only(via Code.dynamic): an evaluated lexeme's code is the run-time twin of its admission refusal
    else .error (.unsupported code.dynamic)

/-- The Timer of a User Task's timeout listener, which may repeat (`TimerDeclarationImpl.java`, R-N4), its job's priority
the task's, the inner activity's of a looping one (`BpmnParse.java:3107`). -/
def timeoutDetail (ctx : Ctx) (context : EvalContext) (task : ElementId) (trigger : TimerTrigger) :
    Except Failure TimerDetail :=
  timerDetail ctx { values := context, repeats := true, jobPriority := ctx.program.jobPrioritySource task true } trigger

/-- The item a subscription opens, or `none` for a trigger that propagation delivers. -/
def waitKind (ctx : Ctx) (arming : Arming) (subscription : Subscription) : Except Failure (Option OpenKind) :=
  match subscription.trigger with
  | .timer trigger => (some ∘ OpenKind.timer) <$> timerDetail ctx arming trigger
  | .message trigger => do
    let name ← resolveName ctx arming.names trigger.name
    let channel := trigger.channel
    -- Admission refuses it (`message.correlation.keys`).
    if trigger.correlation.length > 1 then throw (.unsupported "message-correlation-keys")
    pure (some (.message { channel, payload := !subscription.outputs.isEmpty, criteria := trigger.correlation.map (·.key),
                           name := if ctx.program.options.messageNames == .addresses then name else none }))
  | .signal trigger => do pure (some (.signal { address := ← signalAddress ctx arming.names trigger }))
  | .condition trigger =>
    .ok (some (.conditional { variableName := trigger.variableName, variableEvents := trigger.variableEvents }))
  | .error _ => .ok none
  | .escalation _ => .ok none
  | .compensation => .ok none
  | .cancel => .ok none
  -- Admission refuses every unlisted definition (`Kernel.Admission.Subscriptions.unlisted`).
  | .unlisted _ => .error (.semanticFailure .invariant "subscription-unlisted-trigger")

/-- Open a subscription's item, unevaluated; a trigger that propagation delivers opens none. -/
def subscribe (ctx : Ctx) (arming : Arming) (state : State) (subscription : Subscription) (element : ElementId)
    (scope : ScopeOccurrenceId) (site : ItemSite) : Outcome := do
  match ← waitKind ctx arming subscription with
  | none => pure state
  | some kind => pure (state.openSubscription kind element scope site).1

/-- What the variables visible from `scope`'s parent read, without `scope`'s own: none at a root or a called root,
whose start or call variables CIB sets after it subscribes (`PvmExecutionImpl.java:278-286`). -/
def enclosingContext (program : Program) (state : State) (scope : ScopeOccurrenceId) : EvalContext :=
  let parent := if state.calledRoot scope then none else (state.scopeOf? scope).bind (·.parent)
  { variables := (parent.map (state.visible program)).getD [], nowMs := state.logicalTimeMs,
    bounds := program.options.bounds }

/-- The start Event of an Event Sub-Process. -/
def startEvent? (ctx : Ctx) (eventSubProcess : ElementId) : Option ElementId :=
  (ctx.program.children (some eventSubProcess)).findSome? fun child => child.start?.map (·.1.id)

/-- Whether firing `item` interrupts the begun occurrence `host`: an interrupting boundary of it, or a withdrawal whose
region holds its scope occurrence or the scope occurrence `opened` its entry entered (`PvmExecutionImpl.java:2108`: the
behaviour runs only while the execution is still on the same activity instance). -/
def interrupts (ctx : Ctx) (state : State) (host : Occurrence) (opened : Option ScopeOccurrenceId) (item : OpenItem) :
    Bool :=
  (withdrawal ctx item).any fun withdraw =>
    withdraw.removes host.id || (withdraw.region state).contains host.scope || opened.any (withdraw.region state).contains

/-- Open an Event-Based Gateway's arms inside the begin of its occurrence `host`: one subscription per arm, the catch
Events the gateway's outgoing flows reach, attached to the occurrence in its scope occurrence. A Receive Task arm would
need the work feature's wait and is refused (`gateway.eventBased.receiveArm` at admission). -/
def gatewayArms (ctx : Ctx) (host : Occurrence) (payload : GatewayPayload) (state : State) : Outcome :=
  payload.outgoing.foldlM (init := state) fun state flow =>
    let arm := (ctx.program.target? flow).bind ctx.program.element? |>.bind fun target =>
      target.event?.bind fun (header, event) => event.catch?.map (header.id, ·)
    match arm with
    | some (element, subscription) =>
      subscribe ctx { values := state.evalContext ctx.program host.scope, jobPriority := ctx.program.jobPrioritySource element false }
        state subscription element host.scope
        (.arm host.id)
    | none => .error (.unsupported "gateway-event-based-receive-arm")

/-- Open, when `boundaries` asks, what a begun occurrence's element attaches to it: an Activity's boundaries, or an
Event-Based Gateway's arms (`gatewayArms`). -/
def openHost (ctx : Ctx) (host : Occurrence) (boundaries : Bool) (state : State) : Outcome :=
  if !boundaries then .ok state else
  match (ctx.program.element? host.element).bind (·.envelope?) with
  | none =>
    match (ctx.program.element? host.element).bind (·.gateway?) with
    | some (_, payload) => gatewayArms ctx host payload state
    | none => .error (.semanticFailure .invariant "arm-without-envelope")
  | some envelope =>
    envelope.boundaries.foldlM (init := state) fun state boundary =>
      let arming : Arming :=
        { values := state.evalContext ctx.program (state.ownScope host.id host.scope),
          names := state.evalContext ctx.program host.scope, repeats := !boundary.interrupting,
          jobPriority := ctx.program.jobPrioritySource boundary.id false }
      subscribe ctx arming state boundary.subscription boundary.id host.scope (.boundary host.id)

/-- Open the item of an Event Sub-Process's start in `scope`, none for a start that opens none. Such a start needs no
start Event: a Compensation Event Sub-Process's trigger is carried by its `ScopeKind`. -/
def openStart (ctx : Ctx) (scope : ScopeOccurrenceId) (state : State) (start : Option ElementId)
    (subscription : Subscription) (interrupting : Bool) : Outcome := do
  let arming : Arming :=
    { values := state.evalContext ctx.program scope, names := enclosingContext ctx.program state scope
      repeats := !interrupting, jobPriority := start.bind (ctx.program.jobPrioritySource · false) }
  match start, ← waitKind ctx arming subscription with
  | some start, _ => subscribe ctx arming state subscription start scope .start
  | none, none => .ok state
  | none, some _ => .error (.semanticFailure .invariant "event-subprocess-without-start")

/-- Open the Event Sub-Process starts of the scope occurrence `scope` (`State.childrenOf`: a called root's are its called
process's) as passive items on their start Events. -/
def openStarts (ctx : Ctx) (scope : ScopeOccurrenceId) (state : State) : Outcome :=
  (state.childrenOf ctx.program scope).foldlM (init := state) fun state child =>
    match child.scope?.bind fun (header, payload) => (ctx.eventStart payload).map (header.id, ·) with
    | none => .ok state
    | some (eventSubProcess, subscription, interrupting) =>
      openStart ctx scope state (startEvent? ctx eventSubProcess) subscription interrupting

/-- `Hooks.openRoot`: open the root's Event Sub-Process starts. -/
def openRoot (ctx : Ctx) (state : State) : Outcome :=
  openStarts ctx State.root state

/-- `Hooks.openBegun`: open, inside the begin of `host`, what its element attaches to it when `boundaries` asks
(`openHost`), then the Event Sub-Process starts of the scope occurrence `opened` its entry entered (`openStarts`). The
root's starts stand already when a root start begins, begun or stood as a job (`openRoot`, `Step.openRootStart`). -/
def openBegun (ctx : Ctx) (host : Occurrence) (boundaries : Bool) (opened : Option ScopeOccurrenceId) (state : State) :
    Outcome := do
  let state ← openHost ctx host boundaries state
  match opened with
  | none => pure state
  | some scope =>
    if scope == State.root && (ctx.program.rootStart? host.element).isSome then pure state
    else openStarts ctx scope state

/-- The items standing on the Event Sub-Process starts of the scope occurrence `scope`, in the starts' order. An
interrupting start that fired while the root's start stood as a job withdrew that job (`fireEventStart`), so at the job's
run each start still has its one item. -/
def standingStarts (ctx : Ctx) (state : State) (scope : ScopeOccurrenceId) : List OpenItem :=
  (state.childrenOf ctx.program scope).filterMap fun child => do
    let (header, payload) ← child.scope?
    let _ ← ctx.eventStart payload
    let start ← startEvent? ctx header.id
    (itemsIn state.elements state.openItems (·.byElement) start.value).find? fun item => item.scope == scope && item.passive

/-- Whether `item` is one the begin of `host` opens: hung on it, its own, or a start in the scope occurrence it entered. -/
def opensItem (host : Occurrence) (opened : Option ScopeOccurrenceId) (item : OpenItem) : Bool :=
  item.id.occurrence == host.id || item.attachedTo == some host.id || opened.any (item.scope == ·)

/-- `Hooks.evaluateBegun`: the first evaluation (R-69's stage 4b) of the Conditionals the begin of `host` opened, its
boundaries or arms when `boundaries` asks and the Event Sub-Process starts of the scope occurrence `opened`; the answer
is whether a firing interrupts `host` (`interrupts`). The host's items and those starts are enabled together (BPMN 2.0.2
§13.5.3, §13.5.4), so it is one evaluation, whose contests join (SUBSCRIPTIONS-SPEC "Conditions", CIB-LIM-0053). A
Call's called root opens nothing here: its starts belong to its start Event's begin, inside the Call's behaviour, as CIB
starts the called instance from `CallActivityBehavior.execute`; nor does a Multi-Instance body, whose instances' scopes
open as they begin. The items are read off the state (`State.attachedItems`, DC21) and ordered as they were opened.
The start listeners' `writes` are offered first to every open item but these (`offerBeside`, `opensItem`), which their
evaluation reads instead, so no item is evaluated twice for one write; a firing of that offer interrupts `host` too. A
completion's end listeners' writes come here with nothing to open or evaluate (`Step.listenEnd`), so they reach every open
item. -/
def evaluateBegun (ctx : Ctx) (host : Occurrence) (boundaries : Bool) (opened : Option ScopeOccurrenceId)
    (writes : List WriteEvent) (state : State) : Except Failure (State × Bool) := do
  let (state, wrote) ← offerBeside (opensItem host opened) ctx writes state
  let attached := if boundaries then inOpenOrder ctx.positionLe (state.attachedItems host.id) else []
  let (state, fired) ← evaluateItems ctx (attached ++ (opened.map (standingStarts ctx state)).getD []) state
  let (firings, dropped) ← resolveContests ctx state [] fired
  let state := fireAll none firings (state.recordDropped dropped)
  pure (state, (wrote ++ firings).any (interrupts ctx state host opened))

/-- `Hooks.evaluateRoot`: the first evaluation of the root's Event Sub-Process starts at a root start that begins, as
`evaluateBegun` evaluates a begun occurrence's, but before the start Event begins: CIB dispatches a starting instance's
delayed variable events before it starts the start activity (`PvmAtomicOperationProcessStart.java:67`, `:75`). `writes`
are offered first to every open item but those starts, which their evaluation reads instead; the answer is whether a
firing withdraws a region that holds the root, so the start Event does not begin. -/
def evaluateRoot (ctx : Ctx) (writes : List WriteEvent) (state : State) : Except Failure (State × Bool) := do
  let (state, wrote) ← offerBeside (·.scope == State.root) ctx writes state
  let (state, fired) ← evaluateItems ctx (standingStarts ctx state State.root) state
  let (firings, dropped) ← resolveContests ctx state [] fired
  let state := fireAll none firings (state.recordDropped dropped)
  pure (state, (wrote ++ firings).any fun item =>
    (withdrawal ctx item).any fun withdraw => (withdraw.region state).contains State.root)

/-- `Hooks.evaluateTaken`: a take's listener writes offered to every open item (`offerBeside`), as CIB dispatches the
variable events of a take listener before the transition goes on; the answer is whether a firing removes the scope
occurrence `scope` the flow lies in, whose target then does not begin. -/
def evaluateTaken (ctx : Ctx) (scope : ScopeOccurrenceId) (writes : List WriteEvent) (state : State) :
    Except Failure (State × Bool) := do
  let (state, wrote) ← offerBeside (fun _ => false) ctx writes state
  pure (state, wrote.any fun item => (withdrawal ctx item).any fun withdraw => (withdraw.region state).contains scope)

/-! ## Root start triggers -/

/-- The address a root Signal start subscribes to: its Signal's QName under `SignalNames.identifier` (BPMN 2.0.2
Table 10.100), its name under `addresses`, which admission holds literal at a root start (`start.signalNameExpression`). -/
def startAddress (options : ProfileOptions) (trigger : SignalTrigger) : Option SignalAddress :=
  match options.signalNames with
  | .identifier => trigger.signalRef.map .qualified
  | .addresses => (trigger.name.bind ValueSource.literal?).map .named

/-- Whether a Conditional root start holds for `input`: evaluated over the submitted variables alone, in a fresh
instance's root scope, as CIB evaluates it in a temporary execution (`DefaultConditionHandler.java:121-134`); a
`variableName` the input does not submit makes it false, and the predicate reads as every Conditional one does. -/
def conditionHolds (ctx : Ctx) (input : StartInput) (trigger : ConditionTrigger) : Except Failure Bool :=
  if trigger.variableName.any fun name => !input.variables.any (·.1 == name) then .ok false
  else
    let submitted := { State.initial input.instanceId input.variables input.businessKey with
      logicalTimeMs := input.atMs.getD 0 }
    predicateHolds ctx submitted State.root trigger.condition

/-- Whether `input`'s trigger fires a start with `subscription` (`Kernel.Feature.Starts`, through `StartsHooks.fires`). A none trigger names its start by identifier and
consumes its trigger itself. -/
def fires (ctx : Ctx) (input : StartInput) (subscription : Option Subscription) : Except Failure Bool :=
  match input.trigger, (subscription.map (·.trigger) : Option Trigger) with
  | .none, none | .none, some (.timer _) | .none, some (.message _) | .none, some (.signal _)
  | .none, some (.condition _) | .none, some (.error _) | .none, some (.escalation _) | .none, some .compensation
  | .none, some .cancel | .none, some (.unlisted _) => .ok true
  | _, none => .ok false
  | .timer _, some (.timer _) => .ok true
  | .message channel _, some (.message subscribed) => .ok (subscribed.channel == channel)
  | .signal address _, some (.signal subscribed) =>
    .ok ((startAddress ctx.program.options subscribed).any address.matches)
  | .condition, some (.condition trigger) => conditionHolds ctx input trigger
  | _, some (.timer _) | _, some (.message _) | _, some (.signal _) | _, some (.condition _) | _, some (.error _)
  | _, some (.escalation _) | _, some .compensation | _, some .cancel | _, some (.unlisted _) => .ok false

/-! ## Firing -/

/-- Check that `fired` may fire `item` and return the state at the firing's logical time with the values the
subscription writes. A Message delivery's correlation must be accepted (`SubscriptionsHooks.correlationAccepts`); the
target rechecks it rather than trusting the population's selection (specification, global command). Its own variables
follow the mapped outputs, as CIB's `setVariables` follows the payload (CIB-EXT-0025); `delivered` admits them only
under `DeliveryVariables.installs`. Every firing `Kernel.Step` hands on waits for its item (`Laws.State.FiredFits`), so
`not-a-timer`, `not-a-message-subscription`, `not-a-signal-subscription` and `not-a-conditional-subscription` are
unreachable from a well-formed state (`Laws.Subscriptions.admitFiring_timer` and its siblings); the checks stay. -/
def admitFiring (hooks : SubscriptionsHooks) (ctx : Ctx) (subscription : Subscription) (item : OpenItem) (fired : Fired)
    (state : State) : Except Failure (State × List (String × Value)) :=
  let view := item.kind.view
  match fired with
  | .timer at_ =>
    match view.deadlineMs with
    | some deadlineMs =>
      if at_ == deadlineMs && deadlineMs ≤ state.logicalTimeMs then .ok (state, [])
      else .error (.rejected "timer-not-due")
    | none => .error (.rejected "not-a-timer")
  | .message delivery => do
    admitValues ctx.program.options.bounds delivery.payload.toList
    match view.channel with
    | none => .error (.rejected "not-a-message-subscription")
    | some channel =>
      if delivery.trigger.channel? != some channel then .error (.rejected "message-channel-mismatch")
      else do
        let correlated ← hooks.correlationAccepts ctx state item.scope subscription.trigger delivery.correlation
        if !correlated then .error (.rejected "message-correlation-mismatch")
        else
          let mapped ← match view.payload, delivery.payload with
            | true, some payload => payloadBindings ctx state.logicalTimeMs subscription.outputs payload
            | true, none => .error (.rejected "message-payload-required")
            | false, some _ => .error (.rejected "message-payload-not-accepted")
            | false, none => .ok []
          admitValues ctx.program.options.bounds (delivery.variables.map (·.2))
          .ok (state, mapped ++ delivery.variables)
  | .signal firing =>
    match view.signal, signalDelivered firing.trigger with
    | some detail, some address =>
      if !address.matches detail.address then .error (.rejected "unknown-signal-subscription")
      else if firing.payload.isSome then .error (.rejected "signal-payload-not-accepted")
      else (state, ·) <$> signalVariables ctx firing.variables
    | some _, none | none, _ => .error (.rejected "not-a-signal-subscription")
  -- Only `Conditions.fireAll` fires a Conditional item, once its predicate held and its contest is resolved.
  | .condition _ => if view.conditional.isSome then .ok (state, []) else .error (.rejected "not-a-conditional-subscription")

/-- What remains of a fired subscription that does not interrupt: a Message subscription stays open with the same
identity, a cycle Timer opens its next occurrence (`TimerDetail.followUp`) keeping its attachment, and any other Timer closes. The
result is the reservation the firing may begin, `none` when the item stays open, whose identity then remains the
subscription's. -/
def afterFiring (state : State) (item : OpenItem) : State × Option OccurrenceId :=
  match item.kind.view.timer with
  | none => (state, none)
  | some timer =>
    let closed := state.closeItem item.id
    match timer.followUp with
    | none => (closed, some item.id.occurrence)
    | some next =>
      ((closed.openSubscription (.timer next) item.element item.scope item.site).1, some item.id.occurrence)

/-- A boundary marked `asyncBefore` fired (R-37): CIB writes the trigger's payload and cancels an interrupting boundary's
host at the firing, then makes the boundary's start a job (`EventHandlerImpl.java:55-74`, `PvmExecutionImpl.java:632-648`).
The host's withdrawal drops the fired item with its reservation, as it hangs on the host, and a Message item that does
not interrupt stays open with its own; the values are written outward from the item's scope occurrence, the host's, and
the job stands there on the boundary's job counter (`SubscriptionsHooks.standBefore`), whose run begins the boundary
afresh (`fireJob`). -/
def standBoundary (hooks : SubscriptionsHooks) (ctx : Ctx) (boundary : Boundary) (host : OccurrenceId) (item : OpenItem)
    (values : List (String × Value)) (state : State) : Outcome :=
  let stood (fired : State) : Outcome :=
    let written := fired.signal (.write item.scope values { rule := .outward, source := fired.scopeSource item.scope })
    if written.stands item.scope then hooks.standBefore ctx boundary.id none item.scope written
    else .error (.semanticFailure .invariant "boundary-scope-gone")
  if boundary.interrupting then
    if (state.occurrence? host).isNone then .error (.semanticFailure .invariant "boundary-host-gone")
    else stood (((state.withdrawOccurrence host).withdrawHeldOf host).signal (.cancel host))
  else
    match afterFiring state item with
    | (state, none) => stood state
    -- dynamic-only(mechanism CIB-LIM-0139): admission refuses every boundary's `asyncBefore` (`job.asynchronous.boundary`);
    -- dropping the closed Timer's reservation is a removal of a record no frame record (`FrameAlongside`) carries.
    | (_, some _) => .error (.unsupported "job.asynchronous.repeatingTimerBoundary")

/-- A boundary fired on its `host` (`ItemSite.boundary`): an interrupting one cancels its host, a non-interrupting one leaves
it running; either way the boundary's occurrence begins and leaves on its flows in the host's scope (BPMN 2.0.2 §13.5.3,
§10.5.6), or, where the boundary is marked `asyncBefore`, its job stands instead (`standBoundary`). Values that name a
local of the host's own frame are refused (`hostLocalFree`). -/
def fireBoundary (hooks : SubscriptionsHooks) (ctx : Ctx) (boundary : Boundary) (host : OccurrenceId) (item : OpenItem)
    (fired : Fired) (state : State) : Outcome := do
  let (state, values) ← admitFiring hooks ctx boundary.subscription item fired state
  hostLocalFree state host values
  if boundary.envelope.asyncBefore then standBoundary hooks ctx boundary host item values state
  else if boundary.interrupting then
    if (state.occurrence? host).isNone then .error (.semanticFailure .invariant "boundary-host-gone")
    else
      .ok (boundary.fire (some host) (some item.id.occurrence) item.scope values
        (((state.closeItem item.id).withdrawOccurrence host).withdrawHeldOf host))
  else
    let (state, reserved) := afterFiring state item
    .ok (boundary.fire none reserved item.scope values state)

/-- A catch Event fired; an Event-Based Gateway arm (`ItemSite.arm`) also completes its `gateway`, which disarms the other
arms. CIB sets the values on the catch's own execution (`EventHandlerImpl.java:56-58`), so one of a name the catch's
frame holds (R-16) is that local and ends with the catch; the others are written outward. -/
def fireCatch (hooks : SubscriptionsHooks) (ctx : Ctx) (subscription : Subscription) (gateway : Option OccurrenceId)
    (item : OpenItem) (fired : Fired) (state : State) : Outcome := do
  let (state, values) ← admitFiring hooks ctx subscription item fired state
  let state := state.closeItem item.id
  let state := match gateway with
    | some gateway => (state.disarm gateway).signal (.complete gateway (.flows []) (.values []) .outward)
    | none => state
  let held := ((state.localScope? item.id.occurrence).map state.ownVariables).getD []
  let outward := values.filter fun (name, _) => !held.any (·.1 == name)
  .ok (state.signal (.complete item.id.occurrence .outgoing (.values outward) .outward))

/-- An Event Sub-Process start fired: an interrupting start closes and at once withdraws the boundaries of the
Sub-Process it interrupts (`State.withdrawHost`, CIB-INT-0044) and every item inside its scope occurrence, so a later
receiver of the same stimulus finds them gone; a non-interrupting one continues as `afterFiring` says. The scopes
feature starts the occurrence, which begins the start Event with the reservation, if any; the values
the firing admitted are written outward from the new occurrence once it is entered (`Step.writeStart`), never installed
as its locals. A start that stands its `asyncBefore` as a job (`Program.standingEventStart?`, R-37) hands the Event
Sub-Process no reservation, since the job's run begins the start afresh: an interrupting one's reservation goes with the
scope occurrence it clears, as it lies there; a closed Timer's, which nothing would clear, is refused. -/
def fireEventStart (hooks : SubscriptionsHooks) (ctx : Ctx) (eventSubProcess : ElementId) (item : OpenItem) (fired : Fired) (state : State) :
    Outcome := do
  let start := (ctx.program.element? eventSubProcess).bind (·.scope?) |>.bind fun (_, payload) => ctx.eventStart payload
  match start with
  | none => .error (.semanticFailure .invariant "event-start-without-event-subprocess")
  | some (subscription, interrupting) =>
    let (state, values) ← admitFiring hooks ctx subscription item fired state
    let standing := ctx.program.standingEventStart? eventSubProcess == some item.element
    if interrupting then
      let cleared := (((state.closeItem item.id).withdrawHost item.scope).withdrawInside item.scope).withdrawHeld item.scope
      .ok (cleared.signal (.begin { element := eventSubProcess, scope := item.scope, writes := values
                                    inner := if standing then none else some item.id.occurrence }))
    else
      let (state, inner) := afterFiring state item
      -- dynamic-only(mechanism CIB-LIM-0139): admission refuses every start's mark (`job.asynchronous.start`); dropping
      -- the closed Timer's reservation (R-37) is a removal of a record no frame record (`FrameAlongside`) carries.
      if standing && inner.isSome then .error (.unsupported "job.asynchronous.repeatingTimerStart")
      else .ok (state.signal (.begin { element := eventSubProcess, scope := item.scope, writes := values, inner }))

/-- A Multi-Instance instance's job ran (R-01): its item closes and the instance's staged reservation, which the job
stands on, begins in the instance's scope occurrence, continuing into its body as the reservation says. The run is its
input's first work (`Laws.State.InputStart`), so it is the input's only start of the element (`BeginsInOrder`). -/
def fireInstance (item : OpenItem) (state : State) : Outcome :=
  match state.occurrence? item.id.occurrence with
  | some held =>
    let request : BeginRequest :=
      { element := item.element, scope := item.scope, continuation := held.continuation, reserved := some held.id }
    .ok ((state.closeItem item.id).signal (.begin request))
  | none => .error (.semanticFailure .invariant "job-instance-without-anchor")

/-- An asynchronous continuation's job ran (PLAN:J design D): its item closes and its anchor, an unbegun reservation on the
element's job counter, completes, whose facts the published journal drops (`Host.publicJournal`). An `after` job's
anchor leaves by the flow the job stands for, so the completion's outflow moves a fresh token on it, which passes the
`asyncAfter` its anchor's counter stood for (`Flow.leaveBy`); a `before` job's leaves by none, and the element begins
afresh where the job stood, arriving by the flow that opened the job, if any. A `finish` job's anchor leaves by none, which ends
the path where its element has no outgoing flow, so the scope's idle check ends the scope or the instance in this run, as
CIB's deferred `ACTIVITY_END` does (`PvmAtomicOperationActivityEnd.java:75-106`). A boundary's job reads the boundary's
own flows (`Program.outgoing?`). A flow the element or boundary does not list, one that does not end at it, or a
`finish` job of an element or boundary with an outgoing flow is an invariant failure. -/
def fireJob (ctx : Ctx) (item : OpenItem) (job : JobDetail) (state : State) : Outcome :=
  let outgoing := ctx.program.outgoing? item.element
  match job.phase with
  | .after flow =>
    if outgoing.any (·.contains flow) then
      .ok ((state.closeItem item.id).signal (.complete item.id.occurrence (.flows [flow]) (.values []) .outward))
    else .error (.semanticFailure .invariant "job-flow-unlisted")
  | .before incoming =>
    if incoming.all (ctx.program.target? · == some item.element) then
      let completed := (state.closeItem item.id).signal (.complete item.id.occurrence (.flows []) (.values []) .outward)
      match ctx.program.boundary? item.element with
      -- A boundary's job (R-37, `standBoundary`) runs the boundary afresh in its host's scope occurrence, leaving by
      -- its flows, as its firing would have without the mark.
      | some (_, boundary) => .ok (completed.signal (.occur item.element item.scope (.flows boundary.outgoing) [] .outward))
      | none => .ok (completed.signal (.begin { element := item.element, scope := item.scope, incoming }))
    else .error (.semanticFailure .invariant "job-arrival-elsewhere")
  | .finish =>
    if outgoing.any (·.isEmpty) then
      .ok ((state.closeItem item.id).signal (.complete item.id.occurrence (.flows []) (.values []) .outward))
    else .error (.semanticFailure .invariant "job-finish-with-outflow")
  -- An instance's `asyncAfter` job (R-04) completes its anchor by no flow, whose continuation counts the instance.
  | .counted => .ok ((state.closeItem item.id).signal (.complete item.id.occurrence (.flows []) (.values []) .outward))
  -- An instance's job stands at the `staged` site, which `trigger` hands to `fireInstance`
  -- (`Laws.Subscriptions.fireJob_unstaged`).
  | .staged => .error (.semanticFailure .invariant "job-instance-at-job-site")
  -- A Signal delivery job stands at the `delivery` site, which `trigger` hands to `fireDelivery`
  -- (`Laws.Subscriptions.fireJob_undelivered`).
  | .delivery => .error (.semanticFailure .invariant "job-delivery-at-job-site")
  -- A Compensation Event Sub-Process's job (R-07) stands in its handler context, whose key is the handler's child key of
  -- the run's (`JobPhase.Stands`): its anchor completes by no flow and the handler begins afresh there, continuing
  -- into that run. A key of another shape is unreachable (`Laws.Subscriptions.fireJob_handler`).
  | .handler =>
    match item.scope.parent?, item.scope.segments.head? with
    | some run, some segment =>
      if segment.element == item.element then
        .ok (((state.closeItem item.id).signal (.complete item.id.occurrence (.flows []) (.values []) .outward)).signal
          (.begin { element := item.element, scope := item.scope
                    continuation := .compensation (state.publishedIn ctx.program run) }))
      else .error (.semanticFailure .invariant "job-handler-elsewhere")
    | _, _ => .error (.semanticFailure .invariant "job-handler-without-run")

/-- `Hooks.setJobRetries`: the job or Timer item keeps waiting with `retries` left, CIB's `JobEntity#setRetries`
(`JobEntity.java:312-330`); a run that failed (`failed`) leaves its failure on it, and is due again where a retry cycle
moved it (`failedRun`; a Timer's deadline is its job's due date): a fall to none opens its incident, as its next generation (`JobDetail.failures`,
`TimerDetail.failures`), whose cancellation the profile fixes now, as an effect incident's (`Feature.Work.effectResult`);
a rise above none resolves it, and nothing holds a job's open (`JobDetail.incidentHeld`). A cycle Timer's first failure
also arms its next occurrence (`TimerDetail.followUp`), at the Timer's own site. -/
def setJobRetries (ctx : Ctx) (item : OpenItem) (retries : Nat) (failed : Option FailedRun) (state : State) : Outcome :=
  let dueMs := failed.bind (·.dueMs)
  match item.kind.view.job, item.kind.view.timer with
  | some job, _ =>
    let opens := retries == 0 && job.retries != some 0
    .ok (state.rekindItem item.id (.job { job with
      retries := some retries, dueMs := dueMs.getD job.dueMs, incidentHeld := false
      lastFailure := (failed.map (·.failure)) <|> job.lastFailure
      failures := if opens then job.failures + 1 else job.failures
      cancellable := if opens then ctx.program.options.incidentProcessCancellation else job.cancellable }))
  | none, some timer =>
    let opens := retries == 0 && timer.retries != some 0
    let waiting : OpenKind := .timer { timer with
      deadlineMs := dueMs.getD timer.deadlineMs, retries := some retries
      lastFailure := (failed.map (·.failure)) <|> timer.lastFailure
      failures := if opens then timer.failures + 1 else timer.failures
      cancellable := if opens then ctx.program.options.incidentProcessCancellation else timer.cancellable }
    match timer.followUp with
    | none => .ok (state.rekindItem item.id waiting)
    | some next => .ok ((state.openSubscription (.timer next) item.element item.scope item.site).1.rekindItem item.id waiting)
  | none, none => .error (.semanticFailure .invariant "job-retries-without-job")

/-- Whether the item is a job, an asynchronous continuation's or a Timer's, without retries left. CIB's job executor
acquires no such job (`Job.xml:193,367`), though `executeJob` would run one, so its firing is refused (CIB-LIM-0133); a
Timer whose incident is open is one, and stays a known Timer. -/
def retriesExhausted (view : WaitView) : Bool :=
  view.job.any (·.retries == some 0) || view.timer.any (·.incidentOpen)

/-- Whether `fired` fires a job due at `dueMs` (`JobDetail.dueMs`): at that time, which the clock has reached, as a Timer's
firing must name its deadline (`admitFiring`); CIB's job executor acquires a job only once it is due, and the CIB
runner executes one only at its due date (`CibSevenCommandExecutor.java:326`). A host that wakes later states the later
time as the input's own (`Step.inputHead`). -/
def jobDue (fired : Fired) (dueMs : Nat) (state : State) : Bool :=
  match fired with
  | .timer at_ => at_ == dueMs && dueMs ≤ state.logicalTimeMs
  | .message _ | .signal _ | .condition _ => false

/-- Whether `fired` is a Signal thrown with `camunda:async` (`SignalReach.scheduled`). -/
def scheduledSignal : Fired → Bool
  | .signal firing =>
    match firing.trigger with
    | .signal _ .scheduled => true
    | .signal _ .targeted | .signal _ .broadcast | .message _ => false
  | .timer _ | .message _ | .condition _ => false

/-- A Signal thrown with `camunda:async` at a catch Event or an Event-Based Gateway arm (R-35): a delivery job on the
catch's job counter, due now, hanging on `host`, the catch's occurrence or the gateway's, so it goes with it. CIB creates
one per subscription that declares a job, the intermediate catch's (`BpmnParse.java:3506-3527`), and drops the payload,
which its run does not carry (CIB-EXT-0073). Where CIB keeps the job once its subscription is gone and its execution
survives, running it as a no-op (`ProcessEventJobHandler.java:42-45`), the kernel withdraws it with its host
(CIB-LIM-0181). The host is begun in the item's scope occurrence, the catch's own wait being opened for its begun
occurrence (`State.openItem`) and an arm's gateway its attachment, so the check is unreachable from a well-formed state
(`Laws.Subscriptions.scheduleDelivery_hosted`). -/
def scheduleDelivery (item : OpenItem) (host : OccurrenceId) (state : State) : Outcome :=
  match state.occurrence? host with
  | some held =>
    if held.begun && held.scope == item.scope then
      .ok (state.openSubscription (.job { phase := .delivery, dueMs := state.logicalTimeMs }) item.element item.scope
        (.delivery held.id)).1
    else .error (.semanticFailure .invariant "delivery-host-unbegun")
  | none => .error (.semanticFailure .invariant "delivery-host-unbegun")

/-- The Signal item a delivery job at `element` on `host` delivers to: the catch's own wait or the gateway's arm there. -/
def deliveryTarget (state : State) (element : ElementId) (host : OccurrenceId) : Option (OpenItem × SignalWaitDetail) :=
  (itemList state.openItems).findSome? fun item =>
    if item.element == element && (item.id.occurrence == host || item.attachedTo == some host) then
      item.kind.view.signal.map (item, ·)
    else none

/-- A Signal delivery job's run (R-35): its anchor completes by no flow and the Signal item it delivers to fires with no
variables, as `eventReceived(null, false)` delivers none (`ProcessEventJobHandler.java:42-45`, `SignalEventHandler.java:61-73`).
With that item gone the run fires nothing, as CIB's job runs as a no-op once its subscription is gone (`:42-45`). -/
def fireDelivery (item : OpenItem) (host : OccurrenceId) (state : State) : Outcome :=
  let completed := (state.closeItem item.id).signal (.complete item.id.occurrence (.flows []) (.values []) .outward)
  match deliveryTarget state item.element host with
  | some (target, detail) => .ok (completed.signal (.fire target.id (.signal { trigger := .signal detail.address .broadcast })))
  | none => .ok completed

/-- `Hooks.trigger`: an item without retries left is refused (`retriesExhausted`); otherwise the item's site says what
fired: an asynchronous continuation's job (`fireJob`), which fires only when due (`jobDue`), a boundary on its host, an
Event-Based Gateway arm or a catch Event's own wait, or an Event Sub-Process start. A site whose element the program
does not declare as that site's is an invariant failure. Only a Timer's fire waits for a job, so `job-not-due` refuses
no other firing from a well-formed state (`Laws.Subscriptions.job_fired`); the check stays. -/
def trigger (hooks : SubscriptionsHooks) (ctx : Ctx) (item : OpenItem) (fired : Fired) (state : State) : Outcome :=
  if retriesExhausted item.kind.view then .error (.rejected "job-retries-exhausted") else
  let element := ctx.program.element? item.element
  let catchEvent := element.bind (·.event?) |>.bind fun (_, event) => event.catch?
  match item.site with
  | .job =>
    match item.kind.view.job with
    | some job => if jobDue fired job.dueMs state then fireJob ctx item job state else .error (.rejected "job-not-due")
    | none => .error (.semanticFailure .invariant "trigger-without-subscription")
  | .staged =>
    match item.kind.view.job with
    | some job => if jobDue fired job.dueMs state then fireInstance item state else .error (.rejected "job-not-due")
    | none => .error (.semanticFailure .invariant "trigger-without-subscription")
  | .boundary host =>
    match ctx.program.boundary? item.element with
    | some (_, boundary) => fireBoundary hooks ctx boundary host item fired state
    | none => .error (.semanticFailure .invariant "trigger-without-subscription")
  | .arm gateway =>
    match catchEvent with
    | some subscription =>
      if scheduledSignal fired then scheduleDelivery item gateway state
      else fireCatch hooks ctx subscription (some gateway) item fired state
    | none => .error (.semanticFailure .invariant "trigger-without-subscription")
  | .wait =>
    match catchEvent with
    | some subscription =>
      if scheduledSignal fired then scheduleDelivery item item.id.occurrence state
      else fireCatch hooks ctx subscription none item fired state
    | none => .error (.semanticFailure .invariant "trigger-without-subscription")
  | .start =>
    match element.bind (·.start?) |>.bind fun (header, _) => header.parent with
    | some eventSubProcess => fireEventStart hooks ctx eventSubProcess item fired state
    | none => .error (.semanticFailure .invariant "trigger-without-subscription")
  -- A timeout's Timer stands at its User Task, whose firings `Step.fireItem` hands to `Hooks.triggerActivity`.
  | .timeout _ _ => .error (.semanticFailure .invariant "trigger-without-subscription")
  | .delivery host =>
    match item.kind.view.job with
    | some job => if jobDue fired job.dueMs state then fireDelivery item host state else .error (.rejected "job-not-due")
    | none => .error (.semanticFailure .invariant "trigger-without-subscription")

/-- `Hooks.openCatch`: the catch Event's occurrence waits on its subscription, its item opened and not yet evaluated. What
the subscription needs reads the catch's frame where the begin entered it first, which it does for a Timer alone
(`Step.eventEntry`). -/
def openCatch (ctx : Ctx) (subscription : Subscription) (occurrence : Occurrence) (state : State) : Outcome := do
  let inside := state.ownScope occurrence.id occurrence.scope
  let arming : Arming :=
    { values := state.evalContext ctx.program inside, jobPriority := ctx.program.jobPrioritySource occurrence.element false }
  match ← waitKind ctx arming subscription with
  | some kind => .ok (state.openItem kind occurrence)
  -- Admission refuses every trigger reaching here (`event.catch.error`, `.escalation`, `.compensation`, `.cancel`); the
  -- code names the first.
  | none => .error (.unsupported "event-catch-error")

/-- `Hooks.behaveCatch`: the catch Event's own item, evaluated once where it is Conditional and fired when it holds. -/
def behaveCatch (ctx : Ctx) (occurrence : Occurrence) (state : State) : Outcome := do
  let (state, fired) ← evaluateItems ctx (state.ownItems occurrence.id) state
  pure (fireAll none fired state)

/-- `Hooks.leave`: a completing occurrence's attached items go. -/
def leave (_ : Ctx) (occurrence : Occurrence) (state : State) : Outcome :=
  .ok (state.disarm occurrence.id)

/-! ## Catching raised events -/

def errorFacts? : Raised → Option (String × Option String)
  | .error code message => some (code, message)
  | .escalation _ => none
  | .cancel => none

def escalationCode? : Raised → Option String
  | .escalation code => some code
  | .error _ _ => none
  | .cancel => none

/-- An exact code catches at precedence 0, a catch-all (no code) at 1: at one catching level an exact code precedes a
catch-all (CIB `ErrorEventDefinition#getPrecedence`, CIB-INT-0010; Table 10.88 lets both catch). -/
def codePrecedence (catcher : Option String) (code : String) : Option Nat :=
  match catcher with
  | some expected => if expected == code then some 0 else none
  | none => some 1

/-- A catch variable's write, when the catcher names one. -/
def caughtVariable (name : Option String) (value : Value) : List (String × Value) :=
  name.toList.map (·, value)

/-- `Ctx.catches`: how `trigger` catches `raised`, lower rank first, and what the catch writes (`camunda:errorCodeVariable`
and its siblings). -/
def catches (raised : Raised) (trigger : Trigger) : Option Catch :=
  match trigger with
  | .error catcher => do
    let (code, message) ← errorFacts? raised
    let rank ← codePrecedence catcher.code code
    pure { rank, writes := caughtVariable catcher.codeVariable (.string code) ++
      caughtVariable catcher.messageVariable (match message with | some text => .string text | none => .null .untyped) }
  | .escalation catcher => do
    let code ← escalationCode? raised
    let rank ← codePrecedence catcher.code code
    pure { rank, writes := caughtVariable catcher.codeVariable (.string code) }
  | .cancel => if raised.isCancel then some { rank := 0 } else none
  | .signal _ => none
  | .compensation => none
  | .timer _ => none
  | .message _ => none
  | .condition _ => none
  | .unlisted _ => none

/-- Whether an Event Sub-Process whose start is `start` and declares `isInterrupting` as `declared` interrupts its parent:
as declared, except a Compensation start, to which the attribute "cannot be applied" ([BPMN 2.0.2 Table
10.87](../../docs/reference/bpmn-2.0.2/README.md), "where it doesn't apply"; the
[compensation semantics](../../docs/kernel/semantics/COMPENSATION-SEMANTICS-SPEC.md) neither classify nor lower it):
its handler interrupts nothing, whatever the IL carries. Every reading of an Event Sub-Process's interruption passes
here: `Ctx.eventStart` at run time, `Kernel.Admission.Subscriptions.startInterrupts` at admission. -/
def startInterrupts (start : Subscription) (declared : Bool) : Bool :=
  match start.trigger with
  | .compensation => false
  | .error _ => declared
  | .escalation _ => declared
  | .cancel => declared
  | .signal _ => declared
  | .timer _ => declared
  | .message _ => declared
  | .condition _ => declared
  | .unlisted _ => declared

end Kernel.Feature.Subscriptions
