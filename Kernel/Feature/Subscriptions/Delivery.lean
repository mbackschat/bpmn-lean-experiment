module

public import Kernel.Hooks

/-! # Subscriptions: deliveries

Which open item a `deliver` input fires (`Hooks.delivered`): the Message subscription or Signal catch its occurrence
names, once the delivery's own rules admit it. `Kernel.Step` fires the item; this module only finds it, and owns what a
delivered payload and a Signal's variables write once `Kernel.Feature.Subscriptions.admitFiring` admits the firing, and
where a Message's local and triggered-scope variables land at each receiver (CIB-EXT-0025).
-/

public section

namespace Kernel.Feature.Subscriptions

/-- The open item `data` fires and its firing, or why the delivery is refused. A Message carries variables only under
`DeliveryVariables.installs` (CIB-EXT-0025) and a Signal only to a receiver of a broadcast; a targeted Signal needs
`occurrenceTargeted`. Only a Message sets local or triggered-scope variables, as only CIB's correlation builder offers
them (`MessageCorrelationBuilder#setVariablesLocal`, `#setVariablesToTriggeredScope`); where they land is the receiver's
(`Feature.Subscriptions.firedTargets`). CIB sets a correlation's own variables first and its local ones after
(`EventHandlerImpl.java:56-70`), where the kernel writes the own ones outward when the firing completes, after the local
ones, so a name in both is refused rather than given the opposite value (`delivery-variables-target-clash`). A delivery
on the unspecified channel carries no variables: CIB resumes an addressless Receive Task by an execution signal, whose
variables the profile leaves out (CIB-INT-0004). -/
def delivered (ctx : Ctx) (data : DeliveryInput) (state : State) : Except Failure (OpenItem × Fired) :=
  let carries := match data.trigger with
    | .message _ => ctx.program.options.deliveryVariables == .installs
    | .signal _ reach => reach == .broadcast
  let otherTargets := !data.localVariables.isEmpty || !data.triggeredScopeVariables.isEmpty
  if !data.variables.isEmpty && !carries then .error (.rejected "delivery-variables-not-admitted") else
  match data.trigger with
  | .message channel =>
    if otherTargets && !carries then .error (.rejected "delivery-variables-not-admitted") else
    if channel.messageId.isNone && (otherTargets || !data.variables.isEmpty) then
      -- dynamic-only(interpretation CIB-INT-0004): a delivery's lists are its caller's
      .error (.unsupported "delivery-variables-unspecified-message") else
    match item? ctx state data.occurrence (·.channel) with
    | none => .error (.rejected "unknown-message-subscription")
    | some item =>
      let targeted := data.localVariables ++ data.triggeredScopeVariables
      match admitValues ctx.program.options.bounds (targeted.map (·.2)) with
      | .error failure => .error failure
      | .ok () =>
        if data.variables.any fun (name, _) => targeted.any (·.1 == name) then
          -- dynamic-only(mechanism CIB-EXT-0025): an input, which no admission sees
          .error (.unsupported "delivery-variables-target-clash")
        else .ok (item, .message data)
  -- Table 10.88 only broadcasts a Signal: one its caller targets needs `occurrenceTargeted` (CIB-EXT-0042).
  | .signal _ reach =>
    if otherTargets then .error (.rejected "delivery-variables-not-admitted") else
    if reach == .targeted && ctx.program.options.signalDelivery == .broadcastOnly then
      .error (.rejected "signal-delivery-targeted") else
    match item? ctx state data.occurrence (·.signal) with
    | none => .error (.rejected "unknown-signal-subscription")
    | some item => .ok (item, .signal { trigger := data.trigger, payload := data.payload, variables := data.variables })

/-- Bind the delivered payload to every data output an output mapping reads, then evaluate the mappings. -/
def payloadBindings (ctx : Ctx) (nowMs : Nat) (outputs : List Mapping) (payload : Value) :
    Except Failure (List (String × Value)) :=
  let outputsRead := outputs.filterMap fun mapping =>
    mapping.source.expression?.bind fun
    | .variable name => some (name, payload)
    | .literal _ => none
    | .simpleBoolean _ => none
    | .juel _ => none
    | .foreign _ _ => none
    | .unread _ => none
    | .script _ _ => none
  ctx.requireMappings { variables := outputsRead, nowMs, bounds := ctx.program.options.bounds } outputs

/-- The address a delivery names, when it delivers a Signal. -/
def signalDelivered : DeliveryTrigger → Option SignalAddress
  | .signal address _ => some address
  | .message _ => none

/-- What a Signal's variables install in the receiving scope: under `SignalPayload.variables` all of them, as CIB's
`setVariables` on the receiving execution does (CIB-EXT-0043, `EventHandlerImpl.java:56-58`); under `none` a Signal
carries no data (BPMN 2.0.2 §10.5.1), so a delivery that brings variables is rejected rather than dropped. -/
def signalVariables (ctx : Ctx) (variables : List (String × Value)) : Except Failure (List (String × Value)) :=
  match ctx.program.options.signalPayload with
  | .variables => do admitValues ctx.program.options.bounds (variables.map (·.2)); pure variables
  | .none => if variables.isEmpty then .ok [] else .error (.rejected "signal-variables-not-admitted")

/-- A boundary's firing on `host` writes none of `values` that the host's own frame holds: CIB sets them on the host's
execution (`EventHandlerImpl.java:56-58`), so such a name is the host's local, which the kernel's write outward from the
boundary's scope occurrence would miss (CIB-LIM-0192, witnessed by Verify run 50290978472's `trigger-values-host-local`).
Admission refuses the mapped payload outputs it sees (`boundary.payloadHostLocal`). -/
def hostLocalFree (state : State) (host : OccurrenceId) (values : List (String × Value)) : Except Failure Unit :=
  let held := ((state.localScope? host).map state.ownVariables).getD []
  -- dynamic-only(mechanism CIB-LIM-0192): a delivered variable's name is the delivery's, which admission cannot see
  if values.any fun (name, _) => held.any (·.1 == name) then .error (.unsupported "boundary-payload-host-local") else .ok ()

/-- The variables a firing sets on its receiver's own scope and on the scope it triggers (CIB-EXT-0025): only a Message
delivery carries them (`MessageCorrelationBuilder#setVariablesLocal`, `#setVariablesToTriggeredScope`). -/
def firedTargets : Fired → List (String × Value) × List (String × Value)
  | .message delivery => (delivery.localVariables, delivery.triggeredScopeVariables)
  | .timer _ => ([], [])
  | .signal _ => ([], [])
  | .condition _ => ([], [])

/-- What a Message delivery's local and triggered-scope values write at a catch, before its firing closes anything: the
catch's frame (`Ctx.frameWrite`), the triggered ones last, as CIB sets both locally on an `intermediateMessageCatch`
(`EventHandlerImpl.java:60-66`). At an Event-Based Gateway's arm CIB sets them on the gateway's execution, which the arm's
cancellation deletes unread (`PvmAtomicOperationCancelActivity.java:51-65`), so they are refused there (CIB-LIM-0197). -/
def catchTargets (ctx : Ctx) (gateway : Option OccurrenceId) (item : OpenItem) (fired : Fired) (state : State) :
    Except Failure State :=
  let (locals, triggered) := firedTargets fired
  match gateway with
  | some _ =>
    -- dynamic-only(extension CIB-LIM-0197): a delivery's lists are its caller's
    if locals.isEmpty && triggered.isEmpty then .ok state else .error (.unsupported "delivery-variables-gateway-arm")
  | none => ctx.frameWrite item.id.occurrence (locals ++ triggered) state

/-- What a Message delivery's local and triggered-scope values write at a boundary, before its firing touches the host.
CIB sets the local ones on the host's execution, the subscription's (`BpmnParse.java:3448-3455`), the Multi-Instance
body's where the boundary hangs on one (`:3289-3298`): the host's frame (`Ctx.frameWrite`), but none for an interrupting
boundary, whose host CIB then deletes with them, read only by the host's cancellation-time end listeners, which admission
refuses. It sets the triggered ones on the host's parent execution as the boundary starts
(`PvmAtomicOperationCancelActivity.java:60-65`): the scope occurrence `item.scope` where the host was its last path
(`Ctx.lastPath`), CIB's scope execution, after the host's cancellation, which only those listeners could tell apart
(CIB-LIM-0197). Beside another path, which a non-interrupting boundary always is, CIB keeps them on a concurrent
execution (`PvmAtomicOperationCreateConcurrentExecution.java:44-48`, CIB-LIM-0099), so they are refused. -/
def boundaryTargets (ctx : Ctx) (boundary : Boundary) (host : OccurrenceId) (item : OpenItem) (fired : Fired)
    (state : State) : Except Failure State :=
  let (locals, triggered) := firedTargets fired
  if triggered.isEmpty then
    if boundary.interrupting then .ok state else ctx.frameWrite host locals state
  else if boundary.interrupting && ctx.lastPath state item.scope host then
    .ok (state.signal (.write item.scope triggered { rule := .own, source := state.scopeSource item.scope }))
  -- dynamic-only(mechanism CIB-LIM-0099): whether another path is live is the run's
  else .error (.unsupported "delivery-variables-triggered-scope-beside-path")

/-- What a Message delivery's local and triggered-scope values do at an Event Sub-Process's start, before its firing
closes anything: CIB sets the local ones on the subscription's execution, the scope occurrence `item.scope` the start
fires in (`EventHandlerImpl.java:60-62`), so they are written there as its own; the triggered ones ride the begin
(`BeginRequest.locals`). An Event Sub-Process that stands its own `asyncBefore` (`Program.standsParent`, R-06) starts
from its job, which the in-memory map CIB keeps the values in does not reach (`PvmExecutionImpl.java:177`, a field no
persistence maps; witnessed by `scenarios/open-rows/event-subprocess-async-payload`'s `element-marked`, CIB-LIM-0197),
and one with a Data Input Association input may wait held (R-24, `Feature.Scopes.enter`), which no begin's locals cross,
so both refuse a triggered list. -/
def eventStartTargets (ctx : Ctx) (eventSubProcess : ElementId) (item : OpenItem) (fired : Fired) (state : State) :
    Except Failure State :=
  let (locals, triggered) := firedTargets fired
  let mayHold := ((ctx.program.element? eventSubProcess).bind (·.scope?)).any fun (_, payload) =>
    payload.envelope.inputs.any (·.dialect == .dataAssociation)
  if !triggered.isEmpty && ctx.program.standsParent eventSubProcess then
    -- dynamic-only(extension CIB-LIM-0197): a delivery's lists are its caller's
    .error (.unsupported "delivery-variables-triggered-scope-async-event-subprocess")
  else if !triggered.isEmpty && mayHold then
    -- dynamic-only(mechanism CIB-EXT-0025): a delivery's lists are its caller's
    .error (.unsupported "delivery-variables-triggered-scope-held")
  else if locals.isEmpty then .ok state
  else .ok (state.signal (.write item.scope locals { rule := .own, source := state.scopeSource item.scope }))

end Kernel.Feature.Subscriptions
