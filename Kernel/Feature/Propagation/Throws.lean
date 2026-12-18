module

public import Kernel.Hooks

/-! # Propagation: throw Events

What a throw Event does when its occurrence arrives (`Hooks.arriveThrow`), the half of `Kernel.Feature.Propagation`
that owns matching on `Throw`. A none End Event consumes its token; a none intermediate throw passes it on. A Terminate
End Event clears the scope occurrence it ends in, which `Step` then completes: inside a Sub-Process the Sub-Process
completes normally and its parent continues, at the process level the instance ends, terminated where its root's
abnormal end ends it (`Ctx.endsInstance`) and else completed
([BPMN 2.0.2 §13.5.6](../../../docs/reference/bpmn-2.0.2/README.md)). An Error or Cancel End Event consumes its token
and an Escalation throw stands; each queues a `Signal.raise`, which `Kernel.Feature.Propagation.raise` takes, so a throw
never searches for a catcher itself. A Compensation throw hands its scope occurrence to
`Kernel.Feature.Compensation` through `Signal.compensate`; a Signal throw delivers its broadcast; a Message throw opens
its effect item.
-/

public section

namespace Kernel.Feature.Propagation

/-- How a throw Event leaves once it has done its work. -/
def throwLeave (payload : EventPayload) : Leave :=
  match payload.placement with
  | .finish => .flows []
  | .intermediate => .outgoing

/-- The public identity of a trigger: the thrower's occurrence, as `origin` names it. A thrower is a throw Event's
occurrence or the Activity occurrence an effect's item waits for, each numbered under its element's own counter
(`Laws.State.ItemRoles`), never a Multi-Instance body, which throws nothing itself. -/
def throwerRef (state : State) (origin : Origin) : OccurrenceName :=
  { processInstanceId := state.instanceOf origin.scope, element := origin.element, activation := origin.activation
    role := .element }

/-- A Compensation throw compensates the Activities retained in its scope occurrence, or only its `activityRef`'s, and
continues once all handlers have completed. The run lies in the throw's own frame (R-16), so a handler reads the throw's
inputs and a write of such a name ends with the throw, as CIB's compensating executions are the throwing one's children
(`CompensationUtil.java:55-76`); only the synchronous form is implemented (`throw.compensation.asynchronous`
at admission). -/
def throwCompensation (header : Header) (payload : EventPayload) (thrown : CompensationThrow) (occurrence : Occurrence)
    (state : State) : Outcome :=
  if !thrown.waitForCompletion then .error (.unsupported "throw-compensation-asynchronous")
  else
    let triggered := throwerRef state
      { element := header.id, scope := occurrence.scope, activation := occurrence.activation, thrower := some occurrence.id }
    .ok (state.signal (.compensate (state.ownScope occurrence.id occurrence.scope) thrown.activity triggered none
      (some (.complete occurrence.id (throwLeave payload)))))

/-! ## Signal throws (PC-SIGNAL-01)

A Signal throw evaluates, in CIB's order, its business key, its payload and its name
(`ThrowSignalEventActivityBehavior.java:48-51`); the first failure decides. It then fires every open item of the
Signal's address in its own State, the root instance tree, before it leaves, and appends one `BroadcastIntent` for the
other States (CIB-OP-0019): receivers are listed before any is delivered, so one armed during the delivery is not, an
item gone by its turn is skipped (`Step`'s `fire`), and the thrower leaves before any receiver's cancellation (#151). -/

/-- The payload (CIB-EXT-0040): the copy list in document order, a `variables="all"` entry copying every variable
`visible` from the throw where it stands, a later target replacing an earlier (`VariableMap.put`). Every such entry
copies the same names (a `local="true"` one is refused, `throw.signal.localVariables`), so only the last one's place
decides what stays. `visible` lists the innermost frame first, and CIB collects a name from the nearest frame that holds it
(`AbstractVariableScope.java:110-125`), so the copy is reversed: a shadowed name's innermost binding comes last and
`lastWrites` keeps it. -/
def signalPayload (ctx : Ctx) (context : EvalContext) (visible : List (String × Value)) (record : SignalThrow) :
    Except Failure (List (String × Value)) := do
  let last := (record.payload.zipIdx.filterMap fun
    | (.allVariables _, index) => some index
    | (.copy _, _) => none).getLast?
  let position := last.getD record.payload.length
  let before ← ctx.requireMappings context (copiedMappings (record.payload.take position))
  let after ← ctx.requireMappings context (copiedMappings (record.payload.drop position))
  pure (lastWrites (before ++ (if last.isSome then visible.reverse else []) ++ after))

/-- The address a throw broadcasts to: its `signalRef` under `SignalNames.identifier`, else its name (CIB-INT-0028),
an expression's evaluated at the throw (CIB-EXT-0041). A `null` name matches nothing in CIB or fails on an earlier
subscription of the same command (`EventSubscriptionManager.java:120-121`), so it is not claimed. -/
def thrownAddress (ctx : Ctx) (context : EvalContext) (record : SignalThrow) : Except Failure SignalAddress :=
  match ctx.program.options.signalNames, record.signalRef, record.name with
  | .identifier, some ref, _ => .ok (.qualified ref)
  | .addresses, _, some (.literal text) => .ok (.named text)
  | .addresses, _, some (.expression body) =>
    match ctx.evaluate context body with
    | .value value =>
      match value with
      | .string text =>
        -- dynamic-only(capacity CIB-LIM-0142): the evaluated name is the run's data.
        if nameWithinBound text then .ok (.named text) else .error (.unsupported "signal-name-bound")
      -- dynamic-only(interpretation CIB-EXT-0040): the evaluated name is the run's data.
      | .null _ => .error (.unsupported "signal-name-null")
      -- dynamic-only(mechanism PLAN:A3): admission refuses every Double and Date source (`value.double`, `value.date`)
      | .double _ | .date _ => .error (.unsupported "value-kind")
      | .bool _ | .int _ _ | .decimal _ _ | .stringList _ | .list _ | .map _ => .error (.rolledBack "signal-name-type")
    | .failure code => .error (.rolledBack code)
    | .unsupported code => .error (.unsupported code)
    | .request request => .error (.request request)
  -- Admission refuses both (`signal.unspecified`, `signal.unnamed`).
  | .identifier, none, _ => .error (.unsupported "signal-unspecified")
  | .addresses, _, none => .error (.unsupported "signal-unnamed")

/-- The open items of `address` in the thrower's own State of an instance not suspended, as CIB's query of a Signal's
subscriptions skips a suspended execution's (`EventSubscription.xml:138-147`, R-31), by process instance, then in arming
order, the order the
linearization of the population fixes for CIB's unordered `HashSet` (`EventSubscriptionManager.java:111-126`). Under
`declarationDepthFirst` an instance is ordered by its identifier, the prospective one (`Ctx.nameText`) for an instance a
Call of the closure entered, which is exact there; under `orderInvariant` by its name (KD1's structural key, P09), which
no schedule changes, where a prospective identifier is only a lower bound a unit yet to run may raise. -/
def ownReceivers (ctx : Ctx) (state : State) (address : SignalAddress) : List OpenItem :=
  -- Linear in the open items, once per throw: priced debt in docs/PLAN.md#k0-landing-ledger.
  let reached := (itemList state.openItems).filter fun item =>
    item.kind.view.signal.any (address.matches ·.address) && !state.instanceSuspended item.scope
  let (before, same) : (InstanceName → InstanceName → Bool) × (InstanceName → InstanceName → Bool) :=
    match ctx.program.options.branchSchedule with
    | .declarationDepthFirst =>
      (fun l r => decide (ctx.nameText state l < ctx.nameText state r), fun l r => ctx.nameText state l == ctx.nameText state r)
    | .orderInvariant => (fun l r => compare l r == .lt, fun l r => l == r)
  reached.mergeSort fun left right =>
    let (l, r) := (state.instanceOf left.scope, state.instanceOf right.scope)
    before l r || (same l r && ctx.positionLe left.position right.position)

/-- The firing a throw hands each receiver: a broadcast of `address` with the thrown variables, `scheduled` for a throw
with `camunda:async` (R-35), whose own-instance catches each take a delivery job. -/
def thrownFiring (address : SignalAddress) (variables : List (String × Value)) (asynchronous : Bool) : SignalFiring :=
  { trigger := .signal address (if asynchronous then .scheduled else .broadcast), variables }

/-- A Signal throw fires its receivers in the thrower's own State and hands the population its broadcast. Past a mark the
input crossed (`crossed`) it is `unsupported`: CIB throws it in the input's command or in the crossed mark's job, which
runs after that command, so which receivers exist when it is thrown depends on which side of the job each lies, and the
branch schedule runs the crossed side first when it is declared first (CIB-LIM-0139). -/
def throwSignal (ctx : Ctx) (payload : EventPayload) (record : SignalThrow) (origin : Origin) (occurrence : Occurrence)
    (state : State) : Outcome := do
  let inside := state.ownScope occurrence.id occurrence.scope
  let context := state.evalContext ctx.program inside
  let businessKey ← ctx.evaluateBusinessKey context "signal-business-key-type" record.businessKey
  let variables ← signalPayload ctx context (state.visible ctx.program inside) record
  let address ← thrownAddress ctx context record
  -- dynamic-only(mechanism CIB-LIM-0139): whether a closure crossed a boundary before the throw depends on the run's data and order
  if crossed ctx.program state then .error (.unsupported "signal-after-async-boundary")
  let issuer ← ctx.recordedIssuer state record.asynchronous
  let fired := (ownReceivers ctx state address).foldl (fun state item =>
    state.signal (.fire item.id (.signal (thrownFiring address variables record.asynchronous)))) state
  let intent : BroadcastIntent := { address, variables, businessKey, origin := throwerRef state origin, issuer }
  .ok ({ fired with batchIntents := fired.batchIntents ++ [intent] }.signal (.complete occurrence.id (throwLeave payload) (.values []) .outward))

/-- A Message throw under `MessageThrowForms.cibForms` (PC-MESSAGE-09): unbound, it passes its token on, as CIB's
`IntermediateThrowNoneEventActivityBehavior` does (CIB-INT-0027); bound, it opens one effect item, as CIB runs its
delegate as a Service Task's (CIB-EXT-0039), and `Kernel.Feature.Work.effectResult` answers it: a throw Event has no
envelope, so a success leaves with no outputs and a business failure raises from the throw's occurrence. The effect
records the thrower's issuer (`Ctx.recordedIssuer`);
admission refuses the throw's asynchronous continuations
(`throw.message.asynchronous`). -/
def throwMessage (ctx : Ctx) (record : MessageThrow) (occurrence : Occurrence) (leave : State → State) (state : State) :
    Outcome :=
  match record.binding with
  | none => .ok (leave state)
  | some binding => do
    let issuer ← ctx.recordedIssuer state false
    .ok (state.openItem (.effect { protocol := binding.protocol, operation := binding.operation, issuer })
      occurrence)

def arriveThrow (ctx : Ctx) (header : Header) (payload : EventPayload) (thrown : Throw) (occurrence : Occurrence)
    (state : State) : Outcome :=
  let origin : Origin :=
    { element := header.id, scope := occurrence.scope, activation := occurrence.activation, thrower := some occurrence.id }
  let leave (state : State) : State := state.signal (.complete occurrence.id (throwLeave payload) (.values []) .outward)
  match thrown with
  | .none => .ok (leave state)
  | .terminate =>
    let left := (state.clearInside ctx.positionLe occurrence.scope [occurrence.id]).signal
      (.complete occurrence.id (.flows []) (.values []) .outward)
    .ok (if ctx.endsInstance occurrence.scope then left.signal (.endInstance .terminated none) else left)
  | .error record =>
    match record.code with
    | none => .error (.unsupported "throw-error-without-code")
    -- `throw.error.message` at admission refuses an expression, the only message the kernel cannot read.
    | some code => .ok ((leave state).signal (.raise (.error code (record.message.bind ValueSource.literal?)) origin))
  -- An Escalation is not critical: its thrower leaves after the search, unless the catcher interrupts it (`throwerLeaves`).
  | .escalation record =>
    match record.code with
    | none => .error (.unsupported "throw-escalation-without-code")
    | some code => .ok (state.signal (.raise (.escalation code) origin))
  | .message record => throwMessage ctx record occurrence leave state
  | .signal record => throwSignal ctx payload record origin occurrence state
  | .compensation record => throwCompensation header payload record occurrence state
  | .cancel => .ok ((leave state).signal (.raise .cancel origin))
  -- Admission refuses every unlisted definition (`Kernel.Admission.Propagation.unlistedThrow`).
  | .unlisted _ => .error (.semanticFailure .invariant "throw-unlisted")

end Kernel.Feature.Propagation
