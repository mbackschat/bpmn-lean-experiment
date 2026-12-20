module

public import Kernel.Hooks
public import Kernel.Step.Commit
public import Kernel.Step.Jobs
public import Kernel.Step.Stale

/-! # Step: the begin pipeline

What a begin makes of its occurrence, in R-69's stage order, one unit for every element kind (`runStages`): the counter it
numbers on (`roleOf`), then its element's entry (`entryOf`), which evaluates the inputs, enters the scope occurrence the
element has, writes an Event Sub-Process start's values (`writeStart`) and opens a catch Event's own item, or holds the
occurrence; then what the entry leaves (`Proceeds`, `afterEntry`): the offer of the writes made so far to the items already
open (`offerEntry`), the opening of everything else the begin opens, subscriptions first and an Activity's own Timers after
its boundaries (`Hooks.openBegun`, `Hooks.openTimers`), the start listeners (R-18, `Hooks.listen`), the first evaluation
of the Conditionals it opened (`Hooks.evaluateBegun`), and the behaviour, which runs only while no firing of either
offer interrupts the occurrence. CIB runs the start listeners once the scope's subscriptions and Timers stand and
before it dispatches the delayed events (`PvmAtomicOperationActivityExecute.java:42-61`). Every begin, queued, deferred or a held
occurrence's release (`Step.rearrive`), runs through here, and so does a staged instance's release (R-01), whose staging
opened nothing. Split from `Kernel.Step` along that contract (guard 10); the one module besides `Kernel.Step` that calls
pipeline hooks (`Hooks.writeOutputs`, `Hooks.written`, guard 17).
-/

public section

namespace Kernel.Step

/-- The loop characteristics of a body occurrence, read from any element's envelope. -/
def bodyLoop? (element : Element) (occurrence : Occurrence) : Option (Envelope × MultiInstance) :=
  if occurrence.role == .multiInstanceBody then
    element.envelope?.bind fun envelope => envelope.multiInstance.map (envelope, ·)
  else none

/-- An Event Sub-Process start's values (`BeginRequest.writes`), written outward from the scope occurrence its begun
occurrence `occurrence` entered, never from the parent, so a name the Event Sub-Process declares an item for lands in
that item (BPMN 2.0.2 §10.4.2), any other at its nearest owner, as CIB's `setVariables` on the parent's execution does
(CIB-EXT-0025). They are written in the begin's own micro-step, after an interrupting start's clearing and the entry,
before the subscriptions the entry created are opened (R-69, D5: CIB sets the payload before it creates the scope,
`PvmExecutionImpl.java:856-874`). The entered scope occurrence exists because admission refuses a looping Event
Sub-Process (`scope.multiInstance`) under every profile (CIB-LIM-0174), whose begin would enter a Multi-Instance body
instead; `start-writes-without-scope` is therefore unreachable. -/
def writeStart (hooks : Hooks) (ctx : Ctx) (occurrence : OccurrenceId) (writes : List (String × Value)) (state : State) : Outcome :=
  if writes.isEmpty then .ok state
  else match state.localScope? occurrence with
    | some scope => hooks.writeOutputs ctx scope writes { rule := .outward, source := state.occurrenceSource occurrence } state
    | none => .error (.semanticFailure .invariant "start-writes-without-scope")

/-- Offer the micro-step's writes no stage offered yet to the open Conditional items (`Hooks.written`), and mark them
offered (`Draft.offered`), so `Step.conclude` does not offer them again: an effect result's writes
(`Step.deliverEffectResult`). A begin's
stage 4a, which also answers an interruption of the occurrence, is `offerEntry`. The releases those writes make stay
`conclude`'s (`queueReleases`), which reads every write. -/
def offerBegun (hooks : Hooks) (ctx : Ctx) (state : State) : Outcome := do
  let offered ← hooks.written ctx (state.writes.drop state.draft.offered) state
  .ok { offered with draft := { offered.draft with offered := state.writes.length } }

/-- `state` with every write of `heard` marked offered, where a listener ran: the evaluation after it offered them. -/
def markOffered (listened : Listened) (heard state : State) : State :=
  if listened == .ran then { state with draft := { state.draft with offered := heard.writes.length } } else state

/-- A completion's end listeners (`Hooks.listen`): the state, and whether the completion goes on. A listener's raise ends
it, its search taking the occurrence. Where any ran, their writes are offered at CIB's dispatch point between the end
listeners and the outputs (R-69's D1), through `Hooks.evaluateBegun` with nothing of its own to open or evaluate. The
completing occurrence's own items, its Event Sub-Process starts among them, are closed already (`State.closeOwnItems`),
as CIB offers nothing to the scope it set ENDING (`PvmAtomicOperationActivityLeave.java:42`,
`ExecutionEntity.java:1741-1756`, D8). A firing of that offer that interrupts the occurrence ends the completion too,
before its outputs (`end-listener-true-outputs`). -/
def listenEnd (hooks : Hooks) (ctx : Ctx) (occurrence : Occurrence) (leave : Leave) (state : State) :
    Except Failure (State × Bool) := do
  let (heard, listened) ← hooks.listen ctx occurrence (some leave) state
  if listened == .raised then return (heard, false)
  if listened == .silent then return (heard, true)
  let (evaluated, interrupted) ← hooks.evaluateBegun ctx occurrence false none (heard.writes.drop heard.draft.offered) heard
  return (markOffered .ran heard evaluated, !interrupted)

/-- A caught boundary's offer (`Signal.occur`, `complete`): the writes the raise it caught left unoffered offered at its
start (`Hooks.evaluateBegun`, with nothing of its own to open or evaluate), as CIB dispatches them at the catcher's
activity start (`PvmAtomicOperationActivityStart.java:30-34`), with whether a firing interrupts it, which runs no
continuation of a catcher that dispatch cancelled (`PvmExecutionImpl.java:2093-2111`). Nothing where it carries none. -/
def offerCaught (hooks : Hooks) (ctx : Ctx) (occurrence : Occurrence) (offers : List WriteEvent) (state : State) :
    Except Failure (State × Bool) :=
  if offers.isEmpty then .ok (state, false) else hooks.evaluateBegun ctx occurrence false none offers state

/-- A flow's take listeners (`Hooks.take`) before its token reaches its target: the state, and whether the arrival goes
on. CIB runs them after the source's scope is destroyed and before the target's scope or its `asyncBefore` job
(`PvmAtomicOperationTransitionDestroyScope.java:49-135`), and behind the source's `asyncAfter` job, which is where the
token is made (`Feature.Flow.leaveBy`). A listener's raise ends the arrival, its search starting at `scope`. Where any
ran, their writes are offered (`Hooks.evaluateTaken`), and a firing that removes `scope` ends the arrival too, so the
target does not begin. -/
def takeFlow (hooks : Hooks) (ctx : Ctx) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource)
    (state : State) : Except Failure (State × Bool) := do
  requireScope state scope
  let (heard, listened) ← hooks.take ctx flow scope source state
  if listened == .raised then return (heard, false)
  if listened == .silent then return (heard, true)
  let (evaluated, interrupted) ← hooks.evaluateTaken ctx scope (heard.writes.drop heard.draft.offered) heard
  return (markOffered .ran heard evaluated, !interrupted)

/-- What an entry that proceeded leaves to its begin's later stages: whether the begin opens the occurrence's boundaries or
arms, the scope occurrence whose Event Sub-Process starts it opens, the Timers of its own the Activity opens, and the
behaviour. -/
structure Proceeds where
  boundaries : Bool := false
  /-- The writes a caught raise left unoffered, which an Event Sub-Process it began offers at stage 4a
  (`ScopeEntry.offers`). -/
  carried : List WriteEvent := []
  opened : Option ScopeOccurrenceId := none
  timers : State → Outcome := .ok
  behave : State → Outcome

/-- R-69's stage 4a of a begin: offer the micro-step's writes no stage offered yet, an Event Sub-Process's start values
among them (`writeStart`), to the items already open, and mark them offered, with whether a firing of that offer
interrupts the begun occurrence (`Hooks.evaluateBegun`, asked to open and evaluate nothing of the occurrence's own, none
of which is open yet). It runs before the begin opens its own items, which see those writes at their first evaluation
instead: a write is offered only to the items open when it was made, but for an instance's delayed writes, which its
start Event's begin offers to its root's Event Sub-Process starts, open before them (`offerDelayed`). CIB dispatches the variable events it delayed to the
Conditionals outside the begun scope, skipped as starting, before it evaluates the begun scope's own
(`PvmExecutionImpl.java:2215-2223`), and runs no behaviour of an execution that dispatch cancelled
(`PvmExecutionImpl.java:2093-2111`). -/
def offerEntry (hooks : Hooks) (ctx : Ctx) (occurrence : Occurrence) (carried : List WriteEvent) (state : State) :
    Except Failure (State × Bool) := do
  let (offered, interrupted) ← hooks.evaluateBegun ctx occurrence false none (carried ++ state.writes.drop state.draft.offered) state
  .ok ({ offered with draft := { offered.draft with offered := state.writes.length } }, interrupted)

/-- Stages 4a and 2 of a begin: offer the writes a caught raise carried (`Proceeds.carried`) and those made so far, then
open what the begin opens, with whether the offer interrupted the occurrence; nothing where it opens and carries nothing,
whose entry writes are frame-local and reach no open item, and which `Step.conclude` offers. -/
def openStage (hooks : Hooks) (ctx : Ctx) (occurrence : Occurrence) (next : Proceeds) (state : State) :
    Except Failure (State × Bool) :=
  if !next.boundaries && next.opened.isNone && next.carried.isEmpty then .ok (state, false)
  else do
    let (entered, cut) ← offerEntry hooks ctx occurrence next.carried state
    .ok (← hooks.openBegun ctx occurrence next.boundaries next.opened entered, cut)

/-- Stages 2 to 5 of a begin whose entry proceeded: offer the writes made so far to the items already open (stage 4a,
`offerEntry`); open what the begin opens, unevaluated (stage 2, `Hooks.openBegun`, then `next.timers`); run the start
listeners (`Hooks.listen`), as CIB does once the scope's subscriptions and Timers stand and before it dispatches the
delayed events, a raise ending the begin; evaluate the Conditionals it opened once, the listeners' writes offered to the
other open items first (stage 4b, `Hooks.evaluateBegun`); then the behaviour, unless a firing of either offer interrupts
the occurrence (`PvmAtomicOperationActivityExecute.java:42-61`). So an interrupted task has spent the numbers of the
Timers it opened, as CIB has created and deleted their jobs. Where stage 4a interrupted, the listeners' writes are left
to `Step.conclude`, behind the interruption, which withdraws the items they would reach in the occurrence. With no
Conditional to open and no listener that ran nothing is evaluated, and `Step.conclude` offers the writes. -/
def afterEntry (hooks : Hooks) (ctx : Ctx) (occurrence : Occurrence) (next : Proceeds) (state : State) : Outcome := do
  let (opened, cut) ← openStage hooks ctx occurrence next state
  let (heard, listened) ← hooks.listen ctx occurrence none (← next.timers opened)
  if listened == .raised || cut then return heard
  if !next.boundaries && next.opened.isNone && listened == .silent then next.behave heard else
  let fresh := if listened == .ran then heard.writes.drop heard.draft.offered else []
  let (evaluated, interrupted) ← hooks.evaluateBegun ctx occurrence next.boundaries next.opened fresh heard
  let marked := markOffered listened heard evaluated
  if interrupted then .ok marked else next.behave marked

/-- The one begin unit, for every element kind: its entry `enter`, then, unless the entry held the occurrence, the
later stages (`afterEntry`). -/
def runStages (hooks : Hooks) (ctx : Ctx) (occurrence : Occurrence) (enter : State → Except Failure (State × Option Proceeds))
    (state : State) : Outcome := do
  match ← enter state with
  | (held, none) => .ok held
  | (entered, some next) => afterEntry hooks ctx occurrence next entered

/-- Whether a begin opens the boundaries of an occurrence whose element carries `envelope`: any it declares, but on a
Multi-Instance instance, whose boundaries are its body's. -/
def opensBoundaries (envelope : Envelope) : Bool :=
  !envelope.boundaries.isEmpty && envelope.multiInstance.isNone

/-- Whether a start Event begun in the standing scope occurrence `scope` starts its instance: one begun in the root
or a called root, whose Event Sub-Process starts CIB's `PvmAtomicOperationProcessStart` opens and evaluates
(`dispatchEvent(null)`) before it runs the start Event, and runs it only while no firing affected the instance (lines
62-77). Only an instance's start begins a start Event there: an Event Sub-Process's or a Sub-Process's lies in the
scope occurrence its begin entered. -/
def startsInstance (state : State) (scope : ScopeOccurrenceId) : Bool :=
  (state.scopeOf? scope).any fun entry => entry.id == State.root || entry.calledInstance.isSome

/-- What a root start does before its start Event begins or stands as a job, in CIB's order
(`PvmExecutionImpl.java:278-295`): what the trigger carried is written at the root (R1: a trigger's values land at the
trigger, before the start Event's listeners and behaviour), then the root's Event Sub-Process starts open. The write
stays pending beside the start variables' (`State.initial`), offered to none of those starts here: CIB delays the
variable events of a starting instance (`PvmExecutionImpl.java:1999-2012`), evaluates the starts first without them
(`dispatchEvent(null)`, `PvmAtomicOperationProcessStart.java:67`), and dispatches them at the start Event's activity
start (`offerDelayed`). -/
def openRootStart (hooks : Hooks) (ctx : Ctx) (payload : StartPayload) (trigger : StartTrigger) (state : State) :
    Outcome := do
  requireScope state State.root
  let (state, values) ← hooks.startValues ctx payload trigger state
  hooks.openRoot ctx (← hooks.writeOutputs ctx State.root values { rule := .outward, source := state.scopeSource State.root } state)

/-- An instance's start Event's behaviour `arrive` behind the offer of its instance's delayed writes (`offerEntry`), unless a
firing of that offer interrupts the start. CIB dispatches them at the start Event's activity start, after its start
listeners (`PvmAtomicOperationActivityStart.java:30-34`), so under `ConditionalRetrigger.eachWrite` a non-interrupting
Conditional start of its root fires again for each that passes its filters (CIB-INT-0100); where a listener ran, stage 4b
offered them already. -/
def offerDelayed (hooks : Hooks) (ctx : Ctx) (occurrence : Occurrence) (arrive : State → Outcome) (state : State) :
    Outcome := do
  let (offered, cut) ← offerEntry hooks ctx occurrence [] state
  if cut then .ok offered else arrive offered

/-- The instance-start unit's head, behind every instance start (R-18): the process's start listeners at the instance
root `root` (`Hooks.processListen`), then the first evaluation of its Event Sub-Process starts, offering no write
(`Hooks.evaluateRoot`, R-69), as CIB's `PROCESS_START` runs them, in the starting command or as the start's `asyncBefore`
job, before it starts the start activity (`PvmAtomicOperationProcessStart.java:41-79`). The answer is whether a firing
interrupts the instance, so its start Event does not begin, and then the listeners' writes are offered to none;
otherwise the start Event's begin offers them after its own start listeners (`offerDelayed`). -/
def openInstance (hooks : Hooks) (ctx : Ctx) (root : ScopeOccurrenceId) (state : State) :
    Except Failure (State × Bool) := do
  let heard ← hooks.processListen ctx .start root state
  let (evaluated, interrupted) ← hooks.evaluateRoot ctx root heard
  .ok (if interrupted then markOffered .ran heard evaluated else evaluated, interrupted)

/-- The entry of a start Event's occurrence. An instance's start offers its instance's delayed writes before its
behaviour (`offerDelayed`), and runs the instance-start unit's head first (`openInstance`) unless its root start began
at once, whose input ran it (`Step.beginRoot`): a root start stood as its job and a called instance's start, begun at once
or from its job, whose starts its Call opened. Where that interrupts, the start Event's occurrence holds, for the
interruption's removal. -/
def startEntry (hooks : Hooks) (ctx : Ctx) (header : Header) (payload : StartPayload) (occurrence : Occurrence)
    (state : State) : Except Failure (State × Option Proceeds) :=
  let arrive := hooks.arriveStart ctx header payload occurrence
  if !startsInstance state occurrence.scope then .ok (state, some { behave := arrive })
  else if occurrence.scope == State.root && (ctx.program.standingStart? header.id).isNone then
    .ok (state, some { behave := offerDelayed hooks ctx occurrence arrive })
  else do
    let (started, interrupted) ← openInstance hooks ctx occurrence.scope state
    .ok (started, if interrupted then none else some { behave := offerDelayed hooks ctx occurrence arrive })

/-- The entry of a Gateway occurrence: an Event-Based Gateway's begin opens its arms. A join's arrival parks, or fires where
the profile fires in place, as its behaviour. -/
def gatewayEntry (hooks : Hooks) (ctx : Ctx) (header : Header) (payload : GatewayPayload) (occurrence : Occurrence)
    (state : State) : Except Failure (State × Option Proceeds) :=
  .ok (state, some { boundaries := hooks.opensArms ctx header payload occurrence, behave := hooks.arriveGateway ctx header payload occurrence })

/-- The entry of an Activity occurrence of any work kind. -/
def activityEntry (hooks : Hooks) (ctx : Ctx) (header : Header) (payload : ActivityPayload) (occurrence : Occurrence)
    (state : State) : Except Failure (State × Option Proceeds) := do
  let (entered, inputs) ← hooks.enterActivity ctx header payload occurrence state
  .ok (entered, inputs.map fun inputs =>
    { boundaries := opensBoundaries payload.envelope, timers := hooks.openTimers ctx payload occurrence
      behave := hooks.behaveActivity ctx header payload occurrence inputs state })

/-- The values a Message delivery set on an Event Sub-Process's triggered scope (`ScopeEntry.locals`), written into the
scope occurrence `scope` its begin entered as that occurrence's own. -/
def installLocals (hooks : Hooks) (ctx : Ctx) (scope : ScopeOccurrenceId) (locals : List (String × Value)) (state : State) :
    Outcome :=
  if locals.isEmpty then .ok state
  else hooks.writeOutputs ctx scope locals { rule := .own, source := state.scopeSource scope } state

/-- What an entered Scope's occurrence runs: the triggered scope's values (`installLocals`), then its start's begin
(`Hooks.behaveSubProcess`), or, where its start stands its `asyncBefore` as a job (`Program.standingScopeStart?`, R-37),
that job in the begin's place (`Hooks.standBefore`), whose run begins the start afresh in the entered scope occurrence.
CIB sets the triggered map on the Event Sub-Process's execution as its start Event executes (`PvmExecutionImpl.java:853-857`,
`:866-875`): after its start listeners and its Conditionals' evaluation (`afterEntry`), before the start Event begins or
its job stands, and not at all where that evaluation interrupts it, which skips this stage. -/
def scopeBehave (hooks : Hooks) (ctx : Ctx) (header : Header) (payload : ScopePayload) (entry : ScopeEntry)
    (scope : ScopeOccurrenceId) (state : State) : Outcome := do
  let installed ← installLocals hooks ctx scope entry.locals state
  match ctx.program.standingScopeStart? header.id with
  | some start => hooks.standBefore ctx start none scope installed
  | none => hooks.behaveSubProcess ctx header payload entry scope installed

/-- The entry of a Scope occurrence, with an Event Sub-Process start's values (`writeStart`) and the writes a raise it
caught left unoffered (`ScopeEntry.offers`), left to its stage 4a (`Proceeds.carried`). A held occurrence offers none, a
case no admitted model reaches, not a meaning: only listeners leave a raise's writes unoffered (`State.raiseCarrying`),
which only a CIB profile admits, and its `activityLocals` refuses an Event Sub-Process that may hold (`flow.heldFrame`,
CIB-LIM-0194). -/
def scopeEntry (hooks : Hooks) (ctx : Ctx) (header : Header) (payload : ScopePayload) (occurrence : Occurrence)
    (entry : ScopeEntry) (writes : List (String × Value)) (state : State) : Except Failure (State × Option Proceeds) := do
  match ← hooks.enterSubProcess ctx header payload occurrence entry state with
  | (held, none) => .ok (held.holdWrites occurrence.id writes, none)
  | (entered, some scope) =>
    .ok (← writeStart hooks ctx occurrence.id writes entered,
      some { boundaries := opensBoundaries payload.envelope, opened := some scope, carried := entry.offers
             behave := scopeBehave hooks ctx header payload entry scope })

/-- The entry of a Multi-Instance body. -/
def bodyEntry (hooks : Hooks) (ctx : Ctx) (header : Header) (envelope : Envelope) (loop : MultiInstance)
    (occurrence : Occurrence) (state : State) : Except Failure (State × Option Proceeds) := do
  let (entered, scope) ← hooks.enterBody ctx header envelope loop occurrence state
  .ok (entered, scope.map fun scope =>
    { boundaries := !envelope.boundaries.isEmpty, behave := hooks.behaveBody ctx header envelope loop occurrence scope })

/-- The entry of an Event occurrence: a catch opens its own item (D5), a throw opens nothing, and both enter their frame
with their inputs (`Hooks.enterEvent`, R-16). A throw acts after it, and a Timer takes its time from it; any other catch
subscribes first, so its name reads outside the frame, as CIB declares an event scope's subscriptions before it runs the
input mapping and its Timers after (`PvmExecutionImpl.java:1304-1318`). A Link has neither. -/
def eventEntry (hooks : Hooks) (ctx : Ctx) (header : Header) (payload : EventPayload) (occurrence : Occurrence)
    (state : State) : Except Failure (State × Option Proceeds) :=
  let enter := hooks.enterEvent ctx header payload occurrence
  match payload.role with
  | .catch subscription => do
    let openOwn := hooks.openCatch ctx subscription occurrence
    let entered ← if subscription.trigger.timer?.isSome then openOwn (← enter state) else enter (← openOwn state)
    .ok (entered, some { behave := hooks.behaveCatch ctx occurrence })
  | .throw thrown => do
    .ok (← enter state, some { behave := hooks.arriveThrow ctx header payload thrown occurrence })
  | .linkCatch _ => .ok (state, some { behave := hooks.arriveLink ctx header payload occurrence })
  | .linkThrow _ => .ok (state, some { behave := hooks.arriveLink ctx header payload occurrence })

/-- The entry a begun occurrence's element gives its begin (`runStages`). A begin of any family but a Scope carries no start
values: only an Event Sub-Process's begin does (`Feature.Subscriptions.fireEventStart`), so one elsewhere is the
invariant failure `writeStart` would raise. -/
def entryOf (hooks : Hooks) (ctx : Ctx) (occurrence : Occurrence) (entry : ScopeEntry)
    (writes : List (String × Value)) (state : State) : Except Failure (State × Option Proceeds) :=
  let written (entered : Except Failure (State × Option Proceeds)) : Except Failure (State × Option Proceeds) :=
    if writes.isEmpty then entered else .error (.semanticFailure .invariant "start-writes-without-scope")
  let toElement (element : Element) : Except Failure (State × Option Proceeds) :=
    match element with
    | .activity header payload => written (activityEntry hooks ctx header payload occurrence state)
    | .scope header payload => scopeEntry hooks ctx header payload occurrence entry writes state
    | .gateway header payload => written (gatewayEntry hooks ctx header payload occurrence state)
    | .start header payload =>
      if occurrence.incoming.isSome then .error (.semanticFailure .invariant "flow-into-start-event")
      else written (startEntry hooks ctx header payload occurrence state)
    | .event header payload => written (eventEntry hooks ctx header payload occurrence state)
  match ctx.program.element? occurrence.element with
  | none => .error (.semanticFailure .invariant "begin-without-element")
  | some element =>
    match bodyLoop? element occurrence with
    | some (envelope, loop) => written (bodyEntry hooks ctx element.header envelope loop occurrence state)
    | none => toElement element

/-- Dispatch a begun occurrence: the one begin unit over its element's entry. -/
def dispatch (hooks : Hooks) (ctx : Ctx) (occurrence : Occurrence) (entry : ScopeEntry)
    (writes : List (String × Value)) (state : State) : Outcome :=
  runStages hooks ctx occurrence (entryOf hooks ctx occurrence entry writes) state

/-- The counter an occurrence numbers under: a Multi-Instance Activity's body apart from its instances. -/
def roleOf (program : Program) (request : BeginRequest) : ActivationRole :=
  let loops := (((program.element? request.element).bind (·.envelope?)).bind (·.multiInstance)).isSome
  if request.continuation.body?.isSome then .element else if loops then .multiInstanceBody else .element

/-- The occurrence a begin acts on (`SignalWork.acts`): a staged instance's release (R-01) begins its reservation where it
stands, as a completion completes its occurrence, so it runs only while that reservation stands (`gone`); any other begin
acts on none, beginning a reservation it names where it finds it, or a fresh occurrence (`State.beginOccurrence`). -/
def beginActs (request : BeginRequest) : List OccurrenceId :=
  if request.continuation.body?.isSome then request.reserved.toList else []

/-- Begin the occurrence `request` names and run its begin pipeline (`dispatch`). -/
def begin (hooks : Hooks) (ctx : Ctx) (request : BeginRequest) (state : State) : Outcome := do
  let some sourceType := ctx.program.sourceType? request.element | .error (.semanticFailure .invariant "begin-without-element")
  requireScope state request.scope
  let (state, occurrence) := state.beginOccurrence request (roleOf ctx.program request) sourceType
  deferred ctx.program state (dispatch hooks ctx occurrence
    { inner := request.inner, handled := request.handled, locals := request.locals, offers := request.offers } request.writes state)

end Kernel.Step
