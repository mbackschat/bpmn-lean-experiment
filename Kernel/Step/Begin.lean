module

public import Kernel.Hooks
public import Kernel.Step.Commit
public import Kernel.Step.Jobs
public import Kernel.Step.Stale

/-! # Step: the begin pipeline

What a begin makes of its occurrence, in R-69's stage order: the counter it numbers on (`roleOf`), the feature it is
handed to, or for a Multi-Instance body the Multi-Instance feature (`dispatch`), and, for the families whose entry
creates subscriptions, the stages of the begin's own micro-step: the entry (`Hooks.enterActivity`, `Hooks.enterSubProcess`,
`Hooks.enterBody`), an Event Sub-Process start's values (`writeStart`), the offer of the writes made so far to the items
already open (`offerBegun`), the opening of every subscription the entry created with its first Conditional evaluation
(`Hooks.armBegun`), and the behaviour, which runs only while no firing of that evaluation interrupts the occurrence
(`afterEntry`). The start listeners' stage is empty: the kernel admits no listener. Every begin, queued, deferred or a
held occurrence's release (`Step.rearrive`), runs through it, and so does a staged instance's release (R-01), whose
staging opened nothing. Split from `Kernel.Step` along that contract (guard 10); the one module besides `Kernel.Step`
that calls pipeline hooks (`Hooks.writeOutputs`, `Hooks.written`, guard 17).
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
    | some scope => hooks.writeOutputs ctx scope writes .outward state
    | none => .error (.semanticFailure .invariant "start-writes-without-scope")

/-- R-69's stage 4a: offer the micro-step's writes no stage offered yet, an Event Sub-Process's start values among them
(`writeStart`), to the open Conditional items (`Hooks.written`), and mark them offered (`Draft.offered`), so
`Step.conclude` does not offer them again. It runs before the begin opens its own items, which see those writes at their
first evaluation instead (`Hooks.armBegun`): a write is offered only to the items open when it was made. CIB dispatches
the variable events it delayed to the Conditionals outside the begun scope, skipped as starting, before it evaluates the
begun scope's own (`PvmExecutionImpl.java:2215-2223`). The releases those writes make stay `conclude`'s (`queueReleases`),
which reads every write. -/
def offerBegun (hooks : Hooks) (ctx : Ctx) (state : State) : Outcome := do
  let offered ← hooks.written ctx (state.writes.drop state.draft.offered) state
  .ok { offered with draft := { offered.draft with offered := state.writes.length } }

/-- Stages 2 to 5 of a begin whose entry proceeded: offer the writes made so far to the items already open (stage 4a,
`offerBegun`); open the begun occurrence's boundaries when `boundaries` asks and the Event Sub-Process starts of the scope
occurrence `opened` its entry entered, evaluating their Conditionals once (stages 2 and 4b, `Hooks.armBegun`); then the
behaviour `behave`, unless a firing of that evaluation interrupts the occurrence
(`PvmAtomicOperationActivityExecute.java:42-61`). A stage-4a firing is queued, and its removal behind it, so it suppresses
no behaviour. With nothing to open the behaviour runs on the entered state, and `Step.conclude` offers the writes. -/
def afterEntry (hooks : Hooks) (ctx : Ctx) (occurrence : Occurrence) (boundaries : Bool)
    (opened : Option ScopeOccurrenceId) (behave : State → Outcome) (state : State) : Outcome := do
  if !boundaries && opened.isNone then behave state else
  let (armed, interrupted) ← hooks.armBegun ctx occurrence boundaries opened (← offerBegun hooks ctx state)
  if interrupted then .ok armed else behave armed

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

/-- The begin of a start Event's occurrence: for an instance's start, `afterEntry` over the root's Event Sub-Process
starts with the start Event's arrival as its behaviour; any other start Event arrives at once. -/
def beginStart (hooks : Hooks) (ctx : Ctx) (header : Header) (payload : StartPayload) (trigger : StartTrigger)
    (occurrence : Occurrence) (state : State) : Outcome :=
  afterEntry hooks ctx occurrence false (if startsInstance state occurrence.scope then some occurrence.scope else none)
    (hooks.arriveStart ctx header payload trigger occurrence) state

/-- The begin of a Gateway occurrence: its arrival, then, for an Event-Based Gateway, `afterEntry` over its arms with no
behaviour left (CIB creates the arms' subscriptions as the gateway's activity starts and evaluates their Conditionals in
`PvmAtomicOperationActivityExecute`; `EventBasedGatewayActivityBehavior.execute` does nothing). -/
def beginGateway (hooks : Hooks) (ctx : Ctx) (header : Header) (payload : GatewayPayload) (occurrence : Occurrence)
    (state : State) : Outcome := do
  let (arrived, arms) ← hooks.arriveGateway ctx header payload occurrence state
  afterEntry hooks ctx occurrence arms none .ok arrived

/-- The begin of an Activity occurrence of any work kind: its entry, then, unless held, `afterEntry` over its boundaries
with its behaviour (CIB's `PvmAtomicOperationActivityExecute` runs for every activity behaviour). -/
def beginActivity (hooks : Hooks) (ctx : Ctx) (header : Header) (payload : ActivityPayload) (occurrence : Occurrence)
    (state : State) : Outcome := do
  match ← hooks.enterActivity ctx header payload occurrence state with
  | (held, none) => .ok held
  | (entered, some inputs) =>
    afterEntry hooks ctx occurrence (opensBoundaries payload.envelope) none
      (hooks.behaveActivity ctx header payload occurrence inputs state) entered

/-- The begin of a Scope occurrence: its entry, an Event Sub-Process start's values (`writeStart`), then `afterEntry`
over its boundaries and the starts of the scope occurrence it entered, with its behaviour. -/
def beginScope (hooks : Hooks) (ctx : Ctx) (header : Header) (payload : ScopePayload) (occurrence : Occurrence)
    (entry : ScopeEntry) (writes : List (String × Value)) (state : State) : Outcome := do
  match ← hooks.enterSubProcess ctx header payload occurrence entry state with
  | (held, none) => .ok held
  | (entered, some scope) =>
    afterEntry hooks ctx occurrence (opensBoundaries payload.envelope) (some scope)
      (hooks.behaveSubProcess ctx header payload entry scope) (← writeStart hooks ctx occurrence.id writes entered)

/-- The begin of a Multi-Instance body: its entry, then `afterEntry` over its boundaries, with its count read and its
instances' begins as its behaviour. Its body scope occurrence has no Event Sub-Process starts of its own: each instance's are opened by the
instance's begin. -/
def beginBody (hooks : Hooks) (ctx : Ctx) (header : Header) (envelope : Envelope) (loop : MultiInstance)
    (occurrence : Occurrence) (state : State) : Outcome := do
  match ← hooks.enterBody ctx header envelope loop occurrence state with
  | (done, none) => .ok done
  | (entered, some scope) =>
    afterEntry hooks ctx occurrence (!envelope.boundaries.isEmpty) none
      (hooks.behaveBody ctx header envelope loop occurrence scope) entered

/-- Dispatch a begun occurrence to its element's feature, through the begin pipeline for an Activity, a Scope and a
Multi-Instance body; each instance of a body runs as an ordinary occurrence of the element. A begin of any other
family carries no start values: only an Event Sub-Process's begin does (`Feature.Subscriptions.fireEventStart`), so
one elsewhere is the invariant failure `writeStart` would raise. -/
def dispatch (hooks : Hooks) (ctx : Ctx) (occurrence : Occurrence) (entry : ScopeEntry) (trigger : StartTrigger)
    (writes : List (String × Value)) (state : State) : Outcome :=
  let written (arrived : Outcome) : Outcome :=
    if writes.isEmpty then arrived else .error (.semanticFailure .invariant "start-writes-without-scope")
  let toElement (element : Element) : Outcome :=
    match element with
    | .activity header payload => written (beginActivity hooks ctx header payload occurrence state)
    | .scope header payload => beginScope hooks ctx header payload occurrence entry writes state
    | .gateway header payload => written (beginGateway hooks ctx header payload occurrence state)
    | .start header payload =>
      if occurrence.incoming.isSome then .error (.semanticFailure .invariant "flow-into-start-event")
      else written (beginStart hooks ctx header payload trigger occurrence state)
    | .event header payload =>
      match payload.role with
      | .catch subscription => written (hooks.arriveCatch ctx header payload subscription occurrence state)
      | .throw thrown => written (hooks.arriveThrow ctx header payload thrown occurrence state)
      | .linkCatch _ => written (hooks.arriveLink ctx header payload occurrence state)
      | .linkThrow _ => written (hooks.arriveLink ctx header payload occurrence state)
  match ctx.program.element? occurrence.element with
  | none => .error (.semanticFailure .invariant "begin-without-element")
  | some element =>
    match bodyLoop? element occurrence with
    | some (envelope, loop) => written (beginBody hooks ctx element.header envelope loop occurrence state)
    | none => toElement element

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
  deferred ctx.program state (dispatch hooks ctx occurrence { inner := request.inner } request.trigger request.writes state)

end Kernel.Step
