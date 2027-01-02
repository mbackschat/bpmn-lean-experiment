module

public import Kernel.Hooks

/-! # Listeners

Owns what a CIB execution listener does at a stage `Step` runs: its host runs it (`HostRequest.listener`), and the
answer's variable operations apply in order from the scope occurrence its element runs in (`VariableOp`, Data's
`applyOps`), and its BPMN error is raised from the occurrence as its host. A program that declares no listener asks nothing and changes nothing
(`Listened.silent`), today's admission fact (listener design D9); K5b states its listener units generic over the
listener list.
-/

public section

namespace Kernel.Feature.Listeners

/-- What Listeners asks of the features it may not import, which `Kernel.Registry` fills: Data's applier of an answer's
variable operations (`Feature.Data.applyOps`), each `set` and `remove` first offered to the removed frames a cancelled
occurrence's listeners read; Work's own target of a listener's site (`Feature.Work.ownTarget`); the bindings a script
sees, which a host-run listener sees alike; and Work's called process of a Call. -/
structure ListenersHooks where
  apply : (List RemovedFrame → String → Option Value → Option (List RemovedFrame)) → Ctx → ScopeOccurrenceId →
      (Unit → Except Failure (Option ScopeOccurrenceId)) → WriteSource → List VariableOp → List RemovedFrame → State →
      Except Failure (List RemovedFrame × State) := fun _ _ _ _ _ _ chain state => .ok (chain, state)
  ownTarget : Ctx → Option (ElementId × OccurrenceId) → ScopeOccurrenceId → State →
      Except Failure (Option ScopeOccurrenceId) := fun _ _ _ _ => .ok none
  bindings : List (String × Value) → List (String × Value) := id
  /-- The process the Call `element` calls (`Work.Call.calledProcess`). -/
  calledProcess : Ctx → ElementId → Option CalledProcess := fun _ _ => none

/-- The answer `ctx`'s input carries for `request`, or the request for it. A thrown answer rolls the command back as
`listener-thrown`, as a parameter's thrown script does (`script-thrown`), as CIB's exception rolls its transaction back (a
class-named catch is not imitated, CIB-EXT-0029); an answer's `unsupported` ends the input `unsupported`. A run that
needs an answer beyond `Bounds.listenerAnswers` ends `unsupported` instead of requesting it, so the host's reruns stay
bounded. -/
def answer (ctx : Ctx) (request : ListenerRequest) : Except Failure (List VariableOp × Option (String × Option String)) :=
  match ctx.answers.listenerAnswer request.key with
  | some (.ran operations) => .ok (operations, none)
  | some (.raised code message operations) => .ok (operations, some (code, message))
  | some (.thrown _) => .error (.rolledBack "listener-thrown")
  -- dynamic-only(via Halt.unsupported): the code the host answered with
  | some (.unsupported code) => .error (.unsupported code)
  | none =>
    if ctx.answers.listeners.length < ctx.program.options.bounds.listenerAnswers then .error (.request (.listener request))
    -- dynamic-only(capacity): how many listeners a closure runs is the run's data; admission refuses every listener
    else .error (.unsupported "listener-answer-bound")

/-- Where a site's listeners run, read off the state each is asked in: the holder their keys name, the holder's text the
host finds them under, the scope occurrence their outward operations start from, the scope occurrence their own
operations act on (`ListenersHooks.ownTarget`), computed when one asks, and the source the writes carry. -/
structure ListenerPlace where
  holder : ListenerHolder
  text : String
  scope : ScopeOccurrenceId
  own : Unit → Except Failure (Option ScopeOccurrenceId)
  source : WriteSource

/-- The own target of a cancelled site, whose event is `.end true`: refused, since CIB keeps such a write on the
occurrence's own execution or its enclosing one, which may be a frame the cancellation removed (retained
`cancelled-end-subprocess`, `cancelled-end-scope-task`, `cancelled-end-event-subprocess`). -/
def cancelledOwn : Unit → Except Failure (Option ScopeOccurrenceId) :=
  -- dynamic-only(mechanism PLAN:G): whether an end listener's run is a cancellation's is the run's
  fun _ => .error (.unsupported "listener-local-cancelled")

/-- An occurrence's listeners run in its own scope occurrence if it has one, else in its scope occurrence, written as
the occurrence. -/
def occurrencePlace (hooks : ListenersHooks) (ctx : Ctx) (occurrence : Occurrence) (state : State) : ListenerPlace :=
  { holder := .occurrence
      { processInstanceId := state.instanceOf occurrence.scope, element := occurrence.element
        activation := occurrence.activation, role := occurrence.role }
    text := occurrence.element.value
    scope := (state.localScope? occurrence.id).getD occurrence.scope
    own := fun _ => hooks.ownTarget ctx (some (occurrence.element, occurrence.id)) occurrence.scope state
    source := .occurrence (state.keyOf occurrence) }

/-- Whether one of the removed frames `chain` is an occurrence of the Scope that declares the item `name`: what stands
around it is then read from outside that Scope, and no variable there is the item. -/
def itemRemoved (program : Program) (chain : List RemovedFrame) (name : String) : Bool :=
  (program.itemScope? name).any fun element => chain.any (·.entry.element == some element)

/-- Whether an occurrence of the Scope that declares the item `name` encloses a listener that reads through the removed
frames `chain` and then from the standing `scope` outward, as `State.declaring?` answers for a standing reader. A called
instance's root in `chain` is the top of that instance's variables: nothing of its caller encloses the listener. -/
def itemEncloses (program : Program) (state : State) (scope : ScopeOccurrenceId) (chain : List RemovedFrame) (name : String) :
    Bool :=
  itemRemoved program chain name ||
    (!chain.any (·.entry.calledInstance.isSome) &&
      (program.itemScope? name).any fun element => (state.declaring? scope element).isSome)

/-- Whether `frame`, one of the removed frames `chain` a listener reads through before the variables seen from the standing
`scope`, holds `name` for its write or read, as `State.shows` and `Data.itemOwner?` read a standing one: a Scope's item,
set or unset, only in an occurrence of that Scope where one encloses the listener (`itemEncloses`); any other name where
it is bound. -/
def removedHolds (program : Program) (state : State) (scope : ScopeOccurrenceId) (chain : List RemovedFrame)
    (frame : RemovedFrame) (name : String) : Bool :=
  if itemEncloses program state scope chain name then frame.entry.element == program.itemScope? name
  -- A called instance's root is the top of that instance's variables: no write from inside it reaches its caller.
  else frame.entry.calledInstance.isSome || frame.variables.contains name

/-- `chain` with `name` set to `value`, or removed for `none`, in the first frame that `holds` it, `none` when none
does. -/
def removedWrite (holds : RemovedFrame → Bool) (chain : List RemovedFrame) (name : String) (value : Option Value) :
    Option (List RemovedFrame) :=
  match chain with
  | [] => none
  | frame :: rest =>
    if holds frame then
      some ({ frame with variables := value.elim (frame.variables.erase name) (frame.variables.insert name ·) } :: rest)
    else (removedWrite holds rest name value).map (frame :: ·)

/-- The listeners at `place` for `event`, from the `position`th on, each asked of the host in turn and its operations
applied before the next is asked; none runs after one that raised, whose error it returns. A cancelled occurrence's
listeners also read through the frames `chain` its removal took (`removedChain`), innermost first, before what `place`'s
scope occurrence sees, and a `set` or `remove` of a name a frame of `chain` holds acts in that frame, which later
listeners read and the micro-step then drops; every other one acts outward from `place`'s scope occurrence. It returns
`chain` as the last listener asked left it. Every other stage passes no frame. -/
def runAt (hooks : ListenersHooks) (ctx : Ctx) (place : State → ListenerPlace) (event : ListenerEvent) :
    List RemovedFrame → Nat → List ExecutionListener → State →
      Except Failure (State × Option (String × Option String) × List RemovedFrame)
  | chain, _, [], state => .ok (state, none, chain)
  | chain, position, _ :: rest, state => do
    let at_ := place state
    let holds (carried : List RemovedFrame) (name : String) (frame : RemovedFrame) : Bool :=
      removedHolds ctx.program state at_.scope carried frame name
    let shown := chain.flatMap fun frame => frame.variables.toList.filter fun binding => holds chain binding.1 frame
    let request : ListenerRequest :=
      { key := at_.holder.listenerKey event position
        holder := at_.text
        event := event
        position := position
        -- A chain that reaches a called instance's root reads nothing of the caller that `place` stands in.
        bindings := hooks.bindings (shown ++
          if chain.any (·.entry.calledInstance.isSome) then []
          else (state.visible ctx.program at_.scope).filter fun binding => !itemRemoved ctx.program chain binding.1) }
    let (operations, raised) ← answer ctx request
    let write (carried : List RemovedFrame) (name : String) : Option Value → Option (List RemovedFrame) :=
      removedWrite (holds carried name) carried name
    let (chain, written) ← hooks.apply write ctx at_.scope at_.own at_.source operations chain state
    match raised with
    | some error => .ok (written, some error, chain)
    | none => runAt hooks ctx place event chain (position + 1) rest written

/-- The listeners of `occurrence` for `event` (`runAt` at `occurrencePlace`). -/
def runListeners (hooks : ListenersHooks) (ctx : Ctx) (occurrence : Occurrence) (event : ListenerEvent) :
    Nat → List ExecutionListener → State → Except Failure (State × Option (String × Option String) × List RemovedFrame) :=
  runAt hooks ctx (occurrencePlace hooks ctx occurrence) event []

/-- The listeners a stage runs: the start listeners at a begin (`leave` none), the end listeners at a completion; none of
an occurrence raised away, whose listeners the raise's search runs, and none of any occurrence but an element's own: a
Multi-Instance body's listeners are its instances', and a job's anchor is no activity instance, so its run asks for none
(CIB runs an `asyncAfter` element's end listeners before the job, `PvmAtomicOperationTransitionNotifyListenerEnd.java:54`
and `PvmAtomicOperationActivityNotifyListenerEnd.java:47`, and an `asyncBefore` job its start listeners after it). -/
def listenersAt (ctx : Ctx) (occurrence : Occurrence) (leave : Option Leave) : ListenerEvent × List ExecutionListener :=
  let declared (event : String) := (ctx.program.executionListeners occurrence.element).filter (·.event == some event)
  if !occurrence.role.isElement then (.start, []) else
  match leave with
  | none => (.start, declared "start")
  | some .raised => (.end false, [])
  | some .outgoing | some (.flows _) => (.end false, declared "end")

/-- `Hooks.listen`, whose raise carries `carried` before the micro-step's unoffered writes. A compensation handler's end
listener that raises rolls the input back
(`listener-compensation-raised`): CIB ends a handler its compensation throw ran by `endCompensation`
(`BpmnActivityBehavior.java:120-122`), whose `FIRE_ACTIVITY_END` handles no listener failure as a BPMN error
(`AbstractPvmEventAtomicOperation.java:43,62`). -/
def listen (hooks : ListenersHooks) (ctx : Ctx) (occurrence : Occurrence) (leave : Option Leave)
    (carried : List WriteEvent) (state : State) : Except Failure (State × Listened) :=
  match listenersAt ctx occurrence leave with
  | (_, []) => .ok (state, .silent)
  | (event, listeners) => do
    match ← runListeners hooks ctx occurrence event 0 listeners state with
    | (state, none, _) => .ok (state, .ran)
    | (state, some (code, message), _) =>
      if event matches .end _ && occurrence.continuation.home?.isSome then .error (.rolledBack "listener-compensation-raised") else
      let state := if event matches .end _ then state.markEndRaised occurrence.id else state
      .ok (state.raiseCarrying (.error code message)
        { element := occurrence.element, scope := occurrence.scope, activation := occurrence.activation,
          thrower := some occurrence.id, host := some occurrence.id, offers := carried }, .raised)

/-- A flow's take listeners run in the scope occurrence `scope` its token stands in, written from it, under the name of
the occurrence `source` that left by it, an element occurrence or a Multi-Instance body. -/
def takenPlace (hooks : ListenersHooks) (ctx : Ctx) (flow : Flow) (scope : ScopeOccurrenceId) (source : FlowSource)
    (state : State) : ListenerPlace :=
  let left : OccurrenceName :=
    { processInstanceId := state.instanceOf scope, element := flow.source, activation := source.activation, role := source.role }
  { holder := .taken left flow.id
    text := flow.id.value
    scope
    own := fun _ => hooks.ownTarget ctx none scope state
    source := state.scopeSource scope }

/-- `Hooks.take`: the take listeners of `flow`, whose token stands in the scope occurrence `scope`, left by the
occurrence `source` (`Token.flow`). They run in `scope` and write from it outward, as CIB runs them on the execution that
takes the flow (`AbstractPvmAtomicOperationTransitionNotifyListenerTake.java:34-50`), and an error one raises is
searched from `scope` with no host and no thrower: the source has left, so its boundaries do not see it. Its public
origin is the source occurrence under its own counter, a Multi-Instance body's included, which CIB runs the take on
once its instances are done, and, behind an `asyncAfter` job, the source the job's anchor kept (`Occurrence.released`),
as CIB runs the take in the job under the source's execution (R-18's A1). Every token names its source, since only an
element occurrence, a Multi-Instance body and such an anchor leave by flows (`Feature.Flow.leaveSource`), so a token
without one is an invariant failure, never a raise under a wrong activation. -/
def take (hooks : ListenersHooks) (ctx : Ctx) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource)
    (state : State) : Except Failure (State × Listened) :=
  match ctx.program.flow? flow with
  | none => .ok (state, .silent)
  | some taken =>
    if taken.listeners.isEmpty then .ok (state, .silent) else
    match source with
    | none => .error (.semanticFailure .invariant "listener-take-without-source")
    | some left => do
      match ← runAt hooks ctx (takenPlace hooks ctx taken scope left) .take [] 0 taken.listeners state with
      | (state, none, _) => .ok (state, .ran)
      | (state, some (code, message), _) =>
        .ok (state.raiseCarrying (.error code message)
          { element := taken.source, scope, activation := left.activation, thrower := none, role := left.role }, .raised)

/-- The listeners `listeners` of the process whose instance has the root `root` and whose key is `text`, for `event`, at
that root, written from it, whose own variables are the root's but for a cancellation's (`cancelledOwn`); a raise rolls
the input back (`listener-process-raised`). -/
def listenProcess (hooks : ListenersHooks) (ctx : Ctx) (text : String) (listeners : List ExecutionListener)
    (event : ListenerEvent) (root : ScopeOccurrenceId) (state : State) : Outcome := do
  let name := match event with
    | .start => "start"
    | .end _ => "end"
    | .take => "take"
  let place (state : State) : ListenerPlace :=
    { holder := .process (state.instanceOf root), text, scope := root
      own := if event matches .end true then cancelledOwn else fun _ => .ok (some root), source := state.scopeSource root }
  match ← runAt hooks ctx place event [] 0 (listeners.filter (·.event == some name)) state with
  | (state, none, _) => .ok state
  | (_, some _, _) => .error (.rolledBack "listener-process-raised")

/-- `Hooks.processListen`: the listeners for `event` of the process whose instance has the root `root`, at that root
(`listenProcess`): the root process's at `State.root`, and at a called root those of the process its Call bound
(`State.calledProcessAt?`), under that process's key, as CIB runs a called instance's start listeners as any process
instance's (`PvmAtomicOperationProcessStart.java:41-47`, R-18). Any other scope occurrence runs none. -/
def processListen (hooks : ListenersHooks) (ctx : Ctx) (event : ListenerEvent) (root : ScopeOccurrenceId) (state : State) :
    Outcome :=
  if root == State.root then
    listenProcess hooks ctx ctx.program.identity.processId ctx.program.listeners event State.root state
  else match state.calledProcessAt? ctx.program root with
    | some process => listenProcess hooks ctx process.definition.key process.listeners event root state
    | none => .ok state

/-- `Feature.Work.WorkHooks.calledListen`: the listeners for `event` of the process a Call called, at the called root
`root`, under that process's key, as CIB runs a called instance's start and end listeners as any process instance's
(`PvmAtomicOperationProcessStart.java:41-47`, `PvmAtomicOperationProcessEnd.java:37-61`, R-18). -/
def calledListen (hooks : ListenersHooks) (ctx : Ctx) (process : CalledProcess) (event : ListenerEvent)
    (root : ScopeOccurrenceId) (state : State) : Outcome :=
  listenProcess hooks ctx process.definition.key process.listeners event root state

/-- The frames a cancelled occurrence's listeners read from `scope` outward, innermost first: each scope occurrence on
the way that the running micro-step removed (`Draft.frames`), up to the first that stands, which it returns. A removed
scope occurrence the draft holds no frame of shows nothing; the root always stands. -/
def removedChain (state : State) : (segments : List ScopeSegment) → (scope : ScopeOccurrenceId) →
    scope.segments = segments → List RemovedFrame × ScopeOccurrenceId
  | [], scope, _ => ([], scope)
  | _ :: rest, scope, segments =>
    if state.stands scope then ([], scope) else
      let (chain, standing) := removedChain state rest (scope.up segments) rfl
      match state.draft.frames.find? (·.entry.id == scope) with
      | some frame => (frame :: chain, standing)
      | none => (chain, standing)

/-- `chain` up to the first called instance's root it reaches, whose instance the listeners reading it belong to. -/
def sealedChain (chain : List RemovedFrame) : List RemovedFrame :=
  match chain.findIdx? (·.entry.calledInstance.isSome) with
  | some index => chain.take (index + 1)
  | none => chain

/-- The end listeners of the process the Call `occurrence` called, flagged cancelled, as CIB deletes the called instance
before the Call's own execution (`PvmAtomicOperationDeleteCascade.java:35-70`, R-18), read and written through the
called root's frame this micro-step removed; none when it removed no such frame. -/
def calledEnds (hooks : ListenersHooks) (ctx : Ctx) (occurrence : Occurrence) (standing : ScopeOccurrenceId)
    (state : State) : Outcome :=
  match (state.draft.frames.find? fun frame =>
      frame.entry.occurrence == some occurrence.id && frame.entry.calledInstance.isSome).bind
      fun frame => frame.entry.calledInstance.map (frame, ·), hooks.calledProcess ctx occurrence.element with
  | some (frame, name), some process => do
    let place (state : State) : ListenerPlace :=
      { holder := .process name, text := process.definition.key, scope := standing, own := cancelledOwn
        source := .occurrence (state.keyOf occurrence) }
    let listeners := process.listeners.filter (·.event == some "end")
    match ← runAt hooks ctx place (.end true) [frame] 0 listeners state with
    | (state, none, chain) => .ok (state.rewriteFrames chain)
    | (_, some _, _) => .error (.rolledBack "listener-cancel-raised")
  | _, _ => .ok state

/-- `Hooks.cancelled`: the end listeners of `occurrence`, cancelled in the running micro-step, flagged cancelled, as
CIB runs them while it removes the execution (`PvmExecutionImpl.java:362-368`), read and written through the frames its
removal took (`runAt` with them), whose writes into those frames stay in the draft (`State.rewriteFrames`) for the
cancellations after it, as a CIB execution keeps its variables until its own removal, so a later cancellation's listener
reads what an earlier one wrote into it; a raise rolls the input back, as CIB propagates no BPMN error from a cancellation. A Multi-Instance body
runs none, its instances' listeners being theirs. A Call's called process's end listeners run first (`calledEnds`), and
an occurrence inside a called instance reads through its removed chain only up to the called root (`sealedChain`) and
takes that instance's name. -/
def cancelledEnds (hooks : ListenersHooks) (ctx : Ctx) (occurrence : Occurrence) (state : State) : Outcome := do
  let own := (state.draft.frames.find? fun frame =>
    frame.entry.occurrence == some occurrence.id && frame.entry.calledInstance.isNone).map (·.entry.id)
  let start := own.getD occurrence.scope
  let (whole, standing) := removedChain state start.segments start rfl
  let chain := sealedChain whole
  let named (state : State) := ((chain.getLast?).bind (·.entry.calledInstance)).getD (state.instanceOf standing)
  let state ← calledEnds hooks ctx occurrence standing state
  let place (state : State) : ListenerPlace :=
    { holder := .occurrence
        { processInstanceId := named state, element := occurrence.element
          activation := occurrence.activation, role := occurrence.role }
      text := occurrence.element.value
      scope := standing
      own := cancelledOwn
      source := .occurrence (state.keyOf occurrence) }
  if occurrence.role.isBody then .ok state else
  match (ctx.program.executionListeners occurrence.element).filter (·.event == some "end") with
  | [] => .ok state
  | listeners => do
    match ← runAt hooks ctx place (.end true) chain 0 listeners state with
    | (state, none, chain) => .ok (state.rewriteFrames chain)
    | (_, some _, _) => .error (.rolledBack "listener-cancel-raised")

end Kernel.Feature.Listeners
