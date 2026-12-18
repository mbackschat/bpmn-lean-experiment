module

public import Kernel.Hooks

/-! # Listeners

Owns what a CIB execution listener does at a stage `Step` runs: its host runs it (`HostRequest.listener`), and the
answer's variables are written from the scope occurrence its element runs in outward, in order, and its BPMN error is
raised from the occurrence as its host. A program that declares no listener asks nothing and changes nothing
(`Listened.silent`), which is what K5b states (listener design D9).
-/

public section

namespace Kernel.Feature.Listeners

/-- What Listeners asks of the features it may not import, which `Kernel.Registry` fills: Data's outward write and the
bindings a script sees, which a host-run listener sees alike. -/
structure ListenersHooks where
  write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome := fun _ _ _ _ state => .ok state
  bindings : List (String × Value) → List (String × Value) := id

/-- The answer `ctx`'s input carries for `request`, or the request for it. A thrown answer rolls the command back as
`listener-thrown`, as a parameter's thrown script does (`script-thrown`), as CIB's exception rolls its transaction back (a
class-named catch is not imitated, CIB-EXT-0029); an answer's `unsupported` ends the input `unsupported`. A run that
needs an answer beyond `Bounds.listenerAnswers` ends `unsupported` instead of requesting it, so the host's reruns stay
bounded. -/
def answer (ctx : Ctx) (request : ListenerRequest) : Except Failure (List (String × Value) × Option (String × Option String)) :=
  match ctx.answers.listenerAnswer request.key with
  | some (.ran writes) => .ok (writes, none)
  | some (.raised code message writes) => .ok (writes, some (code, message))
  | some (.thrown _) => .error (.rolledBack "listener-thrown")
  -- dynamic-only(via Halt.unsupported): the code the host answered with
  | some (.unsupported code) => .error (.unsupported code)
  | none =>
    if ctx.answers.listeners.length < ctx.program.options.bounds.listenerAnswers then .error (.request (.listener request))
    -- dynamic-only(capacity): how many listeners a closure runs is the run's data; admission refuses every listener
    else .error (.unsupported "listener-answer-bound")

/-- Where a site's listeners run, read off the state each is asked in: the holder their keys name, the holder's text the
host finds them under, the scope occurrence their writes start from and the source the writes carry. -/
structure ListenerPlace where
  holder : ListenerHolder
  text : String
  scope : ScopeOccurrenceId
  source : WriteSource

/-- An occurrence's listeners run in its own scope occurrence if it has one, else in its scope occurrence, written as
the occurrence. -/
def occurrencePlace (occurrence : Occurrence) (state : State) : ListenerPlace :=
  { holder := .occurrence
      { processInstanceId := state.instanceOf occurrence.scope, element := occurrence.element
        activation := occurrence.activation, role := occurrence.role }
    text := occurrence.element.value
    scope := (state.localScope? occurrence.id).getD occurrence.scope
    source := .occurrence (state.keyOf occurrence) }

/-- The listeners at `place` for `event`, from the `position`th on, each asked of the host in turn and its writes made
before the next is asked; none runs after one that raised, whose error it returns. -/
def runAt (hooks : ListenersHooks) (ctx : Ctx) (place : State → ListenerPlace) (event : ListenerEvent) :
    Nat → List ExecutionListener → State → Except Failure (State × Option (String × Option String))
  | _, [], state => .ok (state, none)
  | position, _ :: rest, state => do
    let at_ := place state
    let request : ListenerRequest :=
      { key := at_.holder.listenerKey event position
        holder := at_.text
        event := event
        position := position
        bindings := hooks.bindings (state.visible ctx.program at_.scope) }
    let (writes, raised) ← answer ctx request
    let written ← hooks.write ctx at_.scope writes { rule := .outward, source := at_.source } state
    match raised with
    | some error => .ok (written, some error)
    | none => runAt hooks ctx place event (position + 1) rest written

/-- The listeners of `occurrence` for `event` (`runAt` at `occurrencePlace`). -/
def runListeners (hooks : ListenersHooks) (ctx : Ctx) (occurrence : Occurrence) (event : ListenerEvent) :
    Nat → List ExecutionListener → State → Except Failure (State × Option (String × Option String)) :=
  runAt hooks ctx (occurrencePlace occurrence) event

/-- The listeners a stage runs: the start listeners at a begin (`leave` none), the end listeners at a completion; none of
an occurrence raised away, whose listeners the raise's search runs, and none of a Multi-Instance body, whose listeners
are its instances'. -/
def listenersAt (ctx : Ctx) (occurrence : Occurrence) (leave : Option Leave) : ListenerEvent × List ExecutionListener :=
  let declared (event : String) := (ctx.program.executionListeners occurrence.element).filter (·.event == some event)
  if occurrence.role.isBody then (.start, []) else
  match leave with
  | none => (.start, declared "start")
  | some .raised => (.end false, [])
  | some .outgoing | some (.flows _) => (.end false, declared "end")

/-- `Hooks.listen`. -/
def listen (hooks : ListenersHooks) (ctx : Ctx) (occurrence : Occurrence) (leave : Option Leave) (state : State) :
    Except Failure (State × Listened) :=
  match listenersAt ctx occurrence leave with
  | (_, []) => .ok (state, .silent)
  | (event, listeners) => do
    match ← runListeners hooks ctx occurrence event 0 listeners state with
    | (state, none) => .ok (state, .ran)
    | (state, some (code, message)) =>
      let state := if event matches .end _ then state.markEndRaised occurrence.id else state
      .ok (state.signal (.raise (.error code message)
        { element := occurrence.element, scope := occurrence.scope, activation := occurrence.activation,
          thrower := some occurrence.id, host := some occurrence.id }), .raised)

/-- A flow's take listeners run in the scope occurrence `scope` its token stands in, written from it, under the name of
the element occurrence of activation `activation` that left by it. -/
def takenPlace (flow : Flow) (scope : ScopeOccurrenceId) (activation : Issue) (state : State) : ListenerPlace :=
  { holder := .taken { processInstanceId := state.instanceOf scope, element := flow.source, activation, role := .element } flow.id
    text := flow.id.value
    scope
    source := state.scopeSource scope }

/-- `Hooks.take`: the take listeners of `flow`, whose token stands in the scope occurrence `scope`, left by the element
occurrence of activation `source` (`Token.flow`). They run in `scope` and write from it outward, as CIB runs them on the
execution that takes the flow (`AbstractPvmAtomicOperationTransitionNotifyListenerTake.java:34-50`), and an error one
raises is searched from `scope` with no host and no thrower: the source has left, so its boundaries do not see it. Its
public origin is the source occurrence. A flow left by an anchor or a body carries no source (`Feature.Flow.leaveSource`),
and admission refuses its listeners (`listener.execution.take.asyncAfter`, `listener.execution.take.multiInstance`). An
ungated run that meets such a take with listeners ends `unsupported`, never a raise under a wrong activation: until the
activation persists across the anchor's commit (R-18's A1), the kernel cannot name the one CIB's listener sees. -/
def take (hooks : ListenersHooks) (ctx : Ctx) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option Issue)
    (state : State) : Except Failure (State × Listened) :=
  match ctx.program.flow? flow with
  | none => .ok (state, .silent)
  | some taken =>
    if taken.listeners.isEmpty then .ok (state, .silent) else
    match source with
    -- dynamic-only(mechanism CIB-LIM-0178): admission refuses the shape; an ungated run's take needs R-18's A1
    | none => .error (.unsupported "listener-take-without-source")
    | some activation => do
      match ← runAt hooks ctx (takenPlace taken scope activation) .take 0 taken.listeners state with
      | (state, none) => .ok (state, .ran)
      | (state, some (code, message)) =>
        .ok (state.signal (.raise (.error code message)
          { element := taken.source, scope, activation, thrower := none }), .raised)

end Kernel.Feature.Listeners
