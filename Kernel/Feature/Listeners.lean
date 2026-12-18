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

/-- The listeners of `occurrence` for `event`, from the `position`th on, each asked of the host in turn and its writes
made before the next is asked; none runs after one that raised, whose error it returns. -/
def runListeners (hooks : ListenersHooks) (ctx : Ctx) (occurrence : Occurrence) (event : ListenerEvent) :
    Nat → List ExecutionListener → State → Except Failure (State × Option (String × Option String))
  | _, [], state => .ok (state, none)
  | position, _ :: rest, state => do
    let scope := (state.localScope? occurrence.id).getD occurrence.scope
    let name : OccurrenceName :=
      { processInstanceId := state.instanceOf occurrence.scope
        element := occurrence.element
        activation := occurrence.activation
        role := occurrence.role }
    let request : ListenerRequest :=
      { key := (ListenerHolder.occurrence name).listenerKey event position
        holder := occurrence.element.value
        event := event
        position := position
        bindings := hooks.bindings (state.visible ctx.program scope) }
    let (writes, raised) ← answer ctx request
    let written ← hooks.write ctx scope writes { rule := .outward, source := .occurrence (state.keyOf occurrence) } state
    match raised with
    | some error => .ok (written, some error)
    | none => runListeners hooks ctx occurrence event (position + 1) rest written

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
      .ok (state.signal (.raise (.error code message)
        { element := occurrence.element, scope := occurrence.scope, activation := occurrence.activation,
          thrower := occurrence.id, host := some occurrence.id }), .raised)

end Kernel.Feature.Listeners
