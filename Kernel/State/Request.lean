module

public import Kernel.IL.Types

/-! # Host evaluation requests

What a step asks its host to evaluate inside the reaching command's transaction, and the answers an input carries back
([script semantics](../../docs/kernel/semantics/SCRIPT-SEMANTICS-SPEC.md#host-evaluated-values-inside-a-transition)).
Part of `Kernel.State`, which re-exports it.
-/

public section

namespace Kernel

mutual
/-- Structural equality of values, the key equality of a script request's bindings: kind, then structure, entry order
included, and a double by its bits (`Laws.State.Request.identical_iff_eq`). Written out because no catch-all may cover
`Value` outside a codec (guard 2), which a derived `DecidableEq` would add. -/
def Value.identical : Value → Value → Bool
  | .null left, right =>
    match right with
    | .null right => left == right
    | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .string _ | .stringList _ | .list _ | .map _
    | .opaque _ => false
  | .bool left, right =>
    match right with
    | .bool right => left == right
    | .null _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .string _ | .stringList _ | .list _ | .map _
    | .opaque _ => false
  | .int left leftClass, right =>
    match right with
    | .int right rightClass => left == right && leftClass == rightClass
    | .null _ | .bool _ | .decimal _ _ | .double _ | .date _ | .string _ | .stringList _ | .list _ | .map _
    | .opaque _ => false
  | .decimal coefficient scale, right =>
    match right with
    | .decimal other otherScale => coefficient == other && scale == otherScale
    | .null _ | .bool _ | .int _ _ | .double _ | .date _ | .string _ | .stringList _ | .list _ | .map _
    | .opaque _ => false
  | .double left, right =>
    match right with
    | .double right => left == right
    | .null _ | .bool _ | .int _ _ | .decimal _ _ | .date _ | .string _ | .stringList _ | .list _ | .map _
    | .opaque _ => false
  | .date left, right =>
    match right with
    | .date right => left == right
    | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .string _ | .stringList _ | .list _ | .map _
    | .opaque _ => false
  | .string left, right =>
    match right with
    | .string right => left == right
    | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .stringList _ | .list _ | .map _
    | .opaque _ => false
  | .stringList left, right =>
    match right with
    | .stringList right => left == right
    | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .string _ | .list _ | .map _
    | .opaque _ => false
  | .list left, right =>
    match right with
    | .list right => Value.identicalItems left right
    | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .string _ | .stringList _ | .map _
    | .opaque _ => false
  | .map left, right =>
    match right with
    | .map right => Value.identicalBindings left right
    | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .string _ | .stringList _ | .list _
    | .opaque _ => false
  | .opaque left, right =>
    match right with
    | .opaque right => left == right
    | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .string _ | .stringList _ | .list _
    | .map _ => false

/-- `Value.identical` item by item. -/
def Value.identicalItems : List Value → List Value → Bool
  | [], [] => true
  | left :: lefts, right :: rights => Value.identical left right && Value.identicalItems lefts rights
  | [], _ :: _ | _ :: _, [] => false

/-- `Value.identical` entry by entry, names and order included. -/
def Value.identicalBindings : List (String × Value) → List (String × Value) → Bool
  | [], [] => true
  | (name, left) :: lefts, (other, right) :: rights =>
    name == other && Value.identical left right && Value.identicalBindings lefts rights
  | [], _ :: _ | _ :: _, [] => false
end

/-- A script a step asks its host to evaluate: its format, its inline source and the read-only bindings it sees, each
visible name once, its nearest owner's, in name order. The three are its key, so the answer a run reads never depends
on an occurrence or on the order in which the closure reached the script. -/
structure ScriptRequest where
  format : String
  source : String
  bindings : List (String × Value)

/-- Whether two requests ask the same: equal format and source, and identical bindings. -/
def ScriptRequest.sameKey (left right : ScriptRequest) : Bool :=
  left.format == right.format && left.source == right.source && Value.identicalBindings left.bindings right.bindings

/-- The point a listener runs at: an element's or process's `start`, its `end`, `cancelled` when a removal ends it
(CIB's `execution.isCanceled()`), or a Sequence Flow's `take`. -/
inductive ListenerEvent where
  | start
  | «end» (cancelled : Bool)
  | take
  deriving DecidableEq

/-- An execution listener that a step asks its host to run, a handler (`ListenerHandler`) or a script alike: the host
finds either by where it runs, never by its content, since CIB's `execution` lets a script read the run it belongs to.
The listener is the `position`th of the `event` listeners of `holder`, the element, Sequence Flow or
process whose list holds it, which the host finds in the program it deployed. `key` is the opaque canonical encoding of
the occurrence or instance it runs for, its event and its position: the host only echoes it, and the kernel matches an
answer by equality with the key it computes again, so a key is valid only with its input and never reaches an
observation. `bindings` are the variables it sees, as a script request's. -/
structure ListenerRequest where
  key : String
  holder : String
  event : ListenerEvent
  position : Nat
  bindings : List (String × Value)

/-- Guarded type: what a step asks its host to evaluate before it can commit. A request is never an outcome: a host
answers it and runs the input again, and one that reaches a recorder is a harness failure (`Failure.recorded`). -/
inductive HostRequest where
  | script (payload : ScriptRequest)
  | listener (payload : ListenerRequest)

/-- The host's answer to a script request: the value it completed with, inside the Script value domain, `undefined`
answered as `null`; the message it threw; or `unsupported` with the code of what the profile cannot represent (a
result or a read outside the domain, a host object, the host's evaluation deadline). -/
inductive HostAnswer where
  | value (result : Value)
  | thrown (message : String)
  | unsupported (code : String)

/-- Guarded type: `Kernel.Feature.Data.applyOps` owns matching on it. One variable operation a host-run script or
listener made through CIB's `execution` (R-48, R-67), in the order it made them; the site decides where "outward" starts
and which scope occurrence is its own (`Feature.Data.applyOps`). `setVariables` and `setVariablesLocal` are one `set` or
`setLocal` per entry in the order CIB reads the entries, and `removeVariables(names)` and `removeVariablesLocal(names)`
one `remove` or `removeLocal` per name (`AbstractVariableScope.java:262-315`). A write through another execution
(`getProcessInstance`, `getSuperExecution`, `getParent`) has no operation: the host refuses it (`script-host-object`). -/
inductive VariableOp where
  /-- `setVariable` (`AbstractVariableScope.java:327-346`): the nearest scope occurrence holding the name outward from the
  site, else where `Feature.Data.landing` creates it. -/
  | set (name : String) (value : Value)
  /-- `setVariableLocal` (`:354-400`): the site's own variables. -/
  | setLocal (name : String) (value : Value)
  /-- `removeVariable` (`:447-465`): the nearest holder outward; none, nothing. -/
  | remove (name : String)
  /-- `removeVariableLocal` (`:467-490`): the site's own variables; absent, nothing. -/
  | removeLocal (name : String)
  /-- `setVariable(name, value, activityId)` (`PvmExecutionImpl.java:1704-1714`), whose target execution the kernel
  does not resolve: refused at run time (`script-write-target-activity`). -/
  | setIn (name : String) (value : Value) (activity : String)

/-- The host's answer to a listener request: it ran, with the variable operations it made in order; it threw a BPMN error
with `code` and its optional `message` after its `operations`; it threw anything else, with its message; or
`unsupported` with the code of what the profile cannot represent. -/
inductive ListenerAnswer where
  | ran (operations : List VariableOp)
  | raised (code : String) (message : Option String) (operations : List VariableOp)
  | thrown (message : String)
  | unsupported (code : String)

/-- One answer an input carries, with the request it answers. -/
inductive Answer where
  | script (request : ScriptRequest) (answer : HostAnswer)
  | listener (request : ListenerRequest) (answer : ListenerAnswer)

/-- The script request an answer answers, if it answers one. -/
def Answer.script? : Answer → Option (ScriptRequest × HostAnswer)
  | .script request answer => some (request, answer)
  | .listener _ _ => none

/-- The listener request an answer answers, if it answers one. -/
def Answer.listener? : Answer → Option (ListenerRequest × ListenerAnswer)
  | .script _ _ => none
  | .listener request answer => some (request, answer)

/-- The answers an input carries, each with the request it answers, at most one per key (`ScriptRequest.sameKey`, a
listener request's `key`), which the stimulus decoder checks, so the answer a request reads never depends on the list's
order. -/
abbrev Answers := List Answer

/-- The answers to script requests, in order. -/
def Answers.scripts (answers : Answers) : List (ScriptRequest × HostAnswer) := answers.filterMap Answer.script?

/-- The answer `answers` holds for `request`, if any. -/
def Answers.answerTo (answers : Answers) (request : ScriptRequest) : Option HostAnswer :=
  (answers.scripts.find? fun (asked, _) => asked.sameKey request).map (·.2)

/-- The answers to listener requests, in order. -/
def Answers.listeners (answers : Answers) : List (ListenerRequest × ListenerAnswer) := answers.filterMap Answer.listener?

/-- The answer `answers` holds for the listener request whose key is `key`, if any. -/
def Answers.listenerAnswer (answers : Answers) (key : String) : Option ListenerAnswer :=
  (answers.listeners.find? fun (asked, _) => asked.key == key).map (·.2)

end Kernel
