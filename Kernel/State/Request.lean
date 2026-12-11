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
    | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .string _ | .stringList _ | .list _ | .map _ => false
  | .bool left, right =>
    match right with
    | .bool right => left == right
    | .null _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .string _ | .stringList _ | .list _ | .map _ => false
  | .int left leftClass, right =>
    match right with
    | .int right rightClass => left == right && leftClass == rightClass
    | .null _ | .bool _ | .decimal _ _ | .double _ | .date _ | .string _ | .stringList _ | .list _ | .map _ => false
  | .decimal coefficient scale, right =>
    match right with
    | .decimal other otherScale => coefficient == other && scale == otherScale
    | .null _ | .bool _ | .int _ _ | .double _ | .date _ | .string _ | .stringList _ | .list _ | .map _ => false
  | .double left, right =>
    match right with
    | .double right => left == right
    | .null _ | .bool _ | .int _ _ | .decimal _ _ | .date _ | .string _ | .stringList _ | .list _ | .map _ => false
  | .date left, right =>
    match right with
    | .date right => left == right
    | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .string _ | .stringList _ | .list _ | .map _ => false
  | .string left, right =>
    match right with
    | .string right => left == right
    | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .stringList _ | .list _ | .map _ => false
  | .stringList left, right =>
    match right with
    | .stringList right => left == right
    | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .string _ | .list _ | .map _ => false
  | .list left, right =>
    match right with
    | .list right => Value.identicalItems left right
    | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .string _ | .stringList _ | .map _ => false
  | .map left, right =>
    match right with
    | .map right => Value.identicalBindings left right
    | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .string _ | .stringList _ | .list _ => false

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

/-- Guarded type: what a step asks its host to evaluate before it can commit. A request is never an outcome: a host
answers it and runs the input again, and one that reaches a recorder is a harness failure (`Failure.recorded`). -/
inductive HostRequest where
  | script (payload : ScriptRequest)

/-- The host's answer to a script request: the value it completed with, inside the Script value domain, `undefined`
answered as `null`; the message it threw; or `unsupported` with the code of what the profile cannot represent (a
result or a read outside the domain, a host object, the host's evaluation deadline). -/
inductive HostAnswer where
  | value (result : Value)
  | thrown (message : String)
  | unsupported (code : String)

/-- The answers an input carries, each with the request it answers, at most one per key (`ScriptRequest.sameKey`),
which the stimulus decoder checks, so the answer a request reads never depends on the list's order. -/
abbrev Answers := List (ScriptRequest × HostAnswer)

/-- The answer `answers` holds for `request`, if any. -/
def Answers.answerTo (answers : Answers) (request : ScriptRequest) : Option HostAnswer :=
  (answers.find? fun (asked, _) => asked.sameKey request).map (·.2)

end Kernel
