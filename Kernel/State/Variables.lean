module

public import Kernel.State

/-! # Writing variables

The frame a write lands in (`declaring?`, `owner?`) and the two write primitives, `setVariable` and `removeVariable`,
which log each write for `Hooks.written`. Part of the State layer, above `Kernel.State`; its one caller,
`Kernel.Feature.Data`, the only writer of variables (guard 17), imports it directly.
-/

public section

namespace Kernel

namespace State

/-- The nearest occurrence of the Scope `element` from `scope` outward, up to the root of its process instance: the
occurrence whose frame holds the items `element` declares for a site in `scope`. -/
def declaring? (state : State) (scope : ScopeOccurrenceId) (element : ElementId) : Option ScopeOccurrenceId :=
  let rec go : (segments : List ScopeSegment) → (scope : ScopeOccurrenceId) → scope.segments = segments →
      Option ScopeOccurrenceId
    | [], _, _ => if ((state.scopeOf? root).bind (·.element)) == some element then some root else none
    | _ :: rest, scope, segments =>
      if ((state.scopeOf? scope).bind (·.element)) == some element then some scope
      else if state.calledRoot scope then none
      else if state.stands scope then go rest (scope.up segments) rfl else none
  go scope.segments scope rfl

/-- Whether the own variables of `scope` bind `name`. -/
def bindsOwn (state : State) (scope : ScopeOccurrenceId) (name : String) : Bool :=
  (state.variables.getD scope ∅).contains name

/-- The innermost scope visible from `scope` that declares `name`, up to the root of its process instance. -/
def owner? (state : State) (scope : ScopeOccurrenceId) (name : String) : Option ScopeOccurrenceId :=
  let rec go : (segments : List ScopeSegment) → (scope : ScopeOccurrenceId) → scope.segments = segments →
      Option ScopeOccurrenceId
    | [], _, _ => if state.bindsOwn root name then some root else none
    | _ :: rest, scope, segments =>
      if state.bindsOwn scope name then some scope
      else if state.calledRoot scope then none
      else if state.stands scope then go rest (scope.up segments) rfl else none
  go scope.segments scope rfl

/-- Set `name` in `target`'s own variables and log the write. -/
def setVariable (state : State) (target : ScopeOccurrenceId) (name : String) (value : Value) : State :=
  let current := state.variables.getD target ∅
  let kind : VariableEvent := if current.contains name then .update else .create
  { state with
      writes := state.writes ++ [({ scope := target, name, kind } : WriteEvent)]
      variables := state.variables.insert target (current.insert name value) }

/-- Set `name` in `target`'s own variables without logging the write, so that no Conditional item is offered it
(`Writer.offered`). -/
def setUnoffered (state : State) (target : ScopeOccurrenceId) (name : String) (value : Value) : State :=
  { state.setVariable target name value with writes := state.writes }

/-- Set `name` in `target`'s own variables, logging the write when the writer's writes are `offered` (`Writer.offered`). -/
def setVariableAs (state : State) (offered : Bool) (target : ScopeOccurrenceId) (name : String) (value : Value) : State :=
  if offered then state.setVariable target name value else state.setUnoffered target name value

/-- Delete `name` from `target`'s own variables and log the deletion. -/
def removeVariable (state : State) (target : ScopeOccurrenceId) (name : String) : State :=
  { state with
      writes := state.writes ++ [({ scope := target, name, kind := .delete } : WriteEvent)]
      variables := state.variables.modify target (·.erase name) }

end State

end Kernel
