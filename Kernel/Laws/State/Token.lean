module

public import Kernel.State.Token
import all Kernel.State.Token

/-! # Laws of the kernel state: what a token holds

The position, busy scope occurrence and arrival flow of each kind of queued token (`Token.flowReach`, `Token.busyScope`,
`Token.arrivalFlow?`), as the equations of their bodies, which only this module sees. Nothing executable imports this
module.
-/

public section

namespace Kernel.Laws.State

open Kernel

theorem flowReach_flow (sequenceFlow : FlowId) (scope : ScopeOccurrenceId) :
    (Token.flow sequenceFlow scope).flowReach = [(scope, .flow sequenceFlow)] := by
  unfold Token.flowReach; rfl

theorem flowReach_begin (request : BeginRequest) : (Token.begin request).flowReach = [] := by
  unfold Token.flowReach; rfl

/-- A flow token keeps its own scope occurrence busy. -/
theorem busyScope_flow (sequenceFlow : FlowId) (scope : ScopeOccurrenceId) : (Token.flow sequenceFlow scope).busyScope = scope := by
  unfold Token.busyScope; rfl

/-- A deferred begin keeps the scope occurrence it begins in busy. -/
theorem busyScope_begin (request : BeginRequest) : (Token.begin request).busyScope = request.scope := by
  unfold Token.busyScope; rfl

theorem arrivalFlow?_flow (sequenceFlow : FlowId) (scope : ScopeOccurrenceId) :
    (Token.flow sequenceFlow scope).arrivalFlow? = some sequenceFlow := by
  unfold Token.arrivalFlow?; rfl

theorem arrivalFlow?_begin (request : BeginRequest) : (Token.begin request).arrivalFlow? = none := by
  unfold Token.arrivalFlow?; rfl

end Kernel.Laws.State
