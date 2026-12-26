module

public import Kernel.State.Token
import all Kernel.State.Token

/-! # Laws of the kernel state: what a token holds

The position, busy scope occurrence and arrival flow of each kind of queued token (`Token.flowReach`, `Token.busyScope`,
`Token.arrivalFlow?`), as the equations of their bodies, which only this module sees, and the facts a module outside
`Token`'s dispatch owners reads instead of matching a token (`scripts/kernel-dispatch.lean`). Nothing executable
imports this module.
-/

public section

namespace Kernel.Laws.State

open Kernel

theorem flowReach_flow (sequenceFlow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) :
    (Token.flow sequenceFlow scope source).flowReach = [(scope, .flow sequenceFlow)] := by
  unfold Token.flowReach; rfl

theorem flowReach_begin (request : BeginRequest) : (Token.begin request).flowReach = [] := by
  unfold Token.flowReach; rfl

theorem flowReach_deferred (scope : ScopeOccurrenceId) (action : DeferredAction) :
    (Token.deferred scope action).flowReach = [] := by
  unfold Token.flowReach; rfl

/-- A flow token keeps its own scope occurrence busy. -/
theorem busyScope_flow (sequenceFlow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) :
    (Token.flow sequenceFlow scope source).busyScope = scope := by
  unfold Token.busyScope; rfl

/-- A deferred begin keeps the scope occurrence it begins in busy. -/
theorem busyScope_begin (request : BeginRequest) : (Token.begin request).busyScope = request.scope := by
  unfold Token.busyScope; rfl

/-- A deferred action keeps its own scope occurrence busy. -/
theorem busyScope_deferred (scope : ScopeOccurrenceId) (action : DeferredAction) :
    (Token.deferred scope action).busyScope = scope := by
  unfold Token.busyScope; rfl

theorem arrivalFlow?_flow (sequenceFlow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) :
    (Token.flow sequenceFlow scope source).arrivalFlow? = some sequenceFlow := by
  unfold Token.arrivalFlow?; rfl

theorem arrivalFlow?_begin (request : BeginRequest) : (Token.begin request).arrivalFlow? = none := by
  unfold Token.arrivalFlow?; rfl

theorem arrivalFlow?_deferred (scope : ScopeOccurrenceId) (action : DeferredAction) :
    (Token.deferred scope action).arrivalFlow? = none := by
  unfold Token.arrivalFlow?; rfl

/-- A token holds a position exactly when it arrives on a flow: the flow's, in the scope occurrence it keeps busy. -/
theorem mem_flowReach {token : Token} {scope : ScopeOccurrenceId} {key : ReachKey} :
    (scope, key) ∈ token.flowReach ↔ ∃ flow, key = .flow flow ∧ token.arrivalFlow? = some flow ∧ token.busyScope = scope := by
  cases token with
  | flow sequenceFlow tokenScope _ =>
    simp only [flowReach_flow, arrivalFlow?_flow, busyScope_flow, List.mem_singleton, Prod.mk.injEq, Option.some.injEq]
    exact ⟨fun ⟨here, keyed⟩ => ⟨sequenceFlow, keyed, rfl, here.symm⟩, fun ⟨_, keyed, same, here⟩ => ⟨here.symm, same ▸ keyed⟩⟩
  | begin request => simp [flowReach_begin, arrivalFlow?_begin]
  | deferred owner action => simp [flowReach_deferred, arrivalFlow?_deferred]

/-- Flow tokens hold no deferred begin. -/
theorem begin_not_mem_flows (request : BeginRequest) (flows : List FlowId) (scope : ScopeOccurrenceId)
    (source : Option FlowSource) : Token.begin request ∉ flows.map (Token.flow · scope source) := by
  simp

theorem flow_ne_begin (sequenceFlow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource)
    (request : BeginRequest) : Token.flow sequenceFlow scope source ≠ .begin request := nofun

theorem deferred_not_mem_flows {scope : ScopeOccurrenceId} (action : DeferredAction) (flows : List FlowId)
    (owner : ScopeOccurrenceId) (source : Option FlowSource) : Token.deferred scope action ∉ flows.map (Token.flow · owner source) := by
  simp

theorem deferred_not_mem_begins {scope : ScopeOccurrenceId} (action : DeferredAction) (requests : List BeginRequest) :
    Token.deferred scope action ∉ requests.map Token.begin := by
  simp

end Kernel.Laws.State
