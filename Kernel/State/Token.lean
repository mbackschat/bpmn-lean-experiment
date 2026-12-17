module

public import Kernel.State.Input
public import Kernel.State.Occurrence
public import Kernel.State.Raise
public import Kernel.State.Reach

/-! # Kernel runtime state: the token stack's entries

The entries of a closure's queued work (`State.queuedTokens`, `State.batchTokens`): a token on a sequence flow, or a
deferred begin and the request it carries, with the scope occurrence each keeps busy, the reach position it holds and
the flow it arrives on.
-/

public section

namespace Kernel

/-- What `Step.begin` starts: `reserved` names a subscription's reservation to begin instead of a fresh occurrence;
for an Event Sub-Process, `writes` are the values the start writes outward from the new occurrence (mapped Data Outputs,
then delivered variables; `Step.writeStart`), `inner` the reservation of its start Event and `handled` the Error that
began it; `trigger` is what fired a start Event. -/
structure BeginRequest where
  element : ElementId
  scope : ScopeOccurrenceId
  continuation : Continuation := .flow
  incoming : Option FlowId := none
  reserved : Option OccurrenceId := none
  writes : List (String × Value) := []
  inner : Option OccurrenceId := none
  handled : Option InstanceFailure := none
  trigger : StartTrigger := .none

/-- One entry of a closure's queued work (`State.queuedTokens`, `State.batchTokens`), which `Kernel.Step` owns matching on: a
token on a sequence flow inside a scope occurrence, or a deferred begin, the request of a `begin` signal queued as a
token, which `Kernel.Step` dispatches as that signal, with its journal cause, when the closure reaches it. -/
inductive Token where
  | flow (flow : FlowId) (scope : ScopeOccurrenceId)
  | begin (request : BeginRequest)

/-- A flow token is a position of its flow in its scope occurrence; a deferred begin is none. -/
def Token.flowReach : Token → List (ScopeOccurrenceId × ReachKey)
  | .flow sequenceFlow scope => [(scope, .flow sequenceFlow)]
  | .begin _ => []

/-- The scope occurrence an entry keeps busy: a flow token's own, a deferred begin's the one its request begins in. -/
def Token.busyScope : Token → ScopeOccurrenceId
  | .flow _ scope => scope
  | .begin request => request.scope

/-- The flow a token arrives on; a deferred begin arrives on none. -/
def Token.arrivalFlow? : Token → Option FlowId
  | .flow sequenceFlow _ => some sequenceFlow
  | .begin _ => none

end Kernel
