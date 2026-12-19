module

public import Kernel.State.Fired
public import Kernel.State.Items
public import Kernel.State.Occurrence
public import Kernel.State.Raise
public import Kernel.State.Reach

/-! # Kernel runtime state: the token stack's entries

The entries of a closure's queued work (`State.queuedTokens`, `State.batchTokens`): a token on a sequence flow, a
deferred begin and the request it carries, or a deferred action, with the scope occurrence each keeps busy, the reach
position it holds and the flow it arrives on.
-/

public section

namespace Kernel

/-- What `Step.begin` starts: `reserved` names a subscription's reservation to begin instead of a fresh occurrence;
for an Event Sub-Process, `writes` are the values the start writes outward from the new occurrence (mapped Data Outputs,
then delivered variables; `Step.writeStart`), `inner` the reservation of its start Event and `handled` the Error that
began it, and `locals` the values a Message delivery sets on the triggered scope (CIB-EXT-0025,
`DeliveryInput.triggeredScopeVariables`), which the begin installs as the new occurrence's own (`Step.installLocals`);
only `Feature.Subscriptions.fireEventStart` sets them. A root start's trigger carries no
begin: its values land before the start Event begins (`Step.beginRoot`). -/
structure BeginRequest where
  element : ElementId
  scope : ScopeOccurrenceId
  continuation : Continuation := .flow
  incoming : Option FlowId := none
  reserved : Option OccurrenceId := none
  writes : List (String × Value) := []
  inner : Option OccurrenceId := none
  handled : Option InstanceFailure := none
  locals : List (String × Value) := []

/-- What a deferred cancel removes: one occurrence, or every one of an element, named when the cancel runs. -/
inductive CancelTarget where
  | occurrence (occurrence : OccurrenceId)
  | element (element : ElementId)

/-- Guarded type: `Kernel.Step` owns matching on it. Work a deferred token does when the closure reaches it: fire the
open item `item`, after re-reading its condition where `recheck` asks; cancel; or place a begin at `site` with its
variables (`ModifyInstruction.start`), below the occurrence `ancestor` where one is named, whose scope occurrence is
found only then, since the work before it may enter or remove one. -/
inductive DeferredAction where
  | fire (item : ItemKey) (fired : Fired) (recheck : Bool)
  | cancel (target : CancelTarget)
  | place (site : PlacementSite) (ancestor : Option OccurrenceName) (variables locals : List (String × Value))

/-- The occurrence a flow token's source left by it, by its activation and role (`Feature.Flow.leaveSource`): an
element occurrence or a Multi-Instance body, whose `take` listeners name it (R-18), since that occurrence is gone by the
time the token arrives. -/
structure FlowSource where
  activation : Issue
  role : ActivationRole

/-- One entry of a closure's queued work (`State.queuedTokens`, `State.batchTokens`), which `Kernel.Step` owns matching on: a
token on a sequence flow inside a scope occurrence, with the occurrence that left by it (`source`,
`Feature.Flow.leaveSource`), `none` where an asynchronous continuation's anchor left by it, a deferred begin, the request
of a `begin` signal queued as a token, which `Kernel.Step` dispatches as that signal, with its journal cause, when the
closure reaches it, or a deferred action, which no flow brings. -/
inductive Token where
  | flow (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource)
  | begin (request : BeginRequest)
  | deferred (scope : ScopeOccurrenceId) (action : DeferredAction)

/-- A flow token is a position of its flow in its scope occurrence; a deferred begin or action is none. -/
def Token.flowReach : Token → List (ScopeOccurrenceId × ReachKey)
  | .flow sequenceFlow scope _ => [(scope, .flow sequenceFlow)]
  | .begin _ => []
  | .deferred _ _ => []

/-- The scope occurrence an entry keeps busy: a flow token's or a deferred action's own, a deferred begin's the one its
request begins in. -/
def Token.busyScope : Token → ScopeOccurrenceId
  | .flow _ scope _ => scope
  | .begin request => request.scope
  | .deferred scope _ => scope

/-- The flow a token arrives on; a deferred begin or action arrives on none. -/
def Token.arrivalFlow? : Token → Option FlowId
  | .flow sequenceFlow _ _ => some sequenceFlow
  | .begin _ => none
  | .deferred _ _ => none

end Kernel
