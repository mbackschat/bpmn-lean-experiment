module

public import Kernel.Hooks

/-! # Subscriptions: Conditional Events

A Conditional catch, boundary, Event Sub-Process start or Event-Based Gateway arm is evaluated when it is armed and
whenever a write is offered to it ([specification](../../../docs/kernel/semantics/SUBSCRIPTIONS-SEMANTICS-SPEC.md#conditions));
it fires through a `Signal.fire`, so a firing that cancels another item first leaves that item's pending firing nothing
to fire. `Kernel.Feature.Subscriptions` arms and fires the items; this module owns when they fire, the first evaluations
a begin, a root start and a take's listeners run included (`Hooks.evaluateBegun`, `evaluateRoot`, `evaluateTaken`).
-/

public section

namespace Kernel.Feature.Subscriptions

/-- The occurrence whose own scope occurrence an open item's condition reads from: the host it is attached to, else its
own, a catch Event's. -/
def homeOwner (item : OpenItem) : OccurrenceId :=
  item.attachedTo.getD item.id.occurrence

/-- `ownScope` of an open item: its host's own scope or the catch's frame (R-16), else the item's scope. CIB evaluates a
catch's condition on the catch's own execution, once its input parameters are there
(`IntermediateConditionalEventBehavior.java:47`). -/
def homeScope (state : State) (item : OpenItem) : ScopeOccurrenceId :=
  state.ownScope (homeOwner item) item.scope

/-- What the condition of an open item reads from its `homeScope`: a boundary Event stands outside its host and reads none
of the host's items (`State.outsideContext`), any other item reads its home scope. -/
def homeContext (ctx : Ctx) (state : State) (item : OpenItem) : EvalContext :=
  match item.attachedTo.bind state.occurrence? with
  | some host => state.outsideContext ctx.program host.element (homeScope state item)
  | none => state.evalContext ctx.program (homeScope state item)

/-- A predicate's reading. An unknown variable or property makes it false where the read is reached, as CIB's
`UelExpressionCondition.tryEvaluate` swallows `PropertyNotFoundException` (`:57-67`); a non-Boolean result, `null`
included (`:51`), and any other failure roll the input back. -/
def predicateHolds (ctx : Ctx) (context : EvalContext) (condition : Expression) : Except Failure Bool :=
  match ctx.evaluate context condition with
  | .value result => do
    match ← result.asBool with
    | some value => .ok value
    | none => .error (.rolledBack "condition-not-boolean")
  | .failure code =>
    if code == "unknown-variable" || code == "juel.propertyNotFound" then .ok false else .error (.rolledBack code)
  | .unsupported code => .error (.unsupported code)
  | .request request => .error (.request request)

/-- Evaluate an open Conditional item: under `eachWrite` it fires whenever the predicate holds, under `edge` only when
it holds after an evaluation that did not, which the item records. The flag says whether the item fires; its firing is
enqueued once the evaluation's contests are resolved (`resolveContests`). -/
def evaluateItem (ctx : Ctx) (item : OpenItem) (trigger : ConditionTrigger) (state : State) :
    Except Failure (State × Bool) := do
  let some detail := item.kind.view.conditional | .ok (state, false)
  let value ← predicateHolds ctx (homeContext ctx state item) trigger.condition
  match ctx.program.options.conditionalRetrigger with
  | .eachWrite => .ok (state, value)
  | .edge =>
    let recorded := state.rekindItem item.id (.conditional { detail with lastValue := some value })
    .ok (recorded, value && detail.lastValue != some true)

/-- Enqueue the firing of each of `items`, in order, for the offered write `write` (`none` at arming). A firing goes
through `Signal.fire`, so one that an earlier firing withdrew finds nothing to fire. -/
def fireAll (write : Option WriteEvent) (items : List OpenItem) (state : State) : State :=
  items.foldl (fun state item => state.signal (.fire item.id (.condition write))) state

/-- What firing an item withdraws at once, the same removal its firing makes (`fireBoundary`, `fireCatch`,
`fireEventStart`). -/
inductive Withdrawal where
  /-- An interrupting boundary: whatever its host occurrence's cancellation removes, the host's other boundaries and
  everything inside the host. -/
  | host (occurrence : OccurrenceId)
  /-- An Event-Based Gateway arm: its gateway's arms. -/
  | arms (gateway : OccurrenceId)
  /-- An interrupting Event Sub-Process start: the boundaries of the Sub-Process owning its scope occurrence
  (`State.withdrawHost`) and everything inside that scope occurrence. -/
  | inside (scope : ScopeOccurrenceId)

/-- Apply a withdrawal to `state`. -/
def Withdrawal.withdrawFrom : Withdrawal → State → State
  | .host occurrence, state => state.withdrawOccurrence occurrence
  | .arms gateway, state => state.disarm gateway
  | .inside scope, state => (state.withdrawHost scope).withdrawInside scope

/-- Whether the withdrawal removes the occurrence `id` itself: an interrupting boundary of it. -/
def Withdrawal.removes (id : OccurrenceId) : Withdrawal → Bool
  | .host occurrence => occurrence == id
  | .arms _ | .inside _ => false

/-- Whether the withdrawal is an Event-Based Gateway arm's. -/
def Withdrawal.disarms : Withdrawal → Bool
  | .arms _ => true
  | .host _ | .inside _ => false

/-- The scope occurrences a withdrawal's interruption removes once its queued cancellation or begin runs: those the
host occurrence owns and everything inside them, or the scope occurrence an Event Sub-Process start interrupts and
everything inside it, its own tokens included; disarming removes none. -/
def Withdrawal.region (state : State) : Withdrawal → List ScopeOccurrenceId
  | .host occurrence => (state.ownedBy occurrence).flatMap fun scope => state.inside scope.id
  | .arms _ => []
  | .inside scope => state.inside scope

/-- What firing `item` withdraws, read off its site; `none` for an item whose firing withdraws nothing else: a
non-interrupting boundary or start, a catch Event's own wait, a job or an instance's job. -/
def withdrawal (ctx : Ctx) (item : OpenItem) : Option Withdrawal :=
  match item.site with
  | .boundary host =>
    match ctx.program.boundary? item.element with
    | some (_, boundary) => if boundary.interrupting then some (.host host) else none
    | none => none
  | .arm gateway => some (.arms gateway)
  | .start =>
    let interrupting := (ctx.program.element? item.element).bind (·.start?) |>.bind (·.1.parent)
      |>.bind ctx.program.element? |>.bind (·.scope?) |>.bind fun (_, payload) => (ctx.eventStart payload).map (·.2)
    if interrupting == some true then some (.inside item.scope) else none
  | .wait | .job | .staged | .timeout _ _ | .delivery _ => none

/-- The open items other than `item` that firing `item` would withdraw from `state`, by identity. -/
def withdrawnBy (ctx : Ctx) (state : State) (item : OpenItem) : List ItemKey :=
  match withdrawal ctx item with
  | none => []
  | some withdraw =>
    let kept := (withdraw.withdrawFrom state).openItems
    ((itemsInOrder ctx.positionLe state.openItems).filter fun open_ => open_.id != item.id && !kept.contains open_.id).map (·.id)

/-- The refusal of a contest the ranking leaves undecided: the Event-Based Gateway code when it holds an arm. -/
def contestCode (ctx : Ctx) (contest : List OpenItem) : String :=
  -- dynamic-only(capacity CIB-LIM-0053): the ranking an input carries can leave a contest undecided
  if contest.any fun item => (withdrawal ctx item).any (·.disarms) then "gateway-arms-simultaneous"
  -- dynamic-only(capacity CIB-LIM-0053): the ranking an input carries can leave a contest undecided
  else "conditions-simultaneous"

/-- The contest of an item: the items of `fired` connected to `members` by `linked`, in evaluation order. -/
def contestOf (linked : OpenItem → OpenItem → Bool) (fired : List OpenItem) : Nat → List OpenItem → List OpenItem
  | 0, members => members
  | fuel + 1, members =>
    let grown := fired.filter fun item => members.any fun member => member.id == item.id || linked member item
    if grown.length == members.length then members else contestOf linked fired fuel grown

/-- The firings of one contest (SUBSCRIPTIONS-SPEC "Conditions", CIB-LIM-0053): the members
whose interrupting firing an earlier write of the micro-step already enqueued (`pending`) first, then, entry by entry of
the input's ranking, every live member whose element the entry names, a firing withdrawing what it cancels. The
contest is decided when every member fired or was withdrawn; otherwise, or when two members one entry names withdraw
one another, no order the kernel may take separates them and the input is `unsupported`. -/
def walk (ctx : Ctx) (withdraws : OpenItem → OpenItem → Bool) (pending contest : List OpenItem) :
    Except Failure (List OpenItem) := do
  let fire (progress : List OpenItem × List OpenItem) (member : OpenItem) : List OpenItem × List OpenItem :=
    (progress.1.filter fun other => other.id != member.id && !withdraws member other, progress.2 ++ [member])
  let first := pending.foldl (fun progress member =>
    if progress.1.any (·.id == member.id) then fire progress member else progress) (contest, [])
  let (live, firings) ← ctx.conditionChoices.foldlM (fun progress choice => do
    let listed := progress.1.filter fun member => ctx.program.publicId member.element == choice.element
    -- dynamic-only(via contestCode): which Conditions hold at one evaluation is the run's data
    if listed.any fun member => listed.any (withdraws member ·) then throw (.unsupported (contestCode ctx contest))
    pure (listed.foldl fire progress)) first
  -- dynamic-only(via contestCode): which Conditions hold at one evaluation is the run's data
  if live.isEmpty then pure firings else throw (.unsupported (contestCode ctx contest))

/-- Whether firing `later` interrupts the scope occurrence in which `item`'s own work would continue. -/
def interruptsAround (ctx : Ctx) (state : State) (later item : OpenItem) : Bool :=
  (withdrawal ctx later).any fun withdraw => (withdraw.region state).contains item.scope

/-- Whether a firing of `sequence` interrupts the scope occurrence in which another, earlier in it, continues: its
handler begins there or its boundary's token leaves into it, and the kernel runs the interruption's removal before that
work reaches its first wait, where CIB runs each firing to its wait first (CIB-LIM-0055). -/
def overtakes (ctx : Ctx) (state : State) (sequence : List OpenItem) : Bool :=
  sequence.zipIdx.any fun (later, index) =>
    let region := ((withdrawal ctx later).map (·.region state)).getD []
    (sequence.take index).any fun earlier => earlier.id != later.id && region.contains earlier.scope

/-- The firings of one evaluation that fire, in order, and the journal's records of those a later one's interruption
overtakes, under `OvertakenFiring.dropped`: each occurred and is consumed, and its continuation is cancelled before it
begins. BPMN 2.0.2 allows it, since a token's movement has no timing constraint (§13.3.1, `BPMN-2.0.2.md:12302`) and the
Activity is terminated whenever its interrupting Event occurs (§10.5.6, `:8183`); it orders neither before the other, so
that the cancellation comes first is the kernel's schedule. The dropped item stays open until the interrupting firing
withdraws it. A Conditional's firing carries no data, so none is lost with it. An Event Sub-Process start and a boundary
of its Sub-Process are two EventDefinitions even where their conditions are equal, as the ranking that names the boundary
alone takes them: admission refuses the one form that shares a definition (`Subscription.definitionRefs`), whose inline
handler §10.5.6 (`:8211-8217`) performs before the boundary may fire. -/
def settleOvertaken (ctx : Ctx) (state : State) (firings : List OpenItem) : List OpenItem × List DroppedFact :=
  match ctx.program.options.overtakenFiring with
  | .refused => (firings, [])
  | .dropped => firings.foldr (fun item (fires, dropped) =>
      let overtaken : Option DroppedFact := do
        let later ← fires.find? (interruptsAround ctx state · item)
        pure { occurrence := state.keyOf (← state.occurrence? item.id.occurrence)
               interruptedBy := state.keyOf (← state.occurrence? later.id.occurrence) }
      match overtaken with
      | some fact => (fires, fact :: dropped)
      | none => (item :: fires, dropped)) ([], [])

/-- The firings of one evaluation (one arming, or one offered write) in order. Of `fired`, the items it found true in
evaluation order, two compete when firing one withdraws the other (`withdrawnBy`), and a contest is a connected set of
competing items: which fires and in which order is a choice neither BPMN, which states no order for simultaneous triggers
(§13.4.4 says only that the first one of an Event-Based Gateway's arms wins), nor CIB (CIB-LIM-0053) makes, so the
input's ranking decides it (`walk`) and the kernel takes none. An
uncontested item fires at its place in evaluation order, a contest at the place of its first member. `earlier` are
the firings earlier writes of the micro-step enqueued; an item one of their withdrawing firings (`pending`) withdraws,
a member of this evaluation's contests or not, takes part in none: that firing runs first and leaves it nothing to
fire. A firing that interrupts where an earlier one of the sequence continues overtakes it (`overtakes`): the earlier one
is dropped and journaled where the profile says so (`settleOvertaken`), and a sequence that still holds such a pair is
`unsupported`. -/
def resolveContests (ctx : Ctx) (state : State) (earlier fired : List OpenItem) :
    Except Failure (List OpenItem × List DroppedFact) := do
  let pending := earlier.filter fun item => (withdrawal ctx item).isSome
  let gone := pending.flatMap (withdrawnBy ctx state)
  let fired := fired.filter fun item => !gone.contains item.id
  let takes := fired.map fun item => (item.id, withdrawnBy ctx state item)
  let withdraws (member other : OpenItem) : Bool := ((takes.lookup member.id).getD []).contains other.id
  let (firings, _) ← fired.foldlM (fun (firings, handled) item => do
    if handled.contains item.id then pure (firings, handled)
    else
      match contestOf (fun a b => withdraws a b || withdraws b a) fired fired.length [item] with
      | [only] => pure (firings ++ [only], handled ++ [only.id])
      | contest => pure (firings ++ (← walk ctx withdraws pending contest), handled ++ contest.map (·.id)))
    (([] : List OpenItem), ([] : List ItemKey))
  if !overtakes ctx state (earlier ++ firings) then pure (firings, [])
  else
    let (fires, dropped) := settleOvertaken ctx state firings
    -- dynamic-only(mechanism CIB-LIM-0055): which Conditions hold at one evaluation is the run's data
    if overtakes ctx state (earlier ++ fires) then throw (.unsupported "interrupted-before-wait")
    else pure (fires, dropped)

/-- The Conditional trigger of the element `id`'s subscription, if it has one. -/
def conditionOf? (ctx : Ctx) (id : ElementId) : Option ConditionTrigger :=
  (subscription? ctx id).bind (·.trigger.condition?)

/-- The Conditional trigger of an open item's subscription, if it has one. -/
def itemCondition? (ctx : Ctx) (item : OpenItem) : Option ConditionTrigger :=
  conditionOf? ctx item.element

/-- Evaluate each Conditional item of `items` once, in order; answers those that fire. -/
def evaluateItems (ctx : Ctx) (items : List OpenItem) (state : State) : Except Failure (State × List OpenItem) :=
  items.foldlM (fun (state, fired) item =>
    match itemCondition? ctx item with
    | none => pure (state, fired)
    | some trigger => do
      let (state, fires) ← evaluateItem ctx item trigger state
      pure (state, if fires then fired ++ [item] else fired)) (state, [])

/-- `Hooks.competes`: whether some element or boundary whose public identity is `element` opens a Conditional item, a
catch, an Event-Based Gateway arm, a boundary or an Event Sub-Process start, interrupting or not. -/
def competes (ctx : Ctx) (element : ElementId) : Bool :=
  ctx.program.elements.any fun declared =>
    (declared.header.id :: ((declared.envelope?.map (·.boundaries.map (·.id))).getD [])).any fun id =>
      ctx.program.publicId id == element && (conditionOf? ctx id).isSome

/-- Whether a write passes a Conditional item's `camunda:variableName` and `camunda:variableEvents` filters. -/
def passes (trigger : ConditionTrigger) (write : WriteEvent) : Bool :=
  trigger.variableName.all (· == write.name) &&
    (trigger.variableEvents.isEmpty || trigger.variableEvents.contains write.kind.name)

/-- How deep an item's subscription sits: an Event Sub-Process start on its scope, any other item one level below. -/
def depth (state : State) (item : OpenItem) : Nat :=
  let rec go (fuel : Nat) (current : ScopeOccurrenceId) (levels : Nat) : Nat :=
    match fuel, (state.scopeOf? current).bind (·.parent) with
    | 0, _ | _, none => levels
    | fuel + 1, some parent => go fuel parent (levels + 1)
  go state.scopeMap.size item.scope (if item.passive then 0 else 1)

/-- Whether `write` set an item of the Scope `item` is attached to: a boundary Event stands outside its host and reads none
of the host's items (`homeContext`), so such a write is none it could read. Only the host's own frame holds its items,
not the frame of a Multi-Instance body. -/
def hostItem (ctx : Ctx) (state : State) (write : WriteEvent) (item : OpenItem) : Bool :=
  (item.attachedTo.bind state.occurrence?).any fun host =>
    !host.role.isBody && write.scope == homeScope state item && ctx.program.itemScope? write.name == some host.element

/-- The trigger of an open Conditional item a write is offered to: its filters pass the write, its home scope
(`homeScope`) lies in the subtree of the scope occurrence that owns the variable (`inSubtree`), and the variable is no
item of its host (`hostItem`). -/
def offer (ctx : Ctx) (state : State) (write : WriteEvent) (item : OpenItem) : Option (OpenItem × ConditionTrigger) :=
  (itemCondition? ctx item).bind fun trigger =>
    if passes trigger write && state.inSubtree write.scope (homeScope state item) && !hostItem ctx state write item then
      some (item, trigger)
    else none

/-- The keys of the open items of each element whose Conditional trigger passes `write`, keyed within the write's scope
occurrence: one key range of the element index (DC21) per such element. The fold visits one entry per element that holds an
open item, bounded by the program's elements, not by the items. -/
def conditionalWithin (ctx : Ctx) (state : State) (write : WriteEvent) : TreeMap ItemKey Unit compare :=
  state.elements.foldl (fun (keys : TreeMap ItemKey Unit compare) element items =>
    match conditionOf? ctx ⟨element⟩ with
    | some trigger =>
      if passes trigger write then
        (rangeKeys items ⟨OccurrenceId.anchor write.scope, .wait, default⟩ (State.atOrBelow write.scope ·.occurrence.scope)).foldl
          (fun (keys : TreeMap ItemKey Unit compare) key => keys.insert key ()) keys
      else keys
    | none => keys) ∅

/-- `conditionalWithin` with the keys of the items attached to the owner of the write's scope occurrence and of its own
items, whose home scope it may be (`homeScope`). -/
def candidateKeys (ctx : Ctx) (state : State) (write : WriteEvent) : TreeMap ItemKey Unit compare :=
  match (state.scopeOf? write.scope).bind (·.occurrence) with
  | some host =>
    (state.attachedItems host ++ state.ownItems host).foldl (fun (keys : TreeMap ItemKey Unit compare) (item : OpenItem) => keys.insert item.id ())
      (conditionalWithin ctx state write)
  | none => conditionalWithin ctx state write

/-- The open items a write is offered to (`offer`), in key order, read off the element and attachment indexes
(`candidateKeys`, DC21) without a pass over the open items: `Laws.Subscriptions.offered_eq`. A called instance's keys lie
within its Call's range, so its items of an element the caller's range reads are read too, and `offer` drops them. -/
def writeCandidates (ctx : Ctx) (state : State) (write : WriteEvent) : List (OpenItem × ConditionTrigger) :=
  (candidateKeys ctx state write).keys.filterMap fun key => (state.openItems[key]?).bind (offer ctx state write)

/-- Offer each write, in order, to the open Conditional items in the subtree of the scope that owns
the variable whose filters it passes, outermost first and then in opening order, CIB's top-down walk
(`ExecutionEntity.java:1731-1755`), and fire what each write's contests resolve to. All writes of a micro-step land
before they are offered, so a later write can find true again an item whose interrupting firing an earlier one
enqueued: that firing runs first and decides the later write's contest, as the explicit write order makes it do. Every
open item is offered but those `skip` names, and the items fired come back with the state. -/
def offerBeside (skip : OpenItem → Bool) (ctx : Ctx) (writes : List WriteEvent) (state : State) :
    Except Failure (State × List OpenItem) :=
  writes.foldlM (fun (state, earlier) write => do
    let offered := (writeCandidates ctx state write).filter fun offer => !skip offer.1
    let ordered := offered.mergeSort fun (left, _) (right, _) =>
      depth state left < depth state right || (depth state left == depth state right && ctx.positionLe left.position right.position)
    let (state, fired) ← ordered.foldlM (fun (state, fired) (item, trigger) => do
      let (state, fires) ← evaluateItem ctx item trigger state
      pure (state, if fires then fired ++ [item] else fired)) (state, [])
    let (firings, dropped) ← resolveContests ctx state earlier fired
    pure (fireAll (some write) firings (state.recordDropped dropped), earlier ++ firings))
    (state, ([] : List OpenItem))

/-- `Hooks.written`: `offerBeside` skipping no item. -/
def offerWrites (ctx : Ctx) (writes : List WriteEvent) (state : State) : Outcome := do
  let (state, _) ← offerBeside (fun _ => false) ctx writes state
  pure state

/-- The start Event of an Event Sub-Process. -/
def startEvent? (ctx : Ctx) (eventSubProcess : ElementId) : Option ElementId :=
  (ctx.program.children (some eventSubProcess)).findSome? fun child => child.start?.map (·.1.id)

/-- Whether firing `item` interrupts the begun occurrence `host`: an interrupting boundary of it, or a withdrawal whose
region holds its scope occurrence or the scope occurrence `opened` its entry entered (`PvmExecutionImpl.java:2108`: the
behaviour runs only while the execution is still on the same activity instance). -/
def interrupts (ctx : Ctx) (state : State) (host : Occurrence) (opened : Option ScopeOccurrenceId) (item : OpenItem) :
    Bool :=
  (withdrawal ctx item).any fun withdraw =>
    withdraw.removes host.id || (withdraw.region state).contains host.scope || opened.any (withdraw.region state).contains

/-- The items standing on the Event Sub-Process starts of the scope occurrence `scope`, in the starts' order. An
interrupting start that fired while the root's start stood as a job withdrew that job (`fireEventStart`), so at the job's
run each start still has its one item. -/
def standingStarts (ctx : Ctx) (state : State) (scope : ScopeOccurrenceId) : List OpenItem :=
  (state.childrenOf ctx.program scope).filterMap fun child => do
    let (header, payload) ← child.scope?
    let _ ← ctx.eventStart payload
    let start ← startEvent? ctx header.id
    (itemsIn state.elements state.openItems (·.byElement) start.value).find? fun item => item.scope == scope && item.passive

/-- Whether `item` is one the begin of `host` opens: hung on it, its own, or a start in the scope occurrence it entered. -/
def opensItem (host : Occurrence) (opened : Option ScopeOccurrenceId) (item : OpenItem) : Bool :=
  item.id.occurrence == host.id || item.attachedTo == some host.id || opened.any (item.scope == ·)

/-- The refusal of a called start whose first evaluation's `firings`, at the called root `scope` that no firing
`interrupted`, fire a non-interrupting Event Sub-Process start of that root that CIB fires once more for a write the kernel
does not offer, under `ConditionalRetrigger.eachWrite`. CIB starts a called instance with the Call's inputs
(`CallActivityBehavior.java:63`) as it starts a root instance, so their variable events, and the called process's
initiator's, are delayed and dispatched at its start Event's activity start (CIB-INT-0100); the kernel installs them into
the called root without a write event (`State.enterCalled`), and offering them needs writes that survive the Call's
micro-step (`Laws.Step.Drained.writes`). The writes are the called root's own variables, which at its first evaluation
are exactly those, each a `create`; the called process's initiator's name is read as an `update` too, as an input of that
name overwrites it, which the variables no longer show. Admission refuses a called process's initiator
(`start.initiator.called`) and every process listener (`listener.execution.process`), whose writes would be among them. -/
def calledStartWrites (ctx : Ctx) (state : State) (scope : ScopeOccurrenceId) (interrupted : Bool)
    (firings : List OpenItem) : Except Failure Unit :=
  let repeats :=
    let initiator := (state.calledProcessAt? ctx.program scope).bind (ctx.program.initiatorOf <| some ·)
    let writes := (state.ownVariables scope).flatMap fun (name, _) =>
      ({ scope, name, kind := .create } : WriteEvent) ::
        (if initiator == some name then [{ scope, name, kind := .update }] else [])
    state.calledRoot scope && firings.any fun item =>
      item.scope == scope && (withdrawal ctx item).isNone &&
        (itemCondition? ctx item).any fun trigger => writes.any (passes trigger)
  if ctx.program.options.conditionalRetrigger == .eachWrite && !interrupted && repeats then
    -- dynamic-only(mechanism CIB-LIM-0200): which Conditions hold at a called start and which inputs it gets are the run's
    .error (.unsupported "call-start-conditional-writes")
  else .ok ()

/-- `Hooks.evaluateBegun`: R-69's outer dispatch and stage 4b of the begin of `host`. The `writes` it has not offered
(a caught raise's carried writes, the entry's and the start listeners') are offered first to every open item but those
the begin opened (`offerBeside`, `opensItem`), which CIB skips as starting (`ExecutionEntity.java:1741-1756`); a firing of
that offer that interrupts `host` (`interrupts`) ends it there, as CIB runs no `ACTIVITY_EXECUTE`, and so no evaluation of
the scope's own subscriptions, for an execution the dispatch cancelled (`PvmExecutionImpl.java:2093-2111`). Otherwise the
first evaluation of the Conditionals the begin opened follows: its boundaries or arms when `boundaries` asks and the Event
Sub-Process starts of the scope occurrence `opened`, which read the writes instead, so no item is evaluated twice for one
write; the answer is whether a firing interrupts `host`. The host's items and those starts are enabled together (BPMN
2.0.2 §13.5.3, §13.5.4), so it is one evaluation, whose contests join (SUBSCRIPTIONS-SPEC "Conditions", CIB-LIM-0053). An
instance root's starts are not among them: its Call or its root start opens them, and the instance-start unit evaluates
them first (`evaluateRoot`); nor does a Multi-Instance body open any, whose instances' scopes open as they begin. The
items are read off the state (`State.attachedItems`, DC21) and ordered as they were opened. A completion's end
listeners' writes come here with nothing to open or evaluate (`Step.listenEnd`), so they reach every open item. -/
def evaluateBegun (ctx : Ctx) (host : Occurrence) (boundaries : Bool) (opened : Option ScopeOccurrenceId)
    (writes : List WriteEvent) (state : State) : Except Failure (State × Bool) := do
  let (state, wrote) ← offerBeside (opensItem host opened) ctx writes state
  if wrote.any (interrupts ctx state host opened) then return (state, true)
  let attached := if boundaries then inOpenOrder ctx.positionLe (state.attachedItems host.id) else []
  let (state, fired) ← evaluateItems ctx (attached ++ (opened.map (standingStarts ctx state)).getD []) state
  let (firings, dropped) ← resolveContests ctx state [] fired
  let state := fireAll none firings (state.recordDropped dropped)
  pure (state, (wrote ++ firings).any (interrupts ctx state host opened))

/-- `Hooks.evaluateRoot`: the first evaluation of the Event Sub-Process starts of the instance root `root`, the root's or
a called root's, in the instance-start unit (`Step.openInstance`), as `evaluateBegun` evaluates a begun occurrence's, but
before the start Event begins and with no write offered, as CIB's `dispatchEvent(null)` evaluates them, its filters
unread, before it starts the start activity (`PvmAtomicOperationProcessStart.java:67`, `:75`,
`ConditionalEventDefinition.java:112-114`). The start Event's begin offers the instance's delayed writes
(`Step.offerDelayed`, CIB-INT-0100). The answer is whether a firing withdraws a region that holds the root, so the start
Event does not begin. A called start whose firing CIB repeats for an input the kernel does not offer is `unsupported`
(`calledStartWrites`, CIB-LIM-0200). -/
def evaluateRoot (ctx : Ctx) (root : ScopeOccurrenceId) (state : State) : Except Failure (State × Bool) := do
  let (state, fired) ← evaluateItems ctx (standingStarts ctx state root) state
  let (firings, dropped) ← resolveContests ctx state [] fired
  let state := fireAll none firings (state.recordDropped dropped)
  let interrupted := firings.any fun item =>
    (withdrawal ctx item).any fun withdraw => (withdraw.region state).contains root
  calledStartWrites ctx state root interrupted firings
  pure (state, interrupted)

/-- `Hooks.evaluateTaken`: a take's listener writes offered to every open item (`offerBeside`), as CIB dispatches the
variable events of a take listener before the transition goes on; the answer is whether a firing removes the scope
occurrence `scope` the flow lies in, whose target then does not begin. -/
def evaluateTaken (ctx : Ctx) (scope : ScopeOccurrenceId) (writes : List WriteEvent) (state : State) :
    Except Failure (State × Bool) := do
  let (state, wrote) ← offerBeside (fun _ => false) ctx writes state
  pure (state, wrote.any fun item => (withdrawal ctx item).any fun withdraw => (withdraw.region state).contains scope)

/-! ## Root start triggers -/

end Kernel.Feature.Subscriptions
