module

public import Kernel.State.Tree
public import Kernel.State.Range

/-! # Removing occurrences

Disarming an occurrence's attached items, clearing a scope occurrence, leaving it, cancelling an occurrence, and
withdrawing the open items a cancellation will remove. Part of the State layer, above `Kernel.State`; `Kernel.Hooks` re-exports it to the features and `Kernel.Step`.
-/

public section

namespace Kernel

namespace State

/-- Erase the ordinal counters of the scope occurrence `parent`: one key range, since a slot's key leads with its
parent's (`Ord ScopeSlot`), anchored at the parent with the empty element. -/
def eraseCounters (counters : TreeMap ScopeSlot Nat compare) (parent : ScopeOccurrenceId) :
    TreeMap ScopeSlot Nat compare :=
  eraseRange counters ⟨parent, ⟨""⟩⟩ (·.parent == parent)

/-- The scope occurrences `ids` that stand, each with its variables, as a removal takes them (`Draft.frames`). -/
def framesOf (state : State) (ids : List ScopeOccurrenceId) : List RemovedFrame :=
  ids.filterMap fun id => (state.scopeOf? id).map fun entry => { entry, variables := state.variables.getD id ∅ }

/-- The removed frames (`Draft.frames`), each one `chain` holds a copy of, by its scope occurrence, replaced by that copy:
what a cancelled occurrence's listeners wrote into the frames its removal took (`Feature.Listeners.cancelledEnds`). -/
def rewriteFrames (state : State) (chain : List RemovedFrame) : State :=
  { state with draft := { state.draft with frames := state.draft.frames.map (fun frame =>
      (chain.find? (·.entry.id == frame.entry.id)).getD frame) } }

/-- The journal facts of removing the begun `occurrences`, cancelled, and those whose end listeners did not raise
(`marks`, `State.endRaised` before the removal), for their cancellation's listeners: each begun occurrence's
cancelled end, keyed by `state.keyOf`, appended to the draft's `ended` facts in list order, each of those not in
`marks` to its `cancelled` facts, and nothing else of `state` changed. -/
def recordCancelled (state : State) (marks : TreeMap OccurrenceId Unit compare) (occurrences : List Occurrence) :
    State :=
  let begun := occurrences.filter (·.begun)
  let ended := begun.map fun occurrence => (state.keyOf occurrence, Terminal.cancelled)
  { state with draft := { state.draft with
      ended := state.draft.ended ++ ended
      cancelled := state.draft.cancelled ++ begun.filter fun occurrence => !marks.contains occurrence.id } }

/-- The open items attached to the occurrence `host`, in key order, read off the attachment index (DC21) without a pass
over the open items: the filter of the open items by host wherever the index indexes them (`Laws.State.attachedItems_eq`). -/
def attachedItems (state : State) (host : OccurrenceId) : List OpenItem :=
  itemsIn state.attached state.openItems (·.attachedTo) host

/-- The jobs of `element` standing in the scope occurrence `scope`, in key order, read off the element index (DC21): those
that hang on no occurrence, as a boundary's or a delivery's job does. -/
def standingJobs (state : State) (element : ElementId) (scope : ScopeOccurrenceId) : List OpenItem :=
  (itemsIn state.elements state.openItems (·.byElement) element.value).filter fun item =>
    item.scope == scope && item.kind.view.job.isSome && item.attachedTo.isNone

/-- Remove the items waiting for the occurrence `id`: one key range, since an item key leads with its occurrence's
(`Ord ItemKey`), anchored at the occurrence alone, as the order inside it is oriented (`orientCmp`), and cut by key
(DC21). -/
def closeOwnItems (state : State) (id : OccurrenceId) : State :=
  let own := rangeValues state.openItems ⟨id, .wait, default⟩ (·.occurrence == id)
  { state with
      openItems := eraseRange state.openItems ⟨id, .wait, default⟩ (·.occurrence == id)
      attached := own.foldl (fun index item => itemsDrop index item.id item.attachedTo) state.attached
      elements := own.foldl (fun index item => itemsDrop index item.id item.byElement) state.elements
      busyCount := busyUnmark state.busyCount (own.flatMap OpenItem.busy)
      reachIn := reachUnmark state.reachIn (own.flatMap OpenItem.elementReach)
      reporting := state.reachReported ((own.flatMap OpenItem.elementReach).map (·.1))
      idled := idleReport state.idled state.issuing (own.flatMap OpenItem.busy) }

/-- Remove the items attached to the occurrence `host`, with the reservations they hold: the items are read off the
attachment index (`State.attachedItems`, DC21) and the reservations looked up by their keys, each cut by key, never by a
pass over the open items or the occurrences, which made a closure that leaves a wait at every pass take 49 s
(`closure-work-bound.test.ts` through `kernelRun --batch`, measured 2026-11-17). -/
def disarm (state : State) (host : OccurrenceId) : State :=
  let attached := state.attachedItems host
  let dropped := attached.filterMap fun item =>
    ((state.occurrenceMap[item.id.occurrence]?).filter (!·.begun)).map fun _ => item.id.occurrence
  { state with
      openItems := attached.foldl (fun cut item => cut.erase item.id) state.openItems
      attached := attached.foldl (fun index item => itemsDrop index item.id item.attachedTo) state.attached
      elements := attached.foldl (fun index item => itemsDrop index item.id item.byElement) state.elements
      occurrenceMap := dropped.foldl (·.erase ·) state.occurrenceMap
      refs := dropped.foldl state.refsErase state.refs
      itemOrdinals := dropped.foldl (·.erase ·) state.itemOrdinals
      busyCount := busyUnmark state.busyCount (attached.flatMap OpenItem.busy)
      reachIn := reachUnmark state.reachIn (attached.flatMap OpenItem.elementReach)
      reporting := state.reachReported ((attached.flatMap OpenItem.elementReach).map (·.1)) dropped
      idled := idleReport state.idled state.issuing (attached.flatMap OpenItem.busy) }

/-- Withdraw the boundaries of the Sub-Process whose scope occurrence `scope` an interrupting Event Sub-Process start
interrupts: the items attached to the occurrence owning `scope` are disarmed, since no new Event Handler of a parent that
an interrupting Event Sub-Process interrupted may start (BPMN 2.0.2 §13.5.4), and a boundary Event is an Event Handler
of its Activity (§10.5.6; CIB-INT-0044). The process root has no owner. A called instance's root names its Call occurrence as owner, whose
boundaries in the caller stay armed (CIB-INT-0044's boundary). A Multi-Instance instance's occurrence holds no attached
item, the body's boundaries being armed on the body, so they stay armed. -/
def withdrawHost (state : State) (scope : ScopeOccurrenceId) : State :=
  if state.calledRoot scope then state
  else match (state.scopeOf? scope).bind (·.occurrence) with
    | some host => state.disarm host
    | none => state

/-- The positions `clearInside` removes inside `scope`: the queued tokens under `taken` and the running batch's inside,
the open items `items` it closes, the nested scope occurrences, and the arrivals parked and the occurrences held inside;
the compensation runs' resumes go with the runs (`Compensations.dropScopes`), reported apart (`Compensations.dropReach`).
Whether a scope occurrence lies inside is one lookup (`State.insideHas`), and the parked arrivals and the held occurrences
are read as the key range within `scope` (`parkedWithin`, `heldWithin`), so no pass tests an entry against the subtree's
list (DC21). -/
def clearedReach (state : State) (scope : ScopeOccurrenceId) (items : List OpenItem) (taken : List UnitKey) :
    List (ScopeOccurrenceId × ReachKey) :=
  taken.flatMap (fun unit => (state.queuedTokens[unit]?).toList.flatMap Token.flowReach) ++
    (state.batchTokens.filter (state.insideHas scope ·.busyScope)).flatMap Token.flowReach ++ items.flatMap OpenItem.elementReach ++
    ((state.scopesBelow scope).filter fun entry => entry.id != scope && state.insideHas scope entry.id).flatMap
      ScopeOccurrence.elementReach ++
    ((state.parkedWithin scope).filter (state.insideHas scope ·.occurrence.scope)).flatMap Parked.reach ++
    ((state.heldWithin scope).filter (state.insideHas scope ·.scope)).flatMap Held.reach

/-- The instances the scope occurrences below `scope` call: what clearing it unmarks from the called-instance index
(`calledIn`), read off the one key range it cuts (`scopesBelow`, DC21), never by a membership test per entry. -/
def calledBelow (state : State) (scope : ScopeOccurrenceId) : List InstanceName :=
  (state.scopesBelow scope).filterMap (·.calledInstance)

/-- Remove every token, item, occurrence, slot entry, variable set and child scope occurrence inside `scope`, with the
ordinal counters of the removed scope occurrences and occurrences, keeping `scope` itself and the occurrences `keep`
names; its queued tokens are read off the token index (`tokensTake`), never by a pass over the queue, its nested
scope occurrences are cut as the one key range below `scope` (`eraseRange`, DC21) and dropped from under their
owners, and the occurrences and items it removes are read as key ranges (`clearedOccurrences`, `clearedItems`) and cut
by key, with their variable sets, ordinal counters and item counters, never by a pass over the map. Whether an entry
lies inside is one lookup (`State.insideHas`), never a test against the subtree's list, and the parked arrivals it
releases are the key range within `scope` (`parkedWithin`), reported under the issuer. Each begun occurrence is
journalled cancelled in the order `clearedOccurrences` lists them; `Hooks.cancelled` tells the owning features
afterwards. -/
def clearInside (state : State) (le : Issue → Issue → Bool) (scope : ScopeOccurrenceId) (keep : List OccurrenceId := []) :
    State :=
  let inside := state.subtree le scope
  let nested := inside.filter (· != scope)
  let removed := state.clearedOccurrences le scope keep
  let items := state.clearedItems scope keep
  let journalled := recordCancelled state state.endRaised removed
  let called := state.calledBelow scope
  let taken := tokensTake journalled.tokensIn inside
  let gone := taken.2.2 ++ (journalled.batchTokens.filter (state.insideHas scope ·.busyScope)).map (·.busyScope) ++
    items.flatMap OpenItem.busy ++
    ((state.occurrencesWithin scope).filter fun occurrence =>
      state.insideHas scope occurrence.scope && !keep.contains occurrence.id).flatMap Occurrence.busy ++
    ((state.scopesBelow scope).filter fun entry => entry.id != scope && state.insideHas scope entry.id).filterMap (·.parent) ++
    ((state.parkedWithin scope).map (·.occurrence.scope) ++ (state.heldWithin scope).map (·.scope)).filter (state.insideHas scope)
  { journalled with
      batchTokens := journalled.batchTokens.filter (!state.insideHas scope ·.busyScope)
      queuedTokens := taken.2.1.foldl (·.erase ·) journalled.queuedTokens
      tokensIn := taken.1
      openItems := items.foldl (fun cut item => cut.erase item.id) journalled.openItems
      attached := items.foldl (fun index item => itemsDrop index item.id item.attachedTo) journalled.attached
      elements := items.foldl (fun index item => itemsDrop index item.id item.byElement) journalled.elements
      itemOrdinals := removed.foldl (fun ordinals occurrence => ordinals.erase occurrence.id) journalled.itemOrdinals
      occurrenceMap := removed.foldl (fun occurrences occurrence => occurrences.erase occurrence.id) journalled.occurrenceMap
      refs := removed.foldl (fun refs occurrence => state.refsErase refs occurrence.id) journalled.refs
      scopeMap := eraseRange journalled.scopeMap scope fun key => below scope.segments key.segments
      owners := (state.scopesBelow scope).foldl (fun index entry => ownersDrop index entry.id entry.occurrence)
        journalled.owners
      scopeOrdinals := nested.foldl eraseCounters journalled.scopeOrdinals
      occurrenceOrdinals := nested.foldl eraseCounters journalled.occurrenceOrdinals
      variables := nested.foldl (·.erase ·) journalled.variables
      interrupted := nested.foldl (·.erase ·) journalled.interrupted
      slots := { journalled.slots.clear (fun body => (state.scopeOf? body).bind (·.occurrence)) inside nested with
        parkedBy := parkedReport journalled.slots.parkedBy journalled.issuing
          ((state.parkedWithin scope).filter (state.insideHas scope ·.occurrence.scope)) }
      busyCount := busyUnmark journalled.busyCount gone
      reachIn := reachUnmark journalled.reachIn (state.clearedReach scope items taken.2.1)
      reporting := journalled.reachReported ((state.clearedReach scope items taken.2.1).map (·.1) ++
        state.slots.compensation.dropReach inside) (removed.map (·.id))
      endRaised := journalled.endRaised.filter fun id _ => !removed.any (·.id == id)
      draft := { journalled.draft with frames := journalled.draft.frames ++ state.framesOf nested }
      calledIn := countUnmark journalled.calledIn called
      leftInstances := leftRecord journalled.leftInstances called
      idled := idleReport journalled.idled journalled.issuing gone }

/-- Leave `scope`: clear it and remove the occurrence, its variables and the compensation records it retains, so the
Activities completed in a Sub-Process left before its own completion are never compensated: compensation is for
completed Activities only ([BPMN 2.0.2 §13.5.5](../docs/reference/bpmn-2.0.2/README.md), "presumed abort"). A called
instance's root takes its instance entry with it, which every reader finds only through a standing root
(`State.instanceRoot`), so a completed call retains nothing (DC24, #169). -/
def leaveScope (state : State) (le : Issue → Issue → Bool) (scope : ScopeOccurrenceId) : State :=
  let cleared := state.clearInside le scope
  let left := cleared.calledAt scope
  { cleared with
      scopeMap := cleared.scopeMap.erase scope
      owners := ownersDrop cleared.owners scope ((cleared.scopeMap[scope]?).bind (·.occurrence))
      busyCount := busyUnmark cleared.busyCount ((cleared.scopeMap[scope]?).toList.filterMap (·.parent))
      reachIn := reachUnmark cleared.reachIn ((cleared.scopeMap[scope]?).toList.flatMap ScopeOccurrence.elementReach)
      reporting := cleared.reachReported
        (((cleared.scopeMap[scope]?).toList.flatMap ScopeOccurrence.elementReach).map (·.1))
      idled := idleReport cleared.idled cleared.issuing ((cleared.scopeMap[scope]?).toList.filterMap (·.parent))
      calledIn := countUnmark cleared.calledIn left
      leftInstances := leftRecord cleared.leftInstances left
      scopeOrdinals := eraseCounters cleared.scopeOrdinals scope
      occurrenceOrdinals := eraseCounters cleared.occurrenceOrdinals scope
      variables := cleared.variables.erase scope
      draft := { cleared.draft with frames := cleared.draft.frames ++ cleared.framesOf [scope] }
      interrupted := cleared.interrupted.erase scope
      slots := { cleared.slots with
        compensation := cleared.slots.compensation.dropRetainedIn [scope]
        instances := cleared.slots.instances.erase scope } }

/-- Whether an interrupting Event Sub-Process ended the work of the Sub-Process `occurrence` is (`State.interrupted`). A
called instance's root is never read for the Call that began it (`State.localScope?`). -/
def interruptedIn (state : State) (occurrence : OccurrenceId) : Bool :=
  (state.localScope? occurrence).any state.interrupted.contains

/-- Remove the occurrence record `id` and its item counter, each by key, what `removeOccurrence` removes first. Its
report is made whether or not an arrival is parked (`State.reachReported`), one cons, so it commutes up to order with the
reports of leaving a scope occurrence that may release the last parked arrival (`Laws.State.leaveScope_withoutRecord`). -/
def withoutRecord (state : State) (id : OccurrenceId) : State :=
  { state with
    occurrenceMap := state.occurrenceMap.erase id
    endRaised := state.endRaised.erase id
    refs := state.refsErase state.refs id
    reporting := id.scope :: state.reporting
    itemOrdinals := state.itemOrdinals.erase id
    busyCount := busyUnmark state.busyCount ((state.occurrenceMap[id]?).toList.flatMap Occurrence.busy)
    idled := idleReport state.idled state.issuing ((state.occurrenceMap[id]?).toList.flatMap Occurrence.busy) }

/-- Remove the occurrence record `id` and the scope occurrences it owns, if any, read off the owner index
(`State.ownedBy`), in the order of their positions under `le`. The record goes first, so that leaving a scope does not
cancel the occurrence that owns it. -/
def removeOccurrence (state : State) (le : Issue → Issue → Bool) (id : OccurrenceId) : State :=
  let removed := state.withoutRecord id
  ((removed.ownedBy id).mergeSort fun a b => le a.position b.position).foldl
    (fun state scope => state.leaveScope le scope.id) removed

/-- Close the open items inside `scope`, its own included, read as the key range within it (`itemsWithin`) and cut by
key; the occurrences they reserved go when the scope is cleared. -/
def withdrawInside (state : State) (scope : ScopeOccurrenceId) : State :=
  let items := state.itemsInside scope
  { state with
      openItems := items.foldl (fun cut item => cut.erase item.id) state.openItems
      attached := items.foldl (fun index item => itemsDrop index item.id item.attachedTo) state.attached
      elements := items.foldl (fun index item => itemsDrop index item.id item.byElement) state.elements
      busyCount := busyUnmark state.busyCount (items.flatMap OpenItem.busy)
      reachIn := reachUnmark state.reachIn (items.flatMap OpenItem.elementReach)
      reporting := state.reachReported ((items.flatMap OpenItem.elementReach).map (·.1))
      idled := idleReport state.idled state.issuing (items.flatMap OpenItem.busy) }

/-- Close the open items `cancelOccurrence` removes with the occurrence `id`: its own, those attached to it with
their reservations, and those inside the scope occurrences it owns (`State.ownedBy`). A firing that interrupts withdraws them at once,
while the cancellation itself is still queued, so that no firing queued before it finds them open. -/
def withdrawOccurrence (state : State) (id : OccurrenceId) : State :=
  let closed := (state.closeOwnItems id).disarm id
  (closed.ownedBy id).foldl (fun state scope => state.withdrawInside scope.id) closed

/-- The held occurrences inside `scope`, its own included: the key range within it (`heldWithin`), each asked whether it
lies inside by one lookup (`insideHas`), as `itemsInside` reads the items. -/
def heldInside (state : State) (scope : ScopeOccurrenceId) : List Held :=
  (state.heldWithin scope).filter fun held => state.insideHas scope held.scope

/-- Drop the held entries `gone`, each cut by key; their occurrences stay. -/
def dropHeld (state : State) (gone : List Held) : State :=
  { state with
      slots := { state.slots with heldMap := gone.foldl (fun cut held => cut.erase held.occurrence) state.slots.heldMap }
      busyCount := busyUnmark state.busyCount (gone.map (·.scope))
      reachIn := reachUnmark state.reachIn (gone.flatMap Held.reach)
      reporting := state.reachReported ((gone.flatMap Held.reach).map (·.1))
      idled := idleReport state.idled state.issuing (gone.map (·.scope)) }

/-- Drop the held entries inside `scope` (`dropHeld`); the occurrences stay until the scope is cleared. An interruption
withdraws them beside the items (`withdrawInside`), so that no release queued before its removal finds them held. -/
def withdrawHeld (state : State) (scope : ScopeOccurrenceId) : State :=
  state.dropHeld (state.heldInside scope)

/-- Drop the held entry of the occurrence `id`, if any (`dropHeld`), one lookup: its release activates it or holds it
again (`Kernel.Step.Release`). -/
def takeHeld (state : State) (id : OccurrenceId) : State :=
  state.dropHeld ((state.slots.heldMap[id]?).toList.map fun entry => { occurrence := id, scope := entry.scope })

/-- The held entries inside the scope occurrences the occurrence `id` owns, which its cancellation removes, dropped as
`withdrawOccurrence` closes their items. -/
def withdrawHeldOf (state : State) (id : OccurrenceId) : State :=
  (state.ownedBy id).foldl (fun state scope => state.withdrawHeld scope.id) state

/-- Cancel the occurrence `id` wherever it stands: its items and subscriptions go, the scope occurrence it owns is
left, and it is journalled cancelled. -/
def cancelOccurrence (state : State) (le : Issue → Issue → Bool) (id : OccurrenceId) : State :=
  match state.occurrence? id with
  | none => state
  | some occurrence => recordCancelled ((state.withdrawOccurrence id).removeOccurrence le id) state.endRaised [occurrence]

/-- Whether `scope` would be idle once the occurrence `id`, its items, what is attached to it and the scope occurrence
it owns were gone: nothing else remains there. -/
def idleWithout (state : State) (le : Issue → Issue → Bool) (scope : ScopeOccurrenceId) (id : OccurrenceId) : Bool :=
  (((state.closeOwnItems id).disarm id).removeOccurrence le id).idle scope

/-- An Error exit (R-22): the level `level`, owned by `owner`, is left with a compensation of its retained records. Its
owner is disarmed and its interior cleared, and the run is queued on a fresh trigger of the owner's Error exit counter,
resuming by re-raising the Error from the owner toward the catch its throw decided (`Resume.raise`), with no leave of
its own: the owner stands until the re-raise's catch removes it. -/
def failExit (state : State) (le : Issue → Issue → Bool) (level : ScopeOccurrenceId) (owner : Occurrence) (code : String)
    (message : Option String) (decided : DecidedCatch) : State :=
  let cleared := (state.disarm owner.id).clearInside le level
  let inst := cleared.instanceOf owner.scope
  let issued := cleared.activate inst owner.element .errorExit
  issued.1.signal (.compensate level none
    { processInstanceId := inst, element := owner.element, activation := issued.2, role := .errorExit } none
    (some (.raise code message decided)))

end State

end Kernel
