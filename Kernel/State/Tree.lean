module

public import Kernel.State
public import Kernel.State.Range

/-! # The scope tree

What lies inside a scope occurrence, read from the structural keys (KD1): a key lies below another when that one is a
proper tail of it. `State.inside` is the set the membership readers ask; `State.subtree` the same scope occurrences in
the order a clearing journals them, by their order positions (DC25). Both read the scope occurrences below as one key
range (`nestedKeys`, DC21), never by a pass over the map. What stands within a scope occurrence, its occurrences, open
items and nested scope entries, is read the same way, as the key range anchored at it (`occurrencesWithin`,
`itemsWithin`, `scopesBelow`), and so is what a clearing removes (`clearedOccurrences`, `clearedItems`). Part of the State
layer, above `Kernel.State.Range`; `Kernel.State.Removal` re-exports it to `Kernel.Hooks`.
-/

public section

namespace Kernel

namespace State

/-- Whether the key `inner` lies strictly below the key `outer`: `outer` is a proper tail of it. Only the tail of
`inner` as long as `outer` can be `outer`, so one pass compares that tail alone; this runs once per key of every range
walk below a scope occurrence (`nestedKeys`). -/
def below (outer inner : List ScopeSegment) : Bool :=
  outer.length < inner.length && inner.drop (inner.length - outer.length) == outer

/-- The keys of the standing scope occurrences strictly below `scope`, in key order: one key range anchored at
`scope`, since keys order outermost first (KD1). -/
def nestedKeys (state : State) (scope : ScopeOccurrenceId) : List ScopeOccurrenceId :=
  rangeKeys state.scopeMap scope fun key => below scope.segments key.segments

/-- The scope occurrences inside `scope`, transitively, including `scope`, in no order a reader may rely on: the
readers that only ask whether a scope occurrence lies inside read this. -/
def inside (state : State) (scope : ScopeOccurrenceId) : List ScopeOccurrenceId :=
  scope :: state.nestedKeys scope

/-- Whether `key` is one of `inside scope`'s: `scope` itself or a standing scope occurrence strictly below it, one
lookup, so a reader that asks it of each entry of a list makes no pass over the subtree per entry (DC21). -/
def insideHas (state : State) (scope key : ScopeOccurrenceId) : Bool :=
  key == scope || (below scope.segments key.segments && state.scopeMap.contains key)

/-- The order positions of the scope occurrences on `inner`'s key below the key `outer`, outermost first. A key no
standing scope occurrence holds ranks as the root does; in a well-formed state every key between two standing ones
stands. -/
def ranks (state : State) (outer : List ScopeSegment) : List ScopeSegment → List Issue
  | [] => []
  | segment :: rest =>
    if segment :: rest == outer then []
    else ranks state outer rest ++ [((state.scopeOf? (.ofSegments (segment :: rest))).map (·.position)).getD 0]

/-- Whether the ranks `a` come no later than the ranks `b` of the same length under the position order `le`: position
by position, the first that differs deciding. -/
def ranksNotAfter (le : Issue → Issue → Bool) : List Issue → List Issue → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => le a b && (!le b a || ranksNotAfter le as bs)

/-- The scope occurrences inside `scope`, transitively, including `scope`, the deepest last: breadth first, each level
in the order of its parents and then of its own order positions under `le` (`ranks`), shorter first. The journal of a
clearing reads this order (`clearInside`). -/
def subtree (state : State) (le : Issue → Issue → Bool) (scope : ScopeOccurrenceId) : List ScopeOccurrenceId :=
  let inside := (state.nestedKeys scope).map fun key => (state.ranks scope.segments key.segments, key)
  scope :: (inside.mergeSort fun a b =>
    a.1.length < b.1.length || (a.1.length == b.1.length && ranksNotAfter le a.1 b.1)).map (·.2)

/-- Whether the key `key` lies within `scope`: `scope` itself or strictly below it. -/
def atOrBelow (scope key : ScopeOccurrenceId) : Bool := key == scope || below scope.segments key.segments

/-- The occurrences keyed in `scope`, in key order: one key range (DC21). -/
def occurrencesAt (state : State) (scope : ScopeOccurrenceId) : List Occurrence :=
  rangeValues state.occurrenceMap (OccurrenceId.anchor scope) (·.scope == scope)

/-- The occurrences keyed within `scope`, its own and those below it, in key order: one key range (DC21). -/
def occurrencesWithin (state : State) (scope : ScopeOccurrenceId) : List Occurrence :=
  rangeValues state.occurrenceMap (OccurrenceId.anchor scope) (atOrBelow scope ·.scope)

/-- The open items of the occurrence `id`, in key order: one key range, since an item's key leads with its occurrence's
(DC21). -/
def ownItems (state : State) (id : OccurrenceId) : List OpenItem :=
  rangeValues state.openItems ⟨id, .wait, default⟩ (·.occurrence == id)

/-- The arrivals parked within `scope`, its own and those below it, in key order: one key range, since a parked key is
its occurrence's (DC21). -/
def parkedWithin (state : State) (scope : ScopeOccurrenceId) : List Parked :=
  (rangeKeys state.slots.parkedMap (OccurrenceId.anchor scope) (atOrBelow scope ·.scope)).filterMap fun occurrence =>
    (state.slots.parkedMap[occurrence]?).map fun flow => { occurrence, flow }

/-- The occurrences held within `scope`, its own and those below it, in key order: one key range, since a held key is
its occurrence's (DC21). An entry's scope occurrence is the one its key leads with only while `RenameCovered.held` holds
(`Laws.State.RangeKeyed.held`). -/
def heldWithin (state : State) (scope : ScopeOccurrenceId) : List Held :=
  (rangeKeys state.slots.heldMap (OccurrenceId.anchor scope) (atOrBelow scope ·.scope)).filterMap fun occurrence =>
    (state.slots.heldMap[occurrence]?).map fun held => { occurrence, scope := held.scope }

/-- The arrival parked on `flow` at the join `element` in `scope` whose place comes first (`Kernel.State.ParkedOrder`):
of least order position under `orderInvariant`, whose positions are the places' at rank 0; checked against the parked
map, so an index that missed a removal finds none rather than a stale arrival. -/
def leastParked (state : State) (scope : ScopeOccurrenceId) (element : ElementId) (flow : FlowId) : Option Parked :=
  ((state.slots.parkedIndex.first? scope element flow).filter (·.live state.slots.parkedMap)).map
    fun place => { occurrence := place.occurrence, flow := place.flow }

/-- The arrival the place `place` of the parking order index names, when the parked map still holds it. -/
def placeArrival? (state : State) (place : ParkedPlace) : Option Parked :=
  if place.live state.slots.parkedMap then some { occurrence := place.occurrence, flow := place.flow } else none

/-- `leastParked` when its arrival's issue is committed: a committed position comes before every fresh one under either
schedule (`Issue.notAfter`). -/
def committedParked (state : State) (scope : ScopeOccurrenceId) (element : ElementId) (flow : FlowId) : Option Parked :=
  ((state.slots.parkedIndex.first? scope element flow).filter fun place =>
    place.tie.tag == 1 && place.live state.slots.parkedMap).map
    fun place => { occurrence := place.occurrence, flow := place.flow }

/-- The least fresh arrival on `flow` at `element` in `scope` under `le` (`declarationDepthFirst`): the least place of
the settle record `runs`, which places the arrivals parked before the running unit by their issuing unit's run position
(`Step.runsOf`), whose arrival is still parked, against each arrival the issuer reported parking there
(`FeatureSlots.parkedBy`). -/
def freshParked (state : State) (runs : ParkedIndex) (le : Issue → Issue → Bool) (scope : ScopeOccurrenceId)
    (element : ElementId) (flow : FlowId) : Option Parked :=
  ((state.slots.parkedBy.getD state.issuing []).filter fun waiting => waiting.flow == flow &&
    waiting.occurrence.scope == scope && state.slots.parkedMap[waiting.occurrence]? == some flow).foldl (Parked.pickStep le)
    ((runs.firstLive state.slots.parkedMap scope element flow runs.size (.bucketEdge 0 scope element flow)).map
      fun place => { occurrence := place.occurrence, flow := place.flow })

/-- The open items keyed within `scope`, in key order: one key range, since an item key leads with its occurrence's
(`Ord ItemKey`). -/
def itemsWithin (state : State) (scope : ScopeOccurrenceId) : List OpenItem :=
  rangeValues state.openItems ⟨OccurrenceId.anchor scope, .wait, default⟩ (atOrBelow scope ·.occurrence.scope)

/-- The open items inside `scope`, in key order: the key range within it (`itemsWithin`), each asked whether it lies
inside by one lookup (`insideHas`). -/
def itemsInside (state : State) (scope : ScopeOccurrenceId) : List OpenItem :=
  (state.itemsWithin scope).filter fun item => state.insideHas scope item.scope

/-- The scope occurrences strictly below `scope`, in key order: one key range (`State.nestedKeys`' walk). -/
def scopesBelow (state : State) (scope : ScopeOccurrenceId) : List ScopeOccurrence :=
  rangeValues state.scopeMap scope fun key => below scope.segments key.segments

/-- The occurrences a clearing of `scope` removes, all but those `keep` names, deepest scope occurrence first, each
level by the order positions of its scope occurrences under `le` (`subtree`), then by the order positions of its
occurrences under `le`, which follow their issue
([publication](../../docs/kernel/semantics/PUBLICATION-AND-OBSERVATION-SEMANTICS-SPEC.md)), never their key order;
each level is the key range of its scope occurrence (`occurrencesAt`). -/
def clearedOccurrences (state : State) (le : Issue → Issue → Bool) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    List Occurrence :=
  (state.subtree le scope).reverse.flatMap fun current =>
    ((state.occurrencesAt current).filter fun occurrence => occurrence.scope == current && !keep.contains occurrence.id).mergeSort
      fun a b => le a.position b.position

/-- The open items a clearing of `scope` closes, all but those of the occurrences `keep` names, in key order: the key
range within `scope` (`itemsWithin`), each asked whether it lies inside by one lookup (`insideHas`), never against the
subtree's list. -/
def clearedItems (state : State) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) : List OpenItem :=
  (state.itemsWithin scope).filter fun item => state.insideHas scope item.scope && !keep.contains item.id.occurrence

/-- Whether `current` climbs to `owner` by parent links within `fuel` steps, no called instance's root on the way
(`inSubtree`'s walk). -/
def climbsTo (state : State) (owner : ScopeOccurrenceId) : Nat → ScopeOccurrenceId → Bool
  | 0, _ => false
  | fuel + 1, current =>
    if current == owner then true
    else if state.calledRoot current then false
    else match (state.scopeOf? current).bind (·.parent) with
      | some parent => climbsTo state owner fuel parent
      | none => false

/-- Whether `scope` lies in `owner`'s subtree, no called instance's root between them: CIB offers a write to the
subscriptions under the scope that owns the variable (`VariableListenerInvocationListener.java:75-80`), whatever
shadows it there, and a called instance has its own variables; a held occurrence's release reads the same rule
(`Kernel.Step.Release`). -/
def inSubtree (state : State) (owner scope : ScopeOccurrenceId) : Bool :=
  climbsTo state owner (state.scopeMap.size + 1) scope

end State

end Kernel
