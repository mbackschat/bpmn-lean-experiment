module

public import Kernel.State.Issue
public import Kernel.State.Range

/-! # The parking order index (DC14, DC21)

A join consumes on each flow the arrival of least order position (`Feature.Flow.consumed`) and offers each join slot its
arrival of greatest one (`Step.slotOffer`). An arrival's place orders by its scope occurrence, its element (the join, by
`Laws.State.ParkedTargets`), its flow, then its issue as `Issue.notAfter` orders it: committed ordinals before fresh
issues, fresh ones by a rank, their unit breadth first, then their index. The State's index places every arrival at rank
0, which reads no run log (DC4), so under `orderInvariant` its bucket order is the order positions'. Under
`declarationDepthFirst` fresh positions order by the run log, so their places at the issuing unit's run position live in
a settle record beside the log (`Step.settleIndexed`), never in the State. A bucket (scope occurrence, element, flow) and
a join slot (scope occurrence, element) are each one key range; the bounds below every and above every place of a
bucket are tags 0 and 3, whatever the orientation of the occurrence key that breaks the last ties.
-/

public section

namespace Kernel

/-- An arrival's issue as its place ranks it: `tag` 1 for a committed ordinal (`number`), 2 for a fresh issue (`unit`,
`number` its index); 0 and 3 only for the bounds of a bucket. `rank` is 0 but in a settle record. -/
structure ParkedTie where
  tag : Nat
  rank : Nat
  unit : UnitKey
  number : Nat
  deriving DecidableEq

/-- `UnitKey.breadth` is transitive, so an order that ties by it is: the parked arrivals' here and the idle places'
(`Step.idleOrder`). -/
instance UnitKey.breadthTrans : Std.TransCmp UnitKey.breadth.val := by
  rw [UnitKey.breadth.property]
  exact inferInstanceAs <| Std.TransCmp (compareLex _ _)

/-- Tag, then rank, then unit breadth first, then number. -/
def ParkedTie.compareTies : ParkedTie → ParkedTie → Ordering :=
  compareLex (compareOn (·.tag)) (compareLex (compareOn (·.rank))
    (compareLex (fun a b : ParkedTie => UnitKey.breadth.val a.unit b.unit) (compareOn (·.number))))

instance : Std.TransCmp ParkedTie.compareTies :=
  have : Std.TransCmp fun a b : ParkedTie => UnitKey.breadth.val a.unit b.unit :=
    { eq_swap := fun {a b} => Std.OrientedCmp.eq_swap (cmp := UnitKey.breadth.val) (a := a.unit) (b := b.unit)
      isLE_trans := fun {a b c} => Std.TransCmp.isLE_trans (cmp := UnitKey.breadth.val) (a := a.unit) (b := b.unit)
        (c := c.unit) }
  inferInstanceAs <| Std.TransCmp (compareLex _ _)

/-- A parked arrival's place in the parking order (see the module doc). -/
structure ParkedPlace where
  scope : ScopeOccurrenceId
  element : ElementId
  flow : FlowId
  tie : ParkedTie
  occurrence : OccurrenceId
  deriving DecidableEq

/-- Scope occurrence, element, flow, tie, then the occurrence key. -/
def parkedOrder : ParkedPlace → ParkedPlace → Ordering :=
  compareLex (compareOn (·.scope)) (compareLex (compareOn (·.element.value)) (compareLex (compareOn (·.flow.value))
    (compareLex (fun a b : ParkedPlace => ParkedTie.compareTies a.tie b.tie) (compareOn (·.occurrence)))))

instance : Ord ParkedPlace where
  compare := parkedOrder

instance : Std.TransOrd ParkedPlace :=
  have : Std.TransCmp fun a b : ParkedPlace => ParkedTie.compareTies a.tie b.tie :=
    { eq_swap := fun {a b} => Std.OrientedCmp.eq_swap (cmp := ParkedTie.compareTies) (a := a.tie) (b := b.tie)
      isLE_trans := fun {a b c} => Std.TransCmp.isLE_trans (cmp := ParkedTie.compareTies) (a := a.tie) (b := b.tie) (c := c.tie) }
  inferInstanceAs <| Std.TransCmp (compareLex _ _)

/-- An issue's tie at `rank`: a committed ordinal ranks 0 everywhere. -/
def Issue.parkedTie (rank : Nat) : Issue → ParkedTie
  | .committed ordinal => ⟨1, 0, .ofRoot .seed, ordinal⟩
  | .fresh unit index => ⟨2, rank, unit, index⟩

/-- The place of the arrival `occurrence` parked on `flow`, at `rank`. -/
def ParkedPlace.ofArrival (rank : Nat) (occurrence : OccurrenceId) (flow : FlowId) : ParkedPlace :=
  ⟨occurrence.scope, occurrence.element, flow, occurrence.ordinal.parkedTie rank, occurrence⟩

/-- A set of places: the State's (rank 0) or a settle record's. -/
abbrev ParkedIndex := TreeMap ParkedPlace Unit compare

/-- A bound of the bucket (`scope`, `element`, `flow`): tag 0 lies below and tag 3 above every place in it. -/
def ParkedPlace.bucketEdge (tag : Nat) (scope : ScopeOccurrenceId) (element : ElementId) (flow : FlowId) : ParkedPlace :=
  ⟨scope, element, flow, ⟨tag, 0, .ofRoot .seed, 0⟩, OccurrenceId.anchor scope⟩

/-- Whether `place` lies in the bucket (`scope`, `element`, `flow`). -/
def ParkedPlace.inBucket (place : ParkedPlace) (scope : ScopeOccurrenceId) (element : ElementId) (flow : FlowId) : Bool :=
  place.scope == scope && place.element == element && place.flow == flow

/-- Whether the parked map `parked` holds the arrival `place` names in the bucket's scope occurrence. -/
def ParkedPlace.live (parked : TreeMap OccurrenceId FlowId compare) (place : ParkedPlace) : Bool :=
  parked[place.occurrence]? == some place.flow && place.occurrence.scope == place.scope

/-- The least place of a bucket: one successor lookup. -/
def ParkedIndex.first? (index : ParkedIndex) (scope : ScopeOccurrenceId) (element : ElementId) (flow : FlowId) :
    Option ParkedPlace :=
  (index.getKeyGT? (.bucketEdge 0 scope element flow)).filter (·.inBucket scope element flow)

/-- The greatest place of a bucket: one predecessor lookup. -/
def ParkedIndex.last? (index : ParkedIndex) (scope : ScopeOccurrenceId) (element : ElementId) (flow : FlowId) :
    Option ParkedPlace :=
  (index.getKeyLT? (.bucketEdge 3 scope element flow)).filter (·.inBucket scope element flow)

/-- The least place of a bucket above `cursor` whose arrival `parked` still holds, skipping the places of arrivals gone
(a settle record keeps them until the unit that took them off has run); `fuel` bounds the walk by the record's size. -/
def ParkedIndex.firstLive (index : ParkedIndex) (parked : TreeMap OccurrenceId FlowId compare) (scope : ScopeOccurrenceId)
    (element : ElementId) (flow : FlowId) : Nat → ParkedPlace → Option ParkedPlace
  | 0, _ => none
  | fuel + 1, cursor =>
    match index.getKeyGT? cursor with
    | none => none
    | some place =>
      if place.inBucket scope element flow then
        if place.live parked then some place else ParkedIndex.firstLive index parked scope element flow fuel place
      else none

/-- The lower bound of a bucket's fresh places: above its committed places, which rank 0, below its fresh ones. -/
def ParkedPlace.freshEdge (scope : ScopeOccurrenceId) (element : ElementId) (flow : FlowId) : ParkedPlace :=
  ⟨scope, element, flow, ⟨1, 1, .ofRoot .seed, 0⟩, OccurrenceId.anchor scope⟩

/-- A bucket's last committed place: one predecessor lookup. -/
def ParkedIndex.lastCommitted? (index : ParkedIndex) (scope : ScopeOccurrenceId) (element : ElementId) (flow : FlowId) :
    Option ParkedPlace :=
  (index.getKeyLT? (.freshEdge scope element flow)).filter (·.inBucket scope element flow)

/-- The first place of each bucket above `cursor`, a bucket bound, while `inside` holds, in key order: one successor
lookup per bucket; `fuel` bounds the walk by the index's size. -/
def ParkedIndex.bucketsAbove (index : ParkedIndex) (inside : ParkedPlace → Bool) : Nat → ParkedPlace → List ParkedPlace
  | 0, _ => []
  | fuel + 1, cursor =>
    match index.getKeyGT? cursor with
    | some place =>
      if inside place then
        place :: ParkedIndex.bucketsAbove index inside fuel (.bucketEdge 3 place.scope place.element place.flow)
      else []
    | none => []

/-- The first place of each bucket of `index`, in key order. -/
def ParkedIndex.buckets (index : ParkedIndex) : List ParkedPlace :=
  match index.minKey? with
  | none => []
  | some first =>
    first :: index.bucketsAbove (fun _ => true) index.size (.bucketEdge 3 first.scope first.element first.flow)

/-- The first place of each bucket of the scope occurrence `scope`, in key order: one key range. -/
def ParkedIndex.scopeBuckets (index : ParkedIndex) (scope : ScopeOccurrenceId) : List ParkedPlace :=
  index.bucketsAbove (·.scope == scope) index.size (.bucketEdge 0 scope ⟨""⟩ ⟨""⟩)

/-- A join slot: a scope occurrence and the join its arrivals wait on (`Laws.State.ParkedTargets`), ordered as the
parking order index orders their places. -/
structure SlotKey where
  scope : ScopeOccurrenceId
  element : ElementId
  deriving DecidableEq

/-- Scope occurrence, then element. -/
def slotOrder : SlotKey → SlotKey → Ordering :=
  compareLex (compareOn (·.scope)) (compareOn (·.element.value))

instance : Ord SlotKey where
  compare := slotOrder

instance : Std.TransOrd SlotKey :=
  inferInstanceAs <| Std.TransCmp (compareLex _ _)

instance : Std.LawfulEqOrd SlotKey where
  eq_of_compare {a b} h := by
    change compareLex (compareOn (·.scope)) (compareOn (·.element.value)) a b = .eq at h
    rw [compareLex_eq_eq] at h
    obtain ⟨scopes, elements⟩ := h
    have scopes : a.scope = b.scope := Std.LawfulEqOrd.eq_of_compare scopes
    have elements : a.element.value = b.element.value := Std.LawfulEqOrd.eq_of_compare elements
    rcases a with ⟨_, ⟨_⟩⟩; rcases b with ⟨_, ⟨_⟩⟩
    simp_all

/-- The join slot of a place. -/
def ParkedPlace.slot (place : ParkedPlace) : SlotKey :=
  ⟨place.scope, place.element⟩

/-- `items` with each run of equal items kept once: the scope occurrences or join slots of places in key order. -/
def keepRuns {α : Type} [BEq α] : List α → List α
  | a :: b :: rest => if a == b then keepRuns (b :: rest) else a :: keepRuns (b :: rest)
  | items => items

/-- The index without the places of the arrivals parked in `scope`: one key range. -/
def ParkedIndex.clearScope (index : ParkedIndex) (scope : ScopeOccurrenceId) : ParkedIndex :=
  eraseRange index (.bucketEdge 0 scope ⟨""⟩ ⟨""⟩) (·.scope == scope)

/-- The index built from a parked map, every arrival at rank 0: what the host's decode rebuilds. -/
def parkedIndexOf (parked : TreeMap OccurrenceId FlowId compare) : ParkedIndex :=
  parked.foldl (fun index occurrence flow => index.insert (.ofArrival 0 occurrence flow) ()) ∅

end Kernel
