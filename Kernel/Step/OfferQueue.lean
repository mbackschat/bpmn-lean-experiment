module

public import Kernel.Step.Order

/-! # Step: the join slots a quiescent closure offers again, read off a queue (DC21)

`Step.readyJoins` offers every join slot at every quiescent point, so a closure that keeps many slots parked pays for
each of them at each point. A refused offer reads, of the state, only its scope occurrence's reach entries, resumes and
parked arrivals' records and its slot's arrivals (`Laws.Step.OfferStable`), and every writer of the reach entries, the
resumes, the records and the arrivals reports the scope occurrence (`FeatureSlots.parkedBy`, `State.reporting`). So the
closure keeps, in its settle record beside the run log, the slots that may fire (`OfferQueue`): a slot refused at a
quiescent point stays out until a micro-step reports its scope occurrence. A compensation writer reports the scope
occurrences of the resumes it moves alone (`Compensations.putReach`, `removeReach`, `dropReach`), so a micro-step's
reports never grow with the resumes the state holds. A micro-step only leaves the scope occurrences pending, which the next read marks
(`OfferQueue.markPending`), and a closure starts from the commit's offer seed and its first unit's reports
(`Step.settleFrom`), as every other slot was refused at the last closure's end (`Laws.Step.Rested`). The queue orders
the slots as `offerKeys` does, so the round it reads is `readyJoins`'s (`Laws.Step.readyIndexed_eq`). Its places under
`declarationDepthFirst` carry run positions, so the queue lives beside the log, never in the State (DC4).
-/

public section

namespace Kernel.Step

/-- A join slot's place in the order `offerKeys` offers slots in: under `orderInvariant` the slot, in key order; under
`declarationDepthFirst` its order position (`slotPosition`) as `Issue.notAfter` orders it under the run log (a committed
ordinal, tag 1, before a fresh issue, tag 2, ranked by its unit's run position, then the unit, then its index), then the
slot. -/
structure OfferPlace where
  tag : Nat
  rank : Nat
  unit : UnitKey
  number : Nat
  slot : SlotKey
  deriving DecidableEq

/-- Tag, rank, unit, number, then the slot. -/
def offerOrder : OfferPlace → OfferPlace → Ordering :=
  compareLex (compareOn (·.tag)) (compareLex (compareOn (·.rank)) (compareLex (compareOn (·.unit))
    (compareLex (compareOn (·.number)) (compareOn (·.slot)))))

instance : Ord OfferPlace where
  compare := offerOrder

instance : Std.TransOrd OfferPlace :=
  inferInstanceAs <| Std.TransCmp (compareLex _ _)

/-- The place of the join slot `slot` under the run log `log`. -/
def offerPlace (ctx : Ctx) (log : RunLog) (state : State) (slot : SlotKey) : OfferPlace :=
  match ctx.program.options.branchSchedule with
  | .orderInvariant => ⟨0, 0, .ofRoot .seed, 0, slot⟩
  | .declarationDepthFirst =>
    match slotPosition ctx state slot with
    | .committed ordinal => ⟨1, 0, .ofRoot .seed, ordinal, slot⟩
    | .fresh unit index => ⟨2, (orderKey log unit 0).1, unit, index, slot⟩

/-- The join slots a closure may still have to offer: each at its place (`places`), and its live place by slot
(`dirty`), so marking a slot again leaves its old place behind, which a read skips; and the scope occurrences whose join
slots the next read marks first (`pending`), so a micro-step places no slot. -/
structure OfferQueue where
  places : TreeMap OfferPlace Unit compare := ∅
  dirty : TreeMap SlotKey OfferPlace compare := ∅
  pending : List ScopeOccurrenceId := []

/-- The queue with the join slot `slot` at its place. -/
def OfferQueue.mark (ctx : Ctx) (log : RunLog) (state : State) (queue : OfferQueue) (slot : SlotKey) : OfferQueue :=
  let place := offerPlace ctx log state slot
  { queue with places := queue.places.insert place (), dirty := queue.dirty.insert slot place }

/-- The queue with every join slot of the pending scope occurrences at its place in `state`, and none pending. A scope
occurrence the micro-steps reported more than once is marked at its first visit only (`seen`): within one read the state
is fixed, so marking its slots again would put each at the place it already holds. -/
def OfferQueue.markPending (ctx : Ctx) (log : RunLog) (state : State) (queue : OfferQueue) : OfferQueue :=
  { (queue.pending.foldl (fun (marked : OfferQueue × TreeMap ScopeOccurrenceId Unit compare) scope =>
      if marked.2.contains scope then marked
      else ((scopeSlots state scope).foldl (mark ctx log state) marked.1, marked.2.insert scope ())) (queue, ∅)).1 with
    pending := [] }

/-- The queue once the unit `unit` ran to `state`, with pending each scope occurrence it reported (`State.reporting`,
among them every one whose resumes a compensation writer moved, and `FeatureSlots.parkedBy`), unless `state` parks
nothing, so it has no join slot. -/
def OfferQueue.markReported (unit : UnitKey) (state : State) (queue : OfferQueue) : OfferQueue :=
  if state.slots.parkedMap.isEmpty then queue
  else { queue with pending := state.reporting ++ (state.slots.parkedBy.getD unit []).map (·.occurrence.scope) ++
    queue.pending }

/-- `readyJoins` over the queue's live places, the least first: a slot that is refused leaves the queue, and one of the
round leaves it with its scope occurrence pending, since its firing changes what its scope occurrence holds. Where a round
is one join (`oneAtATime`) the first that fires ends the read, and a failing offer ends every read. `fuel` bounds the walk
by the queue's size. -/
def OfferQueue.sweep (hooks : Hooks) (ctx : Ctx) (state : State) :
    Nat → OfferQueue → Except Failure (List SlotKey) × OfferQueue
  | 0, queue => (.ok [], queue)
  | fuel + 1, queue =>
    match queue.places.minKey? with
    | none => (.ok [], queue)
    | some place =>
      let rest := { queue with places := queue.places.erase place }
      if queue.dirty[place.slot]? != some place then OfferQueue.sweep hooks ctx state fuel rest
      else
        let rest := { rest with dirty := rest.dirty.erase place.slot }
        match offerSlot hooks ctx state place.slot with
        | .error failure => (.error failure, queue)
        | .ok none => OfferQueue.sweep hooks ctx state fuel rest
        | .ok (some _) =>
          let rest := { rest with pending := place.slot.scope :: rest.pending }
          if oneAtATime ctx.program.options.branchSchedule then (.ok [place.slot], rest)
          else
            let (round, left) := OfferQueue.sweep hooks ctx state fuel rest
            ((place.slot :: ·) <$> round, left)

/-- `readyJoins` read off the queue `queue` under the run log `log` (DC21), its pending scope occurrences' join slots
marked first, and the queue without the slots it found refused. -/
def readyIndexed (hooks : Hooks) (ctx : Ctx) (log : RunLog) (state : State) (queue : OfferQueue) :
    Except Failure (List SlotKey) × OfferQueue :=
  let queue := OfferQueue.markPending ctx log state queue
  OfferQueue.sweep hooks ctx state queue.places.size queue

end Kernel.Step
