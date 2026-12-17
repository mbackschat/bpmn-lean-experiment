module

public import Kernel.Hooks

/-! # Step: the parked joins a quiescent closure offers again

Which parked joins `Kernel.Step.settle` fires once no signal, token or idle scope occurrence is left (`readyJoins`), its
round: the order it offers the join slots in, the arrival it offers each, and the unit key each offer runs as.
Under `BranchSchedule.orderInvariant` every join fires here as its slot's own unit, and the joins ready at one rest fire
in one round (DC16), so each choice reads the join slot and order positions, never the parking order; under
`declarationDepthFirst` a Parallel join fires in place, a round is one join, and the offers keep parking order, read as
order positions (DC14).
-/

public section

namespace Kernel.Step

/-- How many times the closure already offered the parked occurrence `occurrence` (`UnitKey.offerUnit?`): the offer
units among its transitions, a count, which reads no order, read off the offer index under its round-0 unit
(`Laws.Step.offerRound_eq`). -/
def offerRound (state : State) (occurrence : OccurrenceId) : Nat :=
  ((UnitKey.offerUnit? occurrence 0).bind (state.offerRounds[·]?)).getD 0

/-- The arrival a join slot is offered among `slot`, the arrivals parked on one join in one scope occurrence: the one of
greatest order position, so the offer, and the unit it runs as, are the slot's whatever order the closure parked them in
(DC16); under `declarationDepthFirst`, whose order positions are the run order, the latest parked (DC14). -/
def slotOffer (ctx : Ctx) (slot : List Parked) : Option Parked :=
  Parked.leastBy (fun a b => ctx.positionLe b a) slot

/-- The offer of the join slot of the parked arrival `waiting`, whose arrivals `slot` holds: its join
is offered the arrival `slotOffer` picks among the arrivals of `slot` parked on that join in that scope occurrence, under
the offer's unit, and fires when the offer queues a signal (`some`), `none` when it does not; a parked flow leading to
no gateway is an invariant failure. -/
def offerParked (hooks : Hooks) (ctx : Ctx) (state : State) (waiting : Parked) (slot : List Parked) :
    Except Failure (Option (ElementId × ScopeOccurrenceId × OccurrenceId × State)) :=
  match (ctx.program.target? waiting.flow).bind ctx.program.element? with
  | none => .error (.semanticFailure .invariant "parked-without-gateway")
  | some element =>
    match element.gateway?, (slotOffer ctx (slot.filter fun other => other.occurrence.scope == waiting.occurrence.scope &&
        ctx.program.target? other.flow == ctx.program.target? waiting.flow)).bind (state.occurrence? ·.occurrence) with
    | some (header, payload), some occurrence => do
      -- the offer's issues are its unit's, so its key is the one `settle` runs it under (DC12)
      let some unit := UnitKey.offerUnit? occurrence.id (offerRound state occurrence.id)
        | .error (.semanticFailure .invariant "offer-unit-unkeyed")
      let (offered, _) ← hooks.arriveGateway ctx header payload occurrence { state with issuing := unit, issueNext := 0 }
      .ok (if offered.batchSignals.isEmpty then none else some (header.id, waiting.occurrence.scope, occurrence.id, offered))
    | _, _ => .error (.semanticFailure .invariant "parked-without-gateway")

/-- The order position of the parked arrival `waiting` (`Occurrence.position`), its key's issue for one whose occurrence
is gone. -/
def parkedPosition (state : State) (waiting : Parked) : Issue :=
  ((state.occurrence? waiting.occurrence).map (·.position)).getD waiting.occurrence.ordinal

/-- A bucket's candidates for its join slot's least and greatest arrival, `first` its first place in the parking order
index: under `orderInvariant` its last place, of greatest order position (the places rank 0); under
`declarationDepthFirst` its first and last committed places and the first and last of the settle record, which places
its fresh ones by the run order (DC13, `Step.runsOf`). -/
def bucketCandidates (ctx : Ctx) (state : State) (first : ParkedPlace) : List Parked :=
  let index := state.slots.parkedIndex
  let places := match ctx.program.options.branchSchedule with
    | .orderInvariant => (index.last? first.scope first.element first.flow).toList
    | .declarationDepthFirst => first :: (index.lastCommitted? first.scope first.element first.flow).toList ++
      (ctx.parkedRuns.first? first.scope first.element first.flow).toList ++
      (ctx.parkedRuns.last? first.scope first.element first.flow).toList
  places.filterMap state.placeArrival?

/-- The arrivals the join slot `slot` is offered among: its buckets' candidates (`bucketCandidates`), its buckets read
off the buckets of its scope occurrence (`ParkedIndex.scopeBuckets`), so a slot reads one key range. -/
def slotCandidates (ctx : Ctx) (state : State) (slot : SlotKey) : List Parked :=
  ((state.slots.parkedIndex.scopeBuckets slot.scope).filter (·.element == slot.element)).flatMap (bucketCandidates ctx state)

/-- The arrival the join slot `slot` is offered (`slotOffer`). -/
def slotPick (ctx : Ctx) (state : State) (slot : SlotKey) : Option Parked :=
  slotOffer ctx (slotCandidates ctx state slot)

/-- The order position of the join slot `slot` under `declarationDepthFirst`: its first arrival's (`parkedPosition`),
the least by its key's issue (`Parked.leastBy`, DC13). -/
def slotPosition (ctx : Ctx) (state : State) (slot : SlotKey) : Issue :=
  ((Parked.leastBy ctx.positionLe (slotCandidates ctx state slot)).map (parkedPosition state)).getD (.committed 0)

/-- The join slots of the scope occurrence `scope`, in key order: an arrival waits on its flow's target
(`Laws.State.ParkedTargets`), so a join slot is a run of the scope occurrence's buckets sharing a join. -/
def scopeSlots (state : State) (scope : ScopeOccurrenceId) : List SlotKey :=
  keepRuns ((state.slots.parkedIndex.scopeBuckets scope).map (·.slot))

/-- The join slots holding a parked arrival, in key order: the scope occurrences holding one, read one lookup per bucket
(`ParkedIndex.buckets`), and the join slots of each (`scopeSlots`). -/
def joinSlots (state : State) : List SlotKey :=
  (keepRuns (state.slots.parkedIndex.buckets.map (·.scope))).flatMap (scopeSlots state)

/-- The join slots `readyJoins` offers, once each (DC14) and in the order it offers them. Under `declarationDepthFirst`
parking order, read as the order positions of the slots' first arrivals (`slotPosition`), since each arrival parks in the
unit that issued its occurrence and the commit numbers positions in that order. Under `orderInvariant` by join slot, in
key order, since parking order is the order the closure ran the arrivals in, which the journal's order would follow
(DC16). -/
def offerKeys (ctx : Ctx) (state : State) : List SlotKey :=
  let slots := joinSlots state
  match ctx.program.options.branchSchedule with
  | .declarationDepthFirst =>
    ((slots.map fun slot => (slot, slotPosition ctx state slot)).mergeSort fun a b => ctx.positionLe a.2 b.2).map Prod.fst
  | .orderInvariant => slots

/-- The offer of the join slot `slot`: of the arrival it is offered (`slotPick`, `offerParked`), `none` when it holds none
or its join does not fire. -/
def offerSlot (hooks : Hooks) (ctx : Ctx) (state : State) (slot : SlotKey) :
    Except Failure (Option (ElementId × ScopeOccurrenceId × OccurrenceId × State)) :=
  match slotPick ctx state slot with
  | none => .ok none
  | some offer => offerParked hooks ctx state offer [offer]

/-- Whether a closure runs one continuation at a time, each to its next rest, in an order the schedule fixes: under
`declarationDepthFirst`, as CIB continues one execution after another, so no unit is left to choose (`Step.Schedule`)
and a round is one join, the first that is ready, drained before any other is offered. Under `orderInvariant` any enabled
unit may run next and a round is every join ready at the rest: BPMN 2.0.2 Tables 13.1 and 13.3 activate a gateway by the
state and order no two that are activated at once, and a join drained before its neighbour fires would decide what the
neighbour's conditions read and which arrivals it consumes (DC16). -/
def oneAtATime : BranchSchedule → Bool
  | .orderInvariant => false
  | .declarationDepthFirst => true

/-- The round among `slots`, each offered by `offer`: those that fire, in order, or the first of them alone when `alone`. -/
def roundOf {α β ε : Type} (alone : Bool) (offer : α → Except ε (Option β)) : List α → Except ε (List α)
  | [] => .ok []
  | slot :: rest => do
    match ← offer slot with
    | none => roundOf alone offer rest
    | some _ => if alone then .ok [slot] else return slot :: (← roundOf alone offer rest)

/-- The round of a rest: the join slots `settle` fires in `state`, in `offerKeys`' order (`oneAtATime`), each read ready on
`state` itself, so on no state another join of the round changed. Table 13.3 activates an Inclusive join by the state, not
by an arrival, and `settle` offers the parked joins only once no signal, token or idle scope occurrence is left, so
`Feature.Flow.positions` sees every position: a completion still queued is no position it can see, a fired join's
included. Each join slot is offered one parked occurrence (`slotOffer`). Under `declarationDepthFirst` a Parallel join is
ready only on an arrival, so offering it never fires it; under `orderInvariant` every join fires here
(`Feature.Flow.parksOnly`). -/
def readyJoins (hooks : Hooks) (ctx : Ctx) (state : State) : Except Failure (List SlotKey) :=
  roundOf (oneAtATime ctx.program.options.branchSchedule) (offerSlot hooks ctx state) (offerKeys ctx state)

end Kernel.Step
