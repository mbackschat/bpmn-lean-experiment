module

public import Kernel.Hooks

/-! # Step: the parked joins a quiescent closure offers again

Which parked join `Kernel.Step.settle` fires once no signal, token or idle scope occurrence is left (`reoffer?`): the
order it offers the parked arrivals' joins in, the arrival it offers each join slot, and the unit key the offer runs as.
Under `BranchSchedule.orderInvariant` every join fires here as its slot's own unit (DC16), so each choice reads the
join slot and order positions, never the parking order; under `declarationDepthFirst` a Parallel join fires in place
and the offers keep parking order, read as order positions (DC14).
-/

public section

namespace Kernel.Step

/-- How many times the closure already offered the parked occurrence `occurrence` (`UnitKey.offerUnit?`): the offer
units among its transitions, a count, which reads no order. -/
def offerRound (state : State) (occurrence : OccurrenceId) : Nat :=
  (state.transitions.filter fun unit _ => UnitKey.offers occurrence unit).size

/-- The arrival a join slot is offered among `slot`, the arrivals parked on one join in one scope occurrence: the one of
greatest order position, so the offer, and the unit it runs as, are the slot's whatever order the closure parked them in
(DC16); under `declarationDepthFirst`, whose order positions are the run order, the latest parked (DC14). -/
def slotOffer (ctx : Ctx) (slot : List Parked) : Option Parked :=
  Parked.leastBy (fun a b => ctx.positionLe b a) slot

/-- The offer of the join slot of the parked arrival `waiting`, whose arrivals `slot` holds (`reoffer?`), when no slot
offered before it fired: its join is offered the arrival `slotOffer` picks among the arrivals of `slot` parked on that
join in that scope occurrence, under the offer's unit, and fires when the offer queues a signal (`some`), `none` when it
does not; a parked flow leading to no gateway is an invariant failure. -/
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
      let offered ← hooks.arriveGateway ctx header payload occurrence { state with issuing := unit, issueNext := 0 }
      .ok (if offered.batchSignals.isEmpty then none else some (header.id, waiting.occurrence.scope, occurrence.id, offered))
    | _, _ => .error (.semanticFailure .invariant "parked-without-gateway")

/-- The order position of the parked arrival `waiting` (`Occurrence.position`), its key's issue for one whose occurrence
is gone. -/
def parkedPosition (state : State) (waiting : Parked) : Issue :=
  ((state.occurrence? waiting.occurrence).map (·.position)).getD waiting.occurrence.ordinal

/-- The join slots of `parked`: its arrivals grouped by scope occurrence, then by gateway, in that order, each group in
the order `parked` lists it. The gateway is read once per arrival. -/
def joinSlots (ctx : Ctx) (parked : List Parked) : List (List Parked) :=
  let keyed := parked.map fun waiting => (waiting, ((ctx.program.target? waiting.flow).map (·.value)).getD "")
  let slotCompare (a b : Parked × String) : Ordering := compareLex (compareOn (·.1.occurrence.scope)) (compareOn (·.2)) a b
  ((keyed.mergeSort (slotCompare · · != .gt)).splitBy (slotCompare · · == .eq)).map (·.map (·.1))

/-- The join slots `reoffer?` offers, each as its parked arrivals, once each (DC14) and in the order it offers them, of
`parked` listed in key order. Under `declarationDepthFirst` parking order, read as the order positions of their first
arrivals (`parkedPosition`), since each arrival parks in the unit that issued its occurrence and the commit numbers
positions in that order: a join arrival is an occurrence of the join's element in its scope occurrence, so a slot is one
run of keys sharing scope occurrence and element, its first the least by its key's issue (`Parked.leastBy`, DC13), and
one position is read per slot. Under `orderInvariant` by join slot (`joinSlots`), since parking order is the order the
closure ran the arrivals in and which ready join fires first decides what the next firing sees (DC16). -/
def offerSlots (ctx : Ctx) (state : State) (parked : List Parked) : List (List Parked) :=
  match ctx.program.options.branchSchedule with
  | .declarationDepthFirst =>
    let slots := parked.splitBy fun a b => a.occurrence.scope == b.occurrence.scope && a.occurrence.element == b.occurrence.element
    let firsts := slots.map fun slot =>
      (slot, ((Parked.leastBy ctx.positionLe slot).map (parkedPosition state)).getD (.committed 0))
    (firsts.mergeSort fun a b => ctx.positionLe a.2 b.2).map (·.1)
  | .orderInvariant => joinSlots ctx parked

/-- The first parked join that fires when it is offered again, as the gateway, its scope occurrence and the state it
leaves. Table 13.3 activates an Inclusive join by the state, not by an arrival, and `settle` offers the parked joins
only once no signal, token or idle scope occurrence is left, so `Feature.Flow.positions` sees every position: a
completion still queued is no position it can see. Each join slot is offered one parked occurrence (`slotOffer`), in
`offerSlots`. Under `declarationDepthFirst` a Parallel join is ready only on an arrival, so offering it never fires it;
under `orderInvariant` every join fires here (`Feature.Flow.parksOnly`). -/
def reoffer? (hooks : Hooks) (ctx : Ctx) (state : State) :
    Except Failure (Option (ElementId × ScopeOccurrenceId × OccurrenceId × State)) :=
  (offerSlots ctx state state.slots.parked).foldlM (init := none) fun found slot =>
    match found, slot with
    | some _, _ => .ok found
    | none, waiting :: _ => offerParked hooks ctx state waiting slot
    | none, [] => .ok none

end Kernel.Step
