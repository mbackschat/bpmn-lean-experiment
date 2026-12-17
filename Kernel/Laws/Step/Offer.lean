module

public import Kernel.Step.Offer
public import Kernel.Laws.Step.Ran
public import Kernel.Laws.State.Slots
public import Kernel.Laws.State.Issue
public import Kernel.Laws.State.Reached
import all Kernel.Step.Offer

/-! # Laws of the step function: the parked joins a quiescent closure offers again

What `Kernel.Step.Offer` does, read from its bodies: a join offered again is offered an arrival parked on it, in its
scope occurrence, whichever arrival `slotOffer` picks, and runs its gateway's hook under the offer's unit
(`offerSlot_offered`, `offerParked_ok`); a refused offer stays refused
in every state that agrees on what the refusal reads, for an offer-stable hook (`OfferStable`,
`offerParked_refused_congr`). This module sees `Kernel.Step.Offer`'s bodies, its round apart
(`Kernel.Laws.Step.OfferSkip`); `Kernel.Laws.Step` re-exports it.
-/

public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step

/-- How many times the closure already offered a parked occurrence, read off the offer index, is the count of its offers
among the transitions (`Laws.State.RoundsCounted`). -/
theorem offerRound_eq {state : State} (counted : Laws.State.RoundsCounted state) (occurrence : OccurrenceId) :
    offerRound state occurrence = (state.transitions.filter fun unit _ => UnitKey.offers occurrence unit).size := by
  unfold offerRound
  cases base : UnitKey.offerUnit? occurrence 0 with
  | none =>
    have never : (fun (unit : UnitKey) (_ : Transition) => UnitKey.offers occurrence unit) = fun _ _ => false := by
      funext unit _
      cases offered : UnitKey.offers occurrence unit
      · rfl
      · obtain ⟨_, found, _⟩ := (Laws.State.offers_iff occurrence unit).mp offered
        rw [base] at found; cases found
    rw [never, ← Std.ExtTreeMap.length_toList, Std.ExtTreeMap.toList_filter,
      List.filter_eq_nil_iff.mpr fun _ _ => Bool.false_ne_true]
    rfl
  | some unit =>
    have same : (fun (key : UnitKey) (_ : Transition) => UnitKey.offers occurrence key) =
        fun key _ => key.offerBase? == some unit := by
      funext key _
      apply Bool.eq_iff_iff.mpr
      rw [Laws.State.offers_iff, base, beq_iff_eq]
      exact ⟨fun ⟨_, found, offered⟩ => by cases found; exact offered, fun offered => ⟨_, rfl, offered⟩⟩
    rw [same, ← counted unit]
    simp only [Option.bind_some, Std.ExtTreeMap.getD_eq_getD_getElem?]

/-- `List.splitBy` cuts a list without losing or adding an element. -/
theorem flatten_splitBy {α : Type} (R : α → α → Bool) (l : List α) : (l.splitBy R).flatten = l := by
  cases l with
  | nil => rfl
  | cons a as =>
    suffices ∀ (rest : List α) (b : α) (r : List α) (acc : List (List α)),
        (List.splitBy.loop R rest b r acc).flatten = acc.reverse.flatten ++ (b :: r).reverse ++ rest by
      simpa only [List.splitBy, List.reverse_nil, List.flatten_nil, List.reverse_cons, List.nil_append, List.cons_append] using this as a [] []
    intro rest
    induction rest with
    | nil => intro b r acc; simp only [List.splitBy.loop, List.reverse_cons, List.flatten_append, List.flatten_cons,
        List.flatten_nil, List.append_nil]
    | cons c cs ih =>
      intro b r acc
      unfold List.splitBy.loop
      split <;> simp [ih]

/-- The arrival `slotOffer` picks is one of the slot's. -/
theorem slotOffer_mem {ctx : Ctx} {slot : List Parked} {offered : Parked} (found : slotOffer ctx slot = some offered) :
    offered ∈ slot := by
  unfold slotOffer at found
  exact Laws.State.leastBy_mem found

theorem slotCandidates_def (ctx : Ctx) (state : State) (slot : SlotKey) : slotCandidates ctx state slot =
    ((state.slots.parkedIndex.scopeBuckets slot.scope).filter (·.element == slot.element)).flatMap
      (bucketCandidates ctx state) := by
  unfold slotCandidates
  rfl

theorem slotPick_def (ctx : Ctx) (state : State) (slot : SlotKey) :
    slotPick ctx state slot = slotOffer ctx (slotCandidates ctx state slot) := by
  unfold slotPick
  rfl

theorem slotOffer_def (ctx : Ctx) (slot : List Parked) :
    slotOffer ctx slot = Parked.leastBy (fun a b => ctx.positionLe b a) slot := by
  unfold slotOffer
  rfl

theorem slotPosition_def (ctx : Ctx) (state : State) (slot : SlotKey) : slotPosition ctx state slot =
    ((Parked.leastBy ctx.positionLe (slotCandidates ctx state slot)).map (parkedPosition state)).getD (.committed 0) := by
  unfold slotPosition
  rfl

theorem parkedPosition_def (state : State) (waiting : Parked) :
    parkedPosition state waiting = ((state.occurrence? waiting.occurrence).map (·.position)).getD waiting.occurrence.ordinal := by
  unfold parkedPosition
  rfl

theorem bucketCandidates_def (ctx : Ctx) (state : State) (first : ParkedPlace) : bucketCandidates ctx state first =
    (match ctx.program.options.branchSchedule with
      | .orderInvariant => (state.slots.parkedIndex.last? first.scope first.element first.flow).toList
      | .declarationDepthFirst => first :: (state.slots.parkedIndex.lastCommitted? first.scope first.element first.flow).toList ++
        (ctx.parkedRuns.first? first.scope first.element first.flow).toList ++
        (ctx.parkedRuns.last? first.scope first.element first.flow).toList).filterMap state.placeArrival? := by
  unfold bucketCandidates
  rfl

theorem scopeSlots_def (state : State) (scope : ScopeOccurrenceId) :
    scopeSlots state scope = keepRuns ((state.slots.parkedIndex.scopeBuckets scope).map (·.slot)) := by
  unfold scopeSlots
  rfl

theorem joinSlots_def (state : State) :
    joinSlots state = (keepRuns (state.slots.parkedIndex.buckets.map (·.scope))).flatMap (scopeSlots state) := by
  unfold joinSlots
  rfl

theorem offerKeys_def (ctx : Ctx) (state : State) : offerKeys ctx state =
    match ctx.program.options.branchSchedule with
    | .declarationDepthFirst =>
      (((joinSlots state).map fun slot => (slot, slotPosition ctx state slot)).mergeSort
        fun a b => ctx.positionLe a.2 b.2).map Prod.fst
    | .orderInvariant => joinSlots state := by
  unfold offerKeys
  rfl

/-- Under `orderInvariant` the joins are offered in key order. -/
theorem offerKeys_invariant {ctx : Ctx} (invariant : ctx.program.options.branchSchedule = .orderInvariant) (state : State) :
    offerKeys ctx state = joinSlots state := by
  rw [offerKeys_def, invariant]

/-- A join slot that holds no arrival offers nothing. -/
theorem offerSlot_none {hooks : Hooks} {ctx : Ctx} {state : State} {slot : SlotKey} (picked : slotPick ctx state slot = none) :
    offerSlot hooks ctx state slot = .ok none := by
  unfold offerSlot
  rw [picked]

/-- A join slot offers the arrival it is offered. -/
theorem offerSlot_some {hooks : Hooks} {ctx : Ctx} {state : State} {slot : SlotKey} {waiting : Parked}
    (picked : slotPick ctx state slot = some waiting) :
    offerSlot hooks ctx state slot = offerParked hooks ctx state waiting [waiting] := by
  unfold offerSlot
  rw [picked]

section Round

variable {α β ε : Type} {alone : Bool} {offer : α → Except ε (Option β)}

/-- A round of no items is empty. -/
theorem roundOf_nil : roundOf alone offer [] = .ok [] := by
  unfold roundOf
  rfl

/-- A round skips an item refused. -/
theorem roundOf_cons_none {x : α} (rest : List α) (refused : offer x = .ok none) :
    roundOf alone offer (x :: rest) = roundOf alone offer rest := by
  simp only [roundOf, refused, bind, Except.bind]

/-- A failing item fails the round. -/
theorem roundOf_cons_error {x : α} {failure : ε} (rest : List α) (errs : offer x = .error failure) :
    roundOf alone offer (x :: rest) = .error failure := by
  simp only [roundOf, errs, bind, Except.bind]

/-- A round that is one item ends at the first that fires. -/
theorem roundOf_cons_alone {x : α} {fired : β} (rest : List α) (one : alone = true) (yields : offer x = .ok (some fired)) :
    roundOf alone offer (x :: rest) = .ok [x] := by
  simp only [roundOf, yields, one, bind, Except.bind, ite_true]

/-- Any other round holds an item that fires before the round of the rest. -/
theorem roundOf_cons_some {x : α} {fired : β} (rest : List α) (all : alone = false) (yields : offer x = .ok (some fired)) :
    roundOf alone offer (x :: rest) = (x :: ·) <$> roundOf alone offer rest := by
  simp only [roundOf, yields, all, bind, Except.bind, Bool.false_eq_true, ite_false]
  cases roundOf false offer rest <;> rfl

end Round

/-- A round of more than one join runs only under `orderInvariant`. -/
theorem oneAtATime_orderInvariant : oneAtATime .orderInvariant = false := by
  unfold oneAtATime; rfl

theorem oneAtATime_false {schedule : BranchSchedule} (all : oneAtATime schedule = false) : schedule = .orderInvariant := by
  cases schedule <;> simp_all [oneAtATime]

theorem readyJoins_def (hooks : Hooks) (ctx : Ctx) (state : State) :
    readyJoins hooks ctx state = roundOf (oneAtATime ctx.program.options.branchSchedule) (offerSlot hooks ctx state) (offerKeys ctx state) := by
  unfold readyJoins
  rfl

/-- A join slot's candidates are parked arrivals: each is a live place's arrival (`State.placeArrival?`). -/
theorem mem_slotCandidates {ctx : Ctx} {state : State} {slot : SlotKey} {waiting : Parked}
    (member : waiting ∈ slotCandidates ctx state slot) : waiting ∈ state.slots.parked := by
  unfold slotCandidates at member
  obtain ⟨first, _, candidate⟩ := List.mem_flatMap.mp member
  unfold bucketCandidates at candidate
  obtain ⟨place, _, found⟩ := List.mem_filterMap.mp candidate
  rw [Laws.State.placeArrival?_def] at found
  split at found
  · rename_i live
    cases found
    simp only [Laws.State.live_def, Bool.and_eq_true, beq_iff_eq] at live
    exact Laws.State.mem_parkedList.mpr live.1
  · cases found

/-- An offer of the join slot of `waiting` among parked arrivals that fires ran its gateway's hook on the state the
closure reached, for an occurrence it found, under the offer's unit as the issuer (DC12). -/
theorem offerParked_ok {hooks : Hooks} {ctx : Ctx} {state : State} {waiting : Parked} {slot : List Parked}
    {gateway : ElementId} {scope : ScopeOccurrenceId} {named : OccurrenceId} {offered : State}
    (listed : ∀ w ∈ slot, w ∈ state.slots.parked)
    (stepped : offerParked hooks ctx state waiting slot = .ok (some (gateway, scope, named, offered))) :
    ∃ id occurrence header payload, (∃ waiting ∈ state.slots.parked, waiting.occurrence = id ∧ ∃ element,
      (ctx.program.target? waiting.flow).bind ctx.program.element? = some element ∧
        element.gateway? = some (header, payload)) ∧
      state.occurrence? id = some occurrence ∧ occurrence.id = named ∧ ∃ unit,
        UnitKey.offerUnit? occurrence.id (offerRound state occurrence.id) = some unit ∧
          ∃ arms, hooks.arriveGateway ctx header payload occurrence { state with issuing := unit, issueNext := 0 } =
            .ok (offered, arms) := by
  unfold offerParked at stepped
  split at stepped
  · simp only [reduceCtorEq] at stepped
  · rename_i element targeted
    split at stepped
    · rename_i occurrence isGateway lookup
      split at stepped
      rotate_left
      · simp only [reduceCtorEq] at stepped
      rename_i unit keyed
      obtain ⟨offeredState, offering, made⟩ := bind_ok stepped
      obtain ⟨last, isLast, found⟩ := Option.bind_eq_some_iff.mp lookup
      have kept := List.mem_filter.mp (slotOffer_mem isLast)
      have sameTarget : ctx.program.target? last.flow = ctx.program.target? waiting.flow := by
        have matched := kept.2
        simp only [Bool.and_eq_true, beq_iff_eq] at matched
        exact matched.2
      have made := Except.ok.inj made
      split at made
      · cases made
      · have same := Option.some.inj made
        simp only [Prod.mk.injEq] at same
        obtain ⟨-, -, rfl, rfl⟩ := same
        exact ⟨_, _, _, _, ⟨last, listed _ kept.1, rfl, element, sameTarget ▸ targeted, isGateway⟩, found, rfl, unit,
          keyed, _, offering⟩
    · simp only [reduceCtorEq] at stepped

/-- A join slot that fires is the offer of one parked arrival (`offerParked`). -/
theorem offerSlot_offered {hooks : Hooks} {ctx : Ctx} {state : State} {slot : SlotKey}
    {found : ElementId × ScopeOccurrenceId × OccurrenceId × State}
    (ran : offerSlot hooks ctx state slot = .ok (some found)) :
    ∃ waiting ∈ state.slots.parked, offerParked hooks ctx state waiting [waiting] = .ok (some found) := by
  cases picked : slotPick ctx state slot with
  | none => rw [offerSlot_none picked] at ran; cases ran
  | some waiting =>
    rw [offerSlot_some picked] at ran
    rw [slotPick_def] at picked
    exact ⟨waiting, mem_slotCandidates (slotOffer_mem picked), ran⟩

/-- A gateway hook refuses an offer of a parked occurrence (queues no signal) as a function of the program, the
occurrence's incoming flow and what `Laws.State.OfferAgree` reads at its scope occurrence, and a refusal leaves the state
as it is. -/
@[expose] def OfferStable (hooks : Hooks) : Prop :=
  ∀ (ctx ctx' : Ctx) (header : Header) (payload : GatewayPayload) (o o' : Occurrence) (s t r : State),
    ctx'.program = ctx.program → o'.incoming = o.incoming → Laws.State.OfferAgree s t o.scope o'.scope →
    s.slots.parkedMap.contains o.id = true → t.slots.parkedMap.contains o'.id = true →
    ∀ arms, hooks.arriveGateway ctx header payload o s = .ok (r, arms) → r.batchSignals = s.batchSignals →
      hooks.arriveGateway ctx' header payload o' t = .ok (t, arms)

/-- `State.occurrence?` finds the record of the key it is asked. -/
theorem occurrence_id {s : State} {id : OccurrenceId} {o : Occurrence} (found : s.occurrence? id = some o) : o.id = id := by
  simp only [Laws.State.occurrence?_def] at found
  obtain ⟨-, named⟩ := Option.filter_eq_some_iff.mp found
  exact beq_iff_eq.mp named

/-- `slotOffer` offers a lone arrival. -/
theorem slotOffer_single (ctx : Ctx) (program : Program) (w : Parked) :
    slotOffer ctx ([w].filter fun other => other.occurrence.scope == w.occurrence.scope &&
      program.target? other.flow == program.target? w.flow) = some w := by
  simp only [slotOffer, Laws.State.leastBy_def, BEq.rfl, Bool.and_self, List.filter_cons_of_pos, List.filter_nil,
      List.foldl_cons, List.foldl_nil]

/-- With its gateway and its record found, the offer of a lone arrival takes neither `parked-without-gateway` arm: it
fails only as its offer unit's keying or the gateway's hook does. -/
theorem offerParked_failed {hooks : Hooks} {ctx : Ctx} {s : State} {w : Parked} {element : Element} {header : Header}
    {payload : GatewayPayload} {occurrence : Occurrence}
    (target : (ctx.program.target? w.flow).bind ctx.program.element? = some element)
    (gateway : element.gateway? = some (header, payload)) (found : s.occurrence? w.occurrence = some occurrence)
    {failure : Failure} (stopped : offerParked hooks ctx s w [w] = .error failure) :
    (UnitKey.offerUnit? occurrence.id (offerRound s occurrence.id) = none ∧
      failure = .semanticFailure .invariant "offer-unit-unkeyed") ∨
    ∃ unit, UnitKey.offerUnit? occurrence.id (offerRound s occurrence.id) = some unit ∧
      hooks.arriveGateway ctx header payload occurrence { s with issuing := unit, issueNext := 0 } = .error failure := by
  unfold offerParked at stopped
  simp only [target, gateway, slotOffer_single, Option.bind_some, found] at stopped
  cases keyed : UnitKey.offerUnit? occurrence.id (offerRound s occurrence.id) with
  | none =>
    simp only [keyed] at stopped
    exact .inl ⟨rfl, (Except.error.inj stopped).symm⟩
  | some unit =>
    simp only [keyed] at stopped
    refine .inr ⟨unit, rfl, ?_⟩
    cases arrived : hooks.arriveGateway ctx header payload occurrence { s with issuing := unit, issueNext := 0 } with
    | error e => simp only [arrived, bind, Except.bind, Except.error.injEq] at stopped; rw [stopped]
    | ok offered => simp only [arrived, bind, Except.bind, reduceCtorEq] at stopped

/-- The gateway hook's run an offer of the parked arrival `w` is: of the gateway its flow leads to, for its record, as
the offer's unit. -/
structure OfferRan (hooks : Hooks) (ctx : Ctx) (s : State) (w : Parked) (header : Header) (payload : GatewayPayload)
    (o : Occurrence) (unit : UnitKey) (r : State) (arms : Bool) : Prop where
  gateway : ∃ element, (ctx.program.target? w.flow).bind ctx.program.element? = some element ∧
    element.gateway? = some (header, payload)
  found : s.occurrence? w.occurrence = some o
  keyed : UnitKey.offerUnit? o.id (offerRound s o.id) = some unit
  ran : hooks.arriveGateway ctx header payload o { s with issuing := unit, issueNext := 0 } = .ok (r, arms)

/-- An offer that fires is a run of the gateway's hook that queued a signal. -/
theorem offerParked_ran {hooks : Hooks} {ctx : Ctx} {s : State} {w : Parked} {gateway : ElementId}
    {scope : ScopeOccurrenceId} {occurrence : OccurrenceId} {offered : State}
    (offers : offerParked hooks ctx s w [w] = .ok (some (gateway, scope, occurrence, offered))) :
    ∃ header payload o unit arms, OfferRan hooks ctx s w header payload o unit offered arms ∧ o.id = occurrence ∧
      offered.batchSignals.isEmpty = false := by
  unfold offerParked at offers
  split at offers
  · cases offers
  rename_i element targeted
  simp only [slotOffer_single, Option.bind_some] at offers
  split at offers
  · rename_i header payload o isGateway found
    split at offers
    rotate_left
    · cases offers
    rename_i unit keyed
    obtain ⟨⟨r, arms⟩, ran, made⟩ := bind_ok offers
    dsimp only at made
    split at made
    · cases made
    · rename_i grew
      cases made
      exact ⟨header, payload, o, unit, arms, ⟨⟨element, targeted, isGateway⟩, found, keyed, ran⟩, rfl, by simpa using grew⟩
  · cases offers

/-- A run of the gateway's hook that queued a signal is an offer that fires. -/
theorem offerParked_fires {hooks : Hooks} {ctx : Ctx} {s : State} {w : Parked} {header : Header} {payload : GatewayPayload}
    {o : Occurrence} {unit : UnitKey} {r : State} {arms : Bool} (offer : OfferRan hooks ctx s w header payload o unit r arms)
    (grew : r.batchSignals.isEmpty = false) :
    offerParked hooks ctx s w [w] = .ok (some (header.id, w.occurrence.scope, o.id, r)) := by
  obtain ⟨element, targeted, isGateway⟩ := offer.gateway
  unfold offerParked
  simp only [targeted, isGateway, slotOffer_single, Option.bind_some, offer.found, offer.keyed, offer.ran, bind, Except.bind,
    grew, Bool.false_eq_true, ite_false]

/-- An offer `offerParked` refused in `s` finds the arrival's occurrence record there. -/
theorem offerParked_found {hooks : Hooks} {ctx : Ctx} {s : State} {w : Parked}
    (refused : offerParked hooks ctx s w [w] = .ok none) : ∃ o, s.occurrence? w.occurrence = some o := by
  unfold offerParked at refused
  split at refused
  · cases refused
  simp only [slotOffer_single, Option.bind_some] at refused
  rename_i element _
  cases found : s.occurrence? w.occurrence with
  | some o => exact ⟨o, rfl⟩
  | none => cases gateway : element.gateway? <;> simp only [gateway, found, reduceCtorEq] at refused

/-- An offer `offerParked` refused in an unbatched `s` is refused in every unbatched `t` that holds the arrival parked
with an occurrence record of the same incoming flow and agrees with `s` at its scope occurrence, under a context of the
same program, for an offer-stable hook. -/
theorem offerParked_refused_congr {hooks : Hooks} (stable : OfferStable hooks) {ctx ctx' : Ctx}
    (program : ctx'.program = ctx.program) {s t : State} {w : Parked} {o o' : Occurrence}
    (unbatchedS : s.batchSignals = []) (unbatchedT : t.batchSignals = [])
    (foundS : s.occurrence? w.occurrence = some o) (foundT : t.occurrence? w.occurrence = some o')
    (incoming' : o'.incoming = o.incoming) (agree : Laws.State.OfferAgree s t o.scope o'.scope)
    (parkedS : s.slots.parkedMap.contains o.id = true) (parkedT : t.slots.parkedMap.contains o'.id = true)
    (refused : offerParked hooks ctx s w [w] = .ok none) :
    offerParked hooks ctx' t w [w] = .ok none := by
  unfold offerParked at refused ⊢
  rw [program]
  split at refused
  · cases refused
  rename_i element targeted
  simp only [slotOffer_single, Option.bind_some, foundS, foundT] at refused ⊢
  split at refused
  · rename_i header payload occurrence isGateway isFound
    cases isFound
    try simp only [isGateway]
    cases keyed : UnitKey.offerUnit? o.id (offerRound s o.id) with
    | none => simp only [keyed, reduceCtorEq] at refused
    | some unit =>
    simp only [keyed, bind, Except.bind] at refused
    cases ran : hooks.arriveGateway ctx header payload o { s with issuing := unit, issueNext := 0 } with
    | error failure => simp only [ran, reduceCtorEq] at refused
    | ok pair =>
    obtain ⟨r, arms⟩ := pair
    simp only [ran] at refused
    have same : r.batchSignals = s.batchSignals := by
      split at refused
      · rename_i empty
        rw [unbatchedS]; exact List.isEmpty_iff.mp empty
      · cases refused
    have eqid : o'.id = o.id := (occurrence_id foundT).trans (occurrence_id foundS).symm
    cases keyed' : UnitKey.offerUnit? o'.id (offerRound t o'.id) with
    | none =>
      rw [eqid] at keyed'
      have := Laws.State.offerUnit_isSome o.id (offerRound s o.id) (offerRound t o.id)
      rw [keyed, keyed'] at this
      simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true] at this
    | some unit' =>
    simp only [bind, Except.bind]
    rw [stable ctx ctx' header payload o o' { s with issuing := unit, issueNext := 0 }
      { t with issuing := unit', issueNext := 0 } r program incoming' agree parkedS parkedT arms ran same]
    have empty : t.batchSignals.isEmpty = true := by simp only [unbatchedT, List.isEmpty_nil]
    simp only [empty, ↓reduceIte]
  · cases refused

end Kernel.Laws.Step
