module

public import Kernel.Laws.Step.OfferKeyed
public import Kernel.Laws.Step.OfferCongr
public import Kernel.Laws.IL.Entered
public import Kernel.Laws.State.JoinsFired

/-! # Laws of the step function: a join ready at rest is ready in its turn (DC16)

A round reads its joins ready on the rest (`Step.readyJoins`) and offers each again in its turn, on the state the
earlier firings left (`Step.fireJoin`). Each firing is a micro-step whose body only consumed arrivals of its own join slot
and queued completions (`JoinTurns.change`), and its conclusion cancels nothing and tells the hooks of no write, so what
another slot's offer reads is left as the body left it (`microStep_offered`, `fireJoin_changes`). Another slot that fires
at rest then still holds its arrival (`slotPick_stays`) and fires (`offerSlot_stays`), so `Step.fireJoin`'s
`ready-join-refused` is unreachable in a round (`Kernel.Proofs.Concurrency.Loop`). Nothing executable imports this
module; it reads no hook body.
-/

@[expose] public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step Kernel.Laws.State

/-! ## What a micro-step leaves for the next -/

/-- What every micro-step leaves beside an empty running batch: no cancellation noted in the draft and no write logged,
so a micro-step whose body cancels and writes nothing concludes with neither. -/
structure Drained (s : State) : Prop where
  cancelled : s.draft.cancelled = []
  writes : s.writes = []
  signals : s.batchSignals = []
  tokens : s.batchTokens = []

/-- What the write notice of a micro-step's conclusion (`Hooks.written`) must leave: it notes no cancellation and logs
no write, since the conclusion has read both lists before the notice and empties them after it, so what it added would
reach no hook (`conclude_heard`); and a notice of no write changes nothing. -/
structure NoticesDrained (hooks : Hooks) : Prop where
  written : ∀ ctx writes state after, hooks.written ctx writes state = .ok after →
    after.draft.cancelled = state.draft.cancelled ∧ after.writes = state.writes
  unwritten : ∀ ctx state, hooks.written ctx [] state = .ok state

/-- **A conclusion drops no cancellation and no write unheard**: the state it journals, which empties both lists, holds
exactly the cancellations and the writes its notices were given. -/
theorem conclude_heard {hooks : Hooks} (notices : NoticesDrained hooks) {ctx : Ctx} {unit : UnitKey} {cause : Cause}
    {element : Option ElementId} {owner : ScopeOccurrenceId} {state after : State}
    (ran : conclude hooks ctx unit cause element owner state = .ok after) :
    ∃ folded offered grouped, Notified hooks ctx state folded ∧
      hooks.written ctx (folded.writes.drop folded.draft.offered) folded = .ok offered ∧
      (offered.draft.cancelled = folded.draft.cancelled ∧ offered.writes = folded.writes) ∧
      after = { (queueReleases ctx folded.writes (journalDraft unit cause element owner offered)).queueBatch unit grouped with
        issuing := .ofRoot .seed, issueNext := 0 } := by
  obtain ⟨folded, _, grouped, ⟨notified, ⟨offered, wrote, rfl⟩, -, made⟩⟩ := conclude_ok ran
  exact ⟨folded, offered, grouped, notified, wrote, notices.written _ _ _ _ wrote, made⟩

/-- **Every micro-step leaves a drained state**: its conclusion journals the draft once it has told the hooks. -/
theorem microStep_drained {hooks : Hooks} {ctx : Ctx} {unit : UnitKey} {cause : Cause}
    {element : Option ElementId} {owner : ScopeOccurrenceId} {body : State → Outcome} {state after : State}
    (ran : microStep hooks ctx unit cause element owner body state = .ok after) : Drained after := by
  obtain ⟨-, -, next, ⟨absorbed, -, -, concluded⟩⟩ := microStep_ok ran
  obtain ⟨_, written, grouped, ⟨_, ⟨offered, -, rfl⟩, -, rfl⟩⟩ := conclude_ok concluded
  constructor <;> simp [queueBatch_grouped_eq, queueReleases_eq, journalDraft_eq]

/-- **An offered firing's micro-step changes nothing a parked join's offer reads beyond its body**: under
`orderInvariant` it absorbs no completion (`offerFiring`), and its conclusion, of an instance still running, notes and
tells nothing. -/
theorem microStep_offered {hooks : Hooks} (notices : NoticesDrained hooks) {ctx : Ctx}
    (invariant : ctx.program.options.branchSchedule = .orderInvariant) {occurrence : OccurrenceId} {round : Nat}
    {unit : UnitKey} (keyed : UnitKey.offerUnit? occurrence round = some unit) {cause : Cause} {element : Option ElementId}
    {owner : ScopeOccurrenceId} {state offered after : State} (drained : Drained state) (running : state.status = .running)
    (queues : QueuesCompletions { state with issuing := unit, issueNext := 0 } offered)
    (ran : microStep hooks ctx unit cause element owner (fun _ => .ok offered) state = .ok after)
    (fired : SlotKey → Prop) : JoinsFired fired offered after := by
  obtain ⟨-, -, next, ⟨absorbed, same, absorbs, concluded⟩⟩ := microStep_ok ran
  cases same
  have issuing : offered.issuing = unit := queues.issuing
  have firing : offerFiring ctx offered = true := offerFiring_offer invariant (by
    rcases Laws.State.offerUnit_shape keyed with ⟨parent, index, made⟩ | ⟨name, made⟩
    · exact .inl ⟨parent, index, round, by rw [issuing, made, Laws.State.UnitKey.parent?_push]⟩
    · exact .inr ⟨name, round, by rw [issuing, made, Laws.State.UnitKey.parent?_ofRoot],
        by rw [issuing, made, Laws.State.UnitKey.ofRoot_root]⟩)
  rw [absorb_offered firing] at absorbs
  cases absorbs
  obtain ⟨notified, written, grouped, ⟨folded, ⟨told, wrote, rfl⟩, -, rfl⟩⟩ := conclude_ok concluded
  have cancelled : offered.draft.cancelled = [] := by rw [queues.draft]; exact drained.cancelled
  have writes : offered.writes = [] := queues.writes.trans drained.writes
  have tokens : offered.batchTokens = [] := queues.tokens.trans drained.tokens
  obtain ⟨_, folded, ended⟩ := folded.parts
  rw [cancelled] at folded
  cases folded
  rw [processEnd_running (queues.status.trans running)] at ended
  cases ended
  rw [writes, List.drop_nil, notices.unwritten] at wrote
  cases wrote
  rw [writes, queueReleases_nil, queueBatch_grouped_eq, journalDraft_eq]
  simp only [tokens, List.zipIdx_nil, List.flatMap_nil, reachUnmark_nil]
  exact .same rfl rfl rfl rfl rfl rfl

/-! ## The arrival a slot still holds -/

section Slots

variable {ctx : Ctx} {s t : State} {slot : SlotKey}

/-- An arrival offered at a join slot is parked in it. -/
theorem slotPick_slot (invariant : ctx.program.options.branchSchedule = .orderInvariant) (indexed : ParkedIndexed s)
    {w : Parked} (picked : slotPick ctx s slot = some w) : w ∈ s.slots.parked ∧ joinSlotOf w = slot := by
  rw [slotPick_def] at picked
  have member := slotOffer_mem picked
  obtain ⟨parked, scope⟩ := mem_slotCandidates_scope (tagged_of_covers indexed) member
  refine ⟨parked, ?_⟩
  rw [slotCandidates_def] at member
  obtain ⟨b, kept, candidate⟩ := List.mem_flatMap.mp member
  have element : b.element = slot.element := by simpa using (List.mem_filter.mp kept).2
  rw [bucketCandidates_def] at candidate
  simp only [invariant] at candidate
  obtain ⟨p, last, found⟩ := List.mem_filterMap.mp candidate
  rw [last?_def] at last
  obtain ⟨got, bucket⟩ := Option.filter_eq_some_iff.mp (Option.mem_toList.mp last)
  obtain ⟨v, _, rfl⟩ := (indexed p).mp (Range.getKeyLT?_some got).1
  rw [placeArrival?_def] at found
  split at found
  · cases found
    have inBucket := (inBucket_iff.mp bucket).2.1
    cases slot
    simp only [joinSlotOf, SlotKey.mk.injEq]
    exact ⟨scope, by simpa using inBucket.trans element⟩
  · cases found

/-- A join slot's buckets in two indexes that hold the same places of it are the same. -/
theorem slotBuckets_congr {m m' : ParkedIndex} (tagged : Tagged m) (tagged' : Tagged m')
    (agree : ∀ k : ParkedPlace, k.scope = slot.scope → k.element = slot.element →
      ((m[k]?).isSome = true ↔ (m'[k]?).isSome = true)) :
    (m'.scopeBuckets slot.scope).filter (·.element == slot.element) =
      (m.scopeBuckets slot.scope).filter (·.element == slot.element) := by
  have half : ∀ {m m' : ParkedIndex}, Tagged m → Tagged m' → (∀ k : ParkedPlace, k.scope = slot.scope →
      k.element = slot.element → ((m[k]?).isSome = true ↔ (m'[k]?).isSome = true)) →
      ∀ b ∈ (m.scopeBuckets slot.scope).filter (·.element == slot.element),
        b ∈ (m'.scopeBuckets slot.scope).filter (·.element == slot.element) := by
    intro m m' tagged tagged' agree b listed
    obtain ⟨listed, element⟩ := List.mem_filter.mp listed
    have element : b.element = slot.element := by simpa using element
    rw [scopeBuckets_def] at listed
    obtain ⟨member, above, inside⟩ := (bucketsAbove_sorted tagged _ _).2 b listed
    have scope : b.scope = slot.scope := by simpa using inside
    have member' := (agree b scope element).mp member
    obtain ⟨b', listed', sits⟩ := bucketsAbove_complete (inside := (·.scope == slot.scope)) tagged' m'.size _
      (placesAbove_le_size _ _) b member' above fun x _ low high => by
        rcases placeAt_interval slot.scope _ x b (.inl rfl) (.inr (by simp [scope])) (by rw [low]; simp) high with
          anchor | here
        · rw [anchor, bucketEdge_scope]; simp
        · exact here
    obtain ⟨member₂, -, -⟩ := (bucketsAbove_sorted tagged' _ _).2 b' listed'
    have back := (agree b' (sits.1.symm.trans scope) (sits.2.1.symm.trans element)).mpr member₂
    have same : b = b' := RangeScopes.eq_of_le_le
      (bucketsAbove_first tagged _ 0 _ _ _ (.inl rfl) b listed b' back ⟨sits.1.symm, sits.2.1.symm, sits.2.2.symm⟩)
      (bucketsAbove_first tagged' _ 0 _ _ _ (.inl rfl) b' listed' b member' sits)
    subst same
    rw [scopeBuckets_def]
    exact List.mem_filter.mpr ⟨listed', by simp [element]⟩
  exact eq_of_sorted_mem ((scopeBuckets_sorted tagged' _).1.filter _) ((scopeBuckets_sorted tagged _).1.filter _) fun b =>
    ⟨half tagged' tagged (fun k scope element => (agree k scope element).symm) b, half tagged tagged' agree b⟩

/-- **A join slot no firing took from is offered the arrival it was offered**, under `orderInvariant`. -/
theorem slotPick_stays {fired : SlotKey → Prop} (invariant : ctx.program.options.branchSchedule = .orderInvariant)
    (indexedS : ParkedIndexed s) (indexedT : ParkedIndexed t) (change : JoinsFired fired s t) (apart : ¬ fired slot) :
    slotPick ctx t slot = slotPick ctx s slot := by
  have stays : ∀ w, joinSlotOf w = slot → (w ∈ s.slots.parked ↔ w ∈ t.slots.parked) := fun w here =>
    ⟨fun member => change.kept w member (here ▸ apart), change.parked w⟩
  have here : ∀ (w : Parked), (w.placeAt 0).scope = slot.scope → (w.placeAt 0).element = slot.element → joinSlotOf w = slot := by
    intro w scope element
    cases slot
    simp only [joinSlotOf, SlotKey.mk.injEq]
    exact ⟨by simpa [Parked.placeAt] using scope, by simpa [Parked.placeAt] using element⟩
  have agree : ∀ k : ParkedPlace, k.scope = slot.scope → k.element = slot.element →
      ((s.slots.parkedIndex[k]?).isSome = true ↔ (t.slots.parkedIndex[k]?).isSome = true) := by
    intro k scope element
    rw [indexedS k, indexedT k]
    constructor
    · rintro ⟨w, member, rfl⟩; exact ⟨w, (stays w (here w scope element)).mp member, rfl⟩
    · rintro ⟨w, member, rfl⟩; exact ⟨w, (stays w (here w scope element)).mpr member, rfl⟩
  rw [slotPick_def, slotPick_def, slotCandidates_def, slotCandidates_def,
    slotBuckets_congr (tagged_of_covers indexedS) (tagged_of_covers indexedT) agree]
  refine congrArg (slotOffer ctx) (flatMap_congr fun b listed => ?_)
  obtain ⟨listed, element⟩ := List.mem_filter.mp listed
  have element : b.element = slot.element := by simpa using element
  have scope := ((scopeBuckets_sorted (tagged_of_covers indexedS) slot.scope).2 b listed).2
  rw [bucketCandidates_def, bucketCandidates_def]
  simp only [invariant]
  have last : t.slots.parkedIndex.last? b.scope b.element b.flow = s.slots.parkedIndex.last? b.scope b.element b.flow := by
    rw [last?_def, last?_def]
    refine (getKeyLT?_filter_congr (fun k admitted => ?_) fun k k' ck k'k admitted => ?_).symm
    · obtain ⟨scopes, elements, -⟩ := inBucket_iff.mp admitted
      exact agree k (scopes.trans scope) (elements.trans element)
    · refine inBucket_iff.mpr (sandwich (q := ParkedPlace.bucketEdge 3 b.scope b.element b.flow) (inBucket_iff.mp admitted)
        (bucketEdge_inBucket ..) k'k ?_)
      rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := k), ck]
      simp [Ordering.swap]
  rw [last]
  refine filterMap_congr fun p member => ?_
  rw [last?_def] at member
  obtain ⟨got, bucket⟩ := Option.filter_eq_some_iff.mp (Option.mem_toList.mp member)
  obtain ⟨w, parked, rfl⟩ := (indexedS p).mp (Range.getKeyLT?_some got).1
  obtain ⟨scopes, elements, -⟩ := inBucket_iff.mp bucket
  have kept := (stays w (here w (scopes.trans scope) (elements.trans element))).mp parked
  rw [placeArrival?_def, placeArrival?_def, live_def, live_def]
  simp [Parked.placeAt, mem_parkedList.mp parked, mem_parkedList.mp kept]

end Slots

/-! ## The offer in its turn -/

/-- **What the Gateway hook must give a round under `orderInvariant`**: an offer of a parked arrival changes, of what a
parked join's offer reads, only its own join slot (`change`), and an offer that fires also fires after such changes of
other slots (`again`), each where the incoming flows the gateway lists lead to it. `Kernel.Laws.Flow` proves both of Flow's
hook (`Laws.Flow.join_turn`, `Laws.Flow.fires_after`). -/
structure JoinTurns (hooks : Hooks) : Prop where
  change : ∀ {ctx : Ctx} {header : Header} {payload : GatewayPayload} {o : Occurrence} {s r : State},
    ctx.program.options.branchSchedule = .orderInvariant → ReachPositive s.reachIn →
    ParkedTargets ctx.program s.slots.parkedMap → (∀ flow ∈ payload.incoming, ctx.program.target? flow = some header.id) →
    s.slots.parkedMap.contains o.id = true → hooks.arriveGateway ctx header payload o s = .ok r →
    JoinsFired (· = { scope := o.scope, element := header.id }) s r ∧ QueuesCompletions s r
  again : ∀ {ctx : Ctx} {fired : SlotKey → Prop} {header : Header} {payload : GatewayPayload} {o o' : Occurrence}
    {s t r : State}, JoinsFired fired s t → ¬ fired { scope := o.scope, element := header.id } →
    ParkedTargets ctx.program s.slots.parkedMap → (∀ flow ∈ payload.incoming, ctx.program.target? flow = some header.id) →
    s.slots.parkedMap.contains o.id = true → t.slots.parkedMap.contains o'.id = true → o'.scope = o.scope →
    o'.incoming.isSome = true → hooks.arriveGateway ctx header payload o s = .ok r →
    r.batchSignals ≠ s.batchSignals →
    ∃ r', hooks.arriveGateway ctx header payload o' t = .ok r' ∧ r'.batchSignals ≠ t.batchSignals

/-- A gateway's view carries its element's header and incoming flows. -/
theorem gateway?_enters {element : Element} {header : Header} {payload : GatewayPayload}
    (typed : element.gateway? = some (header, payload)) : element.header = header ∧ element.incoming = payload.incoming := by
  cases element <;> simp_all [Laws.IL.gateway?_gateway, Laws.IL.header_gateway, Laws.IL.incoming_gateway,
    Laws.IL.gateway?_activity, Laws.IL.gateway?_scope, Laws.IL.gateway?_event, Laws.IL.gateway?_start]

/-- What a join slot's offer reads of a well-formed state: the arrival it holds, at the gateway the slot names, whose
record stands. -/
theorem slot_gateway {ctx : Ctx} {s : State} (formed : WellFormed ctx.program s) (ends : Laws.IL.IncomingEnds ctx.program)
    {slot : SlotKey} {w : Parked} (parked : w ∈ s.slots.parked) (here : joinSlotOf w = slot) {header : Header}
    {payload : GatewayPayload} (gateway : ∃ element, (ctx.program.target? w.flow).bind ctx.program.element? = some element ∧
      element.gateway? = some (header, payload)) {o : Occurrence} (found : s.occurrence? w.occurrence = some o) :
    (∀ flow ∈ payload.incoming, ctx.program.target? flow = some header.id) ∧
      { scope := o.scope, element := header.id } = slot ∧ ctx.program.target? w.flow = some slot.element ∧
      s.slots.parkedMap.contains o.id = true ∧ o.incoming.isSome = true := by
  obtain ⟨element, located, isGateway⟩ := gateway
  obtain ⟨present, named⟩ := occurrence?_some found
  obtain ⟨arrived, scope, -⟩ := formed.parkedRecord parked present named
  have target := (formed.parkedTargets w parked).target
  subst here
  rw [target, Option.bind_some] at located
  obtain ⟨headed, lists⟩ := gateway?_enters isGateway
  have own : header.id = w.occurrence.element := by rw [← headed]; exact Laws.IL.element?_header located
  refine ⟨fun flow listed => by rw [own]; exact ends _ _ located flow (lists ▸ listed), by rw [own, scope]; rfl, target, ?_, by rw [arrived]; rfl⟩
  rw [named]
  exact parkedMap_contains.mpr ⟨w, parked, rfl⟩

section Turns

variable {hooks : Hooks} {ctx : Ctx} {slot : SlotKey} {s t : State}

/-- **A join that fires at rest fires in its turn**: where joins at other slots fired since `s`, its slot offers the same
arrival (`slotPick_stays`), whose record stands, and its gateway's hook queues a signal again (`JoinTurns.again`). -/
theorem offerSlot_stays (turns : JoinTurns hooks) {fired : SlotKey → Prop}
    (invariant : ctx.program.options.branchSchedule = .orderInvariant) (ends : Laws.IL.IncomingEnds ctx.program)
    (formed : WellFormed ctx.program s) (formed' : WellFormed ctx.program t) (signals : s.batchSignals = [])
    (signals' : t.batchSignals = []) (change : JoinsFired fired s t) (apart : ¬ fired slot)
    {found : ElementId × ScopeOccurrenceId × OccurrenceId × State} (fires : offerSlot hooks ctx s slot = .ok (some found)) :
    ∃ found', offerSlot hooks ctx t slot = .ok (some found') := by
  cases picked : slotPick ctx s slot with
  | none => rw [offerSlot_none picked] at fires; cases fires
  | some w =>
  rw [offerSlot_some picked] at fires
  have picked' : slotPick ctx t slot = some w :=
    (slotPick_stays invariant formed.parkedIndexed formed'.parkedIndexed change apart).trans picked
  obtain ⟨parked, here⟩ := slotPick_slot invariant formed.parkedIndexed picked
  obtain ⟨parked', -⟩ := slotPick_slot invariant formed'.parkedIndexed picked'
  obtain ⟨gateway, scope, occurrence, offered⟩ := found
  obtain ⟨header, payload, o, ⟨unit, offer, ⟨-, queued⟩⟩⟩ := offerParked_ran fires
  obtain ⟨flows, same, -, ⟨inS, arrived⟩⟩ := slot_gateway formed ends parked here offer.gateway offer.found
  obtain ⟨stands, named⟩ := occurrence?_some offer.found
  have stands' : o ∈ t.occurrences := by rw [occurrences_eq, change.records, ← occurrences_eq]; exact stands
  have found' : t.occurrence? w.occurrence = some o := by
    rw [← named]; exact occurrence?_of_mem formed'.distinct.occurrencesKeyed stands'
  have inT : t.slots.parkedMap.contains o.id = true := by
    rw [named]; exact parkedMap_contains.mpr ⟨w, parked', rfl⟩
  obtain ⟨unit', keyed'⟩ := Option.isSome_iff_exists.mp (offerUnit_standing formed' stands' (offerRound t o.id))
  obtain ⟨r', ran', grew⟩ := turns.again (s := { s with issuing := unit, issueNext := 0 })
    (t := { t with issuing := unit', issueNext := 0 })
    ⟨change.scopes, change.records, change.variables, change.time, change.resumes, change.parked, change.kept, change.reach,
      change.reachKept⟩ (by rw [same]; exact apart) formed.parkedTargets flows inS inT rfl arrived offer.ran
    (fun equal => by rw [equal] at queued; simp [signals] at queued)
  refine ⟨(header.id, w.occurrence.scope, o.id, r'), ?_⟩
  rw [offerSlot_some picked']
  exact offerParked_fires ⟨offer.gateway, found', keyed', ran'⟩ (by
    cases empty : r'.batchSignals with
    | nil => exact absurd (by rw [empty]; exact signals'.symm) grew
    | cons => rfl)

/-- **A firing of a round changes only its own slot** of what another's offer reads. -/
theorem fireJoin_changes (turns : JoinTurns hooks) (notices : NoticesDrained hooks)
    (invariant : ctx.program.options.branchSchedule = .orderInvariant) (ends : Laws.IL.IncomingEnds ctx.program)
    (formed : WellFormed ctx.program s) (drained : Drained s) (running : s.status = .running) {unit : UnitKey}
    {after : State} (fired : JoinFired hooks ctx slot s unit after) :
    JoinsFired (· = slot) s { after with reporting := [] } := by
  cases fired with
  | intro fires keyed stepped =>
  cases picked : slotPick ctx s slot with
  | none => rw [offerSlot_none picked] at fires; cases fires
  | some w =>
  rw [offerSlot_some picked] at fires
  obtain ⟨parked, here⟩ := slotPick_slot invariant formed.parkedIndexed picked
  obtain ⟨header, payload, o, ⟨own, offer, ⟨named, -⟩⟩⟩ := offerParked_ran fires
  subst named
  have units : own = unit := Option.some.inj (offer.keyed.symm.trans keyed)
  subst units
  obtain ⟨flows, same, -, ⟨inS, -⟩⟩ := slot_gateway formed ends parked here offer.gateway offer.found
  obtain ⟨change, queues⟩ := turns.change (s := { s with issuing := own, issueNext := 0 }) invariant formed.reach.positive
    formed.parkedTargets flows inS offer.ran
  rw [same] at change
  have concluded := microStep_offered notices invariant keyed drained running queues stepped (fun _ => False)
  have body : JoinsFired (· = slot) s _ := ⟨change.scopes, change.records, change.variables, change.time,
    change.resumes, change.parked, change.kept, change.reach, change.reachKept⟩
  have whole := (body.trans concluded).mono (more := (· = slot)) fun _ went => went.elim id False.elim
  exact ⟨whole.scopes, whole.records, whole.variables, whole.time, whole.resumes, whole.parked, whole.kept, whole.reach,
    whole.reachKept⟩

end Turns

end Kernel.Laws.Step
