module

public import Kernel.Laws.Step.Parked

/-! # Laws of the step function: a parked arrival's offer is keyed (`offer-unit-unkeyed`)

`Step.offerParked` has two invariant failures: `parked-without-gateway`, which DC23's pair excludes for a lone arrival
(`offerParked_parkedSound`), and `offer-unit-unkeyed`, a committed ordinal in a scope occurrence key holding a fresh
segment (`Laws.State.offerUnit_isSome_iff`). No standing occurrence has such a key: a committed ordinal was issued in a
scope occurrence key that is not fresh (`OrdinalIssued`), and an issued scope occurrence key is layered, a committed
segment having only committed ones above it (`ScopeHistory.layered`), so every standing occurrence has an offer unit
at every round (`offerUnit_standing`). Under the pair an offer of a parked arrival therefore fails only as the
gateway's hook does, whether it offers the arrival alone (`offerParked_hookFailed`, `Step.reoffer?`'s form) or among
its slot (`offerParked_slot_hookFailed`, the closure relation's form), and the second `offer-unit-unkeyed` arm of
`Step.settle` and of the closure relation, after an offer fired, is unreachable in every state (`reoffer_keyed`).

`UnitKey.offers`, and with it `State.offerRounds` through `UnitKey.offerBase?`, also counts a readiness unit whose
trigger is the occurrence (`Laws.State.offers_ready`), a reading `Step.offerFiring` records. It changes no offer's unit:
a parked arrival's record is a gateway's occurrence and a readiness root's trigger a thrower's or a Transaction's, and
were both one occurrence the count would only skip rounds, each offer's round still exceeding every earlier one's, with
`Step.microStep` refusing a unit that already ran. Nothing executable imports this module; it reads no hook body.
-/

@[expose] public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step Kernel.Laws.State

/-- **An issued occurrence key has an offer unit at every round** (`UnitKey.offerUnit?`): a fresh ordinal has one, and
a committed one was issued in a scope occurrence key that is not fresh and is layered, so committed throughout. -/
theorem offerUnit_issued {s : State} {x : OccurrenceId} (issued : OccurrenceIssued s x) (round : Nat) :
    (UnitKey.offerUnit? x round).isSome = true := by
  refine (offerUnit_isSome_iff x round).mpr ?_
  cases ordinal : x.ordinal with
  | fresh unit index => exact .inl (isFresh_fresh unit index)
  | committed n =>
    refine .inr ?_
    have innermost : x.scope.fresh = false := issued.2.1 n ordinal
    obtain ⟨H, history, held⟩ := issued.1
    have layered := history.layered _ held
    cases segments : x.scope.segments with
    | nil => exact fun _ inside => nomatch inside
    | cons segment rest =>
      rw [segments] at layered
      have keyed : x.scope = .ofSegments (segment :: rest) :=
        ScopeOccurrenceId.ext (by rw [ScopeOccurrenceId.ofSegments_segments]; exact segments)
      rw [keyed, fresh_cons] at innermost
      intro above inside
      rcases List.mem_cons.mp inside with rfl | higher
      · exact innermost
      · exact layered.1 innermost above higher

/-- **Every standing occurrence of a well-formed state has an offer unit at every round**: its key was issued
(`IssuedBelow.occurrences`). -/
theorem offerUnit_standing {program : Program} {s : State} (formed : WellFormed program s) {occurrence : Occurrence}
    (present : occurrence ∈ s.occurrences) (round : Nat) : (UnitKey.offerUnit? occurrence.id round).isSome = true :=
  offerUnit_issued (formed.issued.occurrences occurrence present) round

/-- **Under the pair, `Step.offerParked` of a parked arrival alone fails only as the gateway's hook does**: neither
`parked-without-gateway` arm (`offerParked_parkedSound`) nor `offer-unit-unkeyed`, since the arrival's record stands
(`offerUnit_standing`). -/
theorem offerParked_hookFailed {program : Program} {s : State} (holds : ParkedInv program s) {w : Parked}
    (parked : w ∈ s.slots.parked) {hooks : Hooks} {ctx : Ctx} (same : ctx.program = program) {failure : Failure}
    (stopped : offerParked hooks ctx s w [w] = .error failure) :
    ∃ header payload occurrence unit, s.occurrence? w.occurrence = some occurrence ∧
      UnitKey.offerUnit? occurrence.id (offerRound s occurrence.id) = some unit ∧
      hooks.arriveGateway ctx header payload occurrence { s with issuing := unit, issueNext := 0 } = .error failure := by
  obtain ⟨header, payload, occurrence, failed⟩ := offerParked_parkedSound holds.1 holds.2.stands parked same stopped
  obtain ⟨found, arms⟩ := failed
  rcases arms with ⟨unkeyed, -⟩ | ⟨unit, keyed, ran⟩
  · have keyedSome := offerUnit_standing holds.1 (occurrence?_some found).1 (offerRound s occurrence.id)
    rw [unkeyed] at keyedSome
    cases keyedSome
  · exact ⟨header, payload, occurrence, unit, found, keyed, ran⟩

/-- `Parked.leastBy` picks an arrival among any nonempty list. -/
theorem leastBy_isSome (le : Issue → Issue → Bool) {entries : List Parked} {w : Parked} (member : w ∈ entries) :
    (Parked.leastBy le entries).isSome = true := by
  rw [leastBy_def]
  suffices kept : ∀ (rest : List Parked) (acc : Option Parked), (acc.isSome = true ∨ rest ≠ []) →
      (rest.foldl (fun found waiting => match found with
        | some best => if le best.occurrence.ordinal waiting.occurrence.ordinal then found else some waiting
        | none => some waiting) acc).isSome = true from
    kept entries none (.inr (List.ne_nil_of_mem member))
  intro rest
  induction rest with
  | nil =>
    intro acc started
    rcases started with some | empty
    · exact some
    · exact absurd rfl empty
  | cons waiting more ih =>
    intro acc _
    refine ih _ (.inl ?_)
    cases acc with
    | none => rfl
    | some best => simp only; split <;> rfl

/-- **Under the pair, `Step.offerParked` of a parked arrival among parked arrivals fails only as the gateway's hook
does**, the closure relation's form (`Proofs.Concurrency.fire`): the arrival's flow leads to a gateway
(`WellFormed.parkedGateway`), the slot holding it picks some parked arrival, whose record stands (`RecordStands`) and so
has an offer unit (`offerUnit_standing`). -/
theorem offerParked_slot_hookFailed {hooks : Hooks} {ctx : Ctx} {s : State} (holds : ParkedInv ctx.program s)
    {w : Parked} {slot : List Parked} (member : w ∈ slot) (listed : ∀ p ∈ slot, p ∈ s.slots.parked) {failure : Failure}
    (stopped : offerParked hooks ctx s w slot = .error failure) :
    ∃ p ∈ s.slots.parked, ∃ header payload occurrence unit, s.occurrence? p.occurrence = some occurrence ∧
      UnitKey.offerUnit? occurrence.id (offerRound s occurrence.id) = some unit ∧
      hooks.arriveGateway ctx header payload occurrence { s with issuing := unit, issueNext := 0 } = .error failure := by
  obtain ⟨_, header, payload, lookups⟩ := holds.1.parkedGateway (listed w member)
  obtain ⟨target, gateway, _⟩ := lookups
  have picks : (slotOffer ctx (slot.filter fun other => other.occurrence.scope == w.occurrence.scope &&
      ctx.program.target? other.flow == ctx.program.target? w.flow)).isSome = true := by
    rw [slotOffer_def]
    exact leastBy_isSome _ (List.mem_filter.mpr ⟨member, by simp⟩)
  have stands : ∀ p ∈ slot, ∃ occurrence, s.occurrence? p.occurrence = some occurrence := fun p inside => by
    obtain ⟨o, present, named⟩ := holds.2.stands p (listed p inside)
    exact ⟨o, named ▸ occurrence?_of_mem holds.1.distinct.occurrencesKeyed present⟩
  rcases offerParked_failed_slot target gateway stopped with gone | ⟨p, occurrence, picked, failed⟩
  · obtain ⟨p, picked⟩ := Option.isSome_iff_exists.mp picks
    obtain ⟨o, found⟩ := stands p (List.mem_filter.mp (slotOffer_mem picked)).1
    rw [gone p picked] at found
    cases found
  · obtain ⟨found, arms⟩ := failed
    have inside := (List.mem_filter.mp (slotOffer_mem picked)).1
    rcases arms with ⟨unkeyed, -⟩ | ⟨unit, keyed, ran⟩
    · have keyedSome := offerUnit_standing holds.1 (occurrence?_some found).1 (offerRound s occurrence.id)
      rw [unkeyed] at keyedSome
      cases keyedSome
    · exact ⟨p, listed p inside, header, payload, occurrence, unit, found, keyed, ran⟩

/-- **An offer that fired is keyed**, in every state: `Step.offerParked` returns an offer only under the unit it ran
it as (`offerParked_ok`), so the `offer-unit-unkeyed` arm `Step.settle` and the closure relation take after an offer
fired is unreachable. -/
theorem offerParked_keyed {hooks : Hooks} {ctx : Ctx} {s : State} {w : Parked} {slot : List Parked}
    {gateway : ElementId} {scope : ScopeOccurrenceId} {named : OccurrenceId} {offered : State}
    (listed : ∀ p ∈ slot, p ∈ s.slots.parked)
    (stepped : offerParked hooks ctx s w slot = .ok (some (gateway, scope, named, offered))) :
    (UnitKey.offerUnit? named (offerRound s named)).isSome = true := by
  obtain ⟨_, occurrence, _, rest⟩ := offerParked_ok listed stepped
  obtain ⟨_, _, _, named'⟩ := rest
  obtain ⟨same, unit, keyed, _⟩ := named'
  rw [← same, keyed]
  rfl

/-- `Step.reoffer?`'s offer is keyed (`offerParked_keyed`), so `Step.settle`'s `offer-unit-unkeyed` arm after it is
unreachable. -/
theorem reoffer_keyed {hooks : Hooks} {ctx : Ctx} {s : State} {gateway : ElementId} {scope : ScopeOccurrenceId}
    {named : OccurrenceId} {offered : State} (ran : reoffer? hooks ctx s = .ok (some (gateway, scope, named, offered))) :
    (UnitKey.offerUnit? named (offerRound s named)).isSome = true := by
  obtain ⟨w, parked, stepped⟩ := reoffer_offered ran
  exact offerParked_keyed (fun p inside => by rw [List.mem_singleton.mp inside]; exact parked) stepped

end Kernel.Laws.Step
