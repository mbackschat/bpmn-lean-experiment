module

public import Kernel.Laws.Step.Parked

/-! # Laws of the step function: a parked arrival's offer is keyed (`offer-unit-unkeyed`)

`Step.offerParked` has two invariant failures: `parked-without-gateway`, which DC23's pair excludes for a lone arrival
(`offerParked_parkedSound`), and `offer-unit-unkeyed`, a committed ordinal in a scope occurrence key holding a fresh
segment (`Laws.State.offerUnit_isSome_iff`). No standing occurrence has such a key: a committed ordinal was issued in a
scope occurrence key that is not fresh (`OrdinalIssued`), and an issued scope occurrence key is layered, a committed
segment having only committed ones above it (`ScopeHistory.layered`), so every standing occurrence has an offer unit
at every round (`offerUnit_standing`). Under the pair an offer of a parked arrival therefore fails only as the
gateway's hook does (`offerParked_hookFailed`), and the second `offer-unit-unkeyed` arm, of `Step.fireJoin` after the
offer fired, is unreachable in every state (`offerSlot_keyed`).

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

/-- **An offer that fired is keyed**, in every state: `Step.offerParked` returns an offer only under the unit it ran
it as (`offerParked_ok`), so the `offer-unit-unkeyed` arm `Step.fireJoin` takes after an offer fired is unreachable. -/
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

/-- A join slot's offer that fires is keyed (`offerParked_keyed`), so `Step.fireJoin`'s `offer-unit-unkeyed` arm after it
is unreachable. -/
theorem offerSlot_keyed {hooks : Hooks} {ctx : Ctx} {s : State} {gateway : ElementId} {scope : ScopeOccurrenceId}
    {named : OccurrenceId} {slot : SlotKey} {offered : State} (ran : offerSlot hooks ctx s slot = .ok (some (gateway, scope, named, offered))) :
    (UnitKey.offerUnit? named (offerRound s named)).isSome = true := by
  obtain ⟨w, parked, stepped⟩ := offerSlot_offered ran
  exact offerParked_keyed (fun p inside => by rw [List.mem_singleton.mp inside]; exact parked) stepped

end Kernel.Laws.Step
