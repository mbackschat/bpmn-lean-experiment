module

public import Kernel.State.Summarized
public import Kernel.Laws.State.Count

/-! # Laws of the offer index (DC21, DC29)

What `State.offerRounds` counts (`RoundsCounted`, a `WellFormed` clause): the transitions under each round-0 offer unit,
those offering its parked occurrence (`Laws.State.offers_iff`). That the one writer, `Step.journalDraft` through
`State.offerCounted`, keeps the count reads its body, so `Kernel.Laws.State.Summarized` states it (`RoundsCounted.journal`,
`offerCounted_comm`).
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

/-- The offer index counts the transitions offering each parked occurrence under its round-0 offer unit (DC21, DC29), so
`Step.offerRound` reads the count of its offers among them (`Laws.Step.offerRound_eq`). -/
def RoundsCounted (s : State) : Prop :=
  ∀ base, s.offerRounds.getD base 0 = (s.transitions.filter fun unit _ => unit.offerBase? == some base).size

/-- A writer of neither the offer index nor the transitions keeps it counted. -/
theorem RoundsCounted.frame {s t : State} (counted : RoundsCounted s) (index : t.offerRounds = s.offerRounds)
    (transitions : t.transitions = s.transitions) : RoundsCounted t := fun base => by
  rw [index, transitions]; exact counted base

/-- A state with no transitions and an empty offer index counts every offer. -/
theorem RoundsCounted.empty {t : State} (transitions : t.transitions = ∅) (index : t.offerRounds = ∅) :
    RoundsCounted t := fun base => by
  rw [transitions, index, ← Std.ExtTreeMap.length_toList, Std.ExtTreeMap.toList_filter]; simp

/-- The keys a predicate on keys selects from a map grow by the inserted key when it is new and selected. -/
theorem size_filter_insert {β : Type} {m : TreeMap UnitKey β compare} {unit : UnitKey} {value : β} {f : UnitKey → Bool} :
    ((m.insert unit value).filter fun key _ => f key).size =
      (m.filter fun key _ => f key).size + (if !m.contains unit && f unit then 1 else 0) := by
  have size : ∀ t : TreeMap UnitKey β compare, (t.filter fun key _ => f key).size = (t.toList.filter fun p => f p.1).length :=
    fun t => by rw [← Std.ExtTreeMap.length_toList, Std.ExtTreeMap.toList_filter]
  rw [size, size]
  cases found : m[unit]? with
  | none =>
    have absent : m.contains unit = false := by
      rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, found]; rfl
    rw [((toList_insert_perm found).filter _).length_eq, absent, List.filter_cons]
    cases f unit <;> simp
  | some old =>
    have present : m.contains unit = true := by
      rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, found]; rfl
    rw [(toList_insert_perm_erase.filter _).length_eq, ((toList_erase_perm found).filter _).length_eq, present,
      List.filter_cons, List.filter_cons]
    cases f unit <;> simp

end Kernel.Laws.State
