module

public import Kernel.State.Summarized
public import Kernel.Laws.State.Count

/-! # Laws of the offer index (DC21, DC29)

What `State.offerRounds` counts (`RoundsCounted`, a `WellFormed` clause): the transitions under each round-0 offer unit,
those offering its parked occurrence (`Laws.State.offers_iff`); the one writer, `Step.journalDraft` through
`State.offerCounted`, keeps the count (`RoundsCounted.journal`), and two units journalled in either order count alike
(`offerCounted_comm`).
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

/-- The one writer keeps the offer index counted: a transition journalled under `unit` adds one offer under its round-0
unit when it is new (`State.offerCounted`). -/
theorem RoundsCounted.journal {s t : State} {unit : UnitKey} {transition : Transition} (counted : RoundsCounted s)
    (transitions : t.transitions = s.transitions.insert unit transition) (index : t.offerRounds = s.offerCounted unit) :
    RoundsCounted t := fun base => by
  rw [index, transitions, size_filter_insert, ← counted base]
  unfold State.offerCounted
  cases offered : unit.offerBase? with
  | none => simp
  | some unitBase =>
    cases present : s.transitions.contains unit with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and, beq_iff_eq, Option.some.injEq]
      rw [Std.ExtTreeMap.getD_insert]
      by_cases same : unitBase = base
      · subst same; simp
      · have other : compare unitBase base ≠ .eq := fun eq => same (Std.LawfulEqOrd.eq_of_compare eq)
        simp [other, same]

/-- Two units journalled in either order count their offers alike: each new to the transitions the other left, the
counts under their round-0 units commute (`Laws.Step.scope_entries_commute`). -/
theorem offerCounted_comm {s a b x y : State} {u v : UnitKey} {tu tv : Transition} (distinct : u ≠ v)
    (newU : s.transitions.contains u = false) (newV : s.transitions.contains v = false)
    (xt : x.transitions = s.transitions) (xr : x.offerRounds = s.offerRounds) (yt : y.transitions = s.transitions)
    (yr : y.offerRounds = s.offerRounds) (at_ : a.transitions = s.transitions.insert u tu)
    (ar : a.offerRounds = x.offerCounted u) (bt : b.transitions = s.transitions.insert v tv)
    (br : b.offerRounds = y.offerCounted v) :
    a.offerCounted v = b.offerCounted u := by
  have otherV : (s.transitions.insert u tu).contains v = false := by
    rw [Std.ExtTreeMap.contains_insert]; simp [newV, distinct]
  have otherU : (s.transitions.insert v tv).contains u = false := by
    rw [Std.ExtTreeMap.contains_insert]; simp [newU, Ne.symm distinct]
  unfold State.offerCounted
  rw [at_, ar, bt, br, otherV, otherU]
  unfold State.offerCounted
  rw [xt, xr, yt, yr, newU, newV]
  cases offeredU : u.offerBase? <;> cases offeredV : v.offerBase? <;> simp only [Bool.false_eq_true, ite_false]
  rename_i bu bv
  apply Std.ExtTreeMap.ext_getElem?
  intro key
  simp only [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getD_insert]
  by_cases su : compare bu key = .eq <;> by_cases sv : compare bv key = .eq
  · obtain rfl := Std.LawfulEqOrd.eq_of_compare su
    obtain rfl := Std.LawfulEqOrd.eq_of_compare sv
    simp only [Std.ReflCmp.compare_self, ite_true]
  · obtain rfl := Std.LawfulEqOrd.eq_of_compare su
    simp [sv]
  · obtain rfl := Std.LawfulEqOrd.eq_of_compare sv
    simp [su]
  · simp [su, sv]

end Kernel.Laws.State
