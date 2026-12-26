module

public import Kernel.Laws.Flow.Rules
public import Kernel.Laws.State.Key
public import Kernel.Laws.State.Occurrence
import Kernel.Laws.State.Parked

/-! # Laws of flow: the witnesses

The non-vacuity witnesses of `Kernel.Laws.Flow.Rules` for splits, joins, reach and Link Events: values that satisfy
each rule and, where the rule could otherwise hold of everything, values that violate it. They read the rules alone, so
they stay outside `Kernel.Feature.Flow`'s rebuild cone (guard 15). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.Flow

open Kernel

/-! ## Non-vacuity

A gateway `J` with incoming flows `a` (from `A`) and `b` (from `B`) and outgoing `out`; `B` is fed by `c` from `C`. -/

def flowA : FlowId := ⟨"a"⟩
def flowB : FlowId := ⟨"b"⟩
def flowC : FlowId := ⟨"c"⟩
def flowOut : FlowId := ⟨"out"⟩
def joinGateway : ElementId := ⟨"J"⟩

def edgeA : Flow := { id := flowA, source := ⟨"A"⟩, target := joinGateway }
def edgeB : Flow := { id := flowB, source := ⟨"B"⟩, target := joinGateway }
def edgeC : Flow := { id := flowC, source := ⟨"C"⟩, target := ⟨"B"⟩ }
def edgeOut : Flow := { id := flowOut, source := joinGateway, target := ⟨"D"⟩ }
def diagram : List Flow := [edgeA, edgeB, edgeC, edgeOut]

def root : ScopeOccurrenceId := .ofSegments []

/-- The occurrence keys of the witnesses: three of `J` and one of `C`, all in the root. -/
@[simp] def joinedFirst : OccurrenceId := { scope := root, element := joinGateway, ordinal := 0 }
@[simp] def joinedSecond : OccurrenceId := { scope := root, element := joinGateway, ordinal := 1 }
@[simp] def joinedThird : OccurrenceId := { scope := root, element := joinGateway, ordinal := 2 }
@[simp] def keyC : OccurrenceId := { scope := root, element := ⟨"C"⟩, ordinal := 0 }

def arrivedA : Parked := { occurrence := joinedFirst, flow := flowA }
def arrivedB : Parked := { occurrence := joinedSecond, flow := flowB }
def againA : Parked := { occurrence := joinedThird, flow := flowA }

/-- `true` for `a` only. -/
def onlyA (flow : FlowId) : Bool := flow == flowA

theorem first_true_taken : ExclusiveTakes [flowB, flowA, flowC] none onlyA [flowB, flowA] (some [flowA]) :=
  .inl ⟨[flowB], flowA, [flowC], rfl, by simp only [flowB, List.mem_cons, List.not_mem_nil, or_false, onlyA, flowA,
      beq_eq_false_iff_ne, ne_eq, forall_eq, FlowId.mk.injEq, String.reduceEq, not_false_eq_true], by simp only [onlyA,
          BEq.rfl], rfl, rfl⟩

theorem later_true_rejected : ¬ ExclusiveTakes [flowA, flowB] none (fun _ => true) [flowA, flowB] (some [flowB]) := by
  rintro (⟨earlier, chosen, later, facts⟩ | ⟨_, _, fallback⟩)
  · obtain ⟨_, before, rest⟩ := facts
    obtain ⟨_, evaluated, _⟩ := rest
    cases earlier with
    | nil => simp only [List.nil_append, List.cons.injEq, List.cons_ne_self, and_false] at evaluated
    | cons head tail => exact absurd (before head (by simp only [List.mem_cons, true_or])) (by simp only [Bool.true_eq_false,
        not_false_eq_true])
  · obtain ⟨_, none, _⟩ := fallback
    simp only [reduceCtorEq] at none

theorem default_taken : ExclusiveTakes [flowA] (some flowC) (fun _ => false) [flowA] (some [flowC]) :=
  .inr ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false, implies_true], rfl, flowC, rfl, rfl⟩

theorem no_default_rolls_back : ExclusiveTakes [flowA] none (fun _ => false) [flowA] none :=
  ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false, implies_true], rfl, rfl⟩

theorem every_true_taken :
    InclusiveTakes [flowA, flowB] (some flowC) [flowA, flowB, flowC] (fun flow => flow != flowC) (some [flowB, flowA]) := by
  have chosen : [flowA, flowB].filter (fun flow => flow != flowC) = [flowA, flowB] := by
    simp only [flowC, flowA, flowB, bne_iff_ne, ne_eq, FlowId.mk.injEq, String.reduceEq, not_false_eq_true,
        List.filter_cons_of_pos, List.filter_nil]
  exact .inr (.inl ⟨by simp only [chosen, ne_eq, reduceCtorEq, not_false_eq_true], by rw [chosen]; exact List.Perm.swap _ _ []⟩)

theorem default_beside_true_rejected :
    ¬ InclusiveTakes [flowA, flowB] (some flowC) [flowA, flowB, flowC] onlyA (some [flowC]) := by
  have chosen : [flowA, flowB].filter onlyA = [flowA] := by simp only [flowA, flowB, onlyA, BEq.rfl,
      List.filter_cons_of_pos, beq_iff_eq, FlowId.mk.injEq, String.reduceEq, not_false_eq_true, List.filter_cons_of_neg,
      List.filter_nil]
  rintro (⟨empty, _⟩ | ⟨_, taken⟩ | ⟨none, _⟩)
  · simp only [reduceCtorEq] at empty
  · rw [chosen] at taken
    simpa only [flowA, flowC, List.mem_cons, FlowId.mk.injEq, String.reduceEq, List.not_mem_nil, or_self] using taken.mem_iff.mp (List.mem_singleton_self flowC)
  · simp only [chosen, List.cons_ne_self] at none

theorem pure_join_takes_all : InclusiveTakes [] none [flowOut] onlyA (some [flowOut]) :=
  .inl ⟨rfl, rfl, List.Perm.refl _⟩

theorem own_default_when_none : OwnTakes [flowA, flowB] (some flowB) (fun _ => false) (some [flowB]) :=
  .inr (.inr ⟨by simp only [List.filter_filter, Bool.false_and, Bool.false_eq_true, not_false_eq_true,
      List.filter_cons_of_neg, List.filter_nil], flowB, rfl, by simp only [List.mem_cons, List.not_mem_nil, or_false,
          or_true], rfl⟩)

theorem own_rollback : OwnTakes [flowA] none (fun _ => false) none :=
  ⟨by simp only [ne_eq, List.cons_ne_self, not_false_eq_true], by simp only [bne_iff_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, List.filter_cons_of_pos, List.filter_nil, Bool.false_eq_true, List.filter_cons_of_neg], rfl⟩

theorem own_sink : OwnTakes [] none onlyA (some []) := .inl ⟨rfl, rfl⟩

theorem fork_all : ForkTakes [flowA, flowB] [flowB, flowA] := List.Perm.swap _ _ []

theorem parallel_fires :
    ParallelFires [flowA, flowB] root [arrivedA, againA, arrivedB] [againA] [arrivedA, arrivedB] where
  ready := by simp only [ParallelReady, List.mem_cons, List.not_mem_nil, or_false, Filled, arrivedA, joinedFirst,
      againA, joinedThird, arrivedB, joinedSecond, exists_eq_or_imp, true_and, exists_eq_left, or_self_left,
      forall_eq_or_imp, true_or, forall_eq, or_true, and_self]
  consumes := {
    kept := List.Perm.cons _ (List.Perm.swap _ _ [])
    inScope := by simp only [arrivedA, joinedFirst, arrivedB, joinedSecond, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, and_self]
    onIncoming := by simp only [arrivedA, joinedFirst, arrivedB, joinedSecond, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, true_or, forall_eq, or_true, and_self]
    oneEach := by simp only [arrivedA, joinedFirst, flowA, arrivedB, joinedSecond, flowB, List.map_cons, List.map_nil,
        List.nodup_cons, List.mem_cons, FlowId.mk.injEq, String.reduceEq, List.not_mem_nil, or_self, not_false_eq_true,
        List.nodup_nil, and_self]
    everyFilled := by simp only [List.mem_cons, List.not_mem_nil, or_false, arrivedA, joinedFirst, arrivedB,
        joinedSecond, List.map_cons, List.map_nil, forall_eq_or_imp, true_or, implies_true, forall_eq, or_true, and_self] }

/-- One flow's arrivals twice over are no Parallel join: provenance, not count. -/
theorem count_without_provenance_rejected : ¬ ParallelReady [flowA, flowB] [arrivedA, againA] root := by
  intro ready
  obtain ⟨arrival, member, _, flow⟩ := ready flowB (by simp only [List.mem_cons, List.not_mem_nil, or_false, or_true])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> simp [arrivedA, againA, flowA, flowB] at flow

/-- Consuming the excess arrival too consumes more than one per flow. -/
theorem excess_consumed_rejected :
    ¬ Consumes [flowA, flowB] root [arrivedA, againA, arrivedB] [] [arrivedA, againA, arrivedB] := fun consumes => by
  have := consumes.oneEach
  simp only [arrivedA, joinedFirst, againA, joinedThird, arrivedB, joinedSecond, List.map_cons, List.map_nil,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, true_or, not_true_eq_false, not_false_eq_true,
      List.nodup_nil, and_self, and_true, false_and] at this

theorem leaves_once : LeavesOnce [arrivedA, arrivedB] [flowOut] [(joinedSecond, []), (joinedFirst, [flowOut])] :=
  ⟨joinedFirst, [joinedSecond], List.Perm.refl _, List.Perm.swap _ _ []⟩

/-- Both joined occurrences leaving on the outgoing flow is two leavings, not one. -/
theorem both_leave_rejected :
    ¬ LeavesOnce [arrivedA, arrivedB] [flowOut] [(joinedFirst, [flowOut]), (joinedSecond, [flowOut])] := by
  rintro ⟨winner, others, _, leaving⟩
  have first := leaving.mem_iff.mp (List.mem_cons_self (a := (joinedFirst, [flowOut])))
  have second := leaving.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_singleton_self (joinedSecond, [flowOut])))
  simp only [joinedFirst, List.mem_cons, Prod.mk.injEq, and_true, List.mem_map, List.ne_cons_self, and_false,
      exists_const, or_false, joinedSecond] at first second
  cases first
  simp only [OccurrenceId.mk.injEq, State.ofNat_inj, Nat.succ_ne_self, and_false] at second

/- The witnesses read their scopes and occurrences through the maps' list views. -/
attribute [local simp] Laws.State.scopes_eq Laws.State.occurrences_eq

def atJoin : Occurrence := { id := joinedFirst, element := joinGateway, scope := root, activation := 1, position := 1 }
def atC : Occurrence := { id := keyC, element := ⟨"C"⟩, scope := root, activation := 1, position := 2 }

/-- The occurrences while `C` still works, named so that a simp set unfolding them leaves the map whole. -/
def waitingOccurrences : OccurrenceMap := Laws.State.ofOccurrences [atJoin, atC]

@[simp] theorem mem_waitingOccurrences {x : Occurrence} :
    x ∈ occurrenceList waitingOccurrences ↔ x = atJoin ∨ x = atC := by
  rw [waitingOccurrences, Laws.State.mem_ofOccurrences (by simp only [atJoin, joinedFirst, joinGateway, atC, keyC,
      List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, OccurrenceId.mk.injEq, ElementId.mk.injEq,
      String.reduceEq, and_true, and_false, List.not_mem_nil, or_self, not_false_eq_true, List.nodup_nil, and_self])]
  simp only [List.mem_cons, List.not_mem_nil, or_false]

/-- `A` arrived; `C` still works upstream of `b`, so the Inclusive join waits. -/
def waitingAtC : State :=
  { instanceId := "p", scopeMap := Laws.State.ofScopes [{ id := root, element := none, position := 0 }], occurrenceMap := waitingOccurrences,
    slots := { parkedMap := (∅ : ParkedMap).insert joinedFirst flowA } }

/-- `C` is gone: nothing can reach `b` any more, so the join is ready without an arrival on `b`. -/
def doneAtC : State := { waitingAtC with occurrenceMap := Laws.State.ofOccurrences [atJoin] }

/-- The one arrival parked at `J`. -/
theorem mem_parkedAtJ {w : Parked} : w ∈ waitingAtC.slots.parked ↔ w = arrivedA := by
  simp only [waitingAtC, FeatureSlots.parked, Laws.State.parkedList_def, List.mem_map, Prod.exists,
    Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_insert]
  constructor
  · rintro ⟨k, v, found, rfl⟩
    split at found
    · obtain rfl := Std.LawfulEqCmp.eq_of_compare ‹_›
      cases Option.some.inj found
      rfl
    · simp only [Std.ExtTreeMap.not_mem_empty, not_false_eq_true, getElem?_neg, reduceCtorEq] at found
  · rintro rfl
    exact ⟨joinedFirst, flowA, by simp only [joinedFirst, Std.compare_self, ↓reduceIte], rfl⟩

theorem c_reaches_b : CanReach diagram (fun _ _ => False) waitingAtC joinGateway root flowB :=
  .inr ⟨⟨"C"⟩, flowC, ⟨by simp only [joinGateway, ne_eq, ElementId.mk.injEq, String.reduceEq, not_false_eq_true], .inl ⟨atC, by simp only [waitingAtC,
      joinedFirst, State.occurrences_eq, mem_waitingOccurrences, or_true], rfl, rfl, rfl⟩⟩,
    .inl ⟨edgeC, by simp only [diagram, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true], rfl, rfl⟩,
    .step edgeC flowB flowB (by simp only [diagram, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]) (by simp only [edgeC,
        joinGateway, ne_eq, ElementId.mk.injEq, String.reduceEq, not_false_eq_true])
      (.inl ⟨edgeB, by simp only [diagram, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true], rfl, rfl⟩) (.here _)⟩

theorem upstream_blocks : ¬ InclusiveReady diagram (fun _ _ => False) [flowA, flowB] waitingAtC joinGateway root := by
  rintro ⟨_, quiet⟩
  refine quiet flowB (by simp only [List.mem_cons, List.not_mem_nil, or_false, or_true]) ?_ c_reaches_b
  rintro ⟨arrival, member, _, flow⟩
  rw [mem_parkedAtJ] at member
  subst member
  simp only [arrivedA, joinedFirst, flowA, flowB, FlowId.mk.injEq, String.reduceEq] at flow

/-- The parked arrival at `J` is no position, and `J`'s own outgoing flow passes `J`, so nothing blocks the join. -/
theorem nothing_upstream_ready : InclusiveReady diagram (fun _ _ => False) [flowA, flowB] doneAtC joinGateway root := by
  refine ⟨⟨flowA, by simp only [List.mem_cons, List.not_mem_nil, or_false, true_or], arrivedA, mem_parkedAtJ.mpr rfl, rfl, rfl⟩, ?_⟩
  intro flow _ _ reach
  rcases reach with ⟨_, _, token, _⟩ | ⟨element, _, position⟩
  · simp only [State.allQueuedTokens, doneAtC, waitingAtC, joinedFirst, State.Keyed.toList_empty, List.map_nil,
      List.append_nil, List.not_mem_nil] at token
  obtain ⟨⟨other, holds⟩, _, _⟩ := position
  rcases holds with ⟨occurrence, member, facts⟩ | ⟨child, member, parent, _⟩ | ⟨_, token, _⟩
  · obtain ⟨_, _, same⟩ := facts
    simp only [doneAtC, Laws.State.occurrences_eq, Laws.State.mem_ofOccurrences_singleton] at member
    subst member
    exact other same.symm
  · simp only [doneAtC, waitingAtC, joinedFirst, State.scopes_eq, List.map_cons, List.map_nil, List.nodup_cons,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self, State.mem_ofScopes, List.mem_cons, or_false] at member
    subst member
    simp only [ScopeOccurrence.parent, root, State.ScopeOccurrenceId.parent?_nil, reduceCtorEq] at parent
  · simp only [State.allQueuedTokens, doneAtC, waitingAtC, joinedFirst, State.Keyed.toList_empty, List.map_nil,
      List.append_nil, List.not_mem_nil] at token

/-! ## Link Events -/

theorem no_link_held : LinkPassesThrough (· == ⟨"L"⟩) waitingAtC := by
  intro occurrence member
  simp only [waitingAtC, Laws.State.occurrences_eq, mem_waitingOccurrences] at member
  rcases member with rfl | rfl <;> simp [atJoin, atC, joinGateway]

/-- A state still holding the occurrence of an unpublished element breaks the rule. -/
theorem held_link_rejected : ¬ LinkPassesThrough (· == ⟨"C"⟩) waitingAtC := fun passes => by
  have := passes atC (by simp only [waitingAtC, joinedFirst, State.occurrences_eq, mem_waitingOccurrences, or_true])
  simp only [atC, keyC, BEq.rfl, Bool.true_eq_false] at this

end Kernel.Laws.Flow
