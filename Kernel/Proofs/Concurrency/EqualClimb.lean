module

public import Kernel.Proofs.Concurrency.EqualLocal
public import Kernel.Laws.State.Tree
import all Kernel.State
import all Kernel.State.Tree

/-! # Spike: what the subtree walk reads

`State.inSubtree` takes its fuel from how many scope occurrences stand, so it reads that count; the count decides
nothing (`climbsTo_enough`), and the walk reads only the scope occurrences `Above` the one it starts from. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Laws.State

theorem climbs_parent {s : State} {x parent : ScopeOccurrenceId} (found : (s.scopeOf? x).bind (·.parent) = some parent) :
    x ∈ s.scopeMap ∧ ∃ segment, x.segments = segment :: parent.segments := by
  obtain ⟨entry, at_, link⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨held, named⟩ := Option.filter_eq_some_iff.mp (show (s.scopeMap[x]?).filter (·.id == x) = some entry from at_)
  have up : x.parent? = some parent := by rw [← beq_iff_eq.mp named]; exact link
  exact ⟨Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [held]; rfl), ScopeOccurrenceId.parent?_eq_some.mp up⟩

/-- A walk whose fuel and steps behind it outnumber the standing scope occurrences never runs out: each step leaves a
standing one behind it for a shorter key. -/
theorem climbsTo_step {s : State} {owner : ScopeOccurrenceId} : ∀ (fuel : Nat) (x : ScopeOccurrenceId) (behind : List ScopeOccurrenceId),
    behind.Nodup → (∀ y ∈ behind, y ∈ s.scopeMap ∧ x.segments.length < y.segments.length) → s.scopeMap.size + 1 ≤ fuel + behind.length →
    State.climbsTo s owner (fuel + 1) x = State.climbsTo s owner fuel x
  | 0, x, behind, distinct, standing, enough => by
    have := distinct.length_le_of_subset (l₂ := s.scopeMap.keys) fun y inside => Std.ExtTreeMap.mem_keys.mpr (standing y inside).1
    rw [Std.ExtTreeMap.length_keys] at this
    omega
  | fuel + 1, x, behind, distinct, standing, enough => by
    rw [climbsTo_succ, climbsTo_succ s owner x fuel]
    cases found : (s.scopeOf? x).bind (·.parent) with
    | none => rfl
    | some parent =>
      obtain ⟨stands, segment, longer⟩ := climbs_parent found
      have next := climbsTo_step (s := s) (owner := owner) fuel parent (x :: behind)
        (List.nodup_cons.mpr ⟨fun inside => absurd (standing x inside).2 (Nat.lt_irrefl _), distinct⟩)
        (fun y inside => by
          rcases List.mem_cons.mp inside with rfl | later
          · exact ⟨stands, by rw [longer]; simp⟩
          · have := standing y later
            rw [longer] at this
            exact ⟨this.1, by have := this.2; simp only [List.length_cons] at this; omega⟩)
        (by simp only [List.length_cons]; omega)
      simp only [next]

theorem climbsTo_enough (s : State) (owner x : ScopeOccurrenceId) (more : Nat) :
    State.climbsTo s owner (s.scopeMap.size + 1 + more) x = State.inSubtree s owner x := by
  induction more with
  | zero => rw [inSubtree_def]
  | succ more ih =>
    rw [← ih, ← Nat.add_assoc]
    exact climbsTo_step _ x [] .nil (fun _ h => (nomatch h)) (by simp only [List.length_nil]; omega)

/-- **The subtree walk reads the scope occurrences above the one it starts from**, and no count of the others. -/
theorem inSubtree_seen {s s' : State} {x : ScopeOccurrenceId} (agree : ∀ y, Above x y → (Cell.scope y).Agree s s')
    (owner : ScopeOccurrenceId) : s'.inSubtree owner x = s.inSubtree owner x := by
  have walk : ∀ fuel y, Above x y → State.climbsTo s' owner fuel y = State.climbsTo s owner fuel y := by
    intro fuel
    induction fuel with
    | zero => intro y _; rfl
    | succ fuel ih =>
      intro y above
      have same : s'.scopeOf? y = s.scopeOf? y := by
        have := agree y above
        simp only [Cell.Agree] at this
        simp only [State.scopeOf?, this]
      rw [climbsTo_succ, climbsTo_succ]
      simp only [State.calledRoot, same]
      cases found : (s.scopeOf? y).bind (·.parent) with
      | none => rfl
      | some parent =>
        obtain ⟨_, segment, longer⟩ := climbs_parent found
        simp only [ih parent (List.IsSuffix.trans ⟨[segment], by simp [longer]⟩ above)]
        rfl
  rw [← climbsTo_enough s owner x s'.scopeMap.size, ← climbsTo_enough s' owner x s.scopeMap.size,
    show s'.scopeMap.size + 1 + s.scopeMap.size = s.scopeMap.size + 1 + s'.scopeMap.size by omega]
  exact walk _ x (List.suffix_refl _)

end Kernel.Proofs.Concurrency.Equal
