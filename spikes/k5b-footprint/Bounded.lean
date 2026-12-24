module

public import Breaks
public import Raised
public import Thrown
public import Completed
public import Kernel.Proofs.Concurrency.Removal
import all Kernel.State

/-! # Spike (K5b Q3, second half): the regions the removals are bounded by

Five of the hooks' theorems assume that a visit's region bounds what the hook removes (`within`, `Charged`, `Starting`, `Raising`). Here that
bound is the one K5b's removal reading gives (`Removal.RunRemoves`), and it holds of what stands inside the anchor's scope occurrence. A removal
of what does not stand has no bound: that made the premise empty until 2026-12-24 (external review). -/

@[expose] public section

namespace K5bBounded

open Kernel Kernel.Laws.State Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge
open Kernel.Laws.Flow (Region)
open Kernel.Proofs.Concurrency.Removal (Anchors AnchoredAt RunRemoves)

variable {program : Program} {s : State}

/-- What stands at or below a scope occurrence lies within it by the standing chain. -/
theorem within_of_above (formed : WellFormed program s) {x : ScopeOccurrenceId} : ∀ (n : Nat) (y : ScopeOccurrenceId), y.segments.length = n → y ∈ s.scopeMap → Above y x → Laws.State.Within s y x
  | n, y, length, stands, above => by
    by_cases same : y = x
    · subst same; exact .refl _
    obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stands)
    have member : entry ∈ s.scopes := by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩
    have keyed := formed.distinct.scopesKeyed _ _ found
    cases parent : y.parent? with
    | none =>
      have top : y.segments = [] := by
        cases segments : y.segments with
        | nil => rfl
        | cons head rest => exact absurd (ScopeOccurrenceId.parent?_eq_some.mpr ⟨head, show y.segments = head :: (ScopeOccurrenceId.ofSegments rest).segments by rw [segments, ScopeOccurrenceId.ofSegments_segments]⟩) (by rw [parent]; simp)
      have := above
      unfold Above at this
      rw [top] at this
      exact absurd (ScopeOccurrenceId.ext (top.trans (List.suffix_nil.mp this).symm)) same
    | some z =>
      obtain ⟨segment, segments⟩ := ScopeOccurrenceId.parent?_eq_some.mp parent
      have inner : Above z x := (above_or_eq above parent).resolve_right fun h => same h.symm
      have up : z ∈ s.scopeMap := around_stands formed stands (show z.segments <:+ y.segments by rw [segments]; exact List.suffix_cons _ _)
      have shorter : z.segments.length < n := by rw [← length, segments]; simp
      exact keyed ▸ .parent entry z x member (by rw [ScopeOccurrence.parent_eq, keyed]; exact parent) (within_of_above formed _ z rfl up inner)

/-- **An anchor of a region bounds the removal of what stands inside it.** -/
theorem inside_removes (formed : WellFormed program s) {region : Region} {base : ScopeOccurrenceId} {anchor : ScopeOccurrence} (found : s.scopeMap[base]? = some anchor)
    (anchors : Anchors program region anchor) : RunRemoves program s region (K5bStarted.Inside s base) := .inr fun place inside => .inr ⟨anchor, {
  member := by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩
  anchors
  within := by rw [formed.distinct.scopesKeyed _ _ found]; exact within_of_above formed _ _ rfl inside.1 inside.2.1
  own := fun is => absurd is (inside.2.2 _ found) }⟩

/-- Its own element goes too in a region that holds it. -/
theorem beneath_removes (formed : WellFormed program s) {region : Region} {base : ScopeOccurrenceId} {anchor : ScopeOccurrence} (found : s.scopeMap[base]? = some anchor)
    (anchors : Anchors program region anchor) (inclusive : region.inclusive = true) : RunRemoves program s region (K5bCompleted.Beneath s base) := .inr fun place inside => .inr ⟨anchor, {
  member := by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩
  anchors
  within := by rw [formed.distinct.scopesKeyed _ _ found]; exact within_of_above formed _ _ rfl inside.1 inside.2
  own := fun _ => inclusive }⟩

/-- **The region a Terminate End's visit withdraws bounds its removal** (`K5bThrown.throwing_sound`'s `within`), below a Scope. -/
theorem terminate_removes (formed : WellFormed program s) {owner scope : Element} {id : ElementId} {base : ScopeOccurrenceId} {anchor : ScopeOccurrence}
    (found : s.scopeMap[base]? = some anchor) (parent : owner.header.parent = some id) (at_ : anchor.element = some id) (declared : program.element? id = some scope)
    (isScope : scope.scope?.isSome = true) : RunRemoves program s ⟨owner.header.id, owner.header.parent, false, false⟩ (K5bStarted.Inside s base) :=
  inside_removes formed found (.root parent at_ declared fun _ => isScope)

/-- And at the level of the root process, whose scope occurrence holds no element. -/
theorem terminate_removes_root (formed : WellFormed program s) {owner : Element} {base : ScopeOccurrenceId} {anchor : ScopeOccurrence}
    (found : s.scopeMap[base]? = some anchor) (parent : owner.header.parent = none) (at_ : anchor.element = none) (declared : program.element? owner.header.id = some owner)
    (process : program.processOf owner.header = none) : RunRemoves program s ⟨owner.header.id, owner.header.parent, false, false⟩ (K5bStarted.Inside s base) :=
  inside_removes formed found (.level parent rfl declared (fun _ => process) fun call is => by rw [at_] at is; cases is)

end K5bBounded

#print axioms K5bBounded.inside_removes
#print axioms K5bBounded.beneath_removes
#print axioms K5bBounded.terminate_removes
#print axioms K5bBounded.terminate_removes_root
