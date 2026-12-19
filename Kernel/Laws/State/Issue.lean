module

public import Kernel.State.Issue
public import Kernel.Laws.State.Key
import all Kernel.State.Issue

/-! # Laws of the kernel state: committed key forms (DC12)

What `Kernel.State.Issue` computes of a key: a scope occurrence key is fresh exactly when its innermost segment is
(`fresh_cons`), and an occurrence key when its ordinal or its scope occurrence key is (`OccurrenceId.fresh_eq`).
Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

@[simp] theorem fresh_cons (segment : ScopeSegment) (rest : List ScopeSegment) :
    (ScopeOccurrenceId.ofSegments (segment :: rest)).fresh = segment.ordinal.isFresh := by
  simp only [ScopeOccurrenceId.fresh, ScopeOccurrenceId.ofSegments_segments]

@[simp] theorem fresh_nil : (ScopeOccurrenceId.ofSegments []).fresh = false := by
  simp only [ScopeOccurrenceId.fresh, ScopeOccurrenceId.ofSegments_segments]

@[simp] theorem fresh_child (parent : ScopeOccurrenceId) (element : ElementId) (ordinal : Issue) :
    (parent.child element ordinal).fresh = ordinal.isFresh := by
  simp only [ScopeOccurrenceId.fresh]

/-- A claim reads an activation slot exactly when it is that slot's. -/
theorem ClaimSlot.claimActivation_eq_some {claim : ClaimSlot} {slot : ActivationSlot} :
    claim.claimActivation = some slot ↔ claim = .activation slot := by
  cases claim <;> simp [ClaimSlot.claimActivation]

theorem OccurrenceId.fresh_eq (id : OccurrenceId) : id.fresh = (id.ordinal.isFresh || id.scope.fresh) := by
  simp only [OccurrenceId.fresh]

/-- Any two positions compare one way or the other under an oriented unit order (DC13): `issueOrder`'s sort is total. -/
theorem notAfter_total {units : UnitKey → UnitKey → Ordering} [Std.OrientedCmp units] (p q : Issue) :
    Issue.notAfter units p q = true ∨ Issue.notAfter units q p = true := by
  cases p with
  | committed a =>
    cases q with
    | committed b => simp only [Issue.notAfter, decide_eq_true_eq]; exact Nat.le_total a b
    | fresh => simp [Issue.notAfter]
  | fresh u i =>
    cases q with
    | committed => simp [Issue.notAfter]
    | fresh v j =>
      simp only [Issue.notAfter]
      rw [Std.OrientedCmp.eq_swap (cmp := units) (a := v) (b := u)]
      cases units u v <;> simp [Ordering.swap] <;> omega

/-- Every position is not after itself. -/
theorem notAfter_refl {units : UnitKey → UnitKey → Ordering} [Std.ReflCmp units] (p : Issue) :
    Issue.notAfter units p p = true := by
  cases p with
  | committed a => simp [Issue.notAfter]
  | fresh u i => simp [Issue.notAfter, Std.ReflCmp.compare_self]

/-- A position of a unit ordered after another's is after every position of that one. -/
theorem notAfter_fresh_gt {units : UnitKey → UnitKey → Ordering} {u v : UnitKey} (after : units v u = .gt) (i j : Nat) :
    Issue.notAfter units (.fresh v j) (.fresh u i) = false := by
  simp [Issue.notAfter, after]

/-- Two positions of one unit are in index order. -/
theorem notAfter_fresh_same {units : UnitKey → UnitKey → Ordering} [Std.ReflCmp units] (u : UnitKey) (i j : Nat) :
    Issue.notAfter units (.fresh u j) (.fresh u i) = decide (j ≤ i) := by
  simp [Issue.notAfter, Std.ReflCmp.compare_self]

/-- `Issue.notAfter` is transitive under a transitive unit order (DC13): `issueOrder`'s sort is a total preorder. -/
theorem notAfter_trans {units : UnitKey → UnitKey → Ordering} [Std.TransCmp units] {p q r : Issue}
    (first : Issue.notAfter units p q = true) (second : Issue.notAfter units q r = true) :
    Issue.notAfter units p r = true := by
  match p, q, r with
  | .committed _, .committed _, .committed _ =>
    simp only [Issue.notAfter, decide_eq_true_eq] at first second ⊢; omega
  | .committed _, _, .fresh _ _ => rfl
  | .committed _, .fresh _ _, .committed _ => simp [Issue.notAfter] at second
  | .fresh _ _, .committed _, _ => simp [Issue.notAfter] at first
  | .fresh _ _, .fresh _ _, .committed _ => simp [Issue.notAfter] at second
  | .fresh u i, .fresh v j, .fresh w k =>
    simp only [Issue.notAfter] at first second ⊢
    cases uv : units u v <;> cases vw : units v w <;> simp [uv, vw] at first second
    all_goals first
      | rw [Std.TransCmp.lt_trans uv vw]
      | rw [Std.TransCmp.lt_of_lt_of_eq uv vw]
      | rw [Std.TransCmp.lt_of_eq_of_lt uv vw]
      | (rw [Std.TransCmp.eq_trans uv vw]; simp only [decide_eq_true_eq]; omega)

theorem notAfter_fresh (units : UnitKey → UnitKey → Ordering) (u v : UnitKey) (i j : Nat) :
    Issue.notAfter units (.fresh u i) (.fresh v j) =
      match units u v with
      | .lt => true
      | .gt => false
      | .eq => decide (i ≤ j) := by
  simp only [Issue.notAfter]
  cases units u v <;> rfl

@[simp] theorem notAfter_committed (units : UnitKey → UnitKey → Ordering) (a b : Nat) :
    Issue.notAfter units (.committed a) (.committed b) = decide (a ≤ b) := by
  simp only [Issue.notAfter]

@[simp] theorem notAfter_committed_fresh (units : UnitKey → UnitKey → Ordering) (a : Nat) (unit : UnitKey) (index : Nat) :
    Issue.notAfter units (.committed a) (.fresh unit index) = true := by
  simp only [Issue.notAfter]

@[simp] theorem notAfter_fresh_committed (units : UnitKey → UnitKey → Ordering) (unit : UnitKey) (index b : Nat) :
    Issue.notAfter units (.fresh unit index) (.committed b) = false := by
  simp only [Issue.notAfter]

theorem notAfter_fresh_fresh (units : UnitKey → UnitKey → Ordering) (unit : UnitKey) (index : Nat) (other : UnitKey)
    (index' : Nat) : Issue.notAfter units (.fresh unit index) (.fresh other index') = match units unit other with
      | .lt => true
      | .gt => false
      | .eq => decide (index ≤ index') := by
  unfold Issue.notAfter; rfl

/-- Two positions each not after the other are one, under a unit order whose ties are equal keys (DC13). -/
theorem notAfter_antisymm {units : UnitKey → UnitKey → Ordering} [Std.OrientedCmp units]
    (tied : ∀ a b, units a b = .eq → a = b) {p q : Issue} (first : Issue.notAfter units p q = true)
    (second : Issue.notAfter units q p = true) : p = q := by
  match p, q with
  | .committed _, .committed _ =>
    simp only [notAfter_committed, decide_eq_true_eq] at first second; rw [Nat.le_antisymm first second]
  | .committed _, .fresh _ _ => simp at second
  | .fresh _ _, .committed _ => simp at first
  | .fresh u i, .fresh v j =>
    simp only [Issue.notAfter] at first second
    rw [Std.OrientedCmp.eq_swap (cmp := units) (a := v) (b := u)] at second
    cases uv : units u v <;> simp [uv, Ordering.swap] at first second
    rw [tied u v uv, Nat.le_antisymm first second]

/-- A unit key offers the parked occurrence `occurrence` exactly when its round-0 offer unit (`UnitKey.offerBase?`) is
the occurrence's (`UnitKey.offerUnit?` at round 0). -/
theorem offers_iff (occurrence : OccurrenceId) (key : UnitKey) :
    UnitKey.offers occurrence key = true ↔
      ∃ base, UnitKey.offerUnit? occurrence 0 = some base ∧ key.offerBase? = some base := by
  obtain ⟨root, path, spine, ok⟩ := key
  unfold UnitKey.offers UnitKey.offerUnit? UnitKey.offerBase?
  cases ordinal : occurrence.ordinal with
  | fresh unit index =>
    cases path with
    | nil =>
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and, Option.some.injEq]
      intro base made offered
      subst made
      cases offeredRoot : root.offerOf? with
      | none => rw [offeredRoot] at offered; cases offered
      | some x =>
        rw [offeredRoot, Option.map_some, Option.some.injEq] at offered
        exact UnitKey.push_ne_ofRoot _ _ _ offered.symm
    | cons step rest =>
      cases step with
      | offer offered round =>
        simp only [Bool.and_eq_true, beq_iff_eq, Option.some.injEq, exists_eq_left',
          UnitKey.push_inj, UnitStep.offer.injEq, and_true]
        exact and_comm
      | _ => simp
  | committed ordinal =>
    cases path with
    | nil =>
      cases committed : occurrence.scope.committedScope with
      | none => simp
      | some scope =>
        simp only [List.isEmpty_nil, Option.any_some, Bool.true_and, beq_iff_eq, Option.map_some,
          Option.some.injEq, exists_eq_left']
        constructor
        · intro found; rw [found]; rfl
        · intro offered
          cases offeredRoot : root.offerOf? with
          | none => rw [offeredRoot] at offered; cases offered
          | some x =>
            rw [offeredRoot, Option.map_some, Option.some.injEq] at offered
            rw [(UnitRoot.offer.inj (UnitKey.ofRoot_inj.mp offered)).1]
    | cons step rest =>
      constructor
      · intro offered
        simp at offered
      · rintro ⟨base, made, offered⟩
        cases committed : occurrence.scope.committedScope with
        | none => rw [committed] at made; cases made
        | some scope =>
          rw [committed] at made
          simp only [Option.map_some, Option.some.injEq] at made
          subst made
          cases step <;> simp only [Option.some.injEq, reduceCtorEq] at offered
          exact (UnitKey.push_ne_ofRoot _ _ _ offered).elim

/-- `UnitKey.offerUnit?` finds a key for every round or for none. -/
theorem offerUnit_isSome (occurrence : OccurrenceId) (round round' : Nat) :
    (UnitKey.offerUnit? occurrence round').isSome = (UnitKey.offerUnit? occurrence round).isSome := by
  unfold UnitKey.offerUnit?
  cases occurrence.ordinal <;> simp

/-- An offer unit's last step, or its root, is the offer. -/
theorem offerUnit_shape {occurrence : OccurrenceId} {round : Nat} {unit : UnitKey}
    (keyed : UnitKey.offerUnit? occurrence round = some unit) :
    (∃ (parent : UnitKey) (index : Nat), unit = parent.push (.offer index round)) ∨ ∃ name, unit = .ofRoot (.offer name round) := by
  unfold UnitKey.offerUnit? at keyed
  split at keyed
  · cases keyed; exact .inl ⟨_, _, rfl⟩
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp keyed
    exact .inr ⟨_, rfl⟩

/-- A scope occurrence key has a committed path exactly when every segment of it is committed. -/
theorem committedScope_isSome (scope : ScopeOccurrenceId) :
    scope.committedScope.isSome = true ↔ ∀ segment ∈ scope.segments, segment.ordinal.isFresh = false := by
  unfold ScopeOccurrenceId.committedScope
  generalize scope.segments = segments
  induction segments with
  | nil => simp
  | cons segment rest ih =>
    have own := committed?_isSome segment
    cases committed : segment.committed? with
    | none =>
      rw [committed] at own
      have fresh : segment.ordinal.isFresh = true := by simpa using own
      simp [List.mapM_cons, committed, fresh]
    | some form =>
      rw [committed] at own
      have kept : segment.ordinal.isFresh = false := by simpa using own.symm
      simp only [List.mapM_cons, committed, kept, List.mem_cons, forall_eq_or_imp, true_and, ← ih]
      cases List.mapM (fun x => x.committed?) rest <;> rfl

/-- **An occurrence key has an offer unit, at any round, exactly when its ordinal is fresh or its scope occurrence key
is committed throughout** (`UnitKey.offerUnit?`): `offer-unit-unkeyed` names a committed ordinal in a scope occurrence
key holding a fresh segment. -/
theorem offerUnit_isSome_iff (occurrence : OccurrenceId) (round : Nat) :
    (UnitKey.offerUnit? occurrence round).isSome = true ↔
      occurrence.ordinal.isFresh = true ∨ ∀ segment ∈ occurrence.scope.segments, segment.ordinal.isFresh = false := by
  unfold UnitKey.offerUnit?
  cases ordinal : occurrence.ordinal with
  | fresh unit index => simp
  | committed n => simp [committedScope_isSome]

/-- **`UnitKey.offers` counts a readiness unit its committed trigger names** (DC30): a readiness root whose trigger is a
committed occurrence's committed form offers that occurrence, as its offer roots do, since both name it through
`UnitRoot.offerOf?`; so `State.offerRounds` counts it under the occurrence's round-0 offer unit
(`UnitKey.offerBase?`). -/
theorem offers_ready {occurrence : OccurrenceId} {ordinal : Nat} {scope : List CommittedSegment}
    (committed : occurrence.ordinal = .committed ordinal) (path : occurrence.scope.committedScope = some scope)
    (at_ : List CommittedSegment) (index : Nat) :
    UnitKey.offers occurrence
      (.ofRoot (.ready at_ (some { scope, element := occurrence.element, ordinal }) index)) = true := by
  unfold UnitKey.offers
  rw [committed, path]
  simp [offerOf?_ready]

/-- A finish root is no unit's signal step: a finish step below an issuer, or a root (DC30). -/
theorem finishUnit_apart {scope : ScopeOccurrenceId} {element : ElementId} {ordinal : Nat} {key : UnitKey}
    (keyed : UnitKey.finishUnit? scope element ordinal = some key) (other : UnitKey) (index : Nat) :
    key ≠ other.signalUnit index := by
  have rooted : ∀ root, UnitKey.ofRoot root ≠ other.signalUnit index := fun root same =>
    UnitKey.push_ne_ofRoot other _ root same.symm
  rintro rfl
  unfold UnitKey.finishUnit? at keyed
  repeat' split at keyed
  all_goals simp_all

/-- A readiness root is no unit's signal step: a readiness step below an issuer, or a root (DC30). -/
theorem readyUnit_apart {scope : ScopeOccurrenceId} {trigger : Option OccurrenceId} {ordinal : Nat} {key : UnitKey}
    (keyed : UnitKey.readyUnit? scope trigger ordinal = some key) (other : UnitKey) (index : Nat) :
    key ≠ other.signalUnit index := by
  have rooted : ∀ root, UnitKey.ofRoot root ≠ other.signalUnit index := fun root same =>
    UnitKey.push_ne_ofRoot other _ root same.symm
  rintro rfl
  unfold UnitKey.readyUnit? at keyed
  repeat' split at keyed
  all_goals simp_all [Option.bind_eq_some_iff]

/-- A readiness root ends in its ordinal: a readiness step below an issuer, or a readiness root (DC30). -/
theorem readyUnit_shape {scope : ScopeOccurrenceId} {trigger : Option OccurrenceId} {ordinal : Nat} {key : UnitKey}
    (keyed : UnitKey.readyUnit? scope trigger ordinal = some key) :
    (∃ (unit : UnitKey) (index : Nat), unit.push (.ready index ordinal) = key) ∨
      ∃ path anchor, UnitKey.ofRoot (.ready path anchor ordinal) = key := by
  cases trigger with
  | some occurrence =>
    simp only [UnitKey.readyUnit?] at keyed
    split at keyed
    · exact .inl ⟨_, _, Option.some.inj keyed⟩
    · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at keyed
      obtain ⟨_, _, rest⟩ := keyed
      obtain ⟨_, _, made⟩ := rest
      exact .inr ⟨_, _, made⟩
  | none =>
    simp only [UnitKey.readyUnit?] at keyed
    split at keyed
    · cases keyed
    · split at keyed
      · exact .inl ⟨_, _, Option.some.inj keyed⟩
      · obtain ⟨_, _, made⟩ := Option.map_eq_some_iff.mp keyed
        exact .inr ⟨_, _, made⟩

/-- An anchor issued in the closure keys its readiness roots below its issuer, whatever the run's scope occurrence. -/
theorem readyUnit_fresh (scope : ScopeOccurrenceId) {occurrence : OccurrenceId} {unit : UnitKey} {index : Nat}
    (fresh : occurrence.ordinal = .fresh unit index) (ordinal : Nat) :
    UnitKey.readyUnit? scope (some occurrence) ordinal = some (unit.push (.ready index ordinal)) := by
  simp only [UnitKey.readyUnit?, fresh]

/-- A finish root ends in its ordinal: a finish step below an issuer, or a finish root (DC30). -/
theorem finishUnit_shape {scope : ScopeOccurrenceId} {element : ElementId} {ordinal : Nat} {key : UnitKey}
    (keyed : UnitKey.finishUnit? scope element ordinal = some key) :
    (∃ (unit : UnitKey) (index : Nat), unit.push (.finish index ordinal) = key) ∨
      ∃ path, UnitKey.ofRoot (.finish path element ordinal) = key := by
  unfold UnitKey.finishUnit? at keyed
  split at keyed
  · cases keyed
  · split at keyed
    · exact .inl ⟨_, _, Option.some.inj keyed⟩
    · obtain ⟨_, _, made⟩ := Option.map_eq_some_iff.mp keyed
      exact .inr ⟨_, made⟩

/-- Two readiness roots that share a key share their ordinal, so one key names one work of one run (DC30, #196 L2). -/
theorem readyUnit_ordinal {scope other : ScopeOccurrenceId} {trigger trigger' : Option OccurrenceId} {ordinal ordinal' : Nat}
    {key : UnitKey} (one : UnitKey.readyUnit? scope trigger ordinal = some key)
    (two : UnitKey.readyUnit? other trigger' ordinal' = some key) : ordinal = ordinal' := by
  rcases readyUnit_shape one with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rcases readyUnit_shape two with ⟨_, _, same⟩ | ⟨_, _, same⟩
  · simp_all
  · exact absurd same.symm (UnitKey.push_ne_ofRoot _ _ _)
  · exact absurd same (UnitKey.push_ne_ofRoot _ _ _)
  · simp_all

/-- Two finish roots that share a key share their ordinal, so a body's finish ordinals number distinct roots (DC30). -/
theorem finishUnit_ordinal {scope other : ScopeOccurrenceId} {element element' : ElementId} {ordinal ordinal' : Nat}
    {key : UnitKey} (one : UnitKey.finishUnit? scope element ordinal = some key)
    (two : UnitKey.finishUnit? other element' ordinal' = some key) : ordinal = ordinal' := by
  rcases finishUnit_shape one with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> rcases finishUnit_shape two with ⟨_, _, same⟩ | ⟨_, same⟩
  · simp_all
  · exact absurd same.symm (UnitKey.push_ne_ofRoot _ _ _)
  · exact absurd same (UnitKey.push_ne_ofRoot _ _ _)
  · simp_all

/-- A finish root is no readiness root: they differ in their step below an issuer, or in their root (DC30, #196 L2). -/
theorem finishUnit_ne_ready {scope other : ScopeOccurrenceId} {element : ElementId} {trigger : Option OccurrenceId}
    {ordinal ordinal' : Nat} {key : UnitKey} (finish : UnitKey.finishUnit? scope element ordinal = some key) :
    UnitKey.readyUnit? other trigger ordinal' ≠ some key := fun ready => by
  rcases finishUnit_shape finish with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> rcases readyUnit_shape ready with ⟨_, _, same⟩ | ⟨_, _, same⟩
  · simp_all
  · exact absurd same.symm (UnitKey.push_ne_ofRoot _ _ _)
  · exact absurd same (UnitKey.push_ne_ofRoot _ _ _)
  · simp_all

end Kernel.Laws.State
