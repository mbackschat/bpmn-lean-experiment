module

public import Kernel.Laws.State.Removal

/-! # Laws of the kernel state: the issuer through the removals

What clearing, leaving, removing, withdrawing and cancelling keep of the transitions and the issuer, and that they only
prune the counters (DC12), read through `Kernel.Laws.State.Removal`'s equations; it reads no body. Nothing executable
imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

variable {le : Issue → Issue → Bool}

open Kernel

/-! ## The issuer through the removals (DC12)

A removal keeps the transitions and the issuer, which a micro-step's body and the hooks its conclusion runs keep beside
`WellFormed` (`Laws.Step.Framed`). -/

/-- `t` keeps the transitions and the issuer of `s`. -/
structure IssuerKept (s t : State) : Prop where
  transitions : t.transitions = s.transitions
  issuing : t.issuing = s.issuing

theorem IssuerKept.refl (s : State) : IssuerKept s s := ⟨rfl, rfl⟩

theorem IssuerKept.trans {s t u : State} (first : IssuerKept s t) (second : IssuerKept t u) : IssuerKept s u :=
  ⟨second.transitions.trans first.transitions, second.issuing.trans first.issuing⟩

theorem clearInside_issuerKept (s : State) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    IssuerKept s (s.clearInside le scope keep) := by
  obtain ⟨_, made⟩ := clearInside_eq (le := le) s scope keep
  exact ⟨by rw [made], by rw [made]⟩

theorem leaveScope_issuerKept (s : State) (scope : ScopeOccurrenceId) : IssuerKept s (s.leaveScope le scope) := by
  have cleared := clearInside_issuerKept (le := le) s scope []
  rw [(leaveScope_eq s scope).1]
  exact ⟨cleared.transitions, cleared.issuing⟩

/-- Leaving a scope occurrence keeps a fresh issuer fresh: the issue table, the issuer and the transitions stay. -/
theorem leaveScope_issuerFresh {s : State} (fresh : IssuerFresh s) (scope : ScopeOccurrenceId) :
    IssuerFresh (s.leaveScope le scope) := by
  have kept := leaveScope_issuerKept (le := le) s scope
  obtain ⟨_, made⟩ := clearInside_eq (le := le) s scope []
  refine fresh.same ?_ kept.issuing ?_ kept.transitions <;> rw [(leaveScope_eq s scope).1, made]

theorem leaveScopes_issuerKept :
    ∀ (entries : List ScopeOccurrence) (s : State),
      IssuerKept s (entries.foldl (fun state entry => state.leaveScope le entry.id) s)
  | [], s => .refl s
  | entry :: rest, s => (leaveScope_issuerKept s entry.id).trans (leaveScopes_issuerKept rest _)

theorem removeOccurrence_issuerKept (s : State) (id : OccurrenceId) : IssuerKept s (s.removeOccurrence le id) := by
  rw [removeOccurrence_def]
  refine IssuerKept.trans ?_ (leaveScopes_issuerKept _ _)
  rw [withoutRecord_eq]
  exact ⟨rfl, rfl⟩

theorem disarm_issuerKept (s : State) (host : OccurrenceId) : IssuerKept s (s.disarm host) := by
  rw [disarm_def]
  exact ⟨rfl, rfl⟩

theorem withdrawOccurrence_issuerKept (s : State) (id : OccurrenceId) : IssuerKept s (s.withdrawOccurrence id) := by
  rw [withdrawOccurrence_def]
  have disarmed : IssuerKept s ((s.closeOwnItems id).disarm id) := by
    have closed : IssuerKept s (s.closeOwnItems id) := by rw [closeOwnItems_def]; exact ⟨rfl, rfl⟩
    exact closed.trans (disarm_issuerKept _ id)
  generalize (s.closeOwnItems id).disarm id = t at disarmed ⊢
  generalize s.ownedBy id = entries
  induction entries generalizing t with
  | nil => exact disarmed
  | cons entry rest ih =>
    have step : IssuerKept t (t.withdrawInside entry.id) := by rw [withdrawInside_eq]; exact ⟨rfl, rfl⟩
    exact ih _ (disarmed.trans step)

theorem cancelOccurrence_issuerKept (s : State) (id : OccurrenceId) : IssuerKept s (s.cancelOccurrence le id) := by
  cases found : s.occurrence? id with
  | none => rw [cancelOccurrence_absent found]; exact .refl s
  | some occurrence =>
    obtain ⟨_, _, cancels⟩ := cancelOccurrence_some (le := le) found
    have removed := (withdrawOccurrence_issuerKept s id).trans (removeOccurrence_issuerKept (le := le) _ id)
    rw [cancels]
    exact ⟨removed.transitions, removed.issuing⟩

/-! ## Counters inside a closure (DC12)

A closure changes a counter only by pruning it with its owner (`clearInside`, `leaveScope`, `removeOccurrence`), so the
counters it settles with stay at most the ones it started from (`CountersFrom`). One lemma per counter writer, each
stated per counter map, so a further counter is one more conjunct. -/

/-- A filter keeps or drops each entry, so it raises no count. -/
theorem getD_filter_le {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] (m : Std.ExtTreeMap α Nat compare)
    (f : α → Nat → Bool) (k : α) : (m.filter f).getD k 0 ≤ m.getD k 0 := by
  rw [Std.ExtTreeMap.getD_filter', Std.ExtTreeMap.getD_eq_getD_getElem?]
  cases m[k]? <;> simp only [Option.filter, Option.getD_none, Option.getD_some, Nat.le_refl]
  split <;> simp

/-- An erase drops one entry, so it raises no count. -/
theorem getD_erase_le {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] (m : Std.ExtTreeMap α Nat compare)
    (id k : α) : (m.erase id).getD k 0 ≤ m.getD k 0 := by
  rw [Std.ExtTreeMap.getD_erase]
  split <;> simp

/-- A change whose counters are each at most `s`'s keeps `CountersFrom start`. -/
theorem CountersFrom.lower {start s t : State} (counted : CountersFrom start s)
    (scopes : ∀ slot, t.scopeOrdinals.getD slot 0 ≤ s.scopeOrdinals.getD slot 0)
    (occurrences : ∀ slot, t.occurrenceOrdinals.getD slot 0 ≤ s.occurrenceOrdinals.getD slot 0)
    (items : ∀ occurrence, t.itemOrdinals.getD occurrence 0 ≤ s.itemOrdinals.getD occurrence 0)
    (positions : t.nextOrder ≤ s.nextOrder := by exact Nat.le_refl _)
    (activations : ∀ slot, t.activationCount slot ≤ s.activationCount slot :=
      by exact fun slot => Nat.le_of_eq (by simp only [activationCount_def])) :
    CountersFrom start t :=
  ⟨fun slot => Nat.le_trans (scopes slot) (counted.scopes slot),
    fun slot => Nat.le_trans (occurrences slot) (counted.occurrences slot),
    fun occurrence => Nat.le_trans (items occurrence) (counted.items occurrence),
    Nat.le_trans positions counted.positions, fun slot => Nat.le_trans (activations slot) (counted.activations slot)⟩

/-- A change that leaves the three counter maps keeps `CountersFrom start`. -/
theorem CountersFrom.same {start s t : State} (counted : CountersFrom start s) (scopes : t.scopeOrdinals = s.scopeOrdinals)
    (occurrences : t.occurrenceOrdinals = s.occurrenceOrdinals) (items : t.itemOrdinals = s.itemOrdinals)
    (positions : t.nextOrder = s.nextOrder := by exact rfl) (activations : t.activations = s.activations := by exact rfl) :
    CountersFrom start t :=
  counted.lower (fun _ => by rw [scopes]; exact Nat.le_refl _) (fun _ => by rw [occurrences]; exact Nat.le_refl _)
    (fun _ => by rw [items]; exact Nat.le_refl _) (by rw [positions]; exact Nat.le_refl _)
    (fun slot => Nat.le_of_eq (activationCount_congr activations slot))

/-- `State.clearInside` prunes counters only. -/
theorem clearInside_countersFrom {start s : State} (counted : CountersFrom start s) (scope : ScopeOccurrenceId)
    (keep : List OccurrenceId) : CountersFrom start (s.clearInside le scope keep) := by
  obtain ⟨_, made⟩ := clearInside_eq (le := le) s scope keep
  rw [made]
  exact counted.lower (fun _ => getD_filter_le _ _ _) (fun _ => getD_filter_le _ _ _) fun _ => getD_filter_le _ _ _

/-- `State.leaveScope` prunes counters only. -/
theorem leaveScope_countersFrom {start s : State} (counted : CountersFrom start s) (scope : ScopeOccurrenceId) :
    CountersFrom start (s.leaveScope le scope) := by
  rw [(leaveScope_eq s scope).1]
  exact (clearInside_countersFrom counted scope []).lower (fun _ => getD_filter_le _ _ _) (fun _ => getD_filter_le _ _ _)
    fun _ => Nat.le_refl _

/-- Leaving scope occurrences one after another prunes counters only. -/
theorem leaveScopes_countersFrom {start : State} :
    ∀ (entries : List ScopeOccurrence) (s : State), CountersFrom start s →
      CountersFrom start (entries.foldl (fun state entry => state.leaveScope le entry.id) s)
  | [], _, counted => counted
  | entry :: rest, _, counted => leaveScopes_countersFrom rest _ (leaveScope_countersFrom counted entry.id)

/-- `State.removeOccurrence` erases its item counter and leaves the scope occurrences it owned: it prunes counters only. -/
theorem removeOccurrence_countersFrom {start s : State} (counted : CountersFrom start s) (id : OccurrenceId) :
    CountersFrom start (s.removeOccurrence le id) := by
  rw [removeOccurrence_def, withoutRecord_eq]
  exact leaveScopes_countersFrom _ _
    (counted.lower (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _) fun _ => getD_erase_le _ _ _)

/-- `State.disarm` drops the item counters of the reservations it removes: it prunes counters only. -/
theorem disarm_countersFrom {start s : State} (counted : CountersFrom start s) (host : OccurrenceId) :
    CountersFrom start (s.disarm host) := by
  rw [disarm_def, Range.foldl_erase_eq_filter, Range.foldl_erase_eq_filter]
  exact counted.lower (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _) fun _ => getD_filter_le _ _ _

/-- Withdrawing an occurrence's items moves no counter but the reservations' its disarming drops. -/
theorem withdrawOccurrence_countersFrom {start s : State} (counted : CountersFrom start s) (id : OccurrenceId) :
    CountersFrom start (s.withdrawOccurrence id) := by
  rw [withdrawOccurrence_def]
  have disarmed := disarm_countersFrom (s := s.closeOwnItems id)
    (counted.same (by rw [closeOwnItems_def]) (by rw [closeOwnItems_def]) (by rw [closeOwnItems_def]) (by rw [closeOwnItems_def]) (by rw [closeOwnItems_def])) id
  generalize (s.closeOwnItems id).disarm id = t at disarmed ⊢
  generalize s.ownedBy id = entries
  induction entries generalizing t with
  | nil => exact disarmed
  | cons entry rest ih => exact ih _ (disarmed.same (by simp only [withdrawInside_eq])
      (by simp only [withdrawInside_eq]) (by simp only [withdrawInside_eq]) (by simp only [withdrawInside_eq])
      (by simp only [withdrawInside_eq]))

/-- `State.cancelOccurrence` withdraws and removes the occurrence: it prunes counters only. -/
theorem cancelOccurrence_countersFrom {start s : State} (counted : CountersFrom start s) (id : OccurrenceId) :
    CountersFrom start (s.cancelOccurrence le id) := by
  cases found : s.occurrence? id with
  | none => rw [cancelOccurrence_absent found]; exact counted
  | some occurrence =>
    obtain ⟨_, _, cancels⟩ := cancelOccurrence_some (le := le) found
    rw [cancels]
    exact (removeOccurrence_countersFrom (withdrawOccurrence_countersFrom counted id) id).same rfl rfl rfl

end Kernel.Laws.State
