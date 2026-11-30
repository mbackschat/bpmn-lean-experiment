module

public import Kernel.Laws.State.Removal

/-! # Laws of the kernel state: the issuer through the removals

What clearing, leaving, removing, withdrawing and cancelling keep of the transitions and the issuer (DC12), read through
`Kernel.Laws.State.Removal`'s equations; it reads no body. Nothing executable imports this module.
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
  rw [removeOccurrence_eq]
  refine IssuerKept.trans ?_ (leaveScopes_issuerKept _ _)
  rw [withoutRecord_eq]
  exact ⟨rfl, rfl⟩

theorem disarm_issuerKept (s : State) (host : OccurrenceId) : IssuerKept s (s.disarm host) := by
  rw [disarm_eq]
  exact ⟨rfl, rfl⟩

theorem withdrawOccurrence_issuerKept (s : State) (id : OccurrenceId) : IssuerKept s (s.withdrawOccurrence id) := by
  rw [withdrawOccurrence_eq]
  have disarmed : IssuerKept s ((s.closeOwnItems id).disarm id) := by
    have closed : IssuerKept s (s.closeOwnItems id) := by rw [closeOwnItems_eq]; exact ⟨rfl, rfl⟩
    exact closed.trans (disarm_issuerKept _ id)
  generalize (s.closeOwnItems id).disarm id = t at disarmed ⊢
  generalize t.scopes.filter (·.occurrence == some id) = entries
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

end Kernel.Laws.State
