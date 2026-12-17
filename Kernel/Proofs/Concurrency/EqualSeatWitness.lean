module

public import Kernel.Proofs.Concurrency.EqualSources
public import Kernel.Proofs.Concurrency.EqualWitness
import all Kernel.Proofs.Concurrency.EqualWitness

/-! # Spike: the refutation of `Laws.Flow.Anchored` does not reach its sharpened form -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal.Witness

open Kernel Kernel.Laws.Flow Kernel.Laws.State Kernel.Proofs.Concurrency.Bridge Kernel.Proofs.Concurrency.Seat

/-- At the state `anchored_unplaced` breaks `Nests` at, nothing anchors its begin: `E1` in the Sub-Process's own scope
occurrence. -/
theorem seat_refuses : ¬ AnchoredIn terminating r3 ⟨"E1"⟩ σ := by
  have outside : ilParent terminating ⟨"E1"⟩ = none := rfl
  have shut : ∀ {id}, ilParent terminating id = none → ∀ entry ∈ r3.scopes, entry.id = σ → ¬ Seat.Interior terminating entry id := by
    intro id top entry member named lies
    rcases holders3 entry member with ⟨rooted, _⟩ | rfl
    · exact inner_ne (named.symm.trans rooted)
    · cases lies with
      | root none_ => cases none_
      | top none_ => cases none_
      | inside held parent => rw [top] at parent; cases parent
      | called instance_ => cases instance_
  intro anchored
  cases anchored with
  | here member at_ => rw [occurrences3 _ member] at at_; exact inner_ne at_.symm
  | across member at_ => rw [occurrences3 _ member] at at_; exact inner_ne at_.symm
  | declared member at_ _ lies => exact shut outside _ member at_ lies
  | start _ _ _ _ _ _ parent => rw [outside] at parent; cases parent

end Kernel.Proofs.Concurrency.Equal.Witness
