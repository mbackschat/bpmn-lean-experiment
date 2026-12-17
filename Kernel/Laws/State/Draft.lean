module

public import Kernel.State.Draft
import all Kernel.State.Draft

/-! # Laws of the kernel state: the draft

What a micro-step's journal entry holds of its draft (`Draft.transition`), as far as a law reads it: the occurrences it
began and ended. The builder stays closed to every other module, so a fact the journal gains changes no statement that
does not read it. Nothing executable imports this module.
-/

public section

namespace Kernel.Laws.State

open Kernel

variable (draft : Draft) (cause : Cause) (element : Option ElementId) (owner : ScopeOccurrenceId)

@[simp] theorem transition_started : (draft.transition cause element owner).started = draft.started := by
  unfold Draft.transition; rfl

@[simp] theorem transition_ended : (draft.transition cause element owner).ended = draft.ended := by
  unfold Draft.transition; rfl

end Kernel.Laws.State
