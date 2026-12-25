module

public import Raised
import all Raised
import all Kernel.Feature.Propagation
import all Kernel.Feature.MultiInstance
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.Proofs.Concurrency.Absence
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.State.Token
import all Kernel.State.Removal
import all Kernel.State.Busy
import all Kernel.State.Draft
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Stale
import all Kernel.Step.Outputs
import all Kernel.Step.Release
import all Kernel.Registry
import all Kernel.Feature.Flow
import all Kernel.Feature.Data
import all Kernel.Feature.Compensation
import all Kernel.Feature.Subscriptions
import all Kernel.Laws.Step
import all Kernel.Step.Finish
import all Kernel.State.Tree
import all Kernel.Feature.Scopes
import all Kernel.Laws.Hooks

/-! # Spike (K5b, sixth pilot): writes no admitted program makes

Three writing kinds of the count have no member under the options admission leaves an order-invariant profile (`Wired.options`): the raise that writes and the
loop that writes its counters. Each is stated of the function that would write. -/

@[expose] public section

namespace K5bVoids

open Kernel Kernel.Feature.Propagation
open K5bAccuracy (Wired)

local instance waitsVoids : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s : State}

/-- **A raise writes nothing**: what catches it names no variable, and the outputs of what it leaves are not mapped, a Call's among them. -/
theorem raise_writes_nothing (wired : Wired ctx) :
    (∀ element, ∀ boundary ∈ boundariesOf ctx element, ∀ raised caught, ctx.catches raised boundary.subscription.trigger = some caught → caught.writes = []) ∧
      (∀ state occurrence, ∀ start ∈ eventSubProcesses ctx state occurrence, ∀ raised caught, ctx.catches raised start.2.1.trigger = some caught → caught.writes = []) ∧
      (∀ occurrence parent, interruptedOutputs ctx occurrence parent s = .ok s) ∧
      ∀ hooks origin catches occurrence, passCallOutputs hooks ctx origin catches occurrence s = .ok s :=
  have raises := wired.raises
  ⟨fun element boundary inside => (raises.boundaries element boundary inside).2, raises.starts, fun occurrence parent => by unfold interruptedOutputs; rw [raises.unmapped],
    fun hooks origin catches occurrence => by unfold passCallOutputs; rw [raises.uncalled]⟩

/-- **A loop writes no counters.** -/
theorem loop_counts_nothing (wired : Wired ctx) (counts : List (String × Nat)) : Feature.MultiInstance.counterLocals ctx counts = [] := by
  unfold Feature.MultiInstance.counterLocals
  rw [wired.options]
  rfl

end K5bVoids

#print axioms K5bVoids.raise_writes_nothing
#print axioms K5bVoids.loop_counts_nothing
