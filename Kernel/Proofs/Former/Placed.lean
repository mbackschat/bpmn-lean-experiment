module

public import Kernel.State
public import Kernel.Laws.IL.Placed

/-! # Proofs: the former lanes, placement (P7)

Every occurrence runs an element of the process its instance runs: the process instance runs the root process, and a
called instance the process its Call bound, which its root's `FeatureSlots.instances` entry records (`Placed`). It is
the fact `Kernel.Proofs.Former.Calls` reads to keep two Calls of one instance with one authored identifier one element.

The model premise is that the program's references stay in one process (`Kernel.Laws.IL.ReferencesPlaced`), which
admission's reference and Scope membership checks establish of every admitted program
(`Kernel.Laws.AdmissionRegistry.referencesPlaced_of_admit`). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Former

open Kernel
open Kernel.Laws.IL (definitionAt)

/-- Every occurrence runs an element of the process its instance runs. Each instance root, `State.root` and every
called root, has a `FeatureSlots.instances` entry, and every occurrence's element or boundary belongs to the process
(`definitionAt`) each entry of its scope occurrence's instance root records: `none` on both sides for the root process,
whose entry `State.initial` makes without a definition, and the definition its Call bound for a called instance
(`State.enterCalled`). -/
structure Placed (program : Program) (s : State) : Prop where
  rooted : ∃ data, s.slots.instances[State.root]? = some data
  entered : ∀ root ∈ s.scopes, root.calledInstance.isSome → ∃ data, s.slots.instances[root.id]? = some data
  occurrences : ∀ occurrence ∈ s.occurrences, ∀ data, s.slots.instances[s.instanceRoot occurrence.scope]? = some data →
    definitionAt program occurrence.element = data.definition

end Kernel.Proofs.Former
