module

public import Kernel.State

/-! # Laws of the kernel state: the scope tree follows the IL nesting (DC17)

The scope tree's agreement with the IL nesting that the diamond's `withdraws` bridge reads
(`Kernel.Proofs.Concurrency.Removal`): every scope occurrence below another was entered for an element whose work lies
in its parent's (`NestedKey`). Where work of an element may lie (`LiesIn`) is wider than the IL parent, because the
scope tree nests an element in itself and crosses processes: a Multi-Instance body's instance scope occurrences are
entered with the body's element under the body's (`Feature.MultiInstance.beginInstances`), a compensation handler is
begun inside a context scope occurrence of its own element (`Feature.Compensation.beginHandler`), and a called root
carries its Call's element while it holds the top level of a process the Call binds (`State.enterCalled`). Nothing
executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

open Kernel

/-- The IL element whose interior `id` lies in: an element's parent, a boundary's host's parent; `none` at a process's
top level. -/
def ilParent (program : Program) (id : ElementId) : Option ElementId :=
  match program.element? id with
  | some element => element.header.parent
  | none => (program.boundary? id).bind fun found => found.1.header.parent

theorem ilParent_of_element {program : Program} {id : ElementId} {element : Element}
    (found : program.element? id = some element) : ilParent program id = element.header.parent := by
  simp only [ilParent, found]

/-- Work of the element or boundary `id` may lie in `holder`: at the root process's top level in the root, inside the
holder's element, as the holder's own element (an instance in its body's scope occurrence, a handler in its context),
or, in a called root, in a process its Call binds. -/
inductive LiesIn (program : Program) (holder : ScopeOccurrence) (id : ElementId) : Prop where
  | root : holder.element = none → ilParent program id = none →
      (∀ element, program.element? id = some element → program.processOf element.header = none) → LiesIn program holder id
  | inside {x : ElementId} : holder.element = some x → ilParent program id = some x → LiesIn program holder id
  | self : holder.element = some id → LiesIn program holder id
  | called {call : ElementId} {callElement element : Element} {header : Header} {payload : ActivityPayload}
      {work : CallWork} {process bound : CalledProcess} : holder.calledInstance.isSome = true →
      holder.element = some call → program.element? call = some callElement →
      callElement.activity? = some (header, payload) → payload.work.call? = some work →
      program.element? id = some element → program.processOf element.header = some process →
      bound ∈ program.calledProcessFor program.options.calledElementResolution
        (program.callerDeployment callElement.header) work →
      bound.definition = process.definition → LiesIn program holder id

/-- `child` was entered under `holder` for an element of the program whose work lies in `holder`. -/
inductive Enters (program : Program) (holder child : ScopeOccurrence) : Prop where
  | intro {id : ElementId} : child.element = some id → (program.element? id).isSome = true → LiesIn program holder id →
      Enters program holder child

/-- **`NestedKey`**: every scope occurrence below another was entered for an element of the program whose work lies in
its parent's, which stands. -/
def NestedKey (program : Program) (s : State) : Prop :=
  ∀ child ∈ s.scopes, ∀ parent, child.parent = some parent →
    ∃ holder, holder ∈ s.scopes ∧ holder.id = parent ∧ Enters program holder child

end Kernel.Laws.State
