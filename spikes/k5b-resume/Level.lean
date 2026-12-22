module

public import Kernel.Laws.Step.Nested
public import Kernel.Proofs.Former.PlacedCarry
import all Kernel.Laws.State.Nested
import all Kernel.Laws.IL.Types

/-! Where work that lies apart lies, as one equation beside the placement lane that stands
(`Kernel.Proofs.Former.PlacedLane`): that lane places work in its process, so what is left is its level. -/

@[expose] public section
namespace K5bLevel
open Kernel Kernel.Laws.State
open Kernel.Laws.IL (processAt definitionAt ReferencesPlaced BindsProcess)
open Kernel.Proofs.Former (PlacedLane)

variable {program : Program} {s : State}

/-- The IL level a scope occurrence holds work of: its element's interior, or a process's top level in the root and in a
called root. -/
def level (holder : ScopeOccurrence) : Option ElementId := if holder.calledInstance.isSome then none else holder.element

/-- `id` is on the level `holder` holds, or one below: DC26's Event Sub-Process start. -/
def OnLevel (program : Program) (holder : ScopeOccurrence) (id : ElementId) : Prop :=
  ilParent program id = level holder ∨ ∃ sub, ilParent program id = some sub ∧ ilParent program sub = level holder

/-- A called root runs a process its Call binds. -/
def CalledBinds (program : Program) (s : State) : Prop :=
  ∀ root ∈ s.scopes, root.calledInstance.isSome = true → ∃ call definition data, root.element = some call ∧
    s.slots.instances[root.id]? = some data ∧ data.definition = some definition ∧ BindsProcess program call definition

/-- An element or boundary lies in the process of the element whose interior it lies in. -/
theorem ilParent_process (refs : ReferencesPlaced program) {id sub : ElementId} (parent : ilParent program id = some sub) :
    definitionAt program id = definitionAt program sub := by
  have up : ∀ {element : Element}, element ∈ program.elements → element.header.parent = some sub →
      definitionAt program element.header.id = definitionAt program sub :=
    fun member named => refs.children sub _ (Laws.IL.children_mem member named)
  unfold ilParent at parent
  split at parent
  · rename_i element found
    exact Laws.IL.element?_header found ▸ up (Laws.IL.element?_mem found) parent
  · obtain ⟨⟨host, boundary⟩, found, named⟩ := Option.bind_eq_some_iff.mp parent
    exact (refs.boundaries id host boundary found).trans (up (Laws.IL.boundary?_declared found).1 named)

/-- **The level is what the process leaves open**: work the placement lane places in the holder's process and that is on
the holder's level lies apart there. -/
theorem lies (formed : WellFormed program s) (lane : PlacedLane program s) (binds : CalledBinds program s)
    {holder : ScopeOccurrence} (member : holder ∈ s.scopes) {id : ElementId}
    (process : Kernel.Proofs.Former.PlacedIn program s id holder.id) (level_ : ilParent program id = level holder) :
    (holder.element = none ∧ ilParent program id = none ∧ processAt program id = none) ∨
      (∃ x, holder.element = some x ∧ ilParent program id = some x) ∨
      ∃ call definition, holder.calledInstance.isSome = true ∧ holder.element = some call ∧
        BindsProcess program call definition ∧ (processAt program id).map (·.definition) = some definition := by
  unfold level at level_
  cases called : holder.calledInstance with
  | some name =>
    obtain ⟨call, definition, data, element, found, defined, bound⟩ := binds holder member (by rw [called]; rfl)
    refine .inr (.inr ⟨call, definition, rfl, element, bound, ?_⟩)
    have := process data (by rw [Kernel.Proofs.Former.instanceRoot_called formed member called]; exact found)
    rw [← Laws.IL.definitionAt_processAt, this, defined]
  | none =>
    rw [called] at level_
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at level_
    cases element : holder.element with
    | some x => exact .inr (.inl ⟨x, rfl, level_.trans element⟩)
    | none =>
      refine .inl ⟨rfl, level_.trans element, ?_⟩
      have rooted := (formed.rooted.2.1 holder member).mp ((lane.rootBare holder member).mp element)
      obtain ⟨data, found⟩ := lane.placed.rooted
      have := process data (by rw [rooted, Kernel.Proofs.Former.instanceRoot_root formed]; exact found)
      rw [(lane.rootDefinition _ data found).mp rfl, Laws.IL.definitionAt_processAt] at this
      exact Option.map_eq_none_iff.mp this

/-- **The row's clause from the equation and the lane.** -/
theorem placed (refs : ReferencesPlaced program) (formed : WellFormed program s) (lane : PlacedLane program s)
    (binds : CalledBinds program s) {holder : ScopeOccurrence} (member : holder ∈ s.scopes) {id : ElementId}
    (process : Kernel.Proofs.Former.PlacedIn program s id holder.id) (on : OnLevel program holder id) :
    Kernel.Laws.State.PlacedIn program holder id := by
  have direct : ∀ {id}, Kernel.Proofs.Former.PlacedIn program s id holder.id → ilParent program id = level holder →
      LiesIn program holder id := by
    intro id process level_
    rcases lies formed lane binds member process level_ with ⟨none_, parent, bare⟩ | ⟨x, held, parent⟩ |
        ⟨call, definition, called, held, bound, at_⟩
    · exact .root none_ parent bare
    · exact .inside held parent
    · unfold BindsProcess at bound
      obtain ⟨_, _, _, _, _, known, activity, works, among, same⟩ := bound
      exact .called called held known activity works among (at_.trans (congrArg some same.symm))
  rcases on with level_ | ⟨sub, parent, level_⟩
  · exact .lies (direct process level_)
  · exact .below parent (direct (process.alike (ilParent_process refs parent).symm) level_)

/-- **A neighbour is on the anchor's level**, with no premise about the holder. -/
theorem beside {holder : ScopeOccurrence} {anchor other : ElementId} (on : OnLevel program holder anchor)
    (level_ : ilParent program other = ilParent program anchor) : OnLevel program holder other := by
  unfold OnLevel
  rw [level_]; exact on

end K5bLevel

#print axioms K5bLevel.placed
