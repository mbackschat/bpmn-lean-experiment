module

public import Kernel.Laws.Step.Nested
public import Kernel.Laws.IL.Placed
import all Kernel.Laws.State.Nested

/-! The price sample: from what anchors queued work to where the row places it, one lemma per shape a producer makes. -/

@[expose] public section
namespace K5bPlacement
open Kernel Kernel.Laws.State
open Kernel.Laws.IL (processAt definitionAt ReferencesPlaced)

variable {program : Program}

/-- Every element is found under its own identifier (`Laws.AdmissionRegistry.canonical_of_admit`). -/
def Canonical (program : Program) : Prop := ∀ element ∈ program.elements, program.element? element.header.id = some element

/-- A called root runs a process its Call binds: `Feature.Work.invoke` enters the root under the process it read there. -/
def CalledBound (program : Program) (s : State) : Prop :=
  ∀ root ∈ s.scopes, root.calledInstance.isSome = true → ∀ data definition, s.slots.instances[root.id]? = some data →
    data.definition = some definition → ∃ call callElement header payload work bound, root.element = some call ∧
      program.element? call = some callElement ∧ callElement.activity? = some (header, payload) ∧
      payload.work.call? = some work ∧ bound ∈ program.calledProcessFor program.options.calledElementResolution
        (program.caller callElement.header) work ∧ bound.definition = definition

/-- **What a scope occurrence declares lies there**: the child of an entered Scope, a root start, a called process's top
level, an Event Sub-Process beside its start (`StartsPlaced`). -/
theorem declared_placed (canonical : Canonical program) (refs : ReferencesPlaced program) {s : State}
    (formed : WellFormed program s) (bound : CalledBound program s) {scope : ScopeOccurrenceId} {child : Element}
    (inside : child ∈ s.childrenOf program scope) : PlacedAt program s scope child.header.id := by
  intro holder member named
  have found := scopeOf?_of_mem formed.distinct.scopesKeyed member
  rw [named] at found
  rcases childrenOf_cases inside with ⟨entry, looked, called, data, dataFound, definition, defined, process, processFound, top⟩ |
      ⟨_, children⟩
  · rw [found] at looked; cases looked
    obtain ⟨call, callElement, header, payload, work, chosen, element, known, activity, works, among, same⟩ :=
      bound holder member called data definition (named ▸ dataFound) defined
    refine .lies (.called called element known activity works among ?_)
    have at_ := refs.processChildren process (List.mem_of_find?_eq_some processFound) child top
    have defined : process.definition = definition := by simpa using List.find?_some processFound
    rw [← Laws.IL.definitionAt_processAt, at_, defined, same]
  · rw [found, Option.bind_some] at children
    cases element : holder.element with
    | none => rw [element] at children; exact .lies (.top element ⟨child, children, rfl⟩)
    | some x =>
      rw [element] at children
      refine .lies (.inside element ?_)
      rw [ilParent_of_element (canonical child (Laws.IL.mem_children children))]
      exact Laws.IL.children_parent children

/-- `other` stands beside `anchor`: on one IL level of one process, as a host's boundary and a flow's target do. -/
structure Beside (program : Program) (anchor other : ElementId) : Prop where
  level : ilParent program other = ilParent program anchor
  process : (processAt program other).map (·.definition) = (processAt program anchor).map (·.definition)

/-- **A sideways link keeps the place, but for work that lies in a scope occurrence of its own element**: an instance in
its iteration, whose boundaries and flows are its body's. -/
theorem beside_placed {holder : ScopeOccurrence} {anchor other : ElementId} (placed : PlacedIn program holder anchor)
    (known : (program.element? anchor).isSome = true) (tops : ∀ top ∈ program.children none, processAt program top.header.id = none ∧
      ilParent program top.header.id = none)
    (apart : holder.element ≠ some anchor) (beside : Beside program anchor other) : PlacedIn program holder other := by
  have bare : processAt program anchor = none → ∀ element, program.element? other = some element → program.processOf element.header = none := by
    intro none_ element found
    rw [← Laws.IL.processAt_element found]
    have := beside.process
    rw [none_, Option.map_none, Option.map_eq_none_iff] at this
    exact this
  obtain ⟨element, found⟩ := Option.isSome_iff_exists.mp known
  cases placed with
  | below parent lies => exact .below (beside.level.trans parent) lies
  | lies lies =>
    refine .lies ?_
    cases lies with
    | root none_ parent process =>
      exact .root none_ (beside.level.trans parent) (bare ((Laws.IL.processAt_element found).trans (process element found)))
    | top none_ top =>
      obtain ⟨start, member, rfl⟩ := top
      exact .root none_ (beside.level.trans (tops start member).2) (bare (tops start member).1)
    | inside held parent => exact .inside held (beside.level.trans parent)
    | self self => exact (apart self).elim
    | called called held callFound activity works among at_ =>
      exact .called called held callFound activity works among (beside.process.trans at_)

/-- A boundary stands beside its host. -/
theorem boundary_beside {id : ElementId} {host : Element} {boundary : Boundary} (canonical : Canonical program)
    (found : program.boundary? id = some (host, boundary)) (member : host ∈ program.elements)
    (apart : program.element? id = none) : Beside program host.header.id id where
  level := by
    rw [ilParent_of_element (canonical host member)]
    simp only [ilParent, apart, found, Option.bind_some]
  process := by
    rw [Laws.IL.processAt_element (canonical host member)]
    simp only [processAt, apart, found, Option.map_none, Option.orElse_none, Option.map_some, Option.bind_some]

/-- A flow's target stands beside its source: one level (`Laws.Admission.Flow`'s reference check) of one process. -/
theorem target_beside {source target : ElementId} {sourceElement targetElement : Element}
    (from_ : program.element? source = some sourceElement) (to_ : program.element? target = some targetElement)
    (level : targetElement.header.parent = sourceElement.header.parent)
    (process : definitionAt program target = definitionAt program source) : Beside program source target where
  level := by rw [ilParent_of_element from_, ilParent_of_element to_, level]
  process := by rw [← Laws.IL.definitionAt_processAt, ← Laws.IL.definitionAt_processAt]; exact process

/-- An iteration is entered for the element its body's scope occurrence was, and lies there, as its instance does in it. -/
theorem instance_placed {holder : ScopeOccurrence} {id : ElementId} (entered : holder.element = some id) :
    PlacedIn program holder id := .lies (.self entered)

end K5bPlacement

#print axioms K5bPlacement.declared_placed
#print axioms K5bPlacement.beside_placed
