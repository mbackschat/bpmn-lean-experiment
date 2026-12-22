module

public import Kernel.Laws.Step.Nested
public import Kernel.Laws.IL.Placed
import all Kernel.Laws.State.Nested
import all Kernel.Laws.IL.Types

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

/-- Work of `id` lies in `holder` otherwise than by `holder` being of its own element: what `LiesIn` admits but `self`. -/
inductive LiesApart (program : Program) (holder : ScopeOccurrence) (id : ElementId) : Prop where
  | root : holder.element = none → ilParent program id = none → processAt program id = none → LiesApart program holder id
  | inside {x : ElementId} : holder.element = some x → ilParent program id = some x → LiesApart program holder id
  | called {call : ElementId} {definition : DefinitionRef} : holder.calledInstance.isSome = true →
      holder.element = some call → Laws.IL.BindsProcess program call definition →
      (processAt program id).map (·.definition) = some definition → LiesApart program holder id

/-- `PlacedIn` without the scope occurrence of the work's own element: where work that continues by its flows lies. -/
inductive PlacedApart (program : Program) (holder : ScopeOccurrence) (id : ElementId) : Prop where
  | lies : LiesApart program holder id → PlacedApart program holder id
  | below {sub : ElementId} : ilParent program id = some sub → LiesApart program holder sub → PlacedApart program holder id

/-- **A sideways link keeps the place** of work that lies apart, with no premise about the holder. -/
theorem beside_apart {holder : ScopeOccurrence} {anchor other : ElementId} (placed : PlacedApart program holder anchor)
    (beside : Beside program anchor other) : PlacedApart program holder other := by
  have process : ∀ {p}, (processAt program anchor).map (·.definition) = p → (processAt program other).map (·.definition) = p :=
    fun same => beside.process.trans same
  cases placed with
  | below parent lies => exact .below (beside.level.trans parent) lies
  | lies lies =>
    refine .lies ?_
    cases lies with
    | root none_ parent bare =>
      exact .root none_ (beside.level.trans parent) (Option.map_eq_none_iff.mp (process (by rw [bare]; rfl)))
    | inside held parent => exact .inside held (beside.level.trans parent)
    | called called held binds at_ => exact .called called held binds (process at_)

/-- What lies apart lies where the row asks. -/
theorem LiesApart.lies {holder : ScopeOccurrence} {id : ElementId} (apart : LiesApart program holder id) :
    LiesIn program holder id := by
  cases apart with
  | root none_ parent bare => exact .root none_ parent bare
  | inside held parent => exact .inside held parent
  | called called held binds at_ =>
    unfold Laws.IL.BindsProcess at binds
    obtain ⟨_, _, _, _, _, known, activity, works, among, same⟩ := binds
    exact .called called held known activity works among (at_.trans (congrArg some same.symm))

theorem PlacedApart.placed {holder : ScopeOccurrence} {id : ElementId} (apart : PlacedApart program holder id) :
    PlacedIn program holder id := by
  cases apart with
  | lies lies => exact .lies lies.lies
  | below parent lies => exact .below parent lies.lies

/-- **The row splits exactly**: placed work lies apart, or in a scope occurrence of its own element. -/
theorem placed_apart {holder : ScopeOccurrence} {id : ElementId}
    (tops : ∀ top ∈ program.children none, processAt program top.header.id = none ∧ ilParent program top.header.id = none)
    (placed : PlacedIn program holder id) : PlacedApart program holder id ∨ (holder.element = some id ∧ holder.calledInstance.isSome = false) := by
  have split : ∀ {id}, LiesIn program holder id →
      LiesApart program holder id ∨ (holder.element = some id ∧ holder.calledInstance.isSome = false) := by
    intro id lies
    cases lies with
    | root none_ parent bare => exact .inl (.root none_ parent bare)
    | top none_ top => obtain ⟨start, member, rfl⟩ := top; exact .inl (.root none_ (tops start member).2 (tops start member).1)
    | inside held parent => exact .inl (.inside held parent)
    | self self uncalled => exact .inr ⟨self, uncalled⟩
    | called called held known activity works among at_ =>
      exact .inl (.called called held (.of_activity known activity works among) at_)
  cases placed with
  | lies lies => exact (split lies).imp .lies fun self => self
  | below parent lies => exact .inl ((split lies).elim (.below parent) fun self => .lies (.inside self.1 parent))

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
theorem instance_placed {holder : ScopeOccurrence} {id : ElementId} (entered : holder.element = some id)
    (uncalled : holder.calledInstance.isSome = false) : PlacedIn program holder id := .lies (.self entered uncalled)

end K5bPlacement

#print axioms K5bPlacement.declared_placed
#print axioms K5bPlacement.beside_apart
#print axioms K5bPlacement.placed_apart
