module

public import Kernel.Proofs.Concurrency.Bridge
public import Kernel.Laws.IL.Nested
public import Kernel.Laws.State
public import Kernel.Laws.State.Nested

/-! # Proofs: the removal bridge (KD8, T55)

The run-time reading of a region over the scope tree (`RunRemoves`), the `bounded` K5b instantiates `Bridge.Sound` and
`Bridge.ExposedApart` with, and the bridge from it to the IL's `Laws.Flow.Removes` (`removes_of_run`): under
`Laws.State.NestedKey`, a removal a region bounds at run time reaches work of an element, lying where
`Laws.State.PlacedIn` places it, only if the region removes that element in the IL. A removal lies within an anchor: an occurrence of the
region's root, or, for a process level, the instance root running the source's process (`Anchors`); the anchor's own
element is removed only by a region that holds its occurrence, since a self-nested occurrence of it (a Multi-Instance
instance, a compensation handler) lies outside the occurrence whose interior a region that leaves it removes.

The IL's nesting enters as the premise `Laws.IL.ILNested`, which every admitted program satisfies
(`Kernel.Laws.AdmissionRegistry.ilNested_of_admit`). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Removal

open Kernel Kernel.Laws.Flow Kernel.Laws.State Kernel.Proofs.Concurrency.Bridge
open Kernel.Laws.IL (ILNested)

/-- The Call `call` binds only the process `source` belongs to. -/
inductive CallBinds (program : Program) (source : Element) (call : ElementId) : Prop where
  | intro {callElement : Element} {header : Header} {payload : ActivityPayload} {work : CallWork} :
      program.element? call = some callElement → callElement.activity? = some (header, payload) →
      payload.work.call? = some work →
      (∀ bound ∈ program.calledProcessFor program.options.calledElementResolution
        (program.caller callElement.header) work,
        (program.processOf source.header).map (·.definition) = some bound.definition) →
      CallBinds program source call

/-- The scope occurrence `anchor` may hold a run-time removal of `region`: an occurrence of the region's root, which is a
Scope unless the region holds the root's own occurrence; for a process level, the root, or a called root whose Call
binds only the source's process. -/
inductive Anchors (program : Program) (region : Region) (anchor : ScopeOccurrence) : Prop where
  | root {root : ElementId} {element : Element} : region.root = some root → anchor.element = some root →
      program.element? root = some element → (region.inclusive = false → element.scope?.isSome = true) →
      Anchors program region anchor
  | level {source : Element} : region.root = none → region.inclusive = false →
      program.element? region.source = some source → (anchor.element = none → program.processOf source.header = none) →
      (∀ call, anchor.element = some call → CallBinds program source call) → Anchors program region anchor

/-- `place` lies within `anchor`, an anchor of `region`, and is the anchor's own element only in a region that holds
it. -/
structure AnchoredAt (program : Program) (s : State) (region : Region) (place : Place) (anchor : ScopeOccurrence) :
    Prop where
  member : anchor ∈ s.scopes
  anchors : Anchors program region anchor
  within : Laws.State.Within s place.scope anchor.id
  own : anchor.element = some place.element → region.inclusive = true

/-- **The run-time reading of `region` at `s`** (`Bridge.Sound`'s `bounded`): every place `removed` removes is the
root's own occurrence of a region that holds it, or lies within an anchor of the region (`AnchoredAt`); or the region
is the whole instance. -/
def RunRemoves (program : Program) (s : State) (region : Region) (removed : Place → Prop) : Prop :=
  region.everything = true ∨ ∀ place, removed place →
    (region.inclusive = true ∧ region.root = some place.element) ∨ ∃ anchor, AnchoredAt program s region place anchor

/-- An Activity's identifier is no Scope's. -/
theorem not_scope_of_activity {program : Program} (il : ILNested program) {id : ElementId} {element scope : Element}
    {header : Header} {payload : ActivityPayload} (found : program.element? id = some element)
    (activity : element.activity? = some (header, payload)) (scopeFound : program.element? id = some scope)
    (scopeOk : scope.scope?.isSome = true) : False := by
  rw [found] at scopeFound
  cases scopeFound
  rw [il.activityUnscoped element (by simp [activity])] at scopeOk
  cases scopeOk

/-- What a region removes, it removes with every child. -/
theorem removes_child {program : Program} (il : ILNested program) {region : Region} {x id : ElementId}
    {element : Element} (found : program.element? id = some element) (parent : element.header.parent = some x)
    (removes : Removes program region x) : Removes program region id := by
  cases removes with
  | everything all => exact .everything all
  | host rooted inclusive here => exact .inside rooted found here (.parent found parent)
  | inside rooted _ root within => exact .inside rooted found root (.trans (.parent found parent) within)
  | level rooted source here same =>
    exact .level rooted source found (by rw [il.processes id element x _ found parent here]; exact same)
  | called here process member calls call =>
    exact .called found (by rw [il.processes id element x _ found parent here]; exact process) member calls call

/-- An element of a process, by its definition, belongs to that process. -/
theorem process_at {program : Program} {id : ElementId} {element : Element} {bound : CalledProcess}
    (here : program.element? id = some element) (at_ : (Laws.IL.processAt program id).map (·.definition) = some bound.definition) :
    ∃ process, program.processOf element.header = some process ∧ bound.definition = process.definition := by
  unfold Laws.IL.processAt at at_
  rw [here] at at_
  obtain ⟨process, found, same⟩ := Option.map_eq_some_iff.mp at_
  exact ⟨process, found, same.symm⟩

/-- `callElement` calls `process`. -/
theorem calls_of {program : Program} {callElement : Element} {header : Header} {payload : ActivityPayload}
    {work : CallWork} {process bound : CalledProcess} (activity : callElement.activity? = some (header, payload))
    (works : payload.work.call? = some work)
    (bound_mem : bound ∈ program.calledProcessFor program.options.calledElementResolution
      (program.caller callElement.header) work) (same : bound.definition = process.definition) :
    Calls program callElement process :=
  ⟨header, payload, work, ⟨activity, works, ⟨bound, bound_mem, same⟩⟩⟩

/-- Every element whose work may lie in `holder` is one `region` removes, but `anchor`'s own element in a region that
leaves the anchor's occurrence. -/
def Covered (program : Program) (region : Region) (anchor holder : ScopeOccurrence) : Prop :=
  ∀ id, LiesIn program holder id → (program.element? id).isSome = true →
    Removes program region id ∨ (region.inclusive = false ∧ anchor.element = some id)

/-- A process-level region removes work in a process the anchor's Call binds. -/
theorem levelOf_call {program : Program} {region : Region} {source : Element} {call id : ElementId}
    (rooted : region.root = none) (sourced : program.element? region.source = some source)
    (binds : CallBinds program source call) {callElement element : Element} {header : Header}
    {payload : ActivityPayload} {work : CallWork} {process bound : CalledProcess}
    (found : program.element? call = some callElement) (activity : callElement.activity? = some (header, payload))
    (works : payload.work.call? = some work)
    (bound_mem : bound ∈ program.calledProcessFor program.options.calledElementResolution
      (program.caller callElement.header) work) (same : bound.definition = process.definition)
    (here : program.element? id = some element) (processOf : program.processOf element.header = some process) :
    Removes program region id := by
  cases binds with
  | intro found' activity' works' level =>
    rw [found] at found'
    cases found'
    rw [activity] at activity'
    cases activity'
    rw [works] at works'
    cases works'
    exact .level rooted sourced here (by rw [level bound bound_mem, processOf, Option.map_some, same])

/-- The anchor of a removal covers itself. -/
theorem covered_anchor {program : Program} (il : ILNested program) {region : Region} {anchor : ScopeOccurrence}
    (anchors : Anchors program region anchor) : Covered program region anchor anchor := by
  intro id lies known
  obtain ⟨element, here⟩ := Option.isSome_iff_exists.mp known
  cases anchors with
  | root rooted named rootFound scopeOk =>
    cases lies with
    | root none_ _ _ => rw [named] at none_; cases none_
    | top none_ _ => rw [named] at none_; cases none_
    | inside named' parent =>
      rw [named] at named'
      cases named'
      rw [ilParent_of_element here] at parent
      exact .inl (.inside rooted here rootFound (.parent here parent))
    | self self _ =>
      rw [named] at self
      cases self
      cases inclusive : region.inclusive
      · exact .inr ⟨rfl, named⟩
      · exact .inl (.host rooted inclusive here)
    | called _ named' found activity works bound_mem at_ =>
      obtain ⟨_, processOf, same⟩ := process_at here at_
      rw [named] at named'
      cases named'
      cases inclusive : region.inclusive
      · exact (not_scope_of_activity il found activity rootFound (scopeOk inclusive)).elim
      · exact .inl (.called here processOf (Laws.IL.element?_mem found) (calls_of activity works bound_mem same)
          (by rw [Laws.IL.element?_header found]; exact .host rooted inclusive found))
  | level rooted inclusive sourced atRoot calls =>
    cases lies with
    | root none_ _ top => exact .inl (.level rooted sourced here (by rw [atRoot none_, ← Laws.IL.processAt_element here, top]))
    | top none_ found =>
      obtain ⟨start, member, named⟩ := found
      exact .inl (.level rooted sourced here (by rw [atRoot none_, il.tops start member element (named ▸ here)]))
    | inside named parent =>
      cases calls _ named with
      | intro found activity _ _ =>
        rw [ilParent_of_element here] at parent
        obtain ⟨scope, scopeFound, scopeOk⟩ := il.parentsScoped element (Laws.IL.element?_mem here) _ parent
        exact (not_scope_of_activity il found activity scopeFound scopeOk).elim
    | self self _ => exact .inr ⟨inclusive, self⟩
    | called _ named found activity works bound_mem at_ =>
      obtain ⟨_, processOf, same⟩ := process_at here at_
      exact .inl (levelOf_call rooted sourced (calls _ named) found activity works bound_mem same here processOf)

/-- **What `PlacedIn` places in a covered scope occurrence the region removes**, but the anchor's own element in a
region that leaves the anchor's occurrence: one IL level below what lies there, the region removes the work with its
parent, or the anchor is an occurrence of that parent, a Scope, which a region holding it removes inside. -/
theorem covered_placed {program : Program} (il : ILNested program) {region : Region} {anchor holder : ScopeOccurrence}
    (anchors : Anchors program region anchor) (covered : Covered program region anchor holder) {id : ElementId}
    (placed : PlacedIn program holder id) (known : (program.element? id).isSome = true) :
    Removes program region id ∨ (region.inclusive = false ∧ anchor.element = some id) := by
  cases placed with
  | lies lies => exact covered id lies known
  | below parent lies =>
    obtain ⟨element, here⟩ := Option.isSome_iff_exists.mp known
    rw [ilParent_of_element here] at parent
    obtain ⟨scope, scopeFound, scopeOk⟩ := il.parentsScoped element (Laws.IL.element?_mem here) _ parent
    rcases covered _ lies (by rw [scopeFound]; rfl) with removes | ⟨_, named⟩
    · exact .inl (removes_child il here parent removes)
    · cases anchors with
      | root rooted namedRoot rootFound _ =>
        rw [named] at namedRoot
        cases namedRoot
        exact .inl (.inside rooted here rootFound (.parent here parent))
      | level _ _ _ _ calls =>
        cases calls _ named with
        | intro found activity _ _ => exact (not_scope_of_activity il found activity scopeFound scopeOk).elim

/-- The element a scope occurrence was entered for is one the program declares wherever a declared element's work lies
there: that work's parent, that work's own element or a Call. So no entry owes it. -/
theorem entered_known {program : Program} (il : ILNested program) {child : ScopeOccurrence} {entered id : ElementId}
    (named : child.element = some entered) (lies : LiesIn program child id) (known : (program.element? id).isSome = true) :
    (program.element? entered).isSome = true := by
  obtain ⟨element, here⟩ := Option.isSome_iff_exists.mp known
  cases lies with
  | root none_ _ _ => rw [named] at none_; cases none_
  | top none_ _ => rw [named] at none_; cases none_
  | inside named' parent =>
    rw [named] at named'; cases named'
    rw [ilParent_of_element here] at parent
    obtain ⟨scope, scopeFound, _⟩ := il.parentsScoped element (Laws.IL.element?_mem here) _ parent
    rw [scopeFound]; rfl
  | self self _ => rw [named] at self; cases self; exact known
  | called _ named' found _ _ _ _ => rw [named] at named'; cases named'; rw [found]; rfl

/-- A scope occurrence entered under a covered one is covered. -/
theorem covered_child {program : Program} (il : ILNested program) {region : Region}
    {anchor holder child : ScopeOccurrence} (anchors : Anchors program region anchor)
    (covered : Covered program region anchor holder) (enters : EnteredUnder program holder child) :
    Covered program region anchor child := by
  cases enters with
  | intro named placed =>
  intro id lies' known
  obtain ⟨element, here⟩ := Option.isSome_iff_exists.mp known
  have knownC := entered_known il named lies' known
  have outer := covered_placed il anchors covered placed knownC
  cases lies' with
  | root none_ _ _ => rw [named] at none_; cases none_
  | top none_ _ => rw [named] at none_; cases none_
  | inside named' parent =>
    rw [named] at named'
    cases named'
    rw [ilParent_of_element here] at parent
    rcases outer with removes | ⟨_, anchored⟩
    · exact .inl (removes_child il here parent removes)
    · cases anchors with
      | root rooted namedRoot rootFound _ =>
        rw [anchored] at namedRoot
        cases namedRoot
        exact .inl (.inside rooted here rootFound (.parent here parent))
      | level _ _ _ _ calls =>
        cases calls _ anchored with
        | intro found activity _ _ =>
          obtain ⟨scope, scopeFound, scopeOk⟩ := il.parentsScoped element (Laws.IL.element?_mem here) _ parent
          exact (not_scope_of_activity il found activity scopeFound scopeOk).elim
  | self self _ =>
    rw [named] at self
    cases self
    exact outer
  | called _ named' found activity works bound_mem at_ =>
    obtain ⟨_, processOf, same⟩ := process_at here at_
    rw [named] at named'
    cases named'
    rcases outer with removes | ⟨inclusive, anchored⟩
    · exact .inl (.called here processOf (Laws.IL.element?_mem found) (calls_of activity works bound_mem same)
        (by rw [Laws.IL.element?_header found]; exact removes))
    · cases anchors with
      | root _ namedRoot rootFound scopeOk =>
        rw [anchored] at namedRoot
        cases namedRoot
        exact (not_scope_of_activity il found activity rootFound (scopeOk inclusive)).elim
      | level rooted _ sourced _ calls =>
        exact .inl (levelOf_call rooted sourced (calls _ anchored) found activity works bound_mem same here processOf)

/-- A scope occurrence within a standing one stands. -/
theorem within_held {s : State} {inner outer : ScopeOccurrenceId} (within : Laws.State.Within s inner outer)
    {anchor : ScopeOccurrence} (member : anchor ∈ s.scopes) (at_ : outer = anchor.id) :
    ∃ up ∈ s.scopes, up.id = inner := by
  cases within with
  | refl => exact ⟨anchor, member, at_.symm⟩
  | parent child _ _ inside _ _ => exact ⟨child, inside, rfl⟩

/-- Every scope occurrence within the anchor is covered. -/
theorem covered_within {program : Program} (il : ILNested program) {s : State} (nested : NestedKey program s)
    (distinct : Distinct s) {region : Region} {anchor : ScopeOccurrence} (member : anchor ∈ s.scopes)
    (anchors : Anchors program region anchor) {inner outer : ScopeOccurrenceId} (within : Laws.State.Within s inner outer)
    (at_ : outer = anchor.id) : ∀ holder ∈ s.scopes, holder.id = inner → Covered program region anchor holder := by
  induction within with
  | refl scope =>
    intro holder held same
    have := scope_unique distinct held member (same.trans at_)
    subst this
    exact covered_anchor il anchors
  | parent child parent outer _ link upWithin ih =>
    intro holder held same
    obtain ⟨up, upHeld, upId⟩ := within_held upWithin member at_
    have linked : holder.parent = some up.id := by
      simp only [ScopeOccurrence.parent] at link ⊢
      rw [same, upId]; exact link
    exact covered_child il anchors (ih at_ up upHeld upId) (nested holder held up upHeld linked)

/-- **The removal bridge** (T55): under `NestedKey`, a removal a region bounds at run time reaches work of an element,
lying in its scope occurrence where `PlacedIn` places it, only if the region removes that element in the IL. One IL
level below what lies in the scope occurrence (DC26's reserved Event Sub-Process start), the region removes the work
with its parent, or the anchor is an occurrence of that parent, a Scope, which a region holding it removes inside. -/
theorem removes_of_run {program : Program} (il : ILNested program) {s : State} (nested : NestedKey program s)
    (distinct : Distinct s) {region : Region} {removed : Place → Prop} (bounded : RunRemoves program s region removed)
    {place : Place} {holder : ScopeOccurrence} (held : holder ∈ s.scopes) (at_ : holder.id = place.scope)
    (placed : PlacedIn program holder place.element) (known : (program.element? place.element).isSome = true)
    (reached : removed place) : Removes program region place.element := by
  rcases bounded with everything | within
  · exact .everything everything
  obtain ⟨element, here⟩ := Option.isSome_iff_exists.mp known
  rcases within place reached with ⟨inclusive, rooted⟩ | ⟨anchor, anchored⟩
  · exact .host rooted inclusive here
  have covered := covered_within il nested distinct anchored.member anchored.anchors anchored.within rfl holder held at_
  rcases covered_placed il anchored.anchors covered placed known with removes | ⟨inclusive, named⟩
  · exact removes
  · rw [anchored.own named] at inclusive
    cases inclusive

end Kernel.Proofs.Concurrency.Removal
