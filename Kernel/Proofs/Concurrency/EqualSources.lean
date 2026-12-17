module

public import Kernel.Proofs.Concurrency.EqualSeat
public import Kernel.Laws.Step.Begin
public import Kernel.Laws.Subscriptions
import all Kernel.Step.Begin

/-! # Spike: an anchor that says where its work lies

`Laws.Flow.Anchored` links work to an anchor by one IL reference and forgets whether the anchor's scope occurrence was
entered for the anchor itself or around it. Here a reference that leaves the anchor (a boundary, a flow's target) starts
from an occurrence that leaves by its flows (`Outward`), which lies at the level its scope occurrence opens, never from an
instance or a handler in its own context. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Seat

open Kernel Kernel.Laws.Flow Kernel.Laws.State Kernel.Proofs.Concurrency.Bridge

/-- A begun occurrence that leaves by its flows: no instance of a Multi-Instance body and no compensation handler. -/
def Outward (occurrence : Occurrence) : Prop :=
  occurrence.begun = true ∧ occurrence.continuation.body? = none ∧ occurrence.continuation.home? = none

/-- A reference from `anchor` to an element beside it: a boundary its envelope declares, or the target of a flow it lists. -/
inductive Across (program : Program) (anchor : ElementId) : ElementId → Prop where
  | boundary {host : Element} {envelope : Envelope} {boundary : Boundary} : program.element? anchor = some host →
      host.envelope? = some envelope → boundary ∈ envelope.boundaries → Across program anchor boundary.id
  | flow {flow : FlowId} {target : ElementId} : Lists program anchor flow → program.target? flow = some target →
      Across program anchor target

/-- What admission keeps of the references beside an element (`Laws.IL.ReferencesPlaced`, with the parent). -/
structure ILBeside (program : Program) : Prop where
  canonical : ∀ element ∈ program.elements, program.element? element.header.id = some element
  tops : ∀ top ∈ program.children none, program.processOf top.header = none
  across : ∀ anchor id, Across program anchor id → ∀ from_, Owner program anchor from_ → ∃ to, Owner program id to ∧
    to.header.parent = from_.header.parent ∧ program.processOf to.header = program.processOf from_.header

theorem Owner.unique {program : Program} {id : ElementId} {one other : Element} (first : Owner program id one)
    (second : Owner program id other) : one = other := by
  rcases first with found | ⟨none_, boundary, found⟩
  · exact (second.of_element found).symm
  · rcases second with found' | ⟨_, boundary', found'⟩
    · rw [none_] at found'; cases found'
    · rw [found] at found'; cases found'; rfl

theorem Owner.parent {program : Program} {id : ElementId} {owner : Element} (owns : Owner program id owner) :
    ilParent program id = owner.header.parent := by
  rcases owns with found | ⟨none_, boundary, found⟩
  · exact ilParent_of_element found
  · simp [ilParent, none_, found]

/-- What lies beside an element at the level a scope occurrence opens lies at that level. -/
theorem interior_across {program : Program} (il : ILBeside program) {holder : ScopeOccurrence} {anchor id : ElementId}
    (across : Across program anchor id) {from_ : Element} (owns : Owner program anchor from_)
    (lies : Interior program holder anchor) : Interior program holder id := by
  obtain ⟨to, owned, parent, process⟩ := il.across _ _ across _ owns
  have up : ilParent program id = ilParent program anchor := by rw [owned.parent, owns.parent, parent]
  cases lies with
  | root none_ top unprocessed =>
    exact .root none_ (up.trans top) fun element found => by rw [found.unique owned, process]; exact unprocessed _ owns
  | top none_ child =>
    obtain ⟨found, member, named⟩ := child
    have at_ := il.canonical _ (Laws.IL.mem_children member)
    have same := owns.of_element (named ▸ at_)
    refine .root none_ ?_ fun element here => ?_
    · rw [up, owns.parent, same, (Laws.IL.children_none member).1]
    · rw [here.unique owned, process, same]; exact il.tops _ member
  | inside named parent' => exact .inside named (up.trans parent')
  | called calls named found activity works here processed member same top =>
    exact .called calls named found activity works owned (by rw [process, owns.unique here]; exact processed) member same
      (up.trans top)

/-- Work of `id` in `scope` lies where the scope occurrence, if it stands, has its seat, and no group runs there. -/
def SeatedAt (program : Program) (s : State) (scope : ScopeOccurrenceId) (id : ElementId) : Prop :=
  ∀ holder ∈ s.scopes, holder.id = scope → Chain program s holder none ∧ Seat program holder id

/-- What the lane keeps of the occurrences: each has its seat, and one that leaves by its flows lies at the level its scope
occurrence opens. -/
structure OccurrencesSeated (program : Program) (s : State) : Prop where
  chained : ∀ x ∈ s.scopes, ∃ under, Chain program s x under
  seated : ∀ o ∈ s.occurrences, SeatedAt program s o.scope o.element
  outward : ∀ o ∈ s.occurrences, Outward o → ∀ holder ∈ s.scopes, holder.id = o.scope → Interior program holder o.element
  known : ∀ o ∈ s.occurrences, ∃ owner, Owner program o.element owner

/-- `Laws.Flow.AnchoredBy` with the place: what `state` holds that seats `element` in `scope`. -/
inductive AnchoredIn (program : Program) (s : State) (element : ElementId) (scope : ScopeOccurrenceId) : Prop where
  | here {o : Occurrence} : o ∈ s.occurrences → o.scope = scope → o.element = element → AnchoredIn program s element scope
  | across {o : Occurrence} : o ∈ s.occurrences → o.scope = scope → Outward o → Across program o.element element →
      AnchoredIn program s element scope
  /-- The scope occurrence runs its element's work, an instance's root or one an occurrence owns, and declares the element. -/
  | declared {entry : ScopeOccurrence} : entry ∈ s.scopes → entry.id = scope → (entry.parent = none ∨ entry.occurrence.isSome = true) →
      Interior program entry element → AnchoredIn program s element scope
  /-- The start of an Event Sub-Process the scope occurrence declares, reserved there until it fires. -/
  | start {entry : ScopeOccurrence} {sub : ElementId} {found : Element} : entry ∈ s.scopes → entry.id = scope →
      (entry.parent = none ∨ entry.occurrence.isSome = true) → Interior program entry sub → program.element? sub = some found →
      EventSubProcess found → ilParent program element = some sub → AnchoredIn program s element scope

/-- `Laws.Flow.Anchored` over `AnchoredIn`: anchored here, or in an earlier state that kept the invariant. -/
def AnchoredSeat (inv : State → Prop) (program : Program) (s : State) (element : ElementId) (scope : ScopeOccurrenceId) : Prop :=
  AnchoredIn program s element scope ∨ ∃ held, inv held ∧ ScopeGrows held s ∧ (∀ entry ∈ s.scopes, entry ∈ held.scopes) ∧
    Keyed.Sub s.slots.instances held.slots.instances ∧ AnchoredIn program held element scope

theorem Chain.plain {program : Program} {s : State} {x : ScopeOccurrence} {under : Option ElementId} (chain : Chain program s x under)
    (runs : x.parent = none ∨ x.occurrence.isSome = true) : under = none := by
  cases chain with
  | root | entered | handler => rfl
  | group _ link _ _ _ bare =>
    rcases runs with top | owned
    · rw [link] at top; cases top
    · rw [bare] at owned; cases owned

theorem seated_of_anchoredIn {program : Program} (il : ILBeside program) {s : State} (distinct : Distinct s)
    (lane : OccurrencesSeated program s) {element : ElementId} {scope : ScopeOccurrenceId}
    (anchored : AnchoredIn program s element scope) : SeatedAt program s scope element := by
  cases anchored with
  | here member at_ named => exact at_ ▸ named ▸ lane.seated _ member
  | across member at_ outward across =>
    intro holder held same
    obtain ⟨_, owns⟩ := lane.known _ member
    exact ⟨(lane.seated _ member holder held (same.trans at_.symm)).1,
      .interior (interior_across il across owns (lane.outward _ member outward holder held (same.trans at_.symm)))⟩
  | declared member at_ runs lies =>
    intro holder held same
    cases scope_unique distinct held member (same.trans at_.symm)
    obtain ⟨_, chain⟩ := lane.chained _ held
    exact ⟨chain.plain runs ▸ chain, .interior lies⟩
  | start member at_ runs lies found sub parent =>
    intro holder held same
    cases scope_unique distinct held member (same.trans at_.symm)
    obtain ⟨_, chain⟩ := lane.chained _ held
    exact ⟨chain.plain runs ▸ chain, .below parent found sub lies⟩

/-- **The consumer**: work the sharpened form anchors has its seat, in the state itself and in every later one that keeps
the scope occurrences it was anchored among. `Laws.Flow.Anchored` does not give
it: it lets the Sub-Process a scope occurrence was entered for anchor there the target of a flow that leaves the Sub-Process. -/
theorem seated_of_anchored {program : Program} (il : ILBeside program) {inv : State → Prop}
    (keeps : ∀ t, inv t → Distinct t ∧ OccurrencesSeated program t) {s : State} (holds : inv s) (rooted : Rooted s)
    {element : ElementId} {scope : ScopeOccurrenceId} (anchored : AnchoredSeat inv program s element scope) :
    SeatedAt program s scope element := by
  rcases anchored with here | ⟨held, kept, _, scopes, _, here⟩
  · exact seated_of_anchoredIn il (keeps s holds).1 (keeps s holds).2 here
  · intro holder inside same
    obtain ⟨chain, seat⟩ := seated_of_anchoredIn il (keeps held kept).1 (keeps held kept).2 here holder (scopes _ inside) same
    exact ⟨chain.sub (keeps held kept).1 scopes rooted inside, seat⟩

/-! ## An ordinary producer: the boundaries a begin opens -/

/-- What a begun occurrence's continuation says of its element: an instance's loops, as its body made it, and a handler
declares no boundary (`compensation.handlerBoundary`). -/
structure Continues (program : Program) (o : Occurrence) : Prop where
  loops : o.continuation.body?.isSome = true → ∀ element envelope, program.element? o.element = some element →
    element.envelope? = some envelope → envelope.multiInstance.isSome = true ∧ o.role = .element
  handles : o.continuation.home?.isSome = true → ∀ element envelope, program.element? o.element = some element →
    element.envelope? = some envelope → envelope.boundaries = []

/-- **A begin opens the boundaries of an occurrence that leaves by its flows alone**: neither an instance's nor a
handler's. This is the premise `HookContract.openBegun` gains, off the entry alone. -/
theorem opens_outward {program : Program} {o : Occurrence} {element : Element} {envelope : Envelope} (begun : o.begun = true)
    (continues : Continues program o) (found : program.element? o.element = some element) (has : element.envelope? = some envelope)
    (opens : Step.opensBoundaries envelope = true ∨ (o.role ≠ .element ∧ envelope.boundaries ≠ [])) : Outward o := by
  have some_ : envelope.boundaries ≠ [] := by
    rcases opens with opens | ⟨_, some_⟩
    · intro none_; simp [Step.opensBoundaries, none_] at opens
    · exact some_
  refine ⟨begun, ?_, ?_⟩
  · rcases body : o.continuation.body? with _ | _
    · rfl
    · obtain ⟨looping, role⟩ := continues.loops (by rw [body]; rfl) _ _ found has
      rcases opens with opens | ⟨other, _⟩
      · simp [Step.opensBoundaries, Option.isNone_iff_eq_none] at opens
        rw [opens.2] at looping; cases looping
      · exact (other role).elim
  · rcases home : o.continuation.home? with _ | _
    · rfl
    · exact (some_ (continues.handles (by rw [home]; rfl) _ _ found has)).elim

/-- The boundary's anchor at each subscription of the opening, as `Laws.Subscriptions.openHost_frame` builds it. -/
theorem boundary_anchored {inv : State → Prop} {program : Program} {host : Occurrence} {start state : State} {located : Element}
    {envelope : Envelope} {boundary : Boundary}
    (kept : Laws.Subscriptions.Opening inv host.scope (some host.id) start state) (holds : inv start)
    (member : host ∈ start.occurrences) (outward : Outward host) (locatedIs : program.element? host.element = some located)
    (has : located.envelope? = some envelope) (inside : boundary ∈ envelope.boundaries) :
    AnchoredSeat inv program state boundary.id host.scope :=
  .inr ⟨start, holds, kept.frame.grows, fun _ found => scopes_congr kept.frame.scopeMap ▸ found,
    fun _ _ held => (congrArg (·.instances) kept.frame.slots) ▸ held, .across member rfl outward (.boundary locatedIs has inside)⟩

end Kernel.Proofs.Concurrency.Seat
