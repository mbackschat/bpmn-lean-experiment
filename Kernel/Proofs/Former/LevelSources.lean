module

public import Kernel.Proofs.Former.LevelFrame

/-! # Proofs: the former lanes, the sources that place work on its level

`Laws.Flow.Anchored` keeps queued work in its anchor's process, not on its level: a child, a parent, a loop's instance
and a start Event reserved below all anchor it. `LevelSource` is the form work that continues by its flows needs: an
anchor that lies on the level its scope occurrence holds (`LevelAnchor`), and a reference that stays there (`Beside`). It
gives `Anchored` (`LevelSource.anchored`), so a producer that has it owes nothing twice, and it reads the IL and the state
only, so a feature's laws can establish it. `BeginSource`, `OfferSource`, `OutflowSource` and `RaiseSource` are the forms
of a begin, of a completion's named flows, of an outflow and of a raise that bears a host. Each places its work under the
lane, given where a program's references lead (`ReferencesLevelled`). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Former

open Kernel
open Kernel.Laws.State (WellFormed scopeIds ilParent Queued Within StrictlyWithin)

variable {program : Program} {s t : State}

/-! ## The program's references -/

/-- What an admitted program's references keep of an element's level, beside its process: a flow's ends share a parent, so
do a level's elements, a called process's top level names none, and no User Task has a timeout listener. -/
structure ReferencesLevelled (program : Program) : Prop where
  placed : Laws.IL.ReferencesPlaced program
  flows : ∀ flow ∈ program.flows, ilParent program flow.target = ilParent program flow.source
  siblings : ∀ element ∈ program.elements, ∀ sibling ∈ program.siblings element.header,
    sibling.header.parent = element.header.parent
  tops : ∀ process ∈ program.processes, ∀ child ∈ program.processChildren process, child.header.parent = none
  untimed : ∀ element, ¬ Laws.IL.TimesOut program element

/-- A boundary an envelope declares lies on its host's level. -/
theorem boundary_level (refs : Laws.IL.ReferencesPlaced program) {host : Element} {envelope : Envelope}
    {boundary : Boundary} (member : host ∈ program.elements) (has : host.envelope? = some envelope)
    (inside : boundary ∈ envelope.boundaries) : ilParent program boundary.id = ilParent program host.header.id := by
  rw [ilParent_member refs member]
  simp only [ilParent, refs.ids.boundaries host member envelope has boundary inside,
    refs.boundary?_declared member has inside, Option.bind_some]

/-- The target of a flow an element or boundary lists lies on its level. -/
theorem lists_level (refs : ReferencesLevelled program) {anchor target : ElementId} {flow : FlowId}
    (lists : Laws.Flow.Lists program anchor flow) (ends : program.target? flow = some target) :
    ilParent program target = ilParent program anchor := by
  obtain ⟨declared, member, leaves, enters⟩ := Laws.IL.source?_target? (lists_source refs.placed lists) ends
  rw [← enters, ← leaves]
  exact refs.flows declared member

/-- What a standing scope occurrence declares is on the level it holds. -/
theorem childrenOf_level (refs : ReferencesLevelled program) (formed : WellFormed program s) (placed : PlacedLane program s)
    {scope : ScopeOccurrenceId} {child : Element} (inside : child ∈ s.childrenOf program scope) :
    OnLevel program s child.header.id scope := by
  intro holder member named
  have found := Laws.State.scopeOf?_of_mem formed.distinct.scopesKeyed member
  rw [named] at found
  unfold scopeLevel
  rcases Laws.State.childrenOf_cases inside with ⟨entry, looked, called, ⟨_, _, _, ⟨_, process, processFound, top⟩⟩⟩ |
      ⟨unbound, children⟩
  · rw [found] at looked; cases looked
    rw [called, ite_eq_left rfl, ilParent_member refs.placed (Laws.IL.mem_processChildren top)]
    exact refs.tops process (List.mem_of_find?_eq_some processFound) child top
  · rw [ilParent_member refs.placed (Laws.IL.mem_children children), Laws.IL.children_parent children, found, Option.bind_some]
    cases called : holder.calledInstance.isSome with
    | false => rfl
    | true =>
      -- A called root's instance entry records the process its Call bound.
      obtain ⟨data, entered⟩ := placed.placed.entered holder member called
      have rooted := (placed.rootDefinition _ data entered).mpr (unbound holder found called data (named ▸ entered))
      rw [(placed.rootBare holder member).mpr ((formed.rooted.2.1 holder member).mpr rooted)]
      rfl

/-- A called process's top level is on the level its root holds. -/
theorem calledAnchor_level (refs : ReferencesLevelled program) (formed : WellFormed program s) {anchor : ElementId}
    {scope : ScopeOccurrenceId} (anchored : Laws.Flow.CalledAnchor program s anchor scope) : OnLevel program s anchor scope := by
  obtain ⟨⟨root, member, named, called⟩, _, _, ⟨process, listed, _, ⟨child, top, same⟩⟩⟩ := anchored
  intro holder inside at_
  obtain rfl := Laws.State.nodup_map_eq formed.distinct.scopes inside member (at_.trans named.symm)
  unfold scopeLevel
  rw [ite_eq_left called, ← same, ilParent_member refs.placed (Laws.IL.mem_processChildren top)]
  exact refs.tops process listed child top

/-- A start Event under an Event Sub-Process is of its interior. -/
theorem startsUnder_level (refs : Laws.IL.ReferencesPlaced program) {id sub : ElementId}
    (starts : Laws.State.StartsUnder program id sub) : ilParent program id = some sub := by
  obtain ⟨start, member, rfl, named⟩ := starts
  obtain ⟨⟨header, payload⟩, typed, parent⟩ := Option.bind_eq_some_iff.mp named
  rw [ilParent_member refs member, (Laws.Step.start?_bare typed).1]
  exact parent

/-! ## Anchors on a level -/

/-- One IL reference that keeps `element` on the level of `anchor`: `anchor` itself, a boundary its envelope declares, or
the target of a flow it lists. -/
def Beside (program : Program) (anchor element : ElementId) : Prop :=
  element = anchor ∨
    (∃ host envelope, program.element? anchor = some host ∧ host.envelope? = some envelope ∧
      ∃ boundary ∈ envelope.boundaries, boundary.id = element) ∨
    ∃ flow, Laws.Flow.Lists program anchor flow ∧ program.target? flow = some element

/-- What `s` holds that places `anchor` on the level the scope occurrence `scope` holds: an occurrence of it there that is
no instance, and no start of an Event Sub-Process reserved below, an element the standing scope occurrence declares, or a
top-level element of the process the called root `scope` runs. -/
def LevelAnchor (program : Program) (s : State) (anchor : ElementId) (scope : ScopeOccurrenceId) : Prop :=
  (∃ o ∈ s.occurrences, o.scope = scope ∧ o.element = anchor ∧ o.continuation.body? = none ∧
      (o.begun = true ∨ o.role ≠ .element ∨ ∀ sub, ¬ Laws.State.StartsUnder program anchor sub)) ∨
    ((∃ entry ∈ s.scopes, entry.id = scope) ∧ ∃ child ∈ s.childrenOf program scope, child.header.id = anchor) ∨
    Laws.Flow.CalledAnchor program s anchor scope

/-- Where work of `element` that continues by its flows and is queued in the scope occurrence `scope` of `s` comes from:
a reference that keeps the level (`Beside`) from an anchor `s` places on it (`LevelAnchor`), or that a state `held` did
that kept `inv`, issued no more and whose scope occurrences and instance entries include `s`'s. -/
def LevelSource (inv : State → Prop) (program : Program) (s : State) (element : ElementId) (scope : ScopeOccurrenceId) :
    Prop :=
  ∃ anchor, Beside program anchor element ∧ (LevelAnchor program s anchor scope ∨
    ∃ held, inv held ∧ Laws.State.ScopeGrows held s ∧ (∀ entry ∈ s.scopes, entry ∈ held.scopes) ∧
      Laws.State.Keyed.Sub s.slots.instances held.slots.instances ∧ LevelAnchor program held anchor scope)

/-- A source on the level is one in the process: today's readers of `Laws.Flow.Anchored` need no second premise. -/
theorem LevelSource.anchored {inv : State → Prop} {element : ElementId} {scope : ScopeOccurrenceId}
    (source : LevelSource inv program s element scope) : Laws.Flow.Anchored inv program s element scope := by
  have weak : ∀ {u anchor}, LevelAnchor program u anchor scope → Laws.Flow.AnchoredBy program u anchor scope := by
    rintro u anchor (⟨o, member, at_, same, -⟩ | declared | called)
    · exact .inl ⟨o, member, at_, same⟩
    · exact .inr (.inr (.inl declared))
    · exact .inr (.inr (.inr (.inl called)))
  obtain ⟨anchor, beside, source⟩ := source
  refine ⟨anchor, beside.imp_right fun rest => rest.elim (fun boundary => .inr (.inr (.inl boundary)))
    fun flow => .inr (.inr (.inr (.inl flow))), source.imp weak fun ⟨held, holds, issued, ⟨scopes, instances, there⟩⟩ =>
      ⟨held, holds, issued, scopes, instances, .inl (weak there)⟩⟩

theorem Beside.level (refs : ReferencesLevelled program) {anchor element : ElementId} (beside : Beside program anchor element) :
    ilParent program element = ilParent program anchor := by
  rcases beside with rfl | ⟨host, envelope, found, ⟨has, boundary, inside, rfl⟩⟩ | ⟨flow, lists, ends⟩
  · rfl
  · rw [boundary_level refs.placed (Laws.IL.element?_mem found) has inside, Laws.IL.element?_header found]
  · exact lists_level refs lists ends

/-- Work whose continuation enters no body lies on the level. -/
theorem LiesAt.unbodied {continuation : Continuation} {id : ElementId} {scope : ScopeOccurrenceId}
    (lies : LiesAt program s continuation id scope) (free : continuation.body? = none) : OnLevel program s id scope :=
  fun holder inside named => by
    rcases lies holder inside named with ⟨-, on⟩ | ⟨body, -⟩
    · exact on
    · rw [free] at body; cases body

/-- An anchor on the level is on it. -/
theorem LevelAnchor.level (refs : ReferencesLevelled program) (holds : Leveled program s) {anchor : ElementId}
    {scope : ScopeOccurrenceId} (anchored : LevelAnchor program s anchor scope) : OnLevel program s anchor scope := by
  obtain ⟨formed, placed, lane⟩ := holds
  rcases anchored with ⟨o, member, rfl, ⟨rfl, free, how⟩⟩ | ⟨-, child, inside, rfl⟩ | called
  · cases begun : o.begun with
    | true => exact (lane.begun o member begun).unbodied free
    | false =>
      rcases lane.reserved o member begun with lies | ⟨role, -, sub, ⟨starts, -⟩⟩
      · exact lies.unbodied free
      · rcases how with begun' | other | none_
        · rw [begun] at begun'; cases begun'
        · exact absurd role other
        · exact absurd starts (none_ sub)
  · exact childrenOf_level refs formed placed inside
  · exact calledAnchor_level refs formed called

/-- **Work a level source queues is on the level.** -/
theorem LevelSource.level (refs : ReferencesLevelled program) (holds : Leveled program s) {element : ElementId}
    {scope : ScopeOccurrenceId} (source : LevelSource (Leveled program) program s element scope) :
    OnLevel program s element scope := by
  obtain ⟨anchor, beside, source⟩ := source
  intro holder inside named
  rw [beside.level refs]
  rcases source with here | ⟨held, kept, -, ⟨scopes, -, there⟩⟩
  · exact here.level refs holds holder inside named
  · exact there.level refs kept holder (scopes holder inside) named

/-! ## The forms of queued work -/

/-- Where a begin comes from, by its continuation: on the level (`LevelSource`), an instance in the scope occurrence
entered for it, or a staged reservation where it stands; and the reservation it names is of its own element, or a start
Event of the Scope whose scope occurrence it begins in. -/
structure BeginSource (inv : State → Prop) (program : Program) (s : State) (request : BeginRequest) : Prop where
  element : (request.continuation = .flow ∧ LevelSource inv program s request.element request.scope) ∨
    (request.continuation.body?.isSome = true ∧ Loops program request.element ∧ ∃ entry ∈ s.scopes,
      entry.id = request.scope ∧ OfOwn entry request.element ∧ entry.occurrence = none) ∨
    ∃ held ∈ s.occurrences, Laws.State.StagedInstance held ∧ held.scope = request.scope ∧ held.element = request.element ∧
      held.continuation = request.continuation
  reserved : ∀ id, request.reserved = some id → id.element = request.element ∨
    (request.continuation = .flow ∧ ∃ entry ∈ s.scopes, ∃ owner, entry.id = request.scope ∧ OfOwn entry owner ∧
      ilParent program id.element = some owner)

/-- **A begin its source places lies where it begins.** -/
theorem BeginSource.lies (refs : ReferencesLevelled program) (holds : Leveled program s) {request : BeginRequest}
    (source : BeginSource (Leveled program) program s request) : BeginLies program s request := by
  have keyed := holds.1.distinct.scopes
  have element : LiesAt program s request.continuation request.element request.scope := by
    rcases source.element with ⟨flows, on⟩ | ⟨body, loops, entry, ⟨inside, named, own, unowned⟩⟩ |
        ⟨held, member, ⟨unbegun, -, body, into⟩, ⟨scope, element, continuation⟩⟩
    · exact flows ▸ (on.level refs holds).lies
    · intro holder standing at_
      obtain rfl := Laws.State.nodup_map_eq keyed standing inside (at_.trans named.symm)
      exact .inr ⟨body, loops, own, unowned⟩
    · rcases holds.2.2.reserved held member unbegun with lies | ⟨-, flows, -⟩
      · exact scope ▸ element ▸ continuation ▸ lies
      · exact absurd (flows ▸ into) (Laws.Step.flow_ne_multiInstance body)
  refine ⟨element, fun id named => ?_⟩
  rcases source.reserved id named with same | ⟨flows, entry, inside, ⟨owner, at_, own, parent⟩⟩
  · exact same ▸ element
  · intro holder standing here
    obtain rfl := Laws.State.nodup_map_eq keyed standing inside (here.trans at_.symm)
    exact .inl ⟨flows, by unfold scopeLevel; rw [parent, own.2, own.1]; rfl⟩

/-- A flow offered in the scope occurrence of the completing occurrence `id`, by an occurrence there that is it or has
begun and runs no loop, and which lists the flow, is on the level of a catching Link that does, or arrived where a gateway
that does joins. -/
def OfferedBy (program : Program) (held : State) (id : OccurrenceId) (scope : ScopeOccurrenceId) (flow : FlowId) : Prop :=
  ∃ x ∈ held.occurrences, x.scope = scope ∧ (x.id = id ∨ (x.begun = true ∧ ¬ Loops program x.element)) ∧
    (Laws.Flow.Lists program x.element flow ∨
      (∃ element, program.element? x.element = some element ∧ ∃ link ∈ program.siblings element.header,
        ∃ header payload, link.event? = some (header, payload) ∧ flow ∈ payload.outgoing) ∨
      ∃ waiting ∈ held.slots.parked, waiting.occurrence = x.id ∧ ∃ element,
        (program.target? waiting.flow).bind program.element? = some element ∧ Laws.Flow.Listed element flow)

/-- What `Laws.Flow.LeaveOffered` says of a completion by named flows, with each flow offered by an occurrence on the level
(`OfferedBy`), and, for one still reserved, that it is no start reserved below. -/
def OfferSource (inv : State → Prop) (program : Program) (s : State) (id : OccurrenceId) (leave : Leave) : Prop :=
  ∀ selected, leave = .flows selected → ∀ flow ∈ selected, ∃ held, inv held ∧
    (∀ o ∈ s.occurrences, o.id = id → o ∈ held.occurrences) ∧ (∀ entry ∈ s.scopes, entry ∈ held.scopes) ∧
    ∀ o ∈ s.occurrences, o.id = id → OfferedBy program held id o.scope flow ∧
      (o.begun = true ∨ o.role ≠ .element ∨ ∀ sub, ¬ Laws.State.StartsUnder program o.element sub)

/-- A flow offered in a scope occurrence ends on the level it holds. -/
theorem OfferedBy.level (refs : ReferencesLevelled program) (holds : Leveled program s) {o : Occurrence}
    (member : o ∈ s.occurrences) (flows : o.continuation = .flow)
    (how : o.begun = true ∨ o.role ≠ .element ∨ ∀ sub, ¬ Laws.State.StartsUnder program o.element sub) {flow : FlowId}
    (offered : OfferedBy program s o.id o.scope flow) {target : ElementId} (ends : program.target? flow = some target) :
    OnLevel program s target o.scope := by
  obtain ⟨x, inside, scope, ⟨who, offers⟩⟩ := offered
  have on : OnLevel program s x.element o.scope := by
    rcases who with same | ⟨begun, unlooped⟩
    · obtain rfl := Laws.State.nodup_map_eq holds.1.distinct.occurrences inside member same
      exact LevelAnchor.level refs holds (.inl ⟨x, member, rfl, rfl, by rw [flows, Continuation.body?_flow], how⟩)
    · intro holder standing named
      rcases holds.2.2.begun x inside begun holder standing (named.trans scope.symm) with ⟨-, on⟩ | ⟨-, loops, -⟩
      · exact on
      · exact absurd loops unlooped
  intro holder standing named
  rw [← on holder standing named]
  rcases offers with lists | ⟨element, found, link, ⟨sibling, header, payload, ⟨typed, listed⟩⟩⟩ | ⟨waiting, waits, named, ⟨element, found, listed⟩⟩
  · exact lists_level refs lists ends
  · have lists : Laws.Flow.Lists program link.header.id flow :=
      .inl ⟨link, element?_member refs.placed.ids (Laws.IL.mem_siblings sibling),
        .inl ((Laws.Step.event?_outgoing typed).symm ▸ listed)⟩
    rw [lists_level refs lists ends, ilParent_member refs.placed (Laws.IL.mem_siblings sibling),
      refs.siblings element (Laws.IL.element?_mem found) link sibling, Laws.State.ilParent_of_element found]
  · obtain ⟨gateway, ends', typed⟩ := Option.bind_eq_some_iff.mp found
    rw [lists_level refs (.inl ⟨element, typed, listed⟩) ends]
    rw [(holds.1.parkedRecord waits inside named.symm).2.2] at ends'
    rw [Option.some.inj ends']

/-- **A completion's named flows end on the level of its occurrence.** -/
theorem OfferSource.lies (refs : ReferencesLevelled program) {id : OccurrenceId} {leave : Leave}
    (source : OfferSource (Leveled program) program s id leave) :
    ∀ selected, leave = .flows selected → ∀ o ∈ s.occurrences, o.id = id → o.continuation = .flow → ∀ flow ∈ selected,
      ∀ target, program.target? flow = some target → OnLevel program s target o.scope := by
  intro selected same o member named flows flow inside target ends
  obtain ⟨held, holds, occurrences, ⟨scopes, offered⟩⟩ := source selected same flow inside
  obtain ⟨by_, how⟩ := offered o member named
  exact ((named.symm ▸ by_).level refs holds (occurrences o member named) flows how ends).under
    fun holder standing _ => scopes holder standing

/-- What `Laws.Flow.LeavesFrom` says of an outflow, with the state after the completion pipeline began the leaving
occurrence, which holds it begun (`Laws.Step.complete_keeps` has it): so no reservation leaves from below. -/
def OutflowSource (inv : State → Prop) (program : Program) (s : State) (o : Occurrence) (leave : Leave) : Prop :=
  Laws.Flow.LeavesFrom inv program s o leave ∧ ∃ started, inv started ∧ (∀ entry ∈ s.scopes, entry ∈ started.scopes) ∧
    ∃ kept ∈ started.occurrences, kept.begun = true ∧ kept.element = o.element ∧ kept.scope = o.scope ∧
      kept.continuation = o.continuation

/-- **An outflow's flows end on the level it leaves from.** -/
theorem OutflowSource.level (refs : ReferencesLevelled program) {o : Occurrence} {flows : List FlowId}
    (continues : o.continuation = .flow) (source : OutflowSource (Leveled program) program s o (.flows flows)) :
    ∀ flow ∈ flows, ∀ target, program.target? flow = some target → OnLevel program s target o.scope := by
  obtain ⟨⟨held, holds, -, ⟨scopes, source⟩⟩, started, starts, ⟨within, kept, inside, ⟨begun, element, scope, continuation⟩⟩⟩ := source
  have on : OnLevel program s o.element o.scope := by
    have here := (starts.2.2.begun kept inside begun).unbodied (by rw [continuation, continues, Continuation.body?_flow])
    rw [element, scope] at here
    exact here.under fun holder standing _ => within holder standing
  intro flow listed target ends holder standing named
  have lists : Laws.Flow.Lists program o.element flow → ilParent program target = scopeLevel holder := fun lists => by
    rw [lists_level refs lists ends]; exact on holder standing named
  rcases source with ⟨⟨old, member, id, ⟨element, scope, continuation⟩⟩, named_⟩ | ⟨leave, writes, rule, ⟨offers, queued, -, named_⟩⟩
  · rcases named_ flows rfl flow listed with own | ⟨selected, writes, rule, ⟨chosen, queued⟩⟩
    · exact lists own
    · exact holds.2.2.completes _ selected writes rule queued old member id (continuation.trans continues) flow chosen target
        ends holder (scopes holder standing) (named.trans scope.symm)
  · rcases named_ flows rfl flow listed with own | ⟨selected, same, chosen⟩
    · exact lists own
    · exact lists ((holds.2.1.occurs o.element o.scope leave (.inl ⟨writes, rule, offers, queued⟩)).2 selected same flow chosen)

/-- Where a raise that bears a host lies: at a begun occurrence of its element in its scope occurrence. -/
def RaiseSource (s : State) (origin : Origin) : Prop :=
  origin.host.isSome = true → ∃ o ∈ s.occurrences, o.begun = true ∧ o.element = origin.element ∧ o.scope = origin.scope

theorem RaiseSource.lies (holds : Leveled program s) {origin : Origin} (source : RaiseSource s origin) :
    OriginLies program s origin := by
  intro hosted holder inside named
  obtain ⟨o, member, begun, ⟨element, scope⟩⟩ := source hosted
  rw [← element]
  exact (holds.2.2.begun o member begun holder inside (named.trans scope.symm)).imp (·.2) fun ⟨_, _, own, unowned⟩ =>
    ⟨own, unowned⟩

end Kernel.Proofs.Former
