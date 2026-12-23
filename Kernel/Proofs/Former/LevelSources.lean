module

public import Kernel.Proofs.Former.LevelFrame
public import Kernel.Proofs.Former.LevelNests

/-! # Proofs: the former lanes, the sources that place work on its level

`Laws.Flow.Anchored` keeps queued work in its anchor's process, not on its level: a child, a parent, a loop's instance
and a start Event reserved below all anchor it. `LevelSource` is the form work that continues by its flows needs: an
anchor that lies near the level its scope occurrence holds (`LevelAnchor`), and a reference that stays there (`Beside`). It
gives `Anchored` (`LevelSource.anchored`), so a producer that has it owes nothing twice, and it reads the IL and the state
only, so a feature's laws can establish it. `BeginSource` and `OfferSource` are the forms of a begin and of a
completion's named flows. An outflow and a raise need none: `Laws.Flow.LeavesFrom` and `Proofs.Frame.RaisePlaced` place
them (`leavesFrom_level`, `raisePlaced_lies`). Each places its work under the lane, given where a program's references
lead (`ReferencesLevelled`). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Former

open Kernel
open Kernel.Laws.State (WellFormed scopeIds ilParent Queued Within StrictlyWithin)

variable {program : Program} {s t : State}

/-! ## The program's references -/

/-- What an admitted program's references keep of an element's level, beside its process: a flow's ends share a parent, so
do a level's elements, a called process's top level names none, nothing lies in itself or in a start Event, and no User Task has a
timeout listener. -/
structure ReferencesLevelled (program : Program) : Prop where
  placed : Laws.IL.ReferencesPlaced program
  flows : ∀ flow ∈ program.flows, ilParent program flow.target = ilParent program flow.source
  siblings : ∀ element ∈ program.elements, ∀ sibling ∈ program.siblings element.header,
    sibling.header.parent = element.header.parent
  tops : ∀ process ∈ program.processes, ∀ child ∈ program.processChildren process, child.header.parent = none
  apart : LevelsApart program
  bare : ∀ start ∈ program.elements, start.start?.isSome = true → program.children (some start.header.id) = []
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

/-- What a standing scope occurrence declares is of the level it holds. -/
theorem childrenOf_level (refs : ReferencesLevelled program) (formed : WellFormed program s) (placed : PlacedLane program s)
    {scope : ScopeOccurrenceId} {child : Element} (inside : child ∈ s.childrenOf program scope) :
    ∀ holder ∈ s.scopes, holder.id = scope → OfLevel program holder child.header.id := by
  intro holder member named
  have found := Laws.State.scopeOf?_of_mem formed.distinct.scopesKeyed member
  rw [named] at found
  unfold OfLevel scopeLevel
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

/-- A called process's top level is of the level its root holds. -/
theorem calledAnchor_level (refs : ReferencesLevelled program) (formed : WellFormed program s) {anchor : ElementId}
    {scope : ScopeOccurrenceId} (anchored : Laws.Flow.CalledAnchor program s anchor scope) :
    ∀ holder ∈ s.scopes, holder.id = scope → OfLevel program holder anchor := by
  obtain ⟨⟨root, member, named, called⟩, _, _, ⟨process, listed, _, ⟨child, top, same⟩⟩⟩ := anchored
  intro holder inside at_
  obtain rfl := Laws.State.nodup_map_eq formed.distinct.scopes inside member (at_.trans named.symm)
  unfold OfLevel scopeLevel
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

/-- What `s` holds that places `anchor` near the level the scope occurrence `scope` holds: an occurrence of it there, begun
or reserved, that is no loop's instance, an element the standing scope occurrence declares, or a top-level element of the
process the called root `scope` runs. -/
def LevelAnchor (program : Program) (s : State) (anchor : ElementId) (scope : ScopeOccurrenceId) : Prop :=
  (∃ o ∈ s.occurrences, o.scope = scope ∧ o.element = anchor ∧ (o.continuation.body? = none ∨ ¬ Loops program anchor)) ∨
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

/-- An occurrence that is no loop's instance lies near the level. -/
theorem LevelLane.near (lane : LevelLane program s) {o : Occurrence} (member : o ∈ s.occurrences)
    (straight : o.continuation.body? = none ∨ ¬ Loops program o.element) : OnLevel program s o.element o.scope :=
  fun holder inside named => by
    rcases lane.lies o member holder inside named with ⟨-, on⟩ | ⟨body, loops, -⟩
    · exact on
    · rcases straight with free | unlooped
      · rw [free] at body; cases body
      · exact absurd loops unlooped

/-- A level anchor is near the level. -/
theorem LevelAnchor.level (refs : ReferencesLevelled program) (holds : Leveled program s) {anchor : ElementId}
    {scope : ScopeOccurrenceId} (anchored : LevelAnchor program s anchor scope) : OnLevel program s anchor scope := by
  obtain ⟨formed, placed, lane⟩ := holds
  rcases anchored with ⟨o, member, rfl, ⟨rfl, straight⟩⟩ | ⟨-, child, inside, rfl⟩ | called
  · exact lane.near member straight
  · exact fun holder standing named => (childrenOf_level refs formed placed inside holder standing named).near
  · exact fun holder standing named => (calledAnchor_level refs formed called holder standing named).near

/-- **Work a level source queues is near the level.** -/
theorem LevelSource.level (refs : ReferencesLevelled program) (holds : Leveled program s) {element : ElementId}
    {scope : ScopeOccurrenceId} (source : LevelSource (Leveled program) program s element scope) :
    OnLevel program s element scope := by
  obtain ⟨anchor, beside, source⟩ := source
  intro holder inside named
  refine NearLevel.beside ?_ (beside.level refs)
  rcases source with here | ⟨held, kept, -, ⟨scopes, -, there⟩⟩
  · exact here.level refs holds holder inside named
  · exact there.level refs kept holder (scopes holder inside) named

/-! ## The forms of queued work -/

/-- Where a begin comes from, by its continuation: near the level (`LevelSource`), an instance in the scope occurrence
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
        ⟨held, member, -, ⟨scope, element, continuation⟩⟩
    · exact flows ▸ (on.level refs holds).lies
    · intro holder standing at_
      obtain rfl := Laws.State.nodup_map_eq keyed standing inside (at_.trans named.symm)
      exact .inr ⟨body, loops, own, unowned⟩
    · exact scope ▸ element ▸ continuation ▸ holds.2.2.lies held member
  refine ⟨element, fun id named => ?_⟩
  rcases source.reserved id named with same | ⟨flows, entry, inside, ⟨owner, at_, own, parent⟩⟩
  · exact same ▸ element
  · intro holder standing here
    obtain rfl := Laws.State.nodup_map_eq keyed standing inside (here.trans at_.symm)
    exact .inl ⟨flows, .inl (by unfold OfLevel scopeLevel; rw [parent, own.2, own.1]; rfl)⟩

/-- The occurrence `x` of `s` is of an element that runs no loop, or arrived at a join of one. -/
def Unlooped (program : Program) (s : State) (x : Occurrence) : Prop :=
  ¬ Loops program x.element ∨ ∃ waiting ∈ s.slots.parked, waiting.occurrence = x.id ∧
    ∃ target, program.target? waiting.flow = some target ∧ ¬ Loops program target

/-- An arrival is parked at the join its element is (`WellFormed.parkedRecord`). -/
theorem Unlooped.element (formed : WellFormed program s) {x : Occurrence} (inside : x ∈ s.occurrences)
    (unlooped : Unlooped program s x) : ¬ Loops program x.element := by
  rcases unlooped with here | ⟨waiting, waits, named, ⟨target, ends, there⟩⟩
  · exact here
  · rw [(formed.parkedRecord waits inside named.symm).2.2] at ends
    exact Option.some.inj ends ▸ there

/-- A flow offered in the scope occurrence of the completing occurrence `id`, by an occurrence there that is it or is no
loop's instance: it lists the flow, is on the level of a catching Link that does, or arrived where a gateway that does
joins. -/
def OfferedBy (program : Program) (held : State) (id : OccurrenceId) (scope : ScopeOccurrenceId) (flow : FlowId) : Prop :=
  ∃ x ∈ held.occurrences, x.scope = scope ∧ (x.id = id ∨ Unlooped program held x) ∧
    (Laws.Flow.Lists program x.element flow ∨
      (∃ element, program.element? x.element = some element ∧ ∃ link ∈ program.siblings element.header,
        ∃ header payload, link.event? = some (header, payload) ∧ flow ∈ payload.outgoing) ∨
      ∃ waiting ∈ held.slots.parked, waiting.occurrence = x.id ∧ ∃ element,
        (program.target? waiting.flow).bind program.element? = some element ∧ Laws.Flow.Listed element flow)

/-- What `Laws.Flow.LeaveOffered` says of a completion by named flows, with each flow offered near the level
(`OfferedBy`). -/
def OfferSource (inv : State → Prop) (program : Program) (s : State) (id : OccurrenceId) (leave : Leave) : Prop :=
  ∀ selected, leave = .flows selected → ∀ flow ∈ selected, ∃ held, inv held ∧
    (∀ o ∈ s.occurrences, o.id = id → o ∈ held.occurrences) ∧ (∀ entry ∈ s.scopes, entry ∈ held.scopes) ∧
    ∀ o ∈ s.occurrences, o.id = id → OfferedBy program held id o.scope flow

/-- A flow offered in a scope occurrence ends near the level it holds. -/
theorem OfferedBy.level (refs : ReferencesLevelled program) (holds : Leveled program s) {o : Occurrence}
    (member : o ∈ s.occurrences) (flows : o.continuation = .flow) {flow : FlowId}
    (offered : OfferedBy program s o.id o.scope flow) {target : ElementId} (ends : program.target? flow = some target) :
    OnLevel program s target o.scope := by
  obtain ⟨x, inside, scope, ⟨who, offers⟩⟩ := offered
  have on : OnLevel program s x.element o.scope := by
    rcases who with same | unlooped
    · obtain rfl := Laws.State.nodup_map_eq holds.1.distinct.occurrences inside member same
      exact holds.2.2.near member (.inl (by rw [flows, Continuation.body?_flow]))
    · exact scope ▸ holds.2.2.near inside (.inr (unlooped.element holds.1 inside))
  intro holder standing named
  refine (on holder standing named).beside ?_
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

/-- **A completion's named flows end near the level of its occurrence.** -/
theorem OfferSource.lies (refs : ReferencesLevelled program) {id : OccurrenceId} {leave : Leave}
    (source : OfferSource (Leveled program) program s id leave) :
    ∀ selected, leave = .flows selected → ∀ o ∈ s.occurrences, o.id = id → o.continuation = .flow → ∀ flow ∈ selected,
      ∀ target, program.target? flow = some target → OnLevel program s target o.scope := by
  intro selected same o member named flows flow inside target ends
  obtain ⟨held, holds, occurrences, ⟨scopes, offered⟩⟩ := source selected same flow inside
  exact ((named.symm ▸ offered o member named).level refs holds (occurrences o member named) flows ends).under
    fun holder standing _ => scopes holder standing

/-- **An outflow's flows end near the level it leaves from**, whether the state it was read off held the leaving
occurrence begun or reserved (`Laws.Flow.LeavesFrom`). -/
theorem leavesFrom_level (refs : ReferencesLevelled program) {o : Occurrence} {flows : List FlowId}
    (continues : o.continuation = .flow) (source : Laws.Flow.LeavesFrom (Leveled program) program s o (.flows flows)) :
    ∀ flow ∈ flows, ∀ target, program.target? flow = some target → OnLevel program s target o.scope := by
  obtain ⟨held, holds, -, ⟨scopes, source⟩⟩ := source
  intro flow listed target ends holder standing named
  rcases source with ⟨⟨old, member, id, ⟨element, scope, continuation⟩⟩, named_⟩ | ⟨leave, writes, rule, ⟨offers, queued, -, named_⟩⟩
  · rcases named_ flows rfl flow listed with own | ⟨selected, writes, rule, ⟨chosen, queued⟩⟩
    · refine (holds.2.2.near member (.inl ?_) holder (scopes holder standing) (named.trans scope.symm)).beside ?_
      · rw [continuation, continues, Continuation.body?_flow]
      · rw [element]; exact lists_level refs own ends
    · exact holds.2.2.completes _ selected writes rule queued old member id (continuation.trans continues) flow chosen target
        ends holder (scopes holder standing) (named.trans scope.symm)
  · have lists : Laws.Flow.Lists program o.element flow := by
      rcases named_ flows rfl flow listed with own | ⟨selected, same, chosen⟩
      · exact own
      · exact (holds.2.1.occurs o.element o.scope leave (.inl ⟨writes, rule, offers, queued⟩)).2 selected same flow chosen
    exact (holds.2.2.occurs _ _ _ _ _ _ queued holder (scopes holder standing) named).beside (lists_level refs lists ends)

/-- **A raise lies where `Proofs.Frame.RaisePlaced` says**: with an occurrence of its element, or at the source of a flow
whose token was taken there. -/
theorem raisePlaced_lies (refs : ReferencesLevelled program) (holds : Leveled program s) {origin : Origin}
    (placed : Proofs.Frame.RaisePlaced (Leveled program) program s origin) : OriginLies program s origin := by
  intro _ holder inside named
  rcases placed with ⟨o, member, element, scope⟩ | ⟨flow, record, source, ⟨found, leaves, -, taken⟩⟩
  · exact element ▸ (holds.2.2.lies o member holder inside (named.trans scope.symm)).imp (·.2) (·.2.2)
  · have ends : program.target? flow = some record.target := by rw [Laws.IL.target?_flow?, found]; rfl
    exact .inl ((takenFlow_level taken ends holder inside named).beside
      (leaves ▸ (refs.flows record (Laws.IL.flow?_mem found)).symm))

end Kernel.Proofs.Former
