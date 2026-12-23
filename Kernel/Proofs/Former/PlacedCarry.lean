module

public import Kernel.Proofs.Former.PlacedLane
public import Kernel.Laws.Step.Elements

/-! # Proofs: the former lanes, how the placement lane carries

What a state operation must show of the work it adds for the placement lane (`Kernel.Proofs.Former.PlacedLane`) to
hold after it: each queued signal, work-stack entry, compensation record and run, Multi-Instance run and join wait it
adds is placed as the lane reads one (`SignalPlaced`, `TokenPlaced`, `RecordPlaced`, `RunHeldPlaced`, `BodyPlaced`,
`WaitPlaced`), and each occurrence record it adds is placed and keeps an older record's identity, element and instance
root or takes an identity nothing refers to yet (`OccurrenceFits`). Work the state held keeps its placement where its
scope occurrence keeps its instance root (`PlacedLane.carry`), and a scope occurrence entered later is none it names,
since that work names issued scope occurrences only. Nothing executable imports this module.
-/

@[expose] public section

/-! ## Proofs: the former lanes, where anchors place work

What the placement lane (`Kernel.Proofs.Former.PlacedLane`) gives the anchors the features name. Under
`ReferencesPlaced` a reference (`Laws.Flow.Linked`) keeps an element in its anchor's process (`linked_same`); what a lane
state holds places its anchor where it lies (`anchoredBy_placed`), and so does what a held lane state held
(`anchored_placed`). A path of `Laws.Compensation.InstanceLinked` keeps the instance root (`instanceLinked_root`), so a
record stored where `Laws.Compensation.StoredFrom` says is placed where it is stored (`recordFrom_placed`).
-/

namespace Kernel.Proofs.Former

open Kernel
open Kernel.Laws.IL (definitionAt ReferencesPlaced)
open Kernel.Laws.State (WellFormed scopeIds InstanceIn)
open Kernel.Laws.Compensation (recordElements InstanceLinked RecordHeld RecordFrom Uncalled)

/-! ## Instance roots -/

/-- A scope occurrence an `InstanceLinked` edge may leave calls no instance in a lane state. -/
theorem calledApart_uncalled {program : Program} {s : State} (apart : CalledApart program s) {entry : ScopeOccurrence}
    (member : entry ∈ s.scopes) (free : Uncalled program s entry) : entry.calledInstance = none := by
  cases called : entry.calledInstance with
  | none => rfl
  | some name =>
    have split := apart entry member (by simp [called])
    rcases free with none | ⟨element, named, isScope⟩ | ⟨owner, owns, link, isScope⟩
    · rw [called] at none; cases none
    · simp [Option.isNone_iff_eq_none.mp (split.1 element named)] at isScope
    · simp [Option.isNone_iff_eq_none.mp (split.2 owner owns link)] at isScope

/-- An `InstanceLinked` path keeps the instance root in a lane state. -/
theorem instanceLinked_root {program : Program} {s : State} (formed : WellFormed program s)
    (apart : CalledApart program s) {x y : ScopeOccurrenceId} (linked : InstanceLinked program s x y) :
    s.instanceRoot x = s.instanceRoot y := by
  induction linked with
  | refl => rfl
  | parent entry parent member link free => exact instanceRoot_child formed member (calledApart_uncalled apart member free) link
  | owner entry owner member owns link free =>
    exact instanceRoot_child formed member (calledApart_uncalled apart member free)
      (formed.ownedBelow entry member owner owns link)
  | symm _ back => exact back.symm
  | trans _ _ left right => exact left.trans right

/-- A scope occurrence's parent stands. -/
theorem parent_present {program : Program} {s : State} (formed : WellFormed program s) {entry : ScopeOccurrence}
    (member : entry ∈ s.scopes) {parent : ScopeOccurrenceId} (link : entry.parent = some parent) :
    parent ∈ scopeIds s := by
  have up := formed.rooted.2.2 entry member
  have other : entry.id ≠ State.root := fun same => by
    rw [(formed.rooted.2.1 entry member).mpr same] at link; cases link
  exact Laws.State.Within.present (Laws.State.Within.through formed.distinct.scopes member link up other) formed.rooted.1

/-- `PlacedLane.scopes`, read only where the parent stands, says of a well-formed state what it says unguarded: every
parent stands there. -/
theorem scopes_unguarded {program : Program} {s : State} (formed : WellFormed program s) :
    (∀ entry ∈ s.scopes, ∀ element parent, entry.element = some element → entry.parent = some parent →
      parent ∈ scopeIds s → PlacedIn program s element parent) ↔
    ∀ entry ∈ s.scopes, ∀ element parent, entry.element = some element → entry.parent = some parent →
      PlacedIn program s element parent :=
  ⟨fun guarded entry member element parent named link =>
    guarded entry member element parent named link (parent_present formed member link),
   fun unguarded entry member element parent named link _ => unguarded entry member element parent named link⟩

/-- The ends of an `InstanceLinked` path are one scope occurrence, or both stand. -/
theorem instanceLinked_present {program : Program} {s : State} (formed : WellFormed program s)
    {x y : ScopeOccurrenceId} (linked : InstanceLinked program s x y) : x = y ∨ x ∈ scopeIds s ∧ y ∈ scopeIds s := by
  induction linked with
  | refl => exact .inl rfl
  | parent entry parent member link _ => exact .inr ⟨List.mem_map.mpr ⟨entry, member, rfl⟩, parent_present formed member link⟩
  | owner entry owner member owns _ _ =>
    exact .inr ⟨List.mem_map.mpr ⟨entry, member, rfl⟩, formed.owned.occurrenceScopes owner owns⟩
  | symm _ back => exact back.imp Eq.symm And.symm
  | trans _ _ left right =>
    rcases left with rfl | ⟨here, there⟩ <;> rcases right with rfl | ⟨here', there'⟩
    · exact .inl rfl
    · exact .inr ⟨here', there'⟩
    · exact .inr ⟨here, there⟩
    · exact .inr ⟨here, there'⟩

/-- A called root is its own instance root. -/
theorem instanceRoot_called {program : Program} {s : State} (formed : WellFormed program s) {root : ScopeOccurrence}
    (member : root ∈ s.scopes) {name : InstanceName} (called : root.calledInstance = some name) :
    s.instanceRoot root.id = root.id := by
  have reading := InstanceIn.called root name member called
  rw [instanceRoot_chain reading formed.distinct.scopesKeyed reading.mem]
  simp [chainRoot, called]

/-- The process root is its own instance root. -/
theorem instanceRoot_root {program : Program} {s : State} (formed : WellFormed program s) :
    s.instanceRoot State.root = State.root := by
  obtain ⟨entry, member, named⟩ := List.mem_map.mp formed.rooted.1
  have parentless := (formed.rooted.2.1 entry member).mpr named
  rw [← named]
  cases called : entry.calledInstance with
  | some name => exact instanceRoot_called formed member called
  | none =>
    have reading := InstanceIn.root entry member called parentless
    rw [instanceRoot_chain reading formed.distinct.scopesKeyed reading.mem]
    simp [chainRoot, called, named]

/-- Two members of a list whose images are pairwise distinct are one when their images are. -/
theorem nodup_map_unique {α β : Type} {f : α → β} :
    ∀ {list : List α}, (list.map f).Nodup → ∀ {a b : α}, a ∈ list → b ∈ list → f a = f b → a = b
  | [], _, _, _, inside, _, _ => absurd inside List.not_mem_nil
  | _ :: rest, nodup, _, _, first, second, same => by
    rw [List.map_cons, List.nodup_cons] at nodup
    rcases List.mem_cons.mp first with rfl | inFirst <;> rcases List.mem_cons.mp second with rfl | inSecond
    · rfl
    · exact absurd (List.mem_map.mpr ⟨_, inSecond, same.symm⟩) nodup.1
    · exact absurd (List.mem_map.mpr ⟨_, inFirst, same⟩) nodup.1
    · exact nodup_map_unique nodup.2 inFirst inSecond same

/-- Under unique element identifiers (`Laws.MultiInstance.IdsUnique`) `Program.element?` finds every element by its
own identifier. -/
theorem element?_member {program : Program} (ids : Laws.MultiInstance.IdsUnique program) {element : Element}
    (member : element ∈ program.elements) : program.element? element.header.id = some element :=
  Laws.IL.element?_unique member rfl fun _ other named => nodup_map_unique ids.headers other member named

/-- An element of the process the instance entry of a called root records is placed in that called root. -/
theorem placed_called {program : Program} {s : State} (formed : WellFormed program s)
    {root : ScopeOccurrence} (member : root ∈ s.scopes) {name : InstanceName} (called : root.calledInstance = some name)
    {entry : InstanceData} (inside : s.slots.instances[root.id]? = some entry) {element : ElementId}
    (same : definitionAt program element = entry.definition) : PlacedIn program s element root.id :=
  fun other found => by
    rw [instanceRoot_called formed member called, inside] at found
    rw [← Option.some.inj found]
    exact same

/-! ## Anchors -/

/-- Every flow an element or boundary lists leaves it under `ReferencesPlaced`. -/
theorem lists_source {program : Program} (refs : ReferencesPlaced program) {anchor : ElementId} {flow : FlowId}
    (lists : Laws.Flow.Lists program anchor flow) : program.source? flow = some anchor := by
  rcases lists with ⟨element, found, listed⟩ | ⟨host, member, envelope, rest⟩
  · refine refs.outgoing anchor element found flow ?_
    rcases listed with out | defaulted | ⟨header, payload, typed, offered⟩
    · exact out
    · obtain ⟨envelope, has, named⟩ := Option.bind_eq_some_iff.mp defaulted
      exact refs.defaults anchor element envelope flow found has named
    · rw [Laws.Step.gateway?_outgoing typed]
      rcases offered with out | ⟨candidates, default, kind, chosen⟩
      · exact out
      · exact refs.candidates anchor element header payload candidates default found typed kind flow chosen
  · obtain ⟨has, boundary, declared, rest⟩ := rest
    obtain ⟨named, out⟩ := rest
    exact named ▸ refs.declared_leaves member has declared flow out

/-- A reference keeps an element in its anchor's process under `ReferencesPlaced`. -/
theorem linked_same {program : Program} (refs : ReferencesPlaced program) {anchor element : ElementId}
    (linked : Laws.Flow.Linked program anchor element) : definitionAt program element = definitionAt program anchor := by
  rcases linked with rfl | ⟨child, inside, named⟩ | ⟨child, inside, named⟩ | ⟨host, envelope, found, rest⟩ |
      ⟨flow, lists, ends⟩ | ⟨found, envelope, located, rest⟩
  · rfl
  · rw [← named]
    exact refs.children anchor child inside
  · rw [← named]
    exact (refs.children element child inside).symm
  · obtain ⟨has, boundary, declared, named⟩ := rest
    rw [← named, refs.declared_placed (Laws.IL.element?_mem found) has declared, Laws.IL.element?_header found]
  · obtain ⟨declared, member, leaves, enters⟩ := Laws.IL.source?_target? (lists_source refs lists) ends
    rw [← enters, ← leaves]
    exact refs.flows declared member
  · obtain ⟨has, handler⟩ := rest
    rw [refs.handlers found (Laws.IL.element?_mem located) envelope has element handler, Laws.IL.element?_header located]

/-- An element a scope occurrence that stands declares (`State.childrenOf`) is placed there. -/
theorem childrenOf_placed {program : Program} {s : State} (refs : ReferencesPlaced program)
    (formed : WellFormed program s) (lane : PlacedLane program s) {scope : ScopeOccurrenceId} {child : Element}
    (inside : child ∈ s.childrenOf program scope) (stands : scope ∈ scopeIds s) :
    PlacedIn program s child.header.id scope := by
  obtain ⟨entry, member, named⟩ := List.mem_map.mp stands
  have found := Laws.State.scopeOf?_of_mem formed.distinct.scopesKeyed member
  subst named
  rcases Laws.State.childrenOf_cases inside with ⟨entry', found', called, rest⟩ | ⟨unbound, children⟩
  · rw [found] at found'
    cases found'
    obtain ⟨bound, boundFound, definition, rest⟩ := rest
    obtain ⟨binds, rest⟩ := rest
    obtain ⟨process, processFound, top⟩ := rest
    obtain ⟨name, calledName⟩ := Option.isSome_iff_exists.mp called
    have defined : process.definition = definition := by simpa using List.find?_some processFound
    exact placed_called formed member calledName boundFound
      (by rw [refs.processChildren process (List.mem_of_find?_eq_some processFound) child top, binds, defined])
  rw [found, Option.bind_some] at children
  rcases elementOf : entry.element with _ | element
  · rw [elementOf] at children
    have rootId := (formed.rooted.2.1 entry member).mp ((lane.rootBare entry member).mp elementOf)
    intro other found
    rw [rootId, instanceRoot_root formed] at found
    rw [refs.rootChildren child children]
    exact ((lane.rootDefinition _ other found).mp rfl).symm
  rw [elementOf] at children
  refine PlacedIn.alike ?_ (refs.children element child children)
  rcases parentOf : entry.parent with _ | parent
  · rw [(lane.rootBare entry member).mpr parentOf] at elementOf
    cases elementOf
  rcases calledOf : entry.calledInstance with _ | name
  · exact (lane.scopes entry member element parent elementOf parentOf (parent_present formed member parentOf)).rooted
      (instanceRoot_child formed member calledOf parentOf)
  obtain ⟨bound, boundFound⟩ := lane.placed.entered entry member (by simp [calledOf])
  have notRoot : entry.id ≠ State.root := fun same => by
    rw [(formed.rooted.2.1 entry member).mpr same] at parentOf
    cases parentOf
  have none := unbound entry found (by simp [calledOf]) bound boundFound
  exact absurd ((lane.rootDefinition _ bound boundFound).mpr none) notRoot

/-- An element at the top level of the process a called root runs (`Laws.Flow.CalledAnchor`) is placed there. -/
theorem calledAnchor_placed {program : Program} {s : State} (refs : ReferencesPlaced program)
    (formed : WellFormed program s) {anchor : ElementId} {scope : ScopeOccurrenceId}
    (called : Laws.Flow.CalledAnchor program s anchor scope) : PlacedIn program s anchor scope := by
  obtain ⟨rootFacts, entry, inside, rest⟩ := called
  obtain ⟨root, member, named, isCalled⟩ := rootFacts
  obtain ⟨process, processMem, rest⟩ := rest
  obtain ⟨binds, child, top, childNamed⟩ := rest
  obtain ⟨name, calledName⟩ := Option.isSome_iff_exists.mp isCalled
  rw [← named]
  exact placed_called formed member calledName (named ▸ inside)
    (by rw [← childNamed, refs.processChildren process processMem child top, binds])

/-- A record's subject and handler are among the elements it names. -/
theorem subject_mem (record : Compensable) : record.subject ∈ recordElements record := by
  rw [Laws.Compensation.recordElements_eq]
  exact List.mem_cons_self ..

theorem handler_mem {record : Compensable} {handler : ElementId} (named : record.handler = some handler) :
    handler ∈ recordElements record := by
  rw [Laws.Compensation.recordElements_eq, named]
  simp

/-- What a lane state holds places its anchor where it lies (`Laws.Flow.AnchoredBy`). -/
theorem anchoredBy_placed {program : Program} {s : State} (refs : ReferencesPlaced program)
    (formed : WellFormed program s) (lane : PlacedLane program s) {anchor : ElementId} {scope : ScopeOccurrenceId}
    (anchored : Laws.Flow.AnchoredBy program s anchor scope) (stands : scope ∈ scopeIds s) :
    PlacedIn program s anchor scope := by
  rcases anchored with ⟨occurrence, member, rfl, rfl⟩ | ⟨entry, member, named, link⟩ | ⟨-, child, inside, rfl⟩ | called |
      ⟨run, member, rfl, rfl⟩ | ⟨run, member, rfl, rest⟩
  · exact lane.placed.occurrences occurrence member
  · rcases link with link | ⟨rfl, free⟩
    · exact lane.scopes entry member anchor scope named link (parent_present formed member link)
    rcases parentOf : entry.parent with _ | parent
    · rw [(lane.rootBare entry member).mpr parentOf] at named
      cases named
    exact (lane.scopes entry member anchor parent named parentOf (parent_present formed member parentOf)).rooted
      (instanceRoot_child formed member free.1 parentOf)
  · exact childrenOf_placed refs formed lane inside stands
  · exact calledAnchor_placed refs formed called
  · exact lane.runs run member stands
  · obtain ⟨completion, record, pending, names⟩ := rest
    refine lane.pending run member stands record (Laws.State.Keyed.mem_values_iff.mpr ⟨completion, pending⟩) anchor ?_
    rcases names with rfl | named
    · exact subject_mem record
    · exact handler_mem named

/-- Work anchored where a scope occurrence that stands lies, read under the lane (`Laws.Flow.Anchored`), is placed
there. -/
theorem anchored_placed {program : Program} {s : State} (refs : ReferencesPlaced program)
    (formed : WellFormed program s) (lane : PlacedLane program s) {element : ElementId} {scope : ScopeOccurrenceId}
    (anchored : Laws.Flow.Anchored (fun t => WellFormed program t ∧ PlacedLane program t) program s element scope)
    (stands : scope ∈ scopeIds s) : PlacedIn program s element scope := by
  obtain ⟨anchor, linked, source⟩ := anchored
  refine PlacedIn.alike ?_ (linked_same refs linked)
  rcases source with here | ⟨held, holds, rest⟩
  · exact anchoredBy_placed refs formed lane here stands
  obtain ⟨-, scopes, instances, there⟩ := rest
  have present : scope ∈ scopeIds held := by
    obtain ⟨entry, member, named⟩ := List.mem_map.mp stands
    exact List.mem_map.mpr ⟨entry, scopes entry member, named⟩
  have placed : PlacedIn program held anchor scope := by
    rcases there with by_ | ⟨raised, origin, queued, rest⟩
    · exact anchoredBy_placed refs holds.1 holds.2 by_ present
    · obtain ⟨rfl, rfl⟩ := rest
      exact holds.2.raises raised origin queued present
  exact placed.transport instances (instanceRoot_wider formed stands holds.1.distinct.scopesKeyed scopes).symm

/-! ## Stored records -/

/-- Elements a record a lane state holds names, where `Laws.Compensation.RecordHeld` says, are placed where it is
linked to. -/
theorem recordHeld_placed {program : Program} {s : State} (formed : WellFormed program s) (lane : PlacedLane program s)
    {elements : List ElementId} {scope : ScopeOccurrenceId} (held : RecordHeld program s elements scope)
    (stands : scope ∈ scopeIds s) : ∀ element ∈ elements, PlacedIn program s element scope := by
  obtain ⟨source, at_, holding, rest⟩ := held
  obtain ⟨linked, names⟩ := rest
  intro element named
  have present : at_ ∈ scopeIds s := by
    rcases instanceLinked_present formed linked with same | ⟨here, _⟩
    · exact same ▸ stands
    · exact here
  have placed : PlacedIn program s element at_ := by
    rcases holding with ⟨retained, rfl⟩ | ⟨run, member, pending, rfl⟩
    · exact lane.records source retained present element (names element named)
    · exact lane.pending run member present source pending element (names element named)
  exact placed.rooted (instanceLinked_root formed lane.calledApart linked).symm

/-- A record stored where `Laws.Compensation.RecordFrom` says is placed where it is stored. -/
theorem recordFrom_placed {program : Program} {s : State} (refs : ReferencesPlaced program)
    (formed : WellFormed program s) (lane : PlacedLane program s) {record : Compensable} {scope : ScopeOccurrenceId}
    (from_ : RecordFrom program s record scope) (stands : scope ∈ scopeIds s) :
    ∀ element ∈ recordElements record, PlacedIn program s element scope := by
  rcases from_ with held | ⟨occurrence, member, subject, rest⟩
  · exact recordHeld_placed formed lane held stands
  obtain ⟨linked, handled, children⟩ := rest
  have here : PlacedIn program s occurrence.element scope :=
    PlacedIn.rooted (show PlacedIn program s occurrence.element occurrence.scope from lane.placed.occurrences occurrence member)
      (instanceLinked_root formed lane.calledApart linked).symm
  intro element named
  rw [Laws.Compensation.recordElements_eq] at named
  rcases List.mem_cons.mp named with rfl | named
  · exact subject ▸ here
  rcases List.mem_append.mp named with handler | child
  · obtain ⟨host, inside, header, rest⟩ := handled element (by simpa using handler)
    obtain ⟨envelope, has, listed⟩ := rest
    exact here.alike (by rw [refs.handlers host inside envelope has element listed, header, subject])
  · obtain ⟨child, inside, named⟩ := List.mem_flatMap.mp child
    exact recordHeld_placed formed lane (children child inside) stands element named

end Kernel.Proofs.Former

namespace Kernel.Proofs.Former

open Kernel
open Kernel.Laws.IL (definitionAt)
open Kernel.Laws.State (WellFormed scopeIds Queued)
open Kernel.Laws.Compensation (recordElements)

/-- A reservation of `element` in `scope`, leaving by `leave`, as the lane reads one (`PlacedLane.occurs`,
`PlacedLane.issued`). -/
def OccurPlaced (program : Program) (s : State) (element : ElementId) (scope : ScopeOccurrenceId) (leave : Leave) :
    Prop :=
  ((scope ∈ scopeIds s → PlacedIn program s element scope) ∧
    ∀ selected, leave = .flows selected → ∀ flow ∈ selected, Laws.Flow.Lists program element flow) ∧
    Laws.State.ScopeIssued s scope

/-- A resume as the lane reads one: a reservation it makes, and a completion by no named flow. -/
def ResumePlaced (program : Program) (s : State) (resume : Option Resume) : Prop :=
  (∀ element scope leave, resume = some (.occur element scope leave) → OccurPlaced program s element scope leave) ∧
    ∀ id leave, resume = some (.complete id leave) → Unnamed leave

/-- A queued signal as the lane reads one. -/
structure SignalPlaced (program : Program) (s : State) (signal : Signal) : Prop where
  begin : ∀ request, signal = .begin request → request.scope ∈ scopeIds s → BeginPlaced program s request
  occur : ∀ element scope leave writes rule offers, signal = .occur element scope leave writes rule offers →
    OccurPlaced program s element scope leave
  compensate : ∀ scope activity trigger leave resume, signal = .compensate scope activity trigger leave resume →
    ResumePlaced program s resume
  complete : ∀ id selected writes rule, signal = .complete id (.flows selected) writes rule →
    ∀ occurrence ∈ s.occurrences, occurrence.id = id → ∀ flow ∈ selected, ∀ target,
      program.target? flow = some target → PlacedIn program s target occurrence.scope
  raise : ∀ raised origin, signal = .raise raised origin →
    (origin.scope ∈ scopeIds s → PlacedIn program s origin.element origin.scope) ∧ Laws.State.ScopeIssued s origin.scope

/-- A work-stack entry as the lane reads one. -/
structure TokenPlaced (program : Program) (s : State) (token : Token) : Prop where
  flow : ∀ flow scope source, token = .flow flow scope source → ∀ target, program.target? flow = some target →
    PlacedIn program s target scope
  begin : ∀ request, token = .begin request → request.scope ∈ scopeIds s → BeginPlaced program s request

/-- A retained compensation record as the lane reads one. -/
def RecordPlaced (program : Program) (s : State) (record : Compensable) : Prop :=
  (record.scope ∈ scopeIds s → ∀ element ∈ recordElements record, PlacedIn program s element record.scope) ∧
    Laws.State.ScopeIssued s record.scope

/-- A compensation run as the lane reads one. -/
def RunHeldPlaced (program : Program) (s : State) (run : CompensationRun) : Prop :=
  (run.scope ∈ scopeIds s → ∀ record ∈ run.pending.values, ∀ element ∈ recordElements record,
    PlacedIn program s element run.scope) ∧ ResumePlaced program s run.resume ∧
    (run.pending ≠ ∅ → Laws.State.ScopeIssued s run.scope)

/-- A Multi-Instance run as the lane reads one. -/
def BodyPlaced (program : Program) (s : State) (run : MultiInstanceRun) : Prop :=
  (run.scope ∈ scopeIds s → PlacedIn program s run.element run.scope) ∧ Laws.State.ScopeIssued s run.scope

/-- A join wait as the lane reads one. -/
def WaitPlaced (program : Program) (s : State) (waiting : Parked) : Prop :=
  ∀ occurrence ∈ s.occurrences, occurrence.id = waiting.occurrence → occurrence.scope = waiting.occurrence.scope ∧ ∀ target,
    program.target? waiting.flow = some target → PlacedIn program s target occurrence.scope

/-- An occurrence record `t` holds that `s` lacks, as the lane reads one: placed, in a scope occurrence of `s`, with an
incoming flow of its element's process, and the record of an identity, element and scope occurrence `s` held, or of an
identity nothing `s` queues or slots claims (`Laws.State.Unclaimed`) whose records in `s` are unbegun, or of one `s`
has not issued. -/
structure OccurrenceFits (program : Program) (s t : State) (occurrence : Occurrence) : Prop where
  placed : PlacedIn program t occurrence.element occurrence.scope
  stands : occurrence.scope ∈ scopeIds s
  incoming : ∀ flow target, occurrence.incoming = some flow → program.target? flow = some target →
    definitionAt program target = definitionAt program occurrence.element
  source : (∃ old ∈ s.occurrences, old.id = occurrence.id ∧ old.element = occurrence.element ∧
    old.scope = occurrence.scope) ∨ (Laws.State.Unclaimed s occurrence.id ∧
      ∀ old ∈ s.occurrences, old.id = occurrence.id → old.begun = false) ∨ ¬ Laws.State.OccurrenceIssued s occurrence.id

/-- What the lane says of the scope occurrences and instance entries alone. -/
structure Standing (program : Program) (s : State) : Prop where
  rooted : ∃ data, s.slots.instances[State.root]? = some data
  entered : ∀ root ∈ s.scopes, root.calledInstance.isSome → ∃ data, s.slots.instances[root.id]? = some data
  rootsIssued : ∀ root ∈ s.slots.instances, Laws.State.ScopeIssued s root
  rootDefinition : ∀ root data, s.slots.instances[root]? = some data → (root = State.root ↔ data.definition = none)
  scopes : ∀ entry ∈ s.scopes, ∀ element parent, entry.element = some element → entry.parent = some parent →
    parent ∈ scopeIds s → PlacedIn program s element parent
  calledApart : CalledApart program s
  rootBare : ∀ entry ∈ s.scopes, entry.element = none ↔ entry.parent = none
  rootsStanding : RootsStanding s

/-- A lane state's standing part. -/
theorem PlacedLane.standing {program : Program} {s : State} (lane : PlacedLane program s) : Standing program s :=
  ⟨lane.placed.rooted, lane.placed.entered, lane.rootsIssued, lane.rootDefinition, lane.scopes,
    lane.calledApart, lane.rootBare, lane.rootsStanding⟩

/-- The instance root of a scope occurrence of a well-formed state was issued. -/
theorem instanceRoot_issued {program : Program} {s : State} (formed : WellFormed program s) {x : ScopeOccurrenceId}
    (present : x ∈ scopeIds s) : Laws.State.ScopeIssued s (s.instanceRoot x) := by
  obtain ⟨name, chain, reading, rest⟩ := Laws.State.instanceIn_exists formed present
  rw [instanceRoot_chain reading formed.distinct.scopesKeyed reading.mem]
  have root : Laws.State.ScopeIssued s State.root := by
    obtain ⟨entry, member, named⟩ := List.mem_map.mp formed.rooted.1
    exact named ▸ formed.issued.scopes entry member
  unfold chainRoot
  split
  · rename_i last found
    split
    · exact formed.issued.scopes last (reading.mem last (List.mem_of_getLast? found))
    · exact root
  · exact root

/-- The scope occurrence a flow token of a well-formed state lies in stands. -/
theorem flow_present {program : Program} {s : State} (formed : WellFormed program s) {flow : FlowId}
    {scope : ScopeOccurrenceId} {source : Option FlowSource} (member : Token.flow flow scope source ∈ (Laws.State.allQueuedTokens s)) :
    scope ∈ scopeIds s :=
  Laws.State.busyScope_flow flow scope source ▸ formed.owned.tokenScopes _ member

/-- A scope occurrence of a well-formed state was issued. -/
theorem present_issued {program : Program} {s : State} (formed : WellFormed program s) {x : ScopeOccurrenceId}
    (present : x ∈ scopeIds s) : Laws.State.ScopeIssued s x := by
  obtain ⟨entry, member, rfl⟩ := List.mem_map.mp present
  exact formed.issued.scopes entry member

section Carry

variable {program : Program} {s t : State}

/-- A reservation still to be made in `t` is one `s` held or one `t` places. -/
theorem occurAt_carry (signals : ∀ signal ∈ (Laws.State.allSignals t), signal ∈ (Laws.State.allSignals s) ∨ SignalPlaced program t signal)
    (runs : ∀ run ∈ t.slots.compensation.runs, run ∈ s.slots.compensation.runs ∨ RunHeldPlaced program t run)
    {element : ElementId} {scope : ScopeOccurrenceId} {leave : Leave} (pending : OccurAt t element scope leave) :
    OccurAt s element scope leave ∨ OccurPlaced program t element scope leave := by
  rcases pending with ⟨writes, rule, offers, queued⟩ | resumed | ⟨run, member, resumes⟩
  · exact (signals _ queued).imp (fun old => .inl ⟨writes, rule, offers, old⟩) fun placed => placed.occur _ _ _ _ _ _ rfl
  · obtain ⟨scope', rest⟩ := Laws.Step.mem_resumesOf.mp resumed
    obtain ⟨activity, trigger, leave', queued⟩ := rest
    exact (signals _ queued).imp (fun old => .inr (.inl (Laws.Step.mem_resumesOf.mpr ⟨_, _, _, _, old⟩)))
      fun placed => (placed.compensate _ _ _ _ _ rfl).1 _ _ _ rfl
  · exact (runs run member).imp (fun old => .inr (.inr ⟨run, old, resumes⟩)) fun placed => placed.2.1.1 _ _ _ resumes

/-- A completion resume queued in `t` names no flow, when `s`'s and the ones `t` adds do not. -/
theorem compensates_carry (lane : PlacedLane program s)
    (signals : ∀ signal ∈ (Laws.State.allSignals t), signal ∈ (Laws.State.allSignals s) ∨ SignalPlaced program t signal) {id : OccurrenceId} {leave : Leave}
    (resumed : some (Resume.complete id leave) ∈ Laws.Step.resumesOf (Laws.State.allSignals t)) : Unnamed leave := by
  obtain ⟨scope, rest⟩ := Laws.Step.mem_resumesOf.mp resumed
  obtain ⟨activity, trigger, leave', queued⟩ := rest
  rcases signals _ queued with old | placed
  · exact lane.compensates id leave (Laws.Step.mem_resumesOf.mpr ⟨_, _, _, _, old⟩)
  · exact (placed.compensate _ _ _ _ _ rfl).2 id leave rfl

/-- The placement lane carries to a state whose standing part holds (`Standing`), that issued no less, whose scope
occurrences of `s` keep their instance roots and whose others `s` has not issued, whose instance entries `s` holds or
are rooted at identities `s` has not issued, and whose occurrence records and work `s` holds or `t` places. -/
theorem PlacedLane.carry (formed : WellFormed program s) (lane : PlacedLane program s) (standing : Standing program t)
    (grows : Laws.State.ScopeGrows s t) (present : ∀ x ∈ scopeIds t, x ∈ scopeIds s ∨ ¬ Laws.State.ScopeIssued s x)
    (roots : ∀ x ∈ scopeIds t, x ∈ scopeIds s → t.instanceRoot x = s.instanceRoot x)
    (instances : ∀ root data, t.slots.instances[root]? = some data →
      s.slots.instances[root]? = some data ∨ ¬ Laws.State.ScopeIssued s root)
    (occurrences : ∀ o ∈ t.occurrences, o ∈ s.occurrences ∨ OccurrenceFits program s t o)
    (lying : ∀ o ∈ t.occurrences, o.scope ∈ scopeIds t)
    (flowScopes : ∀ flow scope source, Token.flow flow scope source ∈ (Laws.State.allQueuedTokens t) →
      Token.flow flow scope source ∈ (Laws.State.allQueuedTokens s) →
      scope ∈ scopeIds t)
    (signals : ∀ signal ∈ (Laws.State.allSignals t), signal ∈ (Laws.State.allSignals s) ∨ SignalPlaced program t signal)
    (tokens : ∀ token ∈ (Laws.State.allQueuedTokens t), token ∈ (Laws.State.allQueuedTokens s) ∨ TokenPlaced program t token)
    (runs : ∀ run ∈ t.slots.compensation.runs, run ∈ s.slots.compensation.runs ∨ RunHeldPlaced program t run)
    (retained : ∀ record ∈ t.slots.compensation.retained.values,
      record ∈ s.slots.compensation.retained.values ∨ RecordPlaced program t record)
    (bodies : ∀ run ∈ t.slots.multiInstances, run ∈ s.slots.multiInstances ∨ BodyPlaced program t run)
    (parked : ∀ waiting ∈ t.slots.parked, waiting ∈ s.slots.parked ∨ WaitPlaced program t waiting) :
    PlacedLane program t := by
  have move : ∀ {element x}, x ∈ scopeIds t → x ∈ scopeIds s → PlacedIn program s element x →
      PlacedIn program t element x := fun stands old placed data found => by
    rw [roots _ stands old] at found
    rcases instances _ data found with kept | fresh
    · exact placed data kept
    · exact absurd (instanceRoot_issued formed old) fresh
  have guarded : ∀ {element x}, Laws.State.ScopeIssued s x → x ∈ scopeIds t → (x ∈ scopeIds s → PlacedIn program s element x) →
      PlacedIn program t element x := fun below stands placed => by
    rcases present _ stands with old | fresh
    · exact move stands old (placed old)
    · exact absurd below fresh
  have keyed : ∀ {id}, Laws.State.OccurrenceIssued s id → (Laws.State.Unclaimed s id → False) → ∀ o ∈ t.occurrences, o.id = id →
      ∃ old ∈ s.occurrences, old.id = id ∧ old.scope = o.scope := fun below claimed o member named => by
    rcases occurrences o member with old | fits
    · exact ⟨o, old, named, rfl⟩
    rcases fits.source with ⟨twin, inside, same, kept⟩ | ⟨unclaimed, -⟩ | fresh
    · exact ⟨twin, inside, same.trans named, kept.2⟩
    · exact absurd (named ▸ unclaimed) claimed
    · exact absurd (named ▸ below) fresh
  have waitKeyed : ∀ waiting ∈ s.slots.parked, ∀ o ∈ t.occurrences, o.id = waiting.occurrence →
      ∃ old ∈ s.occurrences, old.id = waiting.occurrence ∧ old.scope = o.scope := fun waiting old =>
    keyed (formed.settled.parked waiting old).1 fun unclaimed => unclaimed.2.2 (.inl ⟨waiting, old, rfl⟩)
  have begins : ∀ request, Queued s request → request.scope ∈ scopeIds t → BeginPlaced program t request :=
    fun request queued stands => by
      have below := formed.claimed.scopesIssued request queued
      rcases present _ stands with old | fresh
      · have placed := lane.begins request queued old
        refine ⟨move stands old placed.element, fun o member same => ?_, placed.incoming⟩
        rcases occurrences o member with kept | fits
        · exact move stands old (placed.reserved o kept same)
        have named : o.id ∈ Laws.State.names request := by simp [Laws.State.names, same]
        rcases fits.source with ⟨twin, inside, same', kept⟩ | ⟨unclaimed, -⟩ | fresh
        · exact move stands old (kept.1 ▸ placed.reserved twin inside (same' ▸ same))
        · exact absurd named (unclaimed.1 request queued)
        · exact absurd ((formed.claimed.named request queued).2 o.id named).1.1 fresh
      · exact absurd below fresh
  refine ⟨⟨⟨standing.rooted, standing.entered, fun o member => ?_⟩, standing.rootsIssued,
    standing.rootDefinition, standing.scopes, fun o member => ?_, fun waiting member => ?_, fun run member => ?_⟩,
    fun flow scope source target member ends => ?_, fun request queued stands => ?_, fun element scope leave pending => ?_,
    fun id selected writes rule queued => ?_, fun _ _ resumed => compensates_carry lane signals resumed,
    fun record member stands => ?_, fun run member stands record inside => ?_, standing.calledApart, standing.rootBare,
    fun run member stands => ?_, fun raised origin queued stands => ?_, fun x work => ?_,
    fun waiting member o inside named => ?_, standing.rootsStanding⟩
  · rcases occurrences o member with old | fits
    · exact move (lying o member) (formed.owned.occurrenceScopes o old) (lane.placed.occurrences o old)
    · exact fits.placed
  · rcases occurrences o member with old | fits
    · exact lane.incoming o old
    · exact fits.incoming
  · rcases parked waiting member with old | placed
    · intro o inside named target ends
      obtain ⟨twin, kept, same, scope⟩ := waitKeyed waiting old o inside named
      exact move (lying o inside) (scope ▸ formed.owned.occurrenceScopes twin kept)
        (scope ▸ lane.parked waiting old twin kept same target ends)
    · exact fun o inside named => (placed o inside named).2
  · rcases runs run member with old | placed
    · exact lane.resumes run old
    · exact placed.2.1.2
  · rcases tokens _ member with old | placed
    · exact move (flowScopes flow scope source member old) (flow_present formed old) (lane.tokens flow scope source target old ends)
    · exact placed.flow flow scope source rfl target ends
  · rcases queued with signalled | deferred
    · rcases signals _ signalled with old | placed
      · exact begins request (.inl old) stands
      · exact placed.begin request rfl stands
    · rcases tokens _ deferred with old | placed
      · exact begins request (.inr old) stands
      · exact placed.begin request rfl stands
  · rcases occurAt_carry signals runs pending with old | placed
    · obtain ⟨placed, listed⟩ := lane.occurs element scope leave old
      exact ⟨fun stands => guarded (lane.issued scope (.inl ⟨element, leave, old⟩)) stands placed, listed⟩
    · exact placed.1
  · rcases signals _ queued with old | placed
    · intro o member named flow inside target ends
      obtain ⟨twin, kept, same, scope⟩ := keyed (formed.queue.completes id _ writes rule old).1
        (fun unclaimed => unclaimed.2.1 _ _ _ old) o member named
      exact move (lying o member) (scope ▸ formed.owned.occurrenceScopes twin kept)
        (scope ▸ lane.completes id selected writes rule old twin kept same flow inside target ends)
    · exact placed.complete id selected writes rule rfl
  · rcases retained record member with old | placed
    · exact fun element named => guarded (lane.issued _ (.inr (.inr (.inl ⟨record, old, rfl⟩)))) stands
        fun present => lane.records record old present element named
    · exact placed.1 stands
  · rcases runs run member with old | placed
    · have pending : run.pending ≠ ∅ := fun empty => by
        rw [empty] at inside
        obtain ⟨_, found⟩ := Laws.State.Keyed.mem_values_iff.mp inside
        simp at found
      exact fun element named => guarded (lane.issued _ (.inr (.inr (.inr (.inl ⟨run, old, rfl, pending⟩))))) stands
        fun present => lane.pending run old present record inside element named
    · exact placed.1 stands record inside
  · rcases bodies run member with old | placed
    · exact guarded (lane.issued _ (.inr (.inr (.inr (.inr ⟨run, old, rfl⟩))))) stands (lane.runs run old)
    · exact placed.1 stands
  · rcases signals _ queued with old | placed
    · exact guarded (lane.issued _ (.inr (.inl ⟨raised, origin, old, rfl⟩))) stands (lane.raises raised origin old)
    · exact (placed.raise raised origin rfl).1 stands
  · have issued : ∀ {y : ScopeOccurrenceId}, Laws.State.ScopeIssued s y → Laws.State.ScopeIssued t y := grows.issued
    rcases work with ⟨element, leave, pending⟩ | ⟨raised, origin, queued, rfl⟩ | ⟨record, member, rfl⟩ |
        ⟨run, member, rfl, pending⟩ | ⟨run, member, rfl⟩
    · rcases occurAt_carry signals runs pending with old | placed
      · exact issued (lane.issued _ (.inl ⟨element, leave, old⟩))
      · exact placed.2
    · rcases signals _ queued with old | placed
      · exact issued (lane.issued _ (.inr (.inl ⟨raised, origin, old, rfl⟩)))
      · exact (placed.raise raised origin rfl).2
    · rcases retained record member with old | placed
      · exact issued (lane.issued _ (.inr (.inr (.inl ⟨record, old, rfl⟩))))
      · exact placed.2
    · rcases runs run member with old | placed
      · exact issued (lane.issued _ (.inr (.inr (.inr (.inl ⟨run, old, rfl, pending⟩)))))
      · exact placed.2.2 pending
    · rcases bodies run member with old | placed
      · exact issued (lane.issued _ (.inr (.inr (.inr (.inr ⟨run, old, rfl⟩)))))
      · exact placed.2
  · rcases parked waiting member with old | placed
    · obtain ⟨twin, kept, same, scope⟩ := waitKeyed waiting old o inside named
      exact scope ▸ lane.waits waiting old twin kept same
    · exact (placed o inside named).1

/-- What a list extended by `extra` holds is the list's or satisfies what `extra`'s members do. -/
theorem listExtended {α : Type} {P : α → Prop} {list extra : List α} (placed : ∀ x ∈ extra, P x) :
    ∀ x ∈ list ++ extra, x ∈ list ∨ P x :=
  fun x member => (List.mem_append.mp member).imp id (placed x)

/-- What a list holds is its own. -/
theorem listKept {α : Type} {P : α → Prop} {list : List α} : ∀ x ∈ list, x ∈ list ∨ P x :=
  fun _ member => .inl member

/-- The lane carries to a state with `s`'s scope occurrences and instance entries that issued no less, whose occurrence
records and work `s` holds or `t` places. -/
theorem PlacedLane.within (formed : WellFormed program s) (lane : PlacedLane program s) (scopeMap : t.scopeMap = s.scopeMap)
    (instances : t.slots.instances = s.slots.instances) (ordinals : t.scopeOrdinals = s.scopeOrdinals)
    (table : Laws.State.TableGrows s t)
    (occurrences : ∀ o ∈ t.occurrences, o ∈ s.occurrences ∨ OccurrenceFits program s t o)
    (signals : ∀ signal ∈ (Laws.State.allSignals t), signal ∈ (Laws.State.allSignals s) ∨ SignalPlaced program t signal)
    (tokens : ∀ token ∈ (Laws.State.allQueuedTokens t), token ∈ (Laws.State.allQueuedTokens s) ∨ TokenPlaced program t token)
    (runs : ∀ run ∈ t.slots.compensation.runs, run ∈ s.slots.compensation.runs ∨ RunHeldPlaced program t run)
    (retained : ∀ record ∈ t.slots.compensation.retained.values,
      record ∈ s.slots.compensation.retained.values ∨ RecordPlaced program t record)
    (bodies : ∀ run ∈ t.slots.multiInstances, run ∈ s.slots.multiInstances ∨ BodyPlaced program t run)
    (parked : ∀ waiting ∈ t.slots.parked, waiting ∈ s.slots.parked ∨ WaitPlaced program t waiting) :
    PlacedLane program t := by
  have scopes := Laws.State.scopes_congr scopeMap
  have ids : scopeIds t = scopeIds s := by unfold scopeIds; rw [scopes]
  have grows : Laws.State.ScopeGrows s t := .of_same ids ordinals table
  have owners : ∀ o ∈ t.occurrences, ∀ entry ∈ s.scopes, entry.occurrence = some o.id →
      ∃ old ∈ s.occurrences, old.id = o.id ∧ old.element = o.element := fun o member entry inside owns => by
    rcases occurrences o member with old | fits
    · exact ⟨o, old, rfl, rfl⟩
    obtain ⟨owner, present, named, begun⟩ := formed.owned.scopeOwners entry inside o.id owns
    rcases fits.source with ⟨twin, kept, same, alike⟩ | ⟨-, unbegun⟩ | fresh
    · exact ⟨twin, kept, same, alike.1⟩
    · rw [unbegun owner present named] at begun; cases begun
    · exact absurd (named ▸ formed.issued.occurrences owner present) fresh
  refine lane.carry formed ⟨?_, ?_, fun root member => grows.issued (lane.rootsIssued root
    (instances ▸ member)), ?_, fun entry member element parent named link stands =>
    (lane.scopes entry (scopes ▸ member) element parent named link (ids ▸ stands)).same scopeMap
      (fun _ _ found => instances ▸ found), fun entry member called => ?_, ?_,
    fun root member => ids ▸ lane.rootsStanding root (instances ▸ member)⟩ grows
    (fun _ member => .inl (ids ▸ member)) (fun x _ _ => instanceRoot_congr scopeMap x)
    (fun _ _ found => .inl (instances ▸ found)) occurrences (fun o member => ?_)
    (fun _ _ _ _ old => ids ▸ flow_present formed old) signals tokens runs retained bodies parked
  · rw [instances]; exact lane.placed.rooted
  · rw [scopes, instances]; exact lane.placed.entered
  · rw [instances]; exact lane.rootDefinition
  · have apart := lane.calledApart entry (scopes ▸ member) called
    refine ⟨apart.1, fun owner inside owns => ?_⟩
    obtain ⟨old, kept, same, element⟩ := owners owner inside entry (scopes ▸ member) owns
    exact element ▸ apart.2 old kept (same ▸ owns)
  · rw [scopes]; exact lane.rootBare
  · rcases occurrences o member with old | fits
    · exact ids ▸ formed.owned.occurrenceScopes o old
    · exact ids ▸ fits.stands

/-- The lane carries to a state that keeps the scope occurrences of `s` outside a region `out` closed downwards, which
leaves `State.root` out, the instance entries rooted outside it, and only occurrences and flow tokens outside `out` and
work `s` holds: what leaving or clearing a scope occurrence keeps. -/
theorem PlacedLane.shrink (formed : WellFormed program s) (lane : PlacedLane program s)
    (out : ScopeOccurrenceId → Prop) (upward : ∀ x y, y ∈ scopeIds s → Laws.State.Within s x y → out y → out x)
    (rootStays : ¬ out State.root) (fewer : Laws.State.ScopesSub t.scopeMap s.scopeMap)
    (scopes : ∀ entry, entry ∈ t.scopes ↔ entry ∈ s.scopes ∧ ¬ out entry.id)
    (instances : Laws.State.Keyed.Sub t.slots.instances s.slots.instances)
    (entries : ∀ root data, s.slots.instances[root]? = some data → ¬ out root → t.slots.instances[root]? = some data)
    (rootsIn : ∀ root ∈ t.slots.instances, ¬ out root)
    (grows : Laws.State.ScopeGrows s t) (occurrences : ∀ o ∈ t.occurrences, o ∈ s.occurrences ∧ ¬ out o.scope)
    (tokens : ∀ token ∈ (Laws.State.allQueuedTokens t), token ∈ (Laws.State.allQueuedTokens s) ∧ ¬ out token.busyScope)
    (signals : ∀ signal ∈ (Laws.State.allSignals t), signal ∈ (Laws.State.allSignals s))
    (runs : ∀ run ∈ t.slots.compensation.runs, run ∈ s.slots.compensation.runs)
    (retained : ∀ record ∈ t.slots.compensation.retained.values, record ∈ s.slots.compensation.retained.values)
    (bodies : ∀ run ∈ t.slots.multiInstances, run ∈ s.slots.multiInstances)
    (parked : ∀ waiting ∈ t.slots.parked, waiting ∈ s.slots.parked) : PlacedLane program t := by
  have present : ∀ {x}, x ∈ scopeIds t → x ∈ scopeIds s ∧ ¬ out x := fun member => by
    obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp member
    obtain ⟨old, free⟩ := (scopes entry).mp inside
    exact ⟨List.mem_map.mpr ⟨entry, old, rfl⟩, free⟩
  have stays : ∀ {x}, x ∈ scopeIds s → ¬ out x → x ∈ scopeIds t := fun member free => by
    obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp member
    exact List.mem_map.mpr ⟨entry, (scopes entry).mpr ⟨inside, free⟩, rfl⟩
  have keyedT : Laws.State.ScopesKeyed t.scopeMap := fewer.keyed formed.distinct.scopesKeyed
  have roots : ∀ x ∈ scopeIds t, x ∈ scopeIds s → t.instanceRoot x = s.instanceRoot x := fun x member old =>
    instanceRoot_transport formed old keyedT fun entry inside within => (scopes entry).mpr
      ⟨inside, fun outside => (present member).2 (upward x entry.id (List.mem_map.mpr ⟨entry, inside, rfl⟩) within
        outside)⟩
  have move : ∀ {element x}, x ∈ scopeIds t → PlacedIn program s element x → PlacedIn program t element x :=
    fun member placed => placed.transport instances (roots _ member (present member).1)
  refine lane.carry formed ⟨?_, fun root member called => ?_,
    fun root member => grows.issued (lane.rootsIssued root (sub_mem instances member)),
    fun root data found => lane.rootDefinition root data (instances _ _ found),
    fun entry member element parent named link stands => move stands (lane.scopes entry ((scopes entry).mp member).1
      element parent named link (present stands).1), fun entry member called => ?_,
    fun entry member => lane.rootBare entry ((scopes entry).mp member).1,
    fun root member => stays (lane.rootsStanding root (sub_mem instances member)) (rootsIn root member)⟩ grows
    (fun _ member => .inl (present member).1) roots (fun _ _ found => .inl (instances _ _ found))
    (fun o member => .inl (occurrences o member).1)
    (fun o member => stays (formed.owned.occurrenceScopes o (occurrences o member).1) (occurrences o member).2)
    (fun flow x source member _ => stays (flow_present formed (tokens _ member).1)
      (Laws.State.busyScope_flow flow x source ▸ (tokens _ member).2))
    (fun _ member => .inl (signals _ member)) (fun _ member => .inl (tokens _ member).1)
    (fun _ member => .inl (runs _ member)) (fun _ member => .inl (retained _ member))
    (fun _ member => .inl (bodies _ member)) (fun _ member => .inl (parked _ member))
  · obtain ⟨data, found⟩ := lane.placed.rooted
    exact ⟨data, entries _ _ found rootStays⟩
  · obtain ⟨old, free⟩ := (scopes root).mp member
    obtain ⟨data, found⟩ := lane.placed.entered root old called
    exact ⟨data, entries _ _ found free⟩
  · have apart := lane.calledApart entry ((scopes entry).mp member).1 called
    exact ⟨apart.1, fun owner inside owns => apart.2 owner (occurrences owner inside).1 owns⟩

/-- The lane carries to a state that enters one scope occurrence `entry` at the identifier `s` issues next, below an
issued parent, with the instance entry it may root, placing its element where its parent stands, and keeps the rest:
what entering a scope occurrence or a called root does. -/
theorem PlacedLane.grown (formed : WellFormed program s) (lane : PlacedLane program s) {entry : ScopeOccurrence}
    {added : Option InstanceData} (scopeMap : t.scopeMap = s.scopeMap.insert entry.id entry)
    (fresh : Laws.State.ScopeFresh s t entry.id)
    (instances : t.slots.instances = added.elim s.slots.instances (s.slots.instances.insert entry.id ·))
    (definedNew : ∀ data, added = some data → data.definition.isSome)
    (enteredNew : entry.calledInstance.isSome → added.isSome)
    (parentIssued : ∀ parent, entry.parent = some parent → Laws.State.ScopeIssued s parent)
    (placedNew : ∀ element parent, entry.element = some element → entry.parent = some parent →
      parent ∈ scopeIds s → PlacedIn program s element parent)
    (calledNew : entry.calledInstance.isSome →
      (∀ element, entry.element = some element → ((program.element? element).bind (·.scope?)).isNone) ∧
        ∀ owner ∈ s.occurrences, entry.occurrence = some owner.id →
          ((program.element? owner.element).bind (·.scope?)).isNone)
    (bareNew : entry.element = none ↔ entry.parent = none) (occurrences : t.occurrences = s.occurrences)
    (signals : Laws.State.allSignals t = Laws.State.allSignals s) (tokens : Laws.State.allQueuedTokens t = Laws.State.allQueuedTokens s)
    (compensation : t.slots.compensation = s.slots.compensation)
    (bodies : t.slots.multiInstances = s.slots.multiInstances) (parked : t.slots.parked = s.slots.parked) :
    PlacedLane program t := by
  have apart : ∀ old ∈ s.scopes, old.id ≠ entry.id := fun old inside same =>
    fresh.1 (same ▸ present_issued formed (List.mem_map.mpr ⟨old, inside, rfl⟩))
  have scopes : ∀ other, other ∈ t.scopes ↔ other ∈ s.scopes ∨ other = entry := fun other => by
    rw [Laws.State.scopes_eq t, scopeMap]
    exact Laws.State.mem_scopeList_insert_fresh formed.distinct.scopesKeyed apart
  have ids : ∀ x, x ∈ scopeIds t ↔ x ∈ scopeIds s ∨ x = entry.id := fun x => by
    simp only [scopeIds, List.mem_map, scopes]
    constructor
    · rintro ⟨other, old | rfl, rfl⟩
      · exact .inl ⟨other, old, rfl⟩
      · exact .inr rfl
    · rintro (⟨other, old, rfl⟩ | rfl)
      · exact ⟨other, .inl old, rfl⟩
      · exact ⟨entry, .inr rfl, rfl⟩
  have held : ∀ {x}, x ∈ scopeIds s → x ∈ scopeIds t := fun old => (ids _).mpr (.inl old)
  have rootIssued : Laws.State.ScopeIssued s State.root := present_issued formed formed.rooted.1
  have roots : ∀ x ∈ scopeIds t, x ∈ scopeIds s → t.instanceRoot x = s.instanceRoot x := fun x _ old =>
    instanceRoot_wider formed old (by rw [scopeMap]; exact Laws.State.scopesKeyed_insert formed.distinct.scopesKeyed entry)
      fun other inside => (scopes other).mpr (.inl inside)
  have newRoot : ∀ root data, t.slots.instances[root]? = some data →
      s.slots.instances[root]? = some data ∨ root = entry.id ∧ data.definition.isSome := fun root data found => by
    rw [instances] at found
    rcases added with _ | new
    · exact .inl found
    · rcases getElem?_insert_cases found with ⟨rooted, rfl⟩ | old
      · exact .inr ⟨rooted, definedNew _ rfl⟩
      · exact .inl old
  have newKey : ∀ root ∈ t.slots.instances, root ∈ s.slots.instances ∨ root = entry.id := fun root member => by
    obtain ⟨data, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp member)
    exact (newRoot root data found).imp
      (fun old => Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [old]; rfl)) And.left
  have keep : Laws.State.Keyed.Sub s.slots.instances t.slots.instances := fun root data found => by
    rw [instances]
    rcases added with _ | new
    · exact found
    · show (s.slots.instances.insert entry.id new)[root]? = some data
      have apart : compare entry.id root ≠ .eq := fun same => by
        have issued := lane.rootsIssued root (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl))
        rw [← Std.LawfulEqCmp.eq_of_compare same] at issued
        exact fresh.1 issued
      rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right apart]
      exact found
  have move : ∀ {element x}, x ∈ scopeIds s → PlacedIn program s element x → PlacedIn program t element x :=
    fun old placed data found => by
      rw [roots _ (held old) old] at found
      rcases newRoot _ data found with kept | ⟨rooted, -⟩
      · exact placed data kept
      · exact absurd (rooted ▸ instanceRoot_issued formed old) fresh.1
  have scopesT : ∀ other ∈ t.scopes, other ∈ s.scopes ∨ other = entry := fun other member => (scopes other).mp member
  refine lane.carry formed ⟨?_, fun root member called => ?_, fun root member => ?_, fun root data found => ?_,
    fun other member element parent named link stands => ?_, fun other member called => ?_, fun other member => ?_,
    fun root member => (newKey root member).elim (fun old => held (lane.rootsStanding root old))
      fun new => (ids _).mpr (.inr new)⟩
    fresh.2.2 (fun x member => ?_) roots (fun root data found => (newRoot root data found).imp id fun new => by
      rw [new.1]; exact fresh.1)
    (fun o member => .inl (occurrences ▸ member))
    (fun o member => held (formed.owned.occurrenceScopes o (occurrences ▸ member)))
    (fun _ _ _ _ old => held (flow_present formed old))
    (fun _ member => .inl (signals ▸ member)) (fun _ member => .inl (tokens ▸ member))
    (fun _ member => .inl (compensation ▸ member)) (fun _ member => .inl (compensation ▸ member))
    (fun _ member => .inl (bodies ▸ member)) (fun _ member => .inl (parked ▸ member))
  · obtain ⟨data, found⟩ := lane.placed.rooted
    exact ⟨data, keep _ _ found⟩
  · rcases scopesT root member with old | rfl
    · obtain ⟨data, found⟩ := lane.placed.entered root old called
      exact ⟨data, keep _ _ found⟩
    · obtain ⟨data, same⟩ := Option.isSome_iff_exists.mp (enteredNew called)
      exact ⟨data, by rw [instances, same]; exact Std.ExtTreeMap.getElem?_insert_self⟩
  · rcases newKey root member with old | rooted
    · exact fresh.2.2.issued (lane.rootsIssued root old)
    · rw [rooted]; exact fresh.2.1
  · rcases newRoot root data found with old | ⟨rooted, defined⟩
    · exact lane.rootDefinition root data old
    · rw [rooted]
      refine ⟨fun same => absurd (same ▸ rootIssued) fresh.1,
        fun none_ => ?_⟩
      rw [none_] at defined; cases defined
  · rcases scopesT other member with old | rfl
    · exact move (parent_present formed old link)
        (lane.scopes other old element parent named link (parent_present formed old link))
    · rcases (ids _).mp stands with old | new
      · exact move old (placedNew element parent named link old)
      · have below := parentIssued parent link
        rw [new] at below
        exact absurd below fresh.1
  · rcases scopesT other member with old | rfl
    · have apart := lane.calledApart other old called
      exact ⟨apart.1, fun owner inside owns => apart.2 owner (occurrences ▸ inside) owns⟩
    · obtain ⟨elements, owners⟩ := calledNew called
      exact ⟨elements, fun owner inside owns => owners owner (occurrences ▸ inside) owns⟩
  · rcases scopesT other member with old | rfl
    · exact lane.rootBare other old
    · exact bareNew
  · rcases (ids _).mp member with old | new
    · exact .inl old
    · rw [new]; exact .inr fresh.1

/-! ## Builders and operations that read no `WellFormed` -/

/-- A queued raise placed where it was raised, from an issued scope occurrence. -/
theorem SignalPlaced.ofRaise {raised : Raised} {origin : Origin}
    (placed : (origin.scope ∈ scopeIds s → PlacedIn program s origin.element origin.scope) ∧
      Laws.State.ScopeIssued s origin.scope) : SignalPlaced program s (.raise raised origin) :=
  ⟨fun _ same => Signal.noConfusion same, fun _ _ _ _ _ _ same => Signal.noConfusion same,
    fun _ _ _ _ _ same => Signal.noConfusion same, fun _ _ _ _ same => Signal.noConfusion same,
    fun _ _ same => by obtain ⟨-, rfl⟩ := Signal.raise.inj same; exact placed⟩

/-- A queued begin placed where it begins. -/
theorem SignalPlaced.ofBegin {request : BeginRequest}
    (placed : request.scope ∈ scopeIds s → BeginPlaced program s request) : SignalPlaced program s (.begin request) :=
  ⟨fun _ same => by cases Signal.begin.inj same; exact placed, fun _ _ _ _ _ _ same => Signal.noConfusion same,
    fun _ _ _ _ _ same => Signal.noConfusion same, fun _ _ _ _ same => Signal.noConfusion same,
    fun _ _ same => Signal.noConfusion same⟩

/-- A queued reservation placed where it reserves. -/
theorem SignalPlaced.ofOccur {element : ElementId} {scope : ScopeOccurrenceId} {leave : Leave}
    {writes : List (String × Value)} {rule : WriteRule} {offers : List WriteEvent} (placed : OccurPlaced program s element scope leave) :
    SignalPlaced program s (.occur element scope leave writes rule offers) :=
  ⟨fun _ same => Signal.noConfusion same,
    fun _ _ _ _ _ _ same => by obtain ⟨rfl, rfl, rfl, -⟩ := Signal.occur.inj same; exact placed,
    fun _ _ _ _ _ same => Signal.noConfusion same, fun _ _ _ _ same => Signal.noConfusion same,
    fun _ _ same => Signal.noConfusion same⟩

/-- A queued compensation whose resume is placed. -/
theorem SignalPlaced.ofCompensate {scope : ScopeOccurrenceId} {activity : Option ElementId} {trigger : OccurrenceName}
    {leave : Option OccurrenceId} {resume : Option Resume} (placed : ResumePlaced program s resume) :
    SignalPlaced program s (.compensate scope activity trigger leave resume) :=
  ⟨fun _ same => Signal.noConfusion same, fun _ _ _ _ _ _ same => Signal.noConfusion same,
    fun _ _ _ _ _ same => by
      obtain ⟨-, -, -, rest⟩ := Signal.compensate.inj same
      obtain ⟨-, rfl⟩ := rest
      exact placed,
    fun _ _ _ _ same => Signal.noConfusion same, fun _ _ same => Signal.noConfusion same⟩

/-- A queued completion whose named flows end where every occurrence of its number lies. -/
theorem SignalPlaced.ofComplete {id : OccurrenceId} {leave : Leave} {writes : Outputs} {rule : WriteRule}
    (placed : ∀ selected, leave = .flows selected → ∀ occurrence ∈ s.occurrences, occurrence.id = id →
      ∀ flow ∈ selected, ∀ target, program.target? flow = some target → PlacedIn program s target occurrence.scope) :
    SignalPlaced program s (.complete id leave writes rule) :=
  ⟨fun _ same => Signal.noConfusion same, fun _ _ _ _ _ _ same => Signal.noConfusion same,
    fun _ _ _ _ _ same => Signal.noConfusion same, fun _ selected _ _ same => by obtain ⟨rfl, rfl, -, -⟩ := Signal.complete.inj same; exact placed selected rfl,
    fun _ _ same => Signal.noConfusion same⟩

/-- The lane carries to a state with `s`'s scope occurrences, instance entries, work stack and slots that issued no
less, holds some of its occurrence records, and queues `s`'s signals or ones it places: what queuing a signal, issuing
an identifier and dropping a record do, read without `WellFormed`. -/
theorem PlacedLane.queue (lane : PlacedLane program s) (scopeMap : t.scopeMap = s.scopeMap)
    (instances : t.slots.instances = s.slots.instances) (ordinals : t.scopeOrdinals = s.scopeOrdinals)
    (table : Laws.State.TableGrows s t)
    (occurrences : ∀ o ∈ t.occurrences, o ∈ s.occurrences) (tokens : Laws.State.allQueuedTokens t = Laws.State.allQueuedTokens s) (slots : t.slots = s.slots)
    (signals : ∀ signal ∈ (Laws.State.allSignals t), signal ∈ (Laws.State.allSignals s) ∨ SignalPlaced program t signal) : PlacedLane program t := by
  have scopes := Laws.State.scopes_congr scopeMap
  have place : ∀ {element x}, PlacedIn program s element x → PlacedIn program t element x :=
    fun placed => placed.same scopeMap fun _ _ found => instances ▸ found
  have ids : scopeIds t = scopeIds s := by unfold scopeIds; rw [scopes]
  have begins : ∀ request, Queued s request → request.scope ∈ scopeIds t → BeginPlaced program t request :=
    fun request queued stands => have placed := lane.begins request queued (ids ▸ stands)
      ⟨place placed.element, fun o member same => place (placed.reserved o (occurrences o member) same), placed.incoming⟩
  have runs : ∀ run ∈ t.slots.compensation.runs, run ∈ s.slots.compensation.runs ∨ RunHeldPlaced program t run :=
    fun _ member => .inl (slots ▸ member)
  have issued : ∀ {y : ScopeOccurrenceId}, Laws.State.ScopeIssued s y → Laws.State.ScopeIssued t y :=
    (Laws.State.ScopeGrows.of_same ids ordinals table).issued
  refine ⟨⟨⟨by rw [instances]; exact lane.placed.rooted, by rw [scopes, instances]; exact lane.placed.entered,
    fun o member => place (lane.placed.occurrences o (occurrences o member))⟩,
    fun root member => issued (lane.rootsIssued root (instances ▸ member)), by rw [instances]; exact lane.rootDefinition,
    fun entry member element parent named link stands => place (lane.scopes entry (scopes ▸ member) element parent named
      link (ids ▸ stands)), fun o member => lane.incoming o (occurrences o member),
    fun waiting member o inside named target ends => place (lane.parked waiting (slots ▸ member) o (occurrences o inside)
      named target ends), fun run member => lane.resumes run (slots ▸ member)⟩,
    fun flow scope source target member ends => place (lane.tokens flow scope source target (tokens ▸ member) ends),
    fun request queued stands => ?_, fun element scope leave pending => ?_,
    fun id selected writes rule queued => ?_,
    fun _ _ resumed => compensates_carry lane signals resumed,
    fun record member stands element named => place (lane.records record (slots ▸ member) (ids ▸ stands) element named),
    fun run member stands record inside element named => place (lane.pending run (slots ▸ member) (ids ▸ stands) record
      inside element named), fun entry member called => ?_, by rw [scopes]; exact lane.rootBare,
    fun run member stands => place (lane.runs run (slots ▸ member) (ids ▸ stands)),
    fun raised origin queued stands => ?_, fun x work => ?_,
    fun waiting member o inside named => lane.waits waiting (slots ▸ member) o (occurrences o inside) named,
    fun root member => ids ▸ lane.rootsStanding root (instances ▸ member)⟩
  · rcases queued with signalled | deferred
    · rcases signals _ signalled with old | new
      · exact begins request (.inl old) stands
      · exact new.begin request rfl stands
    · exact begins request (.inr (tokens ▸ deferred)) stands
  · rcases occurAt_carry signals runs pending with old | new
    · obtain ⟨placed, listed⟩ := lane.occurs element scope leave old
      exact ⟨fun stands => place (placed (ids ▸ stands)), listed⟩
    · exact new.1
  · rcases signals _ queued with old | new
    · exact fun o member named flow inside target ends =>
        place (lane.completes id selected writes rule old o (occurrences o member) named flow inside target ends)
    · exact new.complete id selected writes rule rfl
  · have apart := lane.calledApart entry (scopes ▸ member) called
    exact ⟨apart.1, fun owner inside owns => apart.2 owner (occurrences owner inside) owns⟩
  · rcases signals _ queued with old | new
    · exact place (lane.raises raised origin old (ids ▸ stands))
    · exact (new.raise raised origin rfl).1 stands
  · rcases work with ⟨element, leave, pending⟩ | ⟨raised, origin, queued, rfl⟩ | ⟨record, member, rfl⟩ |
        ⟨run, member, rfl, pending⟩ | ⟨run, member, rfl⟩
    · rcases occurAt_carry signals runs pending with old | new
      · exact issued (lane.issued _ (.inl ⟨element, leave, old⟩))
      · exact new.2
    · rcases signals _ queued with old | new
      · exact issued (lane.issued _ (.inr (.inl ⟨raised, origin, old, rfl⟩)))
      · exact (new.raise raised origin rfl).2
    · exact issued (lane.issued _ (.inr (.inr (.inl ⟨record, slots ▸ member, rfl⟩))))
    · exact issued (lane.issued _ (.inr (.inr (.inr (.inl ⟨run, slots ▸ member, rfl, pending⟩)))))
    · exact issued (lane.issued _ (.inr (.inr (.inr (.inr ⟨run, slots ▸ member, rfl⟩)))))

/-- A signal placed in `s` is placed in a state with its scope occurrences, instance entries, occurrence records and
counter. -/
theorem SignalPlaced.same {signal : Signal} (placed : SignalPlaced program s signal) (scopeMap : t.scopeMap = s.scopeMap)
    (instances : t.slots.instances = s.slots.instances) (occurrences : t.occurrences = s.occurrences)
    (ordinals : t.scopeOrdinals = s.scopeOrdinals) (table : Laws.State.TableGrows s t) : SignalPlaced program t signal := by
  have scopes := Laws.State.scopes_congr scopeMap
  have place : ∀ {element x}, PlacedIn program s element x → PlacedIn program t element x :=
    fun placed => placed.same scopeMap fun _ _ found => instances ▸ found
  have ids : scopeIds t = scopeIds s := by unfold scopeIds; rw [scopes]
  have issued : ∀ {y}, Laws.State.ScopeIssued s y → Laws.State.ScopeIssued t y :=
    (Laws.State.ScopeGrows.of_same ids ordinals table).issued
  have occur : ∀ {element x leave}, OccurPlaced program s element x leave → OccurPlaced program t element x leave :=
    fun ⟨⟨placed, listed⟩, below⟩ => ⟨⟨fun stands => place (placed (ids ▸ stands)), listed⟩, issued below⟩
  refine ⟨fun request same stands => ?_, fun _ _ _ _ _ _ same => occur (placed.occur _ _ _ _ _ _ same),
    fun _ _ _ _ _ same => ?_,
    fun _ _ _ _ same o member named flow inside target ends => place (placed.complete _ _ _ _ same o
      (occurrences ▸ member) named flow inside target ends), fun _ _ same => ?_⟩
  · have begun := placed.begin request same (ids ▸ stands)
    exact ⟨place begun.element, fun o member named => place (begun.reserved o (occurrences ▸ member) named),
      begun.incoming⟩
  · obtain ⟨occurs, completes⟩ := placed.compensate _ _ _ _ _ same
    exact ⟨fun _ _ _ resumes => occur (occurs _ _ _ resumes), completes⟩
  · obtain ⟨there, below⟩ := placed.raise _ _ same
    exact ⟨fun stands => place (there (ids ▸ stands)), issued below⟩

/-- Queuing a signal the lane places keeps it. -/
theorem PlacedLane.signalled {signal : Signal} (lane : PlacedLane program s) (placed : SignalPlaced program s signal) :
    PlacedLane program (s.signal signal) := by
  rw [Laws.State.signal_eq]
  exact lane.queue rfl rfl rfl (.refl _) (fun _ member => member) rfl rfl fun x member =>
    listExtended (list := Laws.State.allSignals s)
      (fun x member => by rw [List.mem_singleton.mp member]; exact placed.same rfl rfl rfl rfl (.refl _)) x
      (by rwa [Laws.State.allSignals_append] at member)

/-- Dropping an occurrence's record keeps the lane. -/
theorem PlacedLane.withoutRecord (lane : PlacedLane program s) (id : OccurrenceId) :
    PlacedLane program (State.withoutRecord s id) := by
  have fewer := (Laws.State.withoutRecord_occurrences_sublist s id).subset
  rw [Laws.State.withoutRecord_eq] at fewer ⊢
  exact lane.queue rfl rfl rfl (.refl _) (fun _ member => fewer member) rfl rfl listKept

end Carry

end Kernel.Proofs.Former
