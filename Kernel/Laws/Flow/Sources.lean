module

public import Kernel.Laws.State.History
public import Kernel.Laws.State.Map
public import Kernel.Laws.State.Submap
public import Kernel.State

/-! # Laws of flow: where queued work comes from

What the placement lane (`Kernel.Proofs.Former.PlacedLane`) reads of a completion's named flows and of the work a
feature queues, stated over the IL and the state only, so every feature's laws can establish it: the flows an element
lists (`Lists`), a completion queued by flows offered in its scope occurrence (`LeaveOffered`), the source a
continuation that queues flow tokens comes from (`LeavesFrom`), and the anchor work queued for an element in a scope
occurrence comes from (`Anchored`). They read no feature's code, so the hook contract states them outside Flow's
rebuild cone (guard 15); `Kernel.Laws.Flow` proves what Flow's hooks queue of them. Nothing executable imports this
module.
-/

@[expose] public section

namespace Kernel.Laws.Flow

/-- `flow` is one `element` lists: an outgoing flow, its default flow, or an outgoing flow, a candidate or the default
of its gateway. -/
def Listed (element : Element) (flow : FlowId) : Prop :=
  flow ∈ element.outgoing ∨ element.envelope?.bind (·.defaultFlow) = some flow ∨
    ∃ header payload, element.gateway? = some (header, payload) ∧ (flow ∈ payload.outgoing ∨
      ∃ candidates default, (payload.kind = .exclusive candidates default ∨ payload.kind = .inclusive candidates default) ∧
        (flow ∈ candidates ∨ default = some flow))

/-- `flow` is one the element or boundary `id` lists (`Listed`, or the outgoing flow of a boundary an element's envelope
declares under `id`, read where the feature finds it rather than through `Program.boundary?`). -/
def Lists (program : Program) (id : ElementId) (flow : FlowId) : Prop :=
  (∃ element, program.element? id = some element ∧ Listed element flow) ∨
    ∃ host ∈ program.elements, ∃ envelope, host.envelope? = some envelope ∧
      ∃ boundary ∈ envelope.boundaries, boundary.id = id ∧ flow ∈ boundary.outgoing

/-- `flow` is offered in the scope occurrence `scope` of `state`: an occurrence there lists it, a catching Link on its
level does (`Feature.Flow.linkCatches`), or the gateway a join wait of it was parked for does. -/
def Offered (program : Program) (state : State) (scope : ScopeOccurrenceId) (flow : FlowId) : Prop :=
  ∃ occurrence ∈ state.occurrences, occurrence.scope = scope ∧ (Lists program occurrence.element flow ∨
    (∃ element, program.element? occurrence.element = some element ∧ ∃ link ∈ program.siblings element.header,
      ∃ header payload, link.event? = some (header, payload) ∧ flow ∈ payload.outgoing) ∨
    ∃ waiting ∈ state.slots.parked, waiting.occurrence = occurrence.id ∧ ∃ element,
      (program.target? waiting.flow).bind program.element? = some element ∧ Listed element flow)

/-- A completion of the occurrence `id` by `leave`, queued in `state`, names only flows offered where the occurrence
lies, as a state `held` that kept `inv` and whose occurrences of that identity, scope occurrences and instance entries
include `state`'s records: in the occurrence's scope occurrence, or, for a join firing an occurrence it parked, in its join wait's. -/
def LeaveOffered (inv : State → Prop) (program : Program) (state : State) (id : OccurrenceId) (leave : Leave) : Prop :=
  ∀ selected, leave = .flows selected → ∀ flow ∈ selected, ∃ held, inv held ∧
    (∀ occurrence ∈ state.occurrences, occurrence.id = id → occurrence ∈ held.occurrences) ∧
    (∀ entry ∈ state.scopes, entry ∈ held.scopes) ∧
    (Laws.State.Keyed.Sub state.slots.instances held.slots.instances) ∧
    ((∃ occurrence ∈ held.occurrences, occurrence.id = id ∧ Offered program held occurrence.scope flow) ∨
      ∃ waiting ∈ held.slots.parked, waiting.occurrence = id ∧ Offered program held waiting.occurrence.scope flow)

/-- The gateway `header` an arrival of `occurrence` in `state` runs: its element's, or the one a join wait of it was
parked for (`Step.offerParked`). -/
def GatewayOf (program : Program) (state : State) (occurrence : Occurrence) (header : Header)
    (payload : GatewayPayload) : Prop :=
  ∃ element, element.gateway? = some (header, payload) ∧ (program.element? occurrence.element = some element ∨
    ∃ waiting ∈ state.slots.parked, waiting.occurrence = occurrence.id ∧
      (program.target? waiting.flow).bind program.element? = some element)

/-- Where the continuation of `occurrence` by `leave` in `state` comes from: a state `held` that kept `inv`, whose
instance entries and scope occurrences include `state`'s, and that held the occurrence, every named flow listed or
queued by a completion of it, or queued the `Signal.occur` that reserves it, every named flow listed or named by that
signal. Each named flow is read off the record that justifies the occurrence: a completion of the same number whose
occurrence was removed names flows of another scope occurrence (`Proofs.Former.unpaired_emit_rejected`).
`Step.complete` continues after it removed the occurrence, so its source is read off the state the completion was
taken from, its continuation included: `Step.continueAfter` leaves by flows only an occurrence that continues by them. -/
def LeavesFrom (inv : State → Prop) (program : Program) (state : State) (occurrence : Occurrence) (leave : Leave) :
    Prop :=
  ∃ held, inv held ∧ (Laws.State.Keyed.Sub state.slots.instances held.slots.instances) ∧
    (∀ entry ∈ state.scopes, entry ∈ held.scopes) ∧
    (((∃ kept ∈ held.occurrences, kept.id = occurrence.id ∧ kept.element = occurrence.element ∧
        kept.scope = occurrence.scope ∧ kept.continuation = occurrence.continuation) ∧
      ∀ selected, leave = .flows selected → ∀ flow ∈ selected, Lists program occurrence.element flow ∨
        ∃ named writes rule, flow ∈ named ∧ Signal.complete occurrence.id (.flows named) writes rule ∈ Laws.State.allSignals held) ∨
      ∃ named writes rule offers, Signal.occur occurrence.element occurrence.scope named writes rule offers ∈ Laws.State.allSignals held ∧
        occurrence.continuation = .flow ∧ ∀ selected, leave = .flows selected → ∀ flow ∈ selected, Lists program occurrence.element flow ∨
          ∃ flows, named = .flows flows ∧ flow ∈ flows)

/-- One IL reference that keeps `element` in the process `anchor` belongs to (what `Laws.IL.ReferencesPlaced`
states of admitted programs): `element` is `anchor`, a child or the parent of it, a boundary its envelope declares, the
target of a flow it lists (`Lists`), or one of its compensation handlers. A boundary and a flow are read where the
feature finds them, off the element `anchor` names, not by their own identifiers. -/
def Linked (program : Program) (anchor element : ElementId) : Prop :=
  element = anchor ∨ (∃ child ∈ program.children (some anchor), child.header.id = element) ∨
    (∃ child ∈ program.children (some element), child.header.id = anchor) ∨
    (∃ host envelope, program.element? anchor = some host ∧ host.envelope? = some envelope ∧
      ∃ boundary ∈ envelope.boundaries, boundary.id = element) ∨
    (∃ flow, Lists program anchor flow ∧ program.target? flow = some element) ∨
    ∃ found envelope, program.element? anchor = some found ∧ found.envelope? = some envelope ∧
      element ∈ envelope.compensationHandlers

/-- `anchor` lies at the top level of the process the called root `scope` of `state` runs: `scope` calls an instance,
and an instance entry of it records the definition of a process that lists `anchor` among its own elements
(`Program.processChildren`), as `State.enterCalled` records the process a Call binds. -/
def CalledAnchor (program : Program) (state : State) (anchor : ElementId) (scope : ScopeOccurrenceId) : Prop :=
  (∃ root ∈ state.scopes, root.id = scope ∧ root.calledInstance.isSome) ∧
    ∃ entry, state.slots.instances[scope]? = some entry ∧ ∃ process ∈ program.processes,
      entry.definition = some process.definition ∧ ∃ child ∈ program.processChildren process, child.header.id = anchor

/-- A Multi-Instance run of `state` holds its instances in `scope` for its element `anchor`. -/
def RunAnchor (state : State) (anchor : ElementId) (scope : ScopeOccurrenceId) : Prop :=
  ∃ run ∈ state.slots.multiInstances, run.element = anchor ∧ run.scope = scope

/-- A compensation run of `state` in `scope` holds a pending record whose subject or handler is `anchor`. -/
def RecordAnchor (state : State) (anchor : ElementId) (scope : ScopeOccurrenceId) : Prop :=
  ∃ run ∈ state.slots.compensation.runs, run.scope = scope ∧
    ∃ (completion : Issue) (record : Compensable), run.pending[completion]? = some record ∧
      (record.subject = anchor ∨ record.handler = some anchor)

/-- The occurrence `id` owns no scope occurrence. -/
def OwnsNone (state : State) (id : OccurrenceId) : Prop := ∀ entry ∈ state.scopes, entry.occurrence ≠ some id

theorem OwnsNone.of_scopes {state after : State} {id : OccurrenceId} (none_ : OwnsNone state id)
    (kept : ∀ entry ∈ after.scopes, entry ∈ state.scopes) : OwnsNone after id :=
  fun entry inside => none_ entry (kept entry inside)

/-- What the occurrence `id` owns is its frame (`ScopeOccurrence.frame`), and no called root. -/
def OwnsFrame (state : State) (id : OccurrenceId) : Prop :=
  ∀ entry ∈ state.scopes, entry.occurrence = some id → entry.frame = true ∧ entry.calledInstance = none

theorem OwnsFrame.of_scopes {state after : State} {id : OccurrenceId} (frames : OwnsFrame state id)
    (kept : ∀ entry ∈ after.scopes, entry ∈ state.scopes) : OwnsFrame after id :=
  fun entry inside => frames entry (kept entry inside)

theorem OwnsFrame.uncalled {state : State} {id : OccurrenceId} (frames : OwnsFrame state id) :
    ∀ root ∈ state.scopes, root.calledInstance.isSome → root.occurrence ≠ some id := fun root inside called owns => by
  rw [(frames root inside owns).2] at called; cases called

theorem OwnsNone.frame {state : State} {id : OccurrenceId} (none_ : OwnsNone state id) : OwnsFrame state id :=
  fun entry inside owns => absurd owns (none_ entry inside)

/-- Nothing was entered for the occurrence `id`: it owns no scope occurrence and no running body is keyed by it. -/
def Unentered (state : State) (id : OccurrenceId) : Prop :=
  OwnsNone state id ∧ ∀ run ∈ state.slots.multiInstances, run.occurrence ≠ id

/-- For whom a scope occurrence of `element` is entered below `parent`: a begun occurrence of it that stands there and owns
none yet, its `owner`, or, without one, an instance of a loop of it whose own scope occurrence `parent` is, no frame, stored with the
body's run or just entered, or a pending compensation record's subject or handler. -/
def EntrySource (state : State) (element : ElementId) (parent : ScopeOccurrenceId) (owner : Option OccurrenceId) : Prop :=
  (∃ occurrence ∈ state.occurrences, owner = some occurrence.id ∧ occurrence.begun = true ∧
    occurrence.element = element ∧ occurrence.scope = parent ∧ OwnsNone state occurrence.id) ∨
  owner = none ∧ (RunAnchor state element parent ∨
    (∃ entry ∈ state.scopes, entry.id = parent ∧ entry.element = some element ∧ entry.calledInstance = none ∧ entry.frame = false) ∨
    RecordAnchor state element parent)

/-- An entry's owner has begun and stands where it is entered. -/
theorem EntrySource.owned {state : State} {element : ElementId} {parent : ScopeOccurrenceId} {owner : Option OccurrenceId}
    (source : EntrySource state element parent owner) : ∀ id, owner = some id → ∃ occurrence ∈ state.occurrences,
      occurrence.id = id ∧ occurrence.begun = true ∧ occurrence.scope = parent := by
  intro id named
  rcases source with ⟨occurrence, member, owns, rest⟩ | ⟨none_, -⟩
  · rw [named] at owns; exact ⟨occurrence, member, (Option.some.inj owns).symm, rest.1, rest.2.2.1⟩
  · rw [named] at none_; cases none_

/-- What `state` holds that places `anchor` where the scope occurrence `scope` lies: an occurrence of it there, a scope
occurrence of it entered there or, calling no instance and no frame, `scope` itself, an element the scope occurrence, standing,
declares (`State.childrenOf`, which reads the root process's top level for a scope occurrence that does not stand), a
top-level element of the process the called root `scope` runs (`CalledAnchor`), a
Multi-Instance run's element (`RunAnchor`) or a pending compensation record's subject or handler (`RecordAnchor`). -/
def AnchoredBy (program : Program) (state : State) (anchor : ElementId) (scope : ScopeOccurrenceId) : Prop :=
  (∃ occurrence ∈ state.occurrences, occurrence.scope = scope ∧ occurrence.element = anchor) ∨
    (∃ entry ∈ state.scopes, entry.element = some anchor ∧
      (entry.parent = some scope ∨ entry.id = scope ∧ entry.calledInstance = none ∧ entry.frame = false)) ∨
    ((∃ entry ∈ state.scopes, entry.id = scope) ∧ ∃ child ∈ state.childrenOf program scope, child.header.id = anchor) ∨
    CalledAnchor program state anchor scope ∨
    RunAnchor state anchor scope ∨ RecordAnchor state anchor scope

/-- Where work queued for `element` in the scope occurrence `scope` of `state` comes from: one reference (`Linked`) from
an anchor that `state` places there (`AnchoredBy`), or that a state `held` that kept `inv`, issued no more than `state`
and whose scope occurrences and instance entries include `state`'s, placed there or queued a raise from there. A held state issued no more, so what it bounds `state` bounds, and a scope occurrence `state` enters
later is none it named (`Proofs.Former.unissued_enter_rejected`). -/
def Anchored (inv : State → Prop) (program : Program) (state : State) (element : ElementId)
    (scope : ScopeOccurrenceId) : Prop :=
  ∃ anchor, Linked program anchor element ∧ (AnchoredBy program state anchor scope ∨
    ∃ held, inv held ∧ Laws.State.ScopeGrows held state ∧ (∀ entry ∈ state.scopes, entry ∈ held.scopes) ∧
      (Laws.State.Keyed.Sub state.slots.instances held.slots.instances) ∧ (AnchoredBy program held anchor scope ∨
        ∃ raised origin, Signal.raise raised origin ∈ Laws.State.allSignals held ∧ origin.element = anchor ∧ origin.scope = scope))

/-- An anchor read under `inv` is one read under anything `inv` implies. -/
theorem Anchored.mono {inv weaker : State → Prop} {program : Program} {state : State} {element : ElementId}
    {scope : ScopeOccurrenceId} (anchored : Anchored inv program state element scope) (implies : ∀ s, inv s → weaker s) :
    Anchored weaker program state element scope := by
  obtain ⟨anchor, linked, source⟩ := anchored
  refine ⟨anchor, linked, source.imp id fun ⟨held, holds, rest⟩ => ⟨held, implies held holds, rest⟩⟩

/-- An element an occurrence there runs is anchored where it lies. -/
theorem Anchored.occurrence {inv : State → Prop} {program : Program} {state : State} {occurrence : Occurrence}
    (member : occurrence ∈ state.occurrences) : Anchored inv program state occurrence.element occurrence.scope :=
  ⟨occurrence.element, .inl rfl, .inl (.inl ⟨occurrence, member, rfl, rfl⟩)⟩

/-- Work linked to an anchor that a state `held` that kept `inv`, issued no more and with `state`'s scope occurrences
and instance entries, places or queued a raise from, is anchored in `state`. -/
theorem Anchored.held {inv : State → Prop} {program : Program} {held state : State} {anchor element : ElementId}
    {scope : ScopeOccurrenceId} (holds : inv held) (issued : Laws.State.ScopeGrows held state) (scopes : ∀ entry ∈ state.scopes, entry ∈ held.scopes)
    (instances : Laws.State.Keyed.Sub state.slots.instances held.slots.instances) (linked : Linked program anchor element)
    (source : AnchoredBy program held anchor scope ∨
      ∃ raised origin, Signal.raise raised origin ∈ Laws.State.allSignals held ∧ origin.element = anchor ∧ origin.scope = scope) :
    Anchored inv program state element scope :=
  ⟨anchor, linked, .inr ⟨held, holds, issued, scopes, instances, source⟩⟩

/-- Work anchored in a state that kept `inv` stays anchored in one that issued no less and whose scope occurrences
and instance entries it includes, read off that state. -/
theorem Anchored.weaken {inv : State → Prop} {program : Program} {state after : State} {element : ElementId}
    {scope : ScopeOccurrenceId} (holds : inv state) (anchored : Anchored inv program state element scope)
    (issued : Laws.State.ScopeGrows state after)
    (scopes : ∀ entry ∈ after.scopes, entry ∈ state.scopes)
    (instances : Laws.State.Keyed.Sub after.slots.instances state.slots.instances) :
    Anchored inv program after element scope := by
  obtain ⟨anchor, linked, source⟩ := anchored
  refine ⟨anchor, linked, .inr ?_⟩
  rcases source with here | ⟨held, kept, rest⟩
  · exact ⟨state, holds, issued, scopes, instances, .inl here⟩
  · obtain ⟨heldIssued, heldScopes, heldInstances, there⟩ := rest
    exact ⟨held, kept, heldIssued.trans issued, fun _ inside => heldScopes _ (scopes _ inside),
      heldInstances.trans instances, there⟩

/-- Where a begin queued in `state` comes from: its element anchored in the scope occurrence it begins in
(`Anchored`), the reservation it names lying there or in the scope occurrence that one was entered in without calling
an instance, and its incoming flow ending at its element. -/
structure BeginAnchored (inv : State → Prop) (program : Program) (state : State) (request : BeginRequest) : Prop where
  element : Anchored inv program state request.element request.scope
  reserved : ∀ occurrence ∈ state.occurrences, request.reserved = some occurrence.id →
    occurrence.scope = request.scope ∨
      ∃ entry ∈ state.scopes, entry.id = request.scope ∧ entry.parent = some occurrence.scope ∧ entry.calledInstance = none
  incoming : ∀ flow, request.incoming = some flow → program.target? flow = some request.element

/-- A compensation run of a state `held` that kept `inv`, issued no more than `state` and whose scope occurrences and
instance entries include `state`'s, resumes by reserving `element` in `scope` and leaving by `leave`: where the reservation a run's end queues
comes from. -/
def ResumedBy (inv : State → Prop) (state : State) (element : ElementId) (scope : ScopeOccurrenceId) (leave : Leave) :
    Prop :=
  ∃ held, inv held ∧ Laws.State.ScopeGrows held state ∧ (∀ entry ∈ state.scopes, entry ∈ held.scopes) ∧
    (Laws.State.Keyed.Sub state.slots.instances held.slots.instances) ∧
    ∃ run ∈ held.slots.compensation.runs, run.resume = some (.occur element scope leave)

/-- Where a reservation of `element` in `scope`, leaving by `leave`, queued in `state` comes from: an anchor there
(`Anchored`) with named flows its element lists (`Lists`), or a compensation run's resume (`ResumedBy`). -/
def OccurAnchored (inv : State → Prop) (program : Program) (state : State) (element : ElementId)
    (scope : ScopeOccurrenceId) (leave : Leave) : Prop :=
  (Anchored inv program state element scope ∧
    ∀ selected, leave = .flows selected → ∀ flow ∈ selected, Lists program element flow) ∨
    ResumedBy inv state element scope leave

/-- A begin's source read under `inv` is one read under anything `inv` implies. -/
theorem BeginAnchored.mono {inv weaker : State → Prop} {program : Program} {state : State} {request : BeginRequest}
    (anchored : BeginAnchored inv program state request) (implies : ∀ s, inv s → weaker s) :
    BeginAnchored weaker program state request :=
  ⟨anchored.element.mono implies, anchored.reserved, anchored.incoming⟩

/-- A reservation's source read under `inv` is one read under anything `inv` implies. -/
theorem OccurAnchored.mono {inv weaker : State → Prop} {program : Program} {state : State} {element : ElementId}
    {scope : ScopeOccurrenceId} {leave : Leave} (anchored : OccurAnchored inv program state element scope leave)
    (implies : ∀ s, inv s → weaker s) : OccurAnchored weaker program state element scope leave :=
  anchored.imp (fun ⟨there, listed⟩ => ⟨there.mono implies, listed⟩)
    fun ⟨held, holds, rest⟩ => ⟨held, implies held holds, rest⟩

/-- A continuation by flows that come from a source continues by any reordering of them. -/
theorem LeavesFrom.flows {inv : State → Prop} {program : Program} {state : State} {occurrence : Occurrence}
    {selected flows : List FlowId} (continues : LeavesFrom inv program state occurrence (.flows selected))
    (among : ∀ flow ∈ flows, flow ∈ selected) : LeavesFrom inv program state occurrence (.flows flows) := by
  obtain ⟨held, holds, kept⟩ := continues
  obtain ⟨instances, scopes, source⟩ := kept
  refine ⟨held, holds, instances, scopes, source.imp (fun ⟨occurs, named⟩ => ⟨occurs, ?_⟩) fun ⟨signalled, rest⟩ => ?_⟩
  · intro _ same flow member
    cases same
    exact named selected rfl flow (among flow member)
  · obtain ⟨writes, rule, offers, rest⟩ := rest
    obtain ⟨queued, continuation, named⟩ := rest
    exact ⟨signalled, writes, rule, offers, queued, continuation, fun _ same flow member => by
      cases same
      exact named selected rfl flow (among flow member)⟩

/-- A continuation whose flows its element lists comes from where its occurrence did. -/
theorem LeavesFrom.listed {inv : State → Prop} {program : Program} {state : State} {occurrence : Occurrence}
    {leave : Leave} {flows : List FlowId} (continues : LeavesFrom inv program state occurrence leave)
    (listed : ∀ flow ∈ flows, Lists program occurrence.element flow) :
    LeavesFrom inv program state occurrence (.flows flows) := by
  obtain ⟨held, holds, kept⟩ := continues
  obtain ⟨instances, scopes, source⟩ := kept
  have each : ∀ selected, Leave.flows flows = .flows selected → ∀ flow ∈ selected,
      Lists program occurrence.element flow := fun _ same flow member => by
    cases same
    exact listed flow member
  refine ⟨held, holds, instances, scopes, source.imp (fun ⟨occurs, _⟩ => ⟨occurs, ?_⟩) fun ⟨signalled, rest⟩ => ?_⟩
  · exact fun selected same flow member => .inl (each selected same flow member)
  · obtain ⟨writes, rule, offers, rest⟩ := rest
    obtain ⟨queued, continuation, _⟩ := rest
    exact ⟨signalled, writes, rule, offers, queued, continuation, fun selected same flow member => .inl (each selected same flow member)⟩

/-- A source covers a later state whose instance entries and scope occurrences are among the state's, and an
occurrence with the same number, element, scope occurrence and continuation. -/
theorem LeavesFrom.shrink {inv : State → Prop} {program : Program} {state : State} {occurrence : Occurrence}
    {leave : Leave} (continues : LeavesFrom inv program state occurrence leave) {later : State} {moved : Occurrence}
    (instances : Laws.State.Keyed.Sub later.slots.instances state.slots.instances)
    (scopes : ∀ entry ∈ later.scopes, entry ∈ state.scopes) (id : moved.id = occurrence.id)
    (element : moved.element = occurrence.element) (scope : moved.scope = occurrence.scope)
    (continuation : moved.continuation = occurrence.continuation) : LeavesFrom inv program later moved leave := by
  obtain ⟨held, holds, kept⟩ := continues
  obtain ⟨heldInstances, heldScopes, source⟩ := kept
  unfold LeavesFrom
  rw [id, element, scope, continuation]
  exact ⟨held, holds, heldInstances.trans instances,
    fun entry member => heldScopes entry (scopes entry member), source⟩

/-- A source read under `inv` is one read under anything `inv` implies. -/
theorem LeavesFrom.mono {inv weaker : State → Prop} {program : Program} {state : State} {occurrence : Occurrence}
    {leave : Leave} (continues : LeavesFrom inv program state occurrence leave) (implies : ∀ s, inv s → weaker s) :
    LeavesFrom weaker program state occurrence leave := by
  obtain ⟨held, holds, kept⟩ := continues
  exact ⟨held, implies held holds, kept⟩

/-- A completion offered under `inv` is one offered under anything `inv` implies. -/
theorem LeaveOffered.mono {inv weaker : State → Prop} {program : Program} {state : State} {id : OccurrenceId} {leave : Leave}
    (offered : LeaveOffered inv program state id leave) (implies : ∀ s, inv s → weaker s) :
    LeaveOffered weaker program state id leave := fun selected same flow inside => by
  obtain ⟨held, holds, kept⟩ := offered selected same flow inside
  exact ⟨held, implies held holds, kept⟩

/-- A completion's source covers the leave `Hooks.select` chose: the same, or flows its element lists. -/
theorem LeavesFrom.chosen {inv : State → Prop} {program : Program} {state : State} {occurrence : Occurrence}
    {leave chosen : Leave} (continues : LeavesFrom inv program state occurrence leave)
    (picked : chosen = leave ∨ ∃ flows, chosen = .flows flows ∧ ∀ flow ∈ flows, Lists program occurrence.element flow) :
    LeavesFrom inv program state occurrence chosen := by
  rcases picked with same | ⟨flows, rfl, listed⟩
  · exact same ▸ continues
  · exact continues.listed listed

end Kernel.Laws.Flow
