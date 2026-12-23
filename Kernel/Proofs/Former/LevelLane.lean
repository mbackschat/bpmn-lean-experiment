module

public import Kernel.Proofs.Former.PlacedFrame
public import Kernel.Laws.Step.Nested

/-! # Proofs: the former lanes, the level lane

The placement lane (`Kernel.Proofs.Former.PlacedLane`) says which process queued and held work lies in; this one says on
which level (`LevelLane`), for programs no element of which compensates. Work that continues by its flows lies on the
level its scope occurrence holds, and work that continues into its loop's body in a scope occurrence of its own element
that no occurrence owns, its instance's (`At`). A scope occurrence lies where its owner does, and one without an owner is
of its parent's own element (`Split`).

A start Event of an Event Sub-Process is reserved one level below the Event Sub-Process, in the scope occurrence that
declares it (DC26), so a reservation has a second form, and begun work has none: a begin moves the reservation into the
scope occurrence entered for its Event Sub-Process. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Former

open Kernel
open Kernel.Laws.State (WellFormed scopeIds ilParent Queued Within StrictlyWithin)

variable {program : Program} {s t : State}

/-! ## Where work lies -/

/-- The IL level a scope occurrence holds work of: its element's interior, or a process's top level in the root and in a
called root. -/
def scopeLevel (holder : ScopeOccurrence) : Option ElementId :=
  if holder.calledInstance.isSome then none else holder.element

/-- `holder` is a scope occurrence of `id` that calls no instance. -/
def OfOwn (holder : ScopeOccurrence) (id : ElementId) : Prop :=
  holder.element = some id ∧ holder.calledInstance.isSome = false

/-- The element `id` carries Multi-Instance loop characteristics. -/
def Loops (program : Program) (id : ElementId) : Prop :=
  (((program.element? id).bind (·.envelope?)).bind (·.multiInstance)).isSome = true

/-- Where work of `id` lies by its continuation: on the level if it continues by its flows, in its element's own scope
occurrence, an instance's and so unowned, if it continues into its loop's body. -/
def At (program : Program) (continuation : Continuation) (holder : ScopeOccurrence) (id : ElementId) : Prop :=
  (continuation = .flow ∧ ilParent program id = scopeLevel holder) ∨
    (continuation.body?.isSome = true ∧ Loops program id ∧ OfOwn holder id ∧ holder.occurrence = none)

/-- `id` is on the level the scope occurrence `scope` holds, wherever it stands. -/
def OnLevel (program : Program) (s : State) (id : ElementId) (scope : ScopeOccurrenceId) : Prop :=
  ∀ holder ∈ s.scopes, holder.id = scope → ilParent program id = scopeLevel holder

/-- Work of `id` that continues by `continuation` lies in the scope occurrence `scope`, wherever it stands. -/
def LiesAt (program : Program) (s : State) (continuation : Continuation) (id : ElementId) (scope : ScopeOccurrenceId) :
    Prop :=
  ∀ holder ∈ s.scopes, holder.id = scope → At program continuation holder id

/-- `id` is a start Event of an Event Sub-Process on the level `scope` holds: DC26's reservation. -/
def StartBelow (program : Program) (s : State) (id : ElementId) (scope : ScopeOccurrenceId) : Prop :=
  ∃ sub, Laws.State.StartsUnder program id sub ∧ OnLevel program s sub scope

/-- Where a reservation lies: where its work will, or, an Event Sub-Process's start on its own counter, one level below.
A job's anchor completes where it stands, so it never lies below. -/
def ReservedAt (program : Program) (s : State) (o : Occurrence) : Prop :=
  LiesAt program s o.continuation o.element o.scope ∨
    (o.role = .element ∧ o.continuation = .flow ∧ StartBelow program s o.element o.scope)

/-- A begin lies where it begins, and so does the element of the reservation it names, which the begun occurrence takes. -/
structure BeginLies (program : Program) (s : State) (request : BeginRequest) : Prop where
  element : LiesAt program s request.continuation request.element request.scope
  reserved : ∀ id, request.reserved = some id → LiesAt program s request.continuation id.element request.scope

/-- Where an origin that bears a host was raised: where its host lay, which may be gone when the raise is taken. -/
def OriginLies (program : Program) (s : State) (origin : Origin) : Prop :=
  origin.host.isSome = true → ∀ holder ∈ s.scopes, holder.id = origin.scope →
    ilParent program origin.element = scopeLevel holder ∨ (OfOwn holder origin.element ∧ holder.occurrence = none)

/-- An entry lies where its owner does, and one without an owner is a loop's instance. -/
def EntryAt (program : Program) (s : State) (holder : ScopeOccurrence) (element : ElementId) : Option OccurrenceId → Prop
  | none => OfOwn holder element
  | some owner => ∃ o ∈ s.occurrences, o.id = owner ∧ At program o.continuation holder element

/-- **The split**: a scope occurrence below another lies there as its owner's work does. -/
def Split (program : Program) (s : State) : Prop :=
  ∀ entry ∈ s.scopes, ∀ holder ∈ s.scopes, entry.parent = some holder.id →
    ∃ element, entry.element = some element ∧ EntryAt program s holder element entry.occurrence

/-- **The level lane.** -/
structure LevelLane (program : Program) (s : State) : Prop where
  split : Split program s
  begun : ∀ o ∈ s.occurrences, o.begun = true → LiesAt program s o.continuation o.element o.scope
  reserved : ∀ o ∈ s.occurrences, o.begun = false → ReservedAt program s o
  /-- A loop's body has begun and is no instance, so what hangs on it lies on its level. -/
  bodies : ∀ o ∈ s.occurrences, o.role = .multiInstanceBody → o.begun = true ∧ o.continuation.body? = none
  runs : ∀ run ∈ s.slots.multiInstances, ∀ holder ∈ s.scopes, holder.id = run.scope → OfOwn holder run.element
  tokens : ∀ flow scope source, Token.flow flow scope source ∈ Laws.State.allQueuedTokens s → ∀ target,
    program.target? flow = some target → OnLevel program s target scope
  begins : ∀ request, Queued s request → BeginLies program s request
  occurs : ∀ element scope leave writes rule offers,
    Signal.occur element scope leave writes rule offers ∈ Laws.State.allSignals s → OnLevel program s element scope
  /-- The flows a queued completion names end where its occurrence lies, if that one continues by its flows; an instance
  leaves by none. -/
  completes : ∀ id selected writes rule,
    Signal.complete id (.flows selected) writes rule ∈ Laws.State.allSignals s → ∀ o ∈ s.occurrences, o.id = id →
      o.continuation = .flow → ∀ flow ∈ selected, ∀ target, program.target? flow = some target → OnLevel program s target o.scope
  raises : ∀ raised origin, Signal.raise raised origin ∈ Laws.State.allSignals s → OriginLies program s origin

/-- Every queued completion of a reservation lies where its work will: none completes an Event Sub-Process's start in
place. It is apart from `LevelLane`, because `Proofs.Frame.Unmoved` reads no completion that names no flow. -/
def CompletesInPlace (program : Program) (s : State) : Prop :=
  ∀ id leave writes rule, Signal.complete id leave writes rule ∈ Laws.State.allSignals s → ∀ o ∈ s.occurrences, o.id = id →
    o.begun = false → LiesAt program s o.continuation o.element o.scope

/-! ## Carrying it -/

/-- Work continuing by its flows lies on the level. -/
theorem OnLevel.lies {id : ElementId} {scope : ScopeOccurrenceId} (on : OnLevel program s id scope) :
    LiesAt program s .flow id scope := fun holder inside named => .inl ⟨rfl, on holder inside named⟩

theorem LiesAt.level {id : ElementId} {scope : ScopeOccurrenceId} (lies : LiesAt program s .flow id scope) :
    OnLevel program s id scope := fun holder inside named => by
  rcases lies holder inside named with ⟨-, on⟩ | ⟨body, -⟩
  · exact on
  · simp at body

/-- What stands under the scope occurrence `scope` in `t` stood under it in `s`. -/
def Under (s t : State) (scope : ScopeOccurrenceId) : Prop := ∀ holder ∈ t.scopes, holder.id = scope → holder ∈ s.scopes

theorem OnLevel.under {id : ElementId} {scope : ScopeOccurrenceId} (on : OnLevel program s id scope)
    (under : Under s t scope) : OnLevel program t id scope :=
  fun holder inside named => on holder (under holder inside named) named

theorem LiesAt.under {continuation : Continuation} {id : ElementId} {scope : ScopeOccurrenceId}
    (lies : LiesAt program s continuation id scope) (under : Under s t scope) : LiesAt program t continuation id scope :=
  fun holder inside named => lies holder (under holder inside named) named

theorem ReservedAt.under {o : Occurrence} (lies : ReservedAt program s o) (under : Under s t o.scope) :
    ReservedAt program t o :=
  lies.imp (·.under under) fun ⟨role, flows, sub, starts, on⟩ => ⟨role, flows, sub, starts, on.under under⟩

theorem BeginLies.under {request : BeginRequest} (lies : BeginLies program s request) (under : Under s t request.scope) :
    BeginLies program t request :=
  ⟨lies.element.under under, fun id named => (lies.reserved id named).under under⟩

theorem OriginLies.under {origin : Origin} (lies : OriginLies program s origin) (under : Under s t origin.scope) :
    OriginLies program t origin :=
  fun hosted holder inside named => lies hosted holder (under holder inside named) named

/-- A queued signal as the lane reads one. -/
structure SignalLies (program : Program) (s : State) (signal : Signal) : Prop where
  begin : ∀ request, signal = .begin request → BeginLies program s request
  occur : ∀ element scope leave writes rule offers, signal = .occur element scope leave writes rule offers →
    OnLevel program s element scope
  complete : ∀ id selected writes rule, signal = .complete id (.flows selected) writes rule → ∀ o ∈ s.occurrences,
    o.id = id → o.continuation = .flow → ∀ flow ∈ selected, ∀ target, program.target? flow = some target →
      OnLevel program s target o.scope
  raise : ∀ raised origin, signal = .raise raised origin → OriginLies program s origin

/-- A work-stack entry as the lane reads one. -/
structure TokenLies (program : Program) (s : State) (token : Token) : Prop where
  flow : ∀ flow scope source, token = .flow flow scope source → ∀ target, program.target? flow = some target →
    OnLevel program s target scope
  begin : ∀ request, token = .begin request → BeginLies program s request

/-- An occurrence record `t` holds that `s` lacks, as the lane reads one: it lies where its work does, and a completion
queued in `s` finds under its identity what it named, or names it nowhere. -/
structure RecordLies (program : Program) (s : State) (o : Occurrence) : Prop where
  begun : o.begun = true → LiesAt program s o.continuation o.element o.scope
  reserved : o.begun = false → ReservedAt program s o
  body : o.role = .multiInstanceBody → o.begun = true ∧ o.continuation.body? = none
  source : (∃ old ∈ s.occurrences, old.id = o.id ∧ old.scope = o.scope ∧ old.continuation = o.continuation) ∨
    ∀ leave writes rule, Signal.complete o.id leave writes rule ∉ Laws.State.allSignals s

/-- The lane carries to a state that reads each scope occurrence its work names as `s` did, keeps the split, and whose
occurrences, runs and queued work `s` held or `t` places. -/
theorem LevelLane.carry (lane : LevelLane program s) (split : Split program t)
    (scopes : ∀ o ∈ t.occurrences, Under s t o.scope)
    (bodies : ∀ run ∈ t.slots.multiInstances, (run ∈ s.slots.multiInstances ∧ Under s t run.scope) ∨
      ∀ holder ∈ t.scopes, holder.id = run.scope → OfOwn holder run.element)
    (occurrences : ∀ o ∈ t.occurrences, o ∈ s.occurrences ∨ RecordLies program s o)
    (tokens : ∀ token ∈ Laws.State.allQueuedTokens t, token ∈ Laws.State.allQueuedTokens s ∨ TokenLies program t token)
    (signals : ∀ signal ∈ Laws.State.allSignals t, signal ∈ Laws.State.allSignals s ∨ SignalLies program t signal)
    (flowScopes : ∀ flow scope source, Token.flow flow scope source ∈ Laws.State.allQueuedTokens s → Under s t scope)
    (beginScopes : ∀ request, Queued s request → Under s t request.scope)
    (occurScopes : ∀ element scope leave writes rule offers,
      Signal.occur element scope leave writes rule offers ∈ Laws.State.allSignals s → Under s t scope)
    (raiseScopes : ∀ raised origin, Signal.raise raised origin ∈ Laws.State.allSignals s → Under s t origin.scope) :
    LevelLane program t where
  split := split
  begun o inside begun := by
    rcases occurrences o inside with old | new
    · exact (lane.begun o old begun).under (scopes o inside)
    · exact (new.begun begun).under (scopes o inside)
  reserved o inside begun := by
    rcases occurrences o inside with old | new
    · exact (lane.reserved o old begun).under (scopes o inside)
    · exact (new.reserved begun).under (scopes o inside)
  bodies o inside body := (occurrences o inside).elim (fun old => lane.bodies o old body) fun new => new.body body
  runs run inside holder held named := by
    rcases bodies run inside with ⟨old, under⟩ | new
    · exact lane.runs run old holder (under holder held named) named
    · exact new holder held named
  tokens flow scope source inside target ends := by
    rcases tokens _ inside with old | new
    · exact (lane.tokens flow scope source old target ends).under (flowScopes flow scope source old)
    · exact new.flow flow scope source rfl target ends
  begins request queued := by
    rcases queued with signalled | deferred
    · rcases signals _ signalled with old | new
      · exact (lane.begins request (.inl old)).under (beginScopes request (.inl old))
      · exact new.begin request rfl
    · rcases tokens _ deferred with old | new
      · exact (lane.begins request (.inr old)).under (beginScopes request (.inr old))
      · exact new.begin request rfl
  occurs element scope leave writes rule offers inside := by
    rcases signals _ inside with old | new
    · exact (lane.occurs element scope leave writes rule offers old).under (occurScopes _ _ _ _ _ _ old)
    · exact new.occur element scope leave writes rule offers rfl
  completes id selected writes rule inside o member named flows flow listed target ends := by
    rcases signals _ inside with old | new
    · rcases occurrences o member with kept | fits
      · exact (lane.completes id selected writes rule old o kept named flows flow listed target ends).under (scopes o member)
      · rcases fits.source with ⟨twin, kept, same, scope, continuation⟩ | none_
        · have on := lane.completes id selected writes rule old twin kept (same.trans named) (continuation.trans flows) flow
            listed target ends
          rw [scope] at on
          exact on.under (scopes o member)
        · exact absurd (named ▸ old) (none_ _ _ _)
    · exact new.complete id selected writes rule rfl o member named flows flow listed target ends
  raises raised origin inside := by
    rcases signals _ inside with old | new
    · exact (lane.raises raised origin old).under (raiseScopes raised origin old)
    · exact new.raise raised origin rfl

/-- What a change must keep for the split: no new scope occurrence, and each kept one's owner as it was. -/
theorem Split.shrink (split : Split program s) (scopes : ∀ entry ∈ t.scopes, entry ∈ s.scopes)
    (owners : ∀ entry ∈ t.scopes, ∀ owner, entry.occurrence = some owner → ∀ o ∈ s.occurrences, o.id = owner →
      ∃ kept ∈ t.occurrences, kept.id = owner ∧ kept.continuation = o.continuation) : Split program t := by
  intro entry inside holder held linked
  obtain ⟨element, named, at_⟩ := split entry (scopes entry inside) holder (scopes holder held) linked
  refine ⟨element, named, ?_⟩
  cases owned : entry.occurrence with
  | none => rw [owned] at at_; exact at_
  | some owner =>
    rw [owned] at at_
    obtain ⟨o, member, same, lies⟩ := at_
    obtain ⟨kept, stands, id, continuation⟩ := owners entry inside owner owned o member same
    exact ⟨kept, stands, id, continuation ▸ lies⟩

/-- **Every removal keeps the split**: a scope occurrence that still stands has its owner still (`Owned.scopeOwners`). -/
theorem Split.removed (split : Split program s) (formed : WellFormed program s) (after : WellFormed program t)
    (scopes : ∀ entry ∈ t.scopes, entry ∈ s.scopes) (occurrences : ∀ o ∈ t.occurrences, o ∈ s.occurrences) :
    Split program t :=
  split.shrink scopes fun entry inside owner owned o member same => by
    obtain ⟨kept, stands, id, -⟩ := after.owned.scopeOwners entry inside owner owned
    obtain rfl := Laws.State.nodup_map_eq formed.distinct.occurrences (occurrences kept stands) member (id.trans same.symm)
    exact ⟨kept, stands, id, rfl⟩

/-- **Putting an occurrence keeps the split**: an owner has begun, so a reservation begun or replaced is none. -/
theorem Split.put (split : Split program s) (formed : WellFormed program s) (scopes : t.scopes = s.scopes)
    (occurrences : ∀ o ∈ s.occurrences, o.begun = true → o ∈ t.occurrences) : Split program t :=
  split.shrink (fun _ inside => scopes ▸ inside) fun entry inside owner owned o member same => by
    obtain ⟨own, stands, id, begun⟩ := formed.owned.scopeOwners entry (scopes ▸ inside) owner owned
    obtain rfl := Laws.State.nodup_map_eq formed.distinct.occurrences stands member (id.trans same.symm)
    exact ⟨own, occurrences own stands begun, id, rfl⟩

/-- The lane carries to a state with `s`'s scope occurrences and begun occurrences, whose other records and work `s` held
or `t` places. -/
theorem LevelLane.within (formed : WellFormed program s) (lane : LevelLane program s) (scopes : t.scopes = s.scopes)
    (begun : ∀ o ∈ s.occurrences, o.begun = true → o ∈ t.occurrences)
    (occurrences : ∀ o ∈ t.occurrences, o ∈ s.occurrences ∨ RecordLies program s o)
    (bodies : ∀ run ∈ t.slots.multiInstances, run ∈ s.slots.multiInstances ∨
      ∀ holder ∈ t.scopes, holder.id = run.scope → OfOwn holder run.element)
    (tokens : ∀ token ∈ Laws.State.allQueuedTokens t, token ∈ Laws.State.allQueuedTokens s ∨ TokenLies program t token)
    (signals : ∀ signal ∈ Laws.State.allSignals t, signal ∈ Laws.State.allSignals s ∨ SignalLies program t signal) :
    LevelLane program t :=
  have under : ∀ scope, Under s t scope := fun _ _ inside _ => scopes ▸ inside
  lane.carry (lane.split.put formed scopes begun) (fun _ _ => under _) (fun run inside => (bodies run inside).imp_left
    fun old => ⟨old, under _⟩) occurrences tokens signals (fun _ _ _ _ => under _) (fun _ _ => under _)
    (fun _ _ _ _ _ _ _ => under _) fun _ _ _ => under _

/-- **Every removal keeps the lane**: the clauses read only what stands and what is queued. -/
theorem LevelLane.shrink (formed : WellFormed program s) (after : WellFormed program t) (lane : LevelLane program s)
    (scopes : ∀ entry ∈ t.scopes, entry ∈ s.scopes) (occurrences : ∀ o ∈ t.occurrences, o ∈ s.occurrences)
    (bodies : ∀ run ∈ t.slots.multiInstances, run ∈ s.slots.multiInstances)
    (tokens : ∀ token ∈ Laws.State.allQueuedTokens t, token ∈ Laws.State.allQueuedTokens s)
    (signals : ∀ signal ∈ Laws.State.allSignals t, signal ∈ Laws.State.allSignals s) : LevelLane program t :=
  have under : ∀ scope, Under s t scope := fun _ _ inside _ => scopes _ inside
  lane.carry (lane.split.removed formed after scopes occurrences) (fun _ _ => under _)
    (fun run inside => .inl ⟨bodies run inside, under _⟩) (fun o inside => .inl (occurrences o inside))
    (fun _ inside => .inl (tokens _ inside)) (fun _ inside => .inl (signals _ inside)) (fun _ _ _ _ => under _)
    (fun _ _ => under _) (fun _ _ _ _ _ _ _ => under _) fun _ _ _ => under _

/-- An update of nothing the lane reads keeps it (`Proofs.Frame.Unmoved`). -/
theorem LevelLane.frame (moved : Proofs.Frame.Unmoved s t) (lane : LevelLane program s) : LevelLane program t := by
  have under : ∀ scope, Under s t scope := fun _ _ inside _ => moved.scopes ▸ inside
  have begins : ∀ request, Queued t request → Queued s request := fun request queued => by
    rcases queued with signalled | deferred
    · exact .inl (Laws.Step.mem_beginsOf.mp (moved.allBegins ▸ Laws.Step.mem_beginsOf.mpr signalled))
    · exact .inr (Laws.Step.mem_deferredOf.mp (moved.allDeferred ▸ Laws.Step.mem_deferredOf.mpr deferred))
  refine ⟨lane.split.shrink (fun _ inside => moved.scopes ▸ inside) fun _ _ _ _ o member same =>
      ⟨o, moved.occurrences ▸ member, same, rfl⟩,
    fun o inside begun => (lane.begun o (moved.occurrences ▸ inside) begun).under (under _),
    fun o inside begun => (lane.reserved o (moved.occurrences ▸ inside) begun).under (under _),
    fun o inside => lane.bodies o (moved.occurrences ▸ inside),
    fun run inside holder held named => lane.runs run (moved.multiInstances ▸ inside) holder (moved.scopes ▸ held) named,
    fun flow scope source inside target ends =>
      (lane.tokens flow scope source (moved.unbegun _ inside (Laws.State.flow_ne_begin _ _ _)) target ends).under (under _),
    fun request queued => (lane.begins request (begins request queued)).under (under _),
    fun element scope leave writes rule offers inside =>
      (lane.occurs element scope leave writes rule offers (moved.placings _ inside rfl)).under (under _),
    fun id selected writes rule inside o member named flows flow listed target ends => ?_,
    fun raised origin inside => (lane.raises raised origin (moved.placings _ inside rfl)).under (under _)⟩
  have nonempty : selected ≠ [] := fun empty => by rw [empty] at listed; cases listed
  exact (lane.completes id selected writes rule (moved.placings _ inside (Laws.Step.placing_named nonempty)) o
    (moved.occurrences ▸ member) named flows flow listed target ends).under (under _)

end Kernel.Proofs.Former
