module

public import Kernel.Proofs.MultiInstance.Numbered

/-! # Proofs: the numbering of Multi-Instance instances through the frame

What each state operation the hooks and `Step`'s phases apply keeps of `Numbered`, the numbering lane's relation
(`Kernel.Proofs.MultiInstance.Numbered`). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.MultiInstance

variable {le : Issue → Issue → Bool}

open Kernel
open Kernel.Laws.State (WellFormed scopeIds)
open Kernel.Laws.MultiInstance (LoopOf IdsUnique NumberedInOrder InstancesPlaced BeginsQueued BeginsOrdered
  QueuedFor Owned BodyOwns InstancesUnowned RunsKeyed)
open Kernel.Laws.Step (OccurPending)
/-! ## The frame -/

/-- A change that keeps everything `Numbered` reads but the scope occurrences, which it only takes away from, and the
pending reservations, which it adds to only with elements that do not loop, `Shrinks`. -/
theorem Shrinks.same {program : Program} {s t : State} (occurrences : t.occurrences = s.occurrences)
    (scopes : ∀ entry ∈ t.scopes, entry ∈ s.scopes) (runs : t.slots.multiInstances = s.slots.multiInstances)
    (fewer : BeginsFewer s t)
    (pending : ∀ element, OccurPending t element → OccurPending s element ∨ ∀ loop, ¬ LoopOf program element loop) :
    Shrinks program s t :=
  ⟨runs ▸ .refl _, fun _ inside => occurrences ▸ inside, fun entry inside => .inl (scopes entry inside),
    fun _ member outside => absurd (runs ▸ member) outside, fewer, pending⟩

/-- An active instance's scope occurrence of a body whose scope occurrence lies within `scope` lies strictly within it:
it lies directly below the body's, which no scope occurrence below it holds. -/
theorem slot_strictly {program : Program} {s : State} (formed : WellFormed program s) (owns : SlotsOwned s)
    {run : MultiInstanceRun} (member : run ∈ s.slots.multiInstances) {scope : ScopeOccurrenceId}
    (within : Laws.State.Within s run.scope scope) {inner : ScopeOccurrenceId} (active : Iteration.active inner ∈ run.instances) :
    Laws.State.StrictlyWithin s inner scope := by
  obtain ⟨index, slot⟩ := List.mem_iff_getElem?.mp active
  obtain ⟨e, eIn, eNamed, eLink⟩ := (owns.owned run member).instanceScopes index inner slot
  subst eNamed
  exact ⟨.parent e run.scope scope eIn eLink within, fun same =>
    Laws.State.parent_not_within formed eIn eLink (same ▸ within)⟩

/-- Clearing a scope occurrence that stands keeps `Numbered`: a body that goes lies within it, so its instances' scope
occurrences go too. -/
theorem NumberedBy.clearInside (le : Issue → Issue → Bool) {below : Issue → Issue → Prop} {program other : Program} {s : State} (formed : WellFormed other s) (owns : SlotsOwned s)
    {scope : ScopeOccurrenceId} (present : scope ∈ scopeIds s) (keep : List OccurrenceId) (held : NumberedBy below program s) :
    NumberedBy below program (s.clearInside le scope keep) := by
  have cleared := Laws.State.clearInside_cleared (le := le) formed present keep
  refine held.shrink ⟨by rw [cleared.bodies]; exact List.filter_sublist,
    fun o inside => ((cleared.occurrences o).mp inside).1, fun e inside => .inl ((cleared.scopes e).mp inside).1,
    fun run member outside inner active stands => ?_, .of_kept cleared.queues,
    fun _ pending => .inl (Laws.Step.occurPending_kept cleared.queues cleared.slots pending)⟩
  obtain ⟨e, eIn, eNamed⟩ := List.mem_map.mp stands
  obtain ⟨_, notWithin⟩ := (cleared.scopes e).mp eIn
  have within : Laws.State.Within s run.scope scope := by
    rw [cleared.bodies] at outside
    have contained : (s.inside scope).contains run.scope = true := Classical.byContradiction fun other =>
      outside (List.mem_filter.mpr ⟨member, by simpa using other⟩)
    exact (Laws.State.inside_iff formed present _).mp (by simpa using contained)
  exact notWithin (eNamed ▸ slot_strictly formed owns member within active)

/-- Leaving a scope occurrence that stands keeps `Numbered`, as clearing it does. -/
theorem NumberedBy.leaveScope (le : Issue → Issue → Bool) {below : Issue → Issue → Prop} {program other : Program} {s : State} (formed : WellFormed other s) (owns : SlotsOwned s)
    {scope : ScopeOccurrenceId} (present : scope ∈ scopeIds s) (held : NumberedBy below program s) :
    NumberedBy below program (s.leaveScope le scope) := by
  have left := Laws.State.leaveScope_left (le := le) formed present
  have cleared := Laws.State.clearInside_cleared (le := le) formed present []
  obtain ⟨_, bodies, _⟩ := Laws.State.leaveScope_slots s scope
  refine held.shrink ⟨by rw [bodies, cleared.bodies]; exact List.filter_sublist,
    fun o inside => ((left.occurrences o).mp inside).1, fun e inside => .inl ((left.scopes e).mp inside).1,
    fun run member outside inner active stands => ?_, .of_kept left.queues,
    fun _ pending => .inl (Laws.Step.occurPending_kept left.queues left.slots pending)⟩
  obtain ⟨e, eIn, eNamed⟩ := List.mem_map.mp stands
  obtain ⟨_, notWithin⟩ := (left.scopes e).mp eIn
  have within : Laws.State.Within s run.scope scope := by
    rw [bodies, cleared.bodies] at outside
    have contained : (s.inside scope).contains run.scope = true := Classical.byContradiction fun other =>
      outside (List.mem_filter.mpr ⟨member, by simpa using other⟩)
    exact (Laws.State.inside_iff formed present _).mp (by simpa using contained)
  exact notWithin (eNamed ▸ (slot_strictly formed owns member within active).1)

/-- Disarming a host keeps `Numbered`: it drops only reservations. -/
theorem NumberedBy.disarm {below : Issue → Issue → Prop} {program : Program} {s : State} (host : OccurrenceId) (held : NumberedBy below program s) :
    NumberedBy below program (s.disarm host) := by
  have within := fun o (inside : o ∈ (s.disarm host).occurrences) => (Laws.State.disarm_occurrences s host).subset inside
  rw [Laws.State.disarm_def] at within ⊢
  exact held.shrink ⟨.refl _, within, fun _ inside => .inl inside,
    fun _ _ outside => absurd ‹_› outside, .of_kept (.of_eq rfl rfl rfl rfl), fun _ pending => .inl pending⟩

/-- Dropping an occurrence's record keeps `Numbered`. -/
theorem NumberedBy.withoutRecord {below : Issue → Issue → Prop} {program : Program} {s : State} (id : OccurrenceId) (held : NumberedBy below program s) :
    NumberedBy below program (State.withoutRecord s id) := by
  have fewer := (Laws.State.withoutRecord_occurrences_sublist s id).subset
  rw [Laws.State.withoutRecord_eq] at fewer ⊢
  exact held.shrink ⟨.refl _, fun _ inside => fewer inside, fun _ inside => .inl inside,
    fun _ _ outside => absurd ‹_› outside, .of_kept (.of_eq rfl rfl rfl rfl), fun _ pending => .inl pending⟩

/-- A variable write keeps `Numbered`. -/
theorem NumberedBy.setVariable {below : Issue → Issue → Prop} {program : Program} {s : State} (target : ScopeOccurrenceId) (name : String)
    (value : Value) (held : NumberedBy below program s) : NumberedBy below program (s.setVariable target name value) :=
  have same := Laws.State.setVariable_same s target name value
  held.shrink (.same same.occurrences (fun _ inside => same.scopes ▸ inside) (congrArg (·.multiInstances) same.slots)
    (.of_kept same.queues) fun _ pending => .inl (Laws.Step.occurPending_kept same.queues
      (.same same.slots) pending))

/-- Binding locals keeps `Numbered`. -/
theorem NumberedBy.bindLocals {below : Issue → Issue → Prop} {program : Program} {s : State} (scope : ScopeOccurrenceId)
    (locals : List (String × Value)) (held : NumberedBy below program s) :
    NumberedBy below program (s.bindLocals scope locals) :=
  have same := Laws.State.bindLocals_same s scope locals
  held.shrink (.same same.occurrences (fun _ inside => same.scopes ▸ inside) (congrArg (·.multiInstances) same.slots)
    (.of_kept same.queues) fun _ pending => .inl (Laws.Step.occurPending_kept same.queues
      (.same same.slots) pending))

/-- A change of the variables alone keeps the bodies' ownership. -/
theorem SlotsOwned.sameBut {s t : State} (owns : SlotsOwned s) (same : Laws.State.SameButVariables s t) :
    SlotsOwned t := by
  have runs := congrArg (·.multiInstances) same.slots
  obtain ⟨keyed, owned, bodyOwns, unowned⟩ := owns
  refine ⟨?_, fun run member => ?_, fun run member => ?_, fun run member => ?_⟩
  · unfold RunsKeyed; rw [runs]; exact keyed
  · obtain ⟨body, bodyScope, instanceScopes, ownScopes⟩ := owned run (runs ▸ member)
    refine ⟨?_, ?_, ?_, ownScopes⟩
    · rw [same.occurrences]; exact body
    · rw [same.scopes]; exact bodyScope
    · rw [same.scopes]; exact instanceScopes
  · unfold BodyOwns; rw [same.scopes]; exact bodyOwns run (runs ▸ member)
  · unfold InstancesUnowned; rw [same.scopes]; exact unowned run (runs ▸ member)

/-- A variable removal keeps `Numbered`. -/
theorem NumberedBy.removeVariable {below : Issue → Issue → Prop} {program : Program} {s : State} (target : ScopeOccurrenceId) (name : String)
    (held : NumberedBy below program s) : NumberedBy below program (s.removeVariable target name) :=
  have same := Laws.State.removeVariable_same s target name
  held.shrink (.same same.occurrences (fun _ inside => same.scopes ▸ inside) (congrArg (·.multiInstances) same.slots)
    (.of_kept same.queues) fun _ pending => .inl (Laws.Step.occurPending_kept same.queues
      (.same same.slots) pending))

/-- A change that moves nothing `Numbered` reads but the queued signals and tokens, keeping the begins among them, and
adds only reservations pending of elements that do not loop keeps `Numbered`. -/
theorem NumberedBy.unmoved {below : Issue → Issue → Prop} {program : Program} {s t : State} (held : NumberedBy below program s)
    (scopes : t.scopes = s.scopes) (occurrences : t.occurrences = s.occurrences)
    (runs : t.slots.multiInstances = s.slots.multiInstances)
    (begins : Laws.Step.beginsOf t.batchSignals = Laws.Step.beginsOf s.batchSignals)
    (deferred : Laws.Step.deferredOf t.batchTokens = Laws.Step.deferredOf s.batchTokens)
    (queuedSignals : t.queuedSignals = s.queuedSignals) (queuedTokens : t.queuedTokens = s.queuedTokens)
    (pending : ∀ element, OccurPending t element → OccurPending s element ∨ ∀ loop, ¬ LoopOf program element loop) :
    NumberedBy below program t :=
  held.shrink ⟨runs ▸ .refl _, fun _ inside => occurrences ▸ inside, fun _ inside => .inl (scopes ▸ inside),
    fun _ _ outside => absurd (runs ▸ ‹_›) outside, .same begins deferred queuedSignals queuedTokens, pending⟩

/-- An instance's `asyncAfter` job (R-04) keeps `Numbered`: its anchor is a reservation on the job counter, which
numbers no instance, and its item and issues move nothing `Numbered` reads. -/
theorem NumberedBy.openInstanceAfterJob {below : Issue → Issue → Prop} {program other : Program} {s : State}
    (formed : WellFormed other s) {scope : ScopeOccurrenceId} (stands : scope ∈ scopeIds s)
    (held : NumberedBy below program s) (dueMs : Nat) (priority : Option Int) (element : ElementId) (body : OccurrenceId) :
    NumberedBy below program (s.openInstanceAfterJob dueMs priority element scope body).1 := by
  have reserved := held.reserve (element := element) (role := .job) (continuation := .multiInstance body) (released := none) formed
    (.inr ⟨⟨body, rfl⟩, nofun⟩) stands
  rw [Laws.State.openInstanceAfterJob_eq, Laws.State.putItem_eq]
  exact reserved.unmoved rfl rfl rfl rfl rfl rfl rfl fun _ pending =>
    .inl (Laws.Step.occurPending_kept (.of_eq rfl rfl rfl rfl) (.same rfl) pending)

/-- Entering a scope occurrence at a key not issued keeps `Numbered`: no active instance and no queued begin names the
fresh key, each issued. -/
theorem NumberedBy.enter {below : Issue → Issue → Prop} {program other : Program} {s t : State} (formed : WellFormed other s) (owns : SlotsOwned s)
    (held : NumberedBy below program s) (scopes : ∀ entry ∈ t.scopes, entry ∈ s.scopes ∨ ¬ Laws.State.ScopeIssued s entry.id)
    (occurrences : t.occurrences = s.occurrences) (runs : t.slots.multiInstances = s.slots.multiInstances)
    (queues : Laws.State.QueuesKept s t)
    (slots : Laws.State.SlotsWithin s t) : NumberedBy below program t := by
  refine held.shrink ⟨runs ▸ .refl _, fun _ inside => occurrences ▸ inside, fun entry inside => ?_,
    fun _ _ outside => absurd (runs ▸ ‹_›) outside, .of_kept queues,
    fun _ pending => .inl (Laws.Step.occurPending_kept queues slots pending)⟩
  refine (scopes entry inside).imp_right fun fresh => ⟨fun run member active => ?_, fun request inQueue named => ?_⟩
  · obtain ⟨index, slot⟩ := List.mem_iff_getElem?.mp active
    obtain ⟨placed, placedIn, placedNamed, _⟩ := (owns.owned run member).instanceScopes index entry.id slot
    have below := formed.issued.scopes placed placedIn
    rw [placedNamed] at below
    exact fresh below
  · have below := formed.claimed.scopesIssued request inQueue
    rw [named] at below
    exact fresh below

/-- Entering a scope occurrence keeps `Numbered`. -/
theorem NumberedBy.enterScope {frame : Bool} {below : Issue → Issue → Prop} {program other : Program} {s : State} (formed : WellFormed other s) (owns : SlotsOwned s)
    (element : ElementId) (parent : ScopeOccurrenceId) (locals : List (String × Value)) (owner : Option OccurrenceId)
    (stands : parent ∈ Laws.State.scopeIds s) (held : NumberedBy below program s) :
    NumberedBy below program (s.enterScope element parent locals owner frame).1 := by
  have fresh := (Laws.State.enterScope_fresh (frame := frame) formed.historic formed.issuer element stands locals owner).1
  rw [Laws.State.enterScope_eq] at fresh ⊢
  exact held.enter formed owns (fun entry inside => (Laws.State.mem_scopeList_insert_cases inside).imp_right fun new => by
    rw [new]; exact fresh) rfl rfl (.of_eq rfl rfl rfl rfl) (.same rfl)

/-- Entering a Call's called root keeps `Numbered`. -/
theorem NumberedBy.enterCalled {below : Issue → Issue → Prop} {program other : Program} {s : State} (formed : WellFormed other s) (owns : SlotsOwned s)
    (called : Program) (call : Occurrence) (variables : List (String × Value)) (definition : DefinitionRef) (businessKey : Option String)
    (stands : call.scope ∈ Laws.State.scopeIds s) (held : NumberedBy below program s) :
    NumberedBy below program (s.enterCalled called call variables definition businessKey).1 := by
  have fresh := (Laws.State.enterCalled_fresh formed called stands variables definition businessKey).1
  rw [Laws.State.enterCalled_eq _ _ _ _ _] at fresh ⊢
  exact held.enter formed owns (fun entry inside => (Laws.State.mem_scopeList_insert_cases inside).imp_right fun new => by
    rw [new]; exact fresh) rfl rfl (.of_eq rfl rfl rfl rfl)
    ⟨fun _ member => member, fun _ member => member, fun _ member => member, id, fun _ _ found => found⟩

/-- A pair in order in a list with `last` appended was in order before, or ends at `last`. -/
theorem precedes_append {α : Type} {l : List α} {last first second : α}
    (precedes : Laws.State.Precedes (l ++ [last]) first second) :
    Laws.State.Precedes l first second ∨ second = last := by
  obtain ⟨front, back, rest⟩ := List.sublist_append_iff.mp precedes
  obtain ⟨split, frontIn, backIn⟩ := rest
  rcases List.sublist_cons_iff.mp backIn with empty | ⟨rest, rfl, restIn⟩
  · rw [List.sublist_nil.mp empty, List.append_nil] at split
    exact .inl (by rw [Laws.State.Precedes, split]; exact frontIn)
  · rw [List.sublist_nil.mp restIn] at split
    have reversed := congrArg List.reverse split
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.reverse_append, List.cons_append]
      at reversed
    exact .inr (List.cons.inj reversed).1

/-- Whether queuing `request` keeps `Numbered` without numbering it: it begins no instance and any reservation it names
lies in a scope occurrence some occurrence owns, which no active instance's is (`InstancesUnowned`), or it releases an
instance staged behind its job (R-01), which the numbering counted when the slot was opened, so no field about fresh
instance begins reads it. -/
inductive Unnumbered (s : State) (request : BeginRequest) : Prop where
  | other (continues : ∀ body, request.continuation ≠ .multiInstance body)
      (owned : ∀ id, request.reserved = some id → ∃ entry ∈ s.scopes, entry.id = request.scope ∧ entry.occurrence.isSome)
  | release (id : OccurrenceId) (named : request.reserved = some id)
      (staged : ∀ o ∈ s.occurrences, o.id = id → Laws.State.StagedInstance o ∧ o.scope = request.scope ∧
        request.continuation = o.continuation)

/-- Queuing a begin that the numbering does not number (`Unnumbered`) keeps `Numbered`. -/
theorem NumberedBy.signalBegin {below : Issue → Issue → Prop} {program : Program} {s : State} {request : BeginRequest} (owns : SlotsOwned s)
    (unnumbered : Unnumbered s request)
    (held : NumberedBy below program s) : NumberedBy below program (s.signal (.begin request)) := by
  obtain ⟨each, queued⟩ := held
  rw [Laws.State.signal_eq]
  have queuedIn : ∀ next, Laws.State.Queued { s with batchSignals := s.batchSignals ++ [.begin request] } next →
      Laws.State.Queued s next ∨ next = request := fun next named => by
    rcases named with signal | token
    · rcases List.mem_append.mp (Laws.State.allSignals_append s _ ▸ signal) with old | new
      · exact .inl (.inl old)
      · exact .inr (Laws.Step.begin_inj (List.mem_singleton.mp new))
    · exact .inl (.inr token)
  have fresh : ∀ body, request.continuation = .multiInstance body → request.reserved = none → False :=
    fun body on unreserved => by
      cases unnumbered with
      | other continues _ => exact continues body on
      | release _ named _ => rw [unreserved] at named; cases named
  have notFor : ∀ run index, ¬ QueuedFor run index request := fun _ _ for_ => fresh _ for_.1 for_.2.2
  have instanceIn : ∀ next, Laws.State.Queued { s with batchSignals := s.batchSignals ++ [.begin request] } next →
      ∀ body, next.continuation = .multiInstance body → next.reserved = none → Laws.State.Queued s next :=
    fun next named body on unreserved => (queuedIn next named).resolve_right fun same => fresh body (same ▸ on) (same ▸ unreserved)
  refine ⟨each, { queued with
    targets := fun next inQueue unreserved body on stands =>
      queued.targets next (instanceIn next inQueue body on unreserved) unreserved body on stands
    released := fun next inQueue id named body on o inside xid => ?_
    reserved := fun next inQueue run member active id named o inside xid xelement xrole => ?_
    occurs := fun element pending => queued.occurs element ?_
    ordered := fun run member => ?_
    above := fun run member next index queued' scope inQueue for_ slot begun =>
      queued.above run member next index queued' scope (instanceIn next inQueue _ for_.1 for_.2.2) for_ slot begun }⟩
  · rcases queuedIn next inQueue with old | rfl
    · exact queued.released next old id named body on o inside xid
    · cases unnumbered with
      | other continues _ => exact (continues body on).elim
      | release id' named' staged =>
        rw [named'] at named
        cases named
        exact (staged o inside xid).2
  · rcases queuedIn next inQueue with old | rfl
    · exact queued.reserved next old run member active id named o inside xid xelement xrole
    · cases unnumbered with
      | other _ owned =>
        obtain ⟨entry, entryIn, entryNamed, some⟩ := owned id named
        have none := owns.unowned run member next.scope active entry entryIn entryNamed
        rw [none] at some
        exact (Bool.false_ne_true some).elim
      | release id' named' staged =>
        rw [named'] at named
        cases named
        exact fun _ => ⟨(staged o inside xid).1, (staged o inside xid).2.2⟩
  · exact (Laws.Step.occurPending_append pending).resolve_right (by simp [Laws.Step.occursOf_begin])
  · have ordered := queued.ordered run member
    exact { ordered with
      signals := fun first second first' second' precedes one two => by
        rcases precedes_append precedes with old | new
        · exact ordered.signals first second first' second' old one two
        · exact absurd (Laws.Step.begin_inj new ▸ two) (notFor _ _)
      queues := fun first second first' second' signal token one two => by
        rcases List.mem_append.mp signal with old | new
        · exact ordered.queues first second first' second' old token one two
        · exact absurd (Laws.Step.begin_inj (List.mem_singleton.mp new) ▸ one) (notFor _ _)
      apart := fun first second first' second' batch one => by
        rcases batch with signal | token
        · rcases List.mem_append.mp signal with old | new
          · exact ordered.apart first second first' second' (.inl old) one
          · exact absurd (Laws.Step.begin_inj (List.mem_singleton.mp new) ▸ one) (notFor _ _)
        · exact ordered.apart first second first' second' (.inr token) one }

/-- Storing compensation runs keeps `Numbered` when each reservation they resume is pending already or of an element
that does not loop. -/
theorem NumberedBy.storeRuns {below : Issue → Issue → Prop} {program : Program} {s : State} (compensation : Compensations)
    {reporting : List ScopeOccurrenceId} (resumes : ∀ run ∈ compensation.runs, ∀ element at_ leave, run.resume = some (.occur element at_ leave) →
      OccurPending s element ∨ ∀ loop, ¬ LoopOf program element loop)
    (held : NumberedBy below program s) :
    NumberedBy below program { s with slots := { s.slots with compensation }, reporting } :=
  held.shrink (.same rfl (fun _ inside => inside) rfl (.of_kept (.of_eq rfl rfl rfl rfl)) fun element pending => by
    rcases pending with occur | compensate | resumed
    · exact .inl (.inl occur)
    · exact .inl (.inr (.inl compensate))
    · obtain ⟨run, member, rest⟩ := resumed
      obtain ⟨at_, leave, resume⟩ := rest
      exact resumes run member element at_ leave resume)

/-- Taking signals or tokens off the running batch keeps `Numbered`. -/
theorem NumberedBy.dequeue {below : Issue → Issue → Prop} {program : Program} {s : State} {signals : List Signal} {tokens : List Token}
    (fewer : signals.Sublist s.batchSignals) (fewerTokens : tokens.Sublist s.batchTokens) (held : NumberedBy below program s) :
    NumberedBy below program { s with batchSignals := signals, batchTokens := tokens } :=
  have kept : Laws.State.QueuesKept s { s with batchSignals := signals, batchTokens := tokens } :=
    ⟨fewer, fewerTokens, fun _ _ found => found, fun _ _ found => found⟩
  held.shrink ⟨.refl _, fun _ inside => inside, fun _ inside => .inl inside, fun _ _ outside => absurd ‹_› outside,
    .of_kept kept, fun _ pending => .inl (Laws.Step.occurPending_kept kept (.same rfl) pending)⟩

/-- Taking the closure's next signal off the queue keeps `Numbered`. -/
theorem NumberedBy.unqueue {below : Issue → Issue → Prop} {program : Program} {s : State} (unit : UnitKey) (held : NumberedBy below program s) :
    NumberedBy below program { s with queuedSignals := s.queuedSignals.erase unit } :=
  have kept : Laws.State.QueuesKept s { s with queuedSignals := s.queuedSignals.erase unit } :=
    ⟨.refl _, .refl _, fun _ _ found => (Laws.State.getElem?_of_erase found).1, fun _ _ found => found⟩
  held.shrink ⟨.refl _, fun _ inside => inside, fun _ inside => .inl inside, fun _ _ outside => absurd ‹_› outside,
    .of_kept kept, fun _ pending => .inl (Laws.Step.occurPending_kept kept (.same rfl) pending)⟩

/-- Taking the closure's next token off the queue keeps `Numbered`. -/
theorem NumberedBy.untoken {below : Issue → Issue → Prop} {program : Program} {s : State} (unit : UnitKey) (held : NumberedBy below program s) :
    NumberedBy below program (s.takeToken unit) := by
  have kept : Laws.State.QueuesKept s (s.takeToken unit) := by
    rw [Laws.State.takeToken_eq]
    exact ⟨.refl _, .refl _, fun _ _ found => found, fun _ _ found => (Laws.State.getElem?_of_erase found).1⟩
  rw [Laws.State.takeToken_eq] at kept ⊢
  exact held.shrink ⟨.refl _, fun _ inside => inside, fun _ inside => .inl inside, fun _ _ outside => absurd ‹_› outside,
    .of_kept kept, fun _ pending => .inl (Laws.Step.occurPending_kept kept (.same rfl) pending)⟩

/-- The keyed entry of a batch moved under `unit` is the batch's entry at its index, or was keyed before. -/
theorem batch_entry {β : Type} {batch : List β} {m : TreeMap UnitKey β compare} {step : Nat → UnitKey} {key : UnitKey}
    {value : β} (found : (batch.zipIdx.foldl (fun queued (entry, index) => queued.insert (step index) entry) m)[key]? =
      some value) : (∃ index, key = step index ∧ batch[index]? = some value) ∨ m[key]? = some value :=
  (Laws.State.foldl_insert_getElem? step batch.zipIdx m key value found).imp_left fun ⟨index, named, inside⟩ =>
    ⟨index, named, List.mem_zipIdx_iff_getElem?.mp inside⟩

/-- Moving the running batch under the micro-step's unit key keeps `Numbered`: the batch's begins become siblings under
that unit, whose index order is their batch order, since only completions key under a root of their own
(`Laws.Step.GroupsRoots`), and a body's begins are never both in the batch and keyed. -/
theorem NumberedBy.queueBatch {below : Issue → Issue → Prop} {program : Program} {s : State} (unit : UnitKey) (grouped : Nat → Option UnitKey)
    (groups : Laws.Step.GroupsRoots s grouped) (held : NumberedBy below program s) :
    NumberedBy below program (s.queueBatch unit grouped) := by
  have signalsIn := (Laws.State.allSignals_queueBatch s unit grouped).subset
  have tokensIn := (Laws.State.allQueuedTokens_queueBatch s unit grouped).subset
  obtain ⟨each, queued⟩ := held
  have queuedIn : ∀ request, Laws.State.Queued (s.queueBatch unit grouped) request → Laws.State.Queued s request :=
    fun _ inQueue => inQueue.imp (fun signal => signalsIn signal) fun token => tokensIn token
  rw [Laws.State.queueBatch_grouped_eq] at signalsIn tokensIn queuedIn ⊢
  let keyOf (index : Nat) : UnitKey := Laws.State.batchKey unit grouped index
  refine ⟨each, { queued with
    targets := fun request inQueue => queued.targets request (queuedIn request inQueue)
    released := fun request inQueue => queued.released request (queuedIn request inQueue)
    reserved := fun request inQueue => queued.reserved request (queuedIn request inQueue)
    occurs := fun element pending => queued.occurs element (Laws.Step.occurPending_within (fun _ inside => .inl (signalsIn inside))
      (.same rfl) pending)
    ordered := fun run member => ?_
    deferred := fun schedule request token => queued.deferred schedule request (tokensIn token)
    above := fun run member request index queued' scope inQueue =>
      queued.above run member request index queued' scope (queuedIn request inQueue) }⟩
  have ordered := queued.ordered run member
  exact {
    signals := fun _ _ _ _ precedes => absurd precedes.length_le (by simp)
    tokens := fun _ _ _ _ precedes => absurd precedes.length_le (by simp)
    queues := fun _ _ _ _ signal => absurd signal (by simp)
    apart := fun _ _ _ _ batch => absurd batch (by simp)
    keyedSignals := fun one two first second first' second' found found' a b order => by
      rcases batch_entry (step := keyOf) found with ⟨x, rfl, atX⟩ | old <;>
        rcases batch_entry (step := keyOf) found' with ⟨y, rfl, atY⟩ | old'
      · have unitX : keyOf x = unit.signalUnit (Laws.State.signalPlace grouped x) := Laws.State.batchKey_none (groups.begin atX)
        have unitY : keyOf y = unit.signalUnit (Laws.State.signalPlace grouped y) := Laws.State.batchKey_none (groups.begin atY)
        rw [unitX, unitY, Laws.State.UnitKey.breadth_siblings, Laws.State.UnitKey.compare_signal] at order
        exact ordered.signals first second first' second'
          (Laws.State.pair_of_getElem? (Nat.lt_of_not_le fun le =>
            Nat.not_lt.mpr (Laws.State.signalPlace_mono grouped le) (Nat.compare_eq_lt.mp order)) atX atY) a b
      · exact (ordered.apart first second first' second' (.inl (List.mem_of_getElem? atX)) a two (.inl old') b).elim
      · exact (ordered.apart second first second' first' (.inl (List.mem_of_getElem? atY)) b one (.inl old) a).elim
      · exact ordered.keyedSignals one two first second first' second' old old' a b order
    keyedTokens := fun one two first second first' second' found found' a b => by
      rcases batch_entry found with ⟨x, rfl, atX⟩ | old <;> rcases batch_entry found' with ⟨y, rfl, atY⟩ | old'
      · exact ⟨unit, x, y, rfl, rfl, fun lower => ordered.tokens first second first' second'
          (Laws.State.pair_of_getElem? lower atX atY) a b⟩
      · exact (ordered.apart first second first' second' (.inr (List.mem_of_getElem? atX)) a two (.inr old') b).elim
      · exact (ordered.apart second first second' first' (.inr (List.mem_of_getElem? atY)) b one (.inr old) a).elim
      · exact ordered.keyedTokens one two first second first' second' old old' a b
    keyedQueues := fun one two first second first' second' found found' a b => by
      rcases batch_entry (step := keyOf) found with ⟨x, rfl, atX⟩ | old <;> rcases batch_entry found' with ⟨y, rfl, atY⟩ | old'
      · exact ordered.queues first second first' second' (List.mem_of_getElem? atX) (List.mem_of_getElem? atY) a b
      · exact (ordered.apart first second first' second' (.inl (List.mem_of_getElem? atX)) a two (.inr old') b).elim
      · exact (ordered.apart second first second' first' (.inr (List.mem_of_getElem? atY)) b one (.inl old) a).elim
      · exact ordered.keyedQueues one two first second first' second' old old' a b }

/-- A fresh instance numbers nothing: it holds no body, occurrence, queued signal or token, nor reservation still to be
made. -/
theorem numbered_initial {below : Issue → Issue → Prop} (program : Program) (instanceId : String) (variables : List (String × Value))
    (businessKey : Option String) : NumberedBy below program (State.initial instanceId variables businessKey) := by
  have bodies := Laws.State.initial_bodies instanceId variables businessKey
  unfold NumberedBy
  refine ⟨fun _ member => by simp [bodies] at member, ?_⟩
  constructor <;> first
    | exact fun element pending => absurd pending (Laws.Step.occurPending_initial instanceId variables businessKey element)
    | simp [Laws.State.Queued, Laws.State.allSignals, Laws.State.allQueuedTokens, Laws.State.initial_eq,
        Laws.State.occurrences_eq, Laws.State.occurrenceList_empty]

end Kernel.Proofs.MultiInstance
