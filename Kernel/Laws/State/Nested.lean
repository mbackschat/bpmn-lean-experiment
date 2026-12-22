module

public import Kernel.Laws.State.Held
public import Kernel.Laws.State.Enter
import all Kernel.State

/-! # Laws of the kernel state: the scope tree and the work in it follow the IL nesting (DC17)

The scope tree's agreement with the IL nesting that the diamond's `withdraws` bridge reads
(`Kernel.Proofs.Concurrency.Removal`): every scope occurrence below another was entered for an element whose work is
placed in its parent's (`NestedKey`), and every occurrence, queued flow token and queued begin or occurrence lies where its
element's work may (`ScopePlaced`). Where work of an element may lie (`LiesIn`) is wider than the IL parent, because
the scope tree nests an element in itself and crosses processes: a Multi-Instance body's instance scope occurrences are
entered with the body's element under the body's (`Feature.MultiInstance.beginInstances`), a compensation handler is
begun inside a context scope occurrence of its own element (`Feature.Compensation.beginHandler`), and a called root
carries its Call's element while it holds the top level of a process the Call binds (`State.enterCalled`). An
occurrence lies one IL level lower than that (`PlacedIn.below`) where DC26 reserves an Event Sub-Process's start in the
scope occurrence the Event Sub-Process is entered from; the completion pipeline may start any standing reservation in
place (`Laws.Step.PipelinePhases.startReserved`), so the form is one for begun occurrences and reservations alike. A
scope occurrence is entered that far below too: a compensation Event Sub-Process's context, begun once its
Sub-Process completed, stands where the Sub-Process's work lay (TS kernel probe, 2026-12-08: the context of `H` in `P`
sits under the root, and under `U`'s re-entered scope occurrence when `P` lies in `U`).

Each clause holds for every standing scope occurrence under the key it names (`PlacedAt`), never that one stands, which
`WellFormed` says: so every removal keeps the pair (`Nests.shrink`), and a writer that adds work places it (`Nests.put`,
`begin_nests`, `reserve_nests`, `emit_nests`, `deferBegins_nests`, `signal_nests`). Entering a scope occurrence
(`enterScope_nests`, `enterCalled_nests`) takes a key no queued work names, as its issue history gives
(`Laws.State.entered_unissued`); a queued occurrence's scope occurrence enters that argument as a premise, since
`WellFormed` records the issue only of a queued begin's. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

variable {program : Program} {le : Issue → Issue → Bool}

open Kernel

/-- The IL element whose interior `id` lies in: an element's parent, a boundary's host's parent; `none` at a process's
top level. -/
def ilParent (program : Program) (id : ElementId) : Option ElementId :=
  match program.element? id with
  | some element => element.header.parent
  | none => (program.boundary? id).bind fun found => found.1.header.parent

theorem ilParent_of_element {program : Program} {id : ElementId} {element : Element}
    (found : program.element? id = some element) : ilParent program id = element.header.parent := by
  simp only [ilParent, found]

/-- The header that places the work of the element or boundary `id`: its element's own, a boundary's host's; `none` for
an identifier the program declares neither. A boundary has no header of its own, so its level, its process and the
Call that may bind that process are its host's (F2, 2026-12-22: a boundary at a called process's top level). -/
def placeHeader? (program : Program) (id : ElementId) : Option Header :=
  match program.element? id with
  | some element => some element.header
  | none => (program.boundary? id).map (·.1.header)

theorem placeHeader?_of_element {program : Program} {id : ElementId} {element : Element}
    (found : program.element? id = some element) : placeHeader? program id = some element.header := by
  simp only [placeHeader?, found]

/-- `ilParent` is the placing header's parent. -/
theorem ilParent_eq_placeHeader (program : Program) (id : ElementId) :
    ilParent program id = (placeHeader? program id).bind (·.parent) := by
  unfold ilParent placeHeader?
  split
  · rfl
  · cases (program.boundary? id) <;> rfl

/-- Whether the element `id` loops: its envelope carries a Multi-Instance loop. -/
def loops (program : Program) (id : ElementId) : Bool :=
  ((program.element? id).bind (·.envelope?)).any (·.multiInstance.isSome)

/-- Whether the element `id` runs as a compensation handler: an Activity or Scope marked for compensation, or a
Compensation Event Sub-Process; the IL reading of `AdmissionRegistry.compensationHandler`, which a law may not import. -/
def handles (program : Program) (id : ElementId) : Bool :=
  (program.element? id).any fun element => element.isCompensationActivity ||
    element.scope?.any fun (_, payload) => payload.kind.start?.any (·.trigger.isCompensation)

/-- Why work of `id` continuing by `work` may lie in a scope occurrence of `id` itself: it is an instance (`body?`) of a
looping element, whose instance scope occurrences carry the body's element (`Feature.MultiInstance.beginInstances`), or
any work of a compensation handler, begun in a context of its own element (`Feature.Compensation.beginHandler`, its
`asyncBefore` job's `.flow` reservation included, R-07). Read through `Continuation.body?` alone (guard 1). -/
def selfReason (program : Program) (work : Continuation) (id : ElementId) : Bool :=
  (work.body?.isSome && loops program id) || handles program id

/-- The reason reads a continuation only through whether it is an instance's. -/
theorem selfReason_congr {program : Program} {work work' : Continuation} {id : ElementId}
    (bodied : work'.body?.isSome = work.body?.isSome) : selfReason program work' id = selfReason program work id := by
  simp only [selfReason, bodied]

/-- Work of the element or boundary `id`, continuing by `work`, may lie in `holder`: at the root process's top level in
the root, by its IL parent or as a root-process element (`Program.children none`, where a root start begins); inside the
holder's element; as the holder's own element where `selfReason` admits it (an instance in its body's scope
occurrence, a handler's work in its context); or, in a called root, at the top level of the one process its Call binds.
A boundary is placed by its host (`placeHeader?`), so the root's process check and the called root's level, process and
binding read the host's header; an identifier the program declares neither lies in no called root. -/
inductive LiesIn (program : Program) (holder : ScopeOccurrence) (work : Continuation) (id : ElementId) : Prop where
  | root : holder.element = none → ilParent program id = none →
      (∀ header, placeHeader? program id = some header → program.processOf header = none) → LiesIn program holder work id
  | top : holder.element = none → (∃ element ∈ program.children none, element.header.id = id) → LiesIn program holder work id
  | inside {x : ElementId} : holder.element = some x → ilParent program id = some x → LiesIn program holder work id
  | self : holder.element = some id → selfReason program work id = true → LiesIn program holder work id
  | called {call : ElementId} {callElement : Element} {header host : Header} {payload : ActivityPayload}
      {calls : CallWork} {process bound : CalledProcess} : holder.calledInstance.isSome = true →
      holder.element = some call → program.element? call = some callElement →
      callElement.activity? = some (header, payload) → payload.work.call? = some calls →
      placeHeader? program id = some host → host.parent = none → program.processOf host = some process →
      program.calledProcessFor program.options.calledElementResolution (program.caller callElement.header) calls =
        [bound] →
      bound.definition = process.definition → LiesIn program holder work id

/-- Work of `id` lies in `holder` as `LiesIn` says, or one IL level below what lies there: DC26's Event Sub-Process
start, reserved in the scope occurrence its Event Sub-Process is entered from. -/
inductive PlacedIn (program : Program) (holder : ScopeOccurrence) (work : Continuation) (id : ElementId) : Prop where
  | lies : LiesIn program holder work id → PlacedIn program holder work id
  | below {sub : ElementId} : ilParent program id = some sub → LiesIn program holder work sub → PlacedIn program holder work id

/-- `child` was entered under `holder` for an element of the program whose work, continuing somehow, `PlacedIn` places
in `holder`: an instance scope occurrence has no owner occurrence, and a handler's own scope occurrence lies in its
context by the handler's `self`, so the nesting reads no continuation. -/
inductive EnteredUnder (program : Program) (holder child : ScopeOccurrence) : Prop where
  | intro {id : ElementId} {work : Continuation} : child.element = some id → (program.element? id).isSome = true →
      PlacedIn program holder work id → EnteredUnder program holder child

/-- **`NestedKey`**: every scope occurrence below another was entered for an element of the program whose work is
placed in its parent's. -/
def NestedKey (program : Program) (s : State) : Prop :=
  ∀ child ∈ s.scopes, ∀ holder ∈ s.scopes, child.parent = some holder.id → EnteredUnder program holder child

/-- Where work may lie reads only the holder's element and whether it is a called root. -/
theorem LiesIn.congr {holder holder' : ScopeOccurrence} {work : Continuation} {id : ElementId}
    (element : holder'.element = holder.element)
    (called : holder'.calledInstance.isSome = holder.calledInstance.isSome) (lies : LiesIn program holder work id) :
    LiesIn program holder' work id := by
  cases lies with
  | root none_ parent process => exact .root (element.trans none_) parent process
  | top none_ top => exact .top (element.trans none_) top
  | inside held parent => exact .inside (element.trans held) parent
  | self held reason => exact .self (element.trans held) reason
  | called isCalled held found activity work placed level process bound definition =>
    exact .called (called.trans isCalled) (element.trans held) found activity work placed level process bound definition

theorem PlacedIn.congr {holder holder' : ScopeOccurrence} {work : Continuation} {id : ElementId}
    (element : holder'.element = holder.element)
    (called : holder'.calledInstance.isSome = holder.calledInstance.isSome) (placed : PlacedIn program holder work id) :
    PlacedIn program holder' work id := by
  cases placed with
  | lies lies => exact .lies (lies.congr element called)
  | below parent lies => exact .below parent (lies.congr element called)

/-- Placement reads a continuation only through whether it is an instance's. -/
theorem LiesIn.rework {holder : ScopeOccurrence} {work work' : Continuation} {id : ElementId}
    (bodied : work'.body?.isSome = work.body?.isSome) (lies : LiesIn program holder work id) : LiesIn program holder work' id := by
  cases lies with
  | root a b c => exact .root a b c
  | top a b => exact .top a b
  | inside a b => exact .inside a b
  | self held reason => exact .self held ((selfReason_congr bodied).trans reason)
  | called a b c d e f g h i j => exact .called a b c d e f g h i j

theorem PlacedIn.rework {holder : ScopeOccurrence} {work work' : Continuation} {id : ElementId}
    (bodied : work'.body?.isSome = work.body?.isSome) (placed : PlacedIn program holder work id) :
    PlacedIn program holder work' id := by
  cases placed with
  | lies lies => exact .lies (lies.rework bodied)
  | below up lies => exact .below up (lies.rework bodied)

/-- Work of `id` continuing by `work` may lie in every standing scope occurrence keyed `scope`. -/
def PlacedAt (program : Program) (s : State) (work : Continuation) (scope : ScopeOccurrenceId) (id : ElementId) : Prop :=
  ∀ holder ∈ s.scopes, holder.id = scope → PlacedIn program holder work id

/-- A begin request lies where it begins, by its own continuation, and the reservation it names is of its element. -/
def BeginPlaced (program : Program) (s : State) (request : BeginRequest) : Prop :=
  PlacedAt program s request.continuation request.scope request.element ∧
    ∀ reserved ∈ s.occurrences, request.reserved = some reserved.id → reserved.element = request.element

/-- **`ScopePlaced`**: the root holds no element, and the work every occurrence, queued flow token, queued begin and
queued occurrence names lies where its element's work may, by the continuation it carries: an occurrence's own, a
begin's, `.flow` for a flow token and for a queued occurrence, which continues by its flows. -/
structure ScopePlaced (program : Program) (s : State) : Prop where
  root : ∀ holder ∈ s.scopes, holder.id = State.root → holder.element = none
  occurrences : ∀ occurrence ∈ s.occurrences, PlacedAt program s occurrence.continuation occurrence.scope occurrence.element
  flows : ∀ flow scope source, Token.flow flow scope source ∈ allQueuedTokens s → ∀ target, program.target? flow = some target →
    PlacedAt program s .flow scope target
  queued : ∀ request, Queued s request → BeginPlaced program s request
  occurs : ∀ element scope leave writes rule offers, Signal.occur element scope leave writes rule offers ∈ allSignals s →
    PlacedAt program s .flow scope element

/-- The scope tree and the work in it follow the IL nesting. -/
def Nests (program : Program) (s : State) : Prop := NestedKey program s ∧ ScopePlaced program s

/-! ## Frames -/

theorem PlacedAt.shrink {s t : State} {work : Continuation} {scope : ScopeOccurrenceId} {id : ElementId}
    (placed : PlacedAt program s work scope id)
    (scopes : ∀ entry ∈ t.scopes, entry ∈ s.scopes) : PlacedAt program t work scope id :=
  fun holder member named => placed holder (scopes holder member) named

theorem BeginPlaced.shrink {s t : State} {request : BeginRequest} (placed : BeginPlaced program s request)
    (scopes : ∀ entry ∈ t.scopes, entry ∈ s.scopes) (occurrences : ∀ o ∈ t.occurrences, o ∈ s.occurrences) :
    BeginPlaced program t request :=
  ⟨placed.1.shrink scopes, fun reserved member named => placed.2 reserved (occurrences reserved member) named⟩

/-- What a removal keeps: no scope occurrence, occurrence, flow token, queued begin or queued occurrence it did not
have. -/
structure Shrinks (s t : State) : Prop where
  scopes : ∀ entry ∈ t.scopes, entry ∈ s.scopes
  occurrences : ∀ o ∈ t.occurrences, o ∈ s.occurrences
  flows : ∀ flow scope source, Token.flow flow scope source ∈ allQueuedTokens t → Token.flow flow scope source ∈ allQueuedTokens s
  queued : ∀ request, Queued t request → Queued s request
  occurs : ∀ element scope leave writes rule offers, Signal.occur element scope leave writes rule offers ∈ allSignals t →
    Signal.occur element scope leave writes rule offers ∈ allSignals s

/-- A change that keeps a subset of each list shrinks. -/
theorem Shrinks.of_lists {s t : State} (scopes : ∀ entry ∈ t.scopes, entry ∈ s.scopes)
    (occurrences : ∀ o ∈ t.occurrences, o ∈ s.occurrences)
    (tokens : ∀ token ∈ allQueuedTokens t, token ∈ allQueuedTokens s)
    (signals : ∀ signal ∈ allSignals t, signal ∈ allSignals s) : Shrinks s t where
  scopes := scopes
  occurrences := occurrences
  flows _ _ _ inside := tokens _ inside
  queued _ queued := queued.imp (signals _ ·) (tokens _ ·)
  occurs _ _ _ _ _ _ inside := signals _ inside

/-- A change of neither the scope occurrences, the occurrences nor the queues shrinks. -/
theorem Shrinks.same {s t : State} (scopes : t.scopeMap = s.scopeMap) (occurrences : t.occurrenceMap = s.occurrenceMap)
    (tokens : allQueuedTokens t = allQueuedTokens s) (signals : allSignals t = allSignals s) : Shrinks s t :=
  .of_lists (fun _ inside => scopes_congr scopes ▸ inside) (fun _ inside => occurrences_congr occurrences ▸ inside)
    (fun _ inside => tokens ▸ inside) (fun _ inside => signals ▸ inside)

/-- **Every removal keeps the pair**: the clauses read only what stands and what is queued. -/
theorem Nests.shrink {s t : State} (nests : Nests program s) (shrinks : Shrinks s t) : Nests program t := by
  obtain ⟨key, placed⟩ := nests
  refine ⟨fun child inside holder held linked => key child (shrinks.scopes child inside) holder (shrinks.scopes holder held)
    linked, ⟨fun holder held named => placed.root holder (shrinks.scopes holder held) named, fun o inside => ?_,
    fun flow scope source inside target found => ?_, fun request queued => ?_, fun element scope leave writes rule offers inside => ?_⟩⟩
  · exact (placed.occurrences o (shrinks.occurrences o inside)).shrink shrinks.scopes
  · exact (placed.flows flow scope source (shrinks.flows flow scope source inside) target found).shrink shrinks.scopes
  · exact (placed.queued request (shrinks.queued request queued)).shrink shrinks.scopes shrinks.occurrences
  · exact (placed.occurs element scope leave writes rule offers (shrinks.occurs element scope leave writes rule offers inside)).shrink
      shrinks.scopes

/-- A change of neither the scope occurrences, the occurrences nor the queues keeps the pair. -/
theorem Nests.same {s t : State} (nests : Nests program s) (scopes : t.scopeMap = s.scopeMap)
    (occurrences : t.occurrenceMap = s.occurrenceMap) (tokens : allQueuedTokens t = allQueuedTokens s)
    (signals : allSignals t = allSignals s) : Nests program t :=
  nests.shrink (.same scopes occurrences tokens signals)

/-- Queued begins are the same where the queues are. -/
theorem queued_congr {s t : State} (tokens : allQueuedTokens t = allQueuedTokens s) (signals : allSignals t = allSignals s)
    {request : BeginRequest} : Queued t request ↔ Queued s request := by
  simp only [Queued, tokens, signals]

/-- **A writer that adds occurrences and keeps the scope occurrences and the queues** keeps the pair when each
occurrence it adds lies where its element's work may, and is of the element of every queued begin naming it. -/
theorem Nests.put {s t : State} (nests : Nests program s) (scopes : t.scopeMap = s.scopeMap)
    (tokens : allQueuedTokens t = allQueuedTokens s) (signals : allSignals t = allSignals s)
    (occurrences : ∀ o ∈ t.occurrences, o ∈ s.occurrences ∨ (PlacedAt program s o.continuation o.scope o.element ∧
      ∀ request, Queued s request → request.reserved = some o.id → o.element = request.element)) :
    Nests program t := by
  obtain ⟨key, placed⟩ := nests
  have same := scopes_congr scopes
  have at_ : ∀ {work scope id}, PlacedAt program s work scope id → PlacedAt program t work scope id :=
    fun placed => placed.shrink fun _ inside => same ▸ inside
  refine ⟨fun child inside holder held => key child (same ▸ inside) holder (same ▸ held),
    ⟨fun holder held => placed.root holder (same ▸ held), fun o inside => ?_,
    fun flow scope source inside target found => at_ (placed.flows flow scope source (tokens ▸ inside) target found),
    fun request queued => ?_,
    fun element scope leave writes rule offers inside => at_ (placed.occurs element scope leave writes rule offers (signals ▸ inside))⟩⟩
  · rcases occurrences o inside with old | ⟨new, _⟩
    · exact at_ (placed.occurrences o old)
    · exact at_ new
  · have before := (queued_congr tokens signals).mp queued
    refine ⟨at_ (placed.queued request before).1, fun reserved member named => ?_⟩
    rcases occurrences reserved member with old | ⟨_, element⟩
    · exact (placed.queued request before).2 reserved old named
    · exact element request before named

/-- A queued begin names only issued reservations (`ReservationsClaimed.named`), so none under an unissued key. -/
theorem unnamed_of_unissued {s : State} (formed : WellFormed program s) {id : OccurrenceId}
    (unissued : ¬ OccurrenceIssued s id) : ∀ request, Queued s request → request.reserved ≠ some id := by
  intro request queued named
  apply unissued
  have member : id ∈ names request := by simp [names, named]
  exact ((formed.claimed.named request queued).2 id member).1.1

/-! ## Occurrences put -/

/-- **Beginning a request** (`State.beginOccurrence`) that lies where it begins, in a scope occurrence that stands: the
begun occurrence is the request's reservation, of its element, or a fresh one of its element, under a key no queued
begin names. -/
theorem begin_nests {s : State} (formed : WellFormed program s) (nests : Nests program s) {request : BeginRequest}
    (stands : request.scope ∈ standingKeys s) (placed : BeginPlaced program s request) (role : ActivationRole)
    (sourceType : String) : Nests program (s.beginOccurrence request role sourceType).1 := by
  have begins := beginOccurrence_begins (state := s) request (fun _ => formed.distinct.occurrencesKeyed) role sourceType
  refine nests.put begins.scopeMap begins.tokens begins.signals fun o inside => ?_
  rcases begins.mem_occurrences inside with old | rfl
  · exact .inl old
  refine .inr ⟨?_, ?_⟩
  · rw [begins.scope, begins.continued]
    rcases begins.source with ⟨reserved, kept⟩ | ⟨reserved, moved⟩ | fresh
    · rw [kept.element, placed.2 reserved kept.member kept.named]; exact placed.1
    · rw [moved.element, placed.2 reserved moved.member moved.named]; exact placed.1
    · rw [fresh.element]; exact placed.1
  · intro other queued named
    rcases begins.source with ⟨reserved, kept⟩ | ⟨_, moved⟩ | fresh
    · rw [kept.element]
      exact (nests.2.queued other queued).2 reserved kept.member (by rw [named, kept.id])
    · exact absurd named (unnamed_of_unissued formed (moved.fresh formed.issuer stands) other queued)
    · exact absurd named (unnamed_of_unissued formed (fresh.fresh formed.issuer stands) other queued)

/-- **A reservation** (`State.reserve`) of an element whose work lies in the scope occurrence, which stands: its key was
never issued, so no queued begin names it. -/
theorem reserve_nests {s : State} (formed : WellFormed program s) (nests : Nests program s) {element : ElementId}
    {scope : ScopeOccurrenceId} (stands : scope ∈ standingKeys s) (placed : PlacedAt program s .flow scope element) :
    Nests program (s.reserve element scope).1 := by
  have reserves := reserve_reserves s element scope
  refine nests.put reserves.scopeMap reserves.tokens reserves.signals fun o inside => ?_
  rcases reserves.mem_occurrences inside with old | rfl
  · exact .inl old
  refine .inr ⟨by rw [reserves.placed, reserves.kind, show (s.reserve element scope).2.continuation = .flow from rfl]; exact placed, fun request queued named => ?_⟩
  exact absurd named (unnamed_of_unissued formed (reserves.fresh formed.issuer (by rw [reserves.placed]; exact stands))
    request queued)

/-- **Starting a reservation** (`State.startReserved`) puts it, begun, under its identity where it stood. -/
theorem startReserved_nests {s : State} (nests : Nests program s) {occurrence : Occurrence}
    (member : occurrence ∈ s.occurrences) (sourceType : String) : Nests program (s.startReserved occurrence sourceType).1 := by
  cases unbegun : occurrence.begun
  · have starts := startReserved_starts s sourceType unbegun
    refine nests.put starts.scopeMap starts.tokens starts.signals fun o inside => ?_
    rcases starts.mem_occurrences inside with old | rfl
    · exact .inl old
    exact .inr ⟨nests.2.occurrences occurrence member,
      fun request queued named => (nests.2.queued request queued).2 occurrence member named⟩
  · rw [startReserved_begun s sourceType unbegun]; exact nests

/-- Closing an occurrence's own items (`State.closeOwnItems`) touches neither the scope occurrences, the occurrences
nor the queues. -/
theorem closeOwnItems_nests {s : State} (nests : Nests program s) (id : OccurrenceId) :
    Nests program (s.closeOwnItems id) := by
  rw [closeOwnItems_def]; exact nests.same rfl rfl rfl rfl

/-- Journalling an end (`State.recordEnd`) touches neither. -/
theorem recordEnd_nests {s : State} (nests : Nests program s) (key : OccurrenceKey) (terminal : Terminal) :
    Nests program (s.recordEnd key terminal) := by
  rw [recordEnd_eq]; exact nests.same rfl rfl rfl rfl

/-! ## Work queued -/

/-- **A writer that queues work and keeps the scope occurrences and the occurrences** keeps the pair when each flow
token it queues leads to work that lies in its scope occurrence, each begin it queues lies where it begins, and each
occurrence it queues lies in its scope occurrence. -/
theorem Nests.queue {s t : State} (nests : Nests program s) (scopes : t.scopeMap = s.scopeMap)
    (occurrences : t.occurrenceMap = s.occurrenceMap) {tokens : List Token} {signals : List Signal}
    (queuedTokens : allQueuedTokens t = allQueuedTokens s ++ tokens) (queuedSignals : allSignals t = allSignals s ++ signals)
    (flows : ∀ flow scope source, Token.flow flow scope source ∈ tokens → ∀ target, program.target? flow = some target →
      PlacedAt program s .flow scope target)
    (begins : ∀ request, (Signal.begin request ∈ signals ∨ Token.begin request ∈ tokens) → BeginPlaced program s request)
    (occurs : ∀ element scope leave writes rule offers, Signal.occur element scope leave writes rule offers ∈ signals →
      PlacedAt program s .flow scope element) : Nests program t := by
  obtain ⟨key, placed⟩ := nests
  have same := scopes_congr scopes
  have sameOccurrences := occurrences_congr occurrences
  have at_ : ∀ {work scope id}, PlacedAt program s work scope id → PlacedAt program t work scope id :=
    fun placed => placed.shrink fun _ inside => same ▸ inside
  have request_ : ∀ {request}, BeginPlaced program s request → BeginPlaced program t request :=
    fun placed => placed.shrink (fun _ inside => same ▸ inside) fun _ inside => sameOccurrences ▸ inside
  refine ⟨fun child inside holder held => key child (same ▸ inside) holder (same ▸ held),
    ⟨fun holder held => placed.root holder (same ▸ held),
    fun o inside => at_ (placed.occurrences o (sameOccurrences ▸ inside)), fun flow scope source inside target found => ?_,
    fun request queued => ?_, fun element scope leave writes rule offers inside => ?_⟩⟩
  · rw [queuedTokens] at inside
    rcases List.mem_append.mp inside with old | new
    · exact at_ (placed.flows flow scope source old target found)
    · exact at_ (flows flow scope source new target found)
  · rcases queued with signalled | token
    · rw [queuedSignals] at signalled
      rcases List.mem_append.mp signalled with old | new
      · exact request_ (placed.queued request (.inl old))
      · exact request_ (begins request (.inl new))
    · rw [queuedTokens] at token
      rcases List.mem_append.mp token with old | new
      · exact request_ (placed.queued request (.inr old))
      · exact request_ (begins request (.inr new))
  · rw [queuedSignals] at inside
    rcases List.mem_append.mp inside with old | new
    · exact at_ (placed.occurs element scope leave writes rule offers old)
    · exact at_ (occurs element scope leave writes rule offers new)

/-- **Emitting flow tokens** (`State.emit`) whose targets lie in the scope occurrence. -/
theorem emit_nests {s : State} (nests : Nests program s) {flows : List FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource}
    (placed : ∀ flow ∈ flows, ∀ target, program.target? flow = some target → PlacedAt program s .flow scope target) :
    Nests program (s.emit flows scope source) := by
  rw [emit_eq]
  refine nests.queue (tokens := flows.map (Token.flow · scope source)) (signals := []) rfl rfl
    (by simp [allQueuedTokens]) (by simp [allSignals]) (fun flow at_ _ inside target found => ?_) (fun request new => ?_)
    (fun _ _ _ _ _ _ inside => by cases inside)
  · obtain ⟨emitted, member, made⟩ := List.mem_map.mp inside
    cases made
    exact placed flow member target found
  · rcases new with signal | token
    · cases signal
    · obtain ⟨_, _, made⟩ := List.mem_map.mp token
      cases made

/-- **Deferring begins** (`State.deferBegins`) that lie where they begin. -/
theorem deferBegins_nests {s : State} (nests : Nests program s) {requests : List BeginRequest}
    (placed : ∀ request ∈ requests, BeginPlaced program s request) : Nests program (s.deferBegins requests) := by
  rw [deferBegins_eq]
  refine nests.queue (tokens := (requests.map Token.begin).reverse) (signals := []) rfl rfl
    (by simp [allQueuedTokens]) (by simp [allSignals]) (fun flow at_ _ inside target found => ?_) (fun request new => ?_)
    (fun _ _ _ _ _ _ inside => by cases inside)
  · obtain ⟨_, _, made⟩ := List.mem_map.mp (List.mem_reverse.mp inside)
    cases made
  · rcases new with signal | token
    · cases signal
    · obtain ⟨deferred, member, made⟩ := List.mem_map.mp (List.mem_reverse.mp token)
      cases made
      exact placed request member

/-- **Queuing a signal** (`State.signal`): a begin that lies where it begins, an occurrence whose work lies in its
scope occurrence, or any other signal. -/
theorem signal_nests {s : State} (nests : Nests program s) {signal : Signal}
    (begins : ∀ request, signal = .begin request → BeginPlaced program s request)
    (occurs : ∀ element scope leave writes rule offers, signal = .occur element scope leave writes rule offers →
      PlacedAt program s .flow scope element) : Nests program (s.signal signal) := by
  rw [signal_eq]
  refine nests.queue (tokens := []) (signals := [signal]) rfl rfl (by simp [allQueuedTokens]) (by simp [allSignals])
    (fun _ _ _ inside => by cases inside) (fun request new => ?_)
    (fun element scope leave writes rule offers inside => occurs element scope leave writes rule offers (List.mem_singleton.mp inside).symm)
  rcases new with signalled | token
  · exact begins request (List.mem_singleton.mp signalled).symm
  · cases token

/-! ## Scope occurrences entered -/

/-- A standing scope occurrence's parent stands, in a rooted state: the parent link is read off the key. -/
theorem parent_mem {s : State} (rooted : Rooted s) {child : ScopeOccurrence} (member : child ∈ s.scopes)
    {parent : ScopeOccurrenceId} (linked : child.parent = some parent) : parent ∈ scopeIds s := by
  suffices up : ∀ {inner outer : ScopeOccurrenceId}, Within s inner outer → outer = State.root → inner = child.id →
      parent ∈ scopeIds s from up (rooted.2.2 child member) rfl rfl
  intro inner outer within root named
  cases within with
  | refl =>
    subst root
    have none_ : child.parent = none := (rooted.2.1 child member).mpr named.symm
    rw [linked] at none_
    cases none_
  | parent other up _ _ link upWithin =>
    have same : up = parent := by
      rw [ScopeOccurrence.parent_eq, named, ← ScopeOccurrence.parent_eq, linked] at link
      exact (Option.some.inj link).symm
    subst same
    cases upWithin with
    | refl => subst root; exact rooted.1
    | parent above _ _ aboveInside _ _ => exact List.mem_map.mpr ⟨above, aboveInside, rfl⟩

/-- **Entering a scope occurrence** `entry` under a key no history held, below a standing one in which work of its
element lies: no standing scope occurrence or queued work names the key, so only `entry` reads the new clauses. -/
theorem enter_nests {s t : State} (formed : WellFormed program s) (nests : Nests program s) {entry : ScopeOccurrence}
    (scopes : t.scopeMap = s.scopeMap.insert entry.id entry) (unissued : ¬ ScopeIssued s entry.id)
    (occurrences : t.occurrenceMap = s.occurrenceMap) (tokens : allQueuedTokens t = allQueuedTokens s)
    (signals : allSignals t = allSignals s) (parentStands : ∀ parent, entry.parent = some parent → parent ∈ scopeIds s)
    (enters : ∀ holder ∈ s.scopes, entry.parent = some holder.id → EnteredUnder program holder entry)
    (occursIssued : ∀ element scope leave writes rule offers, Signal.occur element scope leave writes rule offers ∈ allSignals s →
      ScopeIssued s scope) : Nests program t := by
  obtain ⟨key, placed⟩ := nests
  have absent : entry.id ∉ scopeIds s := fun standing => by
    obtain ⟨old, inside, named⟩ := List.mem_map.mp standing
    exact unissued (named ▸ formed.issued.scopes old inside)
  have cases_ : ∀ x ∈ t.scopes, x = entry ∨ x ∈ s.scopes := fun x inside => by
    rw [scopes_eq, scopes] at inside
    exact mem_scopeList_insert_sub inside
  have standing : ∀ {work scope id}, PlacedAt program s work scope id → scope ∈ scopeIds s → PlacedAt program t work scope id :=
    fun placed stands holder held named => by
      rcases cases_ holder held with rfl | inside
      · exact absurd (named ▸ stands) absent
      · exact placed holder inside named
  have issued : ∀ {work scope id}, PlacedAt program s work scope id → ScopeIssued s scope → PlacedAt program t work scope id :=
    fun placed issued holder held named => by
      rcases cases_ holder held with rfl | inside
      · exact absurd (named ▸ issued) unissued
      · exact placed holder inside named
  have same := occurrences_congr occurrences
  refine ⟨fun child inside holder held linked => ?_, ⟨fun holder held named => ?_, fun o inside => ?_,
    fun flow scope source inside target found => ?_, fun request queued => ?_,
    fun element scope leave writes rule offers inside => ?_⟩⟩
  · rcases cases_ child inside with rfl | childOld <;> rcases cases_ holder held with rfl | holderOld
    · exact absurd (parentStands _ linked) absent
    · exact enters holder holderOld linked
    · exact absurd (parent_mem formed.rooted childOld linked) absent
    · exact key child childOld holder holderOld linked
  · rcases cases_ holder held with rfl | inside
    · exact absurd (named ▸ formed.rooted.1) absent
    · exact placed.root holder inside named
  · rw [same] at inside
    exact standing (placed.occurrences o inside) (formed.owned.occurrenceScopes o inside)
  · rw [tokens] at inside
    exact standing (placed.flows flow scope source inside target found) (busyScope_flow flow scope source ▸ formed.owned.tokenScopes _ inside)
  · have before := (queued_congr tokens signals).mp queued
    exact ⟨issued (placed.queued request before).1 (formed.claimed.scopesIssued request before),
      fun reserved member named => (placed.queued request before).2 reserved (same ▸ member) named⟩
  · rw [signals] at inside
    exact issued (placed.occurs element scope leave writes rule offers inside) (occursIssued element scope leave writes rule offers inside)

/-- **Entering a scope occurrence of `element`** (`State.enterScope`) below a standing one in which work of the element
is placed. -/
theorem enterScope_nests {frame : Bool} {s : State} (formed : WellFormed program s) (nests : Nests program s) {element : ElementId}
    {parent : ScopeOccurrenceId} (stands : parent ∈ scopeIds s) (known : (program.element? element).isSome = true)
    {work : Continuation} (placed : ∀ holder ∈ s.scopes, holder.id = parent → PlacedIn program holder work element)
    (occursIssued : ∀ element scope leave writes rule offers, Signal.occur element scope leave writes rule offers ∈ allSignals s →
      ScopeIssued s scope) (locals : List (String × Value)) (owner : Option OccurrenceId) :
    Nests program (s.enterScope element parent locals owner frame).1 := by
  rw [enterScope_eq]
  refine enter_nests (entry :=
      { id := parent.child element (.fresh s.issuing s.issueNext), element := some element
        position := .fresh s.issuing (s.issueNext + 1), occurrence := owner, frame }) formed nests rfl
    (entered_unissued parent element formed.issuer.next) rfl rfl rfl ?_ ?_ occursIssued
  · intro up linked
    simp only [ScopeOccurrence.parent, ScopeOccurrenceId.parent?_child, Option.some.injEq] at linked
    exact linked ▸ stands
  · intro holder held linked
    simp only [ScopeOccurrence.parent, ScopeOccurrenceId.parent?_child, Option.some.injEq] at linked
    exact .intro rfl known (placed holder held linked.symm)

/-- **A Call entering its called root** (`State.enterCalled`) below its own scope occurrence, where its occurrence
places work of its element. -/
theorem enterCalled_nests {s : State} (formed : WellFormed program s) (nests : Nests program s) (called : Program)
    {call : Occurrence} (member : call ∈ s.occurrences) (known : (program.element? call.element).isSome = true)
    (occursIssued : ∀ element scope leave writes rule offers, Signal.occur element scope leave writes rule offers ∈ allSignals s →
      ScopeIssued s scope) (variables : List (String × Value)) (definition : DefinitionRef) (businessKey : Option String) :
    Nests program (s.enterCalled called call variables definition businessKey).1 := by
  rw [enterCalled_eq _ _ _ _ _]
  refine enter_nests (entry :=
      { id := call.scope.child call.element (.fresh s.issuing s.issueNext), element := some call.element
        position := .fresh s.issuing (s.issueNext + 1), occurrence := some call.id
        calledInstance := some ((s.instanceOf call.scope).calledBy (called.publicId call.element) call.activation) })
    formed nests rfl (entered_unissued call.scope call.element formed.issuer.next) rfl rfl rfl ?_ ?_ occursIssued
  · intro up linked
    simp only [ScopeOccurrence.parent, ScopeOccurrenceId.parent?_child, Option.some.injEq] at linked
    exact linked ▸ formed.owned.occurrenceScopes call member
  · intro holder held linked
    simp only [ScopeOccurrence.parent, ScopeOccurrenceId.parent?_child, Option.some.injEq] at linked
    exact .intro rfl known (nests.2.occurrences call member holder held linked.symm)

/-! ## Removal -/

/-- Leaving a scope occurrence (`State.leaveScope`) drops what lies within it. -/
theorem leaveScope_nests {s : State} (formed : WellFormed program s) {scope : ScopeOccurrenceId}
    (present : scope ∈ scopeIds s) (nests : Nests program s) : Nests program (s.leaveScope le scope) :=
  have left := leaveScope_left (le := le) formed present
  nests.shrink (.of_lists (fun entry inside => ((left.scopes entry).mp inside).1)
    (fun o inside => ((left.occurrences o).mp inside).1) (fun token inside => ((left.tokens token).mp inside).1)
    (fun _ inside => left.signals ▸ inside))

/-- **Removing an occurrence** (`State.removeOccurrence`): leaving the scope occurrences it owns, then dropping its
record. -/
theorem removeOccurrence_nests {s : State} (formed : WellFormed program s) (nests : Nests program s) (id : OccurrenceId) :
    Nests program (s.removeOccurrence le id) :=
  removeOccurrence_kept (le := le) (P := Nests program) formed
    (fun _ entry formed member _ kept => leaveScope_nests formed (List.mem_map.mpr ⟨entry, member, rfl⟩) kept)
    (fun _ _ aligned kept => by
      obtain ⟨_, _, made⟩ := aligned
      subst made
      exact kept.same rfl rfl rfl rfl)
    (fun t _ _ kept => kept.shrink (.of_lists (fun _ inside => by rw [withoutRecord_eq] at inside; exact inside)
      (fun _ inside => (withoutRecord_occurrences_sublist t id).subset inside)
      (fun _ inside => by rw [withoutRecord_eq] at inside; exact inside)
      (fun _ inside => by rw [withoutRecord_eq] at inside; exact inside)))
    nests

/-- Withdrawing an occurrence's items (`State.withdrawOccurrence`) keeps the queues. -/
theorem withdrawOccurrence_queues (s : State) (id : OccurrenceId) :
    allQueuedTokens (s.withdrawOccurrence id) = allQueuedTokens s ∧ allSignals (s.withdrawOccurrence id) = allSignals s := by
  have kept := withdrawAll_kept (s.ownedBy id) ((s.closeOwnItems id).disarm id)
  rw [withdrawOccurrence_def]
  simp only [allQueuedTokens, allSignals, kept.queuedTokens, kept.batchTokens, kept.queuedSignals, kept.batchSignals]
  rw [disarm_def, closeOwnItems_def]
  exact ⟨rfl, rfl⟩

/-- **Cancelling an occurrence** (`State.cancelOccurrence`): its items withdrawn, then its record removed and its end
journalled. -/
theorem cancelOccurrence_nests {s : State} (formed : WellFormed program s) (nests : Nests program s) (id : OccurrenceId) :
    Nests program (s.cancelOccurrence le id) := by
  cases found : s.occurrence? id with
  | none => rw [cancelOccurrence_absent found]; exact nests
  | some occurrence =>
    obtain ⟨ended, cancelled, cancels⟩ := cancelOccurrence_some (le := le) found
    rw [cancels]
    have closed := closeOwnItems_wellFormed formed id
    have withdrawn := (withdrawAll (((s.closeOwnItems id).disarm id).scopes.filter (·.occurrence == some id)) _
      (disarm_wellFormed closed id)).1
    rw [← withdrawOccurrence_eq formed.owners] at withdrawn
    obtain ⟨within, scopes, -⟩ := withdrawOccurrence_kept s id
    obtain ⟨tokens, signals⟩ := withdrawOccurrence_queues s id
    have kept : Nests program (s.withdrawOccurrence id) := nests.shrink (.of_lists (fun _ inside => scopes ▸ inside)
      within (fun _ inside => tokens ▸ inside) (fun _ inside => signals ▸ inside))
    exact (removeOccurrence_nests withdrawn kept id).same rfl rfl rfl rfl

/-- A start's fresh instance holds only its root, of no element, and nothing queued. -/
theorem initial_nests (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    Nests program (State.initial instanceId variables businessKey) := by
  have only : ∀ x ∈ (State.initial instanceId variables businessKey).scopes,
      x = { id := State.root, element := none, position := 0 } := fun x inside => by
    simpa only [initial_eq, scopes_eq, mem_scopeList_single] using inside
  refine ⟨fun child inside _ _ linked => ?_, ⟨fun holder held _ => by rw [only holder held], fun o inside => ?_,
    fun _ _ _ inside => ?_, fun request queued => ?_, fun _ _ _ _ _ _ inside => ?_⟩⟩
  · rw [only child inside] at linked
    simp only [ScopeOccurrence.parent_eq, root_eq, ScopeOccurrenceId.parent?_nil, reduceCtorEq] at linked
  · simp only [initial_eq, occurrences_eq, occurrenceList_empty, List.not_mem_nil] at inside
  · simp only [allQueuedTokens, initial_eq, Keyed.toList_empty, List.map_nil, List.append_nil, List.not_mem_nil] at inside
  · rcases queued with signal | token
    · simp only [allSignals, initial_eq, Keyed.toList_empty, List.map_nil, List.append_nil, List.not_mem_nil] at signal
    · simp only [allQueuedTokens, initial_eq, Keyed.toList_empty, List.map_nil, List.append_nil, List.not_mem_nil] at token
  · simp only [allSignals, initial_eq, Keyed.toList_empty, List.map_nil, List.append_nil, List.not_mem_nil] at inside

end Kernel.Laws.State
