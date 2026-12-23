module

public import Kernel.Laws.Step
public import Kernel.Laws.State.Fire
public import Kernel.Laws.Compensation.Runs
public import Kernel.Laws.State.RemovalCommutes
public import Kernel.Laws.MultiInstance.Reserved
public import Kernel.Laws.MultiInstance.Rules

/-! # Proofs: the frame a property carried beside `WellFormed` passes through

What the state operations the hooks apply and `Step`'s own phases must keep of a property `rel` carried beside
`Laws.State.WellFormed` (`FrameAlongside`, `Alongside`, `ClosureAlongside`, `StepAlongside`), what the features'
records supply where they make or queue a reservation (`OccursAlongside`, `ResumesPending`), and the walks every such
property shares: queuing a quiet signal, holding, opening and closing items, removing, withdrawing and cancelling an
occurrence. `Kernel.Proofs.Frame` derives `Step`'s phases from these records. A lane's instances import this module, so
they lie in no feature's rebuild cone (guard 15). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Frame

variable {le : Issue → Issue → Bool}

open Kernel
open Kernel.Laws.State (WellFormed Within scopeIds occurrenceIds)
open Kernel.Laws.IL (BoundaryOf Reservable)
open Kernel.Laws.Step (OccurPending PendingIn)
open Kernel.Laws.MultiInstance (InstanceReserved)

/-- One link up: `inner` is `outer`, or a scope occurrence of `s` whose parent lies within `outer`. -/
theorem Within.up {s : State} {inner outer : ScopeOccurrenceId} (within : Within s inner outer) :
    inner = outer ∨ ∃ child ∈ s.scopes, child.id = inner ∧ ∃ parent, child.parent = some parent ∧ Within s parent outer := by
  cases within with
  | refl => exact .inl rfl
  | parent child parent _ member link above => exact .inr ⟨child, member, rfl, parent, link, above⟩

/-- A reservation on the counter `role` that `OccursAlongside.reserve` admits: a subscription's on its element's own
(`Reservable`), a job's anchor on its element's job counter, each continuing by its flows; or
one of Multi-Instance's, continuing into a body (`Laws.MultiInstance.InstanceReserved`). -/
abbrev ReservationAdmitted (program : Program) (s : State) (element : ElementId) (scope : ScopeOccurrenceId)
    (role : ActivationRole) (continuation : Continuation) : Prop :=
  role = .element ∧ continuation = .flow ∧ Reservable program element ∨
  role = .job ∧ continuation = .flow ∨
  ∃ body, continuation = .multiInstance body ∧ InstanceReserved program s element scope body role

/-- The state an Error exit's compensation is queued in (R-22, `State.failExit`): `s` issued `trigger`'s activation, a
fresh one on its element's Error exit counter, in a state `P` holds of, so no trigger held before names it. -/
def ExitTriggered (P : State → Prop) (s : State) (trigger : OccurrenceName) : Prop :=
  trigger.role = .errorExit ∧ ∃ cleared, P cleared ∧
    cleared.activate trigger.processInstanceId trigger.element .errorExit = (s, trigger.activation)

theorem ExitTriggered.mono {P Q : State → Prop} (weaker : ∀ s, P s → Q s) {s : State} {trigger : OccurrenceName}
    (exited : ExitTriggered P s trigger) : ExitTriggered Q s trigger :=
  ⟨exited.1, exited.2.imp fun _ held => ⟨weaker _ held.1, held.2⟩⟩

/-- What the features' records supply, for a property `rel` carried beside `WellFormed` under `program`, where they
make or queue a reservation or a trigger, or read the program: a subscription reserves a `Reservable` element; a queued
`Signal.occur` or compensation resume names a boundary or one pending in a state that kept `rel`; a caught Cancel's
compensation, queued once a well-formed state's standing scope occurrence is cleared, takes the trigger of the raise it
was taken off (`Laws.State.RollsBack`), and a throw's compensation and raise name an occurrence begun from a state that
kept `WellFormed` and `rel` (`Laws.State.BegunFrom`, `Laws.State.RaisesFrom`); a Call enters its called root under
`program`, which names the root by the Call's authored identifier, for a present begun Call of the element role that
binds the process entered (`Laws.IL.BindsProcess`), that owns its frame alone (`Laws.Work.WorkOps.enterCalled`). -/
structure OccursAlongside (program : Program) (rel : State → Prop) : Prop where
  /-- A reservation on the counter `role` (`ReservationAdmitted`). -/
  reserve : ∀ s element scope role continuation released, WellFormed program s → Laws.Step.ScopeStands s scope →
    ReservationAdmitted program s element scope role continuation →
    Laws.Flow.Anchored (fun t => WellFormed program t ∧ rel t) program s element scope → rel s →
    rel (s.reserve element scope role continuation released).1
  occur : ∀ s element scope leave writes rule offers, WellFormed program s →
    (BoundaryOf program element ∨ PendingIn rel element) →
    Laws.Flow.OccurAnchored (fun t => WellFormed program t ∧ rel t) program s element scope leave → rel s →
    rel (s.signal (.occur element scope leave writes rule offers))
  compensate : ∀ s scope activity trigger leave element at_ resumed,
    (BoundaryOf program element ∨ PendingIn rel element) →
    (∃ before le, s = before.clearInside le scope ∧ WellFormed program before ∧ scope ∈ scopeIds before ∧
      Laws.State.RollsBack (fun t => WellFormed program t ∧ rel t) trigger before) →
    Laws.Flow.OccurAnchored (fun t => WellFormed program t ∧ rel t) program s element at_ resumed → rel s →
    rel (s.signal (.compensate scope activity trigger leave (some (.occur element at_ resumed))))
  throwCompensate : ∀ s occurrence scope activity trigger leave, WellFormed program s →
    Laws.State.BegunFrom (fun t => WellFormed program t ∧ rel t) s occurrence ∧
      (∃ record, Laws.IL.ThrowsAt program occurrence.element (.compensation record)) →
    trigger = { processInstanceId := s.instanceOf occurrence.scope, element := occurrence.element,
                activation := occurrence.activation, role := .element } → (∀ selected, leave = .flows selected → selected = []) →
    rel s → rel (s.signal (.compensate scope activity trigger none (some (.complete occurrence.id leave))))
  /-- An Error exit's compensation of `level` (R-22, `State.failExit`), on a trigger its owner's Error exit counter just
  issued (`ExitTriggered`), re-raising toward the decided catch. -/
  errorCompensate : ∀ s level trigger code message decided, WellFormed program s →
    ExitTriggered (fun t => WellFormed program t ∧ rel t) s trigger ∧
      program.options.errorExitCompensation = .compensatesContained → rel s →
    rel (s.signal (.compensate level none trigger none (some (.raise code message decided))))
  raise : ∀ s raised occurrence, WellFormed program s →
    Laws.State.RaisesFrom (fun t => WellFormed program t ∧ rel t) occurrence s ∧
      (raised.isCancel = true → Laws.IL.ThrowsAt program occurrence.element .cancel) → rel s →
    rel (s.signal (.raise raised { element := occurrence.element, scope := occurrence.scope,
                                   activation := occurrence.activation, thrower := some occurrence.id }))
  enterCalled : ∀ s call variables definition businessKey, WellFormed program s → call ∈ s.occurrences → call.begun = true →
    call.role = .element → Laws.IL.BindsProcess program call.element definition →
    Laws.Flow.OwnsFrame s call.id → rel s →
    rel (s.enterCalled program call variables definition businessKey).1

/-- The compensation runs `compensation` resume only reservations pending in `s` or in a state that kept `rel`: what
storing them needs (`StoresAlongside.storeRuns`). -/
def ResumesPending (rel : State → Prop) (s : State) (compensation : Compensations) : Prop :=
  ∀ run ∈ compensation.runs, ∀ element at_ leave, run.resume = some (.occur element at_ leave) →
    OccurPending s element ∨ PendingIn rel element

/-- One clause of what a property carried beside `WellFormed` may read of a state (`Unmoved`): a frame record derives
a property's field for a state operation when the clauses the property reads (`Transfers`) and those the operation
writes (`KeptBut`) are apart (`Kernel.Proofs.Frame.Derived`). -/
inductive Clause where
  | scopeMap | scopeOrdinals | occurrences | occurrenceOrdinals | itemOrdinals | table | nextOrder | activations
  | journal | transitions | issuing | started | ended | instanceId | multiInstances | compensation | begins | triggers
  | resumes | deferred | queuedSignals | queuedTokens | outboxes | pending | instances | unbegun | parked | placings
  | idle | parkedStep | reachStep | held
  deriving DecidableEq

/-- What `t` keeps of `s` under one clause: the draft's start and end facts (not its Ready list, which `State.hold`
writes), the queued begins in queue order (`Laws.Step.beginsOf`, `Laws.Step.deferredOf`), the queued triggers
(`Laws.Step.triggersOf`) and the queued compensations' resumes (`Laws.Step.resumesOf`) as equalities; no reservation
pending (`Laws.Step.OccurPending`), queued token but a deferred begin, join wait or queued signal that places work
(`Laws.Step.placing`) that `s` lacks; the issue table growing, and the busy index, the parked arrivals and the reach
index changed only as their writers report; and no held entry that `s` lacks but one whose occurrence is begun. -/
def Clause.Holds : Clause → State → State → Prop
  | .scopeMap, s, t => t.scopeMap = s.scopeMap
  | .scopeOrdinals, s, t => t.scopeOrdinals = s.scopeOrdinals
  | .occurrences, s, t => t.occurrences = s.occurrences
  | .occurrenceOrdinals, s, t => t.occurrenceOrdinals = s.occurrenceOrdinals
  | .itemOrdinals, s, t => t.itemOrdinals = s.itemOrdinals
  | .table, s, t => Laws.State.TableGrows s t
  | .nextOrder, s, t => t.nextOrder = s.nextOrder
  | .activations, s, t => t.activations = s.activations
  | .journal, s, t => t.journal = s.journal
  | .transitions, s, t => t.transitions = s.transitions
  | .issuing, s, t => t.issuing = s.issuing
  | .started, s, t => t.draft.started = s.draft.started
  | .ended, s, t => t.draft.ended = s.draft.ended
  | .instanceId, s, t => t.instanceId = s.instanceId
  | .multiInstances, s, t => t.slots.multiInstances = s.slots.multiInstances
  | .compensation, s, t => t.slots.compensation = s.slots.compensation
  | .begins, s, t => Laws.Step.beginsOf t.batchSignals = Laws.Step.beginsOf s.batchSignals
  | .triggers, s, t => Laws.Step.triggersOf (Laws.State.allSignals t) = Laws.Step.triggersOf (Laws.State.allSignals s)
  | .resumes, s, t => Laws.Step.resumesOf (Laws.State.allSignals t) = Laws.Step.resumesOf (Laws.State.allSignals s)
  | .deferred, s, t => Laws.Step.deferredOf t.batchTokens = Laws.Step.deferredOf s.batchTokens
  | .queuedSignals, s, t => t.queuedSignals = s.queuedSignals
  | .queuedTokens, s, t => t.queuedTokens = s.queuedTokens
  | .outboxes, s, t => t.outboxes = s.outboxes
  | .pending, s, t => ∀ element, Laws.Step.OccurPending t element → Laws.Step.OccurPending s element
  | .instances, s, t => t.slots.instances = s.slots.instances
  | .unbegun, s, t => ∀ token ∈ Laws.State.allQueuedTokens t,
      (∀ request, token ≠ .begin request) → token ∈ Laws.State.allQueuedTokens s
  | .parked, s, t => ∀ waiting ∈ t.slots.parked, waiting ∈ s.slots.parked
  | .placings, s, t => ∀ signal ∈ Laws.State.allSignals t, Laws.Step.placing signal = true →
      signal ∈ Laws.State.allSignals s
  | .idle, s, t => Laws.State.IdleStep s t
  | .parkedStep, s, t => Laws.State.ParkedStep s t
  | .reachStep, s, t => Laws.State.ReachStep s t
  | .held, s, t => ∀ entry ∈ t.slots.held, entry ∈ s.slots.held ∨
      ∀ occurrence ∈ s.occurrences, occurrence.id = entry.occurrence → occurrence.begun = true

/-- `t` agrees with `s` on everything a property carried beside `WellFormed` may read: every `Clause`. -/
def Unmoved (s t : State) : Prop := ∀ c : Clause, c.Holds s t

theorem Unmoved.scopeMap {s t : State} (moved : Unmoved s t) : t.scopeMap = s.scopeMap := moved .scopeMap
theorem Unmoved.scopeOrdinals {s t : State} (moved : Unmoved s t) : t.scopeOrdinals = s.scopeOrdinals := moved .scopeOrdinals
theorem Unmoved.occurrences {s t : State} (moved : Unmoved s t) : t.occurrences = s.occurrences := moved .occurrences
theorem Unmoved.occurrenceOrdinals {s t : State} (moved : Unmoved s t) : t.occurrenceOrdinals = s.occurrenceOrdinals :=
  moved .occurrenceOrdinals
theorem Unmoved.itemOrdinals {s t : State} (moved : Unmoved s t) : t.itemOrdinals = s.itemOrdinals := moved .itemOrdinals
theorem Unmoved.table {s t : State} (moved : Unmoved s t) : Laws.State.TableGrows s t := moved .table
theorem Unmoved.nextOrder {s t : State} (moved : Unmoved s t) : t.nextOrder = s.nextOrder := moved .nextOrder
theorem Unmoved.activations {s t : State} (moved : Unmoved s t) : t.activations = s.activations := moved .activations
theorem Unmoved.journal {s t : State} (moved : Unmoved s t) : t.journal = s.journal := moved .journal
theorem Unmoved.transitions {s t : State} (moved : Unmoved s t) : t.transitions = s.transitions := moved .transitions
theorem Unmoved.issuing {s t : State} (moved : Unmoved s t) : t.issuing = s.issuing := moved .issuing
theorem Unmoved.started {s t : State} (moved : Unmoved s t) : t.draft.started = s.draft.started := moved .started
theorem Unmoved.ended {s t : State} (moved : Unmoved s t) : t.draft.ended = s.draft.ended := moved .ended
theorem Unmoved.instanceId {s t : State} (moved : Unmoved s t) : t.instanceId = s.instanceId := moved .instanceId
theorem Unmoved.multiInstances {s t : State} (moved : Unmoved s t) : t.slots.multiInstances = s.slots.multiInstances :=
  moved .multiInstances
theorem Unmoved.compensation {s t : State} (moved : Unmoved s t) : t.slots.compensation = s.slots.compensation :=
  moved .compensation
theorem Unmoved.begins {s t : State} (moved : Unmoved s t) :
    Laws.Step.beginsOf t.batchSignals = Laws.Step.beginsOf s.batchSignals := moved .begins
theorem Unmoved.triggers {s t : State} (moved : Unmoved s t) :
    Laws.Step.triggersOf (Laws.State.allSignals t) = Laws.Step.triggersOf (Laws.State.allSignals s) := moved .triggers
theorem Unmoved.resumes {s t : State} (moved : Unmoved s t) :
    Laws.Step.resumesOf (Laws.State.allSignals t) = Laws.Step.resumesOf (Laws.State.allSignals s) := moved .resumes
theorem Unmoved.deferred {s t : State} (moved : Unmoved s t) :
    Laws.Step.deferredOf t.batchTokens = Laws.Step.deferredOf s.batchTokens := moved .deferred
theorem Unmoved.queuedSignals {s t : State} (moved : Unmoved s t) : t.queuedSignals = s.queuedSignals := moved .queuedSignals
theorem Unmoved.queuedTokens {s t : State} (moved : Unmoved s t) : t.queuedTokens = s.queuedTokens := moved .queuedTokens
theorem Unmoved.outboxes {s t : State} (moved : Unmoved s t) : t.outboxes = s.outboxes := moved .outboxes
theorem Unmoved.pending {s t : State} (moved : Unmoved s t) :
    ∀ element, Laws.Step.OccurPending t element → Laws.Step.OccurPending s element := moved .pending
theorem Unmoved.instances {s t : State} (moved : Unmoved s t) : t.slots.instances = s.slots.instances := moved .instances
theorem Unmoved.unbegun {s t : State} (moved : Unmoved s t) : ∀ token ∈ Laws.State.allQueuedTokens t,
    (∀ request, token ≠ .begin request) → token ∈ Laws.State.allQueuedTokens s := moved .unbegun
theorem Unmoved.parked {s t : State} (moved : Unmoved s t) : ∀ waiting ∈ t.slots.parked, waiting ∈ s.slots.parked :=
  moved .parked
theorem Unmoved.placings {s t : State} (moved : Unmoved s t) : ∀ signal ∈ Laws.State.allSignals t,
    Laws.Step.placing signal = true → signal ∈ Laws.State.allSignals s := moved .placings
theorem Unmoved.idle {s t : State} (moved : Unmoved s t) : Laws.State.IdleStep s t := moved .idle
theorem Unmoved.parkedStep {s t : State} (moved : Unmoved s t) : Laws.State.ParkedStep s t := moved .parkedStep
theorem Unmoved.reachStep {s t : State} (moved : Unmoved s t) : Laws.State.ReachStep s t := moved .reachStep

/-- `Unmoved` stating only the fields a change moves: every other field holds by definition, so a clause added to
`Clause` is one edit here. -/
theorem Unmoved.same {s t : State} (scopeMap : t.scopeMap = s.scopeMap := by exact rfl)
    (scopeOrdinals : t.scopeOrdinals = s.scopeOrdinals := by exact rfl)
    (occurrences : t.occurrences = s.occurrences := by exact rfl)
    (occurrenceOrdinals : t.occurrenceOrdinals = s.occurrenceOrdinals := by exact rfl)
    (itemOrdinals : t.itemOrdinals = s.itemOrdinals := by exact rfl)
    (table : Laws.State.TableGrows s t := by exact fun _ _ held => held)
    (nextOrder : t.nextOrder = s.nextOrder := by exact rfl)
    (activations : t.activations = s.activations := by exact rfl) (journal : t.journal = s.journal := by exact rfl)
    (transitions : t.transitions = s.transitions := by exact rfl) (issuing : t.issuing = s.issuing := by exact rfl)
    (started : t.draft.started = s.draft.started := by exact rfl) (ended : t.draft.ended = s.draft.ended := by exact rfl)
    (instanceId : t.instanceId = s.instanceId := by exact rfl)
    (multiInstances : t.slots.multiInstances = s.slots.multiInstances := by exact rfl)
    (compensation : t.slots.compensation = s.slots.compensation := by exact rfl)
    (begins : Laws.Step.beginsOf t.batchSignals = Laws.Step.beginsOf s.batchSignals := by exact rfl)
    (triggers : Laws.Step.triggersOf (Laws.State.allSignals t) = Laws.Step.triggersOf (Laws.State.allSignals s) := by exact rfl)
    (resumes : Laws.Step.resumesOf (Laws.State.allSignals t) = Laws.Step.resumesOf (Laws.State.allSignals s) := by exact rfl)
    (deferred : Laws.Step.deferredOf t.batchTokens = Laws.Step.deferredOf s.batchTokens := by exact rfl)
    (queuedSignals : t.queuedSignals = s.queuedSignals := by exact rfl)
    (queuedTokens : t.queuedTokens = s.queuedTokens := by exact rfl)
    (outboxes : t.outboxes = s.outboxes := by exact rfl)
    (pending : ∀ element, Laws.Step.OccurPending t element → Laws.Step.OccurPending s element :=
      by exact fun _ held => held) (instances : t.slots.instances = s.slots.instances := by exact rfl)
    (unbegun : ∀ token ∈ Laws.State.allQueuedTokens t, (∀ request, token ≠ .begin request) →
      token ∈ Laws.State.allQueuedTokens s := by exact fun _ held _ => held)
    (parked : ∀ waiting ∈ t.slots.parked, waiting ∈ s.slots.parked := by exact fun _ held => held)
    (placings : ∀ signal ∈ Laws.State.allSignals t, Laws.Step.placing signal = true → signal ∈ Laws.State.allSignals s :=
      by exact fun _ held _ => held) (idle : Laws.State.IdleStep s t := by exact .same rfl rfl)
    (parkedStep : Laws.State.ParkedStep s t := by exact .same rfl rfl)
    (reachStep : Laws.State.ReachStep s t := by exact .same rfl rfl rfl)
    (held : ∀ entry ∈ t.slots.held, entry ∈ s.slots.held ∨
      ∀ occurrence ∈ s.occurrences, occurrence.id = entry.occurrence → occurrence.begun = true := by exact fun _ inside => .inl inside) :
    Unmoved s t
  | .scopeMap => scopeMap | .scopeOrdinals => scopeOrdinals | .occurrences => occurrences
  | .occurrenceOrdinals => occurrenceOrdinals | .itemOrdinals => itemOrdinals | .table => table | .nextOrder => nextOrder
  | .activations => activations | .journal => journal | .transitions => transitions | .issuing => issuing
  | .started => started | .ended => ended | .instanceId => instanceId | .multiInstances => multiInstances
  | .compensation => compensation | .begins => begins | .triggers => triggers | .resumes => resumes
  | .deferred => deferred | .queuedSignals => queuedSignals | .queuedTokens => queuedTokens | .outboxes => outboxes
  | .pending => pending | .instances => instances | .unbegun => unbegun | .parked => parked | .placings => placings
  | .idle => idle | .parkedStep => parkedStep | .reachStep => reachStep | .held => held

theorem Unmoved.scopes {s t : State} (moved : Unmoved s t) : t.scopes = s.scopes := Laws.State.scopes_congr moved.scopeMap

/-- What `Unmoved` keeps of the queued begins, in both queues. -/
theorem Unmoved.allBegins {s t : State} (moved : Unmoved s t) :
    Laws.Step.beginsOf (Laws.State.allSignals t) = Laws.Step.beginsOf (Laws.State.allSignals s) := by
  rw [Laws.State.allSignals, Laws.State.allSignals, Laws.Step.beginsOf_append, Laws.Step.beginsOf_append, moved.begins,
    moved.queuedSignals]

theorem Unmoved.allDeferred {s t : State} (moved : Unmoved s t) :
    Laws.Step.deferredOf (Laws.State.allQueuedTokens t) = Laws.Step.deferredOf (Laws.State.allQueuedTokens s) := by
  rw [Laws.State.allQueuedTokens, Laws.State.allQueuedTokens, Laws.Step.deferredOf_append, Laws.Step.deferredOf_append,
    moved.deferred, moved.queuedTokens]

/-- The scope occurrence `scope` of `s` that an operation other than a Multi-Instance instance's completion leaves:
it is owned by an occurrence (`State.removeOccurrence` leaves only such, `removeOccurrence_leavesOwned`), or is a
running compensation context (`Feature.Compensation.release`). -/
def LeavesOwned (s : State) (scope : ScopeOccurrenceId) : Prop :=
  (∃ entry ∈ s.scopes, entry.id = scope ∧ ∃ owner, entry.occurrence = some owner) ∨ Laws.State.RunningContext s scope

/-- A scope occurrence `State.removeOccurrence` leaves (one owned by the removed occurrence, of the state it removes
from) is, while it stands in a state whose scope occurrences are some of those, still owned: leaving keeps each
record it does not drop. -/
theorem removeOccurrence_leavesOwned {s t : State} {id : OccurrenceId} (distinct : (s.scopes.map (·.id)).Nodup)
    (fewer : t.scopes.Sublist s.scopes) {entry : ScopeOccurrence}
    (member : entry ∈ s.scopes.filter (·.occurrence == some id)) (stands : entry.id ∈ scopeIds t) :
    LeavesOwned t entry.id := by
  obtain ⟨held, inside, same⟩ := List.mem_map.mp stands
  obtain ⟨original, owned⟩ := List.mem_filter.mp member
  obtain rfl := Laws.State.nodup_map_eq distinct (fewer.subset inside) original same
  exact .inl ⟨held, inside, rfl, id, by simpa using owned⟩

/-- A staged instance's release (R-01): the begin of a staged reservation (`Laws.State.StagedInstance`) where it stands, continuing
as it says, queued as its input's first work, so the closure holds no other start of its element. Its one producer is
an instance job's run (`Feature.Subscriptions.fireInstance`). -/
def Released (s : State) (request : BeginRequest) : Prop :=
  Laws.State.InputStart s ∧ ∃ held ∈ s.occurrences, request.reserved = some held.id ∧ Laws.State.StagedInstance held ∧
    held.role = .element ∧ request.scope = held.scope ∧ request.element = held.element ∧
    request.continuation = held.continuation ∧ ∀ item ∈ itemList s.openItems, item.id.occurrence ≠ held.id

/-- A reservation `OccursAlongside.reserve` admits continues into an issued body, if into any. -/
theorem reserve_continues {program : Program} {s : State} {element : ElementId} {scope : ScopeOccurrenceId}
    {role : ActivationRole} {continuation : Continuation}
    (on : ReservationAdmitted program s element scope role continuation) :
    ∀ body, continuation = .multiInstance body → Laws.State.OccurrenceIssued s body := by
  intro body same
  rcases on with ⟨_, flows, _⟩ | ⟨_, flows⟩ | ⟨named, into, reserved⟩
  · exact absurd (flows ▸ same) (Laws.Step.flow_ne_multiInstance body)
  · exact absurd (flows ▸ same) (Laws.Step.flow_ne_multiInstance body)
  · rw [into] at same
    cases same
    exact reserved.issued

/-- A begin queued by a feature other than Multi-Instance: it begins no instance, and the reservation it names, if any,
is begun in a scope occurrence that some occurrence owns, such as the one a Scope's entry opens (`Scopes.enter`), never
an instance's. -/
def BeginFits (s : State) (request : BeginRequest) : Prop :=
  ((∀ body, request.continuation ≠ .multiInstance body) ∧
    ∀ id, request.reserved = some id → ∃ entry ∈ s.scopes, entry.id = request.scope ∧ entry.occurrence.isSome) ∨
    Released s request

/-- The begin a staged instance's job queues once it closes its item (`Laws.Subscriptions.SubscriptionsOps.jobRelease`)
fits as a release, and the reservation it names lies in its scope occurrence. -/
theorem BeginFits.released {program : Program} {s : State} (formed : WellFormed program s) {item : OpenItem}
    (member : item ∈ itemList s.openItems) (site : item.site = .staged) {held : Occurrence}
    (present : held ∈ s.occurrences) (named : held.id = item.id.occurrence) (first : Laws.State.InputStart s) :
    BeginFits (s.closeItem item.id)
        { element := item.element, scope := item.scope, continuation := held.continuation, reserved := some held.id } ∧
      ∀ o ∈ (s.closeItem item.id).occurrences, some held.id = some o.id → o.scope = item.scope := by
  have fits := (formed.sited item member).2.2.2
  rw [site] at fits
  obtain ⟨job, kind, phase⟩ := fits
  obtain ⟨unbegun, -, stands⟩ := (formed.sited item member).2.1 job (by rw [kind, Laws.State.job_view]) held present named
  obtain ⟨(role : held.role = .element), into, -⟩ := Laws.State.stands_staged.mp (phase ▸ stands)
  obtain ⟨body, continues⟩ := Continuation.body?_isSome.mp into
  have stagedHeld : Laws.State.StagedInstance held := ⟨unbegun, role, body, continues⟩
  obtain ⟨waited, waitedIn, facts⟩ := formed.owned.itemOccurrences item member
  have atHeld : ∀ found ∈ s.occurrences, found.id = held.id → found = held := fun found inside same =>
    Laws.State.nodup_map_eq formed.distinct.occurrences inside present same
  have same := atHeld waited waitedIn (facts.1.trans named.symm)
  subst same
  have occurrences : (s.closeItem item.id).occurrences = s.occurrences := by rw [Laws.State.closeItem_eq]
  refine ⟨.inr ⟨?_, waited, occurrences ▸ present, rfl, stagedHeld, role, facts.2.2.symm, facts.2.1.symm, rfl,
    fun other inside hung => ?_⟩, fun o inside id => ?_⟩
  · unfold Laws.State.InputStart at first ⊢
    rw [Laws.State.closeItem_eq]
    exact first
  · rw [Laws.State.closeItem_eq] at inside
    obtain ⟨old, differ⟩ := (Laws.State.mem_itemList_erase formed.distinct.items).mp inside
    exact differ ((formed.stagedItems waited present stagedHeld item member named.symm).2 other old hung ▸ rfl)
  · rw [atHeld o (occurrences ▸ inside) (Option.some.inj id).symm]
    exact facts.2.2

/-- A begin that continues by its flows fits when the reservation it names, if any, is begun in an owned scope
occurrence. -/
theorem BeginFits.flows {s : State} {request : BeginRequest} (flows : request.continuation = .flow)
    (owned : ∀ id, request.reserved = some id → ∃ entry ∈ s.scopes, entry.id = request.scope ∧ entry.occurrence.isSome) :
    BeginFits s request :=
  .inl ⟨fun body same => Laws.Step.flow_ne_multiInstance body (flows ▸ same), owned⟩

/-- A fresh begin that continues by its flows fits. -/
theorem BeginFits.fresh {s : State} {request : BeginRequest} (flows : request.continuation = .flow)
    (fresh : request.reserved = none) : BeginFits s request :=
  .flows flows fun _ named => by rw [fresh] at named; cases named

/-- A compensation handler's fresh begin fits. -/
theorem BeginFits.handler {s : State} {request : BeginRequest} {run : ScopeOccurrenceId}
    (handles : request.continuation = .compensation run) (fresh : request.reserved = none) : BeginFits s request :=
  .inl ⟨fun body same => Laws.Step.compensation_ne_multiInstance run body (handles ▸ same),
    fun _ named => by rw [fresh] at named; cases named⟩

/-- Where a completion of the occurrence `id` by `leave` queued in `s` comes from: flows offered where the occurrence
lies (`Laws.Flow.LeaveOffered`), or the resume of a compensation run a state that kept `rel` held. -/
def CompletesFrom (rel : State → Prop) (program : Program) (s : State) (id : OccurrenceId) (leave : Leave) : Prop :=
  Laws.Flow.LeaveOffered (fun held => WellFormed program held ∧ rel held) program s id leave ∨
    ∃ held, WellFormed program held ∧ rel held ∧
      ∃ run ∈ held.slots.compensation.runs, run.resume = some (.complete id leave)

/-- A completion that comes from states that kept `rel` comes from states that kept anything `rel` implies. -/
theorem CompletesFrom.mono {rel weaker : State → Prop} {program : Program} {s : State} {id : OccurrenceId} {leave : Leave}
    (source : CompletesFrom rel program s id leave) (implies : ∀ s, rel s → weaker s) :
    CompletesFrom weaker program s id leave :=
  source.imp (fun offered => offered.mono fun _ held => ⟨held.1, implies _ held.2⟩)
    fun ⟨held, formed, kept, resumed⟩ => ⟨held, formed, implies held kept, resumed⟩

/-- A completion that names no flow comes from anywhere. -/
theorem CompletesFrom.unnamed {rel : State → Prop} {program : Program} {s : State} {id : OccurrenceId} {leave : Leave}
    (unnamed : ∀ selected, leave = .flows selected → selected = []) : CompletesFrom rel program s id leave :=
  .inl fun selected same _ inside => by cases unnamed selected same; cases inside

/-- Where a raise lies: at an occurrence of its element in its scope occurrence, or, for a take listener's raise
(`Laws.Listeners.ListenersOps.raiseTaken`), at the source of a flow whose token the closure took in that scope
occurrence from a queue that kept `inv`. -/
def RaisePlaced (inv : State → Prop) (program : Program) (s : State) (origin : Origin) : Prop :=
  (∃ occurrence ∈ s.occurrences, occurrence.element = origin.element ∧ occurrence.scope = origin.scope) ∨
    ∃ flow record source, program.flow? flow = some record ∧ record.source = origin.element ∧
      Laws.Step.ScopeStands s origin.scope ∧ Laws.Step.TakenFlow inv program flow origin.scope source s

theorem RaisePlaced.mono {inv weaker : State → Prop} {program : Program} {s : State} {origin : Origin}
    (placed : RaisePlaced inv program s origin) (implies : ∀ t, inv t → weaker t) : RaisePlaced weaker program s origin :=
  placed.imp_right fun ⟨flow, record, source, ⟨found, named, stands, taken⟩⟩ =>
    ⟨flow, record, source, found, named, stands, taken.mono implies⟩

/-- What the state operations the hooks apply keep of a property `rel` carried beside `WellFormed`: an update of nothing
`rel` may read (`Unmoved`), queuing a begin that `BeginFits`, issuing an identity, entering a scope occurrence (a Call's
called root, which reads the program, is `OccursAlongside`'s), reserving an occurrence a `Signal.occur` queued in a
state that kept `rel` (`Laws.Step.PendingIn`; a subscription's reservation is `OccursAlongside`'s), leaving a scope
occurrence that stands and is owned or a running compensation context (`LeavesOwned`), clearing one that stands, keeping
only occurrences that lie in no scope occurrence strictly within it, disarming a host, and a variable write or removal.
Every feature's operations record of `WellFormed` and `rel` but `Laws.MultiInstance.MultiInstanceOps` and the
compensation records follows from its record of `WellFormed` and this one, with `OccursAlongside` where it reserves,
queues a trigger or enters a called root; those two compensation records also store runs (`StoresAlongside`). The flows
an outflow queues are read off states that kept `srel` beside `WellFormed` (`Laws.Flow.FlowOps`); a property that reads
no flow token takes any. The record is stated at the one `program` a run executes, as the builders read it
(`Proofs.Cancellation.featureOps_frame`), so a property that reads the program may hold of that program only. -/
structure FrameAlongside (program : Program) (rel : State → Prop) (srel : State → Prop := rel) : Prop where
  frame : ∀ s t, Unmoved s t → rel s → rel t
  /-- Flow tokens queued in the scope occurrence of an occurrence that continues by its flows and that they continue
  from (`Laws.Flow.LeavesFrom`). -/
  emit : ∀ s occurrence flows source, WellFormed program s → (∃ entry ∈ s.scopes, entry.id = occurrence.scope) →
    occurrence.continuation = .flow →
    Laws.Flow.LeavesFrom (fun held => WellFormed program held ∧ srel held) program s occurrence (.flows flows) → rel s →
    rel (s.emit flows occurrence.scope source)
  /-- A completion by flows offered where its occurrence lies, or by a held compensation run's resume (`CompletesFrom`). -/
  complete : ∀ s id leave writes rule, CompletesFrom rel program s id leave → rel s →
    rel (s.signal (.complete id leave writes rule))
  /-- A begun occurrence parked at a join in its scope occurrence, on the flow it arrived by. -/
  park : ∀ s waiting, WellFormed program s → (∃ occurrence ∈ s.occurrences,
    occurrence.id = waiting.occurrence ∧ occurrence.begun = true ∧ occurrence.scope = waiting.occurrence.scope ∧
      occurrence.incoming = some waiting.flow) → rel s → rel (s.park waiting)
  /-- A raise other than a Cancel where `RaisePlaced` puts it, as an effect's business Error is raised from the
  occurrence its item waits for (`Laws.Work.WorkOps.raise`). -/
  raise : ∀ s raised origin, WellFormed program s → raised.isCancel = false →
    RaisePlaced (fun t => WellFormed program t ∧ rel t) program s origin → rel s →
    rel (s.signal (.raise raised origin))
  /-- A begin that fits, from where `Laws.Flow.BeginAnchored` says. -/
  signalBegin : ∀ s request, WellFormed program s → BeginFits s request →
    Laws.Flow.BeginAnchored (fun t => WellFormed program t ∧ rel t) program s request → rel s →
    rel (s.signal (.begin request))
  /-- Entering, below a scope occurrence that stands, a scope occurrence of an element anchored where it is entered
  (`Laws.Flow.Anchored`), for whom `Laws.Flow.EntrySource` says, a frame of no Scope. -/
  enterScope : ∀ {frame} s element parent locals owner, WellFormed program s → parent ∈ Laws.State.scopeIds s →
    Laws.Flow.Anchored (fun t => WellFormed program t ∧ rel t) program s element parent →
    Laws.Flow.EntrySource s element parent owner → (frame = true → (program.element? element).bind (·.scope?) = none) → rel s →
    rel (s.enterScope element parent locals owner frame).1
  /-- The reservation a `Signal.occur` taken off a queue that kept `rel` asks for (`Laws.State.Popped`). -/
  reserve : ∀ s element scope, WellFormed program s → Laws.Step.ScopeStands s scope → Laws.Step.PendingIn rel element →
    (∃ leave writes rule offers, Laws.State.Popped (fun t => WellFormed program t ∧ rel t)
      (.occur element scope leave writes rule offers) s) → rel s →
    rel (s.reserve element scope).1
  leaveScope : ∀ le s scope, WellFormed program s → scope ∈ scopeIds s → LeavesOwned s scope → rel s →
    rel (s.leaveScope le scope)
  clearInside : ∀ le s scope keep, WellFormed program s → scope ∈ scopeIds s →
    (∀ o ∈ s.occurrences, o.id ∈ keep → ¬ Laws.State.StrictlyWithin s o.scope scope) → rel s →
    rel (s.clearInside le scope keep)
  disarm : ∀ s host, WellFormed program s → rel s → rel (s.disarm host)
  setVariable : ∀ s target name value, WellFormed program s → rel s → rel (s.setVariable target name value)
  removeVariable : ∀ s target name, WellFormed program s → rel s → rel (s.removeVariable target name)

/-- `FrameAlongside` with storing compensation runs that resume only by reservations pending (`ResumesPending`) and
whose records come from the state they replace (`Laws.Compensation.StoredFrom`): what the records of
`Laws.Compensation.CompensationOps` and `Laws.Compensation.RunsOps` beside `WellFormed` follow from. A property that
reads the runs themselves proves what the compensation hooks keep of it directly (`Proofs.Step.CompensationKeeps`). -/
structure StoresAlongside (program : Program) (rel : State → Prop) : Prop extends FrameAlongside program rel where
  storeRuns : ∀ s (compensation : Compensations), WellFormed program s → ResumesPending rel s compensation →
    Laws.Compensation.StoredFrom program s (Laws.Compensation.ResumeQueued (fun t => WellFormed program t ∧ rel t) s)
      compensation → rel s → ∀ reporting, Laws.State.ResumesReported s compensation reporting →
      rel { s with slots := { s.slots with compensation }, reporting }

/-- `FrameAlongside` with the operations of the record that carries none of its premises,
`Laws.MultiInstance.MultiInstanceOps`: queuing and deferring the begins of instances, leaving an active Multi-Instance
instance's scope occurrence and replacing the Multi-Instance runs. The scope occurrences kept and an input's end facts
read no queued begin and no runs. -/
structure Alongside (program : Program) (rel : State → Prop) (srel : State → Prop := rel) : Prop
    extends FrameAlongside program rel srel where
  instanceBegin : ∀ s request, WellFormed program s →
    Laws.MultiInstance.BeginsInstance program request →
    Laws.Flow.BeginAnchored (fun t => WellFormed program t ∧ rel t) program s request → rel s →
    rel (s.signal (.begin request))
  defer : ∀ s requests, WellFormed program s →
    (∀ request ∈ requests, Laws.MultiInstance.BeginsInstance program request) →
    (∀ request ∈ requests, Laws.Flow.BeginAnchored (fun t => WellFormed program t ∧ rel t) program s request) → rel s →
    rel (s.deferBegins requests)
  /-- The Multi-Instance runs replaced by runs whose elements are anchored at their scope occurrences, with their marks
  for the commit (`FeatureSlots.touchedBodies`). -/
  leaveInstance : ∀ le s run scope, WellFormed program s → run ∈ s.slots.multiInstances →
    Iteration.active scope ∈ run.instances → scope ∈ scopeIds s → rel s → rel (s.leaveScope le scope)
  runs : ∀ s (runs : MultiInstanceMap) (marks : TreeMap OccurrenceId Unit compare), WellFormed program s →
    (∀ run ∈ multiInstanceList runs, Laws.Flow.Anchored (fun t => WellFormed program t ∧ rel t) program s run.element run.scope) →
    rel s → rel { s with slots := { s.slots with multiInstanceMap := runs, touchedBodies := marks } }

/-- A queued signal that queues no begin, makes no reservation and carries no trigger, no resume and places no work moves nothing `rel`
reads. -/
theorem FrameAlongside.signal {rel : State → Prop} {program : Program} (side : FrameAlongside program rel) {s : State} (kept : rel s)
    (signal : Signal)
    (quiet : Laws.Step.beginsOf [signal] = [] ∧ Laws.Step.occursOf [signal] = [] ∧ Laws.Step.triggersOf [signal] = [] :=
      by exact ⟨rfl, rfl, rfl⟩) (unresumed : Laws.Step.resumesOf [signal] = [] := by exact rfl)
    (unplacing : Laws.Step.placing signal = false := by exact rfl) :
    rel (s.signal signal) := by
  rw [Laws.State.signal_eq]
  have pending := fun pending => Laws.Step.occurPending_of (s := s) (t := { s with batchSignals := s.batchSignals ++ [signal] })
    (fun element inside => by rwa [Laws.State.allSignals_append, Laws.Step.occursOf_append, quiet.2.1, List.append_nil] at inside)
    (fun _ member => member) (element := pending)
  exact side.frame s _ (.same (begins := by rw [Laws.Step.beginsOf_append, quiet.1, List.append_nil])
    (triggers := by rw [Laws.State.allSignals_append, Laws.Step.triggersOf_append, quiet.2.2, List.append_nil])
    (resumes := by rw [Laws.State.allSignals_append, Laws.Step.resumesOf_append, unresumed, List.append_nil]) (pending := pending)
    (placings := fun queued member placed => by
      rcases List.mem_append.mp (Laws.State.allSignals_append _ _ ▸ member) with old | new
      · exact old
      · rw [List.mem_singleton.mp new, unplacing] at placed
        cases placed)) kept

/-- The journal facts of dropped firings move nothing a frame reads. -/
theorem FrameAlongside.recordDropped {rel srel : State → Prop} {program : Program} (side : FrameAlongside program rel srel)
    {s : State} (facts : List DroppedFact) (kept : rel s) : rel (s.recordDropped facts) := by
  rw [Laws.State.recordDropped_eq]
  exact side.frame s _ .same kept

/-- The journal facts of writes move nothing a frame reads. -/
theorem FrameAlongside.recordWrites {rel srel : State → Prop} {program : Program} (side : FrameAlongside program rel srel)
    {s : State} (facts : List WriteFact) (kept : rel s) : rel (s.recordWrites facts) := by
  rw [Laws.State.recordWrites_eq]
  exact side.frame s _ .same kept

/-- What a frame keeps, it keeps whatever order the reach reports take. -/
theorem FrameAlongside.realign {rel srel : State → Prop} {program : Program} (side : FrameAlongside program rel srel)
    {u v : State} (aligned : Laws.State.Realign u v) (kept : rel u) : rel v := by
  obtain ⟨_, perm, rfl⟩ := aligned
  exact side.frame u _ (.same (reachStep := .perm rfl rfl perm)) kept

/-- Removing an occurrence of a well-formed state keeps what the state operations keep and dropping a record that owns
no scope occurrence keeps (`Laws.State.removeOccurrence_kept`): leaving a scope occurrence it owns is leaving an owned
one (`LeavesOwned`). -/
theorem FrameAlongside.removeOccurrence (le : Issue → Issue → Bool) {rel : State → Prop} {program : Program} (side : FrameAlongside program rel)
    (without : ∀ t id, Laws.State.OccurrencesKeyed t.occurrenceMap → (∀ entry ∈ t.scopes, entry.occurrence ≠ some id) → rel t →
      rel (State.withoutRecord t id))
    {s : State} {id : OccurrenceId} (formed : WellFormed program s) (kept : rel s) :
    rel (s.removeOccurrence le id) :=
  Laws.State.removeOccurrence_kept (le := le) formed
    (fun t entry formed member owned kept => side.leaveScope le t entry.id formed (List.mem_map.mpr ⟨entry, member, rfl⟩)
      (.inl ⟨entry, member, rfl, id, owned⟩) kept)
    (fun _ _ aligned kept => side.realign aligned kept) (fun t => without t id) kept

/-- Withdrawing the items inside a scope occurrence moves nothing `rel` reads. -/
theorem FrameAlongside.withdrawInside {rel : State → Prop} {program : Program} (side : FrameAlongside program rel) {s : State}
    (kept : rel s) (scope : ScopeOccurrenceId) : rel (s.withdrawInside scope) := by
  rw [Laws.State.withdrawInside_eq]
  exact side.frame s _ (.same (idle := .unmark (marked := []) (by rw [Laws.State.busyMark_nil] <;> rfl) rfl fun _ inside => inside)
    (reachStep := .shift [] _ (by simp only [Laws.State.reachMark_nil] <;> rfl) rfl rfl)) kept

/-- A held entry of fewer was held. -/
theorem held_filter {s t : State} {keep : OccurrenceId → HeldEntry → Bool} (fewer : t.slots.heldMap = s.slots.heldMap.filter keep) :
    ∀ entry ∈ t.slots.held, entry ∈ s.slots.held := fun entry inside => by
  obtain ⟨v, found, same⟩ := Option.map_eq_some_iff.mp (Laws.State.mem_heldList.mp inside)
  rw [fewer, Std.ExtTreeMap.getElem?_filter'] at found
  exact Laws.State.mem_heldList.mpr (by rw [(Option.filter_eq_some_iff.mp found).1, Option.map_some, same])

/-- Withdrawing the held entries inside a scope occurrence moves nothing `rel` reads. -/
theorem FrameAlongside.withdrawHeld {rel : State → Prop} {program : Program} (side : FrameAlongside program rel) {s : State}
    (kept : rel s) (scope : ScopeOccurrenceId) : rel (s.withdrawHeld scope) := by
  rw [Laws.State.withdrawHeld_eq]
  exact side.frame s _ (.same (idle := .unmark (marked := []) (by rw [Laws.State.busyMark_nil] <;> rfl) rfl fun _ inside => inside)
    (reachStep := .shift [] _ (by simp only [Laws.State.reachMark_nil] <;> rfl) rfl rfl)
    (held := fun entry inside => .inl (held_filter rfl entry inside))) kept

/-- Taking a released occurrence's held entry off moves nothing `rel` reads. -/
theorem FrameAlongside.takeHeld {rel : State → Prop} {program : Program} (side : FrameAlongside program rel) {s : State}
    (kept : rel s) (id : OccurrenceId) : rel (s.takeHeld id) := by
  rw [Laws.State.takeHeld_def, Laws.State.dropHeld_eq]
  exact side.frame s _ (.same (idle := .unmark (marked := []) (by rw [Laws.State.busyMark_nil] <;> rfl) rfl fun _ inside => inside)
    (reachStep := .shift [] _ (by simp only [Laws.State.reachMark_nil] <;> rfl) rfl rfl)
    (held := fun entry inside => .inl (held_filter rfl entry inside))) kept

/-- Rewriting a held entry's start values moves nothing `rel` reads. -/
theorem FrameAlongside.holdWrites {rel : State → Prop} {program : Program} (side : FrameAlongside program rel) {s : State}
    (kept : rel s) (id : OccurrenceId) (writes : List (String × Value)) : rel (s.holdWrites id writes) := by
  have held := Laws.State.holdWrites_held s id writes
  rw [Laws.State.holdWrites_eq] at held ⊢
  exact side.frame s _ (.same (held := fun _ inside => .inl (held ▸ inside))) kept

/-- Recording an activation moves nothing `rel` reads. -/
theorem FrameAlongside.recordActivation {rel : State → Prop} {program : Program} (side : FrameAlongside program rel) {s : State}
    (kept : rel s) (occurrence : Occurrence) : rel (Step.recordActivation s occurrence) := by
  rw [Laws.Step.recordActivation_eq]
  exact side.frame s _ .same kept

/-- Withdrawing the held entries inside the scope occurrences an occurrence owns moves nothing `rel` reads. -/
theorem FrameAlongside.withdrawHeldOf {rel : State → Prop} {program : Program} (side : FrameAlongside program rel) {s : State}
    (kept : rel s) (id : OccurrenceId) : rel (s.withdrawHeldOf id) :=
  Laws.State.withdrawHeldOf_induction rel (fun _ scope kept => side.withdrawHeld kept scope) s id kept

/-- Withdrawing the items inside scope occurrences, one after another, moves nothing `rel` reads. -/
theorem FrameAlongside.withdrawAll {rel : State → Prop} {program : Program} (side : FrameAlongside program rel) :
    ∀ (scopes : List ScopeOccurrence) (t : State), rel t → rel (scopes.foldl (fun t entry => t.withdrawInside entry.id) t)
  | [], _, kept => kept
  | entry :: rest, _, kept => side.withdrawAll rest _ (side.withdrawInside kept entry.id)

/-- Withdrawing an occurrence's items closes its own, disarms it and withdraws the items inside the scope occurrences
it owns, which only the disarming may move anything `rel` reads of. -/
theorem FrameAlongside.withdrawOccurrence {rel : State → Prop} {program : Program} (side : FrameAlongside program rel) {s : State}
    (formed : WellFormed program s) (kept : rel s) (id : OccurrenceId) : rel (s.withdrawOccurrence id) := by
  rw [Laws.State.withdrawOccurrence_eq formed.owners]
  refine side.withdrawAll _ _ (side.disarm _ id (Laws.State.closeOwnItems_wellFormed formed id) ?_)
  rw [Laws.State.closeOwnItems_def]
  exact side.frame s _ (.same (idle := .unmark (marked := []) (by rw [Laws.State.busyMark_nil] <;> rfl) rfl fun _ inside => inside)
    (reachStep := .shift [] _ (by simp only [Laws.State.reachMark_nil] <;> rfl) rfl rfl)) kept

/-- Cancelling an occurrence of a well-formed state withdraws its items (`FrameAlongside.withdrawOccurrence`), removes
it (`FrameAlongside.removeOccurrence`, given what dropping a record that owns no scope occurrence keeps) and journals
its end and cancellation, which `ends` keeps. -/
theorem FrameAlongside.cancelOccurrence (le : Issue → Issue → Bool) {rel : State → Prop} {program : Program} (side : FrameAlongside program rel)
    (without : ∀ t id, Laws.State.OccurrencesKeyed t.occurrenceMap → (∀ entry ∈ t.scopes, entry.occurrence ≠ some id) → rel t →
      rel (State.withoutRecord t id))
    (ends : ∀ t ended cancelled, rel t → rel { t with draft := { t.draft with ended, cancelled } })
    {s : State} {id : OccurrenceId} (formed : WellFormed program s) (kept : rel s) :
    rel (s.cancelOccurrence le id) := by
  cases found : s.occurrence? id with
  | none =>
    rw [Laws.State.cancelOccurrence_absent found]
    exact kept
  | some occurrence =>
    obtain ⟨ended, cancelled, cancels⟩ := Laws.State.cancelOccurrence_some found
    have withdrawn := (Laws.State.withdrawAll
      (((s.closeOwnItems id).disarm id).scopes.filter (·.occurrence == some id)) _
      (Laws.State.disarm_wellFormed (Laws.State.closeOwnItems_wellFormed formed id) id)).1
    rw [← Laws.State.withdrawOccurrence_eq formed.owners] at withdrawn
    rw [cancels]
    exact ends _ ended cancelled (side.removeOccurrence le without withdrawn (side.withdrawOccurrence formed kept id))

/-- What the phases a micro-step's body runs keep of a property `rel` carried beside `WellFormed`, besides the hooks'
state operations (`FrameAlongside`): beginning an admitted request in a scope occurrence that stands and cancelling an
occurrence; the others reserve, clear the root or move nothing `rel` may read. -/
structure BodyAlongside (program : Program) (rel : State → Prop) : Prop extends FrameAlongside program rel where
  /-- Signals leave the running batch. -/
  dequeue : ∀ s signals, WellFormed program s → signals.Sublist s.batchSignals → rel s → rel { s with batchSignals := signals }
  /-- The closure's next signal leaves the queue. -/
  unqueue : ∀ s unit, WellFormed program s → rel s → rel { s with queuedSignals := s.queuedSignals.erase unit }
  /-- The closure's next token leaves the queue. -/
  untoken : ∀ s unit, s.issuing = unit → WellFormed program s → rel s → rel (s.takeToken unit)
  /-- A begin of the request's role, fresh or taken off a queue that kept `rel` (`Laws.Step.BeginOrigin`). -/
  begin : ∀ s request role sourceType, WellFormed program s → Laws.Step.ScopeStands s request.scope →
    Laws.Step.Admitted s request → role = Step.roleOf program request →
    Laws.Step.BeginOrigin .free (fun program s => WellFormed program s ∧ rel s) program s request → rel s →
    rel (s.beginOccurrence request role sourceType).1
  cancel : ∀ le s id, WellFormed program s → rel s → rel (s.cancelOccurrence le id)

/-- `BodyAlongside` and what `Step.conclude` does once the body has run: journalling the draft and moving the batches
under the unit key. -/
structure ClosureAlongside (program : Program) (rel : State → Prop) : Prop extends BodyAlongside program rel where
  journal : ∀ s unit (transition : Transition), WellFormed program s → rel s → s.transitions[unit]? = none →
    transition.started = s.draft.started → transition.ended = s.draft.ended →
    rel { s with transitions := s.transitions.insert unit transition, offerRounds := s.offerCounted unit, draft := {}, writes := [] }
  /-- A micro-step's batches move under its unit key. -/
  queueBatch : ∀ s unit grouped, Laws.Step.GroupsRoots s grouped → WellFormed program s → rel s →
    rel (s.queueBatch unit grouped)
  /-- `Step.settle` empties a micro-step's reach reports, which a property read beside a closure does not read; the
  frame (`FrameAlongside.frame`) cannot carry it, since `Laws.State.ReachStep` lets the reports only grow. -/
  unreport : ∀ s, rel s → rel { s with reporting := [] } := by exact fun _ held => held

/-- What `Step`'s own phases keep of `rel` (`ClosureAlongside`) and ordering the journal once the closure settles,
which compacts the closure's issues onto the counters of the state it started from (`Laws.Step.Phases.runOrder`). -/
structure StepAlongside (program : Program) (rel : State → Prop) : Prop extends ClosureAlongside program rel where
  runOrder : ∀ start s log, WellFormed program s → rel s → Laws.State.CountersFrom start s →
    s.batchSignals = [] ∧ s.batchTokens = [] ∧ s.batchIntents = [] →
    (keys : ∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope) → ∀ after,
    Step.orderJournal program.options.branchSchedule start (.ok (s, log)) = .ok after → rel after

section Items

variable {rel : State → Prop}

/-- Holding a begun occurrence moves nothing `rel` reads. -/
theorem FrameAlongside.hold {program : Program} (side : FrameAlongside program rel) {s : State} (formed : WellFormed program s)
    (kept : rel s) {held : Occurrence} (member : held ∈ s.occurrences) (begun : held.begun = true) : rel (s.hold held) := by
  rw [Laws.Hooks.hold_eq, Laws.State.putHeld_eq]
  refine side.frame s _ (.same (idle := .unmark rfl rfl fun _ inside => inside) (reachStep := .shift _ _ rfl rfl rfl)
    (held := fun entry inside => ?_)) kept
  have found := Laws.State.mem_heldList.mp inside
  rw [Std.ExtTreeMap.getElem?_insert] at found
  split at found
  · rename_i same
    have named := Std.LawfulEqCmp.eq_of_compare same
    exact .inr fun occurrence present at_ => by
      rw [Laws.State.nodup_map_eq formed.distinct.occurrences present member (at_.trans named.symm)]; exact begun
  · exact .inl (Laws.State.mem_heldList.mpr found)

/-- Taking a fresh order position grows the issue table alone (`Laws.State.issuePosition_eq`). -/
theorem FrameAlongside.issuePosition {program : Program} (side : FrameAlongside program rel) {s : State} (kept : rel s)
    (fresh : Laws.State.IssuerFresh s) : rel s.issuePosition.1 := by
  refine side.frame s _ ?_ kept
  rw [Laws.State.issuePosition_eq]
  exact .same (table := Laws.State.TableGrows.insert fresh.next rfl)

/-- Numbering an activation grows the issue table alone (`Laws.State.activate_eq`). -/
theorem FrameAlongside.activate {program : Program} (side : FrameAlongside program rel) {s : State} (kept : rel s)
    (fresh : Laws.State.IssuerFresh s) (processInstance : InstanceName) (element : ElementId) (role : ActivationRole) :
    rel (s.activate processInstance element role).1 := by
  refine side.frame s _ ?_ kept
  rw [Laws.State.activate_eq, Laws.State.issue_eq]
  exact .same (table := Laws.State.TableGrows.insert fresh.next rfl)

/-- An open item is an issue and an added item. -/
theorem FrameAlongside.openItem {program : Program} (side : FrameAlongside program rel) {s : State} (kept : rel s)
    (fresh : Laws.State.IssuerFresh s) (kind : OpenKind) (occurrence : Occurrence) : rel (s.openItem kind occurrence) := by
  refine side.frame s _ ?_ kept
  rw [Laws.State.openItem_eq, Laws.State.putItem_eq]
  exact .same (table := Laws.State.TableGrows.insert_insert fresh rfl) (idle := .unmark rfl rfl fun _ inside => inside)
    (reachStep := .shift _ _ rfl rfl (by simp only [Laws.State.reachReported_def]))

/-- A subscription is a reservation of a reservable element, an issue and an added item. -/
theorem FrameAlongside.openSubscription {program : Program} (side : FrameAlongside program rel)
    (occurs : OccursAlongside program rel) {s : State} (formed : WellFormed program s) (kept : rel s)
    (kind : OpenKind) (element : ElementId) (scope : ScopeOccurrenceId) (site : ItemSite) (subscribed : site.role = .element)
    (stands : Laws.Step.ScopeStands s scope) (reservable : Laws.IL.Reservable program element)
    (anchored : Laws.Flow.Anchored (fun t => WellFormed program t ∧ rel t) program s element scope) :
    rel (s.openSubscription kind element scope site).1 := by
  refine side.frame (s.reserve element scope).1 _ ?_
    (occurs.reserve s element scope .element .flow none formed stands (.inl ⟨rfl, rfl, reservable⟩) anchored kept)
  rw [Laws.State.openSubscription_eq, subscribed, Laws.State.putItem_eq]
  have fresh := Laws.State.reserve_reserves s element scope |>.issuer formed.issuer
  exact .same (table := Laws.State.TableGrows.insert_insert fresh rfl) (idle := .unmark rfl rfl fun _ inside => inside)
    (reachStep := .shift _ _ rfl rfl (by simp only [Laws.State.reachReported_def]))

/-- A job is a reservation on its element's job counter, an issue and an added item. -/
theorem FrameAlongside.openJob {program : Program} {srel : State → Prop} (side : FrameAlongside program rel srel)
    (occurs : OccursAlongside program rel) {s : State} (formed : WellFormed program s) (kept : rel s)
    (kind : OpenKind) (element : ElementId) (scope : ScopeOccurrenceId) (site : ItemSite) (numbered : site.role = .job)
    (stands : Laws.Step.ScopeStands s scope)
    (anchored : Laws.Flow.Anchored (fun t => WellFormed program t ∧ rel t) program s element scope)
    (released : Option FlowSource := none) :
    rel (s.openSubscription kind element scope site released).1 := by
  refine side.frame (s.reserve element scope .job .flow released).1 _ ?_
    (occurs.reserve s element scope .job .flow released formed stands (.inr (.inl ⟨rfl, rfl⟩)) anchored kept)
  rw [Laws.State.openSubscription_eq s kind element scope site released, numbered, Laws.State.putItem_eq]
  have fresh := Laws.State.reserve_reserves s element scope .job .flow released |>.issuer formed.issuer
  exact .same (table := Laws.State.TableGrows.insert_insert fresh rfl) (idle := .unmark rfl rfl fun _ inside => inside)
    (reachStep := .shift _ _ rfl rfl (by simp only [Laws.State.reachReported_def]))

/-- A Timer reserves its subscription's element, or, a timeout listener's, its User Task's job counter. -/
theorem FrameAlongside.openTimer {program : Program} (side : FrameAlongside program rel)
    (occurs : OccursAlongside program rel) {s : State} (formed : WellFormed program s) (kept : rel s)
    (kind : OpenKind) (element : ElementId) (scope : ScopeOccurrenceId) (site : ItemSite)
    (place : Laws.State.TimerStands program site element)
    (stands : Laws.Step.ScopeStands s scope)
    (anchored : Laws.Flow.Anchored (fun t => WellFormed program t ∧ rel t) program s element scope) :
    rel (s.openSubscription kind element scope site).1 := by
  rcases place with ⟨role, reservable⟩ | ⟨task, listener, rfl⟩
  · exact side.openSubscription occurs formed kept kind element scope site role stands reservable anchored
  · exact side.openJob occurs formed kept kind element scope _ (Laws.State.role_timeout ..) stands anchored

/-- What a relation beside `WellFormed` needs to be kept by the reservations Multi-Instance makes
(`Laws.MultiInstance.InstanceReserved`), whatever their counter; past one, each opener is the frame's, so an opener owes
the relation nothing of its own. -/
def InstancesAlongside (program : Program) (rel : State → Prop) : Prop :=
  ∀ s element scope body role, WellFormed program s → InstanceReserved program s element scope body role →
    Laws.Step.ScopeStands s scope →
    Laws.Flow.Anchored (fun t => WellFormed program t ∧ rel t) program s element scope → rel s →
    rel (s.reserve element scope role (.multiInstance body)).1

theorem OccursAlongside.instances {program : Program} (occurs : OccursAlongside program rel) :
    InstancesAlongside program rel := fun s element scope body role formed reserved stands =>
  occurs.reserve s element scope role (.multiInstance body) none formed stands (.inr (.inr ⟨body, rfl, reserved⟩))

/-- A staged instance (R-01) is a reservation of its looping element, continuing into its body, an issue and an
added item: past the reservation, the frame. -/
theorem FrameAlongside.openInstanceJob {program : Program} {srel : State → Prop} (side : FrameAlongside program rel srel)
    {s : State} (formed : WellFormed program s) (dueMs : Nat) (priority : Option Int) (element : ElementId) (scope : ScopeOccurrenceId)
    (body : OccurrenceId) (reserved : rel (s.reserve element scope .element (.multiInstance body)).1) :
    rel (s.openInstanceJob dueMs priority element scope body).1 := by
  refine side.frame (s.reserve element scope .element (.multiInstance body)).1 _ ?_ reserved
  rw [Laws.State.openInstanceJob_eq, Laws.State.putItem_eq]
  have fresh := Laws.State.reserve_reserves s element scope .element (.multiInstance body) |>.issuer formed.issuer
  exact .same (table := Laws.State.TableGrows.insert_insert fresh rfl) (idle := .unmark rfl rfl fun _ inside => inside)
    (reachStep := .shift _ _ rfl rfl (by simp only [Laws.State.reachReported_def]))

/-- An instance's `asyncAfter` job (R-04) is a reservation on its element's job counter, continuing into its body, an
issue and an added item: past the reservation, the frame. -/
theorem FrameAlongside.openInstanceAfterJob {program : Program} {srel : State → Prop}
    (side : FrameAlongside program rel srel) {s : State} (formed : WellFormed program s) (dueMs : Nat) (priority : Option Int)
    (element : ElementId) (scope : ScopeOccurrenceId) (body : OccurrenceId)
    (reserved : rel (s.reserve element scope .job (.multiInstance body)).1) :
    rel (s.openInstanceAfterJob dueMs priority element scope body).1 := by
  refine side.frame (s.reserve element scope .job (.multiInstance body)).1 _ ?_ reserved
  rw [Laws.State.openInstanceAfterJob_eq, Laws.State.putItem_eq]
  have fresh := Laws.State.reserve_reserves s element scope .job (.multiInstance body) |>.issuer formed.issuer
  exact .same (table := Laws.State.TableGrows.insert_insert fresh rfl) (idle := .unmark rfl rfl fun _ inside => inside)
    (reachStep := .shift _ _ rfl rfl (by simp only [Laws.State.reachReported_def]))

/-- Closing an item moves nothing `rel` reads. -/
theorem FrameAlongside.closeItem {program : Program} (side : FrameAlongside program rel) {s : State} (kept : rel s)
    (id : ItemKey) :
    rel (s.closeItem id) := by
  rw [Laws.State.closeItem_eq]
  exact side.frame s _ (.same (idle := .unmark (marked := []) (by rw [Laws.State.busyMark_nil] <;> rfl) rfl fun _ inside => inside)
    (reachStep := .shift [] _ (by simp only [Laws.State.reachMark_nil] <;> rfl) rfl rfl)) kept

end Items

end Kernel.Proofs.Frame
