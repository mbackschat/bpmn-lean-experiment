module

public import Kernel.Laws.Step
public import Kernel.Laws.State.Fire
public import Kernel.Laws.Compensation.Runs
public import Kernel.Laws.State.RemovalCommutes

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

/-- One link up: `inner` is `outer`, or a scope occurrence of `s` whose parent lies within `outer`. -/
theorem Within.up {s : State} {inner outer : ScopeOccurrenceId} (within : Within s inner outer) :
    inner = outer ∨ ∃ child ∈ s.scopes, child.id = inner ∧ ∃ parent, child.parent = some parent ∧ Within s parent outer := by
  cases within with
  | refl => exact .inl rfl
  | parent child parent _ member link above => exact .inr ⟨child, member, rfl, parent, link, above⟩

/-- What the features' records supply, for a property `rel` carried beside `WellFormed` under `program`, where they
make or queue a reservation or a trigger, or read the program: a subscription reserves a `Reservable` element; a queued
`Signal.occur` or compensation resume names a boundary or one pending in a state that kept `rel`; a caught Cancel's
compensation, queued once a well-formed state's standing scope occurrence is cleared, takes the trigger of the raise it
was taken off (`Laws.State.RollsBack`), and a throw's compensation and raise name an occurrence begun from a state that
kept `WellFormed` and `rel` (`Laws.State.BegunFrom`, `Laws.State.RaisesFrom`); a Call enters its called root under
`program`, which names the root by the Call's authored identifier, for a present begun Call of the element role, of an
Activity the program declares, that owns no called root yet (`Laws.Work.WorkOps.enterCalled`). -/
structure OccursAlongside (program : Program) (rel : State → Prop) : Prop where
  reserve : ∀ s element scope, WellFormed program s → Laws.Step.ScopeStands s scope → Reservable program element →
    Laws.Flow.Anchored (fun t => WellFormed program t ∧ rel t) program s element scope → rel s →
    rel (s.reserve element scope).1
  occur : ∀ s element scope leave writes rule, WellFormed program s →
    (BoundaryOf program element ∨ PendingIn rel element) →
    Laws.Flow.OccurAnchored (fun t => WellFormed program t ∧ rel t) program s element scope leave → rel s →
    rel (s.signal (.occur element scope leave writes rule))
  compensate : ∀ s scope activity trigger leave element at_ resumed,
    (BoundaryOf program element ∨ PendingIn rel element) →
    (∃ before le, s = before.clearInside le scope ∧ WellFormed program before ∧ scope ∈ scopeIds before ∧
      Laws.State.RollsBack (fun t => WellFormed program t ∧ rel t) trigger before) →
    Laws.Flow.OccurAnchored (fun t => WellFormed program t ∧ rel t) program s element at_ resumed → rel s →
    rel (s.signal (.compensate scope activity trigger leave (some (.occur element at_ resumed))))
  throwCompensate : ∀ s occurrence scope activity trigger leave, WellFormed program s →
    Laws.State.BegunFrom (fun t => WellFormed program t ∧ rel t) s occurrence →
    trigger = { processInstanceId := s.instanceOf occurrence.scope, element := occurrence.element,
                activation := occurrence.activation } → (∀ selected, leave = .flows selected → selected = []) →
    rel s → rel (s.signal (.compensate scope activity trigger none (some (.complete occurrence.id leave))))
  raise : ∀ s raised occurrence, WellFormed program s →
    Laws.State.RaisesFrom (fun t => WellFormed program t ∧ rel t) occurrence s → rel s →
    rel (s.signal (.raise raised { element := occurrence.element, scope := occurrence.scope,
                                   activation := occurrence.activation, thrower := occurrence.id }))
  enterCalled : ∀ s call variables definition businessKey, WellFormed program s → call ∈ s.occurrences → call.begun = true →
    call.role = .element → ((program.element? call.element).bind (·.activity?)).isSome →
    (∀ root ∈ s.scopes, root.calledInstance.isSome → root.occurrence ≠ some call.id) → rel s →
    rel (s.enterCalled program call variables definition businessKey).1

/-- The compensation runs `compensation` resume only reservations pending in `s` or in a state that kept `rel`: what
storing them needs (`StoresAlongside.storeRuns`). -/
def ResumesPending (rel : State → Prop) (s : State) (compensation : Compensations) : Prop :=
  ∀ run ∈ compensation.runs, ∀ element at_ leave, run.resume = some (.occur element at_ leave) →
    OccurPending s element ∨ PendingIn rel element

/-- `t` agrees with `s` on everything a property carried beside `WellFormed` may read: the scope occurrences and their
counters, the occurrences, the issue and activation counters, the journal, the draft's start and end facts (not its
Ready list, which `State.hold` writes), the instance identity, the Multi-Instance runs,
the compensation slot, the instance entries, the queued begins in queue order (`Laws.Step.beginsOf`,
`Laws.Step.deferredOf`), the queued triggers (`Laws.Step.triggersOf`) and the queued compensations' resumes
(`Laws.Step.resumesOf`), and `t` has no reservation pending (`Laws.Step.OccurPending`), flow token
(`Laws.Step.flowsOf`), join wait or queued signal that places work (`Laws.Step.placing`) that `s` lacks. -/
structure Unmoved (s t : State) : Prop where
  scopeMap : t.scopeMap = s.scopeMap
  scopeOrdinals : t.scopeOrdinals = s.scopeOrdinals
  occurrences : t.occurrences = s.occurrences
  occurrenceOrdinals : t.occurrenceOrdinals = s.occurrenceOrdinals
  itemOrdinals : t.itemOrdinals = s.itemOrdinals
  table : Laws.State.TableGrows s t
  nextCompletion : t.nextCompletion = s.nextCompletion
  nextOrder : t.nextOrder = s.nextOrder
  activations : t.activations = s.activations
  journal : t.journal = s.journal
  transitions : t.transitions = s.transitions
  issuing : t.issuing = s.issuing
  started : t.draft.started = s.draft.started
  ended : t.draft.ended = s.draft.ended
  instanceId : t.instanceId = s.instanceId
  multiInstances : t.slots.multiInstances = s.slots.multiInstances
  compensation : t.slots.compensation = s.slots.compensation
  begins : Laws.Step.beginsOf t.batchSignals = Laws.Step.beginsOf s.batchSignals
  triggers : Laws.Step.triggersOf (Laws.State.allSignals t) = Laws.Step.triggersOf (Laws.State.allSignals s)
  resumes : Laws.Step.resumesOf (Laws.State.allSignals t) = Laws.Step.resumesOf (Laws.State.allSignals s)
  deferred : Laws.Step.deferredOf t.batchTokens = Laws.Step.deferredOf s.batchTokens
  queuedSignals : t.queuedSignals = s.queuedSignals
  queuedTokens : t.queuedTokens = s.queuedTokens
  outboxes : t.outboxes = s.outboxes
  pending : ∀ element, Laws.Step.OccurPending t element → Laws.Step.OccurPending s element
  instances : t.slots.instances = s.slots.instances
  flows : ∀ token ∈ Laws.Step.flowsOf (Laws.State.allQueuedTokens t), token ∈ Laws.Step.flowsOf (Laws.State.allQueuedTokens s)
  parked : ∀ waiting ∈ t.slots.parked, waiting ∈ s.slots.parked
  placings : ∀ signal ∈ Laws.State.allSignals t, Laws.Step.placing signal = true → signal ∈ Laws.State.allSignals s
  idle : Laws.State.IdleStep s t
  parkedStep : Laws.State.ParkedStep s t
  reachStep : Laws.State.ReachStep s t

/-- `Unmoved` stating only the fields a change moves: every other field holds by definition, so a field added to
`Unmoved` is one edit here. -/
theorem Unmoved.same {s t : State} (scopeMap : t.scopeMap = s.scopeMap := by exact rfl)
    (scopeOrdinals : t.scopeOrdinals = s.scopeOrdinals := by exact rfl)
    (occurrences : t.occurrences = s.occurrences := by exact rfl)
    (occurrenceOrdinals : t.occurrenceOrdinals = s.occurrenceOrdinals := by exact rfl)
    (itemOrdinals : t.itemOrdinals = s.itemOrdinals := by exact rfl)
    (table : Laws.State.TableGrows s t := by exact fun _ _ held => held)
    (nextCompletion : t.nextCompletion = s.nextCompletion := by exact rfl)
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
    (flows : ∀ token ∈ Laws.Step.flowsOf (Laws.State.allQueuedTokens t), token ∈ Laws.Step.flowsOf (Laws.State.allQueuedTokens s) := by exact fun _ held => held)
    (parked : ∀ waiting ∈ t.slots.parked, waiting ∈ s.slots.parked := by exact fun _ held => held)
    (placings : ∀ signal ∈ Laws.State.allSignals t, Laws.Step.placing signal = true → signal ∈ Laws.State.allSignals s :=
      by exact fun _ held _ => held) (idle : Laws.State.IdleStep s t := by exact .same rfl rfl)
    (parkedStep : Laws.State.ParkedStep s t := by exact .same rfl rfl)
    (reachStep : Laws.State.ReachStep s t := by exact .same rfl rfl rfl) : Unmoved s t :=
  ⟨scopeMap, scopeOrdinals, occurrences, occurrenceOrdinals, itemOrdinals, table, nextCompletion, nextOrder, activations, journal, transitions, issuing, started, ended, instanceId, multiInstances, compensation, begins,
    triggers, resumes, deferred, queuedSignals, queuedTokens, outboxes, pending, instances, flows, parked, placings, idle, parkedStep,
    reachStep⟩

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

/-- `scope` is the context of a handler or group a compensation run of `s` holds running. -/
def RunningContext (s : State) (scope : ScopeOccurrenceId) : Prop :=
  ∃ run ∈ s.slots.compensation.runs, scope ∈ run.running.map (·.1)

/-- `scope` is the scope occurrence of an active instance of a Multi-Instance run of `s`. -/
def ActiveInstance (s : State) (scope : ScopeOccurrenceId) : Prop :=
  ∃ run ∈ s.slots.multiInstances, Iteration.active scope ∈ run.instances

/-- The scope occurrence `scope` of `s` that an operation other than a Multi-Instance instance's completion leaves:
it is owned by an occurrence (`State.removeOccurrence` leaves only such, `removeOccurrence_leavesOwned`), or is a
running compensation context (`Feature.Compensation.release`). -/
def LeavesOwned (s : State) (scope : ScopeOccurrenceId) : Prop :=
  (∃ entry ∈ s.scopes, entry.id = scope ∧ ∃ owner, entry.occurrence = some owner) ∨ RunningContext s scope

/-- Each context the runs of `compensation`, stored in place of `s`'s, hold running was a running context of `s` or
is no active Multi-Instance instance scope occurrence of `s`. -/
def StoresHeldOrFresh (s : State) (compensation : Compensations) : Prop :=
  ∀ run ∈ compensation.runs, ∀ context ∈ run.running.map (·.1),
    RunningContext s context ∨ ¬ ActiveInstance s context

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

/-- A begin queued by a feature other than Multi-Instance: it begins no instance, and the reservation it names, if any,
is begun in a scope occurrence that some occurrence owns, such as the one a Scope's entry opens (`Scopes.enter`), never
an instance's. -/
def BeginFits (s : State) (request : BeginRequest) : Prop :=
  (∀ body, request.continuation ≠ .multiInstance body) ∧
    ∀ id, request.reserved = some id → ∃ entry ∈ s.scopes, entry.id = request.scope ∧ entry.occurrence.isSome

/-- A begin that continues by its flows fits when the reservation it names, if any, is begun in an owned scope
occurrence. -/
theorem BeginFits.flows {s : State} {request : BeginRequest} (flows : request.continuation = .flow)
    (owned : ∀ id, request.reserved = some id → ∃ entry ∈ s.scopes, entry.id = request.scope ∧ entry.occurrence.isSome) :
    BeginFits s request :=
  ⟨fun body same => Laws.Step.flow_ne_multiInstance body (flows ▸ same), owned⟩

/-- A fresh begin that continues by its flows fits. -/
theorem BeginFits.fresh {s : State} {request : BeginRequest} (flows : request.continuation = .flow)
    (fresh : request.reserved = none) : BeginFits s request :=
  .flows flows fun _ named => by rw [fresh] at named; cases named

/-- A compensation handler's fresh begin fits. -/
theorem BeginFits.handler {s : State} {request : BeginRequest} {run : ScopeOccurrenceId}
    (handles : request.continuation = .compensation run) (fresh : request.reserved = none) : BeginFits s request :=
  ⟨fun body same => Laws.Step.compensation_ne_multiInstance run body (handles ▸ same),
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
  /-- Flow tokens queued in the scope occurrence of an occurrence they continue from (`Laws.Flow.LeavesFrom`). -/
  emit : ∀ s occurrence flows, WellFormed program s → (∃ entry ∈ s.scopes, entry.id = occurrence.scope) →
    Laws.Flow.LeavesFrom (fun held => WellFormed program held ∧ srel held) program s occurrence (.flows flows) → rel s →
    rel (s.emit flows occurrence.scope)
  /-- A completion by flows offered where its occurrence lies, or by a held compensation run's resume (`CompletesFrom`). -/
  complete : ∀ s id leave writes rule, CompletesFrom rel program s id leave → rel s →
    rel (s.signal (.complete id leave writes rule))
  /-- A begun occurrence parked at a join in its scope occurrence, on the flow it arrived by. -/
  park : ∀ s waiting, WellFormed program s → (∃ occurrence ∈ s.occurrences,
    occurrence.id = waiting.occurrence ∧ occurrence.begun = true ∧ occurrence.scope = waiting.occurrence.scope ∧
      occurrence.incoming = some waiting.flow) → rel s → rel (s.park waiting)
  /-- The arming of an occurrence's boundaries, of its element in its scope occurrence. -/
  arm : ∀ s host element scope, WellFormed program s → (∃ occurrence ∈ s.occurrences,
    occurrence.id = host ∧ occurrence.element = element ∧ occurrence.scope = scope) → rel s →
    rel (s.signal (.arm host element scope))
  /-- The arming of the arms of the Event-Based Gateway an occurrence arrived at (`Laws.Flow.GatewayOf`), in its scope
  occurrence. -/
  armGateway : ∀ s occurrence header payload, WellFormed program s → occurrence ∈ s.occurrences →
    Laws.Flow.GatewayOf program s occurrence header payload → rel s →
    rel (s.signal (.armGateway occurrence.id header.id occurrence.scope))
  /-- A raise other than a Cancel at the element and scope occurrence of an occurrence there, as an effect's business
  Error is raised from the occurrence its item waits for (`Laws.Work.WorkOps.raise`). -/
  raise : ∀ s raised origin, WellFormed program s → raised.isCancel = false →
    (∃ occurrence ∈ s.occurrences, occurrence.element = origin.element ∧ occurrence.scope = origin.scope) → rel s →
    rel (s.signal (.raise raised origin))
  /-- A begin that fits, from where `Laws.Flow.BeginAnchored` says. -/
  signalBegin : ∀ s request, WellFormed program s → BeginFits s request →
    Laws.Flow.BeginAnchored (fun t => WellFormed program t ∧ rel t) program s request → rel s →
    rel (s.signal (.begin request))
  takeCompletion : ∀ s, rel s → rel s.takeCompletion.1
  /-- Entering, below a scope occurrence that stands, a scope occurrence of an element anchored where it is entered
  (`Laws.Flow.Anchored`). -/
  enterScope : ∀ s element parent locals owner, WellFormed program s → parent ∈ Laws.State.scopeIds s →
    Laws.Flow.Anchored (fun t => WellFormed program t ∧ rel t) program s element parent → rel s →
    rel (s.enterScope element parent locals owner).1
  /-- The reservation a `Signal.occur` taken off a queue that kept `rel` asks for (`Laws.State.Popped`). -/
  reserve : ∀ s element scope, WellFormed program s → Laws.Step.ScopeStands s scope → Laws.Step.PendingIn rel element →
    (∃ leave writes rule, Laws.State.Popped (fun t => WellFormed program t ∧ rel t)
      (.occur element scope leave writes rule) s) → rel s →
    rel (s.reserve element scope).1
  leaveScope : ∀ le s scope, WellFormed program s → scope ∈ scopeIds s → LeavesOwned s scope → rel s →
    rel (s.leaveScope le scope)
  clearInside : ∀ le s scope keep, WellFormed program s → scope ∈ scopeIds s →
    (∀ o ∈ s.occurrences, o.id ∈ keep → ¬ Laws.State.StrictlyWithin s o.scope scope) → rel s →
    rel (s.clearInside le scope keep)
  disarm : ∀ s host, WellFormed program s → rel s → rel (s.disarm host)
  setVariable : ∀ s target name value, WellFormed program s → rel s → rel (s.setVariable target name value)
  removeVariable : ∀ s target name, WellFormed program s → rel s → rel (s.removeVariable target name)

/-- `FrameAlongside` with storing compensation runs whose running contexts were held or are no active Multi-Instance
instance (`StoresHeldOrFresh`), that resume only by reservations pending (`ResumesPending`) and whose records come
from the state they replace (`Laws.Compensation.StoredFrom`): what the records of
`Laws.Compensation.CompensationOps` and `Laws.Compensation.RunsOps` beside `WellFormed` follow from. A property that
reads the runs themselves proves what the compensation hooks keep of it directly (`Proofs.Step.CompensationKeeps`). -/
structure StoresAlongside (program : Program) (rel : State → Prop) : Prop extends FrameAlongside program rel where
  storeRuns : ∀ s (compensation : Compensations), WellFormed program s →
    StoresHeldOrFresh s compensation → ResumesPending rel s compensation →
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
    Laws.Flow.BeginAnchored (fun t => WellFormed program t ∧ rel t) program s request → rel s →
    rel (s.signal (.begin request))
  defer : ∀ s requests, WellFormed program s →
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

/-- What a frame keeps, it keeps whatever order the reach reports take. -/
theorem FrameAlongside.realign {rel srel : State → Prop} {program : Program} (side : FrameAlongside program rel srel)
    {u v : State} (aligned : Laws.State.Realign u v) (kept : rel u) : rel v := by
  obtain ⟨_, perm, rfl⟩ := aligned
  exact side.frame u _ (.same (reachStep := .perm rfl rfl perm)) kept

/-- Removing an occurrence of a well-formed state keeps what the state operations keep and dropping a record that owns
no scope occurrence keeps: `State.removeOccurrence` drops the record and then leaves the scope occurrences it owns,
which ends where leaving them first, each owned and from a well-formed state, and dropping the record last ends, since
the record lies outside each of them (`Laws.State.leaveScope_withoutRecord`); with no record, nothing owns one. -/
theorem FrameAlongside.removeOccurrence (le : Issue → Issue → Bool) {rel : State → Prop} {program : Program} (side : FrameAlongside program rel)
    (without : ∀ t id, Laws.State.OccurrencesKeyed t.occurrenceMap → (∀ entry ∈ t.scopes, entry.occurrence ≠ some id) → rel t →
      rel (State.withoutRecord t id))
    {s : State} {id : OccurrenceId} (formed : WellFormed program s) (kept : rel s) :
    rel (s.removeOccurrence le id) := by
  by_cases absent : id ∉ occurrenceIds s
  · have unowned : ∀ entry ∈ s.scopes, entry.occurrence ≠ some id := fun entry inside owns => by
      obtain ⟨owner, present, named, _⟩ := formed.owned.scopeOwners entry inside id owns
      exact absent (List.mem_map.mpr ⟨owner, present, named⟩)
    rw [Laws.State.removeOccurrence_eq formed.owners,
      List.filter_eq_nil_iff.mpr fun entry inside owns => unowned entry inside (by simpa using owns), List.mergeSort_nil]
    exact without s id formed.distinct.occurrencesKeyed unowned kept
  obtain ⟨record, member, rfl⟩ := List.mem_map.mp (Classical.not_not.mp absent)
  have leaves : ∀ (owned : List ScopeOccurrence) (t : State), WellFormed program t → record ∈ t.occurrences →
      owned.Nodup → (∀ entry ∈ owned, entry ∈ t.scopes ∧ entry.parent = some record.scope ∧
        entry.occurrence = some record.id) → (∀ entry ∈ t.scopes, entry.occurrence = some record.id → entry ∈ owned) →
      rel t → Laws.State.Realign (owned.foldl (fun state entry => state.leaveScope le entry.id) (State.withoutRecord t record.id))
        (State.withoutRecord (owned.foldl (fun state entry => state.leaveScope le entry.id) t) record.id) ∧
        rel (owned.foldl (fun state entry => state.leaveScope le entry.id) t) ∧
        ∀ entry ∈ (owned.foldl (fun state entry => state.leaveScope le entry.id) t).scopes,
          entry.occurrence ≠ some record.id := by
    intro owned
    induction owned with
    | nil =>
      intro t _ _ _ _ unowned kept
      exact ⟨.refl _, kept, fun entry inside owns => by simpa using unowned entry inside owns⟩
    | cons first rest ih =>
      intro t formed member nodup placed unowned kept
      obtain ⟨firstMember, firstLink, firstOwned⟩ := placed first (List.mem_cons_self ..)
      have present : first.id ∈ scopeIds t := List.mem_map.mpr ⟨first, firstMember, rfl⟩
      have notRoot : first.id ≠ State.root := fun same => by
        simp [(formed.rooted.2.1 first firstMember).mpr same] at firstLink
      have left := Laws.State.leaveScope_left (le := le) formed present
      have outside : ¬ Within t record.scope first.id := Laws.State.parent_not_within formed firstMember firstLink
      have apart : ∀ occurrence ∈ t.occurrences, occurrence.id = record.id → occurrence.scope ∉ t.subtree le first.id :=
        fun occurrence inside same within => by
          rw [Laws.State.nodup_map_eq formed.distinct.occurrences inside member same] at within
          exact outside ((Laws.State.subtree_iff formed present _).mp within)
      have restPlaced : ∀ entry ∈ rest, entry ∈ (t.leaveScope le first.id).scopes ∧ entry.parent = some record.scope ∧
          entry.occurrence = some record.id := fun entry inside => by
        obtain ⟨entryMember, entryLink, entryOwned⟩ := placed entry (List.mem_cons_of_mem _ inside)
        have other : entry.id ≠ first.id := fun same =>
          (List.nodup_cons.mp nodup).1 (Laws.State.scope_unique formed.distinct entryMember firstMember same ▸ inside)
        exact ⟨(left.scopes entry).mpr ⟨entryMember,
          Laws.State.sibling_outside formed firstMember entryMember firstLink entryLink other⟩, entryLink, entryOwned⟩
      have restUnowned : ∀ entry ∈ (t.leaveScope le first.id).scopes, entry.occurrence = some record.id → entry ∈ rest :=
        fun entry inside owns => by
          obtain ⟨old, away⟩ := (left.scopes entry).mp inside
          rcases List.mem_cons.mp (unowned entry old owns) with rfl | later
          · exact absurd (.refl _) away
          · exact later
      obtain ⟨commutes, kept, none⟩ := ih (t.leaveScope le first.id)
        (left.wellFormed formed present notRoot (Laws.State.leaveScope_busy formed.busy formed.tokensIn formed.rangeKeyed first.id) (Laws.State.leaveScope_indexed formed.holders first.id)
        (Laws.State.leaveScope_tokensIn formed.tokensIn first.id)
        (Laws.State.leaveScope_owners formed.rangeKeyed formed.owners first.id)
        (Laws.State.leaveScope_attached formed.rangeKeyed formed.attached first.id)
        (Laws.State.leaveScope_elements formed.rangeKeyed formed.elements first.id) (Laws.State.leaveScope_resumes formed.resumes first.id)
        (Laws.State.leaveScope_reach formed.reach formed.tokensIn formed.rangeKeyed first.id)
        (Laws.State.leaveScope_called formed.called formed.rangeKeyed first.id)
        (Laws.State.leaveScope_refs formed.refs formed.distinct.apart le first.id) (Laws.State.leaveScope_triggers formed.triggers first.id))
        ((left.occurrences record).mpr ⟨member, outside⟩) (List.nodup_cons.mp nodup).2 restPlaced restUnowned
        (side.leaveScope le t first.id formed present (.inl ⟨first, firstMember, rfl, record.id, firstOwned⟩) kept)
      simp only [List.foldl_cons]
      exact ⟨(Laws.State.leaveAll_realign rest (Laws.State.leaveScope_withoutRecord t record.id first.id apart
        (fun found at_ => by
          rw [Laws.State.record_found formed member at_]; exact Laws.State.leaveScope_instanceOf formed present member outside) formed.rangeKeyed)).trans
        commutes, kept, none⟩
  have scopesNodup : s.scopes.Nodup :=
    List.Pairwise.of_map (R := (· ≠ ·)) (S := (· ≠ ·)) (·.id) (fun _ _ apart same => apart (congrArg _ same))
      formed.distinct.scopes
  obtain ⟨commutes, kept, none⟩ := leaves
    ((s.scopes.filter (·.occurrence == some record.id)).mergeSort fun a b => le a.position b.position) s formed member
    ((List.mergeSort_perm _ _).nodup_iff.mpr (scopesNodup.sublist List.filter_sublist)) (fun entry inside => by
      obtain ⟨entryMember, owns⟩ := List.mem_filter.mp (List.mem_mergeSort.mp inside)
      have owned : entry.occurrence = some record.id := by simpa using owns
      exact ⟨entryMember, formed.ownedBelow entry entryMember record member owned, owned⟩)
    (fun entry inside owns => List.mem_mergeSort.mpr (List.mem_filter.mpr ⟨inside, by simpa using owns⟩)) kept
  rw [Laws.State.removeOccurrence_eq formed.owners]
  exact side.realign commutes.symm
    (without _ _ (Laws.State.leaveAll_occurrencesKeyed _ s formed.distinct.occurrencesKeyed) none kept)

/-- Withdrawing the items inside a scope occurrence moves nothing `rel` reads. -/
theorem FrameAlongside.withdrawInside {rel : State → Prop} {program : Program} (side : FrameAlongside program rel) {s : State}
    (kept : rel s) (scope : ScopeOccurrenceId) : rel (s.withdrawInside scope) := by
  rw [Laws.State.withdrawInside_eq]
  exact side.frame s _ (.same (idle := .unmark (marked := []) (by rw [Laws.State.busyMark_nil] <;> rfl) rfl fun _ inside => inside)
    (reachStep := .shift [] _ (by simp only [Laws.State.reachMark_nil] <;> rfl) rfl rfl)) kept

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
    Laws.Step.BeginOrigin (fun program s => WellFormed program s ∧ rel s) program s request → rel s →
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

/-- Holding an occurrence moves nothing `rel` reads. -/
theorem FrameAlongside.hold {program : Program} (side : FrameAlongside program rel) {s : State} (kept : rel s) (held : Occurrence) :
    rel (s.hold held) := by
  rw [Laws.Hooks.hold_eq, Laws.State.putHeld_eq]
  exact side.frame s _ (.same (idle := .unmark rfl rfl fun _ inside => inside) (reachStep := .shift _ _ rfl rfl rfl)) kept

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
    (kind : OpenKind) (element : ElementId) (scope : ScopeOccurrenceId) (host : Option OccurrenceId) (passive : Bool)
    (stands : Laws.Step.ScopeStands s scope) (reservable : Laws.IL.Reservable program element)
    (anchored : Laws.Flow.Anchored (fun t => WellFormed program t ∧ rel t) program s element scope) :
    rel (s.openSubscription kind element scope host passive).1 := by
  refine side.frame (s.reserve element scope).1 _ ?_
    (occurs.reserve s element scope formed stands reservable anchored kept)
  rw [Laws.State.openSubscription_eq, Laws.State.putItem_eq]
  have fresh := Laws.State.reserve_reserves s element scope |>.issuer formed.issuer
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
