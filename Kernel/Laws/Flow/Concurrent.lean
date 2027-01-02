module

public import Kernel.IL.Paths
public import Kernel.Laws.Flow.Walk

/-! # Laws of flow: the units one closure holds together, and when their order is immaterial

P6's order-invariance premise ([PLAN, P6](../../../docs/PLAN.md#proof-wave)) as a declarative IL condition: `Apart`.
`Concurrent` relates the accounts (`Kernel.Laws.Flow.Walk`) of two units of work one closure may hold together, indexed
by the mechanism that queues more than one work item (`Kernel.QueuingMechanism`, the list admission's checks iterate
too), and `Apart` holds of a program when no two such units of any mechanism race on a name, act on each other's work, or
act on one standing thing in a way their order decides (`Kernel.Laws.Flow.Contends`). Under
`BranchSchedule.orderInvariant` admission enforces it with `flow.concurrentWrite`, `flow.concurrentInterference` and
`multiInstance.concurrentInstances` (`Kernel.Admission.Flow.Concurrency`); that it does stays scenario evidence, since a
law may not name the admission evaluator. Where admission excludes a pair (`ClosedAt`, `Preempts`, `Contested`,
`Ordered`), so does `Concurrent`. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.Flow

open Kernel

/-! ## Exclusions -/

/-- A level that may hold two tokens at once: two starts or implicitly begun children, a split, a boundary that does
not interrupt or leaves on several flows, an Event Sub-Process that does not interrupt, a compensation handler. With
`alongFlows` only tokens moving along the level's Sequence Flows count, so a handler and a boundary without an outgoing
flow, such as a Compensation boundary, add none. -/
def ConcurrentLevel (alongFlows : Bool) (level : List Element) : Prop :=
  (level.filter (·.start?.isSome)).length ≥ 2 ∨
    (level.any (·.start?.isSome) = false ∧ (level.filter (·.beginsImplicitly)).length ≥ 2) ∨
    ∃ element ∈ level, (alongFlows = false ∧ element.isCompensationActivity = true) ∨
      (∃ header payload, element.gateway? = some (header, payload) ∧ Forking payload.kind ∧
        payload.outgoing.length ≥ 2) ∨
      (element.gateway? = none ∧ element.outgoing.length ≥ 2) ∨
      (∃ envelope boundary, element.envelope? = some envelope ∧ boundary ∈ envelope.boundaries ∧
        ((boundary.interrupting = false ∧ ¬ (alongFlows = true ∧ boundary.outgoing = [])) ∨
          boundary.outgoing.length ≥ 2)) ∨
      (EventSubProcess element ∧ ¬ Interrupts element ∧ ¬ (alongFlows = true ∧ Handler element))

/-- At most one token moves through `element`'s level at a time and the level is entered at most once at a time: no
level from it outwards is concurrent, no Scope around it loops, and its process is the root process. -/
def Solitary (program : Program) (element : Element) : Prop :=
  ∃ top, Top program element top ∧ program.inCalledProcess top.header.id = false ∧
    ¬ ConcurrentLevel false (program.siblings top.header) ∧
    ∀ scope, Ancestor program element scope → (scope.envelope?).bind (·.multiInstance) = none ∧
      ¬ ConcurrentLevel false (program.children (some scope.header.id))

/-- The element a resumption's subscription hangs on: a catch, a boundary's host, an Event Sub-Process. -/
def AnchorOf (program : Program) (visit : Visit) (anchor : Element) : Prop :=
  match visit with
  | .completes caught => anchor = caught
  | .fires boundary => ∃ record, program.boundary? boundary.id = some (anchor, record)
  | .enters started => anchor = started
  | .passes _ => False
  | .released held => anchor = held

/-- An element telling apart two open occurrences of the subscription `visit` resumes: the Scope its anchor lies in,
or at a called process's level a Call of it; none for a solitary anchor. -/
def Holder (program : Program) (visit : Visit) (holder : ElementId) : Prop :=
  ∃ anchor, AnchorOf program visit anchor ∧ ¬ Solitary program anchor ∧
    (anchor.header.parent = some holder ∨
      (anchor.header.parent = none ∧ ∃ process call, program.processOf anchor.header = some process ∧
        call ∈ program.elements ∧ Calls program call process ∧ holder = call.header.id))

/-- The subscription `visit` resumes cannot be open while `thrower` runs: its anchor lies in a solitary level whose one
token is at the thrower or at an element holding it. An Event Sub-Process start is never closed. -/
def ClosedAt (program : Program) (thrower : Element) (visit : Visit) : Prop :=
  (∀ element, visit ≠ .enters element) ∧ ∃ held, AnchorOf program visit held ∧ Solitary program held ∧
    ∃ holder, (holder = thrower ∨ Ancestor program thrower holder) ∧ holder.header.parent = held.header.parent ∧
      (program.processOf holder.header).map (·.definition) = (program.processOf held.header).map (·.definition) ∧
      holder.header.id ≠ held.header.id

/-- What a resumption's first visit removes, as a queued signal that runs before any token moves. -/
def FirstWithdrawal (program : Program) : Visit → Region → Prop
  | .fires boundary, region => Interruption program boundary region
  | .enters element, region => Removal element region
  | .completes _, _ => False
  | .passes _, _ => False
  | .released _, _ => False

/-- What one write of `written` may wake: a Conditional resumption it may make true, or the release of a held
occurrence whose availability it may change, deletions included (A5 R2, R4). -/
inductive WriteWakes (program : Program) (written : NameSet) : Visit → Prop where
  | conditional {visit : Visit} : ProgramCatching program Conditional visit → MayMakeTrue program written visit →
      WriteWakes program written visit
  | release {element : Element} : element ∈ program.elements → MayHold program element →
      (ReleaseReads program element).meets written = true → WriteWakes program written (.released element)

/-- The wakes `holder` holds: its Conditional resumptions and the release of its own held occurrence. -/
inductive Owns (program : Program) (holder : Element) : Visit → Prop where
  | conditional {visit : Visit} : Catching Conditional holder visit → Owns program holder visit
  | release : MayHold program holder → Owns program holder (.released holder)

/-- A wake some element of the program holds. -/
def ProgramOwns (program : Program) (visit : Visit) : Prop := ∃ holder ∈ program.elements, Owns program holder visit

/-- A visit some write may wake. -/
def Wakeable (program : Program) (visit : Visit) : Prop := ∃ written, WriteWakes program written visit

theorem WriteWakes.owned {program : Program} {written : NameSet} {visit : Visit}
    (wakes : WriteWakes program written visit) : ProgramOwns program visit := by
  cases wakes with
  | conditional catching _ => obtain ⟨holder, member, catches⟩ := catching; exact ⟨holder, member, .conditional catches⟩
  | release member holds _ => exact ⟨_, member, .release holds⟩

/-- One step of a Sequence Flow path from an element, by its onward flows, or from a boundary Event. -/
def StepsOn (program : Program) (source : ElementId) (flow : FlowId) : Prop :=
  (∃ element, program.element? source = some element ∧ Onward program element flow) ∨
    (program.element? source = none ∧
      ∃ host boundary, program.boundary? source = some (host, boundary) ∧ flow ∈ boundary.outgoing)

/-- A path element that leaves no record: a Gateway or an intermediate Event. -/
def Transits (program : Program) (id : ElementId) : Prop :=
  ∃ element, program.element? id = some element ∧
    (element.gateway?.isSome = true ∨
      ∃ header payload, element.event? = some (header, payload) ∧ payload.placement = .intermediate)

/-- A Sequence Flow path from `source` to `target` through elements that transit only (`Kernel.flowReaches`). -/
inductive TransitPath (program : Program) : ElementId → ElementId → Prop where
  | direct {source target : ElementId} {flow : FlowId} : StepsOn program source flow →
      program.target? flow = some target → TransitPath program source target
  | through {source middle target : ElementId} {flow : FlowId} : StepsOn program source flow →
      program.target? flow = some middle → Transits program middle → TransitPath program middle target →
      TransitPath program source target

/-- One step a token takes onward from an element it reached: its own onward flows, or a flow of a boundary Event on
it. -/
def StepsAround (program : Program) (id : ElementId) (flow : FlowId) : Prop :=
  StepsOn program id flow ∨ ∃ element envelope boundary, program.element? id = some element ∧
    element.envelope? = some envelope ∧ boundary ∈ envelope.boundaries ∧ flow ∈ boundary.outgoing

/-- A token leaving `source`, an element or a boundary Event, may reach `target`: along Sequence Flows and Link pairs
through any element, Activities included, and the flows of the boundary Events of every element it reaches, though not
of `source`'s own, which it has left (`Kernel.Admission.Flow.reaches`). -/
inductive Goes (program : Program) (source : ElementId) : ElementId → Prop where
  | first {flow : FlowId} {target : ElementId} : StepsOn program source flow → program.target? flow = some target →
      Goes program source target
  | next {middle target : ElementId} {flow : FlowId} : Goes program source middle → StepsAround program middle flow →
      program.target? flow = some target → Goes program source target

/-- `element`'s level is entered once per process instance and moves one token at a time along its flows, so its
occurrences complete one after another along that token's path: no level from it outwards moves two tokens at once
along its flows, no Scope around it loops, is a compensation handler or may be entered again, and its process is the
root process (`Kernel.Admission.Flow.Occurrences.runsOnce`). -/
def RunsOnce (program : Program) (element : Element) : Prop :=
  ∃ top, Top program element top ∧ program.inCalledProcess top.header.id = false ∧
    ¬ ConcurrentLevel true (program.siblings top.header) ∧
    ∀ scope, Ancestor program element scope → (scope.envelope?).bind (·.multiInstance) = none ∧ ¬ Handler scope ∧
      ¬ Goes program scope.header.id scope.header.id ∧
      (∀ envelope boundary, scope.envelope? = some envelope → boundary ∈ envelope.boundaries →
        ¬ Goes program boundary.id scope.header.id) ∧
      ¬ ConcurrentLevel true (program.children (some scope.header.id))

/-- A path through Gateways and intermediate Events leads from a boundary Event of `first` to `second`. -/
def BoundaryLeads (program : Program) (first second : ElementId) : Prop :=
  ∃ host envelope boundary, program.element? first = some host ∧ host.envelope? = some envelope ∧
    boundary ∈ envelope.boundaries ∧ TransitPath program boundary.id second

/-- The Conditional resumptions the begin of `element` evaluates together
(`Kernel.Feature.Subscriptions.evaluateBegun`): its Conditional boundaries and the Conditional Event Sub-Process starts of
the level its entry opens, or for a root start Event the root's own. -/
inductive Armed (program : Program) (element : Element) : Visit → Prop where
  | boundary {envelope : Envelope} {boundary : Boundary} : element.envelope? = some envelope →
      boundary ∈ envelope.boundaries → Conditional boundary.subscription → Armed program element (.fires boundary)
  | start {start : Element} : LevelFires program element start → Armed program element (.enters start)
  | root {start : Element} {subscription : Subscription} : RootStart program element → start ∈ program.siblings element.header →
      EventSubProcessStart start subscription → Conditional subscription → Armed program element (.enters start)

/-- The walk of one closure that completes a Scope or a Call only where something in it ends
(`Kernel.Admission.Flow.Concurrency.closureOrder`). -/
def settling : Walk :=
  { stop := fun element => AwaitsStimulus element ∨ element.scope?.isSome = true ∨
      (element.activity?.bind fun (_, payload) => payload.work.call?).isSome = true
    ascends := true }

/-- What one input begins a closure with (`Kernel.Admission.Flow.Concurrency.closureStarts`): one write of any names, the
begin of a root's or an Event Sub-Process's start, a waiting element's completion, or a boundary's firing. A walk passes a job
as though it ran at once, so a job's run begins nothing a walk from the input before it does not reach. -/
inductive InputStart (program : Program) : (Visit → Prop) → Prop where
  | writes : InputStart program (WriteWakes program { all := true })
  | enters {element : Element} : element ∈ program.elements → element.start? = none →
      (EventSubProcess element ∨ (element.header.parent = none ∧ element.incoming = [] ∧ element.isCompensationActivity = false)) →
      InputStart program (· = .enters element)
  | starts {element : Element} : element ∈ program.elements → element.start?.isSome = true →
      element.header.parent = none → element.incoming = [] → element.isCompensationActivity = false →
      InputStart program fun visit => visit = .enters element ∨ Armed program element visit
  | resumes {element : Element} : element ∈ program.elements → AwaitsStimulus element →
      InputStart program (· = .completes element)
  | fires {host : Element} {envelope : Envelope} {boundary : Boundary} : host ∈ program.elements →
      host.envelope? = some envelope → boundary ∈ envelope.boundaries → boundary.subscription.trigger ≠ .compensation →
      InputStart program (· = .fires boundary)

/-- `element` begins with its level rather than by a token (`EnteredChildren`'s condition). -/
def BegunOnEntry (program : Program) (element : Element) : Prop :=
  element.start?.isSome = true ∨
    ((program.siblings element.header).any (·.start?.isSome) = false ∧ element.beginsImplicitly = true)

/-- `element` begins beside its level's tokens, by no token of it: an Event Sub-Process or a compensation handler. -/
def BeginsAside (element : Element) : Prop :=
  element.isCompensationActivity = true ∨ EventSubProcess element

/-- A place of a level on which a token may rest: an element (`.inl`), or a flow that leaves one (`.inr`), where a token
waits at a Parallel join. -/
def PlaceOf (level : List Element) : ElementId ⊕ FlowId → Prop
  | .inl id => ∃ element ∈ level, element.header.id = id
  | .inr flow => ∃ element ∈ level, flow ∈ element.outgoing ∨
      ∃ envelope boundary, element.envelope? = some envelope ∧ boundary ∈ envelope.boundaries ∧ flow ∈ boundary.outgoing

/-- Two tokens of one occurrence of `level` may rest on the two places at once: the concurrency relation of the level's
token game, the least one its rules close. The level's entry puts two elements beside each other (`begun`), an element
that begins by no token beside every place (`aside`), one firing a split's flows, a boundary's, and a boundary's that
does not interrupt beside its host and, since it may fire again, beside themselves (`forked` to `again`); and a place
beside another stays so as either token moves on (`symm`): past its element (`leaves`), or along its flow into the target
(`enters`), a Parallel join only once a token rests on every incoming flow (`joins`). Each rule is one token step, so
that the live tokens of one occurrence are pairwise beside each other is an invariant of the run, K5b's to prove. -/
inductive Beside (program : Program) (level : List Element) : ElementId ⊕ FlowId → ElementId ⊕ FlowId → Prop where
  | begun {first second : Element} : first ∈ level → second ∈ level → BegunOnEntry program first →
      BegunOnEntry program second → first.header.id ≠ second.header.id →
      Beside program level (.inl first.header.id) (.inl second.header.id)
  | aside {element : Element} {place : ElementId ⊕ FlowId} : element ∈ level → BeginsAside element →
      PlaceOf level place → Beside program level (.inl element.header.id) place
  | forked {element : Element} {first second : FlowId} : element ∈ level →
      (∀ header payload, element.gateway? = some (header, payload) → Forking payload.kind) →
      first ∈ onward program element → second ∈ onward program element → first ≠ second →
      Beside program level (.inr first) (.inr second)
  | fired {element : Element} {envelope : Envelope} {boundary : Boundary} {first second : FlowId} : element ∈ level →
      element.envelope? = some envelope → boundary ∈ envelope.boundaries → first ∈ boundary.outgoing →
      second ∈ boundary.outgoing → first ≠ second → Beside program level (.inr first) (.inr second)
  | hosted {element : Element} {envelope : Envelope} {boundary : Boundary} {flow : FlowId} : element ∈ level →
      element.envelope? = some envelope → boundary ∈ envelope.boundaries → boundary.interrupting = false →
      flow ∈ boundary.outgoing → Beside program level (.inl element.header.id) (.inr flow)
  | again {element : Element} {envelope : Envelope} {boundary : Boundary} {flow : FlowId} : element ∈ level →
      element.envelope? = some envelope → boundary ∈ envelope.boundaries → boundary.interrupting = false →
      flow ∈ boundary.outgoing → Beside program level (.inr flow) (.inr flow)
  | symm {first second : ElementId ⊕ FlowId} : Beside program level first second → Beside program level second first
  | leaves {id : ElementId} {flow : FlowId} {other : ElementId ⊕ FlowId} : Beside program level (.inl id) other →
      StepsAround program id flow → Beside program level (.inr flow) other
  | enters {flow : FlowId} {target : Element} {other : ElementId ⊕ FlowId} : Beside program level (.inr flow) other →
      Targets program flow target → (∀ header payload, target.gateway? = some (header, payload) → payload.kind ≠ .parallel) →
      Beside program level (.inl target.header.id) other
  | joins {flow : FlowId} {target : Element} {header : Header} {payload : GatewayPayload}
      {other : ElementId ⊕ FlowId} : Beside program level (.inr flow) other → Targets program flow target →
      target.gateway? = some (header, payload) → payload.kind = .parallel →
      (∀ incoming ∈ payload.incoming, Beside program level (.inr incoming) other) →
      Beside program level (.inl target.header.id) other

/-- An Inclusive join, which parks a token while a position may still reach an empty incoming flow. -/
def InclusiveJoin (element : Element) : Prop :=
  ∃ header payload candidates default, element.gateway? = some (header, payload) ∧
    payload.kind = .inclusive candidates default ∧ payload.incoming.length ≥ 2

/-- A token at `element` may go to `target`: on by the element's own flows, by a boundary Event's or, where the element is an
arm of an Event-Based Gateway of `level`, by another arm's, since the token waited for them all. -/
inductive MayGo (program : Program) (level : List Element) (element : Element) (target : ElementId) : Prop where
  | on : Goes program element.header.id target → MayGo program level element target
  | aside {envelope : Envelope} {boundary : Boundary} : element.envelope? = some envelope → boundary ∈ envelope.boundaries →
      Goes program boundary.id target → MayGo program level element target
  | arm {gateway : Element} : gateway ∈ level → WaitsGateway gateway → Continuing program gateway element →
      Goes program gateway.header.id target → MayGo program level element target

/-- A token leaving `element` may release the Inclusive join `join` parked beside it: until it left, it could still go to the
join (`Kernel.Admission.Flow.Level.unblocks`). -/
structure Unblocks (program : Program) (join element : Element) : Prop where
  seated : join ∈ program.elements
  inclusive : InclusiveJoin join
  level : element ∈ program.siblings join.header
  beside : Beside program (program.siblings join.header) (.inl join.header.id) (.inl element.header.id)
  goes : MayGo program (program.siblings join.header) element join.header.id

/-- What a closure that begins with `begun` after `left` completed goes on from: `begun`, and every Inclusive join a token it
moves may release, which fires at rest though no token arrives at it (`Kernel.Admission.Flow.Concurrency.settledWalk`). -/
inductive WithReleased (program : Program) (left : Element → Prop) (begun : Visit → Prop) : (Visit → Prop) → Prop where
  | begins : WithReleased program left begun begun
  | released {start : Visit → Prop} {element join : Element} : WithReleased program left begun start →
      (left element ∨ ∃ visit chain, Walked program { walk := settling, start } visit chain ∧ AnchorOf program visit element) →
      Unblocks program join element → WithReleased program left begun fun visit => start visit ∨ visit = .completes join

/-- One closure may complete both `first` and `second`. -/
def SharesClosure (program : Program) (first second : ElementId) : Prop :=
  ∃ begun start, InputStart program begun ∧ WithReleased program (fun _ => False) begun start ∧ ∀ id, id = first ∨ id = second →
    ∃ element chain, element.header.id = id ∧ Walked program { walk := settling, start } (.completes element) chain

/-- `Kernel.Feature.Compensation.precedes` orders a record of `first` and one of `second` the same closure completed: a path
leads from the one the program's structure puts first to the other. -/
def StructureOrders (program : Program) (first second : ElementId) : Prop :=
  (TransitPath program first second ∧ structurallyBefore program first second = true) ∨
    (TransitPath program second first ∧ structurallyBefore program second first = true)

/-- Every record of `first` precedes a later one of `second` and a record of `first` after one of `second` is ordered
too or cannot exist: `first` runs once along one token's path, a path leads from it to `second`, and either one leads back,
so the order of completion (`Laws.Compensation.CompletedBefore`) orders the pair the same way, or no way out of `second`
returns to it. Where one closure may complete both, the program's structure orders them. -/
def Follows (program : Program) (first second : ElementId) : Prop :=
  TransitPath program first second ∧ (∃ element, program.element? first = some element ∧ RunsOnce program element) ∧
    (TransitPath program second first ∨ ¬ Goes program second first) ∧
    (SharesClosure program first second → StructureOrders program first second)

/-! ## Units -/

/-- A run of `element` may stand outside `outer`: some way outward from it reaches the root process's level without meeting
`outer`. The way goes to the Scope that declares the element, or to some Call of its process; from a compensation handler it
goes to a throw or Cancel End that may begin it (`HandlersOf`), since the handler runs beside that one, also where the
Sub-Process that declares it has completed (`Kernel.Admission.Flow.Occurrences.standsIn`). -/
inductive RunsOutside (program : Program) (outer : ElementId) : Element → Prop where
  | root {element : Element} : element.header.id ≠ outer → ¬ Handler element → element.header.parent = none →
      program.processOf element.header = none → RunsOutside program outer element
  | scope {element scope : Element} {parent : ElementId} : element.header.id ≠ outer → ¬ Handler element →
      element.header.parent = some parent → program.element? parent = some scope → RunsOutside program outer scope →
      RunsOutside program outer element
  | call {element call : Element} {process : CalledProcess} : element.header.id ≠ outer → ¬ Handler element →
      element.header.parent = none → program.processOf element.header = some process → call ∈ program.elements →
      Calls program call process → RunsOutside program outer call → RunsOutside program outer element
  | thrown {element thrower : Element} : element.header.id ≠ outer → Handler element → thrower ∈ program.elements →
      Compensates program thrower → HandlersOf program thrower element → RunsOutside program outer thrower →
      RunsOutside program outer element

/-- Every run of `inner` lies in one of `outer`, whichever Call or throw it came by: none stands outside it
(`RunsOutside`). -/
def AlwaysEncloses (program : Program) (outer inner : ElementId) : Prop :=
  inner ≠ outer ∧ ∃ element, program.element? inner = some element ∧ ¬ RunsOutside program outer element

/-- `outer` stands around `inner` on the way outward by some Call of each process, no further than the first compensation
handler, which runs beside its throw and not in the level that declares it. -/
inductive Upward (program : Program) : ElementId → ElementId → Prop where
  | scope {inner parent : ElementId} {element scope : Element} : program.element? inner = some element → ¬ Handler element →
      element.header.parent = some parent → program.element? parent = some scope → Upward program inner scope.header.id
  | call {inner : ElementId} {element call : Element} {process : CalledProcess} : program.element? inner = some element →
      ¬ Handler element → element.header.parent = none → program.processOf element.header = some process →
      call ∈ program.elements → Calls program call process → Upward program inner call.header.id
  | trans {inner middle outer : ElementId} : Upward program inner middle → Upward program middle outer →
      Upward program inner outer

/-- `outer` holds the unit that starts at `inner`, in the occurrence it runs in, so completes only after it: it stands
around it up to the first compensation handler (`Upward`), or always (`AlwaysEncloses`). -/
def Encloses (program : Program) (inner outer : ElementId) : Prop :=
  Upward program inner outer ∨ AlwaysEncloses program outer inner

/-- An element enclosing the anchor of the subscription `visit` resumes, across Call boundaries. -/
def Around (program : Program) (visit : Visit) (id : ElementId) : Prop :=
  ∃ anchor, AnchorOf program visit anchor ∧ Encloses program anchor.header.id id

/-- An element that always encloses the anchor of the subscription `visit` resumes (`AlwaysEncloses`). -/
def AlwaysAround (program : Program) (visit : Visit) (id : ElementId) : Prop :=
  ∃ anchor, AnchorOf program visit anchor ∧ AlwaysEncloses program id anchor.header.id

/-- The element `outer` is `inner` or encloses it (`Encloses`). -/
def AtOrAbove (program : Program) (inner outer : ElementId) : Prop := outer = inner ∨ Encloses program inner outer

/-- A unit's walk: to its next wait, through every Parallel and Inclusive join (#162), so the work after a join two units
reach counts in both, the restriction `flow.concurrentWrite` states, but no further than `join`, which closes the block
the two units of a pair lie apart in (#163). It ascends into the completion of every Scope and Call but those `shared`,
which enclose both units and complete only after both: a unit may resume the last wait of a Scope that stood before the
closure, which then completes beside the other. -/
def stoppingAt (join : Option ElementId) (shared : ElementId → Prop) : Walk :=
  { stop := fun element => AwaitsStimulus element ∨ join = some element.header.id, ascends := true
    ascendsInto := fun id => ¬ shared id }

/-- The walk of work nothing it stands beside shares a Scope with: it ascends into every completion. -/
def continuationWalk : Walk := { stop := AwaitsStimulus, ascends := true }

/-- A subscription to `signal`, whose resumptions one broadcast makes together (`Kernel.Admission.Flow.broadcasts`). -/
def Broadcast (program : Program) (signal : SignalTrigger) (visit : Visit) : Prop :=
  ∃ subscription, visitSubscription visit = some subscription ∧ Hears program signal subscription

/-- `unit` may go on in another occurrence of what holds its start: it resumes a subscription by a Signal or a write, or
releases a held occurrence, any of which may stand anywhere in the instance. Everything else it reaches lies in the occurrences
around its start or in ones it began (`Kernel.Admission.Flow.Concurrency.wanders`). -/
def Wanders (program : Program) (unit : WorkUnit) : Prop :=
  (∃ used host, unit.uses program used ∧ used.thing = .subscriptions host) ∨
    ∃ element, Reaches program unit (.released element)

/-- `unit` beside another that one occurrence of each holder its walk does not ascend into holds with it where the two start.
Where it wanders (`Wanders`), or `wandered` before, it may complete another occurrence of a holder, which does not wait for the
other unit, so only the holders that last stop its ascent (`Kernel.Admission.Flow.Concurrency.heldWalk`). -/
def held (program : Program) (unit : WorkUnit) (wandered : Prop := False) : WorkUnit :=
  { unit with walk := { unit.walk with
      ascendsInto := fun id => unit.walk.ascendsInto id ∨ ((wandered ∨ Wanders program unit) ∧ ¬ unit.lasts id) } }

/-- The resumptions of the subscriptions to `signal` that `unit`, `held`, leaves open, which one broadcast starts together. -/
def wake (program : Program) (unit : WorkUnit) (signal : SignalTrigger) : WorkUnit :=
  held program { walk := unit.walk, lasts := unit.lasts
                 start := fun visit => Wakes program (held program unit) visit ∧ Broadcast program signal visit }
    (Wanders program (held program unit))

/-- A thing a broadcast of `signal` leaves standing no longer: the catch, the Event-Based Gateway or the interrupted host
of any subscription in the program that surely hears it, called instances included, since the broadcast resumes them all
before any token moves (§10.5.1; `Kernel.Admission.Flow.Concurrency.takenBy`). It leaves the Scope of an Event Sub-Process
start standing. -/
def Taken (program : Program) (signal : SignalTrigger) (thing : Thing) : Prop :=
  ∃ visit id, ProgramCatching program (SurelyHears program signal) visit ∧ (∀ element, visit ≠ .enters element) ∧
    TakesSubscription visit ∧ Anchors program visit id ∧ thing = .subscriptions id

/-- A thing the broadcast of `thrower`'s Signal throw leaves standing no longer. -/
def TakenBy (program : Program) (thrower : Element) (thing : Thing) : Prop :=
  ∃ thrown signal, Thrown thrower thrown ∧ (throwView thrown).signal = some signal ∧ Taken program signal thing

/-- `account` of a unit a broadcast starts that took the things `taken`: a later throw of the unit takes one of those only
where a unit of this closure opened it again, which is that unit's own conflict with the throw (`Contends`), so against
another throw the use takes nothing (`Kernel.Admission.Flow.Concurrency.startedBy`). -/
def Account.startedBy (taken : Thing → Prop) (account : Account) : Account :=
  { account with
    uses := fun used => ∃ was, account.uses was ∧ used.thing = was.thing ∧ used.named = was.named ∧
      (used.takes = true ↔ was.takes = true ∧ ¬ taken was.thing) }

/-- Every throw the unit makes that compensates lies in the element `holder`. A completed holder hands its records up (BPMN
2.0.2 §13.5.5), so a throw behind it finds those of every occurrence. -/
def Account.CompensatesWithin (program : Program) (holder : ElementId) (account : Account) : Prop :=
  ∀ id thrower, account.exposed id → program.element? id = some thrower → Compensates program thrower →
    Encompasses program holder id

/-- `account` of a unit against a second occurrence of the same work that the elements `held` hold apart: a removal reaches
the other only through one of them, and its uses meet the other's work only where an element of `held` that is `apart` is
open twice, but for the records inside that element, each occurrence's own while the unit compensates in it only
(`Account.CompensatesWithin`). -/
def Account.twin (program : Program) (held apart : ElementId → Prop) (account : Account) : Account :=
  { account with
    exposed := held
    uses := fun used => account.uses used ∧ ∃ holder, held holder ∧ apart holder ∧
      ∀ subject, used.thing = .records subject → account.CompensatesWithin program holder →
        ¬ Encompasses program holder subject }

/-- What a token leaving `element` runs next, ascending: a token that ends its Scope goes on with the Scope's
completion, since `Step.settle` completes an idle scope only after every signal and token. -/
def continuationOf (program : Program) (element : Element) : WorkUnit :=
  { walk := continuationWalk, start := OnwardVisit program continuationWalk element }

/-- A token leaving `source`, or one of its boundary Events, may reach the element `id`, or `source` is it. -/
def Arrives (program : Program) (source : Element) (id : ElementId) : Prop :=
  source.header.id = id ∨ Goes program source.header.id id ∨
    ∃ envelope boundary, source.envelope? = some envelope ∧ boundary ∈ envelope.boundaries ∧ Goes program boundary.id id

/-- `flow` leads to the element `id`. -/
def LeadsTo (program : Program) (flow : FlowId) (id : ElementId) : Prop :=
  ∃ target, Targets program flow target ∧ Arrives program target id

/-- Two tokens may arrive at `element` within one occurrence of its level: two flows of one split, a boundary that does
not interrupt, a boundary's two flows, or two of the level's starts or implicitly begun children lead to it
(`Kernel.Admission.Flow.Occurrences.arrivesTwice`). `closed` are the splits' sources and the Scopes whose entries begin a
block a Parallel join closes, which add none: each region holds one token and the join emits one. -/
def ArrivesTwice (program : Program) (closed : ElementId → Prop) (element : Element) : Prop :=
  let level := program.siblings element.header
  let begun (child : Element) : Prop :=
    child.start?.isSome = true ∨ (level.any (·.start?.isSome) = false ∧ child.beginsImplicitly = true)
  ((∀ scope, element.header.parent = some scope → ¬ closed scope) ∧
    ∃ first ∈ level, ∃ second ∈ level, first.header.id ≠ second.header.id ∧ begun first ∧ begun second ∧
      Arrives program first element.header.id ∧ Arrives program second element.header.id) ∨
    ∃ other ∈ level,
      ((∀ header payload, other.gateway? = some (header, payload) → Forking payload.kind) ∧ ¬ closed other.header.id ∧
        ∃ first ∈ other.outgoing, ∃ second ∈ other.outgoing, first ≠ second ∧
          LeadsTo program first element.header.id ∧ LeadsTo program second element.header.id) ∨
      ∃ envelope boundary, other.envelope? = some envelope ∧ boundary ∈ envelope.boundaries ∧
        ((boundary.interrupting = false ∧ ∃ flow ∈ boundary.outgoing, LeadsTo program flow element.header.id) ∨
          (¬ closed boundary.id ∧ ∃ first ∈ boundary.outgoing, ∃ second ∈ boundary.outgoing, first ≠ second ∧
            LeadsTo program first element.header.id ∧ LeadsTo program second element.header.id))

/-- Two occurrences of `element` may be open at once (`Kernel.Admission.Flow.Occurrences.runsTwice`): a parallel
loop's instances, a compensation handler, an Event Sub-Process that does not interrupt, two tokens arriving in one
occurrence of its level, or that level open twice, its Scope's or a called process's with two Calls or a Call that runs
twice. -/
inductive RunsTwice (program : Program) : Element → Prop where
  | loop {element : Element} {loop : MultiInstance} : Loop element loop → ¬ NextInstance program element →
      RunsTwice program element
  | handler {element : Element} : Handler element → RunsTwice program element
  | started {element : Element} : EventSubProcess element → ¬ Interrupts element → RunsTwice program element
  | arrives {element : Element} : ArrivesTwice program (fun _ => False) element → RunsTwice program element
  | within {element scope : Element} {parent : ElementId} : element.header.parent = some parent →
      program.element? parent = some scope → RunsTwice program scope → RunsTwice program element
  | caller {element call : Element} {process : CalledProcess} : element.header.parent = none →
      program.processOf element.header = some process → call ∈ program.elements → Calls program call process →
      RunsTwice program call → RunsTwice program element
  | callers {element first second : Element} {process : CalledProcess} : element.header.parent = none →
      program.processOf element.header = some process → first ∈ program.elements → second ∈ program.elements →
      first.header.id ≠ second.header.id → Calls program first process → Calls program second process →
      RunsTwice program element

/-- Two open occurrences of a subscription inside the Scope or Call `id` may lie in distinct occurrences of it: it runs
twice, or a process it calls has two Calls (`Kernel.Admission.Flow.Occurrences.heldTwice`). -/
def HeldTwice (program : Program) (id : ElementId) : Prop :=
  ∃ holder, program.element? id = some holder ∧ (RunsTwice program holder ∨
    ∃ process, Calls program holder process ∧ ∃ first ∈ program.elements, ∃ second ∈ program.elements,
      first.header.id ≠ second.header.id ∧ Calls program first process ∧ Calls program second process)

/-- `outer` is `inner` or always encloses it, and is open once at a time, so it holds `inner` in one occurrence whatever else is
open (`Kernel.Admission.Flow.Occurrences.lasting`). -/
def Lasts (program : Program) (inner outer : ElementId) : Prop :=
  (outer = inner ∨ AlwaysEncloses program outer inner) ∧ ¬ HeldTwice program outer

/-- The path of a catcher or an arming's firing `visit`, beside a unit the elements `other` enclose in the same occurrence,
until it wanders (`held`). -/
def pathOf (program : Program) (visit : Visit) (other : ElementId → Prop) : WorkUnit :=
  held program { walk := stoppingAt none fun id => Around program visit id ∧ other id, start := (· = visit)
                 lasts := fun id => ∃ anchor, AnchorOf program visit anchor ∧ Lasts program anchor.header.id id }

/-- What one instance of the loop whose body is `element` begins on entry (`LevelEntry`), no further than the body's own
completion. -/
def instanceEntry (program : Program) (element : Element) : WorkUnit :=
  { walk := stoppingAt none (AtOrAbove program element.header.id)
    start := LevelEntry program element
    lasts := Lasts program element.header.id }

/-- What begins with an occurrence of the Scope `scope`, no further than the Scope's own completion. Less than its entry
begins (`LevelEntry`), without the Event Sub-Processes the entry fires: `WritePair.inside` alone reads it, and every wake of a
write is paired with those as two Conditional resumptions (`WritePair.rivals`, `WritePair.itself`). -/
def enteredFrom (program : Program) (scope : ElementId) : WorkUnit :=
  { walk := stoppingAt none (AtOrAbove program scope)
    start := fun visit => ∃ child, EnteredChildren program scope child ∧ visit = .enters child
    lasts := Lasts program scope }

/-- `element`'s level may be open twice at once: its Scope runs twice, or a called process's, with two Calls or a Call that
runs twice (`RunsTwice`). -/
def LevelTwice (program : Program) (element : Element) : Prop :=
  (∃ parent scope, element.header.parent = some parent ∧ program.element? parent = some scope ∧ RunsTwice program scope) ∨
    (element.header.parent = none ∧ ∃ process, program.processOf element.header = some process ∧
      ((∃ call ∈ program.elements, Calls program call process ∧ RunsTwice program call) ∨
        ∃ first ∈ program.elements, ∃ second ∈ program.elements, first.header.id ≠ second.header.id ∧
          Calls program first process ∧ Calls program second process))

/-- Two occurrences of `element` may be open at once apart from one loop's instances
(`Kernel.Admission.Flow.Occurrences.beginsTwice`). -/
def BeginsTwice (program : Program) (element : Element) : Prop :=
  Handler element ∨ (EventSubProcess element ∧ ¬ Interrupts element) ∨ ArrivesTwice program (fun _ => False) element ∨
    LevelTwice program element

/-- What `region` removes stands once: the host of an interrupting boundary but for its loop's instances, which go with it
(`BeginsTwice`), the Scope it empties (`RunsTwice`), or the process level of its source (`LevelTwice`). -/
def RegionOnce (program : Program) (region : Region) (holder : Element) : Prop :=
  match region.root, region.inclusive with
  | none, _ => ¬ LevelTwice program holder
  | some _, true => ¬ BeginsTwice program holder
  | some _, false => ¬ RunsTwice program holder

/-- `region` removes every open occurrence of `element`, so its removal excuses a conflict with whichever occurrence the
other unit runs in: it removes the element, which always runs in the region's root (`AlwaysEncloses`) and itself stands once,
or lies in the process of a region that does. A removal in one of two open copies of a Scope leaves the other copy's work,
the other instance of a process two Calls call, and a compensation handler of the Scope that a throw outside it began
(`Kernel.Admission.Flow.Occurrences.removesEvery`). -/
def RemovesEvery (program : Program) (region : Region) (element : Element) : Prop :=
  Removes program region element.header.id ∧
    (∀ root, region.root = some root → root = element.header.id ∨ AlwaysEncloses program root element.header.id) ∧
    (¬ RunsTwice program element ∨
    ∃ holder, program.element? (region.root.getD region.source) = some holder ∧
      (program.processOf holder.header).map (·.definition) = (program.processOf element.header).map (·.definition) ∧
      RegionOnce program region holder)

/-- A resumption's first visit removes `element` with the level its token goes on in: the removal reaches its every
occurrence (`RemovesEvery`) and is no interruption of `element` itself, whose outflow lies outside it. -/
def Preempts (program : Program) (visit : Visit) (element : Element) : Prop :=
  ∃ region, FirstWithdrawal program visit region ∧ region.root ≠ some element.header.id ∧
    RemovesEvery program region element

/-- An interrupting Event Sub-Process's entry withdraws the boundary the other resumption fires, so that boundary never
fires after it (BPMN 2.0.2 §13.5.4, §10.5.6; CIB-INT-0044): the boundary's host is the Sub-Process the Event
Sub-Process lies directly in, and no Multi-Instance body, whose boundaries hang on the body rather than on the instance
interrupted. A called process's Event Sub-Process lies at a process level, so its Call's boundaries never match. The
withdrawal is no `FirstWithdrawal`, whose region keeps its root, the host. -/
def WithdrawsBoundary (program : Program) : Visit → Visit → Prop
  | .enters started, .fires boundary => Interrupts started ∧ ∃ host record,
      program.boundary? boundary.id = some (host, record) ∧ started.header.parent = some host.header.id ∧
      (host.envelope?).bind (·.multiInstance) = none
  | _, _ => False

/-- `second` fires nothing after `first`, in whichever occurrence each runs: the first visit of `first` removes its every
anchor (`RemovesEvery`), or withdraws its boundary (`WithdrawsBoundary`) from a host that stands once. -/
def Prevents (program : Program) (first second : Visit) : Prop :=
  ∃ anchor, AnchorOf program second anchor ∧
    ((∃ region, FirstWithdrawal program first region ∧ RemovesEvery program region anchor) ∨
      (WithdrawsBoundary program first second ∧ ¬ RunsTwice program anchor))

/-- The paths of two Conditional resumptions never both go on, whichever the input ranks first (CIB-LIM-0053): `first`
prevents `second`, and where `second` came before it, either `second` prevented `first` or `first` removes the level
`second`'s path goes on in (`Preempts`). A firing that leaves its host standing starts a path outside it, which goes on
beside the one that then removes the host. -/
def Excludes (program : Program) (first second : Visit) : Prop :=
  Prevents program first second ∧
    (Prevents program second first ∨ ∃ anchor, AnchorOf program second anchor ∧ Preempts program first anchor)

/-- Two Conditional resumptions are one contest, of which one path alone goes on: one excludes the other (`Excludes`), or
both are arms of one Event-Based Gateway that stands once (`RunsTwice`), since each of two waiting occurrences takes an arm
of its own. -/
def Contested (program : Program) (left right : Visit) : Prop :=
  Excludes program left right ∨ Excludes program right left ∨
  ∃ id gateway, Anchors program left id ∧ Anchors program right id ∧ program.element? id = some gateway ∧
    WaitsGateway gateway ∧ ¬ RunsTwice program gateway

/-- Two wakes one write may cause together, in distinct contests: one write signal may write several names, a variable
command's or a completion's outputs, so no read filter applies (#211). -/
def Together (program : Program) (left right : Visit) : Prop :=
  left ≠ right ∧ ¬ Contested program left right

/-- The path of the resumption `visit` beside a unit the elements `other` always enclose, whichever occurrences the two run in:
it ascends into the completion of every Scope and Call but those that always enclose both (`AlwaysEncloses`) and are open once
(`HeldTwice`, #194), since only one holding both occurrences completes after both. -/
def pathBeside (program : Program) (visit : Visit) (other : ElementId → Prop) (join : Option ElementId := none) : WorkUnit :=
  { walk := stoppingAt join fun id => (AlwaysAround program visit id ∧ other id) ∧ ¬ HeldTwice program id, start := (· = visit) }

/-- The path of a resumption of `visit` that the broadcast that took `taken` starts, against a second open occurrence of its own
subscription: it ascends into the completions of the Scopes and Calls that may hold the two occurrences apart (`HeldTwice`,
#194); one holding both completes only after both. -/
def itselfPath (program : Program) (taken : Thing → Prop) (visit : Visit) : Account :=
  ((pathBeside program visit (AlwaysAround program visit)).account program).startedBy taken

/-- A resumption against a second open occurrence of its own subscription in another occurrence of a holder. -/
def itselfAt (program : Program) (taken : Thing → Prop) (visit : Visit) : Account :=
  (itselfPath program taken visit).twin program (Holder program visit) (HeldTwice program)

/-- Each completion of `element` takes an input of its own: it waits for a stimulus and is no Multi-Instance Activity
(`Kernel.Admission.Flow.Concurrency.endsAlone`). -/
def EndsAlone (element : Element) : Prop :=
  AwaitsStimulus element ∧ (element.envelope?).bind (·.multiInstance) = none

/-- A Multi-Instance Sub-Process or Transaction, whose body retains its instances' records as one group. -/
def LoopingScope (element : Element) : Prop :=
  element.scope?.isSome = true ∧ ((element.envelope?).bind (·.multiInstance)).isSome = true

/-- One Signal or write may resume several occurrences of `element`. -/
def ResumesTogether (program : Program) (element : Element) : Prop :=
  MayHold program element ∨ ∃ visit, Catching (fun subscription => Signalled subscription ∨ Conditional subscription) element visit

/-- What the completion of `element` begins in its closure: its own way on, what it makes beside, and what its own writes
wake (`Kernel.Admission.Flow.Concurrency.begunBy`). -/
def BegunBy (program : Program) (element : Element) (visit : Visit) : Prop :=
  OnwardVisit program settling element visit ∨ Beyond program element visit ∨
    WriteWakes program (runFootprint program element).writes visit

/-- `element` may begin and complete again in the closure it completed in, which goes on from what that completion begins
(`Kernel.Admission.Flow.Concurrency.following`, `comesAgain`). -/
def ComesAgain (program : Program) (element : Element) : Prop :=
  ∃ start, WithReleased program (· = element) (BegunBy program element) start ∧
    (∃ chain, Walked program { walk := settling, start } (.enters element) chain) ∧
      ∃ chain, Walked program { walk := settling, start } (.completes element) chain

/-- `subject` may complete twice in one closure, so its records there have no order and their handlers run together
(COMPENSATION-SEMANTICS-SPEC I1 (d), DC15 (c); `Kernel.Admission.Flow.Concurrency.completesTwice`): it may complete
without an input of its own and does not run once along one token's path, or that token may come round and complete it again,
or it is a Multi-Instance Sub-Process whose
instances may complete in the closure that begins them, in the one a broadcast resumes them in, or in a later one, where
one Signal or write resumes what waits inside each. -/
def CompletesTwice (program : Program) (subject : ElementId) : Prop :=
  ∃ element, program.element? subject = some element ∧ ¬ EndsAlone element ∧
    (¬ RunsOnce program element ∨ ComesAgain program element ∨ (LoopingScope element ∧
      ((Ends program (held program (instanceEntry program element)) ∨
          ∃ signal, Ends program (wake program (instanceEntry program element) signal)) ∨
        ∃ inner ∈ program.elements, ResumesTogether program inner ∧ Encompasses program element.header.id inner.header.id)))

/-- `group` is a Multi-Instance Scope around `subject` and not around `thrower`: it keeps `subject`'s records in a group,
whose handlers begin in a run of their own (`Kernel.Feature.Compensation.beginHandler`). -/
def GroupOf (program : Program) (thrower : Element) (subject group : ElementId) : Prop :=
  ∃ element scope, program.element? subject = some element ∧ Ancestor program element scope ∧ LoopingScope scope ∧
    (∀ around, Ancestor program thrower around → around.header.id ≠ scope.header.id) ∧ group = scope.header.id

/-- The records of `first` and `second` stand in one compensation run of `thrower`: the same groups hold both, and none may
complete twice in one closure, which would begin two runs beside each other. -/
def OneRun (program : Program) (thrower : Element) (first second : ElementId) : Prop :=
  (∀ group, GroupOf program thrower first group ↔ GroupOf program thrower second group) ∧
    ∀ group, GroupOf program thrower first group → ¬ CompletesTwice program group

/-- Paths lead both ways between two subjects of which no closure completes two, so completion orders their records. -/
def Alternate (program : Program) (first second : ElementId) : Prop :=
  (∃ element, program.element? first = some element ∧ EndsAlone element) ∧
    (∃ element, program.element? second = some element ∧ EndsAlone element) ∧
    TransitPath program first second ∧ TransitPath program second first

/-- Two subjects whose records `Kernel.Feature.Compensation.precedes` orders in every run of `thrower` (BPMN 2.0.2 §13.5.5),
which orders the records of one run only: one subject that never completes twice in one closure, ordered by completion; or
two whose records, or the groups that hold them, stand in one run and are ordered there: a path from one's boundary Events
to the other, whatever the completion, one that follows the other, or two that alternate. -/
def OrderedSubjects (program : Program) (thrower : Element) (first second : ElementId) : Prop :=
  (first = second ∧ OneRun program thrower first first ∧ ¬ CompletesTwice program first) ∨
    ∃ left right, (left = first ∨ GroupOf program thrower first left) ∧ (right = second ∨ GroupOf program thrower second right) ∧
      left ≠ right ∧ OneRun program thrower left right ∧
      (BoundaryLeads program left right ∨ BoundaryLeads program right left ∨
        Follows program left right ∨ Follows program right left ∨ Alternate program left right)

/-- Every pair of the two handlers' subjects is ordered in every run of `thrower`. -/
def Ordered (program : Program) (thrower left right : Element) : Prop :=
  ∀ first second, SubjectOf program left first → SubjectOf program right second → OrderedSubjects program thrower first second

/-- A parallel Sub-Process body's instance against another: what it runs from what its entry begins, or from what one
broadcast resumes, its completion under a completion condition removing the body, which alone holds them apart. -/
def instances (program : Program) (body : Element) (loop : MultiInstance) (ends : Prop) (account : Account) : Account :=
  ({ account with
    withdraws := fun region => account.withdraws region ∨
      (loop.completionCondition.isSome = true ∧ ends ∧ region = bodyRegion body) } : Account).twin program
    (· = body.header.id) fun _ => True

/-- A parallel task body's instance against another: its run's footprint, and what its completion makes beside and a
Call's entry begins in its called instance. -/
def taskInstances (program : Program) (body : Element) (loop : MultiInstance) : Account :=
  let beside := (held program { walk := stoppingAt none (AtOrAbove program body.header.id), lasts := Lasts program body.header.id
                                start := fun visit => LevelEntry program body visit ∨ Beyond program body visit }).account program
  instances program body loop True
    { beside with
      footprint := (· = runFootprint program body)
      withdraws := fun region => Unhandled program body region ∨ beside.withdraws region }

/-- A compensation handler's own run, without its trigger's resumption, which comes after every handler it races. The
records its subject kept stand in the context of the one run that begins it (`Kernel.Feature.Compensation.beginHandler`),
so no other handler finds them. -/
def handlerAccount (program : Program) (handler : Element) : Account :=
  let unit : WorkUnit := held program { walk := stoppingAt (some handler.header.id) (AtOrAbove program handler.header.id)
                                        start := (· = .enters handler), lasts := Lasts program handler.header.id }
  let begun := unit.account program
  let runs : Prop := ¬ AwaitsStimulus handler
  let uses (used : Use) : Prop :=
    Uses program (fun element => Acts program unit element ∨ (runs ∧ element = handler))
        (fun names => Writing program unit names ∨ (runs ∧ names = (runFootprint program handler).writes)) used ∧
      ∀ id subject, used.thing = .records id → SubjectOf program handler subject → ¬ Encompasses program subject id
  { begun with
    footprint := fun found => begun.footprint found ∨ (runs ∧ found = runFootprint program handler)
    withdraws := fun region => begun.withdraws region ∨ (runs ∧ Unhandled program handler region)
    opens := fun thing => begun.opens thing ∨ (runs ∧ ∃ id, thing = .records id ∧ Records program handler id)
    uses
    ends := fun thing => begun.ends thing ∨ (runs ∧ thing = .subscriptions handler.header.id ∧ handler.envelope?.isSome = true)
    exposed := fun id => (∃ element, element.header.id = id ∧ Exposes program unit element) ∨
      ∃ used, uses used ∧ used.thing.host = id }

/-! ## Blocks a Parallel join closes (#163)

KD4's widening, by the cold interpretation review of 2026-12-08: the branches of a block, and two resumptions anchored in
two of its regions, stop at the Parallel join that closes it, since that join orders what follows it after all of them.
`Closes` states the review's clauses over the least region sets: what a token from a region's first element reaches one
step around before it meets the origin or the join, which is what `Kernel.Admission.Flow.Level.closingJoin` searches. A
larger closed set would hold elements that no token of the region reaches, and through them one pair of anchors could lie
in distinct regions of two blocks with different joins, of which admission compares one. Over least sets the join is
unique (`Kernel.Laws.Admission.Flow.crossRegion_unique`). That a firing of the join consumes
exactly one activation's tokens, one per region, none foreign, is K5b's to prove, never a premise of P6, not proved here.
The firing may leave a descendant of that activation live, a Sub-Process of a region that ends beside the join, so
`Proofs.Concurrency.Ghost.Birth.Provenance`, which excludes that, is false of it (docs/kernel/k5b/PILOT-FINDINGS-LEDGER.md, PF14). -/

/-- A token at `first` may reach the element `target` one step around at a time without entering `stops`. -/
inductive Spread (program : Program) (stops : ElementId → Prop) (first : ElementId) : ElementId → Prop where
  | first : ¬ stops first → Spread program stops first first
  | step {middle target : ElementId} {flow : FlowId} : Spread program stops first middle →
      StepsAround program middle flow → program.target? flow = some target → ¬ stops target →
      Spread program stops first target

/-- `element` may send two tokens on at once: a Parallel or Inclusive Gateway with two or more outgoing flows, another
element with two or more onward flows, a boundary with two or more flows or one that does not interrupt and has an
outflow. -/
def EmitsTwo (program : Program) (element : Element) : Prop :=
  (∃ header payload, element.gateway? = some (header, payload) ∧ Forking payload.kind ∧ payload.outgoing.length ≥ 2) ∨
    (element.gateway? = none ∧ (onward program element).length ≥ 2) ∨
    ∃ envelope boundary, element.envelope? = some envelope ∧ boundary ∈ envelope.boundaries ∧
      ((boundary.interrupting = false ∧ boundary.outgoing ≠ []) ∨ boundary.outgoing.length ≥ 2)

/-- A token on `flow` may reach the element `join`. -/
def ReachesJoin (program : Program) (join : ElementId) (flow : FlowId) : Prop :=
  ∃ next, program.target? flow = some next ∧ (next = join ∨ Spread program (fun _ => False) next join)

/-- The sources of `flows`, each `none` where no flow of the program has its identifier. -/
def sourcesOf (program : Program) (flows : List FlowId) : List (Option ElementId) :=
  flows.map fun flow => (program.flows.find? (·.id == flow)).map (·.source)

/-- The Parallel join `join` closes the block `anchor` begins, with one region per element of `firsts` (KD4's clauses):
`anchor` is the origin, or for a boundary its host, and `outs` the flows it sends into the block; `entry` marks a
Scope's entry, whose one activation per scope occurrence needs no clause. Each region holds its first element and, of the
rest, what a token from there reaches before it meets `anchor` or the join (`Spread`), holds neither of the two, and
every step around from it stays in it or enters the join (single exit), so that stopping at the join alone would give the
same regions; the regions are disjoint, each holds the source of exactly one incoming flow of the join and the source of
each lies in exactly one (bijective exclusive feeding); no step from an element outside them enters them or the join,
except `anchor`'s along `outs` (single entry); no element of a region begins with its level, except for a Scope's entry
the entered children `firsts`, which the entry begins; every element of a region that may send two tokens sends at most
one flow reaching the join, or is the origin of a block closed inside the region and sends no other flow reaching the
join (one token per region); and the origin does not arrive twice (one activation). `depth` bounds the nesting of the
blocks the last clause names. -/
def ClosesAt (program : Program) (depth : Nat) (anchor : Element) (outs : List FlowId) (entry : Bool)
    (firsts : List ElementId) (joinId : ElementId) (regions : List (List ElementId)) : Prop :=
  match depth with
  | 0 => False
  | depth + 1 =>
    ∃ join header payload, join ∈ program.elements ∧ join.header.id = joinId ∧ join.gateway? = some (header, payload) ∧
      payload.kind = .parallel ∧ payload.incoming.length = firsts.length ∧ 2 ≤ firsts.length ∧
      regions.length = firsts.length ∧
      (∀ pair ∈ firsts.zip regions, pair.1 ≠ anchor.header.id ∧ pair.1 ≠ joinId ∧ pair.1 ∈ pair.2 ∧
        ∀ id ∈ pair.2, Spread program (· ∈ [anchor.header.id, joinId]) pair.1 id) ∧
      (∀ region ∈ regions, anchor.header.id ∉ region ∧ joinId ∉ region) ∧
      (∀ region ∈ regions, ∀ id ∈ region, ∀ flow target, StepsAround program id flow → program.target? flow = some target →
        target = joinId ∨ target ∈ region) ∧
      regions.Pairwise (fun first second => ∀ id ∈ first, id ∉ second) ∧
      (∀ source ∈ sourcesOf program payload.incoming, ∃ id, source = some id ∧ (regions.filter (·.contains id)).length = 1) ∧
      (∀ region ∈ regions, ((sourcesOf program payload.incoming).filter fun source => source.any region.contains).length = 1) ∧
      (∀ element ∈ program.elements, (∀ region ∈ regions, element.header.id ∉ region) → ∀ flow target,
        StepsAround program element.header.id flow → program.target? flow = some target →
        (target = joinId ∨ ∃ region ∈ regions, target ∈ region) → element.header.id = anchor.header.id ∧ flow ∈ outs) ∧
      (∀ region ∈ regions, ∀ id ∈ region, ∀ element, program.element? id = some element →
        ((entry = true ∧ id ∈ firsts) ∨ ¬ BegunOnEntry program element) ∧
        (EmitsTwo program element →
          (∀ first second, StepsAround program id first → StepsAround program id second →
            ReachesJoin program joinId first → ReachesJoin program joinId second → first = second) ∨
          ((∀ header payload, element.gateway? = some (header, payload) → Forking payload.kind) ∧
            ∃ inner nested, ClosesAt program depth element element.outgoing false
              (element.outgoing.filterMap program.target?) inner nested ∧ inner ∈ region ∧
              (∀ other ∈ nested, ∀ member ∈ other, member ∈ region) ∧
              ∀ flow, StepsAround program id flow → flow ∉ element.outgoing → ¬ ReachesJoin program joinId flow))) ∧
      (entry = false → ¬ ArrivesTwice program (fun _ => False) anchor)

/-- `ClosesAt` at some nesting depth. -/
def Closes (program : Program) (anchor : Element) (outs : List FlowId) (entry : Bool) (firsts : List ElementId)
    (join : ElementId) (regions : List (List ElementId)) : Prop :=
  ∃ depth, ClosesAt program depth anchor outs entry firsts join regions

/-- A split from `source` begins a block `join` closes with `regions`: a Parallel or Inclusive Gateway or another
element (`Forks`), or an interrupting boundary. -/
def SplitCloses (program : Program) (source join : ElementId) (regions : List (List ElementId)) : Prop :=
  (∃ element, program.element? source = some element ∧
    (∀ header payload, element.gateway? = some (header, payload) → Forking payload.kind) ∧
    Closes program element element.outgoing false (element.outgoing.filterMap program.target?) join regions) ∨
  (program.element? source = none ∧ ∃ host boundary, program.boundary? source = some (host, boundary) ∧
    boundary.interrupting = true ∧
    Closes program host boundary.outgoing false (boundary.outgoing.filterMap program.target?) join regions)

/-- The entry of the Scope `scope` begins a block `join` closes with `regions`, one per entered child. -/
def EntryCloses (program : Program) (scope : Element) (join : ElementId) (regions : List (List ElementId)) : Prop :=
  Closes program scope [] true ((program.enteredChildren scope.header.id).map (·.header.id)) join regions

/-- The anchor of the subscription `visit` resumes, or a Scope around it that it always runs in, is `id`. -/
def Place (program : Program) (visit : Visit) (id : ElementId) : Prop :=
  ∃ anchor, AnchorOf program visit anchor ∧
    (id = anchor.header.id ∨ (Within program anchor.header.id id ∧ AlwaysEncloses program id anchor.header.id))

/-- A block `join` closes holds the anchors of `left` and `right` in two distinct regions. -/
def CrossRegion (program : Program) (left right : Visit) (join : ElementId) : Prop :=
  ∃ regions, ((∃ source, SplitCloses program source join regions) ∨
      ∃ scope ∈ program.elements, EntryCloses program scope join regions) ∧
    ∃ first second : Nat, first ≠ second ∧ (∃ region, regions[first]? = some region ∧ ∃ id ∈ region, Place program left id) ∧
      (∃ region, regions[second]? = some region ∧ ∃ id ∈ region, Place program right id)

/-- `closing` names a Parallel join closing the block a split from `source` begins, or no join closes one. -/
def SplitClosing (program : Program) (source : ElementId) : Option ElementId → Prop
  | some join => ∃ regions, SplitCloses program source join regions
  | none => ∀ join regions, ¬ SplitCloses program source join regions

/-- `closing` names a Parallel join closing the block an entry of `scope` begins, or no join closes one. -/
def EntryClosing (program : Program) (scope : Element) : Option ElementId → Prop
  | some join => ∃ regions, EntryCloses program scope join regions
  | none => ∀ join regions, ¬ EntryCloses program scope join regions

/-- `closing` names the join of a block whose distinct regions hold the anchors of `left` and `right`, or no block does. -/
def Parted (program : Program) (left right : Visit) : Option ElementId → Prop
  | some join => CrossRegion program left right join
  | none => ∀ join, ¬ CrossRegion program left right join

/-- Two tokens may wait at `element` in one occurrence of its level: they arrive there twice (`ArrivesTwice`), but for the
regions of a block a Parallel join closes. -/
def WaitsTwice (program : Program) (element : Element) : Prop :=
  ArrivesTwice program (fun source => (∃ join regions, SplitCloses program source join regions) ∨
    ∃ scope join regions, program.element? source = some scope ∧ EntryCloses program scope join regions) element

/-- `subject` leaves at most one compensation record: no two of its occurrences are open at once (`RunsTwice`), neither
it nor a Scope around it loops or is reached again, and its process is the root process
(`Kernel.Admission.Flow.Occurrences.recordsOnce`). -/
def RecordsOnce (program : Program) (subject : Element) : Prop :=
  ¬ RunsTwice program subject ∧ (∃ top, Top program subject top ∧ program.inCalledProcess top.header.id = false) ∧
    ∀ scope, scope = subject ∨ Ancestor program subject scope → (scope.envelope?).bind (·.multiInstance) = none ∧
      ¬ Goes program scope.header.id scope.header.id ∧
      ∀ envelope boundary, scope.envelope? = some envelope → boundary ∈ envelope.boundaries →
        ¬ Goes program boundary.id scope.header.id

/-- A compensation handler whose one subject leaves at most one record, so its trigger begins it at most once. -/
def HandlesOnce (program : Program) (element : Element) : Prop :=
  Handler element ∧ ∃ subject, SubjectOf program element subject.header.id ∧
    program.element? subject.header.id = some subject ∧ RecordsOnce program subject ∧
    ∀ other, SubjectOf program element other → other = subject.header.id

/-- Two held occurrences of `element` may stand in one occurrence of its level though no two tokens reach it: it begins once
per record, or at each firing of its start (`Kernel.Admission.Flow.Occurrences.heldAgain`). -/
def HeldAgain (program : Program) (element : Element) : Prop :=
  (Handler element ∧ ¬ HandlesOnce program element) ∨ (EventSubProcess element ∧ ¬ Interrupts element ∧ ¬ Handler element)

/-- Two of what `visit` resumes may stand at one place, which nothing tells apart. Two tokens may wait at its catch or
host: a looping Activity's boundary hangs on its body and a Scope's Event Sub-Process start on the Scope, so only a catch and
a host that runs no loop wait twice there. Or it releases an element two of whose occurrences may be held (`HeldAgain`). -/
def TwiceThere (program : Program) (visit : Visit) : Prop :=
  ((∀ element, visit ≠ .enters element) ∧ ∃ anchor, AnchorOf program visit anchor ∧ WaitsTwice program anchor) ∨
    ∃ element, visit = .released element ∧ HeldAgain program element

/-! ## What may be held when a split fires -/

/-- The element a split from `source` fires at: the source itself, or a boundary's host. -/
def OriginOf (program : Program) (source : ElementId) (origin : Element) : Prop :=
  program.element? source = some origin ∨
    (program.element? source = none ∧ ∃ boundary, program.boundary? source = some (origin, boundary))

/-- An occurrence of `element` may be held (BPMN 2.0.2 §10.4.2) when a split from `source` fires, unless one level tells
them apart: `held` is or encloses the element, `fired` is or encloses the split's origin, both of that level, of which one
occurrence is open at a time, and no two of its tokens rest on the two at once (`Beside`). For `held` the same as `fired`
this needs the element itself there, since what `fired` encloses runs beside it, and no loop of it whose instances are
held one by one. No level tells them apart where a compensation handler is or holds either side: it runs beside its throw,
not in the level that declares it. What a branch begins itself it may
release without this (`Walked.releasesOwn`), and what the other begins reads the names its release does as it begins, so
a branch that writes one races with it already (`Kernel.Admission.Flow.Occurrences.heldBeside`). -/
def HeldBeside (program : Program) (source : ElementId) (element : Element) : Prop :=
  ¬ ∃ origin held fired, OriginOf program source origin ∧ (held = element ∨ Ancestor program element held) ∧
    (fired = origin ∨ Ancestor program origin fired) ∧ held ∈ program.siblings fired.header ∧
    (held.header.id = fired.header.id →
      held = element ∧ ¬ ((element.envelope?).bind (·.multiInstance) ≠ none ∧ Associated element)) ∧ ¬ LevelTwice program fired ∧
    ¬ Beside program (program.siblings fired.header) (.inl held.header.id) (.inl fired.header.id) ∧
    ∀ member, (member = element ∨ Ancestor program element member) ∨ (member = origin ∨ Ancestor program origin member) →
      ¬ Handler member

/-- The branch of a split from `source` that a token on `flow` runs, stopping at the join `closing` its block and releasing
only what may be held beside the split (`HeldBeside`). -/
def branch (program : Program) (source : ElementId) (closing : Option ElementId) (flow : FlowId) : WorkUnit :=
  { walk := stoppingAt closing fun id => ∃ origin, OriginOf program source origin ∧ Encloses program origin.header.id id
    start := fun visit => ∃ target, Targets program flow target ∧ visit = .enters target
    mayWait := HeldBeside program source
    lasts := fun id => ∃ origin, OriginOf program source origin ∧ Lasts program origin.header.id id }

/-- The path of a child an entry of `scope` begins, stopping at the join `closing` the entry's block. -/
def enteredChild (program : Program) (scope : ElementId) (closing : Option ElementId) (child : Element) : WorkUnit :=
  { walk := stoppingAt closing (AtOrAbove program scope), start := (· = .enters child), lasts := Lasts program scope }

/-! ## The mechanisms -/

/-- A source whose activation may leave on several flows: a Parallel or Inclusive Gateway, any other element, a
boundary Event. -/
def Forks (program : Program) (source : ElementId) : Prop :=
  program.element? source = none ∨ ∃ element, program.element? source = some element ∧
    (element.gateway? = none ∨ ∃ header payload, element.gateway? = some (header, payload) ∧ Forking payload.kind)

def Leaving (program : Program) (source : ElementId) (flow : FlowId) : Prop :=
  (∃ element, program.element? source = some element ∧ flow ∈ element.outgoing) ∨
    (program.element? source = none ∧
      ∃ host boundary, program.boundary? source = some (host, boundary) ∧ flow ∈ boundary.outgoing)

/-- Two paths one closure begins together, a split's branches or a Scope's entered children, and the resumptions each leaves
open to one Signal, which a later broadcast starts together in the order this closure opened them, each `held`. -/
inductive PathPair (program : Program) (own other : WorkUnit) : Account → Account → Prop where
  | paths : PathPair program own other ((held program own).account program) ((held program other).account program)
  | wakes (signal : SignalTrigger) :
      PathPair program own other (((wake program own signal).account program).startedBy (Taken program signal))
        (((wake program other signal).account program).startedBy (Taken program signal))

/-- A parallel body's instance against another, in the closure that begins them and in the one where a broadcast
resumes them. -/
inductive InstancePair (program : Program) (body : Element) (loop : MultiInstance) : Account → Account → Prop where
  | entered {account : Account} : body.scope?.isSome = true →
      account = instances program body loop (Ends program (held program (instanceEntry program body)))
        ((held program (instanceEntry program body)).account program) →
      InstancePair program body loop account account
  | woken {signal : SignalTrigger} {unit : WorkUnit} {account : Account} :
      body.scope?.isSome = true → unit = wake program (instanceEntry program body) signal →
      account = instances program body loop (Ends program unit) ((unit.account program).startedBy (Taken program signal)) →
      InstancePair program body loop account account
  | task : body.scope? = none → ¬ AwaitsStimulus body →
      InstancePair program body loop (taskInstances program body loop) (taskInstances program body loop)

/-- A Signal subscription a throw of `thrower` may resume (`SignalCaught`), unless closed while it runs. -/
def SignalWake (program : Program) (thrower : Element) (visit : Visit) : Prop :=
  SignalCaught program thrower visit ∧ ¬ ClosedAt program thrower visit

/-- The path of the resumption `visit` a throw of `thrower` makes, beside a unit the elements `other` always enclose. -/
def signalPath (program : Program) (thrower : Element) (visit : Visit) (other : ElementId → Prop)
    (join : Option ElementId := none) : Account :=
  ((pathBeside program visit other join).account program).startedBy (TakenBy program thrower)

/-- The units a Signal throw starts together: its continuation and each resumption whose first visit does not remove
it, two resumptions, each ascending below the Scopes and Calls it shares with the other unit (`pathBeside`) and, anchored in
distinct regions of a block, stopping at its join, and a resumption against a second open occurrence of its own
subscription, in another occurrence of a holder or at one anchor (`TwiceThere`). -/
inductive SignalPair (program : Program) (thrower : Element) : Account → Account → Prop where
  | continuation {visit : Visit} : SignalWake program thrower visit → ¬ Preempts program visit thrower →
      SignalPair program thrower
        (((continuationOf program thrower).account program).startedBy (TakenBy program thrower))
        (signalPath program thrower visit (AlwaysEncloses program · thrower.header.id))
  | resumed {visit other : Visit} {join : Option ElementId} : SignalWake program thrower visit →
      SignalWake program thrower other → visit ≠ other → Parted program visit other join →
      SignalPair program thrower (signalPath program thrower visit (AlwaysAround program other) join)
        (signalPath program thrower other (AlwaysAround program visit) join)
  | itself {visit : Visit} {holder : ElementId} : SignalWake program thrower visit → Holder program visit holder →
      SignalPair program thrower (itselfAt program (TakenBy program thrower) visit)
        (itselfAt program (TakenBy program thrower) visit)
  | together {visit : Visit} : SignalWake program thrower visit → TwiceThere program visit →
      SignalPair program thrower (itselfPath program (TakenBy program thrower) visit)
        (itselfPath program (TakenBy program thrower) visit)

/-- A catcher of a raise that does not interrupt the thrower: a non-interrupting boundary or Event Sub-Process. -/
def NonInterrupting : Visit → Prop
  | .fires boundary => boundary.interrupting = false
  | .enters element => ¬ Interrupts element
  | .completes _ => False
  | .passes _ => False
  | .released _ => False

/-- What a writer's run writes. -/
def Written (program : Program) (writer : Element) : NameSet := (runFootprint program writer).writes

/-- What `element`'s completion queues by signal, beside the tokens of its own way on: what it makes beside it
(`Beyond`) and a loop's next instance or its body's finish, read as the loop running again
(`Kernel.Admission.Flow.queuedBeside`). -/
def QueuedBeside (program : Program) (element : Element) (visit : Visit) : Prop :=
  Beyond program element visit ∨ ((element.envelope?).bind (·.multiInstance) ≠ none ∧ visit = .enters element)

/-- What runs after `element` completes: what the completion queues by signal (`QueuedBeside`) and the tokens of its own
way on, or with `signals` the former alone; a loop's tokens leave it only once its finish, a signal, has run, so they
follow either way. A handler that runs at most once (`HandlesOnce`) is neither run nor completed again
(`Kernel.Admission.Flow.Concurrency.resumption`). -/
def resumptionOf (program : Program) (element : Element) (signals : Bool) : WorkUnit :=
  let walk : Walk :=
    { stop := fun other => (HandlesOnce program element ∧ other.header.id = element.header.id) ∨ AwaitsStimulus other
      ascends := true
      ascendsInto := fun id => HandlesOnce program element → id ≠ element.header.id }
  { walk
    start := fun visit => QueuedBeside program element visit ∨
      ((signals = false ∨ (element.envelope?).bind (·.multiInstance) ≠ none) ∧ OnwardVisit program walk element visit) }

/-- The path a writing boundary's firing starts, ascending like a continuation. -/
def boundaryPath (program : Program) (boundary : Boundary) : WorkUnit :=
  { walk := continuationWalk,
    start := fun visit => ∃ flow target, flow ∈ boundary.outgoing ∧ Targets program flow target ∧ visit = .enters target }


/-- A release whose element cannot hold while `writer` runs, so no wake of the writer's write: its anchor's solitary
level holds its one token elsewhere (`ClosedAt`), or the writer runs inside the element's one occurrence, which holds no
looping instance apart from its body. -/
def ClosedRelease (program : Program) (writer : Element) (visit : Visit) : Prop :=
  ∃ element, visit = .released element ∧ (ClosedAt program writer visit ∨
    (Solitary program element ∧ ¬ ((element.envelope?).bind (·.multiInstance) ≠ none ∧ Associated element) ∧
      Ancestor program writer element))

/-- At most one occurrence of `element` is held at a time, and while it is nothing in it or on it is open: it does not
begin twice (`BeginsTwice`), and it holds no looping instance apart from its body, whose boundaries are armed while an
instance is held. -/
def HoldsAlone (program : Program) (element : Element) : Prop :=
  ¬ BeginsTwice program element ∧ ¬ ((element.envelope?).bind (·.multiInstance) ≠ none ∧ Associated element)

/-- The release of a held element that holds alone (`HoldsAlone`) beside a wake hanging at it, or inside it wherever it runs
(`AlwaysEncloses`): a held occurrence has armed no boundary and entered no interior, which its release does (BPMN 2.0.2
§10.4.2). -/
def ReleasedAround (program : Program) (visit other : Visit) : Prop :=
  ∃ held anchor, visit = .released held ∧ HoldsAlone program held ∧ AnchorOf program other anchor ∧
    (anchor.header.id = held.header.id ∨
      (Ancestor program anchor held ∧ AlwaysEncloses program held.header.id anchor.header.id))

/-- Two wakes that can never be pending together, so that no write wakes both, whatever names it writes: either's
anchor, which holds its level's token while it is pending, closes the other (`ClosedAt`), an Event Sub-Process start
holding no token; or one is a release beside a wake at or inside its held element (`ReleasedAround`). -/
def PendingApart (program : Program) (left right : Visit) : Prop :=
  (∃ anchor, (∀ element, left ≠ .enters element) ∧ AnchorOf program left anchor ∧ ClosedAt program anchor right) ∨
  (∃ anchor, (∀ element, right ≠ .enters element) ∧ AnchorOf program right anchor ∧ ClosedAt program anchor left) ∨
  ReleasedAround program left right ∨ ReleasedAround program right left

theorem PendingApart.symm {program : Program} {left right : Visit} (apart : PendingApart program left right) :
    PendingApart program right left := by
  rcases apart with closes | closes | around | around
  · exact .inr (.inl closes)
  · exact .inl closes
  · exact .inr (.inr (.inr around))
  · exact .inr (.inr (.inl around))

/-- The path of the wake `visit` of a write of `writer`, beside what the writer's run goes on with. -/
def wakePath (program : Program) (writer : Element) (visit : Visit) : Account :=
  (pathBeside program visit (AlwaysEncloses program · writer.header.id)).account program

/-- The units one write wakes together (`Kernel.Feature.Subscriptions.offerWrites` and the releases queued after its
firings): what follows the writer's completion (`resumptionOf`) against each wake its write may cause (`WriteWakes`) that
is no release closed at the writer, what it queues by signal alone against one whose first visit removes it, an Event Sub-Process's entered children against each wake that does not remove it, a
writing boundary's path against the wakes its write may cause, and the wakes the writer holds (`Owns`) against every
other wake some write may cause in another contest that may be pending beside it (`PendingApart`), two anchored in
distinct regions of a block stopping at its join (`Parted`), and against a second open occurrence of themselves. -/
inductive WritePair (program : Program) (writer : Element) : Account → Account → Prop where
  | continuation {visit : Visit} :
      ((Written program writer).names ≠ [] ∨ (Written program writer).all = true) →
      WriteWakes program (Written program writer) visit → ¬ ClosedRelease program writer visit →
      ¬ Preempts program visit writer →
      WritePair program writer ((resumptionOf program writer false).account program) (wakePath program writer visit)
  | signals {visit : Visit} :
      ((Written program writer).names ≠ [] ∨ (Written program writer).all = true) →
      WriteWakes program (Written program writer) visit → ¬ ClosedRelease program writer visit →
      Preempts program visit writer →
      WritePair program writer ((resumptionOf program writer true).account program) (wakePath program writer visit)
  | inside {visit : Visit} {header : Header} {payload : ScopePayload} {subscription : Subscription} :
      ((Written program writer).names ≠ [] ∨ (Written program writer).all = true) →
      WriteWakes program (Written program writer) visit → ¬ ClosedRelease program writer visit →
      ¬ Preempts program visit writer → writer.scope? = some (header, payload) →
      payload.kind.start? = some subscription →
      WritePair program writer ((held program (enteredFrom program header.id)).account program) (wakePath program writer visit)
  | fired {envelope : Envelope} {boundary : Boundary} {visit : Visit} : writer.envelope? = some envelope →
      boundary ∈ envelope.boundaries → catchWrites boundary.subscription ≠ [] →
      WriteWakes program { names := catchWrites boundary.subscription } visit → ¬ ClosedRelease program writer visit →
      WritePair program writer ((boundaryPath program boundary).account program) (wakePath program writer visit)
  | itself {visit : Visit} {holder : ElementId} : Owns program writer visit → Holder program visit holder →
      WritePair program writer (itselfAt program (fun _ => False) visit) (itselfAt program (fun _ => False) visit)
  | together {visit : Visit} : Owns program writer visit → TwiceThere program visit →
      WritePair program writer (itselfPath program (fun _ => False) visit) (itselfPath program (fun _ => False) visit)
  | rivals {visit other : Visit} {join : Option ElementId} : Owns program writer visit → Wakeable program other →
      Together program visit other → ¬ PendingApart program visit other → Parted program visit other join →
      WritePair program writer ((pathBeside program visit (AlwaysAround program other) join).account program)
        ((pathBeside program other (AlwaysAround program visit) join).account program)

/-- What the entry of `element` begins beside its arming: what begins with the level it opens, a root start Event itself. -/
inductive Opening (program : Program) (element : Element) : Element → Prop where
  | level {child : Element} : LevelBegins program element child → Opening program element child
  | root : RootStart program element → Opening program element element

/-- An arming's firing whose first visit removes everything the entry begins, or the element when it begins nothing,
before any of its tokens moves. Of the one entry that armed it: another instance of a loop keeps its own children, which
`InstancePair` pairs with the firing. -/
def Clears (program : Program) (element : Element) (visit : Visit) : Prop :=
  ∃ region, FirstWithdrawal program visit region ∧
    (∀ begun, Opening program element begun → Removes program region begun.header.id) ∧
    ((∀ begun, ¬ Opening program element begun) → Removes program region element.header.id)

/-- The run of `element` a firing of one of its boundaries stands beside: what its entry begins, its own completion when
it begins nothing and does not wait or may run no instance, and what follows below the Scopes and Calls enclosing it, which
end only after both. -/
def runOf (program : Program) (element : Element) : WorkUnit :=
  held program { walk := stoppingAt none (Encloses program element.header.id), lasts := Lasts program element.header.id
                 start := fun visit => (∃ child, Opening program element child ∧ visit = .enters child) ∨
                   ((RunsThrough element ∨ (¬ AwaitsStimulus element ∧ ∀ child, ¬ Opening program element child)) ∧
                     visit = .completes element) }

/-- What an arming's firing stands beside: a boundary, outside the element, its whole run (`runOf`); a start in the
level the entry opens, what begins there. -/
def armedBeside (program : Program) (element : Element) : Visit → WorkUnit
  | .fires _ => runOf program element
  | _ => held program { walk := stoppingAt none (AtOrAbove program element.header.id), lasts := Lasts program element.header.id
                        start := fun begun => ∃ child, Opening program element child ∧ begun = .enters child }

/-- The elements enclosing what an arming's firing stands beside (`armedBeside`): the element's own, or those of what its
entry begins. -/
def ArmedAround (program : Program) (element : Element) : Visit → ElementId → Prop
  | .fires _, id => Encloses program element.header.id id
  | _, id => (∃ child, Opening program element child ∧ Encloses program child.header.id id) ∨
      ((∀ child, ¬ Opening program element child) ∧ Encloses program element.header.id id)

/-- The units an arming starts together: each firing against what it stands beside (`armedBeside`) unless it clears it, and two
firings in distinct contests, two anchored in distinct regions of a block stopping at its join (`Parted`). -/
inductive ArmPair (program : Program) (element : Element) : Account → Account → Prop where
  | entry {visit : Visit} : Armed program element visit → ¬ Clears program element visit →
      ArmPair program element ((pathOf program visit (ArmedAround program element visit)).account program)
        ((armedBeside program element visit).account program)
  | rivals {visit other : Visit} {join : Option ElementId} : Armed program element visit → Armed program element other →
      visit ≠ other → ¬ Contested program visit other → Parted program visit other join →
      ArmPair program element ((pathBeside program visit (AlwaysAround program other) join).account program)
        ((pathBeside program other (AlwaysAround program visit) join).account program)

/-- A Parallel join, which under `orderInvariant` parks every arrival and fires only when offered
(`Kernel.Feature.Flow.parksOnly`). -/
def ParallelJoin (element : Element) : Prop :=
  ∃ header payload, element.gateway? = some (header, payload) ∧ payload.kind = .parallel ∧ payload.incoming.length ≥ 2

/-- An Inclusive join is no Parallel one. -/
theorem inclusive_not_parallel {join : Element} (inclusive : InclusiveJoin join) : ¬ ParallelJoin join := by
  rintro ⟨_, _, gateway, ⟨parallel, _⟩⟩
  obtain ⟨_, _, _, ⟨_, gateway', kind, _⟩⟩ := inclusive
  rw [gateway] at gateway'
  cases gateway'
  rw [parallel] at kind
  cases kind

/-- An element telling apart two parked occurrences of the join `join`: the Scope it lies in, or at a called process's
level a Call of it, when that holder loops or is not solitary. -/
def JoinHolder (program : Program) (join : Element) (holder : ElementId) : Prop :=
  ∃ around, ((join.header.parent = some around.header.id ∧ program.element? around.header.id = some around) ∨
      (join.header.parent = none ∧ ∃ process, program.processOf join.header = some process ∧ around ∈ program.elements ∧
        Calls program around process)) ∧
    ((around.envelope?).bind (·.multiInstance) ≠ none ∨ ¬ Solitary program around) ∧ holder = around.header.id

/-- What follows the Inclusive join `join` against a second occurrence of it parked in another occurrence of a holder. -/
def joinAgain (program : Program) (join : Element) : Account :=
  ((pathOf program (.completes join) (Encloses program join.header.id)).account program).twin program
    (JoinHolder program join) (HeldTwice program)

/-- Two units of work one closure may hold together, in an order no input states, indexed by the mechanism that queues
them (`QueuingMechanism`, whose list admission's checks iterate too), one constructor per mechanism and three for
`rejoined`. P6's provenance lemma, that two items queued together at a reachable closure state lie in distinct units of
one case, has exactly these cases; the mechanisms that make a level hold two tokens at once (`ConcurrentLevel`,
`Kernel.Admission.Flow.Occurrences.concurrentLevel`) must agree with them. -/
inductive Concurrent (program : Program) : QueuingMechanism → Account → Account → Prop where
  /-- A split's branches: BPMN 2.0.2 §13.3.1 and Table 13.1 let them interleave in any order, up to the Parallel join
  closing their block, which orders them before what follows it (#163); `flow.concurrentWrite` and
  `flow.concurrentInterference` (`Kernel.Admission.Flow.Concurrency.concurrentBranches`). -/
  | split {flow : Flow} {other : FlowId} {join : Option ElementId} {left right : Account} : flow ∈ program.flows →
      Forks program flow.source → Leaving program flow.source other → other ≠ flow.id →
      SplitClosing program flow.source join →
      PathPair program (branch program flow.source join flow.id) (branch program flow.source join other) left right →
      Concurrent program .split left right
  /-- The children a Scope's entry begins together, without a start Event its implicitly begun ones: §13.3.4 begins
  them all, in no order (P1 census, G1), each to the Parallel join closing the entry's block (#163);
  `flow.concurrentWrite` and `flow.concurrentInterference` (`Kernel.Admission.Flow.Concurrency.implicitFanOut`). -/
  | entered {scope first second : Element} {header : Header} {payload : ScopePayload} {join : Option ElementId}
      {left right : Account} :
      scope ∈ program.elements → scope.scope? = some (header, payload) → EnteredChildren program header.id first →
      EnteredChildren program header.id second → first.header.id ≠ second.header.id → EntryClosing program scope join →
      PathPair program (enteredChild program header.id join first) (enteredChild program header.id join second) left right →
      Concurrent program .entered left right
  /-- A parallel Multi-Instance body's instances: §13.3.7 orders them not at all, completion included;
  `multiInstance.concurrentInstances` (`Kernel.Admission.MultiInstance.concurrentInstances`). -/
  | instances {body : Element} {loop : MultiInstance} {left right : Account} : body ∈ program.elements →
      Loop body loop → loop.mode = .parallel → InstancePair program body loop left right →
      Concurrent program .instances left right
  /-- A Signal throw's firings beside its continuation: §10.5.1, a Signal reaches every catcher;
  `flow.concurrentWrite` and `flow.concurrentInterference` (`Kernel.Admission.Flow.Concurrency.signalFanOut`). -/
  | signalled {thrower : Element} {left right : Account} : thrower ∈ program.elements → SignalThrow thrower →
      SignalPair program thrower left right → Concurrent program .signalled left right
  /-- An Escalation throw's continuation beside its non-interrupting catchers: §10.5.1, the thrower goes on;
  `flow.concurrentWrite` and `flow.concurrentInterference` (`Kernel.Admission.Flow.Concurrency.escalationFanOut`). -/
  | escalated {thrower : Element} {visit : Visit} : thrower ∈ program.elements → Escalates thrower →
      Catcher program thrower visit → NonInterrupting visit →
      Concurrent program .escalated ((continuationOf program thrower).account program)
        ((pathOf program visit (Encloses program thrower.header.id)).account program)
  /-- What one write wakes: the Conditional firings it offers, in evaluation order (Tables 10.89, 10.90; CIB-EXT-0035),
  a contest's members ranked by the input (CIB-LIM-0053), and the releases of held occurrences queued after them
  (§10.4.2); `flow.concurrentWrite` and `flow.concurrentInterference` (`Kernel.Admission.Flow.Concurrency.writeFanOut`). -/
  | writes {writer : Element} {left right : Account} : writer ∈ program.elements → WritePair program writer left right →
      Concurrent program .writes left right
  /-- The handler runs one Compensation throw or Cancel End begins together, in declaration order, two handlers' or one's,
  which runs once per record (§13.5.5), unless their subjects are ordered in every run; `flow.concurrentWrite` and
  `flow.concurrentInterference` (`Kernel.Admission.Flow.Concurrency.compensationFanOut`). -/
  | compensating {thrower first second : Element} : thrower ∈ program.elements → Compensates program thrower →
      HandlersOf program thrower first → HandlersOf program thrower second → ¬ Ordered program thrower first second →
      Concurrent program .compensating (handlerAccount program first) (handlerAccount program second)
  /-- The Conditional items one arming finds true, beside the work the entry that armed them begins and beside each
  other: §13.4.4 gives simultaneous triggers no order (P1 census, G2); `flow.concurrentWrite` and
  `flow.concurrentInterference` (`Kernel.Admission.Flow.Concurrency.armingFanOut`). -/
  | armed {element : Element} {left right : Account} : element ∈ program.elements → ArmPair program element left right →
      Concurrent program .armed left right
  /-- The continuations of an Inclusive join and another Inclusive or a Parallel join one round fires (`Step.readyJoins`),
  enabled together: Table 13.3 activates an Inclusive join by the state, giving it and a join activated at once no
  order (P1 census, G4); `flow.concurrentWrite` and `flow.concurrentInterference`
  (`Kernel.Admission.Flow.Concurrency.rejoinFanOut`). -/
  | rejoined {first second : Element} : first ∈ program.elements → second ∈ program.elements → InclusiveJoin first →
      (InclusiveJoin second ∨ ParallelJoin second) → first.header.id ≠ second.header.id →
      Concurrent program .rejoined ((continuationOf program first).account program)
        ((continuationOf program second).account program)
  /-- The continuations of two Parallel joins one round fires, where both may be held at once (`HeldBeside`), stopping at
  the join closing a block that parts them. The fan-out their last arrivals part at does not always pair them: two
  resumptions in distinct regions of a block stop at its join, and what one completes elsewhere may fill the other. -/
  | rejoinedBeside {first second : Element} {join : Option ElementId} : first ∈ program.elements →
      second ∈ program.elements → ParallelJoin first → ParallelJoin second → first.header.id ≠ second.header.id →
      HeldBeside program first.header.id second → Parted program (.completes first) (.completes second) join →
      Concurrent program .rejoined
        ((pathBeside program (.completes first) (AlwaysAround program (.completes second)) join).account program)
        ((pathBeside program (.completes second) (AlwaysAround program (.completes first)) join).account program)
  /-- Two occurrences of one Inclusive join that two occurrences of its holder park at once (`JoinHolder`). -/
  | rejoinedItself {join : Element} {holder : ElementId} : join ∈ program.elements → InclusiveJoin join →
      JoinHolder program join holder → Concurrent program .rejoined (joinAgain program join) (joinAgain program join)

/-- `visit` fires a boundary of the looping `element` that leaves it standing: the finish the last instance queues beside
the firing completes the body, which ends the boundary (BPMN 2.0.2 §13.3.2, §13.3.7), so their order decides whether the
boundary's path runs. -/
def FinishDisarms (element : Element) (visit : Visit) : Prop :=
  (element.envelope?).bind (·.multiInstance) ≠ none ∧ ∃ envelope boundary, element.envelope? = some envelope ∧
    boundary ∈ envelope.boundaries ∧ boundary.interrupting = false ∧ visit = .fires boundary

/-- The start Event `start` of the root stands its `asyncBefore` as a job, so the Conditional starts of its level are open
and unevaluated until the job runs (`Kernel.Step.openInstance`), and a write of any name may fire one meanwhile. -/
def DefersArming (program : Program) (start : Element) : Prop :=
  (program.standingStart? start.header.id).isSome = true

/-- P6's order-invariance premise: no two units one closure may hold together race on a name, act on each other's work or
act on one standing thing in a way their order decides, so the order `Step.settle` runs them in is immaterial. An Error
no catcher takes ends every unit (Table 10.88), which `Unhandled` counts as removing the whole instance. Nor does one
Signal throw resume both an interrupting Event Sub-Process and a boundary its entry withdraws (`WithdrawsBoundary`),
whose firing their order decides and which no account records; nor does a loop's completion write fire a boundary its
own finish disarms (`FinishDisarms`), where neither unit holds the write; and no root start leaves a Conditional it arms
unevaluated behind its job (`DefersArming`), where `WriteWakes` would miss the writes that fire it. An admitted program is `Apart`
(`Laws.AdmissionRegistry.apart_of_admit`). -/
def Apart (program : Program) : Prop :=
  (∀ mechanism ∈ QueuingMechanism.all, ∀ left right, Concurrent program mechanism left right →
    ¬ Races left right ∧ ¬ Interferes program left right ∧ ¬ Interferes program right left) ∧
  (∀ thrower ∈ program.elements, SignalThrow thrower → ∀ visit other, SignalWake program thrower visit →
    SignalWake program thrower other → ¬ WithdrawsBoundary program visit other) ∧
  (∀ writer ∈ program.elements, ∀ visit, ((Written program writer).names ≠ [] ∨ (Written program writer).all = true) →
    WriteWakes program (Written program writer) visit → ¬ FinishDisarms writer visit) ∧
  ∀ start ∈ program.elements, DefersArming program start → ∀ visit, ¬ Armed program start visit

theorem mechanism_mem_all (mechanism : QueuingMechanism) : mechanism ∈ QueuingMechanism.all := by
  cases mechanism <;> simp [QueuingMechanism.all]

/-! ## Non-vacuity

A program holding nothing is `Apart`, so the premise is no `False`. A split whose two branches each begin an element
they run through, the two runs racing on a name, is not `Apart`: two plain Tasks behind a Parallel fork, both with an
output to `x`, are an instance once `Laws.IL` states the values of the IL queries the hypotheses name. Nor is a
handler serving two unordered subjects whose run races itself, the shape of #155's witness: a Parallel fork into two
User Tasks naming one handler that reads and writes `x`, before a Compensation throw. -/

def quiet : Program :=
  { identity := { processId := "quiet", sourceSha256 := "", profile := "" }, elements := [], flows := [] }

theorem quiet_apart : Apart quiet := by
  refine ⟨fun _ _ left right concurrent => ?_, fun _ member => by simp [quiet] at member, fun _ member => by simp [quiet] at member,
    fun _ member => by simp [quiet] at member⟩
  exfalso
  cases concurrent with
  | split member => simp [quiet] at member
  | entered member => simp [quiet] at member
  | instances member => simp [quiet] at member
  | signalled member => simp [quiet] at member
  | escalated member => simp [quiet] at member
  | writes member => simp [quiet] at member
  | compensating member => simp [quiet] at member
  | armed member => simp [quiet] at member
  | rejoined member => simp [quiet] at member
  | rejoinedBeside member => simp [quiet] at member
  | rejoinedItself member => simp [quiet] at member

theorem split_race_not_apart {program : Program} {flow : Flow} {other : FlowId} {left right : Element}
    (member : flow ∈ program.flows) (forks : Forks program flow.source) (leaving : Leaving program flow.source other)
    (distinct : other ≠ flow.id) {join : Option ElementId} (closing : SplitClosing program flow.source join)
    (toLeft : Targets program flow.id left) (toRight : Targets program other right)
    (runsLeft : ¬ Stops (branch program flow.source join flow.id).walk left)
    (runsRight : ¬ Stops (branch program flow.source join other).walk right)
    (race : (runFootprint program left).races (runFootprint program right) = true) : ¬ Apart program := fun apart =>
  (apart.1 _ (mechanism_mem_all _) _ _ (.split member forks leaving distinct closing .paths)).1
    ⟨_, _, ⟨.enters left, [], .start ⟨left, toLeft, rfl⟩, .inl (.inr ⟨runsLeft, rfl⟩)⟩,
      ⟨.enters right, [], .start ⟨right, toRight, rfl⟩, .inl (.inr ⟨runsRight, rfl⟩)⟩, race⟩

/-- One Signal throw resuming an interrupting Event Sub-Process and a boundary of the Sub-Process it lies in is not
`Apart` (CIB-INT-0044), the shape of #100's witness: a throw inside a Sub-Process whose Signal boundary does not
interrupt, beside an interrupting Signal Event Sub-Process in it. -/
theorem withdrawn_boundary_not_apart {program : Program} {thrower started host : Element} {boundary : Boundary}
    {record : Boundary} (member : thrower ∈ program.elements) (signals : SignalThrow thrower)
    (enters : SignalWake program thrower (.enters started)) (fires : SignalWake program thrower (.fires boundary))
    (interrupts : Interrupts started) (hosted : program.boundary? boundary.id = some (host, record))
    (inside : started.header.parent = some host.header.id) (single : (host.envelope?).bind (·.multiInstance) = none) :
    ¬ Apart program := fun apart =>
  apart.2.1 thrower member signals _ _ enters fires ⟨interrupts, host, record, hosted, inside, single⟩

/-- An Event Sub-Process withdraws only a boundary: a boundary's firing withdraws nothing by it. -/
theorem fires_withdraws_nothing {program : Program} {boundary : Boundary} {other : Visit} :
    ¬ WithdrawsBoundary program (.fires boundary) other := fun withdraws => by cases other <;> exact withdraws

/-- Two Conditional resumptions of which each prevents the other are one contest, which `Together` does not hold. -/
theorem prevented_contested {program : Program} {left right : Visit} (one : Prevents program left right) (other : Prevents program right left) :
    Contested program left right ∧ ¬ Together program left right :=
  ⟨.inl ⟨one, .inl other⟩, fun together => together.2 (.inl ⟨one, .inl other⟩)⟩

theorem shared_handler_not_apart {program : Program} {thrower handler : Element}
    (member : thrower ∈ program.elements) (compensates : Compensates program thrower) (handles : HandlersOf program thrower handler)
    (unordered : ¬ Ordered program thrower handler handler) (runs : ¬ AwaitsStimulus handler)
    (race : (runFootprint program handler).races (runFootprint program handler) = true) : ¬ Apart program := fun apart =>
  (apart.1 _ (mechanism_mem_all _) _ _ (.compensating member compensates handles handles unordered)).1 ⟨_, _, .inr ⟨runs, rfl⟩, .inr ⟨runs, rfl⟩, race⟩

end Kernel.Laws.Flow
