module

public import Kernel.IL.Paths
public import Kernel.Laws.Flow.Walk

/-! # Laws of flow: the units one closure holds together, and when their order is immaterial

P6's order-invariance premise ([PLAN, P6](../../../docs/PLAN.md#proof-wave)) as a declarative IL condition: `Apart`.
`Concurrent` relates the accounts (`Kernel.Laws.Flow.Walk`) of two units of work one closure may hold together, indexed
by the mechanism that queues more than one work item (`Kernel.QueuingMechanism`, the list admission's checks iterate
too), and `Apart` holds of a program when no two such units of any mechanism race on a name or act on each other's
work. Under `BranchSchedule.orderInvariant` admission enforces it with
`flow.concurrentWrite`, `flow.concurrentInterference` and `multiInstance.concurrentInstances`
(`Kernel.Admission.Flow.Concurrency`); that it does stays scenario evidence, since a law may not name the admission
evaluator. Where admission excludes a pair (`ClosedAt`, `Preempts`, `Contested`, `Ordered`), so does `Concurrent`.
Nothing executable imports this module.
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

/-- A resumption's first visit removes `element` with the level its token goes on in: the removal reaches `element`
and is no interruption of `element` itself, whose outflow lies outside it. -/
def Preempts (program : Program) (visit : Visit) (element : Element) : Prop :=
  ∃ region, FirstWithdrawal program visit region ∧ region.root ≠ some element.header.id ∧
    Removes program region element.header.id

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

/-- Two Conditional resumptions are one contest, whose order the input's ranking states (CIB-LIM-0053): one's first
visit removes the other's anchor or withdraws its boundary (`WithdrawsBoundary`), or both are arms of one Event-Based
Gateway. -/
def Contested (program : Program) (left right : Visit) : Prop :=
  (∃ region anchor, FirstWithdrawal program left region ∧ AnchorOf program right anchor ∧
    Removes program region anchor.header.id) ∨
  (∃ region anchor, FirstWithdrawal program right region ∧ AnchorOf program left anchor ∧
    Removes program region anchor.header.id) ∨
  WithdrawsBoundary program left right ∨ WithdrawsBoundary program right left ∨
  ∃ id gateway, Anchors program left id ∧ Anchors program right id ∧ program.element? id = some gateway ∧
    WaitsGateway gateway

/-- Two wakes one write may cause together, in distinct contests: one write signal may write several names, a variable
command's or a completion's outputs, so no read filter applies (#211). -/
def Together (program : Program) (left right : Visit) : Prop :=
  left ≠ right ∧ ¬ Contested program left right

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
root process (`Kernel.Admission.Flow.Concurrency.runsOnce`). -/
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

/-- Every record of `first` precedes a later one of `second` and a record of `first` after one of `second` is ordered
too or cannot exist: a path leads from `first` to `second`, and either one leads back, so the order of completion
(`Laws.Compensation.CompletedBefore`) orders the pair the same way, or `first` runs once along one token's path and no
way out of `second` returns to it. Two records of one closure are ordered by the program's structure
(`Kernel.structurallyBefore`), which admission holds to the closure's own order wherever such a dependency needs it
(`compensation.unorderedDependency`). -/
def Follows (program : Program) (first second : ElementId) : Prop :=
  TransitPath program first second ∧
    (TransitPath program second first ∨
      (¬ Goes program second first ∧ ∃ element, program.element? first = some element ∧ RunsOnce program element))

/-! ## Units -/

/-- A unit's walk: to its next wait, through every Parallel and Inclusive join (#162), so the work after a join two
units reach counts in both, the restriction `flow.concurrentWrite` states; only the pairs of a block stop at the join
closing it (`stoppingAt`, #163). -/
def branchWalk : Walk := { stop := AwaitsStimulus, ascends := false }
def continuationWalk : Walk := { stop := AwaitsStimulus, ascends := true }

/-- A branch's path from `begun`, stopping where it waits. -/
def pathFrom (begun : Visit → Prop) : WorkUnit := { walk := branchWalk, start := begun }

/-- The resumptions of the subscriptions `unit` leaves open, which one broadcast starts together. -/
def wake (program : Program) (unit : WorkUnit) : WorkUnit := { walk := unit.walk, start := Wakes program unit }

/-- What a token leaving `element` runs next, ascending: a token that ends its Scope goes on with the Scope's
completion, since `Step.settle` completes an idle scope only after every signal and token. -/
def continuationOf (program : Program) (element : Element) : WorkUnit :=
  { walk := continuationWalk, start := OnwardVisit program continuationWalk element }

/-- What an occurrence of the Scope `scope` begins on entry. -/
def enteredFrom (program : Program) (scope : ElementId) (walk : Walk) : WorkUnit :=
  { walk, start := fun visit => ∃ child, EnteredChildren program scope child ∧ visit = .enters child }

/-- A token leaving `source`, or one of its boundary Events, may reach the element `id`, or `source` is it. -/
def Arrives (program : Program) (source : Element) (id : ElementId) : Prop :=
  source.header.id = id ∨ Goes program source.header.id id ∨
    ∃ envelope boundary, source.envelope? = some envelope ∧ boundary ∈ envelope.boundaries ∧ Goes program boundary.id id

/-- `flow` leads to the element `id`. -/
def LeadsTo (program : Program) (flow : FlowId) (id : ElementId) : Prop :=
  ∃ target, Targets program flow target ∧ Arrives program target id

/-- Two tokens may arrive at `element` within one occurrence of its level: two flows of one split, a boundary that does
not interrupt, a boundary's two flows, or two of the level's starts or implicitly begun children lead to it
(`Kernel.Admission.Flow.Concurrency.arrivesTwice`). -/
def ArrivesTwice (program : Program) (element : Element) : Prop :=
  let level := program.siblings element.header
  let begun (child : Element) : Prop :=
    child.start?.isSome = true ∨ (level.any (·.start?.isSome) = false ∧ child.beginsImplicitly = true)
  (∃ first ∈ level, ∃ second ∈ level, first.header.id ≠ second.header.id ∧ begun first ∧ begun second ∧
      Arrives program first element.header.id ∧ Arrives program second element.header.id) ∨
    ∃ other ∈ level,
      ((∀ header payload, other.gateway? = some (header, payload) → Forking payload.kind) ∧
        ∃ first ∈ other.outgoing, ∃ second ∈ other.outgoing, first ≠ second ∧
          LeadsTo program first element.header.id ∧ LeadsTo program second element.header.id) ∨
      ∃ envelope boundary, other.envelope? = some envelope ∧ boundary ∈ envelope.boundaries ∧
        ((boundary.interrupting = false ∧ ∃ flow ∈ boundary.outgoing, LeadsTo program flow element.header.id) ∨
          ∃ first ∈ boundary.outgoing, ∃ second ∈ boundary.outgoing, first ≠ second ∧
            LeadsTo program first element.header.id ∧ LeadsTo program second element.header.id)

/-- Two occurrences of `element` may be open at once (`Kernel.Admission.Flow.Concurrency.runsTwice`): a parallel
loop's instances, a compensation handler, an Event Sub-Process that does not interrupt, two tokens arriving in one
occurrence of its level, or that level open twice, its Scope's or a called process's with two Calls or a Call that runs
twice. -/
inductive RunsTwice (program : Program) : Element → Prop where
  | loop {element : Element} {loop : MultiInstance} : Loop element loop → ¬ NextInstance program element →
      RunsTwice program element
  | handler {element : Element} : Handler element → RunsTwice program element
  | started {element : Element} : EventSubProcess element → ¬ Interrupts element → RunsTwice program element
  | arrives {element : Element} : ArrivesTwice program element → RunsTwice program element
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
twice, or a process it calls has two Calls (`Kernel.Admission.Flow.Concurrency.heldTwice`). -/
def HeldTwice (program : Program) (id : ElementId) : Prop :=
  ∃ holder, program.element? id = some holder ∧ (RunsTwice program holder ∨
    ∃ process, Calls program holder process ∧ ∃ first ∈ program.elements, ∃ second ∈ program.elements,
      first.header.id ≠ second.header.id ∧ Calls program first process ∧ Calls program second process)

/-- A path of `walk` from `visit` against a second occurrence of itself that the elements `held` tell apart: a removal
reaches it only through a holder, and only names and removals are compared. -/
def itselfHeld (program : Program) (walk : Walk) (visit : Visit) (held : ElementId → Prop) : Account :=
  { ({ walk, start := (· = visit) } : WorkUnit).account program with
      exposed := held, resumes := fun _ => False, compensates := fun _ => False }

/-- A resumption against a second open occurrence of its own subscription, ascending into the completions of the Scopes
and Calls that may hold the two occurrences apart (`HeldTwice`, #194); one holding both completes only after both. -/
def itselfAt (program : Program) (visit : Visit) : Account :=
  itselfHeld program { stop := AwaitsStimulus, ascends := true, ascendsInto := HeldTwice program } visit
    (Holder program visit)

/-- `subject` may complete twice in one closure, so its records there have no order and their handlers run together
(COMPENSATION-SEMANTICS-SPEC I1 (d), DC15 (c); `Kernel.Admission.Flow.Concurrency.completesTwice`): it completes
without waiting for an input and does not run once along one token's path, or it is a Multi-Instance Sub-Process whose
instances may complete in the closure that begins them or in the one a broadcast resumes them in. -/
def CompletesTwice (program : Program) (subject : ElementId) : Prop :=
  ∃ element, program.element? subject = some element ∧
    ((¬ AwaitsStimulus element ∧ ¬ RunsOnce program element) ∨
      (∃ header payload loop, element.scope? = some (header, payload) ∧ (element.envelope?).bind (·.multiInstance) = some loop ∧
        (Ends program (enteredFrom program header.id branchWalk) ∨
          Ends program (wake program (enteredFrom program header.id branchWalk)))))

/-- Two subjects whose records `Kernel.Feature.Compensation.precedes` orders in every run (BPMN 2.0.2 §13.5.5): one
subject that never completes twice in one closure, ordered by completion; a path from one's boundary Events to the
other, ordered whatever the completion; or one follows the other. -/
def OrderedSubjects (program : Program) (first second : ElementId) : Prop :=
  (first = second ∧ ¬ CompletesTwice program first) ∨ BoundaryLeads program first second ∨ BoundaryLeads program second first ∨
    Follows program first second ∨ Follows program second first

/-- Every pair of the two handlers' subjects is ordered. -/
def Ordered (program : Program) (left right : Element) : Prop :=
  ∀ first second, SubjectOf program left first → SubjectOf program right second → OrderedSubjects program first second

/-- Two handler runs one throw may begin together: §13.5.5 compensates records, one per completed subject, so besides
two handlers one handler serving two subjects runs twice (#155), and so does one whose subject may complete twice in
one closure, whose records there have no order. Other records of one subject `Ordered` orders by completion. -/
def TwoRuns (program : Program) (left right : Element) : Prop :=
  left.header.id ≠ right.header.id ∨
    (left = right ∧
      ((∃ subject, SubjectOf program left subject ∧ ∃ other, SubjectOf program left other ∧ subject ≠ other) ∨
        ∃ subject, SubjectOf program left subject ∧ CompletesTwice program subject))

/-- The body with every instance in it, which an instance's completion removes once the completion condition holds
(BPMN 2.0.2 §13.3.7). -/
def bodyRegion (body : Element) : Region :=
  { source := body.header.id, root := some body.header.id, inclusive := true }

/-- A parallel Sub-Process body's instance against another: what it runs from its entered children, or from what one
broadcast resumes, a removal reaching the other only through the body, its completion under a completion condition
removing the body. -/
def instances (program : Program) (body : Element) (loop : MultiInstance) (unit : WorkUnit) : Account :=
  { unit.account program with
    withdraws := fun region => (unit.account program).withdraws region ∨
      (loop.completionCondition.isSome = true ∧ Ends program unit ∧ region = bodyRegion body)
    exposed := (· = body.header.id) }

/-- A parallel task body's instance against another: its run's footprint, and what its completion makes beside and a
Call's entry begins in its called instance. -/
def taskInstances (program : Program) (body : Element) (loop : MultiInstance) : Account :=
  let beside := ({ walk := branchWalk, start := fun visit => CalledEntry program body visit ∨ Beyond program body visit } :
    WorkUnit).account program
  { beside with
    footprint := (· = runFootprint program body)
    withdraws := fun region => Unhandled program body region ∨ beside.withdraws region ∨
      (loop.completionCondition.isSome = true ∧ region = bodyRegion body)
    exposed := (· = body.header.id) }

/-- A compensation handler's own run, without its trigger's resumption, which comes after every handler it races. -/
def handlerAccount (program : Program) (handler : Element) : Account :=
  let begun := ({ walk := { stop := fun other => other.header.id = handler.header.id ∨ AwaitsStimulus other,
                            ascends := false },
                  start := (· = .enters handler) } : WorkUnit).account program
  { begun with
    footprint := fun found => begun.footprint found ∨ (¬ AwaitsStimulus handler ∧ found = runFootprint program handler)
    completes := fun id => begun.completes id ∨ (¬ AwaitsStimulus handler ∧ id = handler.header.id)
    withdraws := fun region => begun.withdraws region ∨ (¬ AwaitsStimulus handler ∧ Unhandled program handler region) }

/-! ## Blocks a Parallel join closes (#163)

KD4's widening, by the cold interpretation review of 2026-12-08: the branches of a block, and two resumptions anchored in
two of its regions, stop at the Parallel join that closes it, since that join orders what follows it after all of them.
`Closes` states the review's clauses over region sets that are closed one step around, not the least such sets, which
is what a checker can establish: an element of a closed set the origin's tokens cannot reach gets no token at all, since
no flow from outside enters a region and none of its elements begins with its level, except a Scope entry's children,
whose tokens are the origin's. That a firing of the join consumes
exactly one activation's tokens, one per region, none foreign, and leaves no descendant of that activation live is the
runtime provenance obligation, K5b's lemma (`Proofs.Concurrency.Ghost.Birth.Provenance`), never a premise of P6, not proved here. -/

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

/-- `element` begins with its level rather than by a token (`EnteredChildren`'s condition). -/
def BegunOnEntry (program : Program) (element : Element) : Prop :=
  element.start?.isSome = true ∨
    ((program.siblings element.header).any (·.start?.isSome) = false ∧ element.beginsImplicitly = true)

/-- The sources of `flows`, each `none` where no flow of the program has its identifier. -/
def sourcesOf (program : Program) (flows : List FlowId) : List (Option ElementId) :=
  flows.map fun flow => (program.flows.find? (·.id == flow)).map (·.source)

/-- The Parallel join `join` closes the block `anchor` begins, with one region per element of `firsts` (KD4's clauses):
`anchor` is the origin, or for a boundary its host, and `outs` the flows it sends into the block; `entry` marks a
Scope's entry, whose one activation per scope occurrence needs no clause. Each region holds its first element, holds
neither `anchor` nor the join, and every step around from it stays in it or enters the join (single exit); the regions
are disjoint, each holds the source of exactly one incoming flow of the join and the source of each lies in exactly one
(bijective exclusive feeding); no step from an element outside them enters them or the join, except `anchor`'s along
`outs` (single entry); no element of a region begins with its level, except for a Scope's entry the entered children
`firsts`, which the entry begins; every element of a region that may send two tokens sends at most one flow reaching the
join, or is the origin of a block closed inside the region and sends no other flow reaching the join (one token per
region); and the origin does not arrive twice (one activation). `depth` bounds the nesting of the blocks the last clause
names. -/
def ClosesAt (program : Program) (depth : Nat) (anchor : Element) (outs : List FlowId) (entry : Bool)
    (firsts : List ElementId) (joinId : ElementId) (regions : List (List ElementId)) : Prop :=
  match depth with
  | 0 => False
  | depth + 1 =>
    ∃ join header payload, join ∈ program.elements ∧ join.header.id = joinId ∧ join.gateway? = some (header, payload) ∧
      payload.kind = .parallel ∧ payload.incoming.length = firsts.length ∧ 2 ≤ firsts.length ∧
      regions.length = firsts.length ∧
      (∀ pair ∈ firsts.zip regions, pair.1 ≠ anchor.header.id ∧ pair.1 ≠ joinId ∧ pair.1 ∈ pair.2) ∧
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
      (entry = false → ¬ ArrivesTwice program anchor)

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

/-- The anchor of the subscription `visit` resumes, or an element enclosing it, is `id`. -/
def Place (program : Program) (visit : Visit) (id : ElementId) : Prop :=
  ∃ anchor, AnchorOf program visit anchor ∧ (id = anchor.header.id ∨ Within program anchor.header.id id)

/-- A block `join` closes holds the anchors of `left` and `right` in two distinct regions. -/
def CrossRegion (program : Program) (left right : Visit) (join : ElementId) : Prop :=
  ∃ regions, ((∃ source, SplitCloses program source join regions) ∨
      ∃ scope ∈ program.elements, EntryCloses program scope join regions) ∧
    ∃ first second : Nat, first ≠ second ∧ (∃ region, regions[first]? = some region ∧ ∃ id ∈ region, Place program left id) ∧
      (∃ region, regions[second]? = some region ∧ ∃ id ∈ region, Place program right id)

/-- A unit's walk inside a block: to its next wait, and no further than the join closing it. -/
def stoppingAt (join : ElementId) : Walk :=
  { stop := fun element => AwaitsStimulus element ∨ element.header.id = join, ascends := false }

/-- A branch's path from `begun` inside a block, stopping at its join. -/
def pathTo (join : ElementId) (begun : Visit → Prop) : WorkUnit := { walk := stoppingAt join, start := begun }

/-! ## What may be held when a split fires -/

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

/-- `element`'s level may be open twice at once: its Scope runs twice, or a called process's, with two Calls or a Call that
runs twice (`RunsTwice`). -/
def LevelTwice (program : Program) (element : Element) : Prop :=
  (∃ parent scope, element.header.parent = some parent ∧ program.element? parent = some scope ∧ RunsTwice program scope) ∨
    (element.header.parent = none ∧ ∃ process, program.processOf element.header = some process ∧
      ((∃ call ∈ program.elements, Calls program call process ∧ RunsTwice program call) ∨
        ∃ first ∈ program.elements, ∃ second ∈ program.elements, first.header.id ≠ second.header.id ∧
          Calls program first process ∧ Calls program second process))

/-- The element a split from `source` fires at: the source itself, or a boundary's host. -/
def OriginOf (program : Program) (source : ElementId) (origin : Element) : Prop :=
  program.element? source = some origin ∨
    (program.element? source = none ∧ ∃ boundary, program.boundary? source = some (origin, boundary))

/-- An occurrence of `element` may be held (BPMN 2.0.2 §10.4.2) when a split from `source` fires, unless one level tells
them apart: `held` is or encloses the element, `fired` is or encloses the split's origin, both of that level, of which one
occurrence is open at a time, and no two of its tokens rest on the two at once (`Beside`). For `held` the same as `fired`
this needs the element itself there, since what `fired` encloses runs beside it, and no loop of it whose instances are
held one by one. What a branch begins itself it may
release without this (`Walked.releasesOwn`), and what the other begins reads the names its release does as it begins, so
a branch that writes one races with it already (`Kernel.Admission.Flow.Concurrency.heldBeside`). -/
def HeldBeside (program : Program) (source : ElementId) (element : Element) : Prop :=
  ¬ ∃ origin held fired, OriginOf program source origin ∧ (held = element ∨ Ancestor program element held) ∧
    (fired = origin ∨ Ancestor program origin fired) ∧ held ∈ program.siblings fired.header ∧
    (held.header.id = fired.header.id →
      held = element ∧ ¬ ((element.envelope?).bind (·.multiInstance) ≠ none ∧ Associated program element)) ∧ ¬ LevelTwice program fired ∧
    ¬ Beside program (program.siblings fired.header) (.inl held.header.id) (.inl fired.header.id)

/-- The branch of a split from `source` that a token on `flow` runs, releasing only what may be held beside the split
(`HeldBeside`). -/
def branch (program : Program) (source : ElementId) (flow : FlowId) : WorkUnit :=
  { pathFrom fun visit => ∃ target, Targets program flow target ∧ visit = .enters target with
    mayWait := HeldBeside program source }

/-- `branch` inside a block, stopping at its join. -/
def closedBranch (program : Program) (source join : ElementId) (flow : FlowId) : WorkUnit :=
  { pathTo join fun visit => ∃ target, Targets program flow target ∧ visit = .enters target with
    mayWait := HeldBeside program source }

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

/-- Two paths one closure begins together, a split's branches or a Scope's entered children, and the resumptions each
leaves open, which a later broadcast starts together in the order this closure opened them. -/
inductive PathPair (program : Program) (own other : WorkUnit) : Account → Account → Prop where
  | paths : PathPair program own other (own.account program) (other.account program)
  | wakes : PathPair program own other ((wake program own).account program) ((wake program other).account program)

/-- A parallel body's instance against another, in the closure that begins them and in the one where a broadcast
resumes them. -/
inductive InstancePair (program : Program) (body : Element) (loop : MultiInstance) : Account → Account → Prop where
  | entered {header : Header} {payload : ScopePayload} : body.scope? = some (header, payload) →
      InstancePair program body loop (instances program body loop (enteredFrom program header.id branchWalk))
        (instances program body loop (enteredFrom program header.id branchWalk))
  | woken {header : Header} {payload : ScopePayload} : body.scope? = some (header, payload) →
      InstancePair program body loop
        (instances program body loop (wake program (enteredFrom program header.id branchWalk)))
        (instances program body loop (wake program (enteredFrom program header.id branchWalk)))
  | task : body.scope? = none → ¬ AwaitsStimulus body →
      InstancePair program body loop (taskInstances program body loop) (taskInstances program body loop)

/-- A Signal subscription a throw of `thrower` may resume: any of the program's, unless closed while it runs. -/
def SignalWake (program : Program) (thrower : Element) (visit : Visit) : Prop :=
  ProgramCatching program Signalled visit ∧ ¬ ClosedAt program thrower visit

/-- `outer` encloses `inner` across Call boundaries: along the parent chain, or as a Call of the process whose level
holds `inner`, and what encloses that Call. -/
inductive Encloses (program : Program) : ElementId → ElementId → Prop where
  | within {inner outer : ElementId} : Within program inner outer → Encloses program inner outer
  | call {inner : ElementId} {element top call : Element} {process : CalledProcess} :
      program.element? inner = some element → Top program element top → program.processOf top.header = some process → call ∈ program.elements →
      Calls program call process → Encloses program inner call.header.id
  | trans {inner middle outer : ElementId} : Encloses program inner middle → Encloses program middle outer →
      Encloses program inner outer

/-- An element enclosing the anchor of the subscription `visit` resumes, across Call boundaries. -/
def Around (program : Program) (visit : Visit) (id : ElementId) : Prop :=
  ∃ anchor, AnchorOf program visit anchor ∧ Encloses program anchor.header.id id

/-- A resumption's path against another unit whose enclosing elements are `other`, ascending into the completions of
the Scopes and Calls that do not enclose both: one holding only the resumption's anchor may complete beside the other
unit, one holding both only after both, so a shared completion is not held against itself. -/
def ascending (program : Program) (visit : Visit) (other : ElementId → Prop) : WorkUnit :=
  { walk := { stop := AwaitsStimulus, ascends := true,
              ascendsInto := fun id => ¬ (Around program visit id ∧ other id) }
    start := (· = visit) }

/-- `ascending`, stopping at the join of a block whose distinct regions hold the two anchors. -/
def ascendingTo (program : Program) (join : ElementId) (visit : Visit) (other : ElementId → Prop) : WorkUnit :=
  { walk := { stop := fun element => AwaitsStimulus element ∨ element.header.id = join, ascends := true,
              ascendsInto := fun id => ¬ (Around program visit id ∧ other id) }
    start := (· = visit) }

/-- The units a Signal throw starts together: its continuation and each resumption whose first visit does not remove
it, two resumptions, a resumption ascending below the Scopes and Calls it shares with the other unit (`ascending`) and,
anchored in distinct regions of a block, stopping at its join (`ascendingTo`), and a resumption against a second open
occurrence of its own subscription. -/
inductive SignalPair (program : Program) (thrower : Element) : Account → Account → Prop where
  | continuation {visit : Visit} : SignalWake program thrower visit → ¬ Preempts program visit thrower →
      SignalPair program thrower ((continuationOf program thrower).account program)
        ((ascending program visit (Encloses program thrower.header.id)).account program)
  | ascended {visit other : Visit} : SignalWake program thrower visit → SignalWake program thrower other →
      visit ≠ other → (∀ join, ¬ CrossRegion program visit other join) →
      SignalPair program thrower ((ascending program visit (Around program other)).account program)
        ((ascending program other (Around program visit)).account program)
  | ascendedClosed {visit other : Visit} {join : ElementId} : SignalWake program thrower visit →
      SignalWake program thrower other → visit ≠ other → CrossRegion program visit other join →
      SignalPair program thrower ((ascendingTo program join visit (Around program other)).account program)
        ((ascendingTo program join other (Around program visit)).account program)
  | itself {visit : Visit} {holder : ElementId} : SignalWake program thrower visit → Holder program visit holder →
      SignalPair program thrower (itselfAt program visit) (itselfAt program visit)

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

/-- `subject` leaves at most one compensation record: no two of its occurrences are open at once (`RunsTwice`), neither
it nor a Scope around it loops or is reached again, and its process is the root process
(`Kernel.Admission.Flow.Concurrency.recordsOnce`). -/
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
    (Solitary program element ∧ ¬ ((element.envelope?).bind (·.multiInstance) ≠ none ∧ Associated program element) ∧
      Ancestor program writer element))

/-- At most one occurrence of `element` stands at a time, and while it is held nothing in it or on it is open: no two of
its occurrences are open at once (`RunsTwice`), and it holds no looping instance apart from its body, whose boundaries
are armed while an instance is held. -/
def HoldsAlone (program : Program) (element : Element) : Prop :=
  ¬ RunsTwice program element ∧ ¬ ((element.envelope?).bind (·.multiInstance) ≠ none ∧ Associated program element)

/-- The release of a held element that holds alone (`HoldsAlone`) beside a wake hanging at it or inside it: a held
occurrence has armed no boundary and entered no interior, which its release does (BPMN 2.0.2 §10.4.2). -/
def ReleasedAround (program : Program) (visit other : Visit) : Prop :=
  ∃ held anchor, visit = .released held ∧ HoldsAlone program held ∧ AnchorOf program other anchor ∧
    (anchor.header.id = held.header.id ∨ Ancestor program anchor held)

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

/-- The units one write wakes together (`Kernel.Feature.Subscriptions.offerWrites` and the releases queued after its
firings): what follows the writer's completion (`resumptionOf`) against each wake its write may cause (`WriteWakes`) that
is no release closed at the writer, what it queues by signal alone against one whose first visit removes it, an Event Sub-Process's entered children against each wake that does not remove it, a
writing boundary's path against the wakes its write may cause, and the wakes the writer holds (`Owns`) against every
other wake some write may cause in another contest that may be pending beside it (`PendingApart`), two anchored in
distinct regions of a block stopping at its join (`pathTo`), and against a second open occurrence of themselves. -/
inductive WritePair (program : Program) (writer : Element) : Account → Account → Prop where
  | continuation {visit : Visit} :
      ((Written program writer).names ≠ [] ∨ (Written program writer).all = true) →
      WriteWakes program (Written program writer) visit → ¬ ClosedRelease program writer visit →
      ¬ Preempts program visit writer →
      WritePair program writer ((resumptionOf program writer false).account program) ((pathFrom (· = visit)).account program)
  | signals {visit : Visit} :
      ((Written program writer).names ≠ [] ∨ (Written program writer).all = true) →
      WriteWakes program (Written program writer) visit → ¬ ClosedRelease program writer visit →
      Preempts program visit writer →
      WritePair program writer ((resumptionOf program writer true).account program) ((pathFrom (· = visit)).account program)
  | inside {visit : Visit} {header : Header} {payload : ScopePayload} {subscription : Subscription} :
      ((Written program writer).names ≠ [] ∨ (Written program writer).all = true) →
      WriteWakes program (Written program writer) visit → ¬ ClosedRelease program writer visit →
      ¬ Preempts program visit writer → writer.scope? = some (header, payload) →
      payload.kind.start? = some subscription →
      WritePair program writer ((enteredFrom program header.id branchWalk).account program)
        ((pathFrom (· = visit)).account program)
  | fired {envelope : Envelope} {boundary : Boundary} {visit : Visit} : writer.envelope? = some envelope →
      boundary ∈ envelope.boundaries → catchWrites boundary.subscription ≠ [] →
      WriteWakes program { names := catchWrites boundary.subscription } visit → ¬ ClosedRelease program writer visit →
      WritePair program writer ((boundaryPath program boundary).account program) ((pathFrom (· = visit)).account program)
  | itself {visit : Visit} {holder : ElementId} : Owns program writer visit → Holder program visit holder →
      WritePair program writer (itselfAt program visit) (itselfAt program visit)
  | rivals {visit other : Visit} : Owns program writer visit → Wakeable program other →
      Together program visit other → ¬ PendingApart program visit other → (∀ join, ¬ CrossRegion program visit other join) →
      WritePair program writer ((pathFrom (· = visit)).account program) ((pathFrom (· = other)).account program)
  | rivalsClosed {visit other : Visit} {join : ElementId} : Owns program writer visit →
      Wakeable program other → Together program visit other → ¬ PendingApart program visit other →
      CrossRegion program visit other join →
      WritePair program writer ((pathTo join (· = visit)).account program) ((pathTo join (· = other)).account program)

/-- The Conditional resumptions the begin of `element` evaluates together
(`Kernel.Feature.Subscriptions.armBegun`): its Conditional boundaries and the Conditional Event Sub-Process starts of
the level its entry opens, or for a root start Event the root's own. -/
inductive Armed (program : Program) (element : Element) : Visit → Prop where
  | boundary {envelope : Envelope} {boundary : Boundary} : element.envelope? = some envelope →
      boundary ∈ envelope.boundaries → Conditional boundary.subscription → Armed program element (.fires boundary)
  | start {level : List Element} {start : Element} {subscription : Subscription} : OpensLevel program element level →
      start ∈ level → EventSubProcessStart start subscription → Conditional subscription → Armed program element (.enters start)
  | root {start : Element} {subscription : Subscription} : RootStart program element → start ∈ program.siblings element.header →
      EventSubProcessStart start subscription → Conditional subscription → Armed program element (.enters start)

/-- What the entry of `element` begins beside its arming: a Scope's entered children, a called none start, a root start
Event itself. -/
inductive Opening (program : Program) (element : Element) : Element → Prop where
  | child {header : Header} {payload : ScopePayload} {child : Element} : element.scope? = some (header, payload) →
      EnteredChildren program header.id child → Opening program element child
  | called {level : List Element} {child : Element} {header : Header} {payload : StartPayload} :
      OpensLevel program element level → child ∈ level → child.start? = some (header, payload) →
      payload.subscription = none → Opening program element child
  | root : RootStart program element → Opening program element element

/-- An arming's firing whose first visit removes everything the entry begins, or the element when it begins nothing,
before any of its tokens moves. -/
def Clears (program : Program) (element : Element) (visit : Visit) : Prop :=
  ∃ region, FirstWithdrawal program visit region ∧
    (∀ begun, Opening program element begun → Removes program region begun.header.id) ∧
    ((∀ begun, ¬ Opening program element begun) → Removes program region element.header.id)

/-- The run of `element` a firing of one of its boundaries stands beside: what its entry begins, its own completion when
it begins nothing and does not wait or may run no instance, and what follows in its Scope, which ends only after both. -/
def runOf (program : Program) (element : Element) : WorkUnit :=
  { walk := { stop := AwaitsStimulus, ascends := true, ascendsInto := (· = element.header.id) }
    start := fun visit => (∃ child, Opening program element child ∧ visit = .enters child) ∨
      ((RunsThrough element ∨ (¬ AwaitsStimulus element ∧ ∀ child, ¬ Opening program element child)) ∧
        visit = .completes element) }

/-- What an arming's firing stands beside: a boundary, outside the element, its whole run (`runOf`); a start in the
level the entry opens, what begins there. -/
def armedBeside (program : Program) (element : Element) : Visit → Account
  | .fires _ => (runOf program element).account program
  | _ => (pathFrom fun begun => ∃ child, Opening program element child ∧ begun = .enters child).account program

/-- The units an arming starts together: each firing against what it stands beside (`armedBeside`) unless it clears it, and two
firings in distinct contests, two anchored in distinct regions of a block stopping at its join (`pathTo`). -/
inductive ArmPair (program : Program) (element : Element) : Account → Account → Prop where
  | entry {visit : Visit} : Armed program element visit → ¬ Clears program element visit →
      ArmPair program element ((pathFrom (· = visit)).account program) (armedBeside program element visit)
  | rivals {visit other : Visit} : Armed program element visit → Armed program element other → visit ≠ other →
      ¬ Contested program visit other → (∀ join, ¬ CrossRegion program visit other join) →
      ArmPair program element ((pathFrom (· = visit)).account program) ((pathFrom (· = other)).account program)
  | rivalsClosed {visit other : Visit} {join : ElementId} : Armed program element visit → Armed program element other →
      visit ≠ other → ¬ Contested program visit other → CrossRegion program visit other join →
      ArmPair program element ((pathTo join (· = visit)).account program) ((pathTo join (· = other)).account program)

/-- An Inclusive join, which parks a token while a position may still reach an empty incoming flow. -/
def InclusiveJoin (element : Element) : Prop :=
  ∃ header payload candidates default, element.gateway? = some (header, payload) ∧
    payload.kind = .inclusive candidates default ∧ payload.incoming.length ≥ 2

/-- A Parallel join, which under `orderInvariant` parks every arrival and fires only when offered
(`Kernel.Feature.Flow.parksOnly`). -/
def ParallelJoin (element : Element) : Prop :=
  ∃ header payload, element.gateway? = some (header, payload) ∧ payload.kind = .parallel ∧ payload.incoming.length ≥ 2

/-- An element telling apart two parked occurrences of the join `join`: the Scope it lies in, or at a called process's
level a Call of it, when that holder loops or is not solitary. -/
def JoinHolder (program : Program) (join : Element) (holder : ElementId) : Prop :=
  ∃ around, ((join.header.parent = some around.header.id ∧ program.element? around.header.id = some around) ∨
      (join.header.parent = none ∧ ∃ process, program.processOf join.header = some process ∧ around ∈ program.elements ∧
        Calls program around process)) ∧
    ((around.envelope?).bind (·.multiInstance) ≠ none ∨ ¬ Solitary program around) ∧ holder = around.header.id

/-- Two units of work one closure may hold together, in an order no input states, indexed by the mechanism that queues
them (`QueuingMechanism`, whose list admission's checks iterate too), one constructor per mechanism and two for
`rejoined`. P6's provenance lemma, that two items queued together at a reachable closure state lie in distinct units of
one case, has exactly these cases; the mechanisms that make a level hold two tokens at once (`ConcurrentLevel`,
`Kernel.Admission.Flow.Concurrency.concurrentLevel`) must agree with them. -/
inductive Concurrent (program : Program) : QueuingMechanism → Account → Account → Prop where
  /-- A split's branches: BPMN 2.0.2 §13.3.1 and Table 13.1 let them interleave in any order; `flow.concurrentWrite`
  and `flow.concurrentInterference` (`Kernel.Admission.Flow.Concurrency.concurrentBranches`). -/
  | split {flow : Flow} {other : FlowId} {left right : Account} : flow ∈ program.flows → Forks program flow.source →
      Leaving program flow.source other → other ≠ flow.id → (∀ join regions, ¬ SplitCloses program flow.source join regions) →
      PathPair program (branch program flow.source flow.id) (branch program flow.source other) left right → Concurrent program .split left right
  /-- A block's branches, which the Parallel join closing it orders before what follows it (#163): they stop there. -/
  | splitClosed {flow : Flow} {other : FlowId} {join : ElementId} {regions : List (List ElementId)} {left right : Account} :
      flow ∈ program.flows → Leaving program flow.source other → other ≠ flow.id →
      SplitCloses program flow.source join regions →
      PathPair program (closedBranch program flow.source join flow.id) (closedBranch program flow.source join other) left right →
      Concurrent program .split left right
  /-- The children a Scope's entry begins together, without a start Event its implicitly begun ones: §13.3.4 begins
  them all, in no order (P1 census, G1); `flow.concurrentWrite` and `flow.concurrentInterference`
  (`Kernel.Admission.Flow.Concurrency.implicitFanOut`). -/
  | entered {scope first second : Element} {header : Header} {payload : ScopePayload} {left right : Account} :
      scope ∈ program.elements → scope.scope? = some (header, payload) → EnteredChildren program header.id first →
      EnteredChildren program header.id second → first.header.id ≠ second.header.id →
      (∀ join regions, ¬ EntryCloses program scope join regions) →
      PathPair program (pathFrom (· = .enters first)) (pathFrom (· = .enters second)) left right →
      Concurrent program .entered left right
  /-- A Scope entry's block, whose children stop at the Parallel join closing it (#163). -/
  | enteredClosed {scope first second : Element} {header : Header} {payload : ScopePayload} {join : ElementId}
      {regions : List (List ElementId)} {left right : Account} :
      scope ∈ program.elements → scope.scope? = some (header, payload) → EnteredChildren program header.id first →
      EnteredChildren program header.id second → first.header.id ≠ second.header.id → EntryCloses program scope join regions →
      PathPair program (pathTo join (· = .enters first)) (pathTo join (· = .enters second)) left right →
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
  | escalated {thrower : Element} : thrower ∈ program.elements → Escalates thrower →
      Concurrent program .escalated ((continuationOf program thrower).account program)
        ((pathFrom fun visit => Catcher program thrower visit ∧ NonInterrupting visit).account program)
  /-- What one write wakes: the Conditional firings it offers, in evaluation order (Tables 10.89, 10.90; CIB-EXT-0035),
  a contest's members ranked by the input (CIB-LIM-0053), and the releases of held occurrences queued after them
  (§10.4.2); `flow.concurrentWrite` and `flow.concurrentInterference` (`Kernel.Admission.Flow.Concurrency.writeFanOut`). -/
  | writes {writer : Element} {left right : Account} : writer ∈ program.elements → WritePair program writer left right →
      Concurrent program .writes left right
  /-- The handler runs one Compensation throw or Cancel End begins together, in declaration order, unless their
  subjects are ordered in every run: §13.5.5, two handlers or a handler serving two subjects (`TwoRuns`);
  `flow.concurrentWrite` and `flow.concurrentInterference` (`Kernel.Admission.Flow.Concurrency.compensationFanOut`). -/
  | compensating {thrower first second : Element} : thrower ∈ program.elements → Compensates thrower →
      HandlersOf program thrower first → HandlersOf program thrower second → TwoRuns program first second →
      ¬ Ordered program first second →
      Concurrent program .compensating (handlerAccount program first) (handlerAccount program second)
  /-- The Conditional items one arming finds true, beside the work the entry that armed them begins and beside each
  other: §13.4.4 gives simultaneous triggers no order (P1 census, G2); `flow.concurrentWrite` and
  `flow.concurrentInterference` (`Kernel.Admission.Flow.Concurrency.armingFanOut`). -/
  | armed {element : Element} {left right : Account} : element ∈ program.elements → ArmPair program element left right →
      Concurrent program .armed left right
  /-- The continuations of an Inclusive join and another Inclusive or a Parallel join one quiescent closure offers again,
  one after the other: Table 13.3 activates an Inclusive join by the state, giving it and a join activated at once no
  order (P1 census, G4); `flow.concurrentWrite` and `flow.concurrentInterference`
  (`Kernel.Admission.Flow.Concurrency.rejoinFanOut`). Two Parallel joins are no pair of it: each fires in the closure of
  its last arrival, so the fan-out their arrivals part at pairs them. -/
  | rejoined {first second : Element} : first ∈ program.elements → second ∈ program.elements → InclusiveJoin first →
      (InclusiveJoin second ∨ ParallelJoin second) → first.header.id ≠ second.header.id →
      Concurrent program .rejoined ((continuationOf program first).account program)
        ((continuationOf program second).account program)
  /-- Two occurrences of one Inclusive join that two occurrences of its holder park at once (`JoinHolder`). -/
  | rejoinedItself {join : Element} {holder : ElementId} : join ∈ program.elements → InclusiveJoin join →
      JoinHolder program join holder →
      Concurrent program .rejoined (itselfHeld program branchWalk (.completes join) (JoinHolder program join))
        (itselfHeld program branchWalk (.completes join) (JoinHolder program join))

/-- P6's order-invariance premise: no two units one closure may hold together race on a name or act on each other's
work, so the order `Step.settle` runs them in is immaterial. An Error no catcher takes ends every unit (Table 10.88),
which `Unhandled` counts as removing the whole instance. Nor does one Signal throw resume both an interrupting Event
Sub-Process and a boundary its entry withdraws (`WithdrawsBoundary`), whose firing their order decides and which no
account records. -/
def Apart (program : Program) : Prop :=
  (∀ mechanism ∈ QueuingMechanism.all, ∀ left right, Concurrent program mechanism left right →
    ¬ Races left right ∧ ¬ Interferes program left right ∧ ¬ Interferes program right left) ∧
  ∀ thrower ∈ program.elements, SignalThrow thrower → ∀ visit other, SignalWake program thrower visit →
    SignalWake program thrower other → ¬ WithdrawsBoundary program visit other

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
  refine ⟨fun _ _ left right concurrent => ?_, fun _ member => by simp [quiet] at member⟩
  exfalso
  cases concurrent with
  | split member => simp [quiet] at member
  | splitClosed member => simp [quiet] at member
  | entered member => simp [quiet] at member
  | enteredClosed member => simp [quiet] at member
  | instances member => simp [quiet] at member
  | signalled member => simp [quiet] at member
  | escalated member => simp [quiet] at member
  | writes member => simp [quiet] at member
  | compensating member => simp [quiet] at member
  | armed member => simp [quiet] at member
  | rejoined member => simp [quiet] at member
  | rejoinedItself member => simp [quiet] at member

theorem split_race_not_apart {program : Program} {flow : Flow} {other : FlowId} {left right : Element}
    (member : flow ∈ program.flows) (forks : Forks program flow.source) (leaving : Leaving program flow.source other)
    (distinct : other ≠ flow.id) (open_ : ∀ join regions, ¬ SplitCloses program flow.source join regions)
    (toLeft : Targets program flow.id left) (toRight : Targets program other right)
    (runsLeft : ¬ Stops branchWalk left) (runsRight : ¬ Stops branchWalk right)
    (race : (runFootprint program left).races (runFootprint program right) = true) : ¬ Apart program := fun apart =>
  (apart.1 _ (mechanism_mem_all _) _ _ (.split member forks leaving distinct open_ .paths)).1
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
  apart.2 thrower member signals _ _ enters fires ⟨interrupts, host, record, hosted, inside, single⟩

/-- An Event Sub-Process withdraws only a boundary: a boundary's firing withdraws nothing by it. -/
theorem fires_withdraws_nothing {program : Program} {boundary : Boundary} {other : Visit} :
    ¬ WithdrawsBoundary program (.fires boundary) other := fun withdraws => by cases other <;> exact withdraws

/-- Withdrawal makes two Conditional resumptions one contest, which the input ranks rather than `Together` holds. -/
theorem withdrawn_contested {program : Program} {left right : Visit} (withdraws : WithdrawsBoundary program left right) :
    Contested program left right ∧ ¬ Together program left right :=
  ⟨.inr (.inr (.inl withdraws)), fun together => together.2 (.inr (.inr (.inl withdraws)))⟩

theorem shared_handler_not_apart {program : Program} {thrower handler : Element} {first second : ElementId}
    (member : thrower ∈ program.elements) (compensates : Compensates thrower) (handles : HandlersOf program thrower handler)
    (ofFirst : SubjectOf program handler first) (ofSecond : SubjectOf program handler second) (distinct : first ≠ second)
    (unordered : ¬ Ordered program handler handler) (runs : ¬ AwaitsStimulus handler)
    (race : (runFootprint program handler).races (runFootprint program handler) = true) : ¬ Apart program := fun apart =>
  (apart.1 _ (mechanism_mem_all _) _ _ (.compensating member compensates handles handles
    (.inr ⟨rfl, .inl ⟨first, ofFirst, ⟨second, ofSecond, distinct⟩⟩⟩) unordered)).1 ⟨_, _, .inr ⟨runs, rfl⟩, .inr ⟨runs, rfl⟩, race⟩

end Kernel.Laws.Flow
