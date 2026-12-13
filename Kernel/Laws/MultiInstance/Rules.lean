module

public import Kernel.Hooks
public import Kernel.Laws.State.Derived
public import Kernel.Laws.Step.Signals

/-! # Laws of Multi-Instance Activities: the rules

The rules of the [Multi-Instance semantics](../../../docs/kernel/semantics/MULTI-INSTANCE-SEMANTICS-SPEC.md) over a
running body's slot record `MultiInstanceRun` and the `State` around it, stated without reading
`Kernel.Feature.MultiInstance`, so that what reads them alone, the witnesses (`Kernel.Laws.MultiInstance.Witnesses`),
stays outside the feature's rebuild cone (guard 15): the instance count fixed on entry, a sequential re-read's item,
generation numbering and the counter locals, ownership of the instance scope occurrences, sequential and parallel slot
shapes and the output collection. `Kernel.Laws.MultiInstance` proves what the feature's hooks keep of
them.

The mode of a loop is `MultiInstanceMode`, whose matching `Kernel.Feature.MultiInstance` owns (guard 1), so the
sequential and parallel slot shapes are separate laws the proof wave selects by the loop's mode. Each law has its
non-vacuity witness in `Kernel.Laws.MultiInstance.Witnesses`: values that satisfy it and, where the law could otherwise
hold of everything, values that violate it. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.MultiInstance

open Kernel
open Kernel.Laws.Step (OccurPending)

/-- The Multi-Instance loop characteristics the element `element` carries (BPMN 2.0.2 §10.3.8, Table 10.30). -/
def LoopOf (program : Program) (element : ElementId) (loop : MultiInstance) : Prop :=
  ((program.element? element).bind (·.envelope?)).bind (·.multiInstance) = some loop

/-- A looping element may anchor a job: a start Event carries no envelope (`Laws.Step.start?_bare`), so an instance's
`asyncAfter` anchor (R-04) numbers on its job counter. -/
theorem LoopOf.anchorable {program : Program} {element : ElementId} {loop : MultiInstance}
    (looped : LoopOf program element loop) : Laws.IL.JobAnchorable program element := by
  refine Laws.IL.JobAnchorable.of_unstarted ?_
  cases found : program.element? element with
  | none => simp
  | some located =>
    rw [LoopOf, found] at looped
    cases typed : located.start? with
    | none => simp [typed]
    | some started =>
      obtain ⟨header, payload⟩ := started
      simp [(Laws.Step.start?_bare typed).2] at looped

/-- The program's identifiers are unique: no two of its elements share a header identifier, and no boundary of its
elements has an identifier that names an element. It is the IL contract that `Boundary.id` "is unique in the program,
as `Header.id` is" (`Kernel/IL/Types.lean:118`), which compiled programs satisfy and the codec does not check: an
element and a boundary Event each carry an `xsd:ID`, and the reader refuses a document with a duplicate identifier by
`parser.warning` (`packages/bpmn-source/src/kernel-reader/schema.ts:12-15`); assembling a called process renames its
element and boundary identifiers alike by their deployment (`carriedId`,
`packages/bpmn-source/src/kernel-reader/assembly.ts:27`, applied at `:128`, `:139` and `:235`), which keeps distinct
identifiers distinct. A reservation is an occurrence of its identifier under the element role (`State.reserve`), so a
boundary or a start Event whose identifier named a Multi-Instance Activity could reserve an occurrence of that
Activity, which is no instance, in an instance's scope occurrence: the statements that read instance identity
(`InstancesPlaced`) are false of programs that break the contract, and take it as a model premise (root decision,
2026-11-14). On `RunsShaped` and the lane's
other statements the premise comes from the invariant's proof, which needs it, and narrows no admitted program. The
boundary clause ranges over every element the program lists, since a firing finds its boundary among them all
(`Program.boundary?`).
A cross-cone premise (guard 15), composed with its discharge in `scripts/kernel-compositions.lean`. -/
structure IdsUnique (program : Program) : Prop where
  headers : (program.elements.map (·.header.id)).Nodup
  boundaries : ∀ element ∈ program.elements, ∀ envelope, element.envelope? = some envelope →
    ∀ boundary ∈ envelope.boundaries, program.element? boundary.id = none

/-! ## Entry and generation -/

/-- One slot per item or per count, fixed on entry, and never none: an empty collection completes the Activity at once
with no instance (§13.3.7, `PMI-ENTER-01`, `SMI-ENTER-01`). -/
def Generated (run : MultiInstanceRun) (count : Nat) : Prop :=
  run.instances.length = count ∧ 0 < count

/-- While a body runs, its snapshot, slot count and identity never change, and a filled slot keeps its output whatever
the completion order (`SMI-ITERATE-01`, `PMI-COMPLETE-01`). -/
structure SnapshotFixed (before after : MultiInstanceRun) : Prop where
  collection : (after.members, after.strings) = (before.members, before.strings)
  count : after.instances.length = before.instances.length
  scope : after.scope = before.scope
  element : after.element = before.element
  occurrence : after.occurrence = before.occurrence
  filledStays : ∀ (index : Nat) (output : Option Value), before.instances[index]? = some (.completed output) →
    after.instances[index]? = some (.completed output)

/-- The body occurrence is present under the body role; every running instance has a scope occurrence of its own,
directly below the body's, and no two slots share one (§13.3.7; CIB makes each instance a scope under the body). -/
structure Owned (s : State) (run : MultiInstanceRun) : Prop where
  body : ∃ occurrence ∈ s.occurrences, occurrence.id = run.occurrence ∧ occurrence.element = run.element ∧
    occurrence.role = .multiInstanceBody
  bodyScope : run.scope ∈ s.scopes.map (·.id)
  instanceScopes : ∀ (index : Nat) (scope : ScopeOccurrenceId), run.instances[index]? = some (.active scope) →
    ∃ owned ∈ s.scopes, owned.id = scope ∧ owned.parent = some run.scope
  ownScopes : ∀ (first second : Nat) (scope : ScopeOccurrenceId), run.instances[first]? = some (.active scope) →
    run.instances[second]? = some (.active scope) → first = second

/-- The body's scope occurrence belongs to the body occurrence, which entered it (`MultiInstance.enterBody`),
so removing the body occurrence removes the scope occurrence and every instance below it (§13.3.7). -/
def BodyOwns (s : State) (run : MultiInstanceRun) : Prop :=
  ∀ entry ∈ s.scopes, entry.id = run.scope → entry.occurrence = some run.occurrence

/-- An active instance's scope occurrence belongs to no occurrence: the body enters it and leaves it itself when the
instance completes (`MultiInstance.beginInstances`, `MultiInstance.instanceCompleted`), so no occurrence's removal
leaves it while its slot is active. -/
def InstancesUnowned (s : State) (run : MultiInstanceRun) : Prop :=
  ∀ scope, Iteration.active scope ∈ run.instances → ∀ entry ∈ s.scopes, entry.id = scope → entry.occurrence = none

/-- An active instance's scope occurrence is no called instance's root: the body enters it directly below its own
(`MultiInstance.beginInstances`), so its instances count their activations in the body's process instance
(`Laws.State.instanceOf_child`), which the commit's numbering of one body's instances in item order reads. -/
def InstancesUncalled (s : State) (run : MultiInstanceRun) : Prop :=
  ∀ scope, Iteration.active scope ∈ run.instances → ∀ entry ∈ s.scopes, entry.id = scope → entry.calledInstance = none

/-- One running body per body occurrence: the slot record of an occurrence is the one `MultiInstance.runOf?` finds. It
holds of every state (`runsKeyed`), since the records are keyed by their body occurrence. -/
def RunsKeyed (s : State) : Prop :=
  (s.slots.multiInstances.map (·.occurrence)).Nodup

/-- The list view's body occurrences are its map's keys, which are distinct. -/
theorem runsKeyed (s : State) : RunsKeyed s :=
  Laws.State.multiInstanceList_nodup _

/-- `earlier` is numbered below `later` once `later` is: a committed `later` has a committed `earlier` below it, and a
pending `later` (`Issue.fresh`) is still to be numbered, which the commit does above every committed activation of its
slot, in item order among one body's instances (`Step.activationPlace`, KD5). -/
def CommittedBelow (earlier later : Issue) : Prop :=
  ∀ m, later = .committed m → ∃ n, earlier = .committed n ∧ n < m

/-- The instances of one body are numbered in item order: of two active slots, the instance in the earlier slot's scope
occurrence has the lower activation, once both are committed, and a later slot's instance is committed only after the
earlier one's (`CommittedBelow`); in a committed state, which holds no pending activation, that is the order of their
numbers. An instance is an occurrence under the element role carrying the continuation `.multiInstance` of the
body occurrence, which its begin carries (`MultiInstance.beginInstances`); an instance's `asyncAfter` job anchor carries
it too, on the job counter, which numbers apart (R-04, `State.openInstanceAfterJob`); that an occurrence of the Activity in an
instance's scope occurrence is its instance is `InstancesPlaced`, and the two together number every occurrence of the
Activity in the slots' scope occurrences (`numbered_of_placed`). The activation counter runs across the whole Process
instance, so an instance's activation is `offset + index + 1` only while no other body of the element begins instances
in between, and only the order within a body is its own: two concurrent bodies interleave their numbers
([Multi-Instance, entry and generation](../../../docs/kernel/semantics/MULTI-INSTANCE-SEMANTICS-SPEC.md#entry-and-generation),
the instance activation item, and its witness `multi-instance-nesting/parallel-sequential-sites-in-order`). -/
def NumberedInOrder (s : State) (run : MultiInstanceRun) : Prop :=
  ∀ (first second : Nat) (firstScope secondScope : ScopeOccurrenceId), first < second →
    run.instances[first]? = some (.active firstScope) → run.instances[second]? = some (.active secondScope) →
    ∀ earlier ∈ s.occurrences, ∀ later ∈ s.occurrences, earlier.scope = firstScope → later.scope = secondScope →
      earlier.continuation = .multiInstance run.occurrence → later.continuation = .multiInstance run.occurrence →
      earlier.role = .element → later.role = .element →
      CommittedBelow earlier.activation later.activation

/-- The instance at `index` of the body occurrence `body` awaits its `asyncAfter` job (R-04) in `state`: the body's
record keeps the instance's writes. -/
def Awaits (state : State) (body : OccurrenceId) (index : Nat) : Prop :=
  ∃ run ∈ state.slots.multiInstances, run.occurrence = body ∧ (run.awaiting[index]?).isSome = true

/-- Instance identity: an occurrence of the body's element under the element role in an active instance's scope
occurrence is that instance, continuing into the body (§13.3.7; CIB runs each instance in an execution of its own below
the body's). It states identity, not isolation: what else stands in an instance's scope occurrence is left unstated,
since the numbering needs only identity (`numbered_of_placed`). -/
def InstancesPlaced (s : State) (run : MultiInstanceRun) : Prop :=
  ∀ scope, Iteration.active scope ∈ run.instances → ∀ o ∈ s.occurrences, o.scope = scope → o.element = run.element →
    o.role = .element → o.continuation = .multiInstance run.occurrence

/-- Numbered instances, each the one occurrence of the body's element under the element role in its scope occurrence,
number every such occurrence in the slots' scope occurrences in item order. -/
theorem numbered_of_placed {s : State} {run : MultiInstanceRun} (numbered : NumberedInOrder s run)
    (placed : InstancesPlaced s run) :
    ∀ (first second : Nat) (firstScope secondScope : ScopeOccurrenceId), first < second →
      run.instances[first]? = some (.active firstScope) → run.instances[second]? = some (.active secondScope) →
      ∀ earlier ∈ s.occurrences, ∀ later ∈ s.occurrences, earlier.scope = firstScope → later.scope = secondScope →
        earlier.element = run.element → later.element = run.element → earlier.role = .element →
        later.role = .element → CommittedBelow earlier.activation later.activation :=
  fun first second firstScope secondScope lower one two earlier earlierIn later laterIn atFirst atSecond earlierElement
      laterElement earlierRole laterRole =>
    numbered first second firstScope secondScope lower one two earlier earlierIn later laterIn atFirst atSecond
      (placed firstScope (List.mem_of_getElem? one) earlier earlierIn atFirst earlierElement earlierRole)
      (placed secondScope (List.mem_of_getElem? two) later laterIn atSecond laterElement laterRole) earlierRole laterRole

/-! ## Queued instance begins

An instance's begin waits in a queue from its body's entry or from its predecessor's completion until the closure
reaches it, so whether instances number in item order depends on the order of the begins still queued. A committed
running state queues nothing, so these are inductive strengthening (root decision, 2026-11-14). -/

/-- The queued begin `request` begins a fresh instance in slot `index` of `run`: a release names the instance staged
there (R-01), numbered at generation, so its begin takes no place in the slot order. -/
def QueuedFor (run : MultiInstanceRun) (index : Nat) (request : BeginRequest) : Prop :=
  request.continuation = .multiInstance run.occurrence ∧ run.instances[index]? = some (.active request.scope) ∧
    request.reserved = none

/-- The order of the begins of `run` still queued (DC4, root decision 2026-11-19), which reads no run log: the
Multi-Instance feature queues a body's begins in one micro-step, as one batch (`deferBegins` is the one queuer of deferred
begins, guard 17), so the running batch lists them in slot order, signals in increasing slots and deferred begins in
decreasing ones (`signals`, `tokens`, `queues`, facts of the batch alone); a body's begins are never both in the running
batch and keyed (`apart`); and once keyed they are siblings under the unit that queued them, so their keys order them:
begin signals in breadth-first key order (`keyedSignals`), which is their index order, deferred begins by their index in
the batch, the higher first (`keyedTokens`), and every keyed begin signal below every keyed deferred begin
(`keyedQueues`). The closure takes queued begins in that order: signals breadth-first (`Step.firstBreadth`) and deferred
begins last queued first (`Step.latest`). -/
structure BeginsOrdered (s : State) (run : MultiInstanceRun) : Prop where
  signals : ∀ first second first' second', Laws.State.Precedes s.batchSignals (.begin first) (.begin second) →
    QueuedFor run first' first → QueuedFor run second' second → first' < second'
  tokens : ∀ first second first' second', Laws.State.Precedes s.batchTokens (.begin first) (.begin second) →
    QueuedFor run first' first → QueuedFor run second' second → second' < first'
  queues : ∀ first second first' second', Signal.begin first ∈ s.batchSignals → Token.begin second ∈ s.batchTokens →
    QueuedFor run first' first → QueuedFor run second' second → first' < second'
  apart : ∀ first second first' second', (Signal.begin first ∈ s.batchSignals ∨ Token.begin first ∈ s.batchTokens) →
    QueuedFor run first' first → ∀ unit : UnitKey,
    (s.queuedSignals[unit]? = some (Signal.begin second) ∨ s.queuedTokens[unit]? = some (Token.begin second)) →
    QueuedFor run second' second → False
  keyedSignals : ∀ (one two : UnitKey) first second first' second',
    s.queuedSignals[one]? = some (Signal.begin first) → s.queuedSignals[two]? = some (Signal.begin second) →
    QueuedFor run first' first → QueuedFor run second' second → UnitKey.breadth.val one two = .lt → first' < second'
  keyedTokens : ∀ (one two : UnitKey) first second first' second',
    s.queuedTokens[one]? = some (Token.begin first) → s.queuedTokens[two]? = some (Token.begin second) →
    QueuedFor run first' first → QueuedFor run second' second →
    ∃ (unit : UnitKey) (a b : Nat), one = unit.tokenUnit a ∧ two = unit.tokenUnit b ∧ (a < b → second' < first')
  keyedQueues : ∀ (one two : UnitKey) first second first' second',
    s.queuedSignals[one]? = some (Signal.begin first) → s.queuedTokens[two]? = some (Token.begin second) →
    QueuedFor run first' first → QueuedFor run second' second → first' < second'

/-- What the instances' begins still queued need for the numbering: every body's element loops; an occurrence
continuing into a body under the element role in one of its active instances' scope occurrences is an occurrence of the
body's element (`continued`), stated only there, and only of the element role, since an instance's `asyncAfter` anchor
continues into its body there on the job counter (R-04), since an arrival or a re-entry opens its slots in scope occurrences no occurrence lies
in yet and so needs no fact of occurrences elsewhere; a queued fresh instance begin targets an active slot of its body,
while that slot's scope occurrence stands, with the body's element (`targets`); a queued release (R-01) names an
instance numbered at generation, which lies in the scope occurrence it begins in and continues as it does
(`released`); no queued begin into an instance's scope occurrence begins a
reservation of the body's element under the element role other than a staged instance it continues as, and every reservation continues
by its flows or into a body (`reserved`, `reservations`), and no reservation still to be made names a looping element,
as a boundary's or an Event's never does under `IdsUnique` (`occurs`); each body's queued begins are in slot order
(`ordered`), and begins are deferred only under `declarationDepthFirst` (`deferred`); and every instance, begun or
staged, lies in a slot below every unreserved one still queued (`above`), an instance read again under the element
role. -/
structure BeginsQueued (program : Program) (s : State) : Prop where
  looped : ∀ run ∈ s.slots.multiInstances, ∃ loop, LoopOf program run.element loop
  continued : ∀ run ∈ s.slots.multiInstances, ∀ o ∈ s.occurrences, o.continuation = .multiInstance run.occurrence →
    o.role = .element → Iteration.active o.scope ∈ run.instances → o.element = run.element
  targets : ∀ request, Laws.State.Queued s request → request.reserved = none → ∀ body,
    request.continuation = .multiInstance body → request.scope ∈ Laws.State.scopeIds s →
    ∃ run ∈ s.slots.multiInstances, run.occurrence = body ∧ request.element = run.element ∧
      Iteration.active request.scope ∈ run.instances
  released : ∀ request, Laws.State.Queued s request → ∀ id, request.reserved = some id → ∀ body,
    request.continuation = .multiInstance body → ∀ o ∈ s.occurrences, o.id = id →
      o.scope = request.scope ∧ request.continuation = o.continuation
  reserved : ∀ request, Laws.State.Queued s request → ∀ run ∈ s.slots.multiInstances,
    Iteration.active request.scope ∈ run.instances → ∀ id, request.reserved = some id → ∀ o ∈ s.occurrences,
      o.id = id → o.element = run.element → o.role = .element → o.begun = false →
      Laws.State.StagedInstance o ∧ request.continuation = o.continuation
  reservations : ∀ o ∈ s.occurrences, o.begun = false → o.continuation = .flow ∨ ∃ body, o.continuation = .multiInstance body
  occurs : ∀ element, OccurPending s element → ∀ loop, ¬ LoopOf program element loop
  ordered : ∀ run ∈ s.slots.multiInstances, BeginsOrdered s run
  deferred : program.options.branchSchedule = .orderInvariant → ∀ request, Token.begin request ∉ Laws.State.allQueuedTokens s
  above : ∀ run ∈ s.slots.multiInstances, ∀ request (index queued : Nat) scope, Laws.State.Queued s request →
    QueuedFor run queued request → run.instances[index]? = some (.active scope) →
    (∃ o ∈ s.occurrences, o.scope = scope ∧ o.continuation = .multiInstance run.occurrence ∧ o.role = .element) →
      index < queued

/-- No reservation names a looping element: a reservation keeps the activation it was numbered with when it begins
(`State.startReserved`, `State.beginOccurrence`), so one of a looping element begun after a fresh instance would journal
a lower activation after a higher one (`BeginsInOrder`). It is inductive strengthening beside the begins still queued,
established because every reservation names a `Laws.IL.Reservable` element or a boundary's identifier
(`Laws.IL.BoundaryOf`), which `IdsUnique` keeps apart from looping elements (root decision, 2026-11-14). -/
def UnbegunUnlooped (program : Program) (s : State) : Prop :=
  ∀ o ∈ s.occurrences, o.begun = false → o.role = .element →
    (Laws.State.StagedInstance o ∧ program.stagesInstances o.element = true) ∨
      ∀ loop, ¬ LoopOf program o.element loop

/-- Under `MultiInstanceCounters.cibLocals` each instance's scope occurrence is entered holding `loopCounter`, its
zero-based index (CIB-INT-0018, `MultiInstanceActivityBehavior:76-78`): every active slot of `after` whose scope
occurrence was issued since `before` has a variable set there binding it. -/
def SlotsCounted (before after : State) : Prop :=
  ∀ run ∈ after.slots.multiInstances, ∀ (index : Nat) (scope : ScopeOccurrenceId),
    run.instances[index]? = some (.active scope) → ¬ Laws.State.ScopeIssued before scope →
    ∃ entries, after.variables[scope]? = some entries ∧ entries["loopCounter"]? = some (Value.int index .integer)

/-- The number of a body's filled slots. -/
def filledCount (run : MultiInstanceRun) : Nat :=
  (run.instances.filter fun
    | .completed _ => true
    | .waiting => false
    | .active _ => false).length

/-- The number of a body's active instances as CIB counts them: never below 1 in sequential mode
(`SequentialMultiInstanceActivityBehavior:38-45`), the unfilled slots in parallel mode
(`ParallelMultiInstanceActivityBehavior:84-87`). -/
def activeCount (mode : MultiInstanceMode) (run : MultiInstanceRun) : Nat :=
  match mode with
  | .sequential => 1
  | .parallel => run.instances.length - filledCount run

/-- Under `MultiInstanceCounters.cibLocals` the counters a completing instance reads are CIB's (CIB-INT-0018): the
locals of its scope occurrence, `instanceLocals`, bind `loopCounter` to its zero-based `index`, and the locals of the body's
scope occurrence, `bodyLocals`, the count, the active instances and the filled slots of `run`
(`MultiInstanceActivityBehavior:196-204`). -/
def CountersHeld (instanceLocals bodyLocals : List (String × Value)) (run : MultiInstanceRun) (loop : MultiInstance)
    (index : Nat) : Prop :=
  instanceLocals.lookup "loopCounter" = some (.int index .integer) ∧
    bodyLocals.lookup "nrOfInstances" = some (.int run.instances.length .integer) ∧
    bodyLocals.lookup "nrOfActiveInstances" = some (.int (activeCount loop.mode run) .integer) ∧
    bodyLocals.lookup "nrOfCompletedInstances" = some (.int (filledCount run) .integer)

/-- Instances begin in generation order: within one input's journal the start facts of `element` in the process
instance `processInstance` carry increasing activations, so with `NumberedInOrder` the instance of item `k` begins before
the instance of item `k + 1`. The lane states it, in both modes, under `declarationDepthFirst` only: under `orderInvariant` the
commit numbers activations in issue order (KD5), and a parallel body's begins follow the closure's run order, which item
order does not bound. -/
def BeginsInOrder (facts : List StartedFact) (processInstance : InstanceName) (element : ElementId) : Prop :=
  ((facts.filter fun fact => fact.occurrence.processInstanceId == processInstance &&
      fact.occurrence.element == element && fact.occurrence.role.isElement).map
    (·.occurrence.activation)).Pairwise (compare · · = .lt)

/-! ## Slot shapes -/

/-- A sequential body runs one instance at a time: the slots before the running one are filled, those after it wait
(§13.3.7, Table 10.29). -/
def SequentialSlots (run : MultiInstanceRun) : Prop :=
  ∃ filled current waiting, run.instances = filled ++ current ++ waiting ∧
    (∀ slot ∈ filled, ∃ output, slot = .completed output) ∧ current.length ≤ 1 ∧
    (∀ slot ∈ current, ∃ scope, slot = .active scope) ∧ ∀ slot ∈ waiting, slot = .waiting

/-- A parallel body generates every instance together, so no slot waits; when each begins is the branch schedule's. -/
def ParallelSlots (run : MultiInstanceRun) : Prop :=
  ∀ slot ∈ run.instances, slot ≠ .waiting

/-- A filled slot holds what its instance submitted (`SMI-ITERATE-01`, `PMI-COMPLETE-01`): an output whenever the loop
names an output data item, and a String when the input collection is a String List, whose output collection holds
Strings only (`MultiInstance.submitted`). -/
def OutputsFit (run : MultiInstanceRun) (loop : MultiInstance) : Prop :=
  ∀ output, Iteration.completed output ∈ run.instances → (loop.outputDataItem.isSome → output.isSome) ∧
    ∀ value, output = some value → run.strings = true → ∃ text, value = .string text

/-! ## Completion and output -/

/-- The output collection is written only once every slot is filled, and lists each instance's output in item order,
duplicates kept (`SMI-COMPLETE-01`, `PMI-FINISH-01`); `none` is no collection written. -/
def Collects (run : MultiInstanceRun) : Option (List Value) → Prop
  | some outputs => run.instances = outputs.map fun output => .completed (some output)
  | none => ∃ slot ∈ run.instances, ∀ output, slot ≠ .completed (some output)

/-- The output collection keeps the form of the input: a String List stays a String List. -/
def FormKept : Value → Value → Prop
  | .stringList _, right =>
    match right with
    | .stringList _ => True
    | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .string _ | .list _ | .map _ => False
  | .list _, right =>
    match right with
    | .list _ => True
    | .null _ | .bool _ | .int _ _ | .decimal _ _ | .double _ | .date _ | .string _ | .stringList _ | .map _ => False
  | .null _, _ | .bool _, _ | .int _ _, _ | .decimal _ _, _ | .double _, _ | .date _, _ | .string _, _ | .map _, _ => False

/-- Under `CollectionRead.sequentialReread` a later sequential instance holds the item at its index in the collection
`current` read as it is generated, while the slot count stays the entry count and `run.members` the entry members
(`SnapshotFixed`): a grown collection adds no instance, and one shorter than the index generates none (CIB-INT-0043). -/
def RereadItem (run : MultiInstanceRun) (current : List Value) (index : Nat) (item : Value) : Prop :=
  index < run.instances.length ∧ current[index]? = some item

end Kernel.Laws.MultiInstance
