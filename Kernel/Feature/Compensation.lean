module

public import Kernel.Hooks
public import Kernel.IL.Footprint
public import Kernel.IL.Paths
public import Kernel.Feature.Compensation.Kept

/-! # Compensation and Transaction cancellation

Owns `FeatureSlots.compensation`. An Activity or Scope with a compensation handler that completes is retained in the
scope occurrence it completed in, together with the context its handler restores: for a Sub-Process whose handler is a
Compensation Event Sub-Process, its own variables as they were when it completed ("snapshot data … associated with the
parent Activity", [BPMN 2.0.2 §13.5.5](../../docs/reference/bpmn-2.0.2/README.md); CIB copies only them,
`CompensationUtil.java:118-124`), and for an instance of a Multi-Instance Sub-Process also the locals of its own
iteration scope occurrence whose names those lack, its item and `loopCounter` ("for each instance the dedicated snapshot
is restored", §13.5.5; CIB-DEV-0014); every other name the handler reads live through its context's chain (D9), and a
write to a restored name lands in the context's copy. A boundary handler restores none.

A trigger (`Signal.compensate`) takes every record visible from its scope occurrence (`visibleScopes`), or its target's,
and runs their handlers, each begun in a context scope occurrence of its own inside that one, holding the restored
context, with continuation `.compensation`. Order (§13.5.5): when A's record completed before B's, a Sequence Flow from
A or from a boundary Event of A to B, a name B reads that A can write, or A and B being records of one subject makes B's
handler complete before A's starts (`precedes`); handlers without such a dependency run concurrently, so every pending
handler none of whose successors is still pending or running starts at once, in program order. Which record completed
first is `completedBefore`'s: under `BranchSchedule.orderInvariant` the closure, then the program's structural order, never
the order a closure ran its units in (DC15 (c)). Once the last handler has completed, the trigger continues as its
thrower asked.

Under `ImplicitCompensation.everySubProcess` (I5) a completed Sub-Process without a handler that holds records is
retained as one group record without a handler: compensating it runs its children as a nested run in a context holding
the Sub-Process's own variables, which resumes the outer run once they all completed (`RunEnd.group`).

A handler that an Error leaves uncaught fails the process instance: every token, item and occurrence is removed and
the failure is published. BPMN 2.0.2 §13.3.2 leaves this open; it is the interpretation COMPH-FAIL-01 of the
[trigger account](../../docs/kernel/semantics/COMPENSATION-SEMANTICS-SPEC.md).
-/

public section

namespace Kernel.Feature.Compensation

/-- The scope occurrence of the Scope element `occurrence` is; a Call's or Activity's owned scope holds no records
that outlive it. -/
def ownedScope? (ctx : Ctx) (occurrence : Occurrence) (state : State) : Option ScopeOccurrence :=
  if ((ctx.program.element? occurrence.element).bind (·.scope?)).isSome then
    (state.ownedBy occurrence.id).head?
  else none

/-- Whether `occurrence` is an instance of a Multi-Instance Activity: it completes in its own iteration scope
occurrence, the one `Iteration.active` names, holding its item and, under `cibLocals`, its `loopCounter`. -/
def isInstance (occurrence : Occurrence) (state : State) : Bool :=
  runsAsInstance state occurrence.element occurrence.scope

/-- Whether `occurrence` is the body of a loop that may not be compensated, since its end cancels instances it began
(BPMN 2.0.2 §13.3.7; CIB-INT-0048). Its run still stands: the pipeline removes it with the occurrence, after
`Hooks.completed`. -/
def cancelledInstances (ctx : Ctx) (occurrence : Occurrence) (state : State) : Bool :=
  match ctx.program.options.cancelledInstanceCompensation with
  | .notCompensable => (state.slots.multiInstanceMap[occurrence.id]?).any (·.cancelsInstances)
  | .compensable => false

/-- Where a completion retains its record, and with which handler (D6, I9): an instance of a Multi-Instance Activity
completes in its own iteration scope occurrence, which `MultiInstance.instanceCompleted` leaves, so a Sub-Process
instance's record goes to that occurrence's parent, the body's instance-holding `MultiInstanceRun.scope`, and a Task or
Call instance retains none (`none`), since §13.5.5 compensates a Multi-Instance Activity "only once", by its body's
record; a completed Multi-Instance Sub-Process body retains the group of its instance records without the handler,
which they carry (§10.7.2: compensation "individually triggers compensation for all instances"). A body that ends while
instances it began still run retains none under `CancelledInstanceCompensation.notCompensable` (`cancelledInstances`), so
its instances' records go with the scope occurrence it owns. A Sub-Process an interrupting Event Sub-Process ended
retains none, since it never completed (`State.interruptedIn`, §13.3.2). A job's anchor retains none: it stands for no activity
instance, and its element's own completion retained the record already. -/
def placement (ctx : Ctx) (occurrence : Occurrence) (state : State) : Option (Option ElementId × ScopeOccurrenceId) :=
  let element := ctx.program.element? occurrence.element
  -- Admission admits at most one handler (`compensation.handlerCount`).
  let handler := (element.bind (·.envelope?)).bind (·.compensationHandlers.head?)
  let looping := ((element.bind (·.envelope?)).bind (·.multiInstance)).isSome
  let isScope := (element.bind (·.scope?)).isSome
  if occurrence.role.isJob || state.interruptedIn occurrence.id then none
  else if isInstance occurrence state then
    if isScope then some (handler, ((state.scopeOf? occurrence.scope).bind (·.parent)).getD occurrence.scope)
    else none
  else if cancelledInstances ctx occurrence state then none
  else if looping && isScope then some (none, occurrence.scope)
  else some (handler, occurrence.scope)

/-- The order the readers of the retained records take them in, never their storage order (K12w census, KD1): under
`declarationDepthFirst` by completion, the order §13.5.5 reads (I1), through the closure's position order (DC13), under
`orderInvariant` by the subject's key, which no schedule changes. -/
def retainedBefore (ctx : Ctx) (record other : Compensable) : Bool :=
  match ctx.program.options.branchSchedule with
  | .declarationDepthFirst => ctx.positionLe record.completion other.completion
  | .orderInvariant =>
    let name (key : OccurrenceKey) : OccurrenceName :=
      { processInstanceId := key.processInstanceId, element := key.element, activation := key.activation, role := key.role }
    match compare (name record.occurrence) (name other.occurrence) with
    | .lt => true
    | .gt => false
    | .eq => record.occurrence.role.isElement || other.occurrence.role.isBody

/-- `Hooks.completed`, before the pipeline disposes of the owned scope: a completed Scope's inner records stay
compensable (BPMN 2.0.2 §13.5.5). A Scope with a handler keeps them as the children its handler may trigger; one
without keeps them as a group under `ImplicitCompensation.everySubProcess` (I5) or as a Multi-Instance body (I9), else
they move to the parent. A Compensation Event Sub-Process, the handler inside its subject, and a group restore the
completed Scope's own variables ("snapshot data"), and for a Multi-Instance Sub-Process instance also the locals of its
own iteration scope occurrence whose names those lack, its item and, under `cibLocals`, its `loopCounter` (§13.5.5: "for
each instance the dedicated snapshot is restored"; §10.3.8 assigns both to each inner instance); a boundary handler
restores none (§13.5.5: it "can only perform black-box compensation"), so it reads the item live. -/
def completed (ctx : Ctx) (occurrence : Occurrence) (state : State) : Outcome :=
  match placement ctx occurrence state with
  | none => .ok state
  | some (handler, target) =>
    let owned := ownedScope? ctx occurrence state
    let compensation := state.slots.compensation
    let inner := ((owned.map fun scope => compensation.retainedWithin [scope.id]).getD []).mergeSort (retainedBefore ctx)
    -- Moving no record leaves the retained records unwritten, so the commit renames none of them (`State.retain`'s mark).
    if handler.isNone && inner.isEmpty then .ok state else
    let body := ((ctx.program.element? occurrence.element).bind (·.envelope?)).any (·.multiInstance.isSome)
    let grouped := (ctx.program.options.implicitCompensation == .everySubProcess || body) && !inner.isEmpty
    let taken := inner.map (·.completion)
    if handler.isNone && !grouped then
      .ok (state.retain taken (inner.map fun record => { record with scope := target }))
    else
      let (state, completion) := state.issuePosition
      let inside := handler.all fun handler =>
        ((ctx.program.element? handler).bind (·.header.parent)) == some occurrence.element
      let locals (scope : ScopeOccurrenceId) := state.variables.getD scope ∅
      let own := (owned.map (locals ·.id)).getD ∅
      let iteration := if isInstance occurrence state then locals occurrence.scope else ∅
      let snapshot := if inside then iteration.foldl (fun kept name value => kept.insertIfNew name value) own else ∅
      let record : Compensable :=
        { subject := occurrence.element, handler, scope := target, occurrence := state.keyOf occurrence, completion,
          closure := state.completionBase, rank := ctx.issueRank completion, snapshot, children := childRecords (inner.flatMap keptRecords) }
      .ok (state.retain taken [record])

/-- Whether a completion's place in its closure's run order (`Compensable.rank`) comes strictly first. -/
def rankBefore (rank other : Nat × Nat) : Bool :=
  rank.1 < other.1 || (rank.1 == other.1 && rank.2 < other.2)

/-- Whether `record` completed before `other` in the order §13.5.5 reads: a record of an earlier closure first; of one
closure the one of the earlier place in the closure's run order (`rank`, DC13), which under `declarationDepthFirst` is
the order they completed in, as CIB numbers them, and under `orderInvariant` ties; and of one place the one whose
subject the other's structurally follows (`structurallyBefore`, DC15 (c), candidate (iii)), so under `orderInvariant`
no schedule changes it, and two records the structural order leaves unordered, one subject's included, have no order
(I1 (d)). The schedule's choice is `Ctx.issueRank`'s, made where the record is stamped; this order reads none. -/
def completedBefore (ctx : Ctx) (record other : Compensable) : Bool :=
  record.closure < other.closure || record.closure == other.closure &&
    (rankBefore record.rank other.rank ||
      record.rank == other.rank && structurallyBefore ctx.program record.subject other.subject)

/-- Whether `reader` read nothing `writer` wrote in a process instance: `reader` begins there once (`beginsOnce`) and `writer` only
after it (`beginsAfter`), so what it read as it began was there before, and `writer` writes nothing it may read later
(`laterReads`). It asks the program only: a record's activation number changes as its closure commits, and the order may not. -/
def readsBefore (program : Program) (reader writer : ElementId) : Bool :=
  beginsOnce program reader && beginsAfter program reader writer && !(laterReads program reader).meets (subjectData program writer).writes

/-- `record`'s subject ran before `other`'s in a way §13.5.5 orders, so `other`'s handler completes before `record`'s
starts: (b) a Sequence Flow path (`flowReaches`) leads from a boundary Event attached to `record`'s subject to
`other`'s, a different one, whose record may complete while the subject still runs; or `record` completed first
(`completedBefore`) and (a) a Sequence Flow path leads from its subject to `other`'s, (c) `other`'s subject reads a
name `record`'s can write (`subjectData`), or (d) both are records of one subject. (c) leaves out what `other`
cannot have read (`readsBefore`). -/
def precedes (ctx : Ctx) (record other : Compensable) : Bool :=
  (record.subject != other.subject && flowReaches ctx.program ((((ctx.program.element? record.subject).bind (·.envelope?)).map
    fun envelope => envelope.boundaries.map (·.id)).getD []) other.subject) ||
    (completedBefore ctx record other &&
      (record.subject == other.subject || flowReaches ctx.program [record.subject] other.subject ||
        (!readsBefore ctx.program other.subject record.subject &&
          (subjectData ctx.program other.subject).reads.meets (subjectData ctx.program record.subject).writes)))

def position (ctx : Ctx) (element : ElementId) : Nat :=
  (ctx.program.elements.map (·.header.id)).idxOf element

/-- The recursion bound of `advance` for a unit of the run in, or holding a context in, `scope`: a nested run starts at
most once per element nesting level, and a run's end resumes at most the runs whose contexts hold it, each in the parent
of the scope occurrence of the one it resumes from (`RunPlaced`), so at most `scope`'s depth of them. It reads that run's
own key, never the other runs, so no compensation unit's footprint meets every other's (K0.12). -/
def runBound (ctx : Ctx) (scope : ScopeOccurrenceId) : Nat :=
  2 * (ctx.program.elements.length + scope.spine.level) + 2

/-- Whether `run` is the one `trigger` started in `scope`. Two runs may share a scope occurrence (#103), never a trigger
there: a nested group run has a context of its own. -/
def isRun (scope : ScopeOccurrenceId) (trigger : OccurrenceName) (run : CompensationRun) : Bool :=
  run.scope == scope && run.trigger == trigger

/-- The completion positions of `records` whose handler waits for two or more of the others (`precedes`), each with its
readiness ordinal, its place among them in `records`' order, the run's record order (`retainedBefore`): their start is
readiness work under `BranchSchedule.orderInvariant` (DC30, `CompensationRun.joins`). -/
def joinsOf (ctx : Ctx) (records : List Compensable) : Records Nat :=
  ((records.filter fun record => 2 ≤ (records.filter (precedes ctx record ·)).length).zipIdx).foldl
    (fun joins (record, ordinal) => joins.insert record.completion ordinal) ∅

/-- `state` with the handler context `context` no longer running in `owner`, the run holding it. -/
def unhold (context : ScopeOccurrenceId) (owner : CompensationRun) (state : State) : State :=
  state.unholdRun owner.key context

/-- `state` with the handler context `context` left and no longer running in `owner`, the run holding it. -/
def leaveContext (ctx : Ctx) (context : ScopeOccurrenceId) (owner : CompensationRun) (state : State) : State :=
  unhold context owner (state.leaveScope ctx.positionLe context)

/-- The joins of `run` (`CompensationRun.joins`) that may start and whose readiness is not yet queued, under
`BranchSchedule.orderInvariant` (DC30): each starts in a readiness unit of its own, keyed by its index in the joins,
never in whichever handler's completion the closure ran last; none under `declarationDepthFirst`, where CIB starts it in
the operation that ends its last predecessor. -/
def newlyReady (ctx : Ctx) (run : CompensationRun) : List Issue :=
  match ctx.program.options.branchSchedule with
  | .declarationDepthFirst => []
  | .orderInvariant =>
    let remaining := run.pending.values ++ run.running.values
    ((run.pending.values.filter fun record => run.joins.contains record.completion &&
      !run.readied.contains record.completion && !remaining.any (precedes ctx record ·)).map (·.completion)).mergeSort
      fun completion other => run.joins.getD completion 0 ≤ run.joins.getD other 0

/-- `run` with the joins that may now start marked readied (`newlyReady`). -/
def marked (ctx : Ctx) (run : CompensationRun) : CompensationRun :=
  { run with readied := (newlyReady ctx run).foldl (fun readied completion => readied.insert completion ()) run.readied }

/-- The readiness signal of the join of completion position `completion` in `run` (`newlyReady`), at its readiness
ordinal. -/
def joinReady (run : CompensationRun) (completion : Issue) : Signal :=
  .compensationReady run.scope run.trigger (run.joins.getD completion 0)

/-- Under `BranchSchedule.orderInvariant`, whether leaving the handler or group context `context` ends `owner`, the run
holding it: nothing else of it is pending or running, so its end, which lands in whichever of its handlers the closure
completed last (probe P17 W2), runs as a readiness unit of its own, at the joins' length (`Signal.compensationReady`);
the run holds the left context as running until then, so between the two it is neither settled nor ended. Never under
`declarationDepthFirst`, where CIB goes on in the operation that ends the last handler: it signals the waiting thrower
there (`PvmExecutionImpl.java:415-426`), which leaves once no compensating execution remains
(`CompensationEventActivityBehavior.java:66-77`). -/
def endsRun (ctx : Ctx) (context : ScopeOccurrenceId) (owner : CompensationRun) : Bool :=
  match ctx.program.options.branchSchedule with
  | .declarationDepthFirst => false
  | .orderInvariant => owner.pending.isEmpty && (owner.running.erase context).isEmpty

/-- `context` left and its run's end queued as readiness work, the context held until then (`endsRun`). -/
def holdEnd (ctx : Ctx) (context : ScopeOccurrenceId) (owner : CompensationRun) (state : State) : State :=
  (state.leaveScope ctx.positionLe context).signal (.compensationReady owner.scope owner.trigger owner.joins.size)

/-- The priority of the job `beginHandler` stands for `handler` in its context `context` (R-07, R-43), `none` where the
handler stands none: CIB evaluates it as it creates the job on the compensating execution, whose variables are the
snapshot the context holds. -/
def handlerPriority (ctx : Ctx) (handler : ElementId) (context : ScopeOccurrenceId) (state : State) :
    Except Failure (Option Int) :=
  if ctx.program.standsHandler handler then
    jobPriority ctx (state.evalContext ctx.program context) (ctx.program.jobPrioritySource handler false)
  else .ok none

mutual

/-- Begin `record`'s handler in a new context scope occurrence inside `scope`, where the records of its children become
the ones a throw inside the handler compensates. A group (I5) runs its children instead, as a nested run of that
context, which resumes the run in `scope` once they all completed (`RunEnd.group`). The context's snapshot is recorded
once it began, a fact no later step of the begin reads. -/
def beginHandler (ctx : Ctx) (trigger : OccurrenceName) (scope : ScopeOccurrenceId) (state : State)
    (record : Compensable) : Nat → Except Failure (State × ScopeOccurrenceId)
  | 0 => .error (.semanticFailure .invariant "compensation-run-depth")
  | fuel + 1 =>
    match record.handler with
    | none => do
      let (state, context) := state.enterScope record.subject scope record.snapshot.toList none
      let pending := (begunChildren record context).mergeSort (retainedBefore ctx)
      let nested : CompensationRun :=
        { trigger, scope := context, pending := recordsOf pending, leave := none, onEnd := .group
          joins := joinsOf ctx pending }
      let state ← advance ctx context trigger (state.storeRun nested) fuel
      .ok (state.recordSnapshot record.occurrence record.snapshot, context)
    | some handler =>
      match ctx.program.element? handler with
      | none => .error (.semanticFailure .invariant "compensation-handler-missing")
      | some element =>
        if element.activity?.isNone && element.scope?.isNone then
          .error (.semanticFailure .invariant "compensation-handler-not-activity")
        else do
          let (state, context) := state.enterScope handler scope record.snapshot.toList none
          let children := begunChildren record context
          let state := state.retain [] children
          -- R-07: a Compensation Event Sub-Process marked `asyncBefore` stands its job in the context, where CIB's
          -- compensating execution holds it before the Event Sub-Process's scope exists; the job's run begins the
          -- handler there (`Feature.Subscriptions.fireJob`).
          let priority ← handlerPriority ctx handler context state
          let state := if ctx.program.standsHandler handler then (state.openHandlerJob state.logicalTimeMs priority handler context).1
            else state.signal (.begin
              { element := handler, scope := context, continuation := .compensation (state.publishedIn ctx.program scope) })
          .ok (state.recordSnapshot record.occurrence record.snapshot, context)

/-- Start every pending handler of the run `trigger` started in `scope` that no pending or running handler of that run
succeeds, but a join whose readiness is queued, and queue the readiness of every join that may now start
(`newlyReady`); once none is pending or running, end the run: cancel the occurrence it leaves, if any, then do what
`onEnd` says, a group's nested run leaving the group's context, its own scope occurrence (`release`). Another run in the
same scope neither delays nor ends it.
Leaving a group's context that still holds anything but what the run left there is the invariant failure
`compensation-context-left-busy`, never a silent drop of that work: a context stands for a completed subject's place,
where no path may run, and admission and the search refuse every entrance into one (`compensation.handlerBoundary`,
`Propagation.contextCatcher`). -/
def advance (ctx : Ctx) (scope : ScopeOccurrenceId) (trigger : OccurrenceName) (state : State) : Nat → Outcome
  | 0 => .error (.semanticFailure .invariant "compensation-run-depth")
  | fuel + 1 => do
    let compensation := state.slots.compensation
    -- Every caller's state holds the run (`Proofs.Compensation.startRun_found`, `storeRun_found`, `unhold_found`,
    -- `release_found`), so the lookup never fails.
    let found ← match (compensation.runMap[({ scope, trigger } : RunKey)]?).map (·.toRun { scope, trigger }) with
      | some run => .ok run
      | none => .error (.semanticFailure .invariant "compensation-run-missing")
    let run := marked ctx found
    let remaining := run.pending.values ++ run.running.values
    let startable (record : Compensable) : Bool :=
      !run.readied.contains record.completion && !remaining.any (precedes ctx record ·)
    let ready := run.pending.values.filter startable
    if run.pending.isEmpty && run.running.isEmpty then
      let state := state.eraseRun { scope, trigger }
      let state := match run.leave with
        | some occurrence => state.signal (.cancel occurrence)
        | none => state
      match run.onEnd with
        | .resume (some (.complete occurrence leave)) => .ok (state.signal (.complete occurrence leave (.values []) .outward))
        | .resume (some (.occur element at_ leave)) => .ok (state.signal (.occur element at_ leave [] .outward []))
        | .resume (some (.raise code message decided)) =>
          match state.exitOwner? scope with
          | some owner => .ok (state.signal (.raise (.error code message) (State.exitOrigin owner decided)))
          | none => .error (.semanticFailure .invariant "compensation-exit-owner-missing")
        | .resume none => .ok state
        | .group =>
          if !state.idle scope then .error (.semanticFailure .invariant "compensation-context-left-busy") else
          -- Some run holds the context where the queued readiness work fits its run (`Proofs.Compensation.hooks_find_runs`,
          -- under `ReadinessFits`), which the state alone does not say, so unlike the lookup above this one stays a check.
          match state.slots.compensation.holder? scope with
          | none => .error (.semanticFailure .invariant "compensation-run-missing")
          | some owner => release ctx scope owner state fuel
    -- dynamic-only(interpretation CIB-INT-0047): a dependency cycle needs the retained set, which depends on the run.
    else if ready.isEmpty && run.running.isEmpty && run.readied.isEmpty then .error (.unsupported "compensation-dependency-cycle")
    else
      let ordered := ready.mergeSort fun left right =>
        position ctx left.subject < position ctx right.subject ||
          (position ctx left.subject == position ctx right.subject && ctx.positionLe right.completion left.completion)
      let (state, started) ← ordered.foldlM (fun (state, started) record => do
        let (state, context) ← beginHandler ctx run.trigger scope state record fuel
        .ok (state, started.insert context record)) (state, run.running)
      -- A group's nested run joined the runs while its handlers began.
      let state := state.storeRun { run with pending := run.pending.filter fun _ record => !startable record, running := started }
      .ok ((newlyReady ctx found).foldl (fun state completion => state.signal (joinReady run completion)) state)

/-- The handler or group that ran in `context` is done: the context is left and `owner`, the run holding it, starts what
that releases, or queues its end as readiness work where that ends it (`endsRun`). A caller finds `owner` by the context
and never by its scope, which a second run may share (#103). -/
def release (ctx : Ctx) (context : ScopeOccurrenceId) (owner : CompensationRun) (state : State) : Nat → Outcome
  | 0 => .error (.semanticFailure .invariant "compensation-run-depth")
  | fuel + 1 =>
    if endsRun ctx context owner then .ok (holdEnd ctx context owner state)
    else advance ctx owner.scope owner.trigger (leaveContext ctx context owner state) fuel

end

/-- The scope occurrences whose records a throw in `scope` sees (I2, D15): the Activities "visible" from it, those at
its own level or, from a Compensation Event Sub-Process, in the Sub-Process containing it (BPMN 2.0.2 Tables 10.88 and
10.89). The walk goes outward from `scope` through the throw's own frame (`State.eventFrame`), which is no level of the
process, and Event Sub-Process occurrences up to and including the first scope occurrence of another kind, as CIB's does
(`CompensationUtil.java:184-206`); a compensation handler's context ends it, included, since `beginHandler` moved the
records of the handler's subject there. -/
def visibleScopes (program : Program) (state : State) (scope : ScopeOccurrenceId) : List ScopeOccurrenceId :=
  let rec go : Nat → ScopeOccurrenceId → List ScopeOccurrenceId
    | 0, _ => []
    | fuel + 1, id =>
      let entry := state.scopeOf? id
      let eventSubProcess := ((entry.bind (·.element)).bind program.element?).bind (·.scope?) |>.any
        fun (_, payload) => payload.kind.start?.isSome
      match entry.bind (·.parent) with
      | some parent =>
        if scopeRole state id != .compensationHandler &&
            (eventSubProcess || entry.any (State.eventFrame program)) then id :: go fuel parent
        else [id]
      | none => [id]
  go (state.scopeMap.size + 1) scope

/-- The scope occurrences whose records a run that `trigger` starts in `scope` takes: an Error exit's (R-22), whose
trigger is issued on the `errorExit` counter, only the level the Error leaves, "all contained Activities of that
Sub-Process" (BPMN 2.0.2 §10.7.3), per left occurrence and across levels innermost first, so an Event Sub-Process the
Error leaves never takes the records of a parent its catch keeps (INTERP-R-22-Q1); a throw every scope it sees
(`visibleScopes`, D15), which is no level an Error leaves. -/
def coveredScopes (program : Program) (state : State) (scope : ScopeOccurrenceId) (trigger : OccurrenceName) :
    List ScopeOccurrenceId :=
  if trigger.role.sharesCounter .errorExit then [scope] else visibleScopes program state scope

/-- `Signal.compensate`: take into a new run in `scope` every record its trigger covers (`coveredScopes`), or only
`activity`'s when one is named (I3). A run in progress does not hold it back: the records that run claimed, pending ones
included, are Compensating from its trigger (BPMN 2.0.2 §13.5.5, Figure 13.2) and no longer retained, so the new run
takes only what is left, an empty set included (COMPH-EXCLUSIVE-01, #103). -/
def compensate (ctx : Ctx) (scope : ScopeOccurrenceId) (activity : Option ElementId) (trigger : OccurrenceName)
    (leave : Option OccurrenceId) (resume : Option Resume) (state : State) : Outcome :=
  let compensation := state.slots.compensation
  let covered := coveredScopes ctx.program state scope trigger
  let selected := ((compensation.retainedWithin covered).filter fun record => activity.all (· == record.subject)).mergeSort
    (retainedBefore ctx)
  advance ctx scope trigger
    (state.startRun { trigger, scope, pending := recordsOf selected, leave, onEnd := .resume resume, joins := joinsOf ctx selected })
    (runBound ctx scope)

/-- `Hooks.handlerCompleted`: the handler's context, the scope occurrence it began in, is left and the run holding that
context starts what that releases; the context, not a run's scope, names the run, since two runs of one scope share it.
A run that leaving it ends queues its end as readiness work instead (`endsRun`). A context that still holds anything
once its handler completed is the invariant failure `compensation-context-left-busy`, as in `advance`. No run holds the
context once a catcher that interrupts the run's scope occurrence has decided (`dropWithin`): the handler then ends while
its removal is still queued, work an interruption overtakes, which `Step.stale` refuses with the same code. -/
def handlerCompleted (ctx : Ctx) (occurrence : Occurrence) (state : State) : Outcome :=
  if !state.idle occurrence.scope then .error (.semanticFailure .invariant "compensation-context-left-busy") else
  match state.slots.compensation.holder? occurrence.scope with
  -- dynamic-only(mechanism CIB-LIM-0055): whether a run still holds the context depends on what was raised meanwhile.
  | none => .error (.unsupported "interrupted-before-wait")
  | some owner => release ctx occurrence.scope owner state (runBound ctx occurrence.scope)

/-- `Signal.compensationReady`: the readiness work at `ordinal` of the run `trigger` started in `scope` (DC30). Below the
joins' length it begins the join there, which waited for two or more of the run's handlers, all done; at it the run
ends, releasing the context it held (`endsRun`). A join some pending or running handler of the run still blocks is an
invariant failure: none starts after the join was readied. A run that went meanwhile, dropped by a catcher that interrupts
`scope` (`dropWithin`), is work an interruption overtakes, as in `handlerCompleted`. -/
def ready (ctx : Ctx) (scope : ScopeOccurrenceId) (trigger : OccurrenceName) (ordinal : Nat) (state : State) :
    Outcome :=
  match (state.slots.compensation.runMap[({ scope, trigger } : RunKey)]?).map (·.toRun { scope, trigger }) with
  -- dynamic-only(mechanism CIB-LIM-0055): whether the run still stands depends on what was raised meanwhile.
  | none => .error (.unsupported "interrupted-before-wait")
  | some owner =>
    match owner.joins.foldl (fun found completion at_ => if at_ == ordinal then some completion else found) none with
    | some completion =>
      match owner.pending[completion]? with
      | none => .error (.semanticFailure .invariant "compensation-join-missing")
      | some record =>
        if !owner.readied.contains completion then .error (.semanticFailure .invariant "compensation-join-unreadied")
        -- No handler joins a run once it began, so a readied join stays unblocked, which
        -- `Proofs.Compensation.readied_join_unblocked` proves of a registered state; the order law rests on this check.
        else if (owner.pending.values ++ owner.running.values).any (precedes ctx record ·) then
          .error (.semanticFailure .invariant "compensation-join-blocked")
        else do
          let (state, context) ← beginHandler ctx owner.trigger scope state record (runBound ctx scope)
          .ok (state.storeRun { owner with
            pending := owner.pending.erase completion, running := owner.running.insert context record
            readied := owner.readied.erase completion })
    | none =>
      match owner.running.toList with
      | [(context, _)] => advance ctx scope trigger (unhold context owner state) (runBound ctx scope)
      | _ => .error (.semanticFailure .invariant "compensation-end-unheld")

/-- The runs in `scope` and inside it go at once, when a catcher that interrupts `scope` has decided
(`Propagation.PropagationHooks.dropRuns`): its interruption is still queued, and a run it would remove must begin no
handler before then. -/
def dropWithin (_ : Ctx) (scope : ScopeOccurrenceId) (state : State) : State :=
  state.dropRuns (state.inside scope)

/-- Where an Error leaving levels compensates first under `ErrorExitCompensation.compensatesContained` (R-22,
`Propagation.PropagationHooks.exitRetained`): the innermost level the Error from `origin`, caught at `catcher`, leaves
that still retains records of its own, walking outward from the thrower's scope occurrence. `catcher` is left only by a
boundary's catch (`inclusive`), which interrupts its host; an Event Sub-Process's catch leaves only what lies inside it.
A level is a scope occurrence an occurrence owns, which stays to raise the Error again (`State.exitOwner?`), and no
called root, whose Error leaves the called instance whole; admission refuses the shapes beyond these. Records retained
in a nested Sub-Process's completed record count for the level holding that record, and a run in progress has claimed
its own, so the next call after a level's compensation names the next level out and none twice. -/
def exitRetained (_ : Ctx) (origin : Origin) (catcher : ScopeOccurrenceId) (inclusive : Bool) (state : State) :
    Option ScopeOccurrenceId :=
  let rec go : Nat → ScopeOccurrenceId → Option ScopeOccurrenceId
    | 0, _ => none
    | fuel + 1, id =>
      if id == catcher && !inclusive then none
      else if (state.exitOwner? id).isSome && !state.calledRoot id &&
          !(state.slots.compensation.retainedWithin [id]).isEmpty then some id
      else if id == catcher then none
      else ((state.scopeOf? id).bind (·.parent)).bind (go fuel)
  go (state.scopeMap.size + 1) origin.scope

/-- The record whose handler or group runs in the context `context`, of the first run holding it as `scopeRole`
reads it (`Propagation.PropagationHooks.handlerRecord`): its scope is where the record was retained, which a group's
children name as the group's context. -/
def runningRecord (_ : Ctx) (context : ScopeOccurrenceId) (state : State) : Option Compensable :=
  state.slots.compensation.restoredIn? context

/-- `Hooks.handlerEnded`: a handler left without completing, raised away by an event. It has reached a final state
(BPMN 2.0.2 §13.3.2) and its record is consumed, so under every profile the run goes on as `handlerCompleted` does (I11),
unless a catcher that interrupts a scope occurrence holding the run dropped it when the catch was decided (`dropWithin`).
A handler whose Error ends the instance never arrives here: it goes with the instance (`Propagation.hostLeaves`). -/
def handlerEnded (ctx : Ctx) (occurrence : Occurrence) (state : State) : Outcome :=
  if state.slots.compensation.held occurrence.scope then handlerCompleted ctx occurrence state else .ok state

/-- What an Error raised at `origin`, an effect's reported Error or an Error End Event inside a handler Sub-Process,
names in the failure of its instance when it leaves the handler context `context` uncaught (COMPH-FAIL-01,
`Propagation.PropagationHooks.handlerFailed`): the run's trigger and the handler. The handler's public occurrence is the
raising Activity itself or, for a Sub-Process handler, its occurrence in that context. -/
def handlerFailed (_ : Ctx) (context : ScopeOccurrenceId) (origin : Origin) (state : State) :
    Except Failure (List (String × OccurrenceName)) :=
  match state.slots.compensation.holder? context, state.slots.compensation.restoredIn? context with
  | some run, some record => do
    let element := record.handler.getD record.subject
    let (activation, role) ←
      if origin.element == element then .ok (origin.activation, ActivationRole.element)
      -- A pass over every occurrence, linear by necessity: the failure these name ends the instance, whose clearing
      -- removes every occurrence anyway (`Step.endInstance`).
      else match state.occurrences.find? (fun candidate => candidate.scope == context && candidate.element == element) with
        | some occurrence => .ok (occurrence.activation, occurrence.role)
        | none => .error (.semanticFailure .invariant "compensation-handler-not-started")
    .ok [("trigger", run.trigger), ("handler", { processInstanceId := state.instanceOf context, element, activation, role })]
  | _, _ => .error (.semanticFailure .invariant "compensation-handler-without-run")

end Kernel.Feature.Compensation
