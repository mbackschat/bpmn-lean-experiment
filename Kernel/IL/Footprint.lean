module

public import Kernel.IL.Reads

/-! # Read and write footprints

What an element reads and writes, over-approximated where the text cannot show it, from what it reads
(`Kernel.IL.Reads`).
`Kernel.Admission.Flow` compares branch footprints for `BranchSchedule.orderInvariant`, and `writes` is the one account of
what an element writes, which that closure walk and `Kernel.Feature.Compensation`'s data dependency both read. The
mechanisms whose units those comparisons pair (`QueuingMechanism`) are listed here once, for admission's checks and
`Kernel.Laws.Flow.Concurrent` alike.
-/

public section

namespace Kernel

/-- The names through which a write ordered against the opening (`opening`) or the end of a Conditional subscription
with `trigger` may change what it fires, or which unit fires it, value-blind. Under `edge` every name the condition reads:
a write that can only turn it true fires it after the opening and on arrival alike, but under the writer's unit or the
opener's, and the units order what the firing begins. Under `eachWrite`, which fires again on every write its filter passes
while the condition holds, every name the filter passes, and against the opening, which ignores the filter, the names the
condition reads too. -/
def conditionNames (retrigger : ConditionalRetrigger) (opening : Bool) (trigger : ConditionTrigger) : NameSet :=
  let reads := expressionReads trigger.condition
  match retrigger with
  | .eachWrite =>
    let filtered : NameSet := match trigger.variableName with
      | some name => { names := [name] }
      | none => { all := true }
    if opening then reads.union filtered else filtered
  | .edge => reads

/-- Whether what `subscription` catches may carry variables of its own, input data whose names admission cannot know: under
`DeliveryVariables.installs` a Message's (CIB-EXT-0025), under `SignalPayload.variables` a Signal's (CIB-EXT-0043). -/
def carriesVariables (program : Program) (subscription : Subscription) : Bool :=
  let view := triggerView subscription.trigger
  (view.message.isSome && program.options.deliveryVariables == .installs) ||
    (view.signal.isSome && program.options.signalPayload == .variables)

/-- Whether an Event Sub-Process writes every name when its start begins it: the begin writes a delivery's own variables
(`carriesVariables`) outward from the new occurrence (`Step.writeStart`). -/
def deliveredWrites (program : Program) (element : Element) : Bool :=
  ((element.scope?).bind fun (_, payload) => payload.kind.start?).any (carriesVariables program)

/-- What the conditions of `element`'s outgoing flows read. -/
def outflowReads (program : Program) (element : Element) : NameSet :=
  (element.outgoing.filterMap fun flow => (program.flow? flow).bind (·.condition)).foldl
    (fun found condition => found.union (expressionReads condition)) {}

/-- What `element` reads as it leaves: its outputs' sources, its outgoing conditions and a failed job's retry cycle (`retryReads`). -/
def leavingReads (program : Program) (element : Element) : NameSet :=
  ((mappingReads ((element.envelope?.map (·.outputs)).getD [])).union (outflowReads program element)).union (retryReads element)

/-- What `element` reads and writes when it runs through in the closure: it begins (`beginReads`), its outputs read their sources
and write their targets, a Call maps its inputs and outputs, its outgoing conditions are evaluated, a failed job of it
evaluates its retry cycle (`retryReads`), and an Event Sub-Process whose start carries a delivery's variables writes
every name (`deliveredWrites`). -/
def footprint (program : Program) (element : Element) : Footprint :=
  let outputs := (element.envelope?.map (·.outputs)).getD []
  let call := element.activity?.bind fun (_, payload) => payload.work.call?
  let callOutputs := (call.map fun work => (copiedMappings work.outputs).map (·.target)).getD []
  { reads := (beginReads program element).union (leavingReads program element),
    writes := { names := outputs.map (·.target) ++ callOutputs,
                all := call.any (fun work => !(allVariables work.outputs).isEmpty) || deliveredWrites program element } }

/-- The names a catch writes when it fires: its output mappings' targets and the variables its trigger sets from what
it caught, an Error's code and message and an Escalation's code (CIB-EXT-0028). -/
def catchWrites (subscription : Subscription) : List String :=
  subscription.outputs.map (·.target) ++ (triggerView subscription.trigger).variables

/-- The subscription `element` itself is: a catch's, a start's or an Event Sub-Process's start's. -/
def ownSubscriptions (element : Element) : List Subscription :=
  (element.event?.bind (·.2.catch?)).toList ++ (element.start?.bind (·.2.subscription)).toList ++
    ((element.scope?).bind fun (_, payload) => payload.kind.start?).toList

/-- What `element` writes when it runs, beside its envelope's and a Call's outputs and an Event Sub-Process start's
delivered variables, which need the program's options (`footprint`), and what a boundary writes when it fires
(`catchWrites`): its work's results, a User Task's properties' targets, which its entry writes (R-51), its catch's or
start's writes, what its Signal throw's receivers install, a Signal's `camunda:in` targets or every name
(CIB-EXT-0043), and its loop's output collection. A loop's counters and items stay in scope occurrences of its own. -/
def writes (element : Element) : NameSet :=
  let work := (element.activity?.map fun (_, payload) => payload.work.results ++
    ((payload.work.user?.map fun task => task.propertyWrites.map (·.target)).getD [])).getD []
  let caught := ownSubscriptions element
  let thrown := (element.event?.bind (·.2.throw?)).map throwView
  let collection := ((element.envelope?).bind (·.multiInstance)).bind (·.outputCollection)
  { names := work ++ caught.flatMap catchWrites ++ ((thrown.map (·.installs)).getD []) ++ collection.toList
    all := thrown.any (·.installsAll) }

/-- Whether an external task's worker may write names of its choice in a failed attempt, after which the task stays open
(R-N3 E3). -/
def reportsFailures (program : Program) (element : Element) : Bool :=
  (element.activity?.any (·.2.work.isExternalTask)) && program.options.technicalFailure == .incident

/-- The Errors a Service Task declares over its host's report (`Feature.Work.definedError`). -/
def declaredErrors (element : Element) : List ExternalErrorDefinition :=
  ((element.activity?.bind (·.2.work.service?)).bind (·.declared)).elim [] (·.errorDefinitions)

/-- Whether the result of `element`'s work at a host may write names the model does not show (`Feature.Work.effectResult`): every
value of a report that raises an Error the task declares, whatever implements the task and whether it has a frame; an
external task's worker's variables, under `LocalValues.activityLocals` or in a failed attempt (`reportsFailures`); and under
`activityLocals` the values no output names of a Service Task or a Message throw that has no frame to keep them in, neither its
own (`Program.framesElement`) nor its instance's. -/
def reportsNames (program : Program) (element : Element) : Bool :=
  let unframed := !program.framesElement element && ((element.envelope?).bind (·.multiInstance)).isNone
  reportsFailures program element || !(declaredErrors element).isEmpty || program.options.localValues == .activityLocals &&
    ((element.activity?.any fun (_, payload) => payload.work.isExternalTask || (payload.work.isService && unframed)) ||
      (((element.event?.bind (·.2.throw?)).bind Throw.effect?).isSome && unframed))

/-- What the Errors a Service Task declares evaluate on its host's report (`declaredErrors`). -/
def reportReads (element : Element) : NameSet :=
  ((declaredErrors element).filterMap (·.expression)).foldl (fun found expression => found.union (expressionReads expression)) {}

/-- Whether the run chooses names `element` itself writes, so that it may write every name: a User Task's submission under
`SubmissionRule.installsVariables`, what a host's work reports (`reportsNames`), the operations of a Script Task's script
(R-48), and what its own subscription or a Receive Task's Message carries (`carriesVariables`). -/
def runNamed (program : Program) (element : Element) : Bool :=
  (ownSubscriptions element).any (carriesVariables program) || reportsNames program element || element.activity?.any fun (_, payload) =>
    (payload.work.isUser && program.options.submission == .installsVariables) ||
      (payload.work.receive?.isSome && program.options.deliveryVariables == .installs) || payload.work.reader?.any Sum.isLeft

/-- Every element declared inside `element`, at any depth. -/
def Program.interior (program : Program) (element : Element) : List Element :=
  let rec go : Nat → List ElementId → List Element
    | 0, _ => []
    | fuel + 1, ids => ids.flatMap fun id =>
      match program.element? id with
      | some inner => inner :: go fuel ((inner.scope?.map (·.2.children)).getD [])
      | none => []
  go program.elements.length ((element.scope?.map (·.2.children)).getD [])

/-- `element`'s own and its boundaries' subscriptions. -/
def carriedSubscriptions (element : Element) : List Subscription :=
  ((element.envelope?.map (·.boundaries)).getD []).map (·.subscription) ++ ownSubscriptions element

/-- What `element`'s own and its boundaries' subscriptions evaluate over their lives: what opening each reads (`armingReads`),
its condition, and the keys a Message is matched with as it is delivered (`Feature.Correlation.correlationMatches`). -/
def heldReads (element : Element) : NameSet :=
  (carriedSubscriptions element).foldl (fun found subscription =>
    let view := triggerView subscription.trigger
    ((view.condition.map (·.condition)).toList ++ ((view.message.map (·.correlation)).getD []).map (·.value)).foldl
      (fun reads expression => reads.union (expressionReads expression)) (found.union (armingReads subscription.trigger))) {}

/-- What `element` evaluates between its begin and its leaving, when an input reaches it: through its subscriptions
(`heldReads`) and on a report (`reportReads`). What a caller names to select a Message's recipient is none of it: it is the
command's condition, which no part of the model states and `element` is not given (COMPENSATION-SEMANTICS-SPEC I1 (c)). -/
def servedReads (element : Element) : NameSet :=
  (heldReads element).union (reportReads element)

/-- What `element` itself reads and writes over its whole run, over-approximated: the IL's one account of its run
(`footprint`, with its work's own reads, `workReads`), what it evaluates when an input reaches it (`servedReads`), what it writes
when it runs (`writes`) and what its boundaries
write when they fire (`catchWrites`), a Multi-Instance element's output data item, every name where the run chooses the names it
(`runNamed`) or a boundary of it (`carriesVariables`) writes, and every name for work whose data the model does not show, a
plain or Manual Task (none of User, Service, Call, Receive, Script or Business Rule work), as COMPENSATION-SEMANTICS-SPEC D1 (c) reads it:
the account says such work touches no name, which holds for the closure, not for §13.5.5's dependency. -/
def runData (program : Program) (element : Element) : Footprint :=
  let attached := ((element.envelope?.map (·.boundaries)).getD []).map (·.subscription)
  let boundaries := attached.flatMap catchWrites
  let item := ((element.envelope?.bind (·.multiInstance)).bind (·.outputDataItem)).toList
  let chosen := runNamed program element || attached.any (carriesVariables program)
  let caught : Footprint :=
    { reads := servedReads element, writes := (writes element).union { names := boundaries ++ item, all := chosen } }
  let work : Footprint := match element.activity? with
    | some (_, payload) =>
      let abstract := !(payload.work.isUser || payload.work.isService || payload.work.call?.isSome ||
        payload.work.receive?.isSome || payload.work.reader?.isSome)
      { reads := { all := abstract }, writes := { all := abstract } }
    | none => {}
  ((footprint program element).union caught).union work

/-- What a run of the compensation subject `subject` reads and writes, §13.5.5's data dependency, which
`Kernel.Feature.Compensation.precedes` and admission's compensation order both read: its own and, for a Scope, its
interior's. -/
def subjectData (program : Program) (subject : ElementId) : Footprint :=
  match program.element? subject with
  | some element => (element :: program.interior element).foldl (fun found inner => found.union (runData program inner)) {}
  | none => {}

/-- What a run of `subject` may read once it has begun, of what `subjectData` says it reads: all but what one occurrence evaluates
only as it begins (`beginReads`). Nothing is left out for work whose data the model does not show, for a subject that begins more
than once (a loop) and for one that may wait Ready, whose inputs are read again at its release (`releaseReads`). -/
def laterReads (program : Program) (subject : ElementId) : NameSet :=
  let all := (subjectData program subject).reads
  match program.element? subject with
  | none => all
  | some element =>
    let released := releaseReads program element
    let loops := element.envelope?.all fun envelope => envelope.multiInstance.isSome || envelope.standardLoop.isSome
    if loops || released.all || !released.names.isEmpty ||
        ((runData program element).reads.all && !(beginReads program element).all) then all
    else (program.interior element).foldl (fun found inner => found.union (runData program inner).reads)
      ((leavingReads program element).union (servedReads element))

/-- The variables the filters of `subscriptions`' Conditional Events name (`camunda:variableName`). -/
def filterNames (subscriptions : List Subscription) : NameSet :=
  { names := subscriptions.filterMap fun subscription => (triggerView subscription.trigger).condition.bind (·.variableName) }

/-- The names a Receive Task's outputs read its Data Outputs by, which name no variable. -/
def receivedNames (element : Element) : List String :=
  ((element.activity?.bind (·.2.work.receive?)).map fun work =>
    work.dataOutputs.map fun output => output.name.getD output.id).getD []

/-- Every variable the model names at `element`, in the scope around it or inside it: what the account of its run holds
(`runData`), and what that account only counts as every name or leaves out, since no order turns on it: what a loop reads
and the local it holds an item in, the locals its inputs bind, the variable a Conditional Event's filter names, and what a
Start Event's form and initiator write. -/
def namedHere (program : Program) (element : Element) : Footprint :=
  let binding := program.options.multiInstanceBinding
  let looped : Footprint := (((element.envelope?).bind (·.multiInstance)).map fun loop =>
    ({ reads := (loopEntryReads binding loop).union ((loop.completionCondition.map expressionReads).getD {}),
       writes := { names := (loop.itemUnder binding).toList } } : Footprint)).getD {}
  let begun := (element.start?.map fun (_, payload) => payload.form.fields.map (·.1) ++ payload.initiator.toList).getD []
  ((runData program element).union looped).union
    { reads := filterNames (carriedSubscriptions element),
      writes := { names := ((element.envelope?.map (·.inputs)).getD []).map (·.target) ++ begun } }

/-- Of `namedHere`, what the Scope `element` names in the scope around it: what its inputs, its outgoing conditions and its
loop's count or collection read, what its outputs, its loop's collection and its boundaries write, the names its boundaries'
Messages and Signals are awaited under, and all an Event Sub-Process's start waits for. Its outputs' sources, its loop's
completion condition and its boundaries' Timers and conditions read inside it. -/
def namedAround (program : Program) (element : Element) : NameSet :=
  let envelope := element.envelope?
  let loop := envelope.bind (·.multiInstance)
  let attached := ((envelope.map (·.boundaries)).getD []).map (·.subscription)
  let addressed := attached.filter fun subscription => (triggerView subscription.trigger).timer.isNone
  let own := ownSubscriptions element
  let entered := (mappingReads ((envelope.map (·.inputs)).getD [])).union
    ((loop.map (loopEntryReads program.options.multiInstanceBinding)).getD {})
  let left := (outflowReads program element).union ((footprint program element).writes.union
    { names := (loop.bind (·.outputCollection)).toList ++ attached.flatMap catchWrites })
  let awaited : NameSet := addressed.foldl (fun found subscription => found.union (armingReads subscription.trigger)) {}
  (entered.union left).union (awaited.union (if own.isEmpty then {} else (heldReads element).union (filterNames own)))

/-- The variables of the called instance a Call names, which no Scope around the Call encloses: those its inputs set and
its outputs read. -/
def namedCalled (element : Element) : NameSet :=
  ((element.activity?.bind (·.2.work.call?)).map fun work =>
    ({ names := (copiedMappings work.inputs).map (·.target) } : NameSet).union (mappingReads (copiedMappings work.outputs))).getD {}

/-- A mechanism of the kernel that queues more than one unit of work in one closure, in an order no input states (P1's
census of the queuing sites). Admission's order checks under `BranchSchedule.orderInvariant` and
`Kernel.Laws.Flow.Concurrent` both range over `QueuingMechanism.all`, so a new mechanism takes a case in each. -/
inductive QueuingMechanism where
  /-- A split's branches (BPMN 2.0.2 §13.3.1, Table 13.1). -/
  | split
  /-- The children a Scope's entry begins without a start Event (§13.3.4). -/
  | entered
  /-- A parallel Multi-Instance body's instances (§13.3.7). -/
  | instances
  /-- A Signal throw's firings beside its continuation (§10.5.1). -/
  | signalled
  /-- An Escalation throw's continuation beside its non-interrupting catchers (§10.5.1). -/
  | escalated
  /-- What one write wakes: the Conditional firings it offers (Tables 10.89, 10.90) and the releases of the held
  occurrences whose InputSet it may make available (§10.4.2). -/
  | writes
  /-- The handler runs one Compensation throw or Cancel End begins (§13.5.5). -/
  | compensating
  /-- The Conditional items one arming finds true, beside the entry's begun work (§13.4.4). -/
  | armed
  /-- The continuations of the Inclusive joins one quiescent closure fires in one round (Table 13.3). -/
  | rejoined

/-- Where a mechanism queues its units, and so where admission checks it: at a Sequence Flow's source, at a looping
element, or at an element whose run or entry fans out. -/
inductive QueuingSite where
  | flow
  | loop
  | element
  deriving DecidableEq

/-- An abbreviation, so that a law reads one mechanism's site by `rfl`. -/
abbrev QueuingMechanism.queuedAt : QueuingMechanism → QueuingSite
  | .split => .flow
  | .instances => .loop
  | .entered => .element
  | .signalled => .element
  | .escalated => .element
  | .writes => .element
  | .compensating => .element
  | .armed => .element
  | .rejoined => .element

/-- Every mechanism, in the order `Kernel.AdmissionRegistry.admitLocated` reaches its check: flows, then loops, then
each element's fan-outs. An abbreviation, so that a law sees its members (`Kernel.Laws.Flow.mechanism_mem_all`). -/
abbrev QueuingMechanism.all : List QueuingMechanism :=
  [.split, .instances, .signalled, .escalated, .writes, .compensating, .entered, .armed, .rejoined]

end Kernel
