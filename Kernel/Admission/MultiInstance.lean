module

public import Kernel.IL.Types

/-! # Admission of Multi-Instance loop characteristics. A refusal carries a stable code.

`Kernel.Feature.MultiInstance` runs one instance per item of an input collection, or per count of a cardinality,
counted once on entry, a sequential collection read again before each later instance under
`CollectionRead.sequentialReread`; it gives each instance its item as the input data item and takes the output data item, if any,
from each completion; it applies no other data mapping to an instance. Under the standards profile the collection is a
variable read and the completion condition Simple Boolean; under `Evaluator.juel` the
[Multi-Instance level](../../docs/kernel/semantics/EXPRESSION-SEMANTICS-SPEC.md#multi-instance-level) admits JUEL, a
variable read and text at all three sites, which `Kernel.Admission.Data.loopExpression` checks. Which work an instance
may do is admitted by `Kernel.Admission.Work`.
-/

public section

namespace Kernel.Admission.MultiInstance

def standardCondition : Expression → Option String
  | .simpleBoolean _ => none
  | .literal _ => some "multiInstance.completionConditionExpression"
  | .variable _ => some "multiInstance.completionConditionExpression"
  | .juel _ => some "expression.outsideSimpleBoolean"
  | .foreign _ _ => some "expression.outsideSimpleBoolean"
  | .unread form => some form.refusal
  | .script _ source => some (source.refusal "expression.outsideSimpleBoolean")

/-- A count under the standards profile: a variable-read collection; Simple Boolean expresses no Integer, so a
cardinality is refused. -/
def standardCount : InstanceCount → Option String
  | .collection (.variable _) => none
  | .collection (.literal _) => some "multiInstance.collectionExpression"
  | .collection (.simpleBoolean _) => some "multiInstance.collectionExpression"
  | .collection (.juel _) => some "expression.outsideSimpleBoolean"
  | .collection (.foreign _ _) => some "expression.outsideSimpleBoolean"
  | .collection (.unread form) => some form.refusal
  | .collection (.script _ source) => some (source.refusal "expression.outsideSimpleBoolean")
  | .cardinality _ => some "multiInstance.cardinality"
  | .countAndCollection _ _ => some "multiInstance.countAndCollection"
  | .absent => some "multiInstance.withoutCount"

/-- A count under `Evaluator.juel`, a collection checked by `juel` and a cardinality by `cardinality`. -/
def juelCount (juel : Bool → Expression → Option String) (cardinality : Expression → Option String) :
    InstanceCount → Option String
  | .collection items => juel false items
  | .cardinality count => cardinality count
  | .countAndCollection _ _ => some "multiInstance.countAndCollection"
  | .absent => some "multiInstance.withoutCount"

/-- Whether the loop runs its instances at once, not one after another (BPMN 2.0.2 §13.3.7). -/
def runsAtOnce (loop : MultiInstance) : Bool := loop.mode == .parallel

/-- Whether completing one of the loop's instances may begin another in the same closure: a sequential loop's next one,
or under `BranchSchedule.declarationDepthFirst` a parallel loop's deferred one (`Kernel.Feature.MultiInstance.opening`).
Under `orderInvariant` a parallel loop begins every instance on entry, so none is left to begin. -/
def beginsNext (options : ProfileOptions) (loop : MultiInstance) : Bool :=
  !runsAtOnce loop || match options.branchSchedule with
    | .declarationDepthFirst => true
    | .orderInvariant => false

/-- An instance's result, given whether its work submits the output data item (`Kernel.Admission.Work.instanceBody`):
a User Task's submission fills it, except that a submission installing variables (CIB-EXT-0005) needs none, since
CIB's `TaskService.complete` sets each value through the instance's task execution, unless the loop has an output
collection under `MultiInstanceOutputs.aggregates`, which lists each instance's output data item (BPMN 2.0.2 §13.3.7);
a Service Task's empty OutputSet fills neither an output data item nor an output collection, which body result effects
(PC-MI-10) would. -/
def instanceResult (options : ProfileOptions) (submits : Bool) (loop : MultiInstance) : Option String :=
  if submits then
    if loop.outputDataItem.isNone && (options.submission == .outputSet ||
        (options.multiInstanceOutputs == .aggregates && loop.outputCollection.isSome)) then
      some "multiInstance.outputDataItem"
    else none
  else if loop.outputDataItem.isSome || loop.outputCollection.isSome then some "multiInstance.instanceResult"
  else none

/-- Whether `camunda:elementVariable` is refused: under the standards binding it is a foreign extension; under
`loopReferences` it names the item local (CIB-INT-0014, `BpmnParse.java:1863-1866`) unless the loop also has an
`inputDataItem`, whose `name` CIB sets over it (`:1868-1873`) even when absent, which the IL cannot tell from no item. -/
def elementVariableRefused (options : ProfileOptions) (loop : MultiInstance) : Bool :=
  loop.elementVariable.isSome && match options.multiInstanceBinding with
    | .dataAssociations => true
    | .loopReferences => loop.inputDataItem.isSome || loop.inputDataItemName.isSome

/-- Whether `id` or an element enclosing it has Multi-Instance loop characteristics, so a site there runs inside an
instance. A called process's elements stop at its level: the called instance holds no caller's counter. -/
def inInstance (program : Program) : Nat → Option ElementId → Bool
  | 0, _ => false
  | _, none => false
  | fuel + 1, some id =>
    let element := program.element? id
    (element.bind (·.envelope?) |>.bind (·.multiInstance)).isSome ||
      inInstance program fuel (element.bind (·.header.parent))

/-- Whether the counter names are variables at a site in `id`'s scope: inside an instance under
`MultiInstanceCounters.cibLocals`, where CIB holds them as the instance's and the body's locals
(`MultiInstanceActivityBehavior:196-198`). The innermost loop's counters hide an enclosing loop's. -/
def countersAt (program : Program) (id : Option ElementId) : Bool :=
  program.options.multiInstanceCounters == .cibLocals && inInstance program program.elements.length id

/-- The instance names a looping Activity's own input mappings may not read under `loopReferences`: the counters and
the item. CIB evaluates them in the parent of the execution entering the Activity (`IoParameter.java:50-51`, run by
`PvmExecutionImpl.java:1309-1314`), a choice that depends on whether the inner Activity is a scope and that its source
marks legacy; such a read rolls the start back where BPMN 2.0.2 gives each instance its item (CIB-LIM-0019). The
standards binding keeps every own input mapping refused (`multiInstance.mappings`). -/
def ownInputNames (options : ProfileOptions) (loop : MultiInstance) : List String :=
  match options.multiInstanceBinding with
  | .dataAssociations => []
  | .loopReferences => multiInstanceCounterNames ++ (loop.inputDataItemName <|> loop.elementVariable).toList

/-- The names a looping Activity's instances hold and its body does not, which its outgoing conditions may not read under
`loopReferences`: the counters, the item and its own input parameters' targets. The body evaluates them as it leaves
(`FlowNodeActivityBehavior.java:55-56`): CIB's still holds the last instance's in sequential mode and none in parallel
mode, where BPMN 2.0.2 gives them to the instances alone (CIB-LIM-0175). -/
def instanceNames (options : ProfileOptions) (envelope : Envelope) : List String :=
  ((envelope.multiInstance.map fun loop => match ownInputNames options loop with
    | [] => []
    | held => held ++ envelope.inputs.map (·.target))).getD []

/-- A mapping, output or result target named like a counter inside an instance, which would overwrite CIB's counter
local (`MultiInstanceActivityBehavior:196-198`) before its next typed read (`:200-204`); `counters` is `countersAt` of
the scope the targets are written in (CIB-LIM-0020). A write no admission sees stays dynamic
(`multiInstance.resultShadowsInstance`). -/
def counterTarget (counters : Bool) (targets : List String) : Option String :=
  if counters && targets.any multiInstanceCounterNames.contains then some "multiInstance.counterTarget" else none

/-- The names a loop writes into scope occurrences of its own, which no sibling branch can read: the counters and each
instance's input and output items; only the output collection reaches the enclosing scope. -/
def loopLocals (loop : MultiInstance) : List String :=
  multiInstanceCounterNames ++ loop.elementVariable.toList ++ loop.inputDataItem.toList ++ loop.inputDataItemName.toList ++
    loop.outputDataItem.toList

/-- Whether a loop may run no instance, which completes its element in the closure that begins it: anything but a
literal positive cardinality, since a collection may be empty and a computed count zero. -/
def mayRunNone (loop : MultiInstance) : Bool :=
  match loop.count with
  | .cardinality (.literal value) =>
    match value with
    | .int count _ => count ≤ 0
    | .null _ | .bool _ | .decimal _ _ | .double _ | .date _ | .string _ | .stringList _ | .list _ | .map _
    | .opaque _ => true
  | .cardinality _ => true
  | .collection _ => true
  | .countAndCollection _ _ => true
  | .absent => true

/-- Under `BranchSchedule.orderInvariant`, the instances of a parallel loop may not race one another in the closure that
begins them (`Kernel.Admission.Flow.Concurrency.instanceClosure`): BPMN 2.0.2 §13.3.7 fixes no order among them, which
`Kernel.Feature.MultiInstance` leaves to the closure's first-in, first-out queue, so a name an instance writes there,
or which instance's completion first satisfies the completion condition and cancels the rest, would depend on an order
no input states. `races` and `completes` count conservatively, as `flow.concurrentWrite` does: an instance's write to
its own item counts, and so does any completion path. A forward-compatible restriction; CIB's `declarationDepthFirst`
runs instance 0 first (CIB-OP-0016). A User, Service or Receive Task instance waits, so its loop is admitted. -/
def concurrentInstances (options : ProfileOptions) (loop : MultiInstance) (races completes : Bool) : Option String :=
  let unordered := match options.branchSchedule with
    | .orderInvariant => runsAtOnce loop
    | .declarationDepthFirst => false
  if unordered && (races || (loop.completionCondition.isSome && completes)) then
    some "multiInstance.concurrentInstances"
  else none

/-- A loop whose instances throw Events as they complete, under every profile: a `behavior` other than `all`
(`multiInstance.behavior`), and an EventDefinition reference or `complexBehaviorDefinition` only such a behavior reads
(`multiInstance.behaviorEvent`, `multiInstance.complexBehavior`). BPMN 2.0.2 §13.3.7 throws them for boundary Events of
the loop to catch, which no kernel feature does; pinned CIB reads none of them and runs `all` (CIB-LIM-0072). -/
def behavior (loop : MultiInstance) : Option String :=
  if loop.behavior != .all then some "multiInstance.behavior"
  else if loop.oneBehaviorEventRef.isSome || loop.noneBehaviorEventRef.isSome then some "multiInstance.behaviorEvent"
  else if !loop.complexBehaviors.isEmpty then some "multiInstance.complexBehavior"
  else none

/-- `submits` is `none` for work no instance may do, which `Kernel.Admission.Work` refuses. Under the CIB counters an
item named like a counter is refused: CIB sets both on one execution, so one overwrites the other. A collection loop
needs its input data item, or an admitted element variable; a cardinality loop sets none
(`MultiInstanceActivityBehavior:85`). Own input mappings are admitted under `loopReferences`, whose reads
`ownInputNames` restricts and whose targets `counterTarget` does; own output mappings are a CIB deployment error
(`BpmnParse.java:4855-4857`). A loop without a collection names no item: BPMN 2.0.2 makes the `inputDataItem` the
item of the loopDataInput's collection (Table 10.29), and pinned CIB refuses an element variable or a named
`inputDataItem` without one (`BpmnParse.java:1881-1883`); it deploys an unnamed one (CIB-LIM-0064). The loop's
`behavior` is checked first. -/
def activityLoop (options : ProfileOptions) (juel : Bool → Expression → Option String)
    (cardinality : Expression → Option String) (submits : Option Bool) (envelope : Envelope) (loop : MultiInstance) :
    Option String :=
  let underJuel := options.evaluator == .juel
  let counters := options.multiInstanceCounters == .cibLocals
  let collection := match loop.count with
    | .collection _ => true
    | .cardinality _ => false
    | .countAndCollection _ _ => true
    | .absent => false
  behavior loop <|> (if underJuel then juelCount juel cardinality loop.count else standardCount loop.count) <|>
    (loop.completionCondition.bind fun condition =>
      if underJuel then juel counters condition else standardCondition condition) <|>
    if !collection && (loop.inputDataItem.isSome || loop.inputDataItemName.isSome || loop.elementVariable.isSome) then
      some "multiInstance.itemWithoutCollection"
    else if elementVariableRefused options loop then some "multiInstance.elementVariable"
    else if collection && loop.inputDataItem.isNone && loop.elementVariable.isNone then some "multiInstance.inputDataItem"
    else if counters && [loop.inputDataItem, loop.inputDataItemName, loop.elementVariable].any
        (·.any multiInstanceCounterNames.contains) then
      some "multiInstance.itemNamedLikeCounter"
    else (submits.bind (instanceResult options · loop)) <|>
      if !envelope.outputs.isEmpty || (!envelope.inputs.isEmpty && (ownInputNames options loop).isEmpty) then
        some "multiInstance.mappings"
      else counterTarget counters (envelope.inputs.map (·.target))

end Kernel.Admission.MultiInstance
