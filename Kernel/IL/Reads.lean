module

public import Kernel.IL.Types

/-! # What an element reads

The names an expression, a mapping list or an element reads, over-approximated where the text cannot show it: a JUEL or
foreign expression reads every name, a Multi-Instance definition reads every name when its element begins, and so does a
Script Task, whose effect opens with every visible variable; and a branch's footprint, the names it reads and writes.
`Kernel.IL.Footprint` builds element footprints from these reads, and `Kernel.Step.Release` releases a held occurrence
on a write of a name its InputSet's availability reads (`releaseReads`), which is narrower than what it reads as it
begins (`beginReads`).
-/

public section

namespace Kernel

/-- A set of variable names, or every name. `texts` carries the node tables of the JUEL texts among the reads: a text counts
as every name, and what its identifiers name only its admission reads (`Admission.Data.juelNames`), so nothing that compares
name sets looks at them. -/
structure NameSet where
  names : List String := []
  all : Bool := false
  texts : List (List JuelNode) := []

def NameSet.union (left right : NameSet) : NameSet :=
  { names := left.names ++ right.names, all := left.all || right.all, texts := left.texts ++ right.texts }

def NameSet.meets (left right : NameSet) : Bool :=
  (left.all && (right.all || !right.names.isEmpty)) || (right.all && !left.names.isEmpty) ||
    left.names.any right.names.contains

/-- What a branch reads and writes within one closure. -/
structure Footprint where
  reads : NameSet := {}
  writes : NameSet := {}

def Footprint.union (left right : Footprint) : Footprint :=
  { reads := left.reads.union right.reads, writes := left.writes.union right.writes }

/-- Whether one branch's writes meet the other's reads or writes, in either direction. -/
def Footprint.races (left right : Footprint) : Bool :=
  left.writes.meets (right.reads.union right.writes) || right.writes.meets left.reads

/-- The names an expression reads. A JUEL or foreign text counts as reading every name: a JUEL method or the
`execution` object can read a variable no identifier names. -/
def expressionReads : Expression → NameSet
  | .literal _ => {}
  | .variable name => { names := [name] }
  | .simpleBoolean (.literal _) => {}
  | .simpleBoolean (.isPresent name) => { names := [name] }
  | .simpleBoolean (.isNull name) => { names := [name] }
  | .simpleBoolean (.stringEquals name _) => { names := [name] }
  | .juel nodes => { all := true, texts := [nodes] }
  | .foreign _ _ => { all := true }
  | .unread _ => { all := true }
  | .script _ _ => { all := true }

/-- What a structured value's node reads: a leaf's expression, a map's keys, and every name for a `camunda:script` node,
which may read any variable; a container's children are nodes of their own. -/
def parameterNodeReads : ParameterNode → NameSet
  | .value body => expressionReads body
  | .list _ => {}
  | .map entries => entries.foldl (fun found entry => found.union (expressionReads entry.keyValue)) {}
  | .script _ => { all := true }
  | .several _ => {}

/-- What a mapping's source reads: an expression's reads (`expressionReads`), and a structured value's, its leaves and
its map keys (`parameterNodeReads`). -/
def sourceReads : MappingSource → NameSet
  | .expression body => expressionReads body
  | .structured nodes => nodes.foldl (fun found node => found.union (parameterNodeReads node)) {}

def mappingReads (mappings : List Mapping) : NameSet :=
  mappings.foldl (fun found mapping => found.union (sourceReads mapping.source)) {}

/-- What a configuration value reads: nothing given literally, else what its expression reads. -/
def valueReads : ValueSource → NameSet
  | .literal _ => {}
  | .expression body => expressionReads body

/-- What a list of configuration values reads (`valueReads`). -/
def valuesRead (values : List ValueSource) : NameSet :=
  values.foldl (fun found value => found.union (valueReads value)) {}

/-- What a failed job of `element` evaluates for its retry cycle (`Hooks.retryCycleOf`, R-44): every cycle the element,
its loop's inner instances and its boundaries carry, over the first one the failing job's site picks. The failed job's
run is a unit of the closure, so a branch writing a name a cycle reads races it. Admission refuses an expression cycle
under every profile, the order-invariant one included (`job.retryCycleExpression`), so no admitted program reads one
here; the account names the read all the same, as the evaluation is the kernel's. -/
def retryReads (element : Element) : NameSet :=
  let own := (element.envelope?.map fun envelope => envelope.retryCycles ++
    ((envelope.multiInstance.map (·.retryCycles)).getD []) ++ envelope.boundaries.flatMap (·.envelope.retryCycles)).getD []
  let event := ((element.event?.map (·.2.envelope.retryCycles)) <|> (element.gateway?.map (·.2.envelope.retryCycles)) <|>
    (element.start?.map (·.2.envelope.retryCycles))).getD []
  valuesRead (own ++ event)

/-- What a copy list reads: its mappings' sources, and every name for a `variables="all"` entry. -/
def copyReads (copies : List VariableCopy) : NameSet :=
  (mappingReads (copiedMappings copies)).union { all := !(allVariables copies).isEmpty }

/-- The variable inputs of `decision`'s own table, or `none` for a decision without a table or an input that is no
variable. -/
def tableInputs? (decision : Decision) : Option (List String) :=
  match decision.logic with
  | .table table =>
    let names := table.inputs.filterMap fun input => match input.expression with
      | .variable name => some name
      | .foreign _ => none
    if names.length == table.inputs.length then some names else none
  | .literalExpression _ => none
  | .foreign _ => none

/-- The variable inputs of `decision` and, transitively, of each decision it requires, which CIB evaluates first over
the same variables (`DefaultDmnDecisionContext.java:70-90` in the pinned engine-dmn, required decisions first); a requirement
is the `#id` reference of another decision of the same resource (`decisions`). `none` where a name cannot be told: an
input as `tableInputs?` refuses, a reference to no decision of the resource (a required input included) or a chain longer
than `fuel`, which a cycle reaches. -/
def requiredInputs (decisions : List Decision) : Nat → Decision → Option (List String)
  | 0, _ => none
  | fuel + 1, decision => do
    let own ← tableInputs? decision
    let required ← decision.requires.mapM fun href => do
      let next ← decisions.find? fun each => "#" ++ each.id == href
      requiredInputs decisions fuel next
    pure (own ++ required.flatten)

/-- The variables a Business Rule Task's decision reads, its required decisions' included (`requiredInputs`), or `none`
where a name cannot be told: a decision key that is an expression or names no decision, or as `requiredInputs` says.
Admission refuses each (`work.rule.decisionExpression`, `work.rule.decisionMissing`, `decision.logic`,
`decision.literalExpression`, `decision.inputExpression`, `decision.requirements`), so `workReads` counts every name for
them only to stay an over-approximation (R-47: the read set holds before the requirements are admitted). -/
def decisionInputs (program : Program) (caller : CallerRef) (work : RuleWork) : Option (List String) := do
  let (resource, decision) ← program.decisionSelected? caller work
  requiredInputs resource.decisions (resource.decisions.length + 1) decision

/-- What a User Task reads as it opens: every field it publishes (`Kernel.Feature.Work.userTaskDetail`), its
description only where the profile publishes one (`TaskDescription.published`), the schedule of every task listener's
Timer and its properties' sources (R-51): its begin evaluates them all, and a timeout is no subscription for
`armingReads`. The Timers are those of the timeouts it opens (`Kernel.Feature.Work.openTimers`) on every model CIB
deploys, where only a `timeout` listener carries one and must name an identifier (`BpmnParse.java:3098-3104`), and
otherwise more. -/
def userReads (options : ProfileOptions) (task : UserWork) : NameSet :=
  (valuesRead ([task.name, task.assignee, task.dueDate, task.followUpDate, task.priority,
    if options.taskDescription = .published then task.description else none].filterMap id ++
      task.candidateUsers ++ task.candidateGroups ++ task.taskListeners.filterMap (·.timer.map (·.schedule.value)))).union
    (mappingReads task.propertyWrites)

/-- What a Call reads as it starts its called instance: the copies it maps in, every name for a `variables="all"`
entry, and the business key it gives (`Kernel.Feature.Work.Call.invoke`). -/
def callReads (work : CallWork) : NameSet :=
  work.businessKeys.foldl (fun found key => found.union (expressionReads key)) (copyReads work.inputs)

/-- What `element`'s work reads beside its envelope's mappings: every name for a Script Task, whose effect opens
with every visible variable (`Kernel.Feature.Work.scriptSnapshot`), a Business Rule Task's decision table's
variable inputs (`decisionInputs`, `Kernel.Feature.Decision.readInput`), a User Task's fields (`userReads`) and a Call's
copies and business key (`callReads`). -/
def workReads (program : Program) (element : Element) : NameSet :=
  let work := element.activity?.map (·.2.work)
  let read : NameSet := match work.bind Work.reader? with
    | some (.inl _) => { all := true }
    | some (.inr rule) =>
      ((decisionInputs program (program.caller element.header) rule).map fun names => { names }).getD { all := true }
    | none => {}
  read.union ((((work.bind Work.user?).map (userReads program.options)).getD {}).union
    (((work.bind Work.call?).map callReads).getD {}))

/-- What a throw reads as it runs: a Signal's name, payload and business key
(`Kernel.Feature.Propagation.throwSignal`). Every other throw evaluates nothing. -/
def throwReads (element : Element) : NameSet :=
  (((element.event?.bind (·.2.throw?)).bind fun thrown => (throwView thrown).broadcast).map fun record =>
    (valuesRead record.name.toList).union ((copyReads record.payload).union
      ((record.businessKey.map expressionReads).getD {}))).getD {}

/-- What opening a subscription evaluates once besides a condition: a Timer's value and a Message's or Signal's name
(`Kernel.Feature.Subscriptions.waitKind`). A write ordered against the opening changes what the subscription waits for
until it ends. -/
def armingReads (trigger : Trigger) : NameSet :=
  let view := triggerView trigger
  valuesRead ((view.timer.map (·.schedule.value)).toList ++ (view.message.bind (·.name)).toList ++
    (view.signal.bind (·.name)).toList)

/-- What an Event's input mappings read, which its frame's entry evaluates (`Kernel.Feature.Work.enterEvent`). -/
def eventInputReads (element : Element) : NameSet :=
  (element.event?.map fun (_, payload) => mappingReads payload.envelope.inputs).getD {}

/-- What `element` reads when it begins: its input mappings (an Event's `eventInputReads`), every name for a Multi-Instance definition, whose count,
collection and condition it evaluates then or later in the closure, what its work reads (`workReads`) and what its throw
reads (`throwReads`). What the subscriptions its begin opens evaluate is `armingReads`'s. -/
def beginReads (program : Program) (element : Element) : NameSet :=
  ((element.envelope?.map fun envelope =>
    (mappingReads envelope.inputs).union { all := envelope.multiInstance.isSome }).getD {}).union
      ((workReads program element).union ((throwReads element).union (eventInputReads element)))

/-- The value copies a Call maps into its called instance, none for other work: the extraction admission, `releaseReads`
and the laws share; `Feature.Work.Call.invoke` maps the same set, `copiedMappings work.inputs`. -/
def callInputs (element : Element) : List Mapping :=
  ((element.activity?.bind fun (_, payload) => payload.work.call?).map fun work => copiedMappings work.inputs).getD []

/-- What the sources of `mappings`' Data Associations read: the only mappings whose failed source leaves an InputSet
unavailable (`Ctx.evaluateMappingsWith`), where an input parameter's rolls the command back and a `callVariable` copy
reads null. -/
def associationReads (mappings : List Mapping) : NameSet :=
  mappingReads (mappings.filter fun mapping => decide (mapping.dialect = .dataAssociation))

/-- The expression a loop's collection is read from under `binding`: the Data Association reading the reader folds into
the count, or the variable `loopDataInputRef` names (CIB-INT-0014, `BpmnParse#parseMultiInstanceLoopCharacteristics`),
which a loop given by `camunda:collection` does not have. -/
def MultiInstance.collectionUnder (loop : MultiInstance) (binding : MultiInstanceBinding) (items : Expression) :
    Expression :=
  match binding, loop.loopDataInputRef with
  | .loopReferences, some name => .variable name
  | .loopReferences, none => items
  | .dataAssociations, _ => items

/-- The local each instance of a loop holds its item in under `binding`: the Data Input the item's association feeds,
or the `inputDataItem`'s `name`, none when it has no name, else `camunda:elementVariable`, which admission admits only
without an `inputDataItem` (CIB-INT-0014, `BpmnParse.java:1863-1873`). -/
def MultiInstance.itemUnder (loop : MultiInstance) (binding : MultiInstanceBinding) : Option String :=
  match binding with
  | .dataAssociations => loop.inputDataItem
  | .loopReferences => loop.inputDataItemName <|> loop.elementVariable

/-- What a Multi-Instance body reads as its entry reads the count or the collection (`Feature.MultiInstance.entryRead`);
nothing for a loop with both or neither, whose entry is `unsupported` whatever the variables hold. -/
def loopEntryReads (binding : MultiInstanceBinding) (loop : MultiInstance) : NameSet :=
  match loop.count with
  | .collection items => expressionReads (loop.collectionUnder binding items)
  | .cardinality count => expressionReads count
  | .countAndCollection _ _ => {}
  | .absent => {}

/-- What a Multi-Instance body of `element` reads on entry where an unavailable read holds it
(`MultiInstanceInputFailure.hold`); nothing under `rollback`, where it never holds, or without a loop. -/
def heldLoopReads (program : Program) (element : Element) : NameSet :=
  if program.options.multiInstanceInputFailure = .hold then
    (((element.envelope?).bind (·.multiInstance)).map (loopEntryReads program.options.multiInstanceBinding)).getD {}
  else {}

/-- The names a held occurrence of `element`'s InputSet availability reads when it is evaluated again at its release
(`Kernel.Step.Release`), exactly those whose value can turn an unavailable read available: the sources of its Data
Input Associations, its envelope's (`Feature.Work.enterActivity`, `Feature.Scopes.enter`) and a Call's copies
(`Feature.Work.Call.invoke`), and for a Multi-Instance body under `hold` its count or collection (`heldLoopReads`). No
input parameter, whose failure rolls back rather than holds, no work's own reads (a Script Task's snapshot, a decision's
inputs) and no completion condition is among them, though `beginReads` counts them for the walk. -/
def releaseReads (program : Program) (element : Element) : NameSet :=
  (associationReads (((element.envelope?.map (·.inputs)).getD []) ++ callInputs element)).union
    (heldLoopReads program element)

end Kernel
