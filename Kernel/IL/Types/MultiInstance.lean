module

public import Kernel.IL.Types.Expression

/-! # Multi-Instance loop characteristics

The loop an Activity's envelope may carry (BPMN 2.0.2 §10.3.8, Table 10.30): its mode, how many instances it runs, and
the names it reads and writes ([Multi-Instance semantics](../../../docs/kernel/semantics/MULTI-INSTANCE-SEMANTICS-SPEC.md)).
Part of `Kernel.IL.Types`, which re-exports it.
-/

public section

namespace Kernel

inductive MultiInstanceMode where
  | sequential
  | parallel
  deriving DecidableEq

inductive InstanceCount where
  | collection (items : Expression)
  | cardinality (count : Expression)
  /-- Both a cardinality and a collection, which CIB reads together (`MultiInstanceActivityBehavior:84-89`, `:107-110`);
  admission refuses it (`multiInstance.countAndCollection`). -/
  | countAndCollection (count : Expression) (items : Expression)
  /-- Neither, a CIB deployment error (`BpmnParse.java:1876-1878`) that gives BPMN 2.0.2 §10.3.8 no number of instances;
  admission refuses it (`multiInstance.withoutCount`). -/
  | absent

/-- Which Events an instance throws as it completes (BPMN 2.0.2 §10.3.8, Table 10.29 `behavior`, §13.3.7): `none` the
`noneBehaviorEventRef` definition for every instance, `one` the `oneBehaviorEventRef` definition for the first, `all`, the
default, none, and `complex` those its `complexBehaviorDefinition`s select. Admission refuses all but `all` under every
profile (`multiInstance.behavior`); pinned CIB reads no `behavior` and runs `all` (CIB-LIM-0072). -/
inductive MultiInstanceBehavior where
  | none
  | one
  | all
  | complex
  deriving DecidableEq

/-- A `complexBehaviorDefinition` (BPMN 2.0.2 Table 10.31): its `condition`, a `tFormalExpression` read as a completion
condition is, and whether it names its `event`, an ImplicitThrowEvent. The event's definitions and data inputs have no
carrier: the reader refuses them as content it has no field for (`reader.unknownProperty`). Admission refuses every
definition under every profile (`multiInstance.complexBehavior`). -/
-- guard-exception(19): refused whole with its loop (`multiInstance.complexBehavior`), so no field is read.
structure ComplexBehavior where
  condition : Expression
  throwsEvent : Bool := false

structure MultiInstance where
  mode : MultiInstanceMode
  count : InstanceCount
  elementVariable : Option String := none
  completionCondition : Option Expression := none
  inputDataItem : Option String := none
  outputDataItem : Option String := none
  outputCollection : Option String := none
  /-- A transaction boundary before each instance begins and after it completes, declared on the loop
  characteristics; the envelope's marks are the body's (CIB-EXT-0027, `BpmnParse#parseMultiInstanceLoopCharacteristics`). -/
  asyncBefore : Bool := false
  asyncAfter : Bool := false
  /-- The inner instances' job settings, as `Envelope.exclusive` and `Envelope.retryCycles` carry the body's. -/
  exclusive : Option Bool := none
  retryCycles : List ValueSource := []
  /-- The element `loopDataInputRef` names and the `inputDataItem`'s `name`, which `MultiInstanceBinding.loopReferences`
  binds instead of the Data Associations (CIB-INT-0014). -/
  loopDataInputRef : Option String := none
  inputDataItemName : Option String := none
  /-- The Data Associations folded into the loop's names above, each read as any Data Association is: its one source,
  its transformation, or `unread .unsourced` with several sources or none (BPMN 2.0.2 §10.4.2). The names take the
  first source, so admission refuses every association whose source is not a plain read (`data.associationSources`,
  `mapping.expression`). -/
  associations : List Mapping := []
  /-- The Events instances throw as they complete (`MultiInstanceBehavior`) and the EventDefinitions `one` and `none`
  throw, by id; admission refuses a behavior other than `all` (`multiInstance.behavior`) and any reference or complex
  definition (`multiInstance.behaviorEvent`, `multiInstance.complexBehavior`), which only another behavior reads. -/
  behavior : MultiInstanceBehavior := .all
  oneBehaviorEventRef : Option String := none
  noneBehaviorEventRef : Option String := none
  complexBehaviors : List ComplexBehavior := []

end Kernel
