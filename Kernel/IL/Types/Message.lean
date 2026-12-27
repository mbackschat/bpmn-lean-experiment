module

public import Kernel.IL.Types.Expression

/-! # Timers, Messages and effects

The Timer, correlation, Message and effect records that Triggers, Throws and Work share. Part of `Kernel.IL.Types`, which
re-exports it.
-/

public section

namespace Kernel

inductive CycleDialect where
  | iso8601
  | cron
  deriving DecidableEq

inductive TimerSchedule where
  | duration (value : ValueSource)
  | date (value : ValueSource)
  | cycle (value : ValueSource) (dialect : CycleDialect)

/-- The value a schedule of any family is read from. -/
def TimerSchedule.value : TimerSchedule → ValueSource
  | .duration value => value
  | .date value => value
  | .cycle value _ => value

/-- `exclusive` is the definition's `camunda:exclusive`, `none` when absent (`BpmnParse.java:3602`); admission refuses
it (`job.exclusive`). -/
structure TimerTrigger where
  schedule : TimerSchedule
  exclusive : Option Bool := none

/-- A reference to an ItemDefinition (BPMN 2.0.2 §8.4.10): its identifier and its `isCollection` (Table 8.47, absent read
as `false`), resolved where the reference stands, as `MessageTrigger.name` carries its Message's name, so that a
reference compares without the document that declares it. -/
structure ItemRef where
  id : String
  isCollection : Bool
  deriving DecidableEq

/-- A modeled correlation criterion (BPMN 2.0.2 §8.4.2): `key` is the CorrelationKey's identifier, `keyProperties` the
CorrelationProperties that key names, its partial keys in document order (Table 8.31), `property` the one the
subscription's binding binds (Table 8.35) and `value` the binding's data path. Admission refuses a key of several
properties (`message.correlation.compositeKey`) and a binding of a property its key does not name
(`message.correlation.bindingOutsideKey`). -/
structure CorrelationCriterion where
  key : String
  keyProperties : List String
  property : String
  value : Expression

/-- `messageRef` is the BPMN Message's identifier, `none` for an unspecified Message (a Receive Task without
`messageRef`, which only its waiting occurrence addresses); `name` is that Message's `name` (BPMN 2.0.2 Table 8.48),
`none` when it has none; `interfaceRef` and `operationRef` name the Operation that carries it, when the model gives
one; `itemRef` is the ItemDefinition the Message carries, which a Data Output that receives it must be equivalent to
(§10.4.1, §10.5.1). -/
structure MessageTrigger where
  messageRef : Option String
  name : Option ValueSource
  correlation : List CorrelationCriterion := []
  interfaceRef : Option String := none
  operationRef : Option String := none
  itemRef : Option ItemRef := none

/-- A `camunda:connector` on a Service Task-like element or a Message throw's definition: its `connectorId`, which keys
the handler that runs it, and its own `camunda:inputOutput`, a second mapping layer CIB evaluates around the call: the
inputs over the execution into the request, the outputs over the response's values into the host's scope
(`ConnectorParseListener.java:33-79`, `ServiceTaskConnectorActivityBehavior.java:70-90`). Admission refuses every one
(`work.service.connector`, `throw.message.connector`) until the connector's effect contract is designed (R-39). -/
-- guard-exception(19): refused whole with its holder (`work.service.connector`, `throw.message.connector`), so no field is read.
structure Connector where
  id : String
  inputs : List Mapping := []
  outputs : List Mapping := []

/-- The Data Store an item declaration stands for (BPMN 2.0.2 §10.4.2, Tables 10.55 and 10.56): `store` is the
identifier of the root Data Store, the declared element's own for a Data Store and its `dataStoreRef` for a Data Store
Reference, `none` for a reference that names none. Data flowing into or out of a reference flows into or out of its
Data Store, whose data persists beyond the Process, which no instance variable holds. A structure rather than a nested
`Option`, whose `some none` and `none` would both encode as `null`. -/
structure DataStoreRef where
  store : Option String := none

/-- An ItemAwareElement's declaration (BPMN 2.0.2 §10.4.1): a Data Object, Property, Data Input or Data Output, its
`name`, which a catch Event's Data Output Association reads it by, its `itemSubjectRef` ItemDefinition and its own
`isCollection`, `none` for a Property, which has none (`Semantic.xsd`, `tProperty`). Admission refuses an
`isCollection` that differs from its ItemDefinition's (Tables 10.52, 10.59, 10.60) and a Data Association between two
different ItemDefinitions (§10.4.1); it checks no value against either. `unboundReference` marks a Data Object
Reference whose `dataObjectRef` names no Data Object, declared in its own name where a Data Association end or a loop
names it: Table 10.53 makes the reference the Data Object's, and Table 12.21 depicts one left unspecified, which no item
backs; admission refuses it (`data.objectReferenceUnbound`). `unassociated` marks an Activity's Data Input that no
Data Association targets and its loop does not read (`loopDataInputRef`), or its Data Output that none reads and its
loop does not write (`loopDataOutputRef`): BPMN 2.0.2 §10.4.2 fills an input and copies an output only through Data
Associations, so it leaves open whether such an input is available and copies the output nowhere; admission refuses
it (`data.ioUnassociated`). `dataStore` marks a Data Store or a Data Store Reference, declared in its own name where a
Data Association end or a loop names it; admission refuses it (`data.store`). -/
structure ItemDecl where
  id : String
  name : Option String := none
  itemRef : Option ItemRef := none
  collection : Option Bool := none
  unboundReference : Bool := false
  unassociated : Bool := false
  dataStore : Option DataStoreRef := none

structure EffectBinding where
  protocol : String
  operation : String
  deriving DecidableEq

/-- The neutral protocol of a Script Task's effect
([script semantics](../../../docs/kernel/semantics/SCRIPT-SEMANTICS-SPEC.md), item 3). It stands with the data because a
host reads it too: a script is evaluated, never handed to an effect handler. -/
def scriptProtocol : String := "urn:bpmn-lean:effect-protocol:script-v1"

/-- A `camunda:field` CIB injects into the delegate a `camunda:class` or `camunda:delegateExpression` names
(`BpmnParse.java:2612-2700`): its `name` and the text of its `stringValue` or `expression`, each read from the attribute
or else from the child element of that name. -/
-- guard-exception(19): refused whole with its holder (`work.field`, `throw.message.field`, `listener.execution.field`).
structure FieldInjection where
  name : String
  stringValue : Option String := none
  expression : Option String := none

/-- One `camunda:property` of a `camunda:properties` block on a Service Task-like element: its `name` and `value`
attributes, `none` when absent. CIB hands them to an external task's worker as a map (`BpmnParse.java:2553-2561`,
`BpmnParseUtil.java:242-253`, `LockedExternalTaskImpl.java:184`) and reads them nowhere else; a holder keeps every one
in document order, repeats included, since the handler input contract that would read them is not settled (O-A2-1). -/
-- guard-exception(19): refused on an external task (`work.service.externalProperties`); no other family reads them.
structure ExtensionProperty where
  name : Option String := none
  value : Option String := none

end Kernel
