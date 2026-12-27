/**
 * The Timer, correlation, Message and effect records that Triggers, Throws and Work share, transcribed from
 * `Kernel/IL/Types/Message.lean`. Part of `il/types.ts`, which re-exports it.
 */
import type { Expression, Mapping, ValueSource } from "./expression.js";

export enum CycleDialect { Iso8601 = "iso8601", Cron = "cron" }

export enum TimerScheduleTag { Duration = "duration", Date = "date", Cycle = "cycle" }

export type TimerSchedule =
  | { readonly tag: TimerScheduleTag.Duration; readonly value: ValueSource }
  | { readonly tag: TimerScheduleTag.Date; readonly value: ValueSource }
  | { readonly tag: TimerScheduleTag.Cycle; readonly value: ValueSource; readonly dialect: CycleDialect };

/** `exclusive` is the definition's `camunda:exclusive`, `null` when absent (`BpmnParse.java:3602`); admission refuses it (`job.exclusive`). */
export interface TimerTrigger { readonly schedule: TimerSchedule; readonly exclusive: boolean | null; }

/**
 * A reference to an ItemDefinition (BPMN 2.0.2 §8.4.10): its identifier and its `isCollection` (Table 8.47, absent read
 * as `false`), resolved where the reference stands, as `MessageTrigger.name` carries its Message's name, so that a
 * reference compares without the document that declares it.
 */
export interface ItemRef { readonly id: string; readonly isCollection: boolean; }

/** Lean's derived equality of two `Option ItemRef`s: both absent, or the same identifier and flag. */
export function itemRefEquals(left: ItemRef | null, right: ItemRef | null): boolean {
  return left === null || right === null ? left === right : left.id === right.id && left.isCollection === right.isCollection;
}

/**
 * A modeled correlation criterion (BPMN 2.0.2 §8.4.2): `key` is the CorrelationKey's identifier, `keyProperties` the
 * CorrelationProperties that key names, its partial keys in document order (Table 8.31), `property` the one the
 * subscription's binding binds (Table 8.35) and `value` the binding's data path. Admission refuses a key of several
 * properties (`message.correlation.compositeKey`) and a binding of a property its key does not name
 * (`message.correlation.bindingOutsideKey`).
 */
export interface CorrelationCriterion {
  readonly key: string;
  readonly keyProperties: readonly string[];
  readonly property: string;
  readonly value: Expression;
}

/**
 * `messageRef` is the BPMN Message's identifier, `null` for an unspecified Message (a Receive Task without
 * `messageRef`, which only its waiting occurrence addresses); `name` is that Message's `name` (BPMN 2.0.2 Table 8.48),
 * `null` when it has none; `interfaceRef` and `operationRef` name the Operation that carries it, when the model gives one;
 * `itemRef` is the ItemDefinition the Message carries, which a Data Output that receives it must be equivalent to
 * (§10.4.1, §10.5.1).
 */
export interface MessageTrigger {
  readonly messageRef: string | null;
  readonly name: ValueSource | null;
  readonly correlation: readonly CorrelationCriterion[];
  readonly interfaceRef: string | null;
  readonly operationRef: string | null;
  readonly itemRef: ItemRef | null;
}

/**
 * The Data Store an item declaration stands for (BPMN 2.0.2 §10.4.2, Tables 10.55 and 10.56): `store` is the
 * identifier of the root Data Store, the declared element's own for a Data Store and its `dataStoreRef` for a Data
 * Store Reference, `null` for a reference that names none. Data flowing into or out of a reference flows into or out of
 * its Data Store, whose data persists beyond the Process, which no instance variable holds. A record rather than a
 * nullable string inside a nullable field, whose two `null`s the wire would not tell apart.
 */
export interface DataStoreRef {
  readonly store: string | null; // guard-exception(19): refused whole with its holder (`data.store`).
}

/**
 * An ItemAwareElement's declaration (BPMN 2.0.2 §10.4.1): a Data Object, Property, Data Input or Data Output, its
 * `name`, which a catch Event's Data Output Association reads it by, its `itemSubjectRef` ItemDefinition and its own
 * `isCollection`, `null` for a Property, which has none (`Semantic.xsd`, `tProperty`). Admission refuses an
 * `isCollection` that differs from its ItemDefinition's (Tables 10.52, 10.59, 10.60) and a Data Association between two
 * different ItemDefinitions (§10.4.1); it checks no value against either. `unboundReference` marks a Data Object
 * Reference whose `dataObjectRef` names no Data Object, declared in its own name where a Data Association end or a loop
 * names it: Table 10.53 makes the reference the Data Object's, and Table 12.21 depicts one left unspecified, which no
 * item backs; admission refuses it (`data.objectReferenceUnbound`).
 */
export interface ItemDecl {
  readonly id: string;
  readonly name: string | null;
  readonly itemRef: ItemRef | null;
  readonly collection: boolean | null;
  readonly unboundReference: boolean;
  /**
   * An Activity's Data Input no Data Association targets and its loop does not read, or Data Output none reads and its
   * loop does not write: BPMN 2.0.2 §10.4.2 fills an input and copies an output only through Data Associations, so it
   * leaves open whether such an input is available and copies the output nowhere; admission refuses it
   * (`data.ioUnassociated`).
   */
  readonly unassociated: boolean;
  /**
   * A Data Store or a Data Store Reference, declared in its own name where a Data Association end or a loop names it;
   * admission refuses it (`data.store`).
   */
  readonly dataStore: DataStoreRef | null;
}

export interface EffectBinding { readonly protocol: string; readonly operation: string; }

/**
 * The neutral protocol of a Script Task's effect
 * ([script semantics](../../../../../docs/kernel/semantics/SCRIPT-SEMANTICS-SPEC.md), item 3). It stands with the data
 * because a host reads it too: a script is evaluated, never handed to an effect handler.
 */
export const scriptProtocol = "urn:bpmn-lean:effect-protocol:script-v1";

/**
 * A `camunda:field` CIB injects into the delegate a `camunda:class` or `camunda:delegateExpression` names
 * (`BpmnParse.java:2612-2700`): its `name` and the text of its `stringValue` or `expression`, each read from the
 * attribute or else from the child element of that name.
 */
export interface FieldInjection {
  // guard-exception(19): refused whole with its holder (`work.field`, `throw.message.field`, `listener.execution.field`).
  readonly name: string;
  readonly stringValue: string | null; // guard-exception(19): refused whole with its holder.
  readonly expression: string | null; // guard-exception(19): refused whole with its holder.
}

/**
 * One `camunda:property` of a `camunda:properties` block on a Service Task-like element: its `name` and `value`
 * attributes, `null` when absent. CIB hands them to an external task's worker as a map (`BpmnParse.java:2553-2561`,
 * `BpmnParseUtil.java:242-253`, `LockedExternalTaskImpl.java:184`) and reads them nowhere else; a holder keeps every one
 * in document order, repeats included, since the handler input contract that would read them is not settled (O-A2-1).
 */
export interface ExtensionProperty {
  // guard-exception(19): admission refuses an external task with properties (`work.service.externalProperties`), and no
  // other family's reading has effect, so no field is read.
  readonly name: string | null;
  readonly value: string | null; // guard-exception(19): as `name`.
}

/**
 * Lean's `Connector`: a `camunda:connector` on a Service Task-like element or a Message throw's definition, its
 * `connectorId`, which keys the handler that runs it, and its own `camunda:inputOutput`, a second mapping layer CIB
 * evaluates around the call (`ConnectorParseListener.java:33-79`, `ServiceTaskConnectorActivityBehavior.java:70-90`).
 * Admission refuses every one (`work.service.connector`, `throw.message.connector`) until the connector's effect contract
 * is designed (R-39).
 */
export interface Connector {
  // guard-exception(19): refused whole with its holder (`work.service.connector`, `throw.message.connector`).
  readonly id: string;
  readonly inputs: readonly Mapping[]; // guard-exception(19): as `id`.
  readonly outputs: readonly Mapping[]; // guard-exception(19): as `id`.
}
