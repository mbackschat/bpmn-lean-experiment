/**
 * Multi-Instance loop characteristics, transcribed from `Kernel/IL/Types/MultiInstance.lean`: the loop an Activity's
 * envelope may carry (BPMN 2.0.2 §10.3.8, Table 10.30), its mode, how many instances it runs, and the names it reads and
 * writes ([Multi-Instance semantics](../../../../../docs/kernel/semantics/MULTI-INSTANCE-SEMANTICS-SPEC.md)). Part of
 * `il/types.ts`, which re-exports it.
 */
import type { Expression, Mapping, ValueSource } from "./expression.js";

/** Guarded type: `feature/multi-instance` owns matching on it. */
export enum MultiInstanceMode { Sequential = "sequential", Parallel = "parallel" }

export enum InstanceCountTag {
  Collection = "collection",
  Cardinality = "cardinality",
  CountAndCollection = "countAndCollection",
  Absent = "absent",
}

export type InstanceCount =
  | { readonly tag: InstanceCountTag.Collection; readonly items: Expression }
  | { readonly tag: InstanceCountTag.Cardinality; readonly count: Expression }
  /** Both forms, which CIB reads together; admission refuses it (`multiInstance.countAndCollection`). */
  | { readonly tag: InstanceCountTag.CountAndCollection; readonly count: Expression; readonly items: Expression }
  /**
   * Neither, a CIB deployment error (`BpmnParse.java:1876-1878`) that gives BPMN 2.0.2 §10.3.8 no number of instances;
   * admission refuses it (`multiInstance.withoutCount`).
   */
  | { readonly tag: InstanceCountTag.Absent };

/**
 * Which Events an instance throws as it completes (BPMN 2.0.2 §10.3.8, Table 10.29 `behavior`, §13.3.7): `none` the
 * `noneBehaviorEventRef` definition for every instance, `one` the `oneBehaviorEventRef` definition for the first, `all`,
 * the default, none, and `complex` those its `complexBehaviorDefinition`s select. Admission refuses all but `all` under
 * every profile (`multiInstance.behavior`); pinned CIB reads no `behavior` and runs `all` (CIB-LIM-0072).
 */
export enum MultiInstanceBehavior { None = "none", One = "one", All = "all", Complex = "complex" }

/**
 * A `complexBehaviorDefinition` (BPMN 2.0.2 Table 10.31): its `condition`, a `tFormalExpression` read as a completion
 * condition is, and whether it names its `event`, an ImplicitThrowEvent. The event's definitions and data inputs have no
 * carrier: the reader refuses them as content it has no field for (`reader.unknownProperty`). Admission refuses every
 * definition under every profile (`multiInstance.complexBehavior`).
 */
export interface ComplexBehavior {
  // guard-exception(19): refused whole with its loop (`multiInstance.complexBehavior`, admission/multi-instance.ts).
  readonly condition: Expression;
  readonly throwsEvent: boolean; // guard-exception(19): refused whole with its loop.
}

export interface MultiInstance {
  readonly mode: MultiInstanceMode;
  readonly count: InstanceCount;
  readonly elementVariable: string | null;
  readonly completionCondition: Expression | null;
  readonly inputDataItem: string | null;
  readonly outputDataItem: string | null;
  readonly outputCollection: string | null;
  /**
   * A transaction boundary before each instance begins and after it completes, declared on the loop characteristics;
   * the envelope's marks are the body's (CIB-EXT-0027, `BpmnParse#parseMultiInstanceLoopCharacteristics`).
   */
  readonly asyncBefore: boolean;
  readonly asyncAfter: boolean;
  /** The inner instances' job settings, as `Envelope.exclusive` and `Envelope.retryCycles` carry the body's. */
  readonly exclusive: boolean | null;
  readonly retryCycles: readonly ValueSource[];
  /**
   * The element `loopDataInputRef` names and the `inputDataItem`'s `name`, which `MultiInstanceBinding.LoopReferences`
   * binds instead of the Data Associations (CIB-INT-0014).
   */
  readonly loopDataInputRef: string | null;
  readonly inputDataItemName: string | null;
  /**
   * The Data Associations folded into the loop's names above, each read as any Data Association is: its one source, its
   * transformation, or `unread unsourced` with several sources or none (BPMN 2.0.2 §10.4.2). The names take the first
   * source, so admission refuses every association whose source is not a plain read (`data.associationSources`,
   * `mapping.expression`).
   */
  readonly associations: readonly Mapping[];
  /**
   * The Events instances throw as they complete (`MultiInstanceBehavior`) and the EventDefinitions `one` and `none`
   * throw, by id; admission refuses a behavior other than `all` (`multiInstance.behavior`) and any reference or complex
   * definition (`multiInstance.behaviorEvent`, `multiInstance.complexBehavior`), which only another behavior reads.
   */
  readonly behavior: MultiInstanceBehavior;
  readonly oneBehaviorEventRef: string | null;
  readonly noneBehaviorEventRef: string | null;
  readonly complexBehaviors: readonly ComplexBehavior[];
}
