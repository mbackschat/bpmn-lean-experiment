/**
 * Kernel IL, transcribed from `Kernel/IL/Types.lean`, which is the authority.
 *
 * The kernel's program representation: a flat table of elements keyed by identifier, each a header plus one payload
 * record. A field the admitted surface does not cover is refused by the admission modules, never left out of these
 * types. A Lean inductive whose constructors carry arguments is a discriminated union whose `tag` is an enum member
 * spelled exactly as the Lean constructor, so the codec's constructor tables and the derived JSON tags coincide; an
 * all-nullary Lean inductive is a plain string enum. `Option` is `T | null`, `Nat` and `Int` are safe integers, and
 * `ElementId`/`FlowId` are plain strings as on the wire. A Lean query `T.f` is exported as `tF`, `?` dropped.
 */
// guard-exception(10): guard 8 pairs this module with `Kernel/IL/Types.lean` (892 nonblank lines on 2026-12-17, under the
// ceiling and so not split), so a split-off TypeScript module would stand without a Lean pair; it would also import this
// one and be re-exported by it, a cycle. 2026-12-17: 1,312 nonblank lines.

import { CalledElementResolution, LocalValues, type ExtensionForm, type ProfileOptions, type QName } from "./types/options.js";
import {
  ExpressionTag, IntClass, NullTypeTag, OpaqueType, intClassInRange, intClassWireName, untypedNull, carrierOf, intValue, keptDouble, nullValue, valueNullType, type KeptDouble, type KnownIntClass, type KnownNullType, type NullType, MappingDialect, MappingSourceTag, ParameterNodeTag, SimpleBooleanTag, UnreadExpressionTag, ValueSourceTag, ValueTag,
  VariableCopyTag, allVariables, copiedMappings, mappingExpression,
  type Expression, type Mapping, type MappingSource, type ParameterEntry, type ParameterNode, type ParameterScript, type SimpleBoolean,
  type ResourceExpression, type UnreadExpression, type Value, type ValueSource, type VariableCopy, unreadExpressionRefusal,
  type ScriptSource, ScriptSourceTag, scriptSourceRefusal,
} from "./types/expression.js";
import type { Decision, DecisionResource } from "./types/decision.js";
import {
  callBindingSelects, type CallerRef, type CallWork, callWorkSelects, callWorkNamesDefinition, type DefinitionRef, definitionRefEquals,
  type ProgramIdentity,
} from "./types/reference.js";
import type { JobPriorityOverride } from "./types/jobs.js";
import type { MultiInstance } from "./types/multi-instance.js";
import { assertNever } from "./types/expression.js";
import type { Connector, EffectBinding, ExtensionProperty, FieldInjection, ItemDecl, MessageTrigger, TimerTrigger } from "./types/message.js";
import { type FormMetadata, type ListenerImplementation, type RuleWork, type Work, workIsService, workIsUser, workCall, workScopeInLoop, workStandsAsJob, workReader, workReceive } from "./types/work.js";
export { candidateSplit, decimalNumeral, integerLexeme, isAscii, javaTrim, numeralExponent, parseJavaInt, parseJavaLong, signedDigits, taskPriority, withinJavaInt } from "./types/lexical.js";
export {
  type ComplexBehavior, type InstanceCount, InstanceCountTag, type MultiInstance, MultiInstanceBehavior, MultiInstanceMode,
} from "./types/multi-instance.js";
export {
  AbnormalScopeEnd, CallBindingTime, type CompensationHandlerFailure, CompensationHandlerFailureTag, CompensationOrder,
  ImplicitCompensation, ErrorExitCompensation, MultiInstanceCompensation, CancelledInstanceCompensation, TransactionMethods, CompensationReferenceScope,
  ConditionOrder, ContinuationFailure, DeliveryVariables, ErrorPathOutputs, Evaluator, MessageCorrelation, RaisedCallOutputs,
  MultiInstanceFinalBody, MultiInstanceOutputs, type ProfileOptions, SubmissionRule, TechnicalFailure, UndeclaredWrite,
  InterruptedScopeEnd, UnhandledError, RootOutputsRerun, ErrorCatchVariables,
  MultiInstanceBinding, LocalValues, OutputContext, MultiInstanceCounters, MultiInstanceInputFailure, MultiInstanceCount,
  CollectionRead, multiInstanceCounterNames, BusinessRuleTask, ScriptTask, ConfiguredTask, InclusiveJoinReach, BranchSchedule, ConditionalRetrigger, OvertakenFiring, MalformedTimer, MessageNames,
  ScopeStart, SignalNames, SignalPayload, SignalDelivery, ConditionalStart, CalledElementResolution, MessageThrowForms,
  DeploymentErrors, HandlerEscalation, TaskDescription, SoleConditionalOutflow, EventOutflow, LevelEnd, LinkCatchInflow, GatewayFlows, ImplementationKeys, CalledBusinessKey, StartForm, Initiator, StructuredParameters, TaskOperations,
  defaultBounds, ExtensionForm, type Bounds, type InertExtension, type QName,
} from "./types/options.js";
export {
  ExpressionTag, IntClass, NullTypeTag, OpaqueType, intClassInRange, intClassWireName, untypedNull, carrierOf, intValue, keptDouble, nullValue, valueNullType, type KeptDouble, type KnownIntClass, type KnownNullType, type NullType, MappingDialect, MappingSourceTag, ParameterNodeTag, SimpleBooleanTag, UnreadExpressionTag, ValueSourceTag, ValueTag,
  VariableCopyTag, allVariables, copiedMappings, mappingExpression,
  type Expression, type Mapping, type MappingSource, type ParameterEntry, type ParameterNode, type ParameterScript, type SimpleBoolean,
  type ResourceExpression, type UnreadExpression, type Value, type ValueSource, type VariableCopy, unreadExpressionRefusal,
  type ScriptSource, ScriptSourceTag, scriptSourceRefusal,
};
export {
  type CallBinding, CallBindingTag, callBindingSelects, type CallerRef, type CallWork, callWorkSelects, callWorkNamesDefinition,
  type DefinitionRef, definitionRefEquals, definitionRefEligibleFor, definitionRefOfTenant, type ProgramIdentity,
} from "./types/reference.js";
export { assertNever };
export type { Connector, CorrelationCriterion, DataStoreRef, EffectBinding, ExtensionProperty, FieldInjection, ItemDecl, ItemRef, MessageTrigger } from "./types/message.js";
export { CycleDialect, itemRefEquals, scriptProtocol, type TimerSchedule, TimerScheduleTag, type TimerTrigger } from "./types/message.js";
export {
  JobDefinitionKind, JobSubject, type JobDefinitionKey, type JobPriorityOverride,
} from "./types/jobs.js";
export { durationExactMs, RecurrenceRuleTag, type Duration, type RecurrenceInterval, type RecurrenceRule, type TimerRecurrence } from "./types/recurrence.js";
export {
  DecisionResultMapping, type DeclaredImplementation, type FormMetadata, type FormRef, ImplementationFamily, type ListenerHandler,
  type ListenerImplementation, ListenerImplementationTag, listenerImplementationScripted, type ReceiveWork, type RuleWork, type ScriptWork, type SendWork, type ServiceWork,
  type TaskListener, type TaskProperty, type TaskTimeout, type UserWork, type Work, WorkTag, formMetadataDeclaresForm, taskListenerTimeout,
  userPropertyWrites, userTimeouts, workCall, workIsExternalTask, workIsService, workIsUser, workReceive, workScopeInLoop, workResults, workUser,
} from "./types/work.js";

export type ElementId = string;
export type FlowId = string;

/**
 * Lean's `String` order: lexicographic by Unicode scalar value, not by UTF-16 code unit; the difference of the first
 * differing scalars, else of the scalar counts. It walks both strings in place: every key comparison reaches it, and
 * copying both into scalar arrays made it most of a long closure's time (`automatic-loop-tail-at-closure-bound`, 2026-11-24).
 */
export function compareStrings(left: string, right: string): number {
  if (left === right) return 0;
  let [at, rightAt] = [0, 0];
  while (at < left.length && rightAt < right.length) {
    const scalar = left.codePointAt(at) ?? 0;
    const rightScalar = right.codePointAt(rightAt) ?? 0;
    if (scalar !== rightScalar) return scalar - rightScalar;
    at += scalarWidth(scalar);
    rightAt += scalarWidth(rightScalar);
  }
  return scalarCount(left, at) - scalarCount(right, rightAt);
}

/** The UTF-16 code units of `scalar`: a lone surrogate, as `codePointAt` reads one, takes one. */
const scalarWidth = (scalar: number): number => (scalar > 0xffff ? 2 : 1);

/** The scalars of `text` from code unit `from` on. */
function scalarCount(text: string, from: number): number {
  let count = 0;
  for (let at = from; at < text.length; at += scalarWidth(text.codePointAt(at) ?? 0)) count += 1;
  return count;
}

/**
 * Lean's `List.mergeSort` with its `le` comparator, transcribed rather than delegated to `Array.prototype.sort` so that
 * the result agrees with Lean's even for a comparator that is not a total preorder: the first half takes `⌈n/2⌉` items
 * and a merge prefers the left item when `le left right`.
 */
export function mergeSort<T>(items: readonly T[], le: (left: T, right: T) => boolean): readonly T[] {
  if (items.length < 2) return items;
  const half = Math.floor((items.length + 1) / 2);
  const left = mergeSort(items.slice(0, half), le);
  const right = mergeSort(items.slice(half), le);
  const merged: T[] = [];
  let i = 0;
  let j = 0;
  while (i < left.length && j < right.length) {
    const x = left[i] as T;
    const y = right[j] as T;
    if (le(x, y)) {
      merged.push(x);
      i += 1;
    } else {
      merged.push(y);
      j += 1;
    }
  }
  return [...merged, ...left.slice(i), ...right.slice(j)];
}

/** Lean's `List.findSome?` over refusal checks: the first refusal code an item draws, `null` when none does. */
export function firstOf<T>(items: readonly T[], check: (item: T) => string | null): string | null {
  for (const item of items) {
    const refused = check(item);
    if (refused !== null) return refused;
  }
  return null;
}

/** Lean's `String.utf8ByteSize`, counted per code point; a lone surrogate counts as its replacement character. */
export function utf8ByteSize(text: string): number {
  let size = 0;
  for (const char of text) {
    const point = char.codePointAt(0) ?? 0;
    size += point < 0x80 ? 1 : point < 0x800 ? 2 : point < 0x10000 ? 3 : 4;
  }
  return size;
}

/** Lean's `List.eraseDups` length: the number of distinct members. */
export function distinctCount<T>(items: readonly T[]): number { return new Set(items).size; }


// Subscriptions

/**
 * `signalRef` is the Signal the event references, `null` when the model names none; `name` is that Signal's `name`
 * (BPMN 2.0.2 Table 10.100), `null` when it has none.
 */
export interface SignalTrigger { readonly signalRef: QName | null; readonly name: ValueSource | null; }

/**
 * A variable write a Conditional Event's `camunda:variableEvents` filter can name (`ConditionalEventDefinition.java:91-113`):
 * the kind of every write the kernel logs. Each value is its source name.
 */
export enum VariableEvent { Create = "create", Update = "update", Delete = "delete" }

/** Whether `name` names a variable event; the filter's names stay source text, so admission refuses any other. */
export function variableEventNamed(name: string): boolean {
  return (Object.values(VariableEvent) as string[]).includes(name);
}

export interface ConditionTrigger {
  readonly condition: Expression;
  readonly variableName: string | null;
  readonly variableEvents: readonly string[];
}

/**
 * `code = null` catches every Error: a catch naming no Error, and one naming an Error without an `errorCode`, which BPMN
 * 2.0.2 reads alike ("If there is no errorCode, then any error SHALL trigger the Event", Table 8.41) as CIB does
 * (`BpmnParse.java:3628-3633`), so the Error's identity decides nothing.
 */
export interface ErrorTrigger {
  readonly code: string | null;
  readonly codeVariable: string | null;
  readonly messageVariable: string | null;
}

/**
 * `code = null` catches every Escalation: a catch naming no Escalation, and one naming an Escalation without an
 * `escalationCode`, which BPMN 2.0.2 reads alike (Table 8.42) as CIB does (`BpmnParse.java:3684-3692`).
 */
export interface EscalationTrigger { readonly code: string | null; readonly codeVariable: string | null; }

/**
 * A catching Event's definition the BPMN 2.0.2 tables do not list for a catch, so it has no trigger: none written
 * (`Absent`; a None Event throws, Table 10.89), a Terminate, which only ends (Table 10.88), a Link outside a lone
 * intermediate catch, which `EventRoleTag.LinkCatch` carries (Tables 10.84, 10.86, 10.90; §10.5.1 lists no Multiple
 * Link), and a Timer giving no `timeDate`, `timeDuration` or `timeCycle` (Table 10.101), which has no time to fire.
 * Admission refuses each under every profile; a None start carries no subscription.
 */
export enum UnlistedTrigger { Absent = "absent", Terminate = "terminate", Link = "link", TimerWithoutTime = "timerWithoutTime" }

/** Guarded type: `feature/subscriptions` owns matching on it. */
export enum TriggerTag {
  Timer = "timer",
  Message = "message",
  Signal = "signal",
  Condition = "condition",
  Error = "error",
  Escalation = "escalation",
  Compensation = "compensation",
  Cancel = "cancel",
  Unlisted = "unlisted",
}

export type Trigger =
  | { readonly tag: TriggerTag.Timer; readonly payload: TimerTrigger }
  | { readonly tag: TriggerTag.Message; readonly payload: MessageTrigger }
  | { readonly tag: TriggerTag.Signal; readonly payload: SignalTrigger }
  | { readonly tag: TriggerTag.Condition; readonly payload: ConditionTrigger }
  | { readonly tag: TriggerTag.Error; readonly payload: ErrorTrigger }
  | { readonly tag: TriggerTag.Escalation; readonly payload: EscalationTrigger }
  | { readonly tag: TriggerTag.Compensation }
  | { readonly tag: TriggerTag.Cancel }
  | { readonly tag: TriggerTag.Unlisted; readonly form: UnlistedTrigger };

/**
 * `alternatives` are a Multiple Event's definitions after the first, in document order, and `parallelMultiple` its
 * Parallel Multiple mark, also on an Event written without a definition (BPMN 2.0.2 §10.5.1); admission refuses both
 * (CIB-LIM-0008). `definitionRefs` name the reusable EventDefinitions the Event references (`eventDefinitionRef`,
 * §10.5.1), which `trigger` and `alternatives` read after its own definitions and admission refuses (CIB-LIM-0008).
 * `dataOutputs` are the catching Event's Data Outputs, which `outputs` read (#114). The Event's job settings live on its
 * `EventEnvelope`.
 */
export interface Subscription {
  readonly trigger: Trigger;
  readonly outputs: readonly Mapping[];
  readonly alternatives: readonly Trigger[];
  readonly parallelMultiple: boolean;
  readonly definitionRefs: readonly string[];
  readonly dataOutputs: readonly ItemDecl[];
}

/**
 * Lean's `Priorities`: an element's or a process's `camunda:jobPriority` (`job`), read on every flow node and process
 * (`BpmnParse.java:1915`, `:631`), and `camunda:taskPriority` (`task`), read on an external task's element and process
 * (`BpmnParse.java:2559`, `:632`): a literal or an expression CIB evaluates when it creates the job or task, `null` when
 * absent. Admission refuses either until priorities are admitted (`job.priority`, `work.taskPriority`).
 */
export interface Priorities {
  readonly job: ValueSource | null;
  readonly task: ValueSource | null;
}

/** The empty priorities, every element's and process's without either attribute. */
export const noPriorities: Priorities = { job: null, task: null };

/**
 * Lean's `ExecutionListener`: a CIB execution listener (`camunda:executionListener`), each holder's in document order,
 * which is the order CIB runs them in. `event` is as written: CIB requires `start` or `end` on a flow node and a process
 * and refuses any other at deployment (`BpmnParse.java:4454-4464`), and ignores it on a Sequence Flow, whose listeners
 * all run on `take` (`:4466-4479`). `implementation` is `null` where the listener declares none, which CIB refuses at
 * deployment. Admission refuses every listener (`admission/listeners.ts`).
 */
export interface ExecutionListener {
  readonly event: string | null;
  readonly implementation: ListenerImplementation | null;
}

/**
 * What CIB parses on an Event or Gateway besides its definition: its asynchronous continuations
 * (`BpmnParse#parseAsynchronousContinuation`, `:2435-2444`; a start's `:953`, an intermediate catch's `:1523`, an
 * intermediate throw's `:1628`, an End's `:3220`, a boundary's `:3281`, a Gateway's `:2069`, `:2086`, `:2101`, `:2155`),
 * the `camunda:exclusive` of their jobs (`:4750-4752`) and the texts of its `camunda:failedJobRetryTimeCycle` elements
 * (`DefaultFailedJobParseListener.java:49-80`, `:83-102`), with the types `Envelope` gives an Activity's; and its
 * `camunda:inputOutput` parameters, which CIB parses only on an intermediate catch or throw and an End
 * (`BpmnParse.java:782`, `:1426`, `:2135`, `:3217`), refusing an End's outputs at deployment (`:4851-4853`), and with
 * which the Event becomes a variable scope (`:4800-4815`), each list in document order with a structured parameter as a
 * mapping whose source is structured (`MappingSource`). The reader fills the parameters only where CIB parses them. Its
 * execution `listeners` CIB parses on each of them (`:964`, `:1558`, `:1679`, `:2071`, `:2088`, `:2107`, `:2157`, `:3222`,
 * `:3355`). An Event's begin evaluates its inputs into its frame (`enterEvent` in `feature/work.ts`); its outputs nothing evaluates.
 * Admission refuses each (`admission/work.ts` `eventEnvelope`); a Message throw refuses its own parameters and
 * continuations first (`throw.message.ioMapping`, `throw.message.asynchronous`).
 */
export interface EventEnvelope {
  readonly asyncBefore: boolean;
  readonly asyncAfter: boolean;
  readonly exclusive: boolean | null;
  readonly retryCycles: readonly ValueSource[];
  readonly inputs: readonly Mapping[];
  readonly outputs: readonly Mapping[];
  /** The Event's or Gateway's `camunda:jobPriority`; admission refuses it (`job.priority`). */
  readonly priorities: Priorities;
  readonly listeners: readonly ExecutionListener[];
}

/** `sourceId` as `ElementOrigin.sourceId`: the identifier the author wrote; `id` is unique in the program. */
export interface Boundary {
  readonly id: ElementId;
  readonly sourceId: string;
  readonly subscription: Subscription;
  readonly interrupting: boolean;
  readonly outgoing: readonly FlowId[];
  readonly envelope: EventEnvelope;
}

// Throws

/**
 * `binding = null` is an unbound pass-through (PC-MESSAGE-09); `delegateRoot` as `ServiceWork.delegateRoot`. CIB runs a
 * bound throw as a Service Task (`BpmnParse.java:1643-1653`), so the throw also carries what a Service Task's runs:
 * `implementation` names a declared CIB implementation attribute other than `camunda:delegateExpression` (`class`,
 * `expression`, `type` or `topic`), whose text names product code, as an unbound Service Task's does; `resultVariable`
 * as `ScriptWork.resultVariable`; and the `camunda:field` injections beside a delegate expression. Its Event's
 * `camunda:inputOutput` parameters, asynchronous continuations and execution listeners are the Event's
 * (`EventEnvelope`). Admission refuses each (`throw.message.implementation`, `.resultVariable`, `.ioMapping`,
 * `.asynchronous`, `.field`). `properties` are its Event's `camunda:properties`, which CIB reads only for an
 * external task, a declared `camunda:type` admission refuses whole (`throw.message.implementation`), so they run nothing.
 * `messageRef` and `operationRef` are the Message the throw sends and the Operation it invokes (BPMN 2.0.2 Table 10.99):
 * the standards profile refuses every Message throw (`throw.message.bound`, `.unbound`), and CIB's forms read neither
 * (CIB-EXT-0039, CIB-INT-0027).
 */
export interface MessageThrow {
  readonly binding: EffectBinding | null;
  readonly messageRef: string | null;
  readonly operationRef: string | null;
  /** As `ServiceWork.keyed`, for `binding`. */
  readonly keyed: boolean;
  readonly delegateRoot: string | null;
  readonly fields: readonly FieldInjection[];
  readonly payload: readonly Mapping[];
  readonly implementation: string | null;
  readonly resultVariable: string | null;
  // guard-exception(19): read by CIB only for an external task, which `throw.message.implementation` refuses whole.
  readonly properties: readonly ExtensionProperty[];
  /** The `camunda:connector` of its Message definition, refused (`throw.message.connector`). */
  readonly connector: Connector | null;
}

/**
 * `signalRef` and `name` as `SignalTrigger`'s; `payload` is the throw's copy list in document order, its Data Input
 * Associations, then the `camunda:in` entries of its definition, a `variables="all"` one copying every visible
 * variable where it stands (PC-SIGNAL-01).
 */
export interface SignalThrow {
  readonly signalRef: QName | null;
  readonly name: ValueSource | null;
  readonly payload: readonly VariableCopy[];
  readonly businessKey: Expression | null;
  readonly asynchronous: boolean;
}

/** `code` is the referenced Error's `errorCode`, `null` without an Error or a code (`throw.error.withoutCode`). */
export interface ErrorThrow { readonly code: string | null; readonly message: ValueSource | null; }

/** `code` is the referenced Escalation's `escalationCode`, `null` without one (`throw.escalation.withoutCode`). */
export interface EscalationThrow { readonly code: string | null; }

export interface CompensationThrow { readonly activity: ElementId | null; readonly waitForCompletion: boolean; }

/**
 * A throwing Event's definition the BPMN 2.0.2 tables do not list for a throw, so it has no result: a Timer or a
 * Conditional, which only catch (Tables 10.88, 10.89), and a Link outside a lone intermediate throw, which
 * `EventRoleTag.LinkThrow` carries (Table 10.88 lists no Link End; §10.5.1 no Multiple Link). Admission refuses each
 * under every profile; what the definition holds has no meaning on a throw and is not read.
 */
export enum UnlistedThrow { Timer = "timer", Condition = "condition", Link = "link" }

/** Guarded type: `feature/propagation` owns matching on it. */
export enum ThrowTag {
  None = "none",
  Message = "message",
  Signal = "signal",
  Error = "error",
  Escalation = "escalation",
  Compensation = "compensation",
  Cancel = "cancel",
  Terminate = "terminate",
  Unlisted = "unlisted",
}

export type Throw =
  | { readonly tag: ThrowTag.None }
  | { readonly tag: ThrowTag.Message; readonly payload: MessageThrow }
  | { readonly tag: ThrowTag.Signal; readonly payload: SignalThrow }
  | { readonly tag: ThrowTag.Error; readonly payload: ErrorThrow }
  | { readonly tag: ThrowTag.Escalation; readonly payload: EscalationThrow }
  | { readonly tag: ThrowTag.Compensation; readonly payload: CompensationThrow }
  | { readonly tag: ThrowTag.Cancel }
  | { readonly tag: ThrowTag.Terminate }
  | { readonly tag: ThrowTag.Unlisted; readonly form: UnlistedThrow };

// The shared activity envelope

/**
 * A Standard Loop (BPMN 2.0.2 §10.3.8, Table 10.28; §13.3.6): the `loopCondition`, whether it is tested before each
 * iteration, and the `loopMaximum`, `null` when unbounded. Admission refuses it under every profile
 * (`activity.standardLoop`, CIB-LIM-0067).
 */
export interface StandardLoop {
  // guard-exception(19): a Standard Loop is refused whole (`activity.standardLoop`, admission/data.ts).
  readonly loopCondition: Expression | null;
  readonly testBefore: boolean; // guard-exception(19): refused whole with its Standard Loop.
  readonly loopMaximum: number | null; // guard-exception(19): refused whole with its Standard Loop.
}

/** Where a compensation Association is declared: a Process, by its id, or a Sub-Process. */
export enum AssociationContainerTag { Process = "process", Scope = "scope" }

export type AssociationContainer =
  | { readonly tag: AssociationContainerTag.Process; readonly id: string }
  | { readonly tag: AssociationContainerTag.Scope; readonly id: ElementId };

/**
 * A compensation Association from an element's compensation boundary Event to `handler`, with the container that
 * declares it. CIB links it only from a container holding both the boundary and the handler, searching nested
 * Sub-Processes (`BpmnParse.java:848-883`, `CoreActivity.java:42-54`), and deploys any other unlinked; admission
 * refuses such an Association (`compensation.associationScope`, CIB-LIM-0060).
 */
export interface CompensationAssociation { readonly handler: ElementId; readonly declaredIn: AssociationContainer; }

export interface Envelope {
  readonly incoming: readonly FlowId[];
  readonly outgoing: readonly FlowId[];
  readonly inputs: readonly Mapping[];
  readonly outputs: readonly Mapping[];
  readonly boundaries: readonly Boundary[];
  readonly multiInstance: MultiInstance | null;
  /**
   * The Activities and Scopes an Association names as this element's compensation handlers; admission admits at most
   * one (`compensation.handlerCount`), the list keeps a second for that refusal.
   */
  readonly compensationHandlers: readonly ElementId[];
  /**
   * The compensation Associations from the element's compensation boundary, which name those handlers; a Compensation
   * Event Sub-Process has none.
   */
  readonly compensationAssociations: readonly CompensationAssociation[];
  /** BPMN `isForCompensation` (Table 10.3): the element is a compensation handler, outside the normal flow. */
  readonly forCompensation: boolean;
  /** PC-CF-07. */
  readonly defaultFlow: FlowId | null;
  /** A transaction boundary before the element begins and after it completes (CIB-EXT-0027). */
  readonly asyncBefore: boolean;
  readonly asyncAfter: boolean;
  /**
   * The `camunda:exclusive` of the element's jobs, `null` when absent (`BpmnParse.java:4750-4752`), and the texts of
   * its `camunda:failedJobRetryTimeCycle` elements (`DefaultFailedJobParseListener.java:158-178`), each a literal or an
   * expression CIB evaluates when the job fails (`DefaultJobRetryCmd.java:148-158`); admission refuses both
   * (`job.exclusive`, `job.retryCycle`), a second cycle first (`job.retryCycleRepeated`), an expression as
   * `job.retryCycleExpression`.
   */
  readonly exclusive: boolean | null;
  readonly retryCycles: readonly ValueSource[];
  /** The element's Standard Loop, beside which `multiInstance` is `null`. */
  readonly standardLoop: StandardLoop | null;
  /**
   * The element's `camunda:jobPriority` and, on an external task's element, its `camunda:taskPriority`; admission refuses
   * both (`job.priority`, `work.taskPriority`).
   */
  readonly priorities: Priorities;
  /**
   * The element's execution listeners. CIB runs a looping element's once for each instance, never for its
   * Multi-Instance body.
   */
  readonly listeners: readonly ExecutionListener[];
}

// Elements

export interface ActivityPayload { readonly work: Work; readonly envelope: Envelope; }

/** BPMN `transactionMethod`. CIB reads no such attribute (`BpmnParse#parseTransaction`). */
export enum TransactionMethodTag { Compensate = "compensate", Store = "store", Image = "image", Other = "other" }

export type TransactionMethod =
  | { readonly tag: TransactionMethodTag.Compensate }
  | { readonly tag: TransactionMethodTag.Store }
  | { readonly tag: TransactionMethodTag.Image }
  | { readonly tag: TransactionMethodTag.Other; readonly uri: string };

export interface TransactionScope { readonly method: TransactionMethod; }

/** Guarded type: `feature/scopes` owns matching on it. */
export enum ScopeKindTag { Embedded = "embedded", Transaction = "transaction", EventSubProcess = "eventSubProcess" }

export type ScopeKind =
  | { readonly tag: ScopeKindTag.Embedded }
  | { readonly tag: ScopeKindTag.Transaction; readonly payload: TransactionScope }
  | { readonly tag: ScopeKindTag.EventSubProcess; readonly start: Subscription; readonly interrupting: boolean };

export interface ScopePayload {
  readonly kind: ScopeKind;
  readonly children: readonly ElementId[];
  readonly localVariables: readonly string[];
  /**
   * The item names the Scope declares, which exist per Scope occurrence (BPMN 2.0.2 §10.4.1): its Properties and Data
   * Objects, read and written in the declaring occurrence (`programItemScope`).
   */
  readonly items: readonly string[];
  readonly envelope: Envelope;
}

export enum Placement { Intermediate = "intermediate", Finish = "finish" }

/** Guarded type: `step.ts` owns matching on it, and `admission-registry.ts`. */
export enum EventRoleTag { Catch = "catch", Throw = "throw", LinkCatch = "linkCatch", LinkThrow = "linkThrow" }

export type EventRole =
  | { readonly tag: EventRoleTag.Catch; readonly subscription: Subscription }
  | { readonly tag: EventRoleTag.Throw; readonly record: Throw }
  | { readonly tag: EventRoleTag.LinkCatch; readonly name: string }
  | { readonly tag: EventRoleTag.LinkThrow; readonly name: string };

/**
 * `alternativeThrows` are a Multiple throw Event's definitions after the first, in document order (BPMN 2.0.2
 * §10.5.1). `definitionRefs` name the reusable EventDefinitions a throw or Link Event references (`eventDefinitionRef`),
 * read after its own definitions; a catch carries them on its subscription. Admission refuses them (CIB-LIM-0008).
 */
export interface EventPayload {
  readonly role: EventRole;
  readonly placement: Placement;
  readonly incoming: readonly FlowId[];
  readonly outgoing: readonly FlowId[];
  readonly alternativeThrows: readonly Throw[];
  readonly definitionRefs: readonly string[];
  readonly envelope: EventEnvelope;
}

/**
 * How an Event-Based Gateway begins (BPMN 2.0.2 §10.6.6): `instantiate="false"` is `none`; `instantiate="true"` is
 * `exclusive`, or `parallel` with `eventGatewayType="Parallel"`, which also reads `parallel` without `instantiate`.
 */
export enum EventGatewayInstantiation { None = "none", Exclusive = "exclusive", Parallel = "parallel" }

/**
 * Guarded type: `feature/flow` owns matching on it. Conditional candidates keep document order; a Sequence Flow's
 * condition lives on the `Flow`. An Event-Based Gateway's arms are the targets of its outgoing flows.
 */
export enum GatewayKindTag {
  Exclusive = "exclusive",
  Parallel = "parallel",
  Inclusive = "inclusive",
  EventBased = "eventBased",
}

export type GatewayKind =
  | { readonly tag: GatewayKindTag.Exclusive; readonly candidates: readonly FlowId[]; readonly default: FlowId | null }
  | { readonly tag: GatewayKindTag.Parallel }
  | { readonly tag: GatewayKindTag.Inclusive; readonly candidates: readonly FlowId[]; readonly default: FlowId | null }
  | { readonly tag: GatewayKindTag.EventBased; readonly instantiation: EventGatewayInstantiation };

export interface GatewayPayload {
  readonly kind: GatewayKind;
  readonly incoming: readonly FlowId[];
  readonly outgoing: readonly FlowId[];
  readonly envelope: EventEnvelope;
}

/**
 * `initiator` is the `camunda:initiator` variable name (`BpmnParse.java:1009-1012`), which admission refuses
 * (`start.initiator`), and `form` the start's form, which CIB reads only on its process's initial start
 * (`BpmnParse.java:1052-1074`); admission refuses it on any other start (`start.form.notInitial`).
 */
export interface StartPayload {
  readonly subscription: Subscription | null;
  readonly outgoing: readonly FlowId[];
  readonly initiator: string | null;
  readonly form: FormMetadata;
  readonly envelope: EventEnvelope;
}

/**
 * `sourceId` is the identifier the model's author wrote, which publication shows. `Header.id` is unique in the program,
 * so that two versions of one called definition can coexist.
 */
export interface ElementOrigin { readonly definition: DefinitionRef | null; readonly sourceId: string; }

export interface Header {
  readonly id: ElementId;
  readonly origin: ElementOrigin;
  readonly sourceType: string;
  readonly parent: ElementId | null;
}

/** Guarded type: `step.ts` owns matching on it, and `admission-registry.ts`. */
export enum ElementTag { Activity = "activity", Scope = "scope", Event = "event", Gateway = "gateway", Start = "start" }

export type Element =
  | { readonly tag: ElementTag.Activity; readonly header: Header; readonly payload: ActivityPayload }
  | { readonly tag: ElementTag.Scope; readonly header: Header; readonly payload: ScopePayload }
  | { readonly tag: ElementTag.Event; readonly header: Header; readonly payload: EventPayload }
  | { readonly tag: ElementTag.Gateway; readonly header: Header; readonly payload: GatewayPayload }
  | { readonly tag: ElementTag.Start; readonly header: Header; readonly payload: StartPayload };

export interface Flow {
  readonly id: FlowId;
  readonly source: ElementId;
  readonly target: ElementId;
  readonly condition: Expression | null;
  /**
   * BPMN 2.0.2 `isImmediate` (Table 8.51): an executable process reads an absent value as true and "cannot have a false
   * value" (§10.9, `BPMN-2.0.2.md:9254`), so admission refuses false (`flow.notImmediate`).
   */
  readonly immediate: boolean;
  /** The flow's `take` listeners. */
  readonly listeners: readonly ExecutionListener[];
}

/**
 * A process the program carries besides its root process, for a Call Activity to call: its bound definition and its
 * process-level elements, which have no parent.
 */
export interface CalledProcess {
  readonly definition: DefinitionRef;
  readonly children: readonly ElementId[];
  /**
   * The item names the process declares: its Properties, Data Objects and its own Data Inputs and Outputs; a Data Object
   * reference declares none, it names its Data Object's item. They are declared at the instance root before any value is
   * bound (BPMN 2.0.2 §10.4.1).
   */
  readonly variables: readonly string[];
  /** Table 10.1 `isExecutable`, absent read as `false`. */
  readonly executable: boolean;
  /**
   * The ItemAwareElements the process declares at any depth, by their identifiers, which its Data Associations name:
   * Data Objects, Properties and the Data Inputs and Outputs of its own, its Activities' and its throw Events'
   * specifications and of its Multi-Instance loops. A catch Event's and a Receive Task's Data Outputs are carried by
   * their records (`Subscription.dataOutputs`, `ReceiveWork.dataOutputs`).
   */
  readonly declarations: readonly ItemDecl[];
  /**
   * The process's `camunda:jobPriority` and `camunda:taskPriority`, its jobs' and external tasks' fallback; admission
   * refuses both (`job.priority`, `work.taskPriority`).
   */
  readonly priorities: Priorities;
  /** The process's execution listeners, which CIB runs as an instance of it starts and ends. */
  readonly listeners: readonly ExecutionListener[];
}

/**
 * An extension the reader retained without consuming it (AD1's inert tier): its expanded `name`, the BPMN
 * `elementType` it sits on, the source identifier of that `element` (a process's own included) and its `form`. Only an
 * item whose register entry finds it without effect at the observation boundary may ever pass, so no value text is
 * carried: an item with effect is a typed field. The profile's inert table (`ProfileOptions.inertExtensions`) decides by name,
 * form and element type, and admission refuses every other (`extension.retained`).
 */
export interface RetainedExtension {
  readonly name: QName;
  readonly elementType: string;
  readonly element: string;
  readonly form: ExtensionForm;
}

/**
 * A form of the source that CIB Seven refuses deploying although BPMN 2.0.2 or the Camunda extension schema allows it,
 * in content the IL deliberately carries nothing else of (AD7): inert root declarations, a second single-valued element,
 * Diagram Interchange and form-field constraints. The reader records each as found, whatever the profile; admission
 * refuses the first under `DeploymentErrors.cibDeployment` and reads none under `bpmnValidity` (CIB-LIM-0075).
 */
export enum DeploymentFactKind {
  /** A root Signal whose `name` an earlier root Signal has (`BpmnParse.java:478-482`). */
  SignalNameRepeated = "signalNameRepeated",
  /** A root Signal without `id` (`BpmnParse.java:485-486`). */
  SignalWithoutId = "signalWithoutId",
  /** A root Signal without `name` (`BpmnParse.java:487-488`). */
  SignalWithoutName = "signalWithoutName",
  /** A root Error without `id` (`BpmnParse.java:505-506`). */
  ErrorWithoutId = "errorWithoutId",
  /** A root Escalation without `id` (`BpmnParse.java:528-529`). */
  EscalationWithoutId = "escalationWithoutId",
  /** A root Message whose `name` no JUEL parse reads (`BpmnParse.java:458-461`, `JuelExpressionManager.java:71-87`). */
  MessageNameUnparsed = "messageNameUnparsed",
  /** A root Signal whose `name` no JUEL parse reads (`BpmnParse.java:490`). */
  SignalNameUnparsed = "signalNameUnparsed",
  /** A second `bpmn:collaboration` of the Definitions (`BpmnParse.java:584`, `util/xml/Element.java:109-111`). */
  CollaborationRepeated = "collaborationRepeated",
  /** A `bpmndi:BPMNPlane` without `bpmnElement` (`BpmnParse.java:4564-4566`). */
  PlaneWithoutElement = "planeWithoutElement",
  /** A `bpmndi:BPMNShape` without `bpmnElement` (`BpmnParse.java:4610-4612`). */
  ShapeWithoutElement = "shapeWithoutElement",
  /** A `bpmndi:BPMNEdge` without `bpmnElement` (`BpmnParse.java:4651-4653`). */
  EdgeWithoutElement = "edgeWithoutElement",
  /** A second `camunda:inputOutput` of one element (`BpmnParseUtil.java:71`, `util/xml/Element.java:109-111`). */
  InputOutputRepeated = "inputOutputRepeated",
  /** A `camunda:inputOutput`, an empty one included, on an Event Sub-Process (`BpmnParse.java:4837-4840`). */
  EventSubProcessInputOutput = "eventSubProcessInputOutput",
  /** A second `camunda:formData` of one element (`DefaultFormHandler.java:95`, `util/xml/Element.java:109-111`). */
  FormDataRepeated = "formDataRepeated",
  /** A form field's `validator` constraint without a `config` or with an empty one (`FormValidators.java:52-57`). */
  ValidatorWithoutConfig = "validatorWithoutConfig",
  /**
   * A form field's constraint whose `name` the pinned engine's default validator registry lacks
   * (`FormValidators.java:79-82`, `ProcessEngineConfigurationImpl.java:2645-2654`).
   */
  ConstraintUnregistered = "constraintUnregistered",
  /** A form field whose `label` no JUEL parse reads (`DefaultFormHandler.java:127-131`, `JuelExpressionManager.java:71-87`). */
  LabelUnparsed = "labelUnparsed",
  /** A form field whose `defaultValue` no JUEL parse reads (`DefaultFormHandler.java:145-149`). */
  DefaultValueUnparsed = "defaultValueUnparsed",
  /**
   * A `date` form field whose `datePattern` Java's `SimpleDateFormat` rejects (`FormTypes.java:49-50`,
   * `DateFormType.java:42`).
   */
  DatePatternRejected = "datePatternRejected",
  /**
   * A Process's `camunda:historyTimeToLive` that CIB's parse refuses under `enforceHistoryTimeToLive`: empty, negative,
   * or neither a Java `int` nor `P<int>D` (`HistoryTimeToLiveParser.java:104-134`, `ParseUtil.java:37-74`).
   */
  HistoryTimeToLiveInvalid = "historyTimeToLiveInvalid",
}

/**
 * One recorded `DeploymentFactKind` and the source identifier of the element it is about: the Signal, Error, Escalation,
 * Message, Collaboration or diagram element itself, the element holding the extension block, or the form's User Task;
 * `null` where that element has no identifier.
 */
export interface DeploymentFact {
  readonly kind: DeploymentFactKind;
  readonly element: string | null;
}

/**
 * `processes` lists the called processes; every other parentless element belongs to the root process, whose declared
 * item names are `variables` and whose ItemAwareElements are `declarations` (as `CalledProcess`'s).
 */
/**
 * A resource of the program's deployment that a script names as `deployment://<name>`, the one place CIB loads a
 * script's text from the deployment rather than its class path (`ResourceUtil.loadResourceContent`,
 * `ResourceUtil.java:43-81`): its `name` in the deployment, the SHA-256 of its exact bytes and the bytes read as UTF-8,
 * as CIB decodes them. Admission refuses every script that names a resource (`work.script.resource`,
 * `expression.resource`), so no evaluation reads one until a level admits them.
 */
export interface ScriptResource {
  // guard-exception(19): carried for the level that admits a script resource; every script naming one is refused.
  readonly name: string;
  readonly sourceSha256: string; // guard-exception(19): as `name`.
  readonly text: string; // guard-exception(19): as `name`.
}

export interface Program {
  readonly identity: ProgramIdentity;
  readonly options: ProfileOptions;
  readonly elements: readonly Element[];
  readonly flows: readonly Flow[];
  readonly variables: readonly string[];
  readonly processes: readonly CalledProcess[];
  /** Table 10.1 `isExecutable` of the root process, absent read as `false`. */
  readonly executable: boolean;
  /** The DMN resources deployed with the source, which a Business Rule Task's `decisionRef` names. */
  readonly decisionResources: readonly DecisionResource[];
  /** The deployment's resources its scripts name (`ScriptResource`), in name order. */
  // guard-exception(19): carried for the level that admits a script resource; every script naming one is refused.
  readonly scriptResources: readonly ScriptResource[];
  readonly retainedExtensions: readonly RetainedExtension[];
  readonly declarations: readonly ItemDecl[];
  /** The source forms CIB refuses deploying that the IL carries nothing else of, in source order. */
  readonly deploymentFacts: readonly DeploymentFact[];
  /** The root process's priorities and execution listeners, as `CalledProcess`'s. */
  readonly priorities: Priorities;
  readonly listeners: readonly ExecutionListener[];
  /**
   * The overriding priorities the population's job-definition command set on the program's job definitions, read before
   * an element's or a process's when a job is created; admission refuses one (`job.priorityOverride`).
   */
  readonly jobPriorityOverrides: readonly JobPriorityOverride[];
}

// Queries: read-only projections of a `Program`, in this module so that no module beyond the three hubs has more than
// five direct importers (guard 15). They project; they never dispatch on what an element means, so matching here does
// not compete with the dispatch owners.

export function elementHeader(element: Element): Header {
  switch (element.tag) {
    case ElementTag.Activity:
    case ElementTag.Scope:
    case ElementTag.Event:
    case ElementTag.Gateway:
    case ElementTag.Start:
      return element.header;
  }
  return assertNever(element);
}

/** The envelope of an Activity or Scope; other elements have none. */
export function elementEnvelope(element: Element): Envelope | null {
  switch (element.tag) {
    case ElementTag.Activity: case ElementTag.Scope: return element.payload.envelope;
    case ElementTag.Event: case ElementTag.Gateway: case ElementTag.Start: return null;
  }
  return assertNever(element);
}

export function elementActivity(element: Element): readonly [Header, ActivityPayload] | null {
  switch (element.tag) {
    case ElementTag.Activity: return [element.header, element.payload];
    case ElementTag.Scope: case ElementTag.Event: case ElementTag.Gateway: case ElementTag.Start: return null;
  }
  return assertNever(element);
}

export function elementScope(element: Element): readonly [Header, ScopePayload] | null {
  switch (element.tag) {
    case ElementTag.Scope: return [element.header, element.payload];
    case ElementTag.Activity: case ElementTag.Event: case ElementTag.Gateway: case ElementTag.Start: return null;
  }
  return assertNever(element);
}

export function elementEvent(element: Element): readonly [Header, EventPayload] | null {
  switch (element.tag) {
    case ElementTag.Event: return [element.header, element.payload];
    case ElementTag.Activity: case ElementTag.Scope: case ElementTag.Gateway: case ElementTag.Start: return null;
  }
  return assertNever(element);
}

export function elementGateway(element: Element): readonly [Header, GatewayPayload] | null {
  switch (element.tag) {
    case ElementTag.Gateway: return [element.header, element.payload];
    case ElementTag.Activity: case ElementTag.Scope: case ElementTag.Event: case ElementTag.Start: return null;
  }
  return assertNever(element);
}

export function elementStart(element: Element): readonly [Header, StartPayload] | null {
  switch (element.tag) {
    case ElementTag.Start: return [element.header, element.payload];
    case ElementTag.Activity: case ElementTag.Scope: case ElementTag.Event: case ElementTag.Gateway: return null;
  }
  return assertNever(element);
}

/** The subscription of a catch Event. */
export function eventPayloadCatch(payload: EventPayload): Subscription | null {
  switch (payload.role.tag) {
    case EventRoleTag.Catch: return payload.role.subscription;
    case EventRoleTag.Throw: case EventRoleTag.LinkCatch: case EventRoleTag.LinkThrow: return null;
  }
  return assertNever(payload.role);
}

/** The throw of a throw Event. */
export function eventPayloadThrow(payload: EventPayload): Throw | null {
  switch (payload.role.tag) {
    case EventRoleTag.Throw: return payload.role.record;
    case EventRoleTag.Catch: case EventRoleTag.LinkCatch: case EventRoleTag.LinkThrow: return null;
  }
  return assertNever(payload.role);
}

/** The Link name of a throwing Link Event. */
export function eventPayloadLinkThrow(payload: EventPayload): string | null {
  switch (payload.role.tag) {
    case EventRoleTag.LinkThrow: return payload.role.name;
    case EventRoleTag.Catch: case EventRoleTag.Throw: case EventRoleTag.LinkCatch: return null;
  }
  return assertNever(payload.role);
}

/** The Link name of a catching Link Event. */
export function eventPayloadLinkCatch(payload: EventPayload): string | null {
  switch (payload.role.tag) {
    case EventRoleTag.LinkCatch: return payload.role.name;
    case EventRoleTag.Catch: case EventRoleTag.Throw: case EventRoleTag.LinkThrow: return null;
  }
  return assertNever(payload.role);
}

/**
 * A throw as read outside its owners, the IL's one match on `Throw`; `installs` and `installsAll` are what a Signal's
 * receivers install (its payload's copy targets, and every visible name under a `variables="all"` entry), `effect` is a bound Message
 * throw's (PC-MESSAGE-09).
 */
export interface ThrowView { readonly terminates: boolean; readonly signal: SignalTrigger | null;
  readonly installs: readonly string[]; readonly installsAll: boolean; readonly effect: EffectBinding | null;
  /** A Signal throw whole, for what it evaluates as it broadcasts (`throwReads`). */
  readonly broadcast: SignalThrow | null;
  /**
   * Whether CIB parses the throw as a scope of its own (`elementStandsAsScope`): a Compensation throw or End
   * (`BpmnParse.java:1642`, `:3200`), a Cancel End (`:3168`) and a Message throw run as an external task (`:2556`), which is
   * named by its `type`, as CIB's mail and shell tasks are, whose throws admission refuses with it
   * (`throw.message.implementation`).
   */
  readonly scope: boolean; }

export function throwView(thrown: Throw): ThrowView {
  const none: ThrowView = { terminates: false, signal: null, installs: [], installsAll: false, effect: null, broadcast: null, scope: false };
  switch (thrown.tag) {
    case ThrowTag.Terminate: return { ...none, terminates: true };
    case ThrowTag.Signal:
      return {
        ...none, signal: { signalRef: thrown.payload.signalRef, name: thrown.payload.name },
        installs: copiedMappings(thrown.payload.payload).map((mapping) => mapping.target),
        installsAll: allVariables(thrown.payload.payload).length > 0, broadcast: thrown.payload,
      };
    case ThrowTag.Message: return { ...none, effect: thrown.payload.binding, scope: thrown.payload.implementation === "type" };
    case ThrowTag.Compensation: case ThrowTag.Cancel: return { ...none, scope: true };
    case ThrowTag.None: case ThrowTag.Error: case ThrowTag.Escalation: case ThrowTag.Unlisted: return none;
  }
  return assertNever(thrown);
}

/** The effect a bound Message throw opens, as a Service Task's. */
export function throwEffect(thrown: Throw): EffectBinding | null { return throwView(thrown).effect; }

/** The outgoing flows of an element, boundaries' flows excluded. */
export function elementOutgoing(element: Element): readonly FlowId[] {
  switch (element.tag) {
    case ElementTag.Activity: case ElementTag.Scope: return element.payload.envelope.outgoing;
    case ElementTag.Event: case ElementTag.Gateway: case ElementTag.Start: return element.payload.outgoing;
  }
  return assertNever(element);
}

/**
 * The `camunda:inputOutput` parameters of an element, its inputs and its outputs (`MappingDialect.IoParameter`): an
 * Activity's or Scope's among its other mappings, an Event's, Gateway's or start's on its `EventEnvelope`, where the
 * reader fills them only as CIB parses them. CIB makes an element carrying any of them a variable scope
 * (`BpmnParse.java:4799-4814`), whose output parameters run as it is destroyed (CIB-EXT-0016).
 */
export function elementParameters(element: Element): readonly [readonly Mapping[], readonly Mapping[]] {
  const ioParameter = (mapping: Mapping): boolean => mapping.dialect === MappingDialect.IoParameter;
  const { inputs, outputs } = element.payload.envelope;
  return [inputs.filter(ioParameter), outputs.filter(ioParameter)];
}

/**
 * What a program's readers take of a Gateway's kind without matching it: the candidates and default of a conditional
 * Gateway, whether one activation may leave on several flows at once, and whether it waits for an event.
 */
export interface Routing {
  readonly conditional: { readonly candidates: readonly FlowId[]; readonly defaultFlow: FlowId | null } | null;
  readonly concurrent: boolean;
  readonly waits: boolean;
}

export function gatewayKindRoutes(kind: GatewayKind): Routing {
  switch (kind.tag) {
    case GatewayKindTag.Exclusive:
      return { conditional: { candidates: kind.candidates, defaultFlow: kind.default }, concurrent: false, waits: false };
    case GatewayKindTag.Inclusive:
      return { conditional: { candidates: kind.candidates, defaultFlow: kind.default }, concurrent: true, waits: false };
    case GatewayKindTag.Parallel:
      return { conditional: null, concurrent: true, waits: false };
    case GatewayKindTag.EventBased:
      return { conditional: null, concurrent: false, waits: true };
  }
  return assertNever(kind);
}

/**
 * Whether CIB parses the element's own execution as a scope, by the element alone (`programStandsAsScope` adds the one
 * site its program decides): every `setScope(true)` of `BpmnParse` (`v2.2.0`) but a loop body's (`:1811`), which
 * `programKeepsScope` adds. A Sub-Process of any kind (`:3887`, `:3907`), an Event-Based Gateway (`:2099`), the throws
 * `ThrowView.scope` names, an Activity whose work is one (`workScopeInLoop`) and, where the Activity does not loop, a Call
 * (`:4004`), the host of a boundary that catches no compensation (`:3297`) and an Activity carrying `camunda:inputOutput`
 * (`:4814`), as an Event does. CIB reads that last one by the element's presence, so the reader refuses an empty one
 * (CIB-LIM-0179); a User Task's Property (`:4247`) is its work's (`UserWork.properties`).
 */
export function elementStandsAsScope(element: Element): boolean {
  if (elementScope(element) !== null) return true;
  const parameters = elementParameters(element).some((mappings) => mappings.length > 0);
  const activity = elementActivity(element);
  if (activity !== null) {
    const { work, envelope } = activity[1];
    return workScopeInLoop(work) || (envelope.multiInstance === null &&
      (parameters || workCall(work) !== null ||
        envelope.boundaries.some((boundary) => !triggerIsCompensation(boundary.subscription.trigger))));
  }
  const event = elementEvent(element);
  if (event !== null) {
    const record = eventPayloadThrow(event[1]);
    return parameters || (record !== null && throwView(record).scope);
  }
  const gateway = elementGateway(element);
  return gateway !== null && gatewayKindRoutes(gateway[1].kind).waits;
}

/** The incoming flows of an element; a start Event has none. */
export function elementIncoming(element: Element): readonly FlowId[] {
  switch (element.tag) {
    case ElementTag.Activity: case ElementTag.Scope: return element.payload.envelope.incoming;
    case ElementTag.Event: case ElementTag.Gateway: return element.payload.incoming;
    case ElementTag.Start: return [];
  }
  return assertNever(element);
}

/**
 * Whether the element is a Compensation Activity, an Activity or Scope marked `isForCompensation` (BPMN 2.0.2 §10.7.1,
 * Table 10.3): the one reading of a compensation handler outside the Event Sub-Processes, whether an Association names
 * it or not, as CIB reads it (`BpmnParse.java:2057-2059`).
 */
export function elementIsCompensationActivity(element: Element): boolean {
  return elementEnvelope(element)?.forCompensation === true;
}

/**
 * Whether an element begins when its parent Scope is entered without a none start Event: it has no incoming flow, is
 * no Compensation Activity and is no Event Sub-Process (BPMN 2.0.2 §10.7.1, §13.3.4, §13.5.5).
 */
export function elementBeginsImplicitly(element: Element): boolean {
  const scope = elementScope(element);
  const eventSubProcess = scope !== null && scopeKindStart(scope[1].kind) !== null;
  return elementIncoming(element).length === 0 && elementStart(element) === null && !elementIsCompensationActivity(element) && !eventSubProcess;
}

/**
 * Whether the element is a Sub-Process other than an Event Sub-Process, without a loop: the scopes whose marks stand as
 * jobs. A Transaction Sub-Process's marks parse as an embedded one's (`BpmnParse.java:3881,3905`).
 */
function embeddedUnlooped(element: Element): ScopePayload | null {
  const scope = elementScope(element);
  return scope !== null && scopeKindStart(scope[1].kind) === null && scope[1].envelope.multiInstance === null ? scope[1] : null;
}

/**
 * Lean's `Element.jobStanding`: whether the element's asynchronous continuations stand as jobs of their own (PLAN:J design
 * D): an Activity whose work does (`workStandsAsJob`) or a Sub-Process other than an Event Sub-Process, neither looping.
 */
export function elementJobStanding(element: Element): boolean {
  const activity = elementActivity(element);
  if (activity !== null) return workStandsAsJob(activity[1].work) && activity[1].envelope.multiInstance === null;
  return embeddedUnlooped(element) !== null;
}

/**
 * Lean's `Element.effectHost`: whether the element hosts an effect: an Activity, looping or not, whose work opens a host
 * effect or runs a script (`workStandsAsJob` false). The effect's wait stands for the job of its `asyncBefore`, its own
 * or its loop's (CIB-EXT-0001, PLAN:J design D), so the kernel crosses that mark inside the input and runs nothing past
 * it there.
 */
export function elementEffectHost(element: Element): boolean {
  const activity = elementActivity(element);
  return activity !== null && !workStandsAsJob(activity[1].work);
}

/**
 * Lean's `Element.bodyStanding`: whether the element's Multi-Instance body stands its `asyncBefore` as a job where a flow
 * arrives: a looping Activity's or a looping Sub-Process's other than an Event Sub-Process's, whatever its work
 * (`BpmnParse.java:2412-2426`, `PvmAtomicOperationTransitionCreateScope.java:28-31`).
 */
export function elementBodyStanding(element: Element): boolean {
  const activity = elementActivity(element);
  if (activity !== null) return activity[1].envelope.multiInstance !== null;
  const scope = elementScope(element);
  return scope !== null && scopeKindStart(scope[1].kind) === null && scope[1].envelope.multiInstance !== null;
}

/**
 * Lean's `Element.instanceStanding`: whether each instance of the element's Multi-Instance loop stands its `asyncBefore`
 * as a job of its own (R-01), `elementJobStanding`'s looping twin: a body that stands its jobs (`elementBodyStanding`)
 * other than an effect host's, whose effect's wait stands for the instance's job (CIB-EXT-0001, PLAN:J design D).
 */
export function elementInstanceStanding(element: Element): boolean {
  return elementBodyStanding(element) && !elementEffectHost(element);
}

/**
 * Lean's `Element.jobBefore`: whether an arrival at the element waits for its `asyncBefore` job, or its body's; an
 * intermediate or End Event's and a Gateway's included, on the element's own job counter
 * (`PvmAtomicOperationTransitionCreateScope.java:28-31`).
 */
export function elementJobBefore(element: Element): boolean {
  const event = elementEvent(element);
  if (event !== null) return event[1].envelope.asyncBefore;
  const gateway = elementGateway(element);
  if (gateway !== null) return gateway[1].envelope.asyncBefore;
  return (elementJobStanding(element) || elementBodyStanding(element)) && (elementEnvelope(element)?.asyncBefore ?? false);
}

/** Lean's `Element.executionListeners`: an element's execution listeners, from whichever payload carries them. */
export function elementExecutionListeners(element: Element): readonly ExecutionListener[] {
  return elementEnvelope(element)?.listeners ?? elementEvent(element)?.[1].envelope.listeners ??
    elementGateway(element)?.[1].envelope.listeners ?? elementStart(element)?.[1].envelope.listeners ?? [];
}

/**
 * Lean's `Element.jobAfter`: whether its completion leaves by its `asyncAfter` jobs, one per flow it leaves by or, with
 * no outgoing flow, one `finish` job: any Activity's or Sub-Process's other than an Event Sub-Process's, an effect's
 * completion included, a looping one's on its Multi-Instance body's completion, which CIB's own marks stand at
 * (`BpmnParse.java:2412-2426`); and any intermediate or End Event's, whose job CIB creates at the same operations as an
 * Activity's (`PvmAtomicOperationTransitionNotifyListenerTake.java:27-28`, `PvmAtomicOperationActivityEnd.java:42`); and
 * any Gateway's, one job per transition it takes (`PvmAtomicOperationTransitionDestroyScope.java:96-135`); and any start
 * Event's, as CIB parses a start's marks as any activity's (`BpmnParse.java:953`, R-37). A boundary is no element
 * (`Feature.Flow.leavesByJobs`).
 */
export function elementJobAfter(element: Element): boolean {
  const activity = elementActivity(element);
  if (activity !== null) return activity[1].envelope.asyncAfter;
  const event = elementEvent(element);
  if (event !== null) return event[1].envelope.asyncAfter;
  const gateway = elementGateway(element);
  if (gateway !== null) return gateway[1].envelope.asyncAfter;
  const start = elementStart(element);
  if (start !== null) return start[1].envelope.asyncAfter;
  const scope = elementScope(element);
  return scope !== null && scopeKindStart(scope[1].kind) === null && scope[1].envelope.asyncAfter;
}

/**
 * Lean's `Element.asksAsyncAfter`: whether the element's `asyncAfter` mark is asked as it completes (`elementJobAfter`): not
 * a Compensation Activity's, as CIB ends a handler without asking its marks (CIB-LIM-0042). The one decision the leave
 * (`leavesByJobs` in `feature/flow.ts`) and the host's requirements (`host.ts`) read.
 */
export function elementAsksAsyncAfter(element: Element): boolean {
  return elementJobAfter(element) && !elementIsCompensationActivity(element);
}

/**
 * Lean's `Element.standsHandler`: whether the element is a Compensation Event Sub-Process marked `asyncBefore`, whose job
 * stands in its handler context in place of the handler's begin (R-07): CIB starts a compensation handler that is an
 * Event Sub-Process by `executeActivity` (`CompensationEventHandler.java:70-71`), whose start reaches the async-capable
 * `ACTIVITY_START_CREATE_SCOPE` (`PvmAtomicOperationActivityStartCreateScope.java:30`), unlike a Compensation Activity's
 * `ACTIVITY_START` (CIB-LIM-0042).
 */
export function elementStandsHandler(element: Element): boolean {
  const scope = elementScope(element);
  if (scope === null || !scope[1].envelope.asyncBefore) return false;
  const start = scopeKindStart(scope[1].kind);
  return start !== null && triggerIsCompensation(start.trigger);
}

/**
 * Lean's `Element.standsParent`: whether the element is an Event Sub-Process marked `asyncBefore` whose start a trigger
 * fires, which stands that mark as a job on its own job counter in the scope occurrence it fires in (R-06); a Compensation
 * one stands in its handler context instead (`elementStandsHandler`), an Error or Escalation one stands none. A
 * non-interrupting Timer one's firing that closes the Timer cancels the Timer's reservation, which no begin takes
 * (`standFired`), as a start's and a boundary's do (R-37).
 */
export function elementStandsParent(element: Element): boolean {
  const scope = elementScope(element);
  if (scope === null || !scope[1].envelope.asyncBefore) return false;
  const start = scopeKindStart(scope[1].kind);
  if (start === null) return false;
  const view = triggerView(start.trigger);
  return view.timer !== null || view.message !== null || view.signal !== null || view.condition !== null;
}

/**
 * Lean's `Element.declares`: whether `id` is the element itself or one of its boundaries, what may number a job in the
 * scope occurrence the element is a child of (`Feature.Flow.openJob`), since a boundary leaves in its host's scope
 * occurrence.
 */
export function elementDeclares(element: Element, id: ElementId): boolean {
  return elementHeader(element).id === id || (elementEnvelope(element)?.boundaries.some((boundary) => boundary.id === id) ?? false);
}

/**
 * Whether `element` waits for an input before it completes, so a token that reaches it stops in its closure: a User,
 * Service or Receive Task, a Script or Business Rule Task whose result an external worker delivers, or a catching Event.
 * An Event-Based Gateway passes on, since each element it leads to waits.
 */
export function elementWaitsForInput(element: Element): boolean {
  const activity = elementActivity(element);
  if (activity !== null) {
    const work = activity[1].work;
    return workIsUser(work) || workIsService(work) || workReceive(work) !== null || (workReader(work)?.script ?? null) !== null;
  }
  const event = elementEvent(element);
  return event !== null && eventPayloadCatch(event[1]) !== null;
}

/**
 * A trigger's payload under its kind, `null` under every other: the IL's one match on `Trigger` (`triggerTimer` and so
 * on); `variables` are what a catch of an Error or Escalation sets from what it caught.
 */
export interface TriggerView { readonly timer: TimerTrigger | null; readonly message: MessageTrigger | null;
  readonly signal: SignalTrigger | null; readonly condition: ConditionTrigger | null; readonly variables: readonly string[];
  readonly unlisted: UnlistedTrigger | null; readonly compensation: boolean; }

export function triggerView(trigger: Trigger): TriggerView {
  const none: TriggerView = { timer: null, message: null, signal: null, condition: null, variables: [], unlisted: null, compensation: false };
  switch (trigger.tag) {
    case TriggerTag.Timer: return { ...none, timer: trigger.payload };
    case TriggerTag.Message: return { ...none, message: trigger.payload };
    case TriggerTag.Signal: return { ...none, signal: trigger.payload };
    case TriggerTag.Condition: return { ...none, condition: trigger.payload };
    case TriggerTag.Error:
      return { ...none, variables: [trigger.payload.codeVariable, trigger.payload.messageVariable].filter((name) => name !== null) };
    case TriggerTag.Escalation: return { ...none, variables: [trigger.payload.codeVariable].filter((name) => name !== null) };
    case TriggerTag.Compensation: return { ...none, compensation: true };
    case TriggerTag.Cancel: return none;
    case TriggerTag.Unlisted: return { ...none, unlisted: trigger.form };
  }
  return assertNever(trigger);
}

/** The Timer, Message or Conditional trigger of a trigger, if it is one. */
export function triggerTimer(trigger: Trigger): TimerTrigger | null { return triggerView(trigger).timer; }
export function triggerMessage(trigger: Trigger): MessageTrigger | null { return triggerView(trigger).message; }
export function triggerCondition(trigger: Trigger): ConditionTrigger | null { return triggerView(trigger).condition; }
export function triggerUnlisted(trigger: Trigger): UnlistedTrigger | null { return triggerView(trigger).unlisted; }
/** Whether a trigger is a Compensation Event's. */
export function triggerIsCompensation(trigger: Trigger): boolean { return triggerView(trigger).compensation; }

/** The start subscription of an Event Sub-Process scope, if it is one. */
export function scopeKindStart(kind: ScopeKind): Subscription | null {
  switch (kind.tag) {
    case ScopeKindTag.EventSubProcess: return kind.start;
    case ScopeKindTag.Embedded: case ScopeKindTag.Transaction: return null;
  }
  return assertNever(kind);
}

export function valueSourceLiteral(source: ValueSource): string | null {
  switch (source.tag) { case ValueSourceTag.Literal: return source.value; case ValueSourceTag.Expression: return null; }
  return assertNever(source);
}

/**
 * Each program's elements by identifier, the first element of each identifier as `find` takes it, built once per program
 * object: a program is immutable, and a search of its elements at every lookup was a long closure's most frequent query
 * (`automatic-loop-tail-at-closure-bound`, 2026-11-29). An index of a program nothing holds goes with it.
 */
const elementIndexes = new WeakMap<Program, ReadonlyMap<ElementId, Element>>();

function elementIndex(program: Program): ReadonlyMap<ElementId, Element> {
  const held = elementIndexes.get(program);
  if (held !== undefined) return held;
  const index = new Map<ElementId, Element>();
  for (const element of program.elements) {
    const { id } = elementHeader(element);
    if (!index.has(id)) index.set(id, element);
  }
  elementIndexes.set(program, index);
  return index;
}

/** Lean's `Program.element?`: the first element whose identifier is `id`. */
export function programElement(program: Program, id: ElementId): Element | null {
  return elementIndex(program).get(id) ?? null;
}

/**
 * Lean's `Program.stagesInstances`: whether the element `id` stages its Multi-Instance instances behind their own
 * `asyncBefore` jobs (R-01): its loop is marked `asyncBefore` and each instance stands that mark as a job of its own.
 */
export function programStagesInstances(program: Program, id: ElementId): boolean {
  const element = programElement(program, id);
  return element !== null && elementInstanceStanding(element) && (elementEnvelope(element)?.multiInstance?.asyncBefore ?? false);
}

/**
 * Lean's `Program.standsHandler`: whether the element `id` is a Compensation Event Sub-Process whose `asyncBefore` stands
 * as a job in its handler context (`elementStandsHandler`, R-07); `beginHandler` in `feature/compensation.ts` stands it in
 * place of the handler's begin.
 */
export function programStandsHandler(program: Program, id: ElementId): boolean {
  const element = programElement(program, id);
  return element !== null && elementStandsHandler(element);
}

/** Lean's `Program.standsParent`: whether the element `id` stands its `asyncBefore` in its parent (`elementStandsParent`, R-06). */
export function programStandsParent(program: Program, id: ElementId): boolean {
  const element = programElement(program, id);
  return element !== null && elementStandsParent(element);
}

/**
 * Each program's Sequence Flows by identifier, the first flow of each identifier as `find` takes it, built once per program
 * object as `elementIndexes` is: a path asks for the flow at every step (`admission-cost.test.ts`).
 */
const flowIndexes = new WeakMap<Program, ReadonlyMap<FlowId, Flow>>();

function flowIndex(program: Program): ReadonlyMap<FlowId, Flow> {
  const held = flowIndexes.get(program);
  if (held !== undefined) return held;
  const index = new Map<FlowId, Flow>();
  for (const flow of program.flows) {
    if (!index.has(flow.id)) index.set(flow.id, flow);
  }
  flowIndexes.set(program, index);
  return index;
}

/** Lean's `Program.flow?`: the first Sequence Flow whose identifier is `id`. */
export function programFlow(program: Program, id: FlowId): Flow | null {
  return flowIndex(program).get(id) ?? null;
}

export function programTarget(program: Program, flow: FlowId): ElementId | null {
  return programFlow(program, flow)?.target ?? null;
}

export function programSource(program: Program, flow: FlowId): ElementId | null {
  return programFlow(program, flow)?.source ?? null;
}

/** The Event-Based Gateway a catch Event is an arm of, if a flow from one enters it. */
export function programArmedBy(program: Program, payload: EventPayload): ElementId | null {
  for (const flowId of payload.incoming) {
    const source = programSource(program, flowId);
    const found = source === null ? null : programElement(program, source);
    const gateway = found === null ? null : elementGateway(found);
    if (gateway !== null && gatewayKindRoutes(gateway[1].kind).waits) return gateway[0].id;
  }
  return null;
}

/**
 * Whether CIB parses the element's own execution, one instance's of a looping Activity, as a scope: the one owner of that
 * reading (R-49, clause 4). `elementStandsAsScope`, and an intermediate catch no Event-Based Gateway arms
 * (`BpmnParse.java:1531`).
 */
export function programStandsAsScope(program: Program, element: Element): boolean {
  if (elementStandsAsScope(element)) return true;
  const event = elementEvent(element);
  return event !== null && eventPayloadCatch(event[1]) !== null && programArmedBy(program, event[1]) === null;
}

/**
 * Whether CIB keeps a scope execution for the element past its completion: its own (`programStandsAsScope`) or its loop
 * body's (`BpmnParse.java:1811`).
 */
export function programKeepsScope(program: Program, element: Element): boolean {
  return (elementEnvelope(element)?.multiInstance ?? null) !== null || programStandsAsScope(program, element);
}

/**
 * Whether a begun occurrence of the element enters a frame of its own whether or not it has locals to put there (R-49):
 * the elements CIB parses as a scope where the profile keeps local values in a frame, and none under the standards
 * reading, whose occurrences enter one only where it holds something.
 */
export function programFramesElement(program: Program, element: Element): boolean {
  switch (program.options.localValues) {
    case LocalValues.OutputSet:
      return false;
    case LocalValues.ActivityLocals:
      return programStandsAsScope(program, element);
  }
  return assertNever(program.options.localValues);
}

/** Whether `element` is a process-level element of a called process. */
export function programInCalledProcess(program: Program, element: ElementId): boolean {
  return program.processes.some((process) => process.children.includes(element));
}

/** The elements whose parent is `parent`; `null` is the root process level. */
export function programChildren(program: Program, parent: ElementId | null): readonly Element[] {
  return program.elements.filter((element) => {
    const header = elementHeader(element);
    return header.parent === parent && !(parent === null && programInCalledProcess(program, header.id));
  });
}

/**
 * Lean's `Program.standingScopeStart?`: the start Event of the Scope `scope` where its `asyncBefore` stands as a job
 * (R-37), an Event Sub-Process's triggered start or a Sub-Process's none start, inside the scope occurrence the Scope's
 * begin entered, in place of the start's begin.
 */
export function programStandingScopeStart(program: Program, scope: ElementId): ElementId | null {
  for (const child of programChildren(program, scope)) {
    const start = elementStart(child);
    if (start !== null && start[1].envelope.asyncBefore) return start[0].id;
  }
  return null;
}

/**
 * Lean's `Program.rootStart?`: the start Event `id` of the root process, read off the root's children: a called
 * process's start and a Sub-Process's are none.
 */
export function programRootStart(program: Program, id: ElementId): StartPayload | null {
  for (const child of programChildren(program, null)) {
    const start = elementStart(child);
    if (start !== null && start[0].id === id) return start[1];
  }
  return null;
}

/**
 * Lean's `Program.standingStart?`: the start Event `id` of the root process where its `asyncBefore` stands as a job
 * (R-37): the instance starts with that job in place of the start's begin, as CIB makes the process start the job's
 * operation (`PvmAtomicOperationProcessStart.java:31-38`). Read off the root's children, so the job's element is one the
 * root declares. A Sub-Process's start stands at its scope's begin (`programStandingScopeStart`); a called process's is
 * none.
 */
export function programStandingStart(program: Program, id: ElementId): StartPayload | null {
  const start = programRootStart(program, id);
  return start !== null && start.envelope.asyncBefore ? start : null;
}

/**
 * Lean's `Program.startStands`: whether the start Event `id` is marked `asyncBefore`, so where an instance starts at it
 * its job stands in the instance's root in place of its begin, the root's (`programStandingStart`) and a called
 * process's, which its Call stands (`feature/work/call.ts#invoke`).
 */
export function programStartStands(program: Program, id: ElementId): boolean {
  const element = programElement(program, id);
  const start = element === null ? null : elementStart(element);
  return start !== null && start[1].envelope.asyncBefore;
}

/**
 * Whether the process an instance runs declares the item `name`: the root process for `null`, else the called process
 * of the definition its Call bound.
 */
export function programDeclares(program: Program, definition: DefinitionRef | null, name: string): boolean {
  if (definition === null) return program.variables.includes(name);
  return program.processes.some((process) => definitionRefEquals(process.definition, definition) && process.variables.includes(name));
}

/**
 * The Scope element that declares the item `name` (`ScopePayload.items`); `null` for any other name, a process's item
 * included. Element identifiers are unique, so at most one Scope declares it.
 */
export function programItemScope(program: Program, name: string): ElementId | null {
  return itemScopeIndex(program).get(name) ?? null;
}

/**
 * Each program's item names by the first Scope element that declares them, as `programItemScope`'s search finds it,
 * built once per program object like `elementIndex`: every visibility test of a variable asks it (`shows`).
 */
const itemScopeIndexes = new WeakMap<Program, ReadonlyMap<string, ElementId>>();

function itemScopeIndex(program: Program): ReadonlyMap<string, ElementId> {
  const held = itemScopeIndexes.get(program);
  if (held !== undefined) return held;
  const index = new Map<string, ElementId>();
  for (const element of program.elements) {
    const scope = elementScope(element);
    if (scope === null) continue;
    for (const item of scope[1].items) if (!index.has(item)) index.set(item, scope[0].id);
  }
  itemScopeIndexes.set(program, index);
  return index;
}

/**
 * The carried processes a Call's selector admits for `caller` (`callWorkSelects`);
 * admission requires exactly one. Two versions of one key coexist because `Header.id` stays unique (PC-SCOPE-03).
 */
export function programCalledProcessFor(program: Program, resolution: CalledElementResolution, caller: CallerRef,
  work: CallWork): readonly CalledProcess[] {
  const chosen = callWorkSelects(resolution, caller, work, program.processes.map((process) => process.definition));
  return program.processes.filter((process) => chosen.some((definition) => definitionRefEquals(definition, process.definition)));
}

/** Whether a Call names the root process: by QName under `qualifiedName`, by key text under `cibKey`. */
export function programCallsRoot(program: Program, resolution: CalledElementResolution, work: CallWork): boolean {
  const { processId: key, namespace } = program.identity;
  return callWorkNamesDefinition(resolution, work, { key, namespace, version: null, versionTag: null, deployment: null, tenant: null, sourceSha256: null });
}

/**
 * Lean's `Program.decisionDefinitions`: every decision the program carries with its definition identity and the resource
 * that declares it, its id as the key, its version and tag, and its resource's deployment, tenant and digest.
 */
export function programDecisionDefinitions(program: Program): ReadonlyArray<readonly [DefinitionRef, DecisionResource, Decision]> {
  return program.decisionResources.flatMap((resource) => resource.decisions.map((decision) => [{
    key: decision.id, namespace: null, version: decision.version, versionTag: decision.versionTag, deployment: resource.deployment,
    tenant: resource.tenant, sourceSha256: resource.sourceSha256,
  }, resource, decision] as const));
}

/**
 * Lean's `Program.decisionSelected?`: the decision a Business Rule Task's work selects for a caller deployed at
 * `caller`, with the resource that declares it and so resolves its required decisions, the one definition its
 * literal key and binding admit (`callBindingSelects`); `null` for an expression key, none or several.
 */
export function programDecisionSelected(program: Program, caller: CallerRef, work: RuleWork):
  readonly [DecisionResource, Decision] | null {
  if (work.decision.tag !== ValueSourceTag.Literal) return null;
  const key = work.decision.value;
  const carried = programDecisionDefinitions(program);
  const chosen = callBindingSelects(work.binding, caller, (definition) => definition.key === key, carried.map(([definition]) => definition));
  if (chosen.length !== 1) return null;
  const found = carried.find(([definition]) => definitionRefEquals(definition, chosen[0]!));
  return found === undefined ? null : [found[1], found[2]];
}

/**
 * Lean's `Program.decisionFor?`: the decision `programDecisionSelected` selects. Admission refuses a key two resources
 * declare (`decision.duplicateId`), so under the admitted `latest` binding the key alone decides.
 */
export function programDecisionFor(program: Program, caller: CallerRef, work: RuleWork): Decision | null {
  return programDecisionSelected(program, caller, work)?.[1] ?? null;
}

/**
 * Lean's `Program.initiatorOf`: the `camunda:initiator` a process names, the root's for `null`, from whichever of its
 * starts names it, as CIB keeps it on the process definition (`BpmnParse.java:1006-1012`); admission admits one name per
 * process (`start.initiator.conflicting`).
 */
export function programInitiatorOf(program: Program, process: CalledProcess | null): string | null {
  for (const element of process === null ? programChildren(program, null) : programProcessChildren(program, process)) {
    const start = elementStart(element);
    if (start !== null && start[1].initiator !== null) return start[1].initiator;
  }
  return null;
}

/** The process-level elements of a called process. */
export function programProcessChildren(program: Program, process: CalledProcess): readonly Element[] {
  return process.children.flatMap((id) => {
    const element = programElement(program, id);
    return element === null ? [] : [element];
  });
}

/**
 * The start Event a Call begins its called process at: the first of the process's process-level None Start Events, the
 * one start BPMN 2.0.2 §10.5.2 invokes a called Process at (`BPMN-2.0.2.md:7348`). Admission refuses a Call whose bound
 * process has none (`work.call.calledWithoutNoneStart`).
 */
export function programCalledStart(program: Program, process: CalledProcess): Header | null {
  for (const child of programProcessChildren(program, process)) {
    const start = elementStart(child);
    if (start !== null && start[1].subscription === null) return start[0];
  }
  return null;
}

/**
 * The elements on the level of `header`'s element: its parent's children, or at a process's top level that process's
 * own, since `programChildren(program, null)` is only the root process's and a called Process behaves as a normal
 * Process (BPMN 2.0.2 §13.3.4).
 */
export function programSiblings(program: Program, header: Header): readonly Element[] {
  const process = header.parent === null ? program.processes.find((candidate) => candidate.children.includes(header.id)) : undefined;
  return process === undefined ? programChildren(program, header.parent) : programProcessChildren(program, process);
}

/**
 * The called process `header`'s element belongs to: the one whose top level holds the element or its outermost
 * enclosing element; `null` for an element of the root process.
 */
export function programProcessOf(program: Program, header: Header): CalledProcess | null {
  let top = header.id;
  for (let fuel = program.elements.length; fuel > 0; fuel -= 1) {
    const element = programElement(program, top);
    const parent = element === null ? null : elementHeader(element).parent;
    if (parent === null) break;
    top = parent;
  }
  return program.processes.find((process) => process.children.includes(top)) ?? null;
}

/**
 * Lean's `Program.caller`: the caller a Call or a Business Rule Task on `header`'s element binds for, its copy's deploy
 * ordinal and tenant, for an element of another deployment's process the program carries, else the program's own, so a
 * process binds the same callees in every program that carries it (PC-SCOPE-03).
 */
export function programCaller(program: Program, header: Header): CallerRef {
  const process = programProcessOf(program, header);
  return process !== null && process.definition.deployment !== null
    ? { deployment: process.definition.deployment, tenant: process.definition.tenant }
    : { deployment: program.identity.deployment, tenant: program.identity.tenant };
}

/**
 * The source element type of an element or boundary, which semantic publication shows. A boundary has no header; BPMN
 * has one element type for it.
 */
export function programSourceType(program: Program, id: ElementId): string | null {
  const element = programElement(program, id);
  if (element !== null) return elementHeader(element).sourceType;
  const host = program.elements.find((candidate) =>
    (elementEnvelope(candidate)?.boundaries ?? []).some((boundary) => boundary.id === id));
  return host === undefined ? null : "boundaryEvent";
}

/** A boundary by its id, with the element it is attached to. */
export function programBoundary(program: Program, id: ElementId): readonly [Element, Boundary] | null {
  for (const element of program.elements) {
    const envelope = elementEnvelope(element);
    const boundary = envelope?.boundaries.find((candidate) => candidate.id === id);
    if (boundary !== undefined) return [element, boundary];
  }
  return null;
}

/** Lean's `Element.priorities`: the `camunda:jobPriority` and `camunda:taskPriority` an element carries itself. */
export function elementPriorities(element: Element): Priorities {
  return element.payload.envelope.priorities;
}

/** Lean's `Program.processPriorities`: the priorities of the process that declares `header`'s element. */
export function programProcessPriorities(program: Program, header: Header): Priorities {
  return programProcessOf(program, header)?.priorities ?? program.priorities;
}

/**
 * Lean's `Program.jobPrioritySource`: the `camunda:jobPriority` CIB evaluates as it creates a job of `element`, a
 * boundary's own, else the element's own, else the declaring process's; a looping element's job for its Multi-Instance
 * body (`inner = false`) reads the process's alone, as CIB parses the body without the element's attribute.
 */
export function programJobPrioritySource(program: Program, element: ElementId, inner: boolean): ValueSource | null {
  const boundary = programBoundary(program, element);
  if (boundary !== null) return boundary[1].envelope.priorities.job ?? programProcessPriorities(program, elementHeader(boundary[0])).job;
  const found = programElement(program, element);
  if (found === null) return null;
  const body = !inner && (elementEnvelope(found)?.multiInstance ?? null) !== null;
  return (body ? null : elementPriorities(found).job) ?? programProcessPriorities(program, elementHeader(found)).job;
}

/** Lean's `Program.taskPrioritySource`: the `camunda:taskPriority` CIB evaluates as it creates `element`'s external task. */
export function programTaskPrioritySource(program: Program, element: ElementId): ValueSource | null {
  const found = programElement(program, element);
  return found === null ? null : elementPriorities(found).task ?? programProcessPriorities(program, elementHeader(found)).task;
}

/**
 * Lean's `Program.executionListeners`: the execution listeners the element or boundary `id` declares, its own and never
 * its host's; none for an identifier the program declares neither.
 */
export function programExecutionListeners(program: Program, id: ElementId): readonly ExecutionListener[] {
  const element = programElement(program, id);
  if (element !== null) return elementExecutionListeners(element);
  return programBoundary(program, id)?.[1].envelope.listeners ?? [];
}

/**
 * Lean's `Program.outgoing?`: the outgoing flows of an element or a boundary, a boundary's own and never its host's;
 * `null` for an identifier the program declares neither.
 */
export function programOutgoing(program: Program, id: ElementId): readonly FlowId[] | null {
  const element = programElement(program, id);
  if (element !== null) return elementOutgoing(element);
  return programBoundary(program, id)?.[1].outgoing ?? null;
}

/** The identifier publication and addressing show for an element or boundary: the one its author wrote. */
export function programPublicId(program: Program, id: ElementId): ElementId {
  const element = programElement(program, id);
  if (element !== null) return elementHeader(element).origin.sourceId;
  return programBoundary(program, id)?.[1].sourceId ?? id;
}

/**
 * Lean's `Program.publicNamed`: the identifiers whose public identifier (`programPublicId`) may be `id`, every element's
 * and boundary's whose author wrote `id`, and `id` itself, each once. One pass over the program, never over a state.
 */
export function programPublicNamed(program: Program, id: ElementId): ElementId[] {
  const named = [id, ...program.elements.flatMap((element) => [
    ...(elementHeader(element).origin.sourceId === id ? [elementHeader(element).id] : []),
    ...(elementEnvelope(element)?.boundaries ?? []).filter((boundary) => boundary.sourceId === id).map((boundary) => boundary.id),
  ])];
  return named.filter((candidate, index) => named.indexOf(candidate) === index);
}

/**
 * Whether the element's occurrences are published: a Link Event, throw or catch, publishes none, since its token passes
 * on as if the Sequence Flow connected the elements around it (`onward`), the observation contract's Link exception
 * ([publication](../../../../docs/kernel/semantics/PUBLICATION-AND-OBSERVATION-SEMANTICS-SPEC.md#flow-node-occurrences),
 * CIB-AGR-0018).
 */
export function programPublishesOccurrences(program: Program, id: ElementId): boolean {
  const element = programElement(program, id);
  const event = element === null ? null : elementEvent(element);
  return event === null || (eventPayloadLinkThrow(event[1]) === null && eventPayloadLinkCatch(event[1]) === null);
}
