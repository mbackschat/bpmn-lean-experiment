/**
 * What an Activity does, one record per kind, and the IL's queries on it, transcribed from `Kernel/IL/Types/Work.lean`.
 * Part of `il/types.ts`, which re-exports it.
 */
import { assertNever, type Expression, type Mapping, type ParameterScript, type ValueSource } from "./expression.js";
import type { Connector, CorrelationCriterion, EffectBinding, ExtensionProperty, FieldInjection, ItemDecl, MessageTrigger, TimerTrigger } from "./message.js";
import type { CallBinding, CallWork } from "./reference.js";

/**
 * A `camunda:formRef` and the `formRefBinding` and `formRefVersion` beside it, each the attribute's text
 * (`BpmnParse.java:2851-2886`); admission refuses every one (`work.user.formRef`, `start.formRef`): the kernel has no
 * deployed form definition to resolve it against (OD6).
 */
export interface FormRef { readonly key: string; readonly binding: string | null; readonly version: string | null; }

/**
 * A form as CIB's one `DefaultFormHandler` reads it on a User Task and on a process's initial Start Event
 * (`DefaultFormHandler.java:76-200`, `BpmnParse.java:1052-1074`): its `camunda:formKey` text, its fields' `(id, type)`
 * pairs in document order and its `camunda:formRef`. One admission rule reads it for both holders
 * (`Admission.Work.form`); every other detail of the form is inert (`bpmn-source`'s `form.ts`).
 */
export interface FormMetadata {
  readonly key: ValueSource | null;
  readonly fields: readonly (readonly [string, string])[];
  readonly ref: FormRef | null;
}

/** Whether a holder declares a form: a key, a field or a reference. */
export const formMetadataDeclaresForm = (form: FormMetadata): boolean => form.key !== null || form.fields.length > 0 || form.ref !== null;

/**
 * The CIB implementation family a Service Task-like element declares, in CIB's precedence
 * (`BpmnParse#parseServiceTaskLike`, `:2271-2305`): `camunda:type="external"`, then `camunda:class`,
 * `camunda:delegateExpression` and `camunda:expression`.
 */
export enum ImplementationFamily {
  ExternalTask = "externalTask",
  JavaClass = "javaClass",
  DelegateExpression = "delegateExpression",
  Expression = "expression",
}

/** Lean's `ListenerImplementation` tags. */
export enum ListenerImplementationTag { Handler = "handler", Script = "script" }

/**
 * Lean's `ListenerHandler`: a CIB execution or task listener's handler attribute: its `family`, never `externalTask`,
 * which no listener declares; the attribute's exact `text`, the key of the handler that answers for it, as
 * `DeclaredImplementation.text` is a Service Task's; the `delegateRoot` of an expression, as `ServiceWork.delegateRoot`;
 * and the `camunda:field` injections CIB reads beside a class or a delegate expression.
 */
export interface ListenerHandler {
  readonly family: ImplementationFamily;
  readonly text: string;
  readonly delegateRoot: string | null;
  readonly fields: readonly FieldInjection[];
}

/**
 * Lean's `ListenerImplementation`: what a CIB execution or task listener runs, the first its element declares of
 * `camunda:class`, `camunda:expression`, `camunda:delegateExpression` and a `camunda:script` child: CIB reads both kinds by
 * that precedence, the fields beside a class or a delegate expression alone (`BpmnParse#parseExecutionListener`,
 * `BpmnParse.java:4488-4523`; `#parseTaskListener`, `:3066-3093`).
 */
export type ListenerImplementation =
  | { readonly tag: ListenerImplementationTag.Handler; readonly payload: ListenerHandler }
  | { readonly tag: ListenerImplementationTag.Script; readonly payload: ParameterScript };

/** Lean's `ListenerImplementation.scripted`: whether a `camunda:script` is the implementation, which needs a script host (R-67). */
export function listenerImplementationScripted(implementation: ListenerImplementation): boolean {
  switch (implementation.tag) {
    case ListenerImplementationTag.Script: return true;
    case ListenerImplementationTag.Handler: return false;
  }
  return assertNever(implementation);
}

/**
 * Lean's `TaskListener`: a CIB task listener (`camunda:taskListener`), which CIB reads on a User Task alone
 * (`BpmnParse#parseTaskListeners`, called only by `parseTaskDefinition` for a `userTask`, `:2977`, `:1401`), each in
 * document order. `event` is as written: CIB accepts `create`, `assignment`, `complete`, `update`, `delete` and `timeout`
 * and refuses any other or none at deployment (`:3046-3061`). `implementation` is read as an execution listener's
 * (`ListenerImplementation`), `null` where the listener declares none, which CIB refuses at deployment. A `timeout`
 * listener's `id` and Timer CIB reads for that event alone (`parseTimeoutTaskListener`, `:3095-3113`); `timer` is `null`
 * where it declares no `timerEventDefinition` or one without a time, and CIB refuses both, and a missing `id`, at
 * deployment (`:3098-3104`, `:3594-3597`). Both stay `null` for every other event, whose `id` and Timer CIB ignores.
 * Admission refuses every task listener (`admission/work.ts#taskListenerRefusal`).
 */
export interface TaskListener {
  readonly event: string | null;
  readonly id: string | null;
  readonly implementation: ListenerImplementation | null;
  readonly timer: TimerTrigger | null;
}

/**
 * Lean's `TaskTimeout`: a timeout listener's identifier and Timer, the view the kernel opens beside its task (R-N4): read
 * from a `timeout` `TaskListener` that declares both (`userTimeouts`), never carried in the IL, so the listener alone owns
 * its shape. Its body is a listener's, which R-18 owns.
 */
export interface TaskTimeout { readonly id: string; readonly trigger: TimerTrigger; }

/** Lean's `TaskListener.timeout?`: the timeout a task listener declares, where it listens to `timeout` and declares both. */
export function taskListenerTimeout(listener: TaskListener): TaskTimeout | null {
  if (listener.event !== "timeout" || listener.id === null || listener.timer === null) return null;
  return { id: listener.id, trigger: listener.timer };
}

/**
 * One `bpmn:property` of a User Task, by whose presence CIB makes the task a scope, whatever else it says
 * (`BpmnParse.java:4247`; `workScopeInLoop`). `name` is `null` where it declares none. `write` is the `ioParameter`
 * mapping from its `camunda:src` or `srcExpr` to its `dst`, `null` for a Property that declares none of them, which reads
 * and writes nothing.
 */
export interface TaskProperty {
  readonly id: string;
  readonly name: string | null;
  readonly write: Mapping | null;
}

/**
 * The name, assignee, candidates, dates and priority are values CIB creates an expression from
 * (`BpmnParse.java:2829-2831`, `:2946-2990`) and evaluates when the task opens (`TaskDecorator#decorate`): a literal is
 * read as written, an expression only under `Evaluator.Juel` (the Task fields level). Each candidate entry is one entry
 * of CIB's comma list (`BpmnParse#parseCommaSeparatedList`), whose String value CIB splits again (`candidateSplit`).
 */
export interface UserWork {
  readonly name: ValueSource | null;
  readonly assignee: ValueSource | null;
  readonly candidateUsers: readonly ValueSource[];
  readonly candidateGroups: readonly ValueSource[];
  readonly form: FormMetadata;
  readonly dueDate: ValueSource | null;
  readonly followUpDate: ValueSource | null;
  readonly priority: ValueSource | null;
  /**
   * The task's `documentation` as CIB joins it (`BpmnParse#parseDocumentation`: each text trimmed, a blank line between);
   * what it means is the profile's `TaskDescription`.
   */
  readonly description: ValueSource | null;
  /**
   * The task's `camunda:taskListener`s in document order (`TaskListener`); a timeout listener's Timer is read through
   * `userTimeouts`.
   */
  readonly taskListeners: readonly TaskListener[];
  /** The task's `bpmn:property` entries in document order; what they write is read through `userPropertyWrites`. */
  readonly properties: readonly TaskProperty[];
}

/** Lean's `UserWork.timeouts`: the task's timeout listeners that declare an identifier and a Timer, in declaration order. */
export function userTimeouts(task: UserWork): readonly TaskTimeout[] {
  return task.taskListeners.flatMap((listener) => taskListenerTimeout(listener) ?? []);
}

/**
 * Lean's `UserWork.propertyWrites`: what the task's properties write once as the task begins, in document order (R-51;
 * `VariableDeclaration.java:44-75`, `ExecutionEntity.java:394-398`). A Property without a write contributes nothing: no
 * read, no write and no order.
 */
export function userPropertyWrites(task: UserWork): readonly Mapping[] {
  return task.properties.flatMap((property) => property.write ?? []);
}

/**
 * `instantiate` marks a Receive Task that instantiates its Process (BPMN 2.0.2 §10.3.3, Table 10.10). `dataOutputs` are
 * the Data Outputs of its `ioSpecification` and `outputSets` counts its OutputSets; a Receive Task associated with a
 * Message has at most one of each (§10.4.1, "Receive Task Mapping").
 */
export interface ReceiveWork {
  readonly message: MessageTrigger;
  readonly instantiate: boolean;
  readonly dataOutputs: readonly ItemDecl[];
  readonly outputSets: number;
}

/**
 * One `camunda:errorEventDefinition` of an external task (`BpmnParse#parseCamundaErrorEventDefinitions`,
 * `BpmnParse.java:3365-3386`), which CIB evaluates when the task completes or fails and, on `true`, raises as a BPMN
 * Error (`ExternalTaskEntity.java:519-545`): its `errorRef` as written, `null` when absent, for which CIB skips the
 * definition; its `code`, the `errorCode` of the Error with that id, or else the `errorRef` text itself, as CIB resolves
 * it; its `expression`, `null` when absent, which never matches; and its `camunda:`-qualified `errorCodeVariable` and
 * `errorMessageVariable`, which admission refuses (`work.service.externalErrorDefinition.variables`). The worker's
 * report evaluates the others (`feature/work.ts#definedError`, CIB-EXT-0066).
 */
export interface ExternalErrorDefinition {
  readonly errorRef: string | null;
  readonly code: string | null;
  readonly expression: Expression | null;
  readonly codeVariable: string | null;
  readonly messageVariable: string | null;
}

/**
 * A declared CIB implementation: its family and the exact text that names it, the attribute's own or, for an external
 * task, its `camunda:topic` (OD1). For an external task, `topic` is that topic as CIB reads it: CIB makes an expression
 * of every topic (`BpmnParse#parseTopic`, `createParameterValueProvider`, `BpmnParse.java:4870-4876`), so a text with an
 * expression marker anywhere is an `expression` evaluated per execution, which admission refuses
 * (`work.service.topicExpression`) until admitted, and any other one a `literal` equal to `text`, the handler key; and
 * `errorDefinitions` are its `camunda:errorEventDefinition`s, which CIB reads for no other family. Both stay empty for
 * every other family.
 */
export interface DeclaredImplementation {
  readonly family: ImplementationFamily;
  readonly text: string;
  readonly topic: ValueSource | null;
  readonly errorDefinitions: readonly ExternalErrorDefinition[];
}

/**
 * `(protocol, operation)` is the effect descriptor: an overlay's or built-in binding's, or else the family's protocol
 * and the declared text (OD1), which `keyed` marks and admission admits only under `ImplementationKeys.Opaque`. `declared`
 * is the CIB implementation the source names. `delegateRoot` is the root
 * identifier of a `camunda:delegateExpression` or `camunda:expression`, which CIB resolves against process variables
 * before its beans (CIB-LIM-0017); admission compares it with the declared names. `resultVariable` is the name a
 * `camunda:expression`'s value is written to (`camunda:resultVariable`, or `resultVariableName` without it), which the
 * handler's success result writes; `fields` are the `camunda:field` injections. `taskDefinition` marks the work of a
 * Task that carries the project's `bpmnLean:taskDefinition` extension, which CIB ignores (CIB-LIM-0011), so admission
 * can refuse it where a profile selects `ConfiguredTask.Refused`. `properties` are the element's `camunda:properties`,
 * which CIB reads only for an external task; admission refuses them there (`work.service.externalProperties`) and
 * admits them beside every other implementation, where they run nothing.
 */
export interface ServiceWork {
  readonly protocol: string;
  readonly operation: string;
  readonly keyed: boolean;
  readonly declared: DeclaredImplementation | null;
  readonly delegateRoot: string | null;
  readonly resultVariable: string | null;
  readonly fields: readonly FieldInjection[];
  readonly taskDefinition: boolean;
  readonly properties: readonly ExtensionProperty[];
  /** The element's `camunda:connector`, refused (`work.service.connector`). */
  readonly connector: Connector | null;
}

/**
 * A Send Task. CIB parses one that declares a CIB implementation as a Service Task (`BpmnParse#parseSendTask`,
 * `BpmnParse.java:2505-2521`), so it carries that implementation (`declared`) and the `camunda:resultVariable` (or
 * `resultVariableName`) its `camunda:expression`'s value is written to, as `ServiceWork` does; admission refuses the
 * Send Task whole (`work.send`).
 */
export interface SendWork {
  readonly binding: EffectBinding;
  // guard-exception(19): a Send Task is refused whole (`work.send`, admission/work.ts).
  readonly declared: DeclaredImplementation | null;
  /** As `ServiceWork.delegateRoot`. */
  readonly delegateRoot: string | null;
  // guard-exception(19): refused with its Send Task, as `declared` above.
  readonly resultVariable: string | null;
  readonly fields: readonly FieldInjection[];
  // guard-exception(19): a Send Task is refused whole (`work.send`, admission/work.ts).
  readonly recipient: ValueSource | null;
  readonly correlation: readonly CorrelationCriterion[];
  // guard-exception(19): refused with its Send Task, as `recipient` above.
  readonly messageRef: string | null;
  readonly operationRef: string | null;
  /** As `ServiceWork.properties`. */
  readonly properties: readonly ExtensionProperty[];
  /** As `ServiceWork.connector`. */
  readonly connector: Connector | null;
}

export interface ScriptWork {
  /**
   * The `scriptFormat` attribute; `null` when absent, which CIB reads as `juel`, distinct from an empty one, which CIB
   * refuses at deployment. Admission refuses both (`work.script.language`).
   */
  readonly format: string | null;
  /** The inline `script` element's text; `null` when the element is absent, which CIB refuses unless a resource is given. */
  readonly source: string | null;
  readonly resultVariable: string | null;
  /** The external script a `camunda:resource` names instead of an inline `script`; refused (`work.script.resource`). */
  readonly resource: string | null;
}

export enum DecisionResultMapping {
  SingleEntry = "singleEntry",
  SingleResult = "singleResult",
  CollectEntries = "collectEntries",
  ResultList = "resultList",
}

export interface RuleWork {
  readonly decision: ValueSource;
  readonly resultVariable: string | null;
  readonly binding: CallBinding;
  readonly resultMapping: DecisionResultMapping;
  readonly tenant: ValueSource | null;
}

/** Guarded type: `feature/work` owns matching on it. */
export enum WorkTag {
  None = "none",
  Manual = "manual",
  User = "user",
  Receive = "receive",
  Service = "service",
  Send = "send",
  Script = "script",
  Rule = "rule",
  Call = "call",
}

export type Work =
  | { readonly tag: WorkTag.None }
  | { readonly tag: WorkTag.Manual }
  | { readonly tag: WorkTag.User; readonly payload: UserWork }
  | { readonly tag: WorkTag.Receive; readonly payload: ReceiveWork }
  | { readonly tag: WorkTag.Service; readonly payload: ServiceWork }
  | { readonly tag: WorkTag.Send; readonly payload: SendWork }
  | { readonly tag: WorkTag.Script; readonly payload: ScriptWork }
  | { readonly tag: WorkTag.Rule; readonly payload: RuleWork }
  | { readonly tag: WorkTag.Call; readonly payload: CallWork };

/** The Script or Business Rule work a record names, one of the two set, transcribed from Lean's `ScriptWork ⊕ RuleWork`. */
export type WorkReader =
  | { readonly script: ScriptWork; readonly rule: null }
  | { readonly script: null; readonly rule: RuleWork };

/**
 * The Script or Business Rule work a record names: the two work kinds whose run reads the instance's variables beside
 * their element's mappings, a Script Task every visible variable (its effect opens with all of them,
 * `feature/work.ts#scriptSnapshot`) and a Business Rule Task its decision's inputs (`feature/decision.ts#readInput`).
 */
export function workReader(work: Work): WorkReader | null {
  switch (work.tag) {
    case WorkTag.Script: return { script: work.payload, rule: null };
    case WorkTag.Rule: return { script: null, rule: work.payload };
    case WorkTag.None:
    case WorkTag.Manual:
    case WorkTag.User:
    case WorkTag.Receive:
    case WorkTag.Service:
    case WorkTag.Send:
    case WorkTag.Call:
      return null;
  }
  return assertNever(work);
}

/** The Call a work record names, if it is one. */
export function workCall(work: Work): CallWork | null {
  switch (work.tag) {
    case WorkTag.Call: return work.payload;
    case WorkTag.None:
    case WorkTag.Manual:
    case WorkTag.User:
    case WorkTag.Receive:
    case WorkTag.Service:
    case WorkTag.Send:
    case WorkTag.Script:
    case WorkTag.Rule:
      return null;
  }
  return assertNever(work);
}

/** The Service Task a work record names, if it is one. */
export function workService(work: Work): ServiceWork | null {
  switch (work.tag) {
    case WorkTag.Service: return work.payload;
    case WorkTag.None:
    case WorkTag.Manual:
    case WorkTag.User:
    case WorkTag.Receive:
    case WorkTag.Send:
    case WorkTag.Script:
    case WorkTag.Rule:
    case WorkTag.Call:
      return null;
  }
  return assertNever(work);
}

/** Whether the work opens a host effect (a Service Task). */
export const workIsService = (work: Work): boolean => workService(work) !== null;

/** Whether an external task's worker performs the work. */
export const workIsExternalTask = (work: Work): boolean => workService(work)?.declared?.family === ImplementationFamily.ExternalTask;

/** The User Task a work opens, `null` for any other work. */
export function workUser(work: Work): UserWork | null {
  switch (work.tag) {
    case WorkTag.User: return work.payload;
    case WorkTag.None:
    case WorkTag.Manual:
    case WorkTag.Receive:
    case WorkTag.Service:
    case WorkTag.Send:
    case WorkTag.Script:
    case WorkTag.Rule:
    case WorkTag.Call:
      return null;
  }
  return assertNever(work);
}

/** Whether the work opens a User Task. */
export const workIsUser = (work: Work): boolean => workUser(work) !== null;

/**
 * The names a work's own result writes, beside its element's mappings: a User Task's form fields and a Script, Business
 * Rule or Service Task's result variable.
 */
export function workResults(work: Work): readonly string[] {
  switch (work.tag) {
    case WorkTag.User: return work.payload.form.fields.map(([name]) => name);
    case WorkTag.Script: case WorkTag.Rule: case WorkTag.Service:
      return work.payload.resultVariable === null ? [] : [work.payload.resultVariable];
    case WorkTag.None:
    case WorkTag.Manual:
    case WorkTag.Receive:
    case WorkTag.Send:
    case WorkTag.Call:
      return [];
  }
  return assertNever(work);
}

/** The Receive work a record names, if it waits for a Message. */
export function workReceive(work: Work): ReceiveWork | null {
  switch (work.tag) {
    case WorkTag.Receive: return work.payload;
    case WorkTag.None:
    case WorkTag.Manual:
    case WorkTag.User:
    case WorkTag.Service:
    case WorkTag.Send:
    case WorkTag.Script:
    case WorkTag.Rule:
    case WorkTag.Call:
      return null;
  }
  return assertNever(work);
}

/**
 * Lean's `Work.standsAsJob`: whether an asynchronous continuation on the work stands as a job of its own (PLAN:J design D):
 * none that opens a host effect or runs a script, whose `asyncBefore` the effect's own wait stands for (CIB-EXT-0001,
 * CIB-EXT-0038). Read from the work's existing classifications, so it adds no dispatch site (guard 18); a Send Task counts
 * as standing, as admission refuses it (`work.send`) and its arrival is unsupported wherever it begins.
 */
export function workStandsAsJob(work: Work): boolean {
  return !workIsService(work) && (workReader(work)?.script ?? null) === null;
}

/**
 * Whether CIB parses an Activity as a scope for its work alone, a loop's inner Activity included: a DMN Business Rule Task
 * (`BpmnParse.java:2360`), an external task (`:2556`), a Receive Task with a `messageRef` (`:2755`) and a User Task with a
 * timeout listener (`:3105`) or a property (`:4246`).
 */
export function workScopeInLoop(work: Work): boolean {
  const user = workUser(work);
  return (workReader(work)?.rule ?? null) !== null || workIsExternalTask(work) ||
    (workReceive(work)?.message.messageRef ?? null) !== null || (user !== null && (userTimeouts(user).length > 0 || user.properties.length > 0));
}
