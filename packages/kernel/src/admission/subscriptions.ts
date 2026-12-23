/**
 * Admission of catch Events, boundaries and Event Sub-Process starts, transcribed from
 * `Kernel/Admission/Subscriptions.lean`. A refusal carries a stable code. `admission/subscriptions/starts.ts` dispatches a
 * start Event's trigger.
 *
 * Admitted: Timers with a literal `il/timer.ts#classify` admits, Messages with a literal name and no
 * correlation, a correlated Message only on a catch Event, a Signal subscription with a resolvable address, and, on boundaries, the triggers that
 * `feature/propagation.ts` delivers (an interrupting Error, Escalation, Compensation, and Cancel on a Transaction).
 */
import {
  ConditionalRetrigger,
  CycleDialect,
  DeploymentErrors,
  ErrorCatchVariables,
  Evaluator,
  ExpressionTag,
  MalformedTimer,
  MessageCorrelation,
  MessageNames,
  SignalNames,
  TimerScheduleTag,
  TriggerTag,
  UnlistedTrigger,
  ValueSourceTag,
  assertNever,
  triggerCondition,
  triggerUnlisted,
  unreadExpressionRefusal,
  definitionRefEquals,
  triggerMessage,
  triggerTimer,
  valueSourceLiteral,
  variableEventNamed,
  type Boundary,
  type ConditionTrigger,
  type DefinitionRef,
  type ElementId,
  type Expression,
  type ProfileOptions,
  type CorrelationCriterion,
  type ErrorTrigger,
  type EscalationTrigger,
  type MessageTrigger,
  type QName,
  type SignalTrigger,
  type Subscription,
  type TimerSchedule,
  type TimerTrigger,
  type ValueSource,
  itemRefEquals,
  scriptSourceRefusal,
} from "../il/types.js";
import type { JuelNode } from "../il/types/juel.js";
import { ClassifiedTag, TimerCode, TimerKind, classify, resolve, retryCycle } from "../il/timer.js";

/** The static refusal of a Timer lexeme family; `il/timer.ts#dynamicCode` is its run-time twin. */
function timerRefusal(code: TimerCode): string {
  switch (code) {
    case TimerCode.Duration:
      return "timer.duration";
    case TimerCode.Date:
      return "timer.date";
    case TimerCode.Cycle:
      return "timer.cycle";
    case TimerCode.Cron:
      return "timer.cron";
  }
  return assertNever(code);
}

/**
 * How a subscription's site reads an expression, given by the registry from `admission/data.ts` at that site: the Core
 * JUEL table, which the Events level reuses for Timer values, Message names and Conditional predicates (ARCHITECTURE-SPEC
 * JUEL levels), and a plain variable read.
 */
export interface Reading {
  readonly juel: (nodes: readonly JuelNode[]) => string | null;
  readonly name: (name: string) => string | null;
}

/** The reading of a site that reads no expression, Lean's `{}`, for a trigger admission only compares. */
export const unread: Reading = { juel: () => null, name: () => null };

/**
 * An Events-level expression under `Evaluator.Juel`: a JUEL table or a plain variable read; any other form, and every
 * expression under Simple Boolean, is refused as `refusal`.
 */
export function eventsExpression(options: ProfileOptions, reading: Reading, refusal: string, expression: Expression): string | null {
  switch (expression.tag) {
    case ExpressionTag.Juel:
      return options.evaluator === Evaluator.Juel ? reading.juel(expression.nodes) : refusal;
    case ExpressionTag.Variable:
      return options.evaluator === Evaluator.Juel ? reading.name(expression.name) : refusal;
    case ExpressionTag.SimpleBoolean:
    case ExpressionTag.Literal:
    case ExpressionTag.Foreign:
      return refusal;
    case ExpressionTag.Unread:
      return unreadExpressionRefusal(expression.form);
    case ExpressionTag.Script:
      return scriptSourceRefusal(refusal, expression.source);
  }
  return assertNever(expression);
}

/**
 * A Conditional catch, boundary or Event Sub-Process start. Its predicate is read by the profile's evaluator: Simple
 * Boolean, or JUEL at the Events level (CIB-EXT-0030 for a condition without a language). CIB's filters
 * `camunda:variableName` and `camunda:variableEvents` belong to its each-write model (CIB-EXT-0035), so they are refused
 * under `edge`, and an event name CIB does not dispatch is refused under `eachWrite`.
 */
export function conditionRefusal(options: ProfileOptions, reading: Reading, trigger: ConditionTrigger): string | null {
  const filters = ((): string | null => {
    switch (options.conditionalRetrigger) {
      case ConditionalRetrigger.Edge:
        return trigger.variableName !== null || trigger.variableEvents.length > 0 ? "event.condition.filter" : null;
      case ConditionalRetrigger.EachWrite:
        return trigger.variableEvents.every(variableEventNamed)
          ? null
          : "event.condition.variableEvents";
    }
    return assertNever(options.conditionalRetrigger);
  })();
  if (filters !== null) return filters;
  if (trigger.condition.tag === ExpressionTag.SimpleBoolean) {
    return options.evaluator === Evaluator.Juel ? "expression.outsideJuel" : null;
  }
  return eventsExpression(options, reading, "event.condition.foreign", trigger.condition);
}

/**
 * Whether a subscription carries neither of CIB's Condition filters, `camunda:variableName` and `camunda:variableEvents`:
 * what `conditionRefusal` admits under `edge`.
 */
export function unfiltered(subscription: Subscription): boolean {
  const condition = triggerCondition(subscription.trigger);
  return condition === null || (condition.variableName === null && condition.variableEvents.length === 0);
}

/** The code of a Timer kind, whatever its value or dialect. */
export function familyCode(schedule: TimerSchedule): string {
  switch (schedule.tag) {
    case TimerScheduleTag.Duration:
      return "timer.duration";
    case TimerScheduleTag.Date:
      return "timer.date";
    case TimerScheduleTag.Cycle:
      return "timer.cycle";
  }
  return assertNever(schedule);
}

/**
 * A Timer literal as `il/timer.ts#classify` reads it: outside the subset is refused everywhere, malformed unless
 * `admitMalformed` (`ProfileOptions.malformedTimer = rollsBackArming`), where arming it rolls back. A cycle is admitted
 * at every subscription site, one that fires once taking only its first occurrence (I1). A root start (`rootStart`) is
 * armed by its host from `resolve` at deployment, where no input can roll back, so it takes exactly what that offers
 * (PC-TIMER-04, CIB-INT-0029); anything else keeps its lexeme's code, else its kind's.
 */
export function timer(admitMalformed: boolean, rootStart: boolean, trigger: TimerTrigger): string | null {
  const lexeme = (admitMalformed: boolean, kind: TimerKind, code: TimerCode, value: ValueSource): string | null => {
    const text = valueSourceLiteral(value);
    if (text === null) return timerRefusal(code);
    const classified = classify(kind, text);
    switch (classified.tag) {
      case ClassifiedTag.Admitted:
        return null;
      case ClassifiedTag.Outside:
        return timerRefusal(classified.code);
      case ClassifiedTag.Malformed:
        return admitMalformed ? null : timerRefusal(classified.code);
    }
    return assertNever(classified);
  };
  const schedule = trigger.schedule;
  const literal = (admitMalformed: boolean): string | null => {
    switch (schedule.tag) {
      case TimerScheduleTag.Duration:
        return lexeme(admitMalformed, TimerKind.Duration, TimerCode.Duration, schedule.value);
      case TimerScheduleTag.Date:
        return lexeme(admitMalformed, TimerKind.Date, TimerCode.Date, schedule.value);
      case TimerScheduleTag.Cycle:
        switch (schedule.dialect) {
          case CycleDialect.Cron:
            return lexeme(admitMalformed, TimerKind.Cycle, TimerCode.Cron, schedule.value);
          case CycleDialect.Iso8601:
            return lexeme(admitMalformed, TimerKind.Cycle, TimerCode.Cycle, schedule.value);
        }
        return assertNever(schedule.dialect);
    }
    return assertNever(schedule);
  };
  if (!rootStart) return literal(admitMalformed);
  return resolve(schedule).ok ? null : (literal(false) ?? familyCode(schedule));
}

/**
 * A Timer at a subscription site: a value given by an expression is read at the Events level and classified when it is
 * armed (PC-TIMER-03); a literal is classified now (`timer`). A root start's expression is PC-TIMER-04's.
 */
export function timerAt(options: ProfileOptions, reading: Reading, rootStart: boolean, trigger: TimerTrigger): string | null {
  const schedule = trigger.schedule;
  const code = familyCode(schedule);
  const admitMalformed = options.malformedTimer === MalformedTimer.RollsBackArming;
  switch (schedule.value.tag) {
    case ValueSourceTag.Expression:
      return rootStart ? timer(admitMalformed, rootStart, trigger) : eventsExpression(options, reading, code, schedule.value.body);
    case ValueSourceTag.Literal:
      return timer(admitMalformed, rootStart, trigger);
  }
  return assertNever(schedule.value);
}

/**
 * A Message's name (PC-MESSAGE-01). Under `MessageNames.Description` it is a description: absent or blank is admitted
 * and an expression, which BPMN 2.0.2 does not have, is refused. Under `Addresses` CIB subscribes by it: a missing or
 * blank one (Java's `trim`, `EventSubscriptionDeclaration.java:85-87`) is refused (`BpmnParse.java:1271-1274`), and an
 * expression is read at the Events level, except at a root start (`BpmnParse.java:4888-4899`).
 */
function messageName(options: ProfileOptions, reading: Reading, rootStart: boolean, name: ValueSource | null): string | null {
  const addresses = options.messageNames === MessageNames.Addresses;
  if (name === null) return addresses ? "message.unnamed" : null;
  switch (name.tag) {
    case ValueSourceTag.Literal:
      return addresses && [...name.value].every((char) => char <= " ") ? "message.unnamed" : null;
    case ValueSourceTag.Expression:
      if (!addresses) return "message.nameExpression";
      return rootStart ? "start.messageNameExpression" : eventsExpression(options, reading, "message.nameExpression", name.body);
  }
  return assertNever(name);
}

/**
 * A Message subscription is addressed by its Message (`messageRef`, BPMN 2.0.2 §10.5.5); without one only an
 * occurrence-addressed command could reach it, which CIB-INT-0004 selects for a Receive Task alone (PC-MESSAGE-01).
 */
export function message(options: ProfileOptions, reading: Reading, rootStart: boolean, trigger: MessageTrigger): string | null {
  if (trigger.correlation.length > 0) return "message.correlation";
  if (trigger.messageRef === null) return "message.unspecified";
  return messageName(options, reading, rootStart, trigger.name);
}

/**
 * A Signal's address (PC-SIGNAL-01, PC-SIGNAL-02), shared by catches, starts and throws. Every event names its Signal
 * by `signalRef` (`BpmnParse.java:3536-3545`). Under `SignalNames.Identifier` that QName is the address and the name a
 * description, which BPMN 2.0.2 gives no expression (`tSignal.name` is `xsd:string`). Under `Addresses` CIB keys by the
 * name (CIB-INT-0028): a missing or blank one is refused (`BpmnParse.java:487-488`), and an expression is read at the
 * Events level (CIB-EXT-0041), except at a root start, which CIB resolves at deployment against an empty scope
 * (`EventSubscriptionDeclaration.java:137-142`).
 */
/**
 * Lean's `publishedSignalNames`: what a host publishes of a Signal beside its identifier, which `publishedNameCharacters`
 * bounds: under `SignalNames.Identifier` its reference's namespace, part of the qualified address; under `Addresses` its
 * literal name, the address CIB keys by and persists (`ACT_RU_EVENT_SUBSCR.EVENT_NAME_`). A name an expression gives is
 * bounded where it is evaluated.
 */
export function publishedSignalNames(options: ProfileOptions, signalRef: QName | null, name: ValueSource | null): readonly string[] {
  switch (options.signalNames) {
    case SignalNames.Identifier:
      return signalRef?.namespace == null ? [] : [signalRef.namespace];
    case SignalNames.Addresses: {
      const text = name === null ? null : valueSourceLiteral(name);
      return text === null ? [] : [text];
    }
  }
  return assertNever(options.signalNames);
}

export function signalAddress(
  options: ProfileOptions, reading: Reading, rootStart: boolean, signalRef: QName | null, name: ValueSource | null,
): string | null {
  if (signalRef === null) return "signal.unspecified";
  switch (options.signalNames) {
    case SignalNames.Identifier:
      return name !== null && name.tag === ValueSourceTag.Expression ? "signal.nameExpression" : null;
    case SignalNames.Addresses:
      if (name === null) return "signal.unnamed";
      switch (name.tag) {
        case ValueSourceTag.Literal:
          return [...name.value].every((char) => char <= " ") ? "signal.unnamed" : null;
        case ValueSourceTag.Expression:
          return rootStart ? "start.signalNameExpression" : eventsExpression(options, reading, "signal.nameExpression", name.body);
      }
      return assertNever(name);
  }
  return assertNever(options.signalNames);
}

function criterionValue(
  options: ProfileOptions, reading: Reading, subscription: Subscription, trigger: MessageTrigger, criterion: CorrelationCriterion,
): string | null {
  if (subscription.outputs.length > 0) return "message.correlation.output";
  if (trigger.messageRef === null || trigger.interfaceRef === null || trigger.operationRef === null) return "message.correlation.channel";
  const value = criterion.value;
  switch (value.tag) {
    case ExpressionTag.Variable:
      return message(options, reading, false, { ...trigger, correlation: [] });
    case ExpressionTag.Literal:
    case ExpressionTag.SimpleBoolean:
      return "message.correlation.value";
    case ExpressionTag.Juel:
      return "expression.juel.site";
    case ExpressionTag.Foreign:
      return "expression.outsideSimpleBoolean";
    case ExpressionTag.Unread:
      return eventsExpression(options, reading, "message.correlation.value", value);
    case ExpressionTag.Script:
      return scriptSourceRefusal("expression.outsideSimpleBoolean", value.source);
  }
  return assertNever(value);
}

/**
 * A correlated catch, as the [specification](../../../../docs/kernel/semantics/SUBSCRIPTIONS-SEMANTICS-SPEC.md)
 * bounds it: one key of one Correlation Property, bound to a variable, an Operation channel, and no output, since its
 * payload is never written. A delivery's criterion names a key, not its partial keys, so a composite key, whose partial
 * keys BPMN 2.0.2 §8.4.2 matches together, is refused; a binding relates to a property of its key (Table 8.35), so one of
 * another property is refused. Under `MessageCorrelation.ApiCriteria` CIB executes no modeled key (CIB-LIM-0002), so one
 * is refused rather than erased.
 */
function correlatedCatch(options: ProfileOptions, reading: Reading, subscription: Subscription, trigger: MessageTrigger): string | null {
  if (options.messageCorrelation === MessageCorrelation.ApiCriteria && trigger.correlation.length > 0) return "message.correlation.modeled";
  if (trigger.correlation.some((entry) => entry.keyProperties.length > 1)) return "message.correlation.compositeKey";
  if (trigger.correlation.some((entry) => !entry.keyProperties.includes(entry.property))) return "message.correlation.bindingOutsideKey";
  const [criterion, ...others] = trigger.correlation;
  if (criterion === undefined) return message(options, reading, false, trigger);
  if (others.length > 0) return "message.correlation.keys";
  return criterionValue(options, reading, subscription, trigger, criterion);
}

/**
 * An Event naming reusable EventDefinitions (`eventDefinitionRef`, BPMN 2.0.2 §10.5.1), which pinned CIB has no reader
 * for: a catch carrying one fails to parse and any other Event runs as a None Event (CIB-LIM-0008).
 */
export function definitionRefs(refs: readonly string[]): string | null {
  return refs.length === 0 ? null : "event.definitionRef";
}

/**
 * A Multiple or Parallel Multiple Event (BPMN 2.0.2 §10.5.1): pinned CIB keeps one of several definitions by a precedence
 * that depends on the position and never reads `parallelMultiple` (CIB-LIM-0008) (PC-BASIC-04). A Parallel Multiple mark
 * on an Event written without a definition is refused apart: the mark joins definitions there are none of.
 */
export function definitions(subscription: Subscription): string | null {
  const refs = definitionRefs(subscription.definitionRefs);
  if (refs !== null) return refs;
  const undefinedEvent = triggerUnlisted(subscription.trigger) === UnlistedTrigger.Absent;
  if (subscription.parallelMultiple && undefinedEvent) return "event.parallelMultiple.withoutDefinition";
  if (subscription.parallelMultiple) return "event.parallelMultiple";
  return subscription.alternatives.length > 0 ? "event.multipleDefinitions" : null;
}

/** The codes of a definition the BPMN 2.0.2 tables do not list for a catch (`UnlistedTrigger`) at one site. */
export type UnlistedCodes = Readonly<{ absent: string; terminate: string; link: string }>;

/**
 * The refusal of an unlisted definition, under every profile, by where it sits (`codes`); a Timer without a time is
 * refused at every site, as CIB refuses it at parse (`BpmnParse.java:3595-3597`).
 */
export function unlisted(codes: UnlistedCodes, form: UnlistedTrigger): string {
  switch (form) {
    case UnlistedTrigger.Absent:
      return codes.absent;
    case UnlistedTrigger.Terminate:
      return codes.terminate;
    case UnlistedTrigger.Link:
      return codes.link;
    case UnlistedTrigger.TimerWithoutTime:
      return "timer.withoutTime";
  }
  return assertNever(form);
}

/**
 * A catching Event's carried Timer job setting and Data Outputs (AD3). A Timer's `camunda:exclusive`
 * (`BpmnParse.java:3602`) is refused; the Event's own job settings are its envelope's (`admission/work.ts`
 * `eventEnvelope`). A Data Output of a catch with a Message must be equivalent to the Message's ItemDefinition (BPMN 2.0.2
 * §10.4.1, §10.5.1); as a Receive Task's (`work.receive.dataOutputItem`), equivalence is read narrowly as the same
 * ItemDefinition identifier, both absent included, and any other pair is refused (#114).
 */
export function carried(subscription: Subscription): string | null {
  const timer = triggerTimer(subscription.trigger);
  const message = triggerMessage(subscription.trigger);
  if (timer !== null && timer.exclusive !== null) return "job.exclusive";
  if (message !== null && message.messageRef !== null &&
    subscription.dataOutputs.some((output) => !itemRefEquals(output.itemRef, message.itemRef))) return "event.dataOutputItem";
  return null;
}

/**
 * Lean's `retryCycleAdmitted`: whether the kernel reads a `camunda:failedJobRetryTimeCycle` text as CIB does
 * (`retryCycle` in `il/timer.ts`, read at a failed run by `failedRun` in `hooks.ts`): an empty one, which reads the
 * profile's `defaultRetryCycle`, or one inside the subset. Any other is refused (`job.retryCycle`,
 * `profile.defaultRetryCycle`).
 */
export function retryCycleAdmitted(text: string): boolean {
  return text.length === 0 || retryCycle(text) !== null;
}

/** Only a Message subscription writes what its delivery carries; any other trigger's outputs would be dropped. */
export function subscriptionOutputs(subscription: Subscription): string | null {
  return triggerMessage(subscription.trigger) !== null || subscription.outputs.length === 0 ? null : "event.outputs";
}

/** Catch variables are a CIB extension (CIB-EXT-0028) the profile selects; BPMN 2.0.2 defines none. */
export function errorTrigger(variables: ErrorCatchVariables, trigger: ErrorTrigger): string | null {
  switch (variables) {
    case ErrorCatchVariables.EventScope:
      return null;
    case ErrorCatchVariables.Refused:
      if (trigger.codeVariable !== null) return "event.error.codeVariable";
      if (trigger.messageVariable !== null) return "event.error.messageVariable";
      return null;
  }
  return assertNever(variables);
}

/** The code variable is CIB's extension (`camunda:escalationCodeVariable`), admitted with the Error catch variables (CIB-EXT-0028). */
export function escalationTrigger(variables: ErrorCatchVariables, trigger: EscalationTrigger): string | null {
  switch (variables) {
    case ErrorCatchVariables.EventScope:
      return null;
    case ErrorCatchVariables.Refused:
      return trigger.codeVariable !== null ? "event.escalation.codeVariable" : null;
  }
  return assertNever(variables);
}

/**
 * The codes of the raised-event catchers one place declared before the one being admitted: the boundaries of a host, or
 * the Event Sub-Processes of a scope; `null` is an Escalation catch-all.
 */
/** `cancels` lists the host's Cancel boundaries so far. */
type Declared = { readonly errorCodes: Set<string>; readonly escalations: Array<string | null>; readonly cancels: Boundary[] };

/**
 * At most one Escalation handler of one kind in one place may match any code: among the boundaries of a host, or among
 * the Event Sub-Processes of a scope, a second one of the same code, a catch-all (`null`) beside any other, or two
 * catch-alls are refused as `refusal`, and an admitted one joins `earlier`. CIB 2.2.0 refuses each at deployment
 * whatever the interruption modes (`BpmnParse.java:3702-3735`). BPMN 2.0.2 §10.5.6 allows several non-interrupting
 * handlers of one declaration, which would all run; the kernel's search takes one catcher per level, so it refuses them
 * under every profile (PC-ESCALATION-02).
 */
function escalationDeclared(refusal: string, earlier: Array<string | null>, code: string | null): string | null {
  const conflicts = code === null ? earlier.length > 0 : earlier.includes(null) || earlier.includes(code);
  if (conflicts) return refusal;
  earlier.push(code);
  return null;
}

/**
 * At most one interrupting Error catcher of one kind in one place per exact code: among the boundaries of a host, or
 * among the Event Sub-Processes of a scope, a second one of a code in `earlier` is refused as `refusal`, and an admitted
 * code joins `earlier`. BPMN 2.0.2 §10.5.6 allows one interrupting handler per Event Declaration ("only one Event
 * Sub-Process for the same Event Declaration MUST be modeled") and orders no two of one code; CIB keeps them and catches
 * with the first in document order (`BpmnParse.java:3645-3650`, a stable sort by precedence), which is not adopted, so
 * they are refused under every profile (PC-ERROR-01, PC-ERROR-02). A catch-all (`null`) is never refused: catch-alls of
 * one place catch in document order (CIB-INT-0010).
 */
function errorDeclared(refusal: string, earlier: Set<string>, code: string | null): string | null {
  if (code === null) return null;
  if (earlier.has(code)) return refusal;
  earlier.add(code);
  return null;
}

/**
 * An Error Event Sub-Process always interrupts (BPMN 2.0.2 Table 10.86, Table 10.87 `isInterrupting`, §13.5.4)
 * (PC-ERROR-02); every other trigger interrupts or not through the shared interrupting path (`feature/scopes.ts`).
 * `seen` holds the Error and Escalation codes of the Event Sub-Processes the same scope declared before this one
 * (`errorDeclared`, `escalationDeclared`).
 */
function eventSubProcessAfter(seen: Declared, start: Subscription, interrupting: boolean): string | null {
  const refused = definitions(start);
  if (refused !== null) return refused;
  const trigger = start.trigger;
  switch (trigger.tag) {
    case TriggerTag.Message:
    case TriggerTag.Timer:
      return null;
    case TriggerTag.Error:
      return (interrupting ? null : "start.error.nonInterrupting") ??
        errorDeclared("scope.eventSubProcess.errorDuplicateCode", seen.errorCodes, trigger.payload.code);
    case TriggerTag.Escalation:
      return escalationDeclared("scope.eventSubProcess.escalationDuplicate", seen.escalations, trigger.payload.code);
    case TriggerTag.Signal:
    case TriggerTag.Condition:
    case TriggerTag.Compensation:
    case TriggerTag.Cancel:
      return null;
    // BPMN 2.0.2 Table 10.86: an Event Sub-Process "MUST have a single Start Event", triggered; pinned CIB refuses one
    // without a start Event (`BpmnParse.java:966-968`) and a start without a trigger it reads (`:1149`).
    case TriggerTag.Unlisted:
      return unlisted({ absent: "scope.eventSubProcess.withoutTrigger", terminate: "start.terminate", link: "start.link" }, trigger.form);
  }
  return assertNever(trigger);
}

export function eventSubProcess(start: Subscription, interrupting: boolean): string | null {
  return eventSubProcessAfter({ errorCodes: new Set<string>(), escalations: [], cancels: [] }, start, interrupting);
}

/**
 * An Event Sub-Process's start subscription, which its kind carries (`ScopeKind.eventSubProcess`) and the run reads
 * (`feature/scopes.ts` `eventStart`), is the subscription of one of its start Events, `starts`, which admission reads there
 * (`start`, `start.subProcessCombination` refusing a second). The IL carries both copies and `bpmn-source` writes them from
 * one start Event, so a pair that differs, or a triggered Event Sub-Process without a start Event (BPMN 2.0.2 Table 10.86:
 * it "MUST have a single Start Event"), would admit one subscription and run another (`scope.eventSubProcess.startDiffers`).
 * Subscriptions compare structurally (`sameData`), as Lean compares their derived `Repr`, and by whether they catch Cancel
 * (`catchView`), which the structure already tells apart: Lean's law carries `start.cancel`, which refuses the start
 * Event's copy, to the kind's through that comparison, so no refusal of its own names a second element for one Cancel start;
 * and by whether a Condition carries CIB's filters (`unfiltered`) likewise, for `event.condition.filter`.
 */
export function eventSubProcessStartEvent(start: Subscription, starts: readonly Subscription[]): string | null {
  return starts.some((candidate) => catchView(candidate).cancel === catchView(start).cancel &&
    unfiltered(candidate) === unfiltered(start) && sameData(candidate, start))
    ? null : "scope.eventSubProcess.startDiffers";
}

/** The Event Sub-Processes one scope declares, as their starts in document order, taken together. */
export function eventSubProcessDeclarations(starts: readonly (readonly [Subscription, boolean])[]): string | null {
  const seen: Declared = { errorCodes: new Set<string>(), escalations: [], cancels: [] };
  for (const [start, interrupting] of starts) {
    const refused = eventSubProcessAfter(seen, start, interrupting);
    if (refused !== null) return refused;
  }
  return null;
}

/**
 * What admission reads of a subscription's trigger: its refusal, and the Signal it subscribes to, which `signalNames` and
 * `signalDefinitionNames` compare across the program.
 */
export type Admitted = Readonly<{ refusal: string | null; signal: SignalTrigger | null }>;

const refusing = (refusal: string | null): Admitted => ({ refusal, signal: null });

/** The one dispatch on a catch Event's trigger. */
export function caught(options: ProfileOptions, reading: Reading, subscription: Subscription): Admitted {
  const trigger = subscription.trigger;
  switch (trigger.tag) {
    case TriggerTag.Timer:
      return refusing(timerAt(options, reading, false, trigger.payload));
    case TriggerTag.Message:
      return refusing(correlatedCatch(options, reading, subscription, trigger.payload));
    case TriggerTag.Signal:
      return {
        refusal: signalAddress(options, reading, false, trigger.payload.signalRef, trigger.payload.name),
        signal: trigger.payload,
      };
    case TriggerTag.Condition:
      return refusing(conditionRefusal(options, reading, trigger.payload));
    case TriggerTag.Error:
      return refusing("event.catch.error");
    case TriggerTag.Escalation:
      return refusing("event.catch.escalation");
    case TriggerTag.Compensation:
      return refusing("event.catch.compensation");
    case TriggerTag.Cancel:
      return refusing("event.catch.cancel");
    // Pinned CIB refuses a catch whose definitions hold no trigger it reads (`BpmnParse.java:1555`).
    case TriggerTag.Unlisted:
      return refusing(unlisted(
        { absent: "event.catch.withoutDefinition", terminate: "event.catch.terminate", link: "event.catch.link" }, trigger.form));
  }
  return assertNever(trigger);
}

export function catchEvent(options: ProfileOptions, reading: Reading, subscription: Subscription): string | null {
  return definitions(subscription) ?? subscriptionOutputs(subscription) ?? caught(options, reading, subscription).refusal;
}

/**
 * What a boundary's admission reads of its host: whether it is a Transaction, and whether an Escalation boundary may
 * hang on it. Pinned CIB admits an Escalation boundary only on a Sub-Process (a Transaction counts as one,
 * `BpmnParse.java:3879`, `:3908`), a Call Activity or a User Task and refuses the deployment otherwise
 * (`BpmnParse.java:3335-3342`). BPMN 2.0.2 §10.5.4 attaches an Escalation boundary to any Activity, where on a host
 * nothing inside can raise one it never fires, so only a profile selecting CIB's deployment errors refuses another host
 * (`boundary.escalation.host`, `DeploymentErrors.cibDeployment`, CIB-LIM-0080; PC-ESCALATION-02).
 */
export interface Host {
  readonly transaction: boolean;
  readonly escalation: boolean;
}

/**
 * `host` says what the boundary hangs on (`Host`). An Error boundary always interrupts (BPMN 2.0.2
 * Table 10.90) (PC-ERROR-01); a Cancel boundary always interrupts and hangs only on a Transaction (Table 10.90, §10.3.5;
 * `BpmnParse#parseBoundaryCancelEventDefinition`) (PC-TX-02), at most one per Transaction (CIB refuses a second,
 * `BpmnParse.java:1776-1779`). `seen` holds the host's earlier Error boundary codes
 * (`errorDeclared`) and Escalation boundary codes, `null` for a catch-all (`escalationDeclared`).
 */
function boundary(options: ProfileOptions, reading: Reading, host: Host, seen: Declared, attached: Boundary): string | null {
  const variables = options.errorCatchVariables;
  const refused = definitions(attached.subscription) ?? subscriptionOutputs(attached.subscription);
  if (refused !== null) return refused;
  const trigger = attached.subscription.trigger;
  switch (trigger.tag) {
    case TriggerTag.Timer:
      return timerAt(options, reading, false, trigger.payload);
    case TriggerTag.Message:
      return message(options, reading, false, trigger.payload);
    case TriggerTag.Signal:
      return signalAddress(options, reading, false, trigger.payload.signalRef, trigger.payload.name);
    case TriggerTag.Condition:
      return conditionRefusal(options, reading, trigger.payload);
    case TriggerTag.Error: {
      const declared = (attached.interrupting ? null : "boundary.error.nonInterrupting") ?? errorTrigger(variables, trigger.payload);
      if (declared !== null) return declared;
      return errorDeclared("boundary.error.duplicateCode", seen.errorCodes, trigger.payload.code);
    }
    case TriggerTag.Escalation: {
      const hosted = host.escalation || options.deploymentErrors !== DeploymentErrors.CibDeployment;
      return (hosted ? null : "boundary.escalation.host") ?? escalationTrigger(variables, trigger.payload) ??
        escalationDeclared("boundary.escalation.duplicate", seen.escalations, trigger.payload.code);
    }
    case TriggerTag.Compensation:
      return null;
    case TriggerTag.Cancel:
      if (!host.transaction) return "boundary.cancel.host";
      if (!attached.interrupting) return "boundary.cancel.nonInterrupting";
      if (seen.cancels.length > 0) return "boundary.cancel.duplicate";
      seen.cancels.push(attached);
      return null;
    // Pinned CIB refuses a boundary whose definitions hold no trigger it reads (`BpmnParse.java:3347`).
    case TriggerTag.Unlisted:
      return unlisted({ absent: "boundary.withoutDefinition", terminate: "boundary.terminate", link: "boundary.link" }, trigger.form);
  }
  return assertNever(trigger);
}

/**
 * A Message boundary of `list` whose mapped payload output writes a name its host maps an input to (`locals`): CIB sets
 * the payload on the host's execution (`EventHandlerImpl.java:56-58`), where the name is that input-mapped local, while
 * the kernel writes it outward from the boundary's scope occurrence (CIB-LIM-0192); `feature/subscriptions/delivery.ts#hostLocalFree`
 * refuses the delivered variables admission cannot see.
 */
export function payloadHostLocal(locals: readonly string[], list: readonly Boundary[]): string | null {
  return list.some((attached) => attached.subscription.outputs.some((output) => locals.includes(output.target))) ? "boundary.payloadHostLocal" : null;
}

/**
 * What a catcher's trigger is read for outside its admission: whether it catches a raised Error, Escalation or Cancel,
 * whether that is Cancel, whether it starts a Compensation Event Sub-Process, and the code an Error catch takes,
 * `{ code: null }` for every code. What a catch writes is `il/footprint.ts` `catchWrites`'s.
 */
export type CatchView = Readonly<{ raised: boolean; cancel: boolean; compensation: boolean; errorCode: Readonly<{ code: string | null }> | null }>;

const noCatch: CatchView = { raised: false, cancel: false, compensation: false, errorCode: null };

export function catchView(subscription: Subscription): CatchView {
  const trigger = subscription.trigger;
  switch (trigger.tag) {
    case TriggerTag.Error:
      return { ...noCatch, raised: true, errorCode: { code: trigger.payload.code } };
    case TriggerTag.Escalation:
      return { ...noCatch, raised: true };
    case TriggerTag.Cancel:
      return { ...noCatch, raised: true, cancel: true };
    case TriggerTag.Compensation:
      return { ...noCatch, compensation: true };
    case TriggerTag.Timer:
    case TriggerTag.Message:
    case TriggerTag.Signal:
    case TriggerTag.Condition:
    case TriggerTag.Unlisted:
      return noCatch;
  }
  return assertNever(trigger);
}

/** Whether a subscription surely takes an Error of `code` (`null`: of any code, which only a catch-all takes). */
export function catchesError(subscription: Subscription, code: string | null): boolean {
  const caught = catchView(subscription).errorCode;
  return caught !== null && (caught.code === null || caught.code === code);
}

/** Whether a boundary catches Cancel. */
export const cancels = (attached: Boundary): boolean => catchView(attached.subscription).cancel;

/** Whether a subscription catches Compensation: the start of a Compensation Event Sub-Process. */
export const compensates = (subscription: Subscription): boolean => catchView(subscription).compensation;

/**
 * Whether an Event Sub-Process whose start is `start` and declares `isInterrupting` as `declared` interrupts its parent, as
 * `feature/subscriptions.ts#startInterrupts` reads it at run time: as declared, except a Compensation start, to which
 * BPMN 2.0.2 Table 10.87 does not apply the attribute.
 */
export const startInterrupts = (start: Subscription, declared: boolean): boolean => declared && !compensates(start);

export function boundaries(options: ProfileOptions, reading: Reading, host: Host, list: readonly Boundary[]): string | null {
  const seen: Declared = { errorCodes: new Set<string>(), escalations: [], cancels: [] };
  for (const attached of list) {
    const refused = boundary(options, reading, host, seen, attached);
    if (refused !== null) return refused;
  }
  return null;
}

export enum EventScopeTag {
  Process = "process",
  Element = "element",
  Body = "body",
}

/**
 * The event scope CIB declares a Message or Signal subscription in (`BpmnParse#addEventSubscriptionDeclaration`,
 * `BpmnParse.java:1271-1295`): a process level (the root for `null`, else the called process of that definition), an
 * element, or the Multi-Instance body of a looping host.
 */
export type EventScope =
  | { readonly tag: EventScopeTag.Process; readonly definition: DefinitionRef | null }
  | { readonly tag: EventScopeTag.Element; readonly id: ElementId }
  | { readonly tag: EventScopeTag.Body; readonly host: ElementId };

/** Lean's derived `DecidableEq EventScope`. */
function eventScopeEquals(left: EventScope, right: EventScope): boolean {
  switch (left.tag) {
    case EventScopeTag.Process:
      return right.tag === EventScopeTag.Process && (left.definition === null || right.definition === null
        ? left.definition === right.definition
        : definitionRefEquals(left.definition, right.definition));
    case EventScopeTag.Element:
      return right.tag === EventScopeTag.Element && left.id === right.id;
    case EventScopeTag.Body:
      return right.tag === EventScopeTag.Body && left.host === right.host;
  }
  return assertNever(left);
}

/**
 * A Message or Signal subscription as CIB declares it: its event scope, its `isStartEvent` mark, which only a root start
 * sets (`BpmnParse.java:1029`, `:3518`), and its trigger.
 */
export interface Site<T> {
  readonly scope: EventScope;
  readonly start: boolean;
  readonly trigger: T;
}

/**
 * Under `MessageNames.Addresses` two Message subscriptions of one event scope and one start mark may not share a name
 * (`message.duplicateName`, CIB-LIM-0022): CIB refuses the second at deployment when its unresolved name text equals the
 * first's (`hasMultipleEventDefinitionsWithSameName`, `BpmnParse.java:1277-1282`, `:1317-1327`). `sites` are every Message
 * subscription of the program. Names compare by `sameName`: a literal by its text, an expression by the parsed form the
 * IL keeps instead of its text, so two texts that differ only in layout are refused where CIB deploys them. A literal
 * never collides with an expression: the reader reads every text holding `${` or `#{` as an expression.
 */
export function messageNames(options: ProfileOptions, sites: readonly Site<MessageTrigger>[]): string | null {
  if (options.messageNames !== MessageNames.Addresses) return null;
  const clash = sites.some((site, index) => sites.slice(0, index).some((earlier) =>
    eventScopeEquals(earlier.scope, site.scope) && earlier.start === site.start && sameName(earlier.trigger.name, site.trigger.name)));
  return clash ? "message.duplicateName" : null;
}

/**
 * Structural equality of two IL values, Lean's derived-`Repr` comparison: list order counts, a `bigint` compares by
 * value, and an object compares by its members whatever their insertion order, an absent member equal to an `undefined`
 * one.
 */
export function sameData(left: unknown, right: unknown): boolean {
  if (Array.isArray(left) || Array.isArray(right)) {
    return Array.isArray(left) && Array.isArray(right) && left.length === right.length &&
      left.every((item, index) => sameData(item, right[index]));
  }
  if (typeof left === "object" && left !== null && typeof right === "object" && right !== null) {
    const leftMembers = left as Readonly<Record<string, unknown>>;
    const rightMembers = right as Readonly<Record<string, unknown>>;
    return [...new Set([...Object.keys(leftMembers), ...Object.keys(rightMembers)])]
      .every((key) => sameData(leftMembers[key], rightMembers[key]));
  }
  return left === right;
}

/**
 * Two Message or Signal names compare as CIB compares their texts: a literal by its text, an expression by its parsed
 * form, which the IL keeps instead of the text. `sameData` makes that exact structural equality without a dispatch over
 * the guarded JUEL types (as `startConditions`), and it equates only texts that differ in layout, which CIB keeps apart.
 * The reader reads every text holding `${` or `#{` as an expression, so a literal never equals an expression. An absent
 * name equals nothing.
 */
function sameName(left: ValueSource | null, right: ValueSource | null): boolean {
  return left !== null && sameData(left, right);
}

function sameSignalName(left: SignalTrigger, right: SignalTrigger): boolean {
  return sameName(left.name, right.name);
}

/** Whether some element of `items` and an earlier one are `related`. */
function anyPair<T>(items: readonly T[], related: (earlier: T, item: T) => boolean): boolean {
  return items.some((item, index) => items.slice(0, index).some((earlier) => related(earlier, item)));
}

/**
 * Under `SignalNames.Addresses` two Signals the program references may not share a name
 * (`signal.duplicateDefinitionName`, CIB-LIM-0026): CIB refuses a document declaring two (`BpmnParse.java:479-482`).
 * `signals` are every Signal the program's subscriptions and throws reference; a Signal no event references never
 * reaches the IL.
 */
export function signalDefinitionNames(options: ProfileOptions, signals: readonly SignalTrigger[]): string | null {
  if (options.signalNames !== SignalNames.Addresses) return null;
  return anyPair(signals, (earlier, signal) => !sameData(earlier.signalRef, signal.signalRef) && sameSignalName(earlier, signal))
    ? "signal.duplicateDefinitionName"
    : null;
}

/**
 * Under `SignalNames.Addresses` two Signal subscriptions of one event scope and one start mark may not share a name
 * (`signal.duplicateName`, CIB-LIM-0026): CIB refuses the second at deployment when its unresolved name text equals the
 * first's (`hasMultipleSignalEventDefinitionsWithSameName`, `BpmnParse.java:1284-1288`, `:1301-1303`, `:1317-1328`), so
 * two root Signal starts of one process on one Signal are refused, which BPMN 2.0.2 admits (§13.2). `sites` are every
 * Signal subscription of the program, compared by `sameSignalName`.
 */
export function signalNames(options: ProfileOptions, sites: readonly Site<SignalTrigger>[]): string | null {
  if (options.signalNames !== SignalNames.Addresses) return null;
  return anyPair(sites, (earlier, site) =>
    earlier.start === site.start && eventScopeEquals(earlier.scope, site.scope) && sameSignalName(earlier.trigger, site.trigger))
    ? "signal.duplicateName"
    : null;
}
