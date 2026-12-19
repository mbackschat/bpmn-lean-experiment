import { asElement, asElementArray } from "../moddle-graph.js";
import type { ElementRecord } from "../moddle-graph.js";
import { eventEnvelope, fixed, headerOf } from "./build.js";
import { formMetadata } from "./form.js";
import { declaredImplementation, delegateRoot, effectBinding, extensionProperties, fieldInjections, keyed, operationOf } from "./binding.js";
import {
  connectorOf, eventCondition, eventInputs, eventOutputs, inputOutputParameters, itemDecl, itemReference, javaTrim, valueCopy, valueSource,
  variableCopies,
} from "./data.js";
import {
  FlowElementKind, ReadRefusal, ReadRefusalCode, extensionLocalName, list, optionalId, reference, requireId, targetNamespaceOf, text,
} from "./model.js";
import type { Built, ModelNode, ReadContext } from "./model.js";
import { assertNever, ctor, foreign, subscription, variable } from "./wire.js";
import type { KernelJson } from "./wire.js";

const correlationPathLanguage = "urn:bpmn-lean:correlation-scalar-path:v1";

enum EventDefinitionKind {
  Message = "bpmn:MessageEventDefinition",
  Timer = "bpmn:TimerEventDefinition",
  Signal = "bpmn:SignalEventDefinition",
  Conditional = "bpmn:ConditionalEventDefinition",
  Error = "bpmn:ErrorEventDefinition",
  Escalation = "bpmn:EscalationEventDefinition",
  Compensate = "bpmn:CompensateEventDefinition",
  Cancel = "bpmn:CancelEventDefinition",
  Terminate = "bpmn:TerminateEventDefinition",
  Link = "bpmn:LinkEventDefinition",
}

const eventDefinitionKinds: ReadonlySet<string> = new Set(Object.values(EventDefinitionKind));

/** A root-level EventDefinition acts only through an Event's `eventDefinitionRef`, which the reader refuses. */
export const isEventDefinition = (element: ElementRecord): boolean => eventDefinitionKinds.has(String(element.$type));

function kindOf(definition: ElementRecord): EventDefinitionKind {
  const type = String(definition.$type);
  if (!eventDefinitionKinds.has(type)) {
    throw new ReadRefusal(ReadRefusalCode.UnknownElement, optionalId(definition), `event definition ${type}`);
  }
  return type as EventDefinitionKind;
}

/**
 * An Event's definitions: its own, then the reusable ones its `eventDefinitionRef` names (BPMN 2.0.2 §10.5.1), each
 * read as an own one would be; admission refuses an Event that names any (`event.definitionRef`, CIB-LIM-0008).
 */
const definitionsOf = (element: ElementRecord): ReadonlyArray<ElementRecord> =>
  [...list(element, "eventDefinitions"), ...list(element, "eventDefinitionRef")];

/** The identifiers of the reusable definitions an Event's `eventDefinitionRef` names. */
const definitionRefs = (element: ElementRecord): string[] => list(element, "eventDefinitionRef").map(requireId);

/** The first event definition of an Event, `null` for a None Event. */
export function firstDefinition(element: ElementRecord): ElementRecord | null {
  return definitionsOf(element)[0] ?? null;
}

/**
 * A Multiple Event's definitions after the first, in document order (BPMN 2.0.2 §10.5.1), each read as it would be
 * alone; admission refuses them (`event.multipleDefinitions`). A Link among them reads as an unlisted definition, since
 * §10.5.1 lists no Multiple Link.
 */
const laterDefinitions = (event: ElementRecord): ReadonlyArray<ElementRecord> => definitionsOf(event).slice(1);

/**
 * A definition the BPMN 2.0.2 tables do not list for its position, carried as the IL's `UnlistedTrigger` or
 * `UnlistedThrow` for admission to refuse; `absent` is a catching Event written without one.
 */
const unlistedDefinition = (form: "absent" | "terminate" | "link" | "timerWithoutTime" | "timer" | "condition"): KernelJson =>
  ctor("unlisted", { form });

/**
 * The subscription of a catching Event whose first definition is `first`, `null` when it has none, with its Multiple and
 * Parallel Multiple marks.
 */
function catchSubscription(ctx: ReadContext, event: ElementRecord, first: ElementRecord | null): KernelJson {
  const trigger = first === null ? unlistedDefinition("absent") : readTrigger(ctx, event, first);
  return {
    ...(subscription(trigger, eventOutputs(ctx, event),
      laterDefinitions(event).map((definition) => readTrigger(ctx, event, definition)), event.parallelMultiple === true,
      definitionRefs(event)) as Record<string, KernelJson>),
    dataOutputs: list(event, "dataOutputs").map(itemDecl),
  };
}

export const isCompensationDefinition = (definition: ElementRecord | null): boolean =>
  definition?.$type === EventDefinitionKind.Compensate;

function enclosingProcess(element: ElementRecord): ElementRecord | null {
  let current: ElementRecord | undefined = element;
  while (current !== undefined && current.$type !== "bpmn:Process") current = asElement(current.$parent);
  return current ?? null;
}

/**
 * The keys of every container that groups a Message Flow into this element: its Collaboration, and each Conversation
 * Node that references the flow together with the Sub-Conversations around it (BPMN 2.0.2 §8.4.2, "the keys of
 * containers or groupings of the Message Flow").
 */
function messageFlowKeys(ctx: ReadContext, ownerId: string): ReadonlyArray<ElementRecord> {
  return list(ctx.definitions, "rootElements")
    .filter((root) => root.$type === "bpmn:Collaboration")
    .flatMap((collaboration) => {
      const flows = list(collaboration, "messageFlows").filter((flow) => optionalId(asElement(flow.targetRef) ?? {}) === ownerId);
      if (flows.length === 0) return [];
      const grouped = (node: ElementRecord, around: ReadonlyArray<ElementRecord>): ReadonlyArray<ElementRecord> => {
        const keys = [...around, ...list(node, "correlationKeys")];
        const own = list(node, "messageFlowRef").some((flow) => flows.includes(flow)) ? keys : [];
        return [...own, ...list(node, "conversationNodes").flatMap((inner) => grouped(inner, keys))];
      };
      return [...list(collaboration, "correlationKeys"), ...list(collaboration, "conversations").flatMap((node) => grouped(node, []))];
    });
}

function bindingValue(binding: ElementRecord): KernelJson {
  const path = asElement(binding.dataPath) ?? {};
  const body = text(path, "body") ?? "";
  const language = text(path, "language") ?? "";
  return language === correlationPathLanguage && body.startsWith("property:")
    ? variable(body.slice("property:".length))
    : foreign(language, body);
}

/** A Correlation Property a key or binding names (`correlationPropertyRef`, BPMN 2.0.2 Tables 8.31 and 8.35). */
function correlationProperty(owner: ElementRecord, property: ElementRecord): string {
  if (property.$type !== "bpmn:CorrelationProperty") {
    throw new ReadRefusal(ReadRefusalCode.SourceReference, optionalId(owner),
      `correlationPropertyRef resolves to ${String(property.$type)}, expected bpmn:CorrelationProperty`);
  }
  return requireId(property);
}

/**
 * The criteria of the key whose Message flow reaches this element, each with the Correlation Properties its key names
 * and the one its binding binds (BPMN 2.0.2 §8.4.2), which admission compares. An element that writes the Property a
 * binding reads initializes the key from the Message itself (§8.4.2) and carries no criterion for that binding.
 */
function correlationCriteria(ctx: ReadContext, owner: ElementRecord, ownerId: string): KernelJson[] {
  const keys = messageFlowKeys(ctx, ownerId);
  if (keys.length === 0) return [];
  const written = new Set(list(owner, "dataOutputAssociations").map((association) => optionalId(asElement(association.targetRef) ?? {})));
  const subscriptions = list(enclosingProcess(owner) ?? {}, "correlationSubscriptions");
  return subscriptions.flatMap((candidate) => {
    const key = asElement(candidate.correlationKeyRef);
    if (key === undefined || !keys.includes(key)) return [];
    const keyProperties = list(key, "correlationPropertyRef").map((property) => correlationProperty(key, property));
    return list(candidate, "correlationPropertyBinding").flatMap((binding) => {
      const value = bindingValue(binding);
      const name = asElement(asElement(value)?.variable)?.name;
      // `tCorrelationPropertyBinding` requires the reference (`Semantic.xsd`), which the source schema checks.
      const bound = reference(binding, "correlationPropertyRef", "bpmn:CorrelationProperty");
      if (bound === null) throw new TypeError("a schema-valid Correlation Property Binding names its property");
      return typeof name === "string" && written.has(name) ? []
        : [{ key: requireId(key), keyProperties, property: requireId(bound), value }];
    });
  });
}


/**
 * The `MessageTrigger` of a Message Event Definition or Receive Task: the Message's identifier, which addresses it, its
 * `name`, a literal or, with an expression marker, a JUEL value as CIB reads it (`BpmnParse.java:454-465`), and its
 * `itemRef` ItemDefinition.
 */
export function messageTrigger(ctx: ReadContext, owner: ElementRecord, event: ElementRecord): KernelJson {
  const message = reference(owner, "messageRef", "bpmn:Message");
  const operation = operationOf(ctx, owner, message);
  return {
    messageRef: message === null ? null : requireId(message),
    name: message === null || typeof message.name !== "string" ? null : valueSource(message.name),
    correlation: correlationCriteria(ctx, event, requireId(event)),
    interfaceRef: operation === null ? null : optionalId(asElement(operation.$parent) ?? {}),
    operationRef: operation === null ? null : requireId(operation),
    itemRef: message === null ? null : itemReference(message, "itemRef"),
  };
}

/** A cycle's `TimerSchedule`; CIB `CycleBusinessCalendar`: a cycle not starting with `R` is a cron expression. */
const cycleSchedule = (body: string): KernelJson =>
  ctor("cycle", { value: valueSource(body), dialect: body.startsWith("R") || /[#$]\{/u.test(body) ? "iso8601" : "cron" });

function timerSchedule(definition: ElementRecord): KernelJson | null {
  const duration = asElement(definition.timeDuration);
  if (duration !== undefined) return ctor("duration", { value: valueSource(text(duration, "body") ?? "") });
  const date = asElement(definition.timeDate);
  if (date !== undefined) return ctor("date", { value: valueSource(text(date, "body") ?? "") });
  const cycle = asElement(definition.timeCycle);
  if (cycle !== undefined) return cycleSchedule(text(cycle, "body") ?? "");
  return null;
}

/**
 * The one child of a generic element named `localName` in any namespace, as CIB's `Element#element` finds it
 * (`util/xml/Element.java:98-113`), `undefined` for none; CIB refuses deploying a second, which the reader refuses as a
 * repeated singleton (`source.containmentCardinality`).
 */
function genericChild(owner: string | null, element: ElementRecord, localName: string): ElementRecord | undefined {
  const found = (asElementArray(element.$children) ?? []).filter((child) => extensionLocalName(child) === localName);
  if (found.length > 1) {
    throw new ReadRefusal(ReadRefusalCode.SourceContainmentCardinality, owner, `${String(element.$type)}.${localName}: ${found.length} in source`);
  }
  return found[0];
}

/**
 * The Timer of a `timeout` task listener, a `timerEventDefinition` inside the extension element, which the parser keeps
 * generic, read as CIB's `parseTimer` reads it (`BpmnParse.java:3580-3613`): its date, else its cycle, else its duration,
 * each text trimmed (`parseExpression`, `:3615-3622`), and its `camunda:exclusive` as a Timer Event Definition's. `null`
 * where the listener has no definition or one without a time, which CIB refuses deploying (`:3101-3104`, `:3594-3597`).
 */
export function genericTimerTrigger(ctx: ReadContext, owner: string | null, listener: ElementRecord): KernelJson | null {
  const definition = genericChild(owner, listener, "timerEventDefinition");
  if (definition === undefined) return null;
  const body = (localName: string): string | null => {
    const child = genericChild(owner, definition, localName);
    return child === undefined ? null : javaTrim(typeof child.$body === "string" ? child.$body : "");
  };
  const date = body("timeDate");
  const cycle = date === null ? body("timeCycle") : null;
  const duration = date === null && cycle === null ? body("timeDuration") : null;
  const schedule = date !== null ? ctor("date", { value: valueSource(date) })
    : cycle !== null ? cycleSchedule(cycle)
    : duration !== null ? ctor("duration", { value: valueSource(duration) })
    : null;
  if (schedule === null) return null;
  const exclusive = ctx.genericAttribute(definition, "exclusive");
  return { schedule, exclusive: exclusive === null ? null : exclusive === "true" };
}

/** A Timer definition's `camunda:exclusive`, read as `BpmnParse.java:3602` reads it: exactly `true` is true. */
function timerExclusive(ctx: ReadContext, definition: ElementRecord): boolean | null {
  const exclusive = ctx.attribute(definition, "exclusive");
  return exclusive === null ? null : exclusive === "true";
}

/**
 * The code of the Error or Escalation `declaration` an Event names, as the IL carries it, `null` for none. Whether an
 * empty code is a code or none BPMN 2.0.2 leaves open: Tables 8.41 and 8.42 and the CMOF declare the code a mandatory
 * `string`, `Semantic.xsd` an optional attribute, and the text gives a meaning only to "no errorCode" and to a code an
 * Error "matches". A profile selecting `EmptyCodeReading` reads it as pinned CIB parses it, an Error's as the code `""`
 * (`BpmnParse.java:510-513`) and an Escalation's as none (`:547-549`); any other refuses it as unreadable source.
 */
export function declaredCode(ctx: ReadContext, declaration: ElementRecord): string | null {
  const attribute = declaration.$type === "bpmn:Error" ? "errorCode" : "escalationCode";
  const code = text(declaration, attribute);
  if (code !== "") return code;
  if (!ctx.readsEmptyCodes) {
    throw new ReadRefusal(ReadRefusalCode.SourceEmptyCode, optionalId(declaration), `${String(declaration.$type)}.${attribute}`);
  }
  return declaration.$type === "bpmn:Escalation" ? null : code;
}

function readTrigger(ctx: ReadContext, event: ElementRecord, definition: ElementRecord): KernelJson {
  const kind = kindOf(definition);
  switch (kind) {
    case EventDefinitionKind.Message:
      return ctor("message", { payload: messageTrigger(ctx, definition, event) });
    case EventDefinitionKind.Timer: {
      const schedule = timerSchedule(definition);
      return schedule === null
        ? unlistedDefinition("timerWithoutTime")
        : ctor("timer", { payload: { schedule, exclusive: timerExclusive(ctx, definition) } });
    }
    case EventDefinitionKind.Signal:
      return ctor("signal", { payload: signalAddress(ctx, definition) });
    case EventDefinitionKind.Conditional:
      return ctor("condition", { payload: conditionPayload(ctx, definition) });
    case EventDefinitionKind.Error: {
      const error = reference(definition, "errorRef", "bpmn:Error");
      return ctor("error", { payload: {
        code: error === null ? null : declaredCode(ctx, error),
        codeVariable: ctx.attribute(definition, "errorCodeVariable"),
        messageVariable: ctx.attribute(definition, "errorMessageVariable"),
      } });
    }
    case EventDefinitionKind.Escalation: {
      const escalation = reference(definition, "escalationRef", "bpmn:Escalation");
      return ctor("escalation", { payload: {
        code: escalation === null ? null : declaredCode(ctx, escalation),
        codeVariable: ctx.attribute(definition, "escalationCodeVariable"),
      } });
    }
    case EventDefinitionKind.Compensate:
      return "compensation";
    case EventDefinitionKind.Cancel:
      return "cancel";
    case EventDefinitionKind.Terminate:
      return unlistedDefinition("terminate");
    case EventDefinitionKind.Link:
      return unlistedDefinition("link");
  }
  return assertNever(kind);
}

/**
 * A Signal definition's `signalRef`, the QName of a Signal these Definitions declare (Table 10.100), and that Signal's
 * descriptive `name`, a value source CIB may evaluate (PC-SIGNAL-01).
 */
function signalAddress(ctx: ReadContext, definition: ElementRecord): Record<string, KernelJson> {
  const signal = reference(definition, "signalRef", "bpmn:Signal");
  // Without a `signalRef` the definition names no Signal; admission refuses it (`signal.unspecified`).
  if (signal === null) return { signalRef: null, name: null };
  const name = text(signal, "name");
  return {
    signalRef: { namespace: targetNamespaceOf(ctx.definitions), localName: requireId(signal) },
    name: name === null ? null : valueSource(name),
  };
}

function conditionPayload(ctx: ReadContext, definition: ElementRecord): KernelJson {
  const expression = asElement(definition.condition);
  // `source.schema` admits no Conditional definition without the condition `tConditionalEventDefinition` requires.
  if (expression === undefined) throw new TypeError("a schema-valid Conditional definition carries a condition");
  const events = ctx.attribute(definition, "variableEvents");
  return {
    condition: eventCondition(ctx, expression),
    variableName: ctx.attribute(definition, "variableName"),
    variableEvents: events === null ? [] : events.split(",").map((entry) => entry.trim()),
  };
}

/**
 * CIB executes a Message throw with a declared implementation as a Service Task (`BpmnParse.java:1643-1653`,
 * `3174-3184`); without one it is an unbound pass-through. Beside a `camunda:delegateExpression` binding the throw
 * carries what else CIB would run, another implementation and a result variable, for admission to refuse; its listeners
 * are its Event's;
 * its Event's parameters and asynchronous continuations are the Event's envelope's. It carries the Message and Operation
 * it names, which CIB never reads.
 */
function messageThrow(ctx: ReadContext, event: ElementRecord, definition: ElementRecord): KernelJson {
  const declared = declaredImplementation(ctx, definition);
  const binding = declared === null ? null : effectBinding(ctx, definition);
  const key = declared === null ? null : delegateRoot(ctx, definition);
  const message = reference(definition, "messageRef", "bpmn:Message");
  const operation = operationOf(ctx, definition, message);
  return {
    binding,
    messageRef: message === null ? null : requireId(message),
    operationRef: operation === null ? null : requireId(operation),
    keyed: declared !== null && keyed(ctx, definition),
    delegateRoot: key,
    fields: fieldInjections(ctx, definition),
    payload: eventInputs(ctx, event),
    implementation: declared === null || declared.name === "delegateExpression" ? null : declared.name,
    resultVariable: ctx.attribute(definition, "resultVariable"),
    properties: extensionProperties(ctx, event),
    connector: connectorOf(ctx, definition),
  };
}

/**
 * A Signal throw's payload and propagation: its Data Associations, then the `camunda:in` copies of its definition
 * (`BpmnParse#parseSignalEventDefinition`); `camunda:async` is the asynchronous throw.
 */
function signalThrow(ctx: ReadContext, event: ElementRecord, definition: ElementRecord): KernelJson {
  const copies = variableCopies(definition, ctx.extensions(definition, "in"));
  const inputs = eventInputs(ctx, event);
  return {
    ...signalAddress(ctx, definition),
    payload: [...inputs.map(valueCopy), ...copies.copies],
    businessKey: copies.businessKeys.at(-1) ?? null,
    asynchronous: ctx.attribute(definition, "async") === "true",
  };
}

function readThrow(ctx: ReadContext, event: ElementRecord, definition: ElementRecord): KernelJson {
  const kind = kindOf(definition);
  switch (kind) {
    case EventDefinitionKind.Message:
      return ctor("message", { payload: messageThrow(ctx, event, definition) });
    case EventDefinitionKind.Signal:
      return ctor("signal", { payload: signalThrow(ctx, event, definition) });
    case EventDefinitionKind.Error: {
      const error = reference(definition, "errorRef", "bpmn:Error");
      const message = error === null ? null : ctx.attribute(error, "errorMessage");
      return ctor("error", { payload: {
        code: error === null ? null : declaredCode(ctx, error),
        message: message === null ? null : valueSource(message),
      } });
    }
    case EventDefinitionKind.Escalation: {
      const escalation = reference(definition, "escalationRef", "bpmn:Escalation");
      return ctor("escalation", { payload: { code: escalation === null ? null : declaredCode(ctx, escalation) } });
    }
    case EventDefinitionKind.Compensate:
      return ctor("compensation", { payload: {
        activity: optionalId(asElement(definition.activityRef) ?? {}),
        waitForCompletion: definition.waitForCompletion !== false,
      } });
    case EventDefinitionKind.Cancel:
      return "cancel";
    case EventDefinitionKind.Terminate:
      return "terminate";
    case EventDefinitionKind.Timer:
      return unlistedDefinition("timer");
    case EventDefinitionKind.Conditional:
      return unlistedDefinition("condition");
    case EventDefinitionKind.Link:
      return unlistedDefinition("link");
  }
  return assertNever(kind);
}

/**
 * An intermediate catch or throw or an End Event; `refs` are its `definitionRefs`, `[]` for a catch, whose subscription
 * carries them. CIB parses the `camunda:inputOutput` of each of them (`EventEnvelope`).
 */
function eventElement(ctx: ReadContext, node: ModelNode, sourceType: string, role: KernelJson, placement: string,
  refs: string[], alternativeThrows: KernelJson[] = []): Built {
  const id = requireId(node.element);
  return fixed(id, ctor("event", {
    header: headerOf(node, sourceType),
    payload: {
      role, placement, incoming: ctx.incoming(id), outgoing: ctx.outgoing(id), alternativeThrows, definitionRefs: refs,
      envelope: eventEnvelope(ctx, node.element, inputOutputParameters(ctx, node.element)),
    },
  }));
}

/**
 * The subscription of a triggered start Element, `null` for a None start; a None start marked `parallelMultiple` keeps
 * the mark on an `absent` trigger, which admission refuses (`event.parallelMultiple.withoutDefinition`).
 */
function startSubscription(ctx: ReadContext, event: ElementRecord): KernelJson | null {
  const definition = firstDefinition(event);
  return definition === null && event.parallelMultiple !== true ? null : catchSubscription(ctx, event, definition);
}

/**
 * The subscription an Event Sub-Process's kind carries from its start Event `start`: an `absent` trigger when the start
 * has no definition or there is no start, which admission refuses (`scope.eventSubProcess.withoutTrigger`).
 */
export function eventSubProcessSubscription(ctx: ReadContext, start: ElementRecord | undefined): KernelJson {
  if (start !== undefined) return catchSubscription(ctx, start, firstDefinition(start));
  return { ...(subscription(unlistedDefinition("absent")) as Record<string, KernelJson>), dataOutputs: [] };
}

function readStart(ctx: ReadContext, node: ModelNode): Built {
  const id = requireId(node.element);
  return fixed(id, ctor("start", {
    header: headerOf(node, FlowElementKind.StartEvent),
    payload: {
      subscription: startSubscription(ctx, node.element),
      outgoing: ctx.outgoing(id),
      initiator: ctx.attribute(node.element, "initiator"),
      form: formMetadata(ctx, node.element),
      envelope: eventEnvelope(ctx, node.element, null),
    },
  }));
}

/** A throw record and, for a Multiple throw Event, the records of its later definitions. */
function throwRecords(ctx: ReadContext, event: ElementRecord, definition: ElementRecord | null): [KernelJson, KernelJson[]] {
  if (definition === null) return ["none", []];
  return [readThrow(ctx, event, definition), laterDefinitions(event).map((other) => readThrow(ctx, event, other))];
}

function readEnd(ctx: ReadContext, node: ModelNode): Built {
  const [record, alternatives] = throwRecords(ctx, node.element, firstDefinition(node.element));
  return eventElement(ctx, node, FlowElementKind.EndEvent, ctor("throw", { record }), "finish", definitionRefs(node.element),
    alternatives);
}

const linkName = (definition: ElementRecord): string => text(definition, "name") ?? "";

function readCatch(ctx: ReadContext, node: ModelNode): Built {
  const definition = firstDefinition(node.element);
  if (definition?.$type === EventDefinitionKind.Link && laterDefinitions(node.element).length === 0) {
    return eventElement(ctx, node, FlowElementKind.IntermediateCatchEvent, ctor("linkCatch", { name: linkName(definition) }),
      "intermediate", definitionRefs(node.element));
  }
  const role = ctor("catch", { subscription: catchSubscription(ctx, node.element, definition) });
  return eventElement(ctx, node, FlowElementKind.IntermediateCatchEvent, role, "intermediate", []);
}

function readIntermediateThrow(ctx: ReadContext, node: ModelNode): Built {
  const definition = firstDefinition(node.element);
  if (definition?.$type === EventDefinitionKind.Link && laterDefinitions(node.element).length === 0) {
    return eventElement(ctx, node, FlowElementKind.IntermediateThrowEvent, ctor("linkThrow", { name: linkName(definition) }),
      "intermediate", definitionRefs(node.element));
  }
  const [record, alternatives] = throwRecords(ctx, node.element, definition);
  return eventElement(ctx, node, FlowElementKind.IntermediateThrowEvent, ctor("throw", { record }), "intermediate",
    definitionRefs(node.element), alternatives);
}

function readBoundary(ctx: ReadContext, node: ModelNode): Built {
  const id = requireId(node.element);
  const definition = firstDefinition(node.element);
  const host = asElement(node.element.attachedToRef);
  if (host === undefined) throw new ReadRefusal(ReadRefusalCode.SourceReference, id, "attachedToRef resolves to no Activity");
  // BPMN 2.0.2 Table 10.86: a Compensation boundary interrupts nothing, whatever `cancelActivity` says.
  const interrupting = !isCompensationDefinition(definition) && node.element.cancelActivity !== false;
  return {
    kind: "boundary",
    attachedTo: requireId(host),
    boundary: {
      id,
      sourceId: id,
      subscription: catchSubscription(ctx, node.element, definition),
      interrupting,
      outgoing: ctx.outgoing(id),
      envelope: eventEnvelope(ctx, node.element, null),
    },
  };
}

type EventKind = FlowElementKind.StartEvent | FlowElementKind.EndEvent | FlowElementKind.IntermediateCatchEvent |
  FlowElementKind.IntermediateThrowEvent | FlowElementKind.BoundaryEvent;

export function readEvent(ctx: ReadContext, node: ModelNode, kind: EventKind): Built {
  switch (kind) {
    case FlowElementKind.StartEvent:
      return readStart(ctx, node);
    case FlowElementKind.EndEvent:
      return readEnd(ctx, node);
    case FlowElementKind.IntermediateCatchEvent:
      return readCatch(ctx, node);
    case FlowElementKind.IntermediateThrowEvent:
      return readIntermediateThrow(ctx, node);
    case FlowElementKind.BoundaryEvent:
      return readBoundary(ctx, node);
  }
  return assertNever(kind);
}
