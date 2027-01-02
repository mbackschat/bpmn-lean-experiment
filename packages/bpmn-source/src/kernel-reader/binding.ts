import { asElement, asElementArray } from "../moddle-graph.js";
import type { ElementRecord } from "../moddle-graph.js";
import { valueExpression, valueSource } from "./data.js";
import { declaredCode, genericTimerTrigger } from "./events.js";
import { classify, content } from "./form.js";
import { ReadRefusal, ReadRefusalCode, extensionNamespaceOf, namespaceOf, optionalId, reference, text } from "./model.js";
import type { EffectBinding, ReadContext } from "./model.js";
import { ctor } from "./wire.js";
import type { KernelJson } from "./wire.js";

export const activityProtocol = "urn:bpmn-lean:effect-protocol:activity-v1";
export const operation = (name: string): string => `urn:bpmn-lean:effect-operation:${name}-v1`;

/** The project's own effect implementations, by the source attributes that select them. */
const builtInBindings: ReadonlyArray<EffectBinding> = [
  { implementation: "urn:bpmn-lean:effect:probe-v1", delegateExpression: "${bpmnLeanEffectHandler}", protocol: activityProtocol, operation: operation("probe") },
  { implementation: null, delegateExpression: "${mappedSuccessHandler}", protocol: activityProtocol, operation: operation("mapped-success") },
  { implementation: "urn:bpmn-lean:effect-binding:mapped-boundary-error:v1", delegateExpression: "#{mappedBoundaryErrorHandler}", protocol: activityProtocol, operation: operation("mapped-boundary-error") },
];
const compensationEffectImplementation = "urn:bpmn-lean:effect:compensation-single-effect-v1";

/** CIB attributes that select a Java or external implementation (`BpmnParse#isServiceTaskLike`, :4763-4771). */
const implementationAttributes = ["delegateExpression", "class", "expression", "type"] as const;

/** The IL's `ImplementationFamily`. */
type ImplementationFamily = "externalTask" | "javaClass" | "delegateExpression" | "expression";

/**
 * Each family's effect protocol (OD1): project-owned and versioned, never one a built-in binding uses, with the declared
 * text as the operation, unnormalized, as CIB-EXT-0001 keys a binding by its exact token.
 */
const familyProtocols: Readonly<Record<ImplementationFamily, string>> = {
  externalTask: "urn:bpmn-lean:effect-protocol:camunda-external-task-v1",
  javaClass: "urn:bpmn-lean:effect-protocol:camunda-class-v1",
  delegateExpression: "urn:bpmn-lean:effect-protocol:camunda-delegate-expression-v1",
  expression: "urn:bpmn-lean:effect-protocol:camunda-expression-v1",
};

/** A declared implementation attribute, and its family and handler-key text where it names one (the IL's `DeclaredImplementation`). */
export type Declared = Readonly<{ name: string; value: string; family: ImplementationFamily | null; text: string | null }>;

/**
 * The first CIB implementation the element declares. An external implementation (`type="external"`, matched without
 * case as `BpmnParse.java:2282` does) also reads its `topic` (`:2558`), its handler-key text; a `topic` beside any other
 * declaration stays unread and refused, as CIB reads it nowhere else. Another `type`, or an external one without a topic,
 * names no family: CIB's mail and shell tasks are deferred and every other value fails its deployment (`:2276-2285`,
 * `:2471-2473`).
 */
export function declaredImplementation(ctx: ReadContext, element: ElementRecord): Declared | null {
  for (const name of implementationAttributes) {
    const value = ctx.attribute(element, name);
    if (value === null) continue;
    switch (name) {
      case "delegateExpression": return { name, value, family: "delegateExpression", text: value };
      case "class": return { name, value, family: "javaClass", text: value };
      case "expression": return { name, value, family: "expression", text: value };
      case "type": {
        const topic = value.toLowerCase() === "external" ? ctx.attribute(element, "topic") : null;
        return { name, value, family: topic === null ? null : "externalTask", text: topic };
      }
    }
  }
  return null;
}

/** The attributes CIB reads on a `camunda:errorEventDefinition` without a namespace (`BpmnParse.java:3369-3374`). */
const errorDefinitionAttributes: ReadonlySet<string> = new Set(["id", "errorRef", "expression"]);
/** The ones it reads only `camunda:`-qualified (`BpmnParse.java:1236-1258`, `util/xml/Element.java:130-136`). */
const qualifiedErrorDefinitionAttributes: ReadonlySet<string> = new Set(["errorCodeVariable", "errorMessageVariable"]);

/**
 * An external task's `camunda:errorEventDefinition`s (the IL's `ExternalErrorDefinition`), in document order, as
 * `BpmnParse#parseCamundaErrorEventDefinitions` reads them: the code is the `errorCode` of the root Error whose id is
 * `errorRef`, or else the `errorRef` text itself, and the `expression` a JUEL value expression. An unqualified
 * `errorCodeVariable` or `errorMessageVariable`, any other attribute, a child and text CIB ignores, so each is refused
 * (`reader.unknownAttribute`, `reader.unknownExtension`) rather than dropped.
 */
function errorDefinitions(ctx: ReadContext, element: ElementRecord): KernelJson[] {
  const owner = optionalId(element);
  const errors = (asElementArray(ctx.definitions.rootElements) ?? []).filter((root) => root.$type === "bpmn:Error");
  return ctx.extensions(element, "errorEventDefinition").map((definition) => {
    const namespace = extensionNamespaceOf(definition, ctx.definitions);
    const qualified = new Map<string, string>();
    for (const [name, value] of Object.entries(definition)) {
      if (name.startsWith("$") || name === "xmlns" || name.startsWith("xmlns:") || value === undefined) continue;
      const colon = name.indexOf(":");
      const local = name.slice(colon + 1);
      if (colon < 0 && errorDefinitionAttributes.has(name)) continue;
      if (colon >= 0 && qualifiedErrorDefinitionAttributes.has(local) && namespaceOf(definition, ctx.definitions, name.slice(0, colon)) === namespace) {
        qualified.set(local, String(value));
        continue;
      }
      throw new ReadRefusal(ReadRefusalCode.UnknownAttribute, owner, `${String(definition.$type)} ${name}`);
    }
    if ((asElementArray(definition.$children) ?? []).length > 0 || (typeof definition.$body === "string" && definition.$body.trim() !== "")) {
      throw new ReadRefusal(ReadRefusalCode.UnknownExtension, owner, `${String(definition.$type)} content`);
    }
    const errorRef = text(definition, "errorRef");
    const error = errors.find((root) => root.id === errorRef);
    const expression = text(definition, "expression");
    return {
      errorRef,
      code: errorRef === null ? null : error === undefined ? errorRef : declaredCode(ctx, error),
      expression: expression === null ? null : valueExpression(expression),
      codeVariable: qualified.get("errorCodeVariable") ?? null,
      messageVariable: qualified.get("errorMessageVariable") ?? null,
    };
  });
}

/**
 * The IL's `DeclaredImplementation` of the element, `null` where its declaration names no family. An external task's
 * topic is read as CIB's `createParameterValueProvider` reads it, an expression wherever it holds a marker
 * (`BpmnParse.java:4870-4876`), and its error definitions with it; every other family reads neither.
 */
export function declaredJson(ctx: ReadContext, element: ElementRecord): KernelJson {
  const declared = declaredImplementation(ctx, element);
  if (declared === null || declared.family === null || declared.text === null) return null;
  const external = declared.family === "externalTask";
  return {
    family: declared.family,
    text: declared.text,
    topic: external ? valueSource(declared.text) : null,
    errorDefinitions: external ? errorDefinitions(ctx, element) : [],
  };
}

/**
 * The `camunda:field` injections CIB reads for a `camunda:class` or `camunda:delegateExpression` (`BpmnParse.java:2277-2298`,
 * `2612-2700`), each value from its attribute or else from its child element's text; beside any other declaration a field
 * stays unread and refused, as CIB ignores it.
 */
export function fieldInjections(ctx: ReadContext, element: ElementRecord): KernelJson[] {
  const family = declaredImplementation(ctx, element)?.family;
  if (family !== "javaClass" && family !== "delegateExpression") return [];
  const child = (field: ElementRecord, tag: string): string | null => {
    const found = (asElementArray(field.$children) ?? []).find((entry) => String(entry.$type).endsWith(`:${tag}`));
    return found === undefined ? null : typeof found.$body === "string" ? found.$body : "";
  };
  return ctx.extensions(element, "field").map((field) => ({
    name: text(field, "name") ?? "",
    stringValue: text(field, "stringValue") ?? child(field, "string"),
    expression: text(field, "expression") ?? child(field, "expression"),
  }));
}

/** A `camunda:properties` block: `camunda:property` elements with the Camunda model's `id`, `name` and `value`. */
const propertiesBlock = content([], [["property", content(["id", "name", "value"])]]);

/**
 * The element's `camunda:properties` (the IL's `ExtensionProperty`): each `camunda:property`'s `name` and `value`, `null`
 * when absent, in document order with repeats, across every block. CIB reads them only for an external task, from its
 * one block into a map (`BpmnParse.java:2553-2561`, `BpmnParseUtil.java:242-253`), refusing a second block at deployment
 * there (`util/xml/Element.java:109-111`); admission refuses an external task with any, so the IL keeps what the source
 * says rather than CIB's map. Anything else in a block is refused, `reader.unknownAttribute` or `reader.unknownExtension`,
 * although CIB ignores it, as the form reader refuses it (`form.ts`).
 */
export function extensionProperties(ctx: ReadContext, element: ElementRecord): KernelJson[] {
  const owner = optionalId(element);
  const blocks = ctx.extensions(element, "properties");
  for (const block of blocks) classify(ctx, owner, block, propertiesBlock, extensionNamespaceOf(block, ctx.definitions));
  return blocks.flatMap((block) => asElementArray(block.$children) ?? []).map((property) => ({
    name: typeof property.name === "string" ? property.name : null,
    value: typeof property.value === "string" ? property.value : null,
  }));
}

/**
 * The binding whose source attributes the element declares. An event definition has no `implementation` attribute
 * (`tMessageEventDefinition`, Semantic.xsd:999-1008), so it matches on its `delegateExpression` alone.
 */
function boundBy(ctx: ReadContext, element: ElementRecord): EffectBinding | undefined {
  const declared = declaredImplementation(ctx, element);
  const delegate = declared?.family === "delegateExpression" ? declared.value : null;
  const implementation = text(element, "implementation");
  const eventDefinition = String(element.$type).endsWith("EventDefinition");
  return [...ctx.bindings, ...builtInBindings].find((binding) =>
    binding.delegateExpression === delegate && (eventDefinition ? delegate !== null : binding.implementation === implementation));
}

/**
 * The root identifier of the element's `camunda:delegateExpression` or `camunda:expression`, which CIB resolves against
 * process variables before its beans (`JuelExpressionManager.java:144-150`); `Kernel.Admission` compares it with the
 * declared names (`work.handlerKeyName`, CIB-LIM-0017).
 */
export function delegateRoot(ctx: ReadContext, element: ElementRecord): string | null {
  const declared = declaredImplementation(ctx, element);
  if (declared?.family !== "delegateExpression" && declared?.family !== "expression") return null;
  return expressionRoot(declared.value);
}

/** The root identifier of an expression's text, as `delegateRoot` reads it. */
const expressionRoot = (value: string): string | null => /^[$#]\{\s*([A-Za-z_$][\w$]*)/u.exec(value)?.[1] ?? null;

/** The implementation attributes of a CIB execution listener, in `BpmnParse#parseExecutionListener`'s order, by family. */
const listenerFamilies = [["class", "javaClass"], ["expression", "expression"], ["delegateExpression", "delegateExpression"]] as const;

/**
 * What a CIB execution or task listener runs (`ListenerImplementation`), as `BpmnParse#parseExecutionListener`
 * (`BpmnParse.java:4488-4523`) and `#parseTaskListener` (`:3066-3093`) both read it: the first declared of its
 * implementation attributes, with the `camunda:field` children CIB reads beside a class or a delegate expression
 * (`parseFieldDeclarations`), else its `camunda:script` child, else nothing, which CIB refuses at deployment.
 */
function listenerImplementation(ctx: ReadContext, listener: ElementRecord): KernelJson {
  const children = (tag: string): ElementRecord[] =>
    (asElementArray(listener.$children) ?? []).filter((child) => String(child.$type).endsWith(`:${tag}`));
  const childText = (field: ElementRecord, tag: string): string | null => {
    const found = (asElementArray(field.$children) ?? []).find((entry) => String(entry.$type).endsWith(`:${tag}`));
    return found === undefined ? null : typeof found.$body === "string" ? found.$body : "";
  };
  const declared = listenerFamilies.find(([attribute]) => typeof listener[attribute] === "string");
  if (declared !== undefined) {
    const [attribute, family] = declared;
    const value = String(listener[attribute]);
    const fields = family === "expression" ? [] : children("field").map((field) => ({
      name: text(field, "name") ?? "",
      stringValue: text(field, "stringValue") ?? childText(field, "string"),
      expression: text(field, "expression") ?? childText(field, "expression"),
    }));
    const root = family === "javaClass" ? null : expressionRoot(value);
    return ctor("handler", { payload: { family, text: value, delegateRoot: root, fields } });
  }
  const [script] = children("script");
  if (script === undefined) return null;
  const resource = typeof script.resource === "string" ? script.resource : null;
  if (resource !== null) ctx.noteScriptResource(resource);
  return ctor("script", { payload: {
    format: typeof script.scriptFormat === "string" ? script.scriptFormat : "",
    source: typeof script.$body === "string" ? script.$body : null,
    resource,
  } });
}

/** A `camunda:executionListener` as `ExecutionListener`: its `event` as written and what it runs. */
const executionListener = (ctx: ReadContext, listener: ElementRecord): KernelJson =>
  ({ event: typeof listener.event === "string" ? listener.event : null, implementation: listenerImplementation(ctx, listener) });

/** The execution listeners of a flow node, a Sequence Flow or a process, in document order. */
export function executionListeners(ctx: ReadContext, holder: ElementRecord): KernelJson[] {
  return ctx.extensions(holder, "executionListener").map((listener) => executionListener(ctx, listener));
}

/**
 * The `camunda:taskListener`s of a User Task as `TaskListener`, in document order (`BpmnParse#parseTaskListeners`,
 * `:3041-3064`): each one's `event` as written and what it runs, and a `timeout` listener's `id` and Timer, which CIB reads
 * for that event alone (`parseTimeoutTaskListener`, `:3095-3113`); every other event's `id` and Timer CIB ignores.
 */
export function taskListeners(ctx: ReadContext, task: ElementRecord): KernelJson[] {
  return ctx.extensions(task, "taskListener").map((listener) => {
    const event = typeof listener.event === "string" ? listener.event : null;
    const timeout = event === "timeout";
    return {
      event,
      id: timeout && typeof listener.id === "string" ? listener.id : null,
      implementation: listenerImplementation(ctx, listener),
      timer: timeout ? genericTimerTrigger(ctx, optionalId(task), listener) : null,
    };
  });
}

/**
 * Whether the element's descriptor is its declared implementation's own (OD1): a family and its text, and neither a
 * binding nor the project's compensation effect.
 */
export function keyed(ctx: ReadContext, element: ElementRecord): boolean {
  const declared = declaredImplementation(ctx, element);
  return declared !== null && declared.family !== null && declared.text !== null && boundBy(ctx, element) === undefined &&
    text(element, "implementation") !== compensationEffectImplementation;
}

/**
 * The `EffectBinding` an element selects: an overlay or built-in binding when its source attributes match one; else, for
 * a declared CIB implementation, its family's protocol with the declared text as the opaque handler key (OD1), which no
 * Java runs; otherwise BPMN's `implementation` (`##WebService` by default) with the `operationRef`. A declaration that
 * names no family, a mail, shell or unknown `type` or an external one without a topic, reads as no operation, refused as
 * `work.service.unboundImplementation` (CIB-LIM-0051). Every selection reads `implementation`, half of the binding source
 * the lookup compares, so a key no binding matched read it too; an `operationRef` only BPMN's own reading reads, and
 * beside a binding or a key it is retained for admission (CIB-LIM-0097).
 */
export function effectBinding(ctx: ReadContext, element: ElementRecord): KernelJson {
  const declared = declaredImplementation(ctx, element);
  const implementation = text(element, "implementation");
  ctx.readStandard(element, "implementation");
  const bound = boundBy(ctx, element);
  if (bound !== undefined) return { protocol: bound.protocol, operation: bound.operation };
  if (implementation === compensationEffectImplementation) {
    return { protocol: activityProtocol, operation: operation("compensation-single-effect") };
  }
  if (keyed(ctx, element) && declared !== null && declared.family !== null && declared.text !== null) {
    return { protocol: familyProtocols[declared.family], operation: declared.text };
  }
  if (declared !== null) return { protocol: implementation ?? "##WebService", operation: "" };
  const operationRef = operationOf(ctx, element, reference(element, "messageRef", "bpmn:Message"));
  return { protocol: implementation ?? "##WebService", operation: optionalId(operationRef ?? {}) ?? "" };
}

/**
 * The Operation `owner` names. A catch or Receive Task receives its Message through the Operation and a throw or Send
 * Task invokes it (BPMN 2.0.2 Tables 10.99, 10.10 and 10.9), so the IL's channel (`MessageTrigger`, `MessageThrow`,
 * `SendWork`) reads the Operation's input as the Message `owner` names (Table 8.66). Only that reading is reviewed: an
 * Operation whose input is another Message, the one named being its output, a reply, included, is carried as written but
 * left unread (`ReadContext.readStandard`), so the containment walk retains it for the profile's inert table
 * (CIB-LIM-0100).
 */
export function operationOf(ctx: ReadContext, owner: ElementRecord, message: ElementRecord | null): ElementRecord | null {
  const operation = reference(owner, "operationRef", "bpmn:Operation");
  // `tOperation` requires its `inMessageRef` (`Semantic.xsd`), which the source schema checks.
  if (operation !== null && (message === null || reference(operation, "inMessageRef", "bpmn:Message") === message)) {
    ctx.readStandard(owner, "operationRef");
  }
  return operation;
}
