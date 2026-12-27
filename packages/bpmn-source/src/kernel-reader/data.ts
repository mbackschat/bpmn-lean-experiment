import { asElement, asElementArray } from "../moddle-graph.js";
import type { ElementRecord } from "../moddle-graph.js";
import { parseJuel } from "./juel.js";
import {
  FlowElementKind, ReadRefusal, ReadRefusalCode, containerItems, dataStoreOf, isUnboundReference, itemName, list, namespaceOf,
  optionalId, reference, requireId, text,
} from "./model.js";
import type { ModelNode, ReadContext } from "./model.js";
import {
  assertNever, compareIds, ctor, DeploymentForm, expressionSource, foreign, literalSource, mapping, MappingSyntax, stringLiteral, structuredMapping, unread,
  variable,
} from "./wire.js";
import type { KernelJson } from "./wire.js";

/** The source language of a CIB text the JUEL reader could not parse, which the kernel reads only as `foreign`. */
const juelLanguage = "urn:cibseven:expression-language:juel";
const simpleBooleanLanguage = "urn:bpmn-lean:expression:simple-boolean:v1";
const xsiNamespace = "http://www.w3.org/2001/XMLSchema-instance";
/** BPMN 2.0.2 Table 8.17: the default `expressionLanguage` of Definitions. */
const defaultExpressionLanguage = "http://www.w3.org/1999/XPath";

const identifierPattern = /^[A-Za-z_][A-Za-z0-9_.-]{0,63}$/u;
const maxExpressionBytes = 256;
const maxStringValueBytes = 128;
const expressionMarkerPattern = /[#$]\{/u;

const utf8Length = (value: string): number => new TextEncoder().encode(value).byteLength;

function canonicalJsonString(token: string): string | undefined {
  try {
    const parsed: unknown = JSON.parse(token);
    return typeof parsed === "string" && JSON.stringify(parsed) === token && parsed.isWellFormed() ? parsed : undefined;
  } catch {
    return undefined;
  }
}

const argumentOf = (body: string, functionName: string): string | undefined =>
  body.startsWith(`${functionName}(`) && body.endsWith(")") ? body.slice(functionName.length + 1, -1) : undefined;

/** The exact Simple Boolean v1 grammar, `undefined` for any other text. */
function simpleBoolean(body: string): KernelJson | undefined {
  if (!body.isWellFormed() || utf8Length(body) > maxExpressionBytes) return undefined;
  if (body === "true" || body === "false") return ctor("literal", { value: body === "true" });
  const present = argumentOf(body, "isPresent");
  if (present !== undefined && identifierPattern.test(present)) return ctor("isPresent", { name: present });
  const absent = argumentOf(body, "isNull");
  if (absent !== undefined && identifierPattern.test(absent)) return ctor("isNull", { name: absent });
  const equalsArguments = argumentOf(body, "stringEquals");
  if (equalsArguments === undefined) return undefined;
  const separator = equalsArguments.indexOf(",");
  if (separator <= 0) return undefined;
  const name = equalsArguments.slice(0, separator);
  const value = canonicalJsonString(equalsArguments.slice(separator + 1));
  return identifierPattern.test(name) && value !== undefined && utf8Length(value) <= maxStringValueBytes
    ? ctor("stringEquals", { name, value })
    : undefined;
}

/**
 * The IL Expression of a condition. A body whose language, on the expression or its Definitions, is Simple Boolean v1
 * is read in that grammar; any other named language stays `foreign` with its language, for `Kernel.Admission` to
 * refuse. A body with no named language is in the BPMN default, XPath (Table 8.17), which CIB reads as JUEL instead
 * (CIB-EXT-0030): the reader parses it as JUEL, text alone included, and a profile admits or refuses the result, so
 * the reader selects no profile ([expression semantics](../../../../docs/kernel/semantics/EXPRESSION-SEMANTICS-SPEC.md#which-text-is-juel)).
 * The body is read as written: CIB trims neither `loopCardinality` nor `completionCondition` (`BpmnParse.java:1826`,
 * `:1836`); a Sequence Flow's condition is `flowCondition`.
 */
export function conditionExpression(ctx: ReadContext, expression: ElementRecord): KernelJson {
  return readCondition(ctx, expression, (body) => body, false);
}

/**
 * A Conditional Event's condition, read as a Sequence Flow's: CIB parses it with the Sequence Flow's
 * `parseConditionExpression` (`BpmnParse.java:3839`), so a `language` on the element makes it a script and its JUEL text
 * is trimmed (`:4400`).
 */
export function eventCondition(ctx: ReadContext, expression: ElementRecord): KernelJson {
  return readCondition(ctx, expression, javaTrim, true);
}

/**
 * A Sequence Flow's condition. CIB applies Java `String.trim` to its text before reading it (`BpmnParse.java:4394`,
 * `:4400`), so the JUEL reading trims it too; a Simple Boolean body forbids surrounding whitespace and a foreign body is
 * kept as written. A `tExpression`, natural language that is not executable (BPMN 2.0.2 §8.4.6), is carried as an
 * `informal` unread expression; CIB accepts only `tFormalExpression` as an explicit type there (`BpmnParse.java:4404-4407`).
 */
export function flowCondition(ctx: ReadContext, expression: ElementRecord): KernelJson {
  const xsiType = Object.entries(asElement(expression.$attrs) ?? {}).find(([name]) =>
    namespaceOf(expression, ctx.definitions, name.includes(":") ? name.slice(0, name.indexOf(":")) : "") === xsiNamespace &&
    name.endsWith(":type"))?.[1];
  if (typeof xsiType === "string" && xsiType.slice(xsiType.indexOf(":") + 1) === "tExpression") {
    return unread(ctor("informal", { body: text(expression, "body") ?? "" }));
  }
  return readCondition(ctx, expression, javaTrim, true);
}

/**
 * At a script site, a Sequence Flow's or a Conditional Event's condition, CIB runs a script when the element itself
 * names a `language`: its non-empty `camunda:resource`, else its trimmed text (`BpmnParse.java:4399-4416`,
 * `ScriptUtil.java:66-75`). The Definitions `expressionLanguage` never makes one, and the project's Simple Boolean
 * language is no script language.
 */
function readCondition(ctx: ReadContext, expression: ElementRecord, juelBody: (body: string) => string, scriptSite: boolean): KernelJson {
  const body = text(expression, "body") ?? "";
  const own = text(expression, "language");
  const resource = ctx.attribute(expression, "resource");
  if (scriptSite && own !== null && own !== "" && own !== simpleBooleanLanguage) {
    if (resource !== null && resource !== "") ctx.noteScriptResource(resource);
    const source = resource !== null && resource !== "" ? ctor("resource", { name: resource }) : ctor("inline", { text: javaTrim(body) });
    return ctor("script", { format: own, source });
  }
  // Elsewhere a resource is carried with the element's own `language` for admission to refuse.
  if (resource !== null) return unread(ctor("resource", { payload: { language: own, resource, body } }));
  const named = own ?? ctx.expressionLanguage;
  if (named === null) return juelExpression(juelBody(body), false);
  if (named === simpleBooleanLanguage) {
    const parsed = simpleBoolean(body);
    if (parsed !== undefined) return ctor("simpleBoolean", { body: parsed });
  }
  return foreign(named, body);
}

/** The single identifier a node table is, if it is one. */
function soleIdentifier(nodes: readonly KernelJson[]): string | null {
  const only = nodes.length === 1 ? nodes[0] : undefined;
  const identifier = typeof only === "object" && only !== null && !Array.isArray(only) ? only.identifier : undefined;
  const name = typeof identifier === "object" && identifier !== null && !Array.isArray(identifier) ? identifier.name : undefined;
  return typeof name === "string" ? name : null;
}

/** The single text a node table is, if it is one. */
function soleText(nodes: readonly KernelJson[]): string | null {
  const only = nodes.length === 1 ? nodes[0] : undefined;
  const node = typeof only === "object" && only !== null && !Array.isArray(only) ? only.text : undefined;
  const value = typeof node === "object" && node !== null && !Array.isArray(node) ? node.value : undefined;
  return typeof value === "string" ? value : null;
}

/**
 * A JUEL text: exactly `${name}` stays the evaluator-neutral variable read, and a value that is text alone a String
 * literal; any other parse is a node table, and a text outside the pinned grammar stays `foreign`.
 */
function juelExpression(source: string, textAsLiteral: boolean): KernelJson {
  const nodes = parseJuel(source);
  if (nodes === null) return foreign(juelLanguage, source);
  const name = soleIdentifier(nodes);
  if (name !== null) return variable(name);
  const textOnly = soleText(nodes);
  if (textAsLiteral && textOnly !== null) return stringLiteral(textOnly);
  return ctor("juel", { nodes });
}

/** A CIB value expression, which CIB always reads as JUEL. */
export const valueExpression = (source: string): KernelJson => juelExpression(source, true);

/** A `ValueSource`: CIB treats text without an expression marker as a literal. */
export const valueSource = (source: string): KernelJson =>
  expressionMarkerPattern.test(source) ? expressionSource(valueExpression(source)) : literalSource(source);

/** Java `String.trim`: strips every character up to U+0020 at both ends. */
export const javaTrim = (body: string): string => body.replace(/^[\u0000- ]+|[\u0000- ]+$/gu, "");

/** A parameter text as CIB reads it: trimmed (`BpmnParseUtil.java:206`), empty as null, otherwise an EL value. */
function parameterText(element: ElementRecord): KernelJson {
  const body = typeof element.$body === "string" ? javaTrim(element.$body) : "";
  if (body.length === 0) return ctor("literal", { value: { kind: "null" } });
  return expressionMarkerPattern.test(body) ? valueExpression(body) : stringLiteral(body);
}

const childrenOf = (element: ElementRecord): readonly ElementRecord[] => asElementArray(element.$children) ?? [];
const tagOf = (element: ElementRecord): string => String(element.$type).slice(String(element.$type).indexOf(":") + 1);

/** Refuses content of a structured parameter that CIB ignores, naming the element holding the parameters. */
function ignoredContent(owner: string | null, parameter: string, what: string): never {
  throw new ReadRefusal(ReadRefusalCode.UnknownExtension, owner, `camunda parameter ${parameter}: ${what}, which CIB ignores`);
}

/** Refuses non-blank text beside an element's child elements, which CIB's `getText` of a provider never reads. */
function refuseTextBeside(owner: string | null, parameter: string, element: ElementRecord): void {
  if (typeof element.$body === "string" && javaTrim(element.$body).length > 0) {
    ignoredContent(owner, parameter, `text beside the child elements of ${String(element.$type)}`);
  }
}

/**
 * Appends the value provider `provider` to `nodes` in post-order and returns its index: a `list` of nested providers, a
 * `map` of `entry` elements, each holding its text or its nested providers, a `script`, or any other element's text
 * (`BpmnParseUtil.java:152-239`). Map keys and script attributes stay their texts. A holder (a parameter or an entry)
 * with more than one child element is carried as `several`, which CIB refuses deploying (`:152-163`). What CIB ignores, a
 * map's child other than `entry`, a text leaf's child elements and non-blank text beside a container's or a holder's
 * child elements, is refused rather than dropped (AD1).
 */
function parameterNode(ctx: ReadContext, owner: string | null, parameter: string, provider: ElementRecord, nodes: KernelJson[]): number {
  const append = (node: KernelJson): number => nodes.push(node) - 1;
  const ignored = (what: string): never => ignoredContent(owner, parameter, what);
  const textBeside = (element: ElementRecord): void => refuseTextBeside(owner, parameter, element);
  switch (tagOf(provider)) {
    case "list": {
      textBeside(provider);
      const items = childrenOf(provider).map((item) => parameterNode(ctx, owner, parameter, item, nodes));
      return append(ctor("list", { items }));
    }
    case "map": {
      textBeside(provider);
      // CIB evaluates the key as EL, untrimmed (`BpmnParseUtil.java:185-190`); the raw text stays beside its reading.
      const entries = childrenOf(provider).map((entry) => {
        if (tagOf(entry) !== "entry") ignored(`the map child ${String(entry.$type)}`);
        const key = typeof entry.key === "string" ? entry.key : "";
        return { key, keyValue: valueExpression(key), value: holderNode(ctx, owner, parameter, entry, nodes) };
      });
      return append(ctor("map", { entries }));
    }
    case "script":
      if (childrenOf(provider).length > 0) ignored(`the child elements of ${String(provider.$type)}`);
      if (typeof provider.resource === "string") ctx.noteScriptResource(provider.resource);
      return append(ctor("script", { payload: {
        format: typeof provider.scriptFormat === "string" ? provider.scriptFormat : "",
        source: typeof provider.$body === "string" ? provider.$body : null,
        resource: typeof provider.resource === "string" ? provider.resource : null,
      } }));
    default:
      if (childrenOf(provider).length > 0) ignored(`the child elements of ${String(provider.$type)}`);
      return append(ctor("value", { body: parameterText(provider) }));
  }
}

/** A holder's value (`BpmnParseUtil#parseNestedParamValueProvider`): its text, its one child, or `several` children. */
function holderNode(ctx: ReadContext, owner: string | null, parameter: string, holder: ElementRecord, nodes: KernelJson[]): number {
  const children = childrenOf(holder);
  const [only] = children;
  if (only === undefined) return nodes.push(ctor("value", { body: parameterText(holder) })) - 1;
  refuseTextBeside(owner, parameter, holder);
  if (children.length === 1) return parameterNode(ctx, owner, parameter, only, nodes);
  const values = children.map((child) => parameterNode(ctx, owner, parameter, child, nodes));
  return nodes.push(ctor("several", { values })) - 1;
}

/** Whether a parameter's value is a nested provider (`BpmnParseUtil#parseNestedParamValueProvider`) rather than its text. */
const structured = (parameter: ElementRecord): boolean => asElementArray(parameter.$children) !== undefined;

/**
 * A parameter's `name`, the variable it writes. CIB refuses one without a name or with an empty name at deployment
 * (`BpmnParseUtil.java:119-122`, `:138-141`), and no profile gives a nameless parameter a target, so neither reads.
 */
function parameterName(owner: string | null, parameter: ElementRecord): string {
  if (typeof parameter.name === "string" && parameter.name.length > 0) return parameter.name;
  throw new ReadRefusal(ReadRefusalCode.UnknownAttributeValue, owner, `${String(parameter.$type)} without a name`);
}

/** A structured parameter: a mapping of its target from its node table. */
function structuredParameter(ctx: ReadContext, owner: string | null, target: string, parameter: ElementRecord): KernelJson {
  const nodes: KernelJson[] = [];
  holderNode(ctx, owner, target, parameter, nodes);
  return structuredMapping(target, nodes);
}

export type ParameterMappings = Readonly<{
  inputs: KernelJson[];
  outputs: KernelJson[];
  targets: string[];
}>;

/** One direction's parameters in document order, scalar and structured alike. */
function direction(ctx: ReadContext, owner: string | null, parameters: ReadonlyArray<ElementRecord>): KernelJson[] {
  return parameters.map((parameter) => {
    const target = parameterName(owner, parameter);
    return structured(parameter) ? structuredParameter(ctx, owner, target, parameter) : mapping(target, parameterText(parameter), MappingSyntax.IoParameter);
  });
}

/**
 * `camunda:inputOutput`, each direction in document order: CIB runs the parameters one at a time in that order
 * (`BpmnParseUtil.java:89-110`, `IoMapping.java:38-48`), so which failure ends an entry, which value a repeated target
 * keeps and what a later output reads of an earlier one depend on it (`Ctx.evaluateMappingsWith`). A parameter with a
 * structured value is one of them, its source the node table (`MappingSource.structured`).
 */
export function inputOutputParameters(ctx: ReadContext, element: ElementRecord): ParameterMappings {
  const blocks = ctx.extensions(element, "inputOutput");
  // CIB reads one block and refuses a second at deployment (`BpmnParseUtil.java:71`, `util/xml/Element.java:109-111`).
  if (blocks.length > 1) ctx.noteDeploymentFact(DeploymentForm.InputOutputRepeated, optionalId(element));
  const parameters = blocks.flatMap((block) => asElementArray(block.$children) ?? []);
  const named = (localName: string): ElementRecord[] => parameters
    .filter((parameter) => String(parameter.$type).endsWith(`:${localName}`));
  const owner = optionalId(element);
  // CIB makes the element a variable scope by the block's presence (`BpmnParse.java:4797-4814`), which decides where a
  // local value of the element lands (R-49) and which only a parameter shows in the IL (CIB-LIM-0179). An Event
  // Sub-Process's block is its own deployment failure (`scopes.ts`), as a second block is.
  if (blocks.length === 1 && element.triggeredByEvent !== true && named("inputParameter").length + named("outputParameter").length === 0) {
    throw new ReadRefusal(ReadRefusalCode.SourceEmptyInputOutput, owner, "camunda:inputOutput without a parameter");
  }
  return {
    inputs: direction(ctx, owner, named("inputParameter")),
    outputs: direction(ctx, owner, named("outputParameter")),
    targets: named("inputParameter").map((parameter) => parameterName(owner, parameter)),
  };
}

/**
 * The element's `camunda:connector` (the IL's `Connector`), `null` without one: its `connectorId` text, trimmed as CIB
 * trims it, empty when absent, which CIB refuses at deployment, and the parameters of its own `camunda:inputOutput`,
 * each direction in document order (`ConnectorParseListener.java:66-79`). CIB reads the first block only
 * (`findCamundaExtensionElement`); admission refuses every connector (`work.service.connector`,
 * `throw.message.connector`), so the first is all the IL carries.
 */
export function connectorOf(ctx: ReadContext, element: ElementRecord): KernelJson | null {
  const block = ctx.extensions(element, "connector")[0];
  if (block === undefined) return null;
  const children = asElementArray(block.$children) ?? [];
  const child = (localName: string): ElementRecord | undefined => children.find((each) => String(each.$type).endsWith(`:${localName}`));
  const idElement = child("connectorId");
  const parameters = asElementArray(child("inputOutput")?.$children) ?? [];
  const named = (localName: string): ElementRecord[] => parameters.filter((parameter) => String(parameter.$type).endsWith(`:${localName}`));
  const owner = optionalId(element);
  return {
    id: idElement !== undefined && typeof idElement.$body === "string" ? javaTrim(idElement.$body) : "",
    inputs: direction(ctx, owner, named("inputParameter")),
    outputs: direction(ctx, owner, named("outputParameter")),
  };
}

/** `source.schema` requires the `targetRef` and `source.reference` resolves it, so it names an item (`itemName`). */
function associationTarget(association: ElementRecord): string {
  return itemName(association.targetRef as ElementRecord);
}

/**
 * How one association's source value is read: its transformation when given, otherwise a read of its one source; with
 * neither, its value is undefined (BPMN 2.0.2 §10.4.2) and carried as an `unsourced` unread expression.
 */
function associationValue(ctx: ReadContext, association: ElementRecord, sources: readonly string[]): KernelJson {
  const transformation = association.transformation as ElementRecord | undefined;
  if (transformation !== undefined) {
    return foreign(text(transformation, "language") ?? ctx.expressionLanguage ?? defaultExpressionLanguage,
      text(transformation, "body") ?? "");
  }
  const [only, ...others] = sources;
  return only !== undefined && others.length === 0 ? variable(only) : unread("unsourced");
}

const elementId = (source: ElementRecord): string => String(source.id);
/** A catch Event's DataOutput is the payload part the Message delivers under its name. */
const eventOutputName = (source: ElementRecord): string => text(source, "name") ?? elementId(source);

/** A Data Association written to `target`, its `sourceRef` items named by `sourceName`. */
export function associationMapping(ctx: ReadContext, association: ElementRecord, target: string,
  sourceName: (source: ElementRecord) => string): KernelJson {
  const sources = list(association, "sourceRef").map(sourceName);
  return mapping(target, associationValue(ctx, association, sources), MappingSyntax.DataAssociation, sources);
}

/** What one association reads, its `sourceRef` items named as their items (`itemName`): `associationValue`. */
export const associationRead = (ctx: ReadContext, association: ElementRecord): KernelJson =>
  associationValue(ctx, association, list(association, "sourceRef").map(itemName));

export const associationMappings = (ctx: ReadContext, associations: ReadonlyArray<ElementRecord>): KernelJson[] =>
  associations.map((association) => associationMapping(ctx, association, associationTarget(association), itemName));

export const eventOutputs = (ctx: ReadContext, element: ElementRecord): KernelJson[] =>
  list(element, "dataOutputAssociations").map((association) =>
    associationMapping(ctx, association, associationTarget(association), eventOutputName));

/**
 * The `ItemRef` of the ItemDefinition `key` references on `owner`, `null` when it references none: its identifier and
 * its `isCollection`, which `bpmn-moddle` reads as `false` when absent (BPMN 2.0.2 Table 8.47).
 */
export function itemReference(owner: ElementRecord, key: string): KernelJson {
  const item = reference(owner, key, "bpmn:ItemDefinition");
  return item === null ? null : { id: requireId(item), isCollection: item.isCollection === true };
}

/**
 * An ItemAwareElement's `ItemDecl` (BPMN 2.0.2 §10.4.1): its identifier, its name, its `itemSubjectRef` ItemDefinition
 * and its own `isCollection`, which a Property does not have (`Semantic.xsd`, `tProperty`).
 */
export const itemDecl = (element: ElementRecord): KernelJson => ({
  id: requireId(element),
  name: text(element, "name"),
  itemRef: itemReference(element, "itemSubjectRef"),
  collection: element.$type === "bpmn:Property" ? null : element.isCollection === true,
  unboundReference: false,
  unassociated: false,
  dataStore: null,
});

/**
 * The Data Inputs of an Activity's `ioSpecification` that no Data Association targets and its loop's
 * `loopDataInputRef` does not name, and the Data Outputs no Data Association reads and its `loopDataOutputRef` does not
 * name (`ItemDecl.unassociated`): BPMN 2.0.2 §10.4.2 fills an input only through its associations and copies an output
 * only through them. A Receive Task's Data Outputs stay on its record (`ReceiveWork.dataOutputs`).
 */
function unassociatedData(ctx: ReadContext, activity: ElementRecord): ReadonlySet<ElementRecord> {
  const specification = asElement(activity.ioSpecification) ?? {};
  const loop = asElement(activity.loopCharacteristics) ?? {};
  const targets = [...ctx.dataInputAssociations(activity).map((association) => association.targetRef), loop.loopDataInputRef];
  const sources = [...ctx.dataOutputAssociations(activity).flatMap((association) => list(association, "sourceRef")), loop.loopDataOutputRef];
  return new Set([...list(specification, "dataInputs").filter((input) => !targets.includes(input)),
    ...list(specification, "dataOutputs").filter((output) => !sources.includes(output))]);
}

/** An unbound Data Object Reference declared in its own name (`itemName`); it has no `isCollection` of its own. */
const unboundDecl = (element: ElementRecord): KernelJson => ({
  ...(itemDecl(element) as Readonly<Record<string, KernelJson>>), collection: null, unboundReference: true,
});

/**
 * A Data Store or Data Store Reference declared in its own name (`itemName`) with the Data Store it stands for
 * (`dataStoreOf`); neither has an `isCollection` (`Semantic.xsd`, `tDataStore`, `tDataStoreReference`).
 */
const storeDecl = (element: ElementRecord): KernelJson => ({
  ...(itemDecl(element) as Readonly<Record<string, KernelJson>>), collection: null, dataStore: dataStoreOf(element),
});

/** The ids of `items`; one without an id is the end of no association. */
const idsOf = (items: ReadonlyArray<ElementRecord>): string[] => items.map(optionalId).filter((id) => id !== null);

/** The Data Inputs or Data Outputs an element's `ioSpecification` declares, by id. */
const parameterIds = (element: ElementRecord, key: "dataInputs" | "dataOutputs"): string[] =>
  idsOf(list(asElement(element.ioSpecification) ?? {}, key));

/** The items a flow node holds itself, `null` for one that is no Activity: only a Sub-Process holds Data Objects. */
function ownItems({ element, kind }: ModelNode): string[] | null {
  const loop = asElement(element.loopCharacteristics);
  const declared = (): string[] => [...parameterIds(element, "dataInputs"), ...parameterIds(element, "dataOutputs"),
    ...idsOf([asElement(loop?.inputDataItem), asElement(loop?.outputDataItem)].filter((item) => item !== undefined))];
  switch (kind) {
    case FlowElementKind.Task:
    case FlowElementKind.ManualTask:
    case FlowElementKind.UserTask:
    case FlowElementKind.ServiceTask:
    case FlowElementKind.SendTask:
    case FlowElementKind.ReceiveTask:
    case FlowElementKind.ScriptTask:
    case FlowElementKind.BusinessRuleTask:
    case FlowElementKind.CallActivity:
      return [...declared(), ...idsOf(list(element, "properties"))];
    case FlowElementKind.SubProcess:
    case FlowElementKind.Transaction:
      return [...declared(), ...containerItems(element)];
    case FlowElementKind.StartEvent:
    case FlowElementKind.EndEvent:
    case FlowElementKind.IntermediateCatchEvent:
    case FlowElementKind.IntermediateThrowEvent:
    case FlowElementKind.BoundaryEvent:
    case FlowElementKind.ExclusiveGateway:
    case FlowElementKind.InclusiveGateway:
    case FlowElementKind.ParallelGateway:
    case FlowElementKind.EventBasedGateway:
    case FlowElementKind.SequenceFlow:
    case FlowElementKind.DataDeclaration:
      return null;
  }
  return assertNever(kind);
}

/**
 * Refuses an Activity's Data Association whose own end, an input's target or an output's source, is no item of that
 * Activity (BPMN 2.0.2 §10.4.1). The kernel would copy such an association between two items of the Scope, and one whose
 * source stays absent would wait for ever. An output of a Sub-Process may also read a Data Input of a Sub-Process around
 * it, which is filled before anything inside starts.
 */
export function requireOwnAssociationEnds(ctx: ReadContext): void {
  for (const node of ctx.nodes.values()) {
    const { element, kind } = node;
    const own = ownItems(node);
    if (own === null) continue;
    const readable = [...own];
    if (kind === FlowElementKind.SubProcess || kind === FlowElementKind.Transaction) {
      for (let outer = node.parent === null ? undefined : ctx.nodes.get(node.parent); outer !== undefined;
        outer = outer.parent === null ? undefined : ctx.nodes.get(outer.parent)) {
        readable.push(...parameterIds(outer.element, "dataInputs"));
      }
    }
    const requireOwn = (items: readonly string[], end: ElementRecord, name: string): void => {
      if (items.includes(itemName(end))) return;
      throw new ReadRefusal(ReadRefusalCode.SourceDataAssociationEnd, requireId(element), `${name} ${requireId(end)} is no item of the Activity`);
    };
    for (const association of ctx.dataInputAssociations(element)) {
      requireOwn(own, association.targetRef as ElementRecord, "dataInputAssociation.targetRef");
    }
    for (const association of ctx.dataOutputAssociations(element)) {
      for (const source of list(association, "sourceRef")) requireOwn(readable, source, "dataOutputAssociation.sourceRef");
    }
  }
}

/** The item-aware elements an element's Data Associations and its loop's data references name, where `itemName` reads them. */
const namedItems = (ctx: ReadContext, element: ElementRecord): ElementRecord[] => {
  const associations = [...ctx.dataInputAssociations(element), ...ctx.dataOutputAssociations(element)];
  const loop = asElement(element.loopCharacteristics);
  return [
    ...associations.flatMap((association) => [...list(association, "sourceRef"), ...[asElement(association.targetRef)].filter((end) => end !== undefined)]),
    ...[asElement(loop?.loopDataInputRef), asElement(loop?.loopDataOutputRef)].filter((end) => end !== undefined),
  ];
};

/**
 * The ItemAwareElements a process declares at any depth (`Program.declarations`): its Properties and those of its
 * Sub-Processes, its Data Objects, the Data Inputs and Outputs of its own and every Activity's `ioSpecification`, a
 * Multi-Instance loop's data items, a throw Event's Data Inputs and a None start Event's Data Outputs. A Receive Task's
 * and a triggered catch Event's Data Outputs are left to their records (`ReceiveWork.dataOutputs`,
 * `Subscription.dataOutputs`), which carry them. A Data Object Reference without its Data Object that a Data
 * Association end or a loop's data reference names is declared in its own name as unbound, which `itemName` gives it,
 * a Data Store or Data Store Reference such an end names in its own name with its Data Store (`storeDecl`), and an
 * Activity's Data Input or Output no association or loop reference binds is marked so (`unassociatedData`).
 */
export function processDeclarations(ctx: ReadContext, process: ElementRecord): KernelJson[] {
  const found: ElementRecord[] = [];
  const unbound = new Map<string, ElementRecord>();
  const stores = new Map<string, ElementRecord>();
  const unassociated = new Set<ElementRecord>();
  const specification = (owner: ElementRecord, outputs: boolean): void => {
    const io = asElement(owner.ioSpecification) ?? {};
    found.push(...list(io, "dataInputs"), ...(outputs ? list(io, "dataOutputs") : []));
  };
  const container = (owner: ElementRecord): void => {
    found.push(...list(owner, "properties"));
    for (const element of list(owner, "flowElements")) {
      const type = String(element.$type);
      if (type === "bpmn:DataObject") found.push(element);
      for (const named of namedItems(ctx, element)) {
        if (isUnboundReference(named)) unbound.set(requireId(named), named);
        if (dataStoreOf(named) !== null) stores.set(requireId(named), named);
      }
      if (element.ioSpecification !== undefined) specification(element, type !== "bpmn:ReceiveTask");
      if (element.ioSpecification !== undefined && type !== "bpmn:ReceiveTask") for (const item of unassociatedData(ctx, element)) unassociated.add(item);
      const loop = asElement(element.loopCharacteristics);
      if (loop !== undefined) found.push(...[asElement(loop.inputDataItem), asElement(loop.outputDataItem)].filter((item) => item !== undefined));
      if (type === "bpmn:IntermediateThrowEvent" || type === "bpmn:EndEvent") found.push(...list(element, "dataInputs"));
      if (type === "bpmn:StartEvent" && list(element, "eventDefinitions").length === 0 &&
        list(element, "eventDefinitionRef").length === 0) found.push(...list(element, "dataOutputs"));
      if (element.flowElements !== undefined) container(element);
    }
  };
  specification(process, true);
  container(process);
  const declared = (element: ElementRecord): KernelJson =>
    unassociated.has(element) ? { ...(itemDecl(element) as Readonly<Record<string, KernelJson>>), unassociated: true } : itemDecl(element);
  return [...found.map((element) => [element, declared(element)] as const),
    ...[...unbound.values()].map((element) => [element, unboundDecl(element)] as const),
    ...[...stores.values()].map((element) => [element, storeDecl(element)] as const)]
    .sort(([left], [right]) => compareIds(requireId(left), requireId(right))).map(([, decl]) => decl);
}

export const eventInputs = (ctx: ReadContext, element: ElementRecord): KernelJson[] =>
  associationMappings(ctx, list(element, "dataInputAssociations"));

export const associationSourceId = (association: ElementRecord): string | null => {
  const source = list(association, "sourceRef")[0];
  return source === undefined ? null : optionalId(source);
};

export const associationTargetId = (association: ElementRecord): string | null => {
  const target = association.targetRef as ElementRecord | undefined;
  return target === undefined ? null : optionalId(target);
};

/** The item an association writes (`itemName`), `null` without a target. */
export const associationTargetItem = (association: ElementRecord): string | null => {
  const target = association.targetRef as ElementRecord | undefined;
  return target === undefined ? null : itemName(target);
};

/** The text of a CIB business key: a value expression when it carries an expression marker, else a string literal. */
export const businessKeyExpression = (source: string): KernelJson =>
  expressionMarkerPattern.test(source) ? valueExpression(source) : stringLiteral(source);

export type VariableCopies = Readonly<{
  /**
   * The copy list (`Kernel.VariableCopy`) in document order: each value copy, and each `variables="all"` entry with its
   * own `local` flag, repeated entries kept, as CIB applies them (`BpmnParse.java:4070-4093`, `CallableElement.java:127-135`).
   */
  copies: KernelJson[];
  /** Each nonempty `businessKey` entry in document order; CIB keeps the last (`BpmnParse.java:4078-4083`). */
  businessKeys: KernelJson[];
}>;

/** A value copy in a copy list. */
export const valueCopy = (mapping: KernelJson): KernelJson => ctor("copy", { mapping });

/** CIB `camunda:in`/`camunda:out` copies (`BpmnParse#parseInputParameter`, `#parseCallableElementProvider`). */
export function variableCopies(element: ElementRecord, entries: ReadonlyArray<ElementRecord>): VariableCopies {
  const copies: KernelJson[] = [];
  const businessKeys: KernelJson[] = [];
  for (const entry of entries) {
    if (entry.variables === "all") {
      copies.push(ctor("allVariables", { scopeLocal: entry.local === "true" }));
    } else if (typeof entry.businessKey === "string" && entry.businessKey.length > 0) {
      // An empty one is an ordinary copy to CIB, which reads it for its source and target (`BpmnParse.java:4080-4086`).
      businessKeys.push(businessKeyExpression(entry.businessKey));
    } else if (typeof entry.target === "string") {
      // A `sourceExpression` fails on an absent name like any CIB expression (`ElValueProvider`); a `source` copy reads
      // null (CIB-EXT-0021). CIB reads `source` whenever it is present, the expression only without it
      // (`BpmnParse.java:4136-4160`); an empty one is carried as written for admission (CIB-LIM-0074). A copy with
      // neither has no source, which CIB refuses at deployment (`:4165-4167`) and no profile gives a meaning. A `local`
      // copy is carried as `scopeLocal` for admission to refuse.
      const local = entry.local === "true";
      if (typeof entry.source === "string") {
        copies.push(valueCopy(mapping(entry.target, variable(entry.source), MappingSyntax.CallVariable, [], local)));
      } else if (typeof entry.sourceExpression === "string") {
        copies.push(valueCopy(mapping(entry.target, valueExpression(entry.sourceExpression), MappingSyntax.IoParameter, [], local)));
      } else {
        throw new ReadRefusal(ReadRefusalCode.UnknownAttributeValue, optionalId(element), "camunda variable copy without a source");
      }
    } else {
      throw new ReadRefusal(ReadRefusalCode.UnknownAttributeValue, optionalId(element), "camunda variable copy without a target");
    }
  }
  return { copies, businessKeys };
}
