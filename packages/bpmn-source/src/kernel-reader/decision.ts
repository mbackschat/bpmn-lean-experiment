/**
 * Reads one DMN resource a program carries to the kernel IL's `DecisionResource` (`Kernel.IL.Types.Decision`), through
 * the project-authored DMN 1.3 moddle descriptor of the decision subset passed to `BpmnModdle` as an extra package, so
 * no parser dependency is added ([decision semantics](../../../../docs/kernel/semantics/DECISION-SEMANTICS-SPEC.md#parser-and-source-binding)).
 * Like the BPMN reader it chooses no semantics: every DMN element outside the descriptor is a parser warning and every
 * undeclared attribute is unknown, both refused. What the descriptor declares and the IL has no field for has no part in a
 * decision's result: the diagram, the editor's own attributes, captions, comments, input data and knowledge sources. Lists of
 * allowed values have one in DMN and none in CIB, so only a profile that selects decision tables skips them, with a notice
 * (CIB-LIM-0216). In what the program carries, a violation of the DMN 1.3 XSD's required attributes, enumerations and
 * cardinalities, which CIB refuses at deployment (`DmnParser.java:56`), is refused as `decision.schema`; what is skipped is
 * not checked beyond a repeated single child (CIB-EXT-0032). A
 * resource in another DMN namespace is kept with its namespace alone, which admission refuses whole (`decision.namespace`).
 */
import { BpmnModdle } from "bpmn-moddle";

import { asElement, asElementArray, localNameOf, readNamespaceUriForPrefix } from "../moddle-graph.js";
import type { ElementRecord } from "../moddle-graph.js";
import { tagsOf } from "../opaque-rendering-retention.js";
import { readMessage, withDeadline } from "../moddle-adapter.js";
import dmnModdle from "./dmn-1.3-moddle.json" with { type: "json" };
import { requireDepth } from "./depth.js";
import { inputEntry, inputExpression, outputEntry } from "./feel.js";
import { historyTimeToLiveAccepted } from "./history-time-to-live.js";
import { ReadRefusal, ReadRefusalCode, shortened } from "./model.js";
import { declaredSourceEncoding, decodeUtf8, sha256Of } from "./source.js";
import type { DecisionSource, KernelSource } from "./source.js";
import { ctor, modelerNamespace } from "./wire.js";
import type { KernelJson, KernelProfileOptions } from "./wire.js";

/** CIB's extension namespace in a DMN file (`DmnModelConstants.java:58`), another than in a BPMN file. */
const camundaDmnNamespace = "http://camunda.org/schema/1.0/dmn";
/** The namespaces of the table editor's own attributes and elements: widths and positions. */
const layoutNamespaces: ReadonlySet<unknown> = new Set(["http://bpmn.io/schema/dmn/biodi/1.0", "http://bpmn.io/schema/dmn/biodi/2.0"]);
const diagramNamespace = "https://www.omg.org/spec/DMN/20191111/DMNDI/";

const schemaInstanceNamespace = "http://www.w3.org/2001/XMLSchema-instance";

type ReadContext = Readonly<{ definitions: ElementRecord; options: KernelProfileOptions; refusedTimesToLive: string[] }>;

const hitPolicies: ReadonlyMap<string, string> = new Map([
  ["UNIQUE", "unique"], ["FIRST", "first"], ["ANY", "any"], ["RULE ORDER", "ruleOrder"], ["COLLECT", "collect"],
  ["PRIORITY", "priority"], ["OUTPUT ORDER", "outputOrder"],
]);
const aggregators: ReadonlyMap<string, string> = new Map([["SUM", "sum"], ["MIN", "min"], ["MAX", "max"], ["COUNT", "count"]]);
/** The `typeRef` names CIB registers a transformer for (`DefaultDataTypeTransformerRegistry.java:41-49`). */
const typeRefs: ReadonlySet<string> = new Set(["string", "integer", "boolean", "long", "double", "date"]);

const schema = (element: ElementRecord | undefined, evidence: string): never => {
  throw new ReadRefusal(ReadRefusalCode.DecisionSchema, typeof element?.id === "string" && element.id !== "" ? element.id : null, evidence);
};

/** The one value of a property, `undefined` without any; `requireSingle` has refused a second child of one name. */
const single = (element: ElementRecord, key: string): unknown => {
  const value = element[key];
  return Array.isArray(value) ? value[0] : value;
};
const textOf = (element: ElementRecord, key: string): string | null => {
  const value = single(element, key);
  return typeof value === "string" ? value : null;
};
/** An attribute's value; CIB's model reads an empty one as absent (`DomElementImpl.java:210-227`), an element's text not. */
const attributeOf = (element: ElementRecord, key: string): string | null => textOf(element, key) || null;
const childOf = (element: ElementRecord, key: string): ElementRecord | undefined => asElement(single(element, key));
const children = (element: ElementRecord, key: string): readonly ElementRecord[] => asElementArray(element[key]) ?? [];
const requiredId = (element: ElementRecord, what: string): string => attributeOf(element, "id") ?? schema(element, `${what} without an id`);

/** Puts `place` before the evidence of every refusal `read` throws, so that it names the file, the decision and the rule. */
function inside<T>(place: string | null, read: () => T): T {
  try {
    return read();
  } catch (error: unknown) {
    throw place !== null && error instanceof ReadRefusal ? new ReadRefusal(error.code, error.element, `${place}: ${error.evidence}`) : error;
  }
}

/** What a user finds an element by, `null` for one its decision or rule already places. */
function placeOf(element: ElementRecord, index: number): string | null {
  const written = attributeOf(element, "id");
  const id = written === null ? null : shortened(written);
  switch (element.$type) {
    case "dmn:Decision":
      return `decision ${id === null ? index + 1 : `"${id}"`}`;
    case "dmn:DecisionRule":
      return `rule ${index + 1}${id === null ? "" : ` (${id})`}`;
    default:
      return null;
  }
}

/** The namespace of the document's root `definitions` element, `null` when the root is not one. */
function rootNamespace(xml: string): string | null {
  const [first] = tagsOf(xml);
  if (first === undefined || first.end === null) return null;
  const tag = xml.slice(first.start, first.end + 1);
  const root = /^<(?:([^\s/>:]+):)?definitions(?=[\s/>])/u.exec(tag);
  if (root === null) return null;
  const declaration = root[1] === undefined ? "xmlns" : `xmlns:${root[1]}`;
  for (const [, name, double, single] of tag.matchAll(/\s([^\s=]+)\s*=\s*(?:"([^"]*)"|'([^']*)')/gu)) {
    if (name === declaration) return double ?? single ?? null;
  }
  return null;
}

/** The attributes of a decision in CIB's DMN namespace that `options` gives a meaning. */
const readsCamundaAttribute = (options: KernelProfileOptions, localName: string): boolean =>
  (localName === "historyTimeToLive" && options.relations.includes("CIB-AGR-0034")) ||
  (localName === "versionTag" && options.businessRuleTask === "decisionTable");

/** The attribute `localName` of a decision in CIB's DMN namespace, `null` when it is absent or empty or the profile selects no reading. */
function camundaAttribute(ctx: ReadContext, element: ElementRecord, localName: string): string | null {
  if (!readsCamundaAttribute(ctx.options, localName)) return null;
  const name = Object.keys(asElement(element.$attrs) ?? {}).find((candidate) =>
    localNameOf(candidate) === localName && attributeNamespaceOf(ctx, element, candidate) === camundaDmnNamespace);
  return name === undefined ? null : attributeOf(asElement(element.$attrs)!, name);
}

const attributeNamespaceOf = (ctx: ReadContext, element: ElementRecord, name: string): unknown =>
  name.includes(":") ? readNamespaceUriForPrefix(element, ctx.definitions, name.slice(0, name.indexOf(":"))) : null;

/**
 * Whether an attribute of the definitions tells a validator where the schema lies. moddle names it `xsi:schemaLocation` whatever
 * prefix the file binds to that namespace, and also where the file binds none, which is no well-formed XML.
 */
const isSchemaLocation = (ctx: ReadContext, name: string): boolean => name === "xsi:schemaLocation" &&
  Object.entries(asElement(ctx.definitions.$attrs) ?? {}).some(([key, uri]) => key.startsWith("xmlns:") && uri === schemaInstanceNamespace);

/** An element of a foreign namespace: the diagram beside the decisions, the editor's layout among extension elements. */
function requireForeign(parent: ElementRecord, element: ElementRecord): void {
  const namespace = asElement(asElement(element.$descriptor)?.ns)?.uri;
  const extension = parent.$type === "dmn:ExtensionElements";
  if (extension ? layoutNamespaces.has(namespace) : namespace === diagramNamespace) return;
  throw new ReadRefusal(extension ? ReadRefusalCode.UnknownExtension : ReadRefusalCode.UnknownElement, textOf(parent, "id"),
    `${String(element.$type)} of ${String(namespace)}`);
}

/**
 * moddle reads a repeated single child as its last one, without a warning. So the descriptor declares each as a list marked
 * `atMostOne`, and a second one is refused here, as the XSD does.
 */
function requireSingle(element: ElementRecord): void {
  for (const property of asElementArray(asElement(element.$descriptor)?.properties) ?? []) {
    const name = localNameOf(String(property.name));
    const values = element[name];
    if (property.atMostOne === true && Array.isArray(values) && values.length > 1) {
      schema(element, `${String(element.$type)} with ${values.length} ${name}, at most one is allowed`);
    }
  }
}

/** Every DMN element of the tree: nothing outside the descriptor but namespace declarations, the diagram and the editor's own. */
function requireDeclared(ctx: ReadContext, element: ElementRecord): void {
  requireSingle(element);
  for (const [name, value] of Object.entries(asElement(element.$attrs) ?? {})) {
    if (name === "xmlns" || name.startsWith("xmlns:")) continue;
    const namespace = attributeNamespaceOf(ctx, element, name);
    if (layoutNamespaces.has(namespace) || namespace === modelerNamespace) continue;
    if (element === ctx.definitions && isSchemaLocation(ctx, name)) continue;
    if (namespace === camundaDmnNamespace && (value === "" ? ctx.options.businessRuleTask === "decisionTable"
      : element.$type === "dmn:Decision" && readsCamundaAttribute(ctx.options, localNameOf(name)))) continue;
    throw new ReadRefusal(ReadRefusalCode.UnknownAttribute, textOf(element, "id"), `${name} of ${String(namespace)}`);
  }
  for (const [key, value] of Object.entries(element)) {
    if (key.startsWith("$")) continue;
    for (const [index, child] of (asElementArray(value) ?? (asElement(value) === undefined ? [] : [asElement(value)!])).entries()) {
      if (asElement(child.$descriptor)?.isGeneric === true) requireForeign(element, child);
      else if (typeof child.$type === "string") inside(placeOf(child, index), () => requireDeclared(ctx, child));
    }
  }
}

function typeRef(value: string | null): KernelJson {
  if (value === null) return null;
  return typeRefs.has(value) ? value : ctor("foreign", { name: value });
}

/** What a column states beyond its name and type: a list of allowed values and, on an output, the value without a matching rule. */
function requireReadColumn(ctx: ReadContext, column: ElementRecord): void {
  const listed = childOf(column, "inputValues") !== undefined ? "inputValues" : childOf(column, "outputValues") !== undefined ? "outputValues" : null;
  if (listed !== null && ctx.options.businessRuleTask !== "decisionTable") {
    throw new ReadRefusal(ReadRefusalCode.UnknownElement, textOf(column, "id"), `${listed}, a list of allowed values`);
  }
  if (childOf(column, "defaultOutputEntry") !== undefined) {
    throw new ReadRefusal(ReadRefusalCode.SourceDefaultOutputEntry, textOf(column, "id"),
      `output ${textOf(column, "id") ?? ""} states a default output for the case that no rule matches; CIB ignores it, so deleting it keeps CIB's result`);
  }
}

function table(ctx: ReadContext, element: ElementRecord): KernelJson {
  // Neither enumeration has an empty value, so the schema refuses one before CIB's model reads it.
  const declaredPolicy = textOf(element, "hitPolicy") ?? "UNIQUE";
  const hitPolicy = hitPolicies.get(declaredPolicy) ?? schema(element, `hitPolicy ${declaredPolicy}`);
  const declaredAggregation = textOf(element, "aggregation");
  const aggregation = declaredAggregation === null ? null
    : aggregators.get(declaredAggregation) ?? schema(element, `aggregation ${declaredAggregation}`);
  const outputs = children(element, "output");
  if (outputs.length === 0) schema(element, "a decision table without an output");
  for (const [what, columns] of [["input", children(element, "input")], ["output", outputs]] as const) {
    for (const [index, column] of columns.entries()) {
      requiredId(column, `${what} ${index + 1}`);
      requireReadColumn(ctx, column);
    }
  }
  return {
    hitPolicy,
    aggregation,
    inputs: children(element, "input").map((input) => {
      const expression = childOf(input, "inputExpression") ?? schema(input, "an input without an inputExpression");
      return {
        expression: inputExpression(textOf(expression, "text") ?? "", attributeOf(expression, "expressionLanguage")),
        typeRef: typeRef(attributeOf(expression, "typeRef")),
      };
    }),
    outputs: outputs.map((output) => ({ name: attributeOf(output, "name"), typeRef: typeRef(attributeOf(output, "typeRef")) })),
    rules: children(element, "rule").map((rule, index) => inside(placeOf(rule, index), () => {
      const id = requiredId(rule, "a rule");
      const results = children(rule, "outputEntry");
      if (results.length === 0) schema(rule, "a rule without an outputEntry");
      return {
        id,
        inputs: children(rule, "inputEntry").map((entry) =>
          inputEntry(textOf(entry, "text") ?? schema(entry, "an inputEntry without text"), attributeOf(entry, "expressionLanguage"))),
        outputs: results.map((entry) => outputEntry(textOf(entry, "text") ?? "", attributeOf(entry, "expressionLanguage"))),
      };
    })),
  };
}

/**
 * A literal-expression decision as CIB transforms it (`DefaultDmnTransform.java:420-435`): the decision's `variable`,
 * which names and converts its result, and the expression's language and text; the expression's own `typeRef` CIB does
 * not read for the decision, so it stays unread.
 */
function literalDecision(decision: ElementRecord, expression: ElementRecord): KernelJson {
  const variable = childOf(decision, "variable");
  return ctor("literalExpression", { value: {
    variable: variable === undefined ? null : { name: attributeOf(variable, "name"), typeRef: typeRef(attributeOf(variable, "typeRef")) },
    language: attributeOf(expression, "expressionLanguage"),
    text: textOf(expression, "text") ?? "",
  } });
}

/**
 * A decision's logic: a decision table, a literal expression, or the element it is instead (`none`). CIB reads a
 * decision's `variable` only beside a literal expression, so beside a table it is refused as unread.
 */
function logic(ctx: ReadContext, decision: ElementRecord): KernelJson {
  const element = childOf(decision, "decisionLogic");
  if (element?.$type !== "dmn:LiteralExpression" && childOf(decision, "variable") !== undefined) {
    throw new ReadRefusal(ReadRefusalCode.UnknownElement, textOf(decision, "id"), "variable, which CIB reads only beside a literal expression");
  }
  switch (element?.$type) {
    case "dmn:DecisionTable":
      return ctor("table", { value: table(ctx, element!) });
    case "dmn:LiteralExpression":
      return literalDecision(decision, element!);
    default:
      return ctor("foreign", { element: "none" });
  }
}

/** The decision an information requirement names, none when it names input data, which has no part in a table's result. */
function requiredDecision(requirement: ElementRecord): string[] {
  const [decision, input] = [childOf(requirement, "requiredDecision"), childOf(requirement, "requiredInput")];
  if ((decision === undefined) === (input === undefined)) schema(requirement, "an informationRequirement without exactly one requirement");
  return decision === undefined ? [] : [textOf(decision, "href") ?? ""];
}

function decision(ctx: ReadContext, element: ElementRecord): KernelJson {
  // CIB keys a decision definition by its id (`DmnDecisionImpl#getKey`); the XSD requires a name, which may be empty.
  const id = requiredId(element, "a decision");
  if (textOf(element, "name") === null) schema(element, "a decision without a name");
  const historyTimeToLive = camundaAttribute(ctx, element, "historyTimeToLive");
  // CIB checks it on every decision of a deployed file, named by a task or not (`DecisionDefinitionHandler.java:49`).
  if (historyTimeToLive !== null && !historyTimeToLiveAccepted(historyTimeToLive)) {
    ctx.refusedTimesToLive.push(`decision "${shortened(id)}": historyTimeToLive "${shortened(historyTimeToLive)}"`);
  }
  // The version is a population's to stamp.
  return { id, logic: logic(ctx, element), requires: children(element, "informationRequirement").flatMap(requiredDecision), version: null,
    versionTag: camundaAttribute(ctx, element, "versionTag") };
}

type DecisionFile = Readonly<{
  resource: KernelJson;
  definitionsId: string | null;
  /** The decisions whose `camunda:historyTimeToLive` CIB refuses, each with its value. */
  refusedTimesToLive: readonly string[];
  /** Its decisions by id, each with the first column that states a list of allowed values. */
  decisions: ReadonlyArray<Readonly<{ id: string; listed: string | null }>>;
}>;

/** The first input or output of a decision's table that states a list of allowed values. */
function listedColumn(element: ElementRecord): string | null {
  const logic = childOf(element, "decisionLogic") ?? {};
  const column = [...children(logic, "input"), ...children(logic, "output")]
    .find((candidate) => childOf(candidate, "inputValues") !== undefined || childOf(candidate, "outputValues") !== undefined);
  return column === undefined ? null : textOf(column, "id");
}

/** Reads one DMN resource; a source the reader cannot read faithfully is refused with a `ReadRefusal`. */
async function readDecisionFile(source: DecisionSource, limits: KernelSource["limits"], options: KernelProfileOptions): Promise<DecisionFile> {
  if (source.bytes.byteLength > limits.maxBytes) {
    throw new ReadRefusal(ReadRefusalCode.SourceTooLarge, null, `${source.bytes.byteLength} bytes`);
  }
  const sha256 = await sha256Of(source.bytes);
  if (sha256 !== source.sha256) throw new ReadRefusal(ReadRefusalCode.SourceIdentityMismatch, null, `captured ${sha256}`);
  const encoding = declaredSourceEncoding(source.bytes);
  if (encoding !== null && !/^utf-?8$/iu.test(encoding)) throw new ReadRefusal(ReadRefusalCode.SourceEncoding, null, encoding);
  const xml = decodeUtf8(source.bytes);
  if (/<\s*!DOCTYPE\b/iu.test(xml)) throw new ReadRefusal(ReadRefusalCode.SourceDoctype, null, "DOCTYPE present");
  requireDepth(xml);
  const namespace = rootNamespace(xml);
  if (namespace === null) throw new ReadRefusal(ReadRefusalCode.ParserFailure, null, "no DMN definitions root");
  if (namespace !== dmnModdle.uri) {
    return { resource: { sourceSha256: sha256, namespace, expressionLanguage: null, decisions: [], deployment: null, tenant: null },
      definitionsId: null, refusedTimesToLive: [], decisions: [] };
  }
  let imported: unknown;
  try {
    imported = await withDeadline(() => new BpmnModdle({ dmn: dmnModdle }).fromXML(xml, "dmn:Definitions"),
      limits.parserDeadlineMs, "DMN import");
  } catch (error: unknown) {
    throw new ReadRefusal(ReadRefusalCode.ParserFailure, null, error instanceof Error ? error.message : "DMN import failed");
  }
  const result = asElement(imported);
  const definitions = asElement(result?.rootElement);
  if (definitions === undefined) throw new ReadRefusal(ReadRefusalCode.ParserFailure, null, "no root element");
  for (const warning of asElementArray(result?.warnings) ?? []) {
    throw new ReadRefusal(ReadRefusalCode.ParserWarning, null, readMessage(warning, "DMN import warning"));
  }
  const ctx: ReadContext = { definitions, options, refusedTimesToLive: [] };
  requireDeclared(ctx, definitions);
  if (textOf(definitions, "name") === null || textOf(definitions, "namespace") === null) {
    schema(definitions, "definitions without a name or namespace");
  }
  const definitionsId = requiredId(definitions, "definitions");
  const elements = children(definitions, "drgElement").filter((element) => element.$type === "dmn:Decision");
  const decisions = elements.map((element, index) => inside(placeOf(element, index), () => decision(ctx, element)));
  return {
    resource: { sourceSha256: sha256, namespace, expressionLanguage: attributeOf(definitions, "expressionLanguage"), decisions, deployment: null, tenant: null },
    definitionsId,
    refusedTimesToLive: ctx.refusedTimesToLive,
    decisions: elements.map((element) => ({ id: textOf(element, "id")!, listed: listedColumn(element) })),
  };
}

/** The longest text a file is refused with: a parser's message and a schema's quote what the file holds. */
const longestEvidence = 1_000;

/**
 * The DMN resources deployed with a source, in the order they are bound, and per decision the first column whose list of
 * allowed values the program does not carry. The first resource refused refuses the source. Two files with one `definitions`
 * id are refused where each holds more than one decision: CIB then stores the file as a definition of its own under that id
 * and refuses the second (`DecisionRequirementsDefinitionDeployer.java`, `isDecisionRequirementsDefinitionPersistable`). No
 * refusal names an element beside its evidence, since a caller looks an element up in the BPMN source.
 */
export async function readDecisionResources(source: KernelSource, options: KernelProfileOptions):
  Promise<Readonly<{ resources: KernelJson[]; listed: ReadonlyMap<string, string>; refusedTimesToLive: Readonly<{ file: string; evidence: string }>[] }>> {
  const resources: KernelJson[] = [];
  const listed = new Map<string, string>();
  const refusedTimesToLive: Readonly<{ file: string; evidence: string }>[] = [];
  const requirementsDefinitions = new Map<string, string>();
  for (const file of source.decisions ?? []) {
    const read = await readDecisionFile(file, source.limits, options).catch((error: unknown) => {
      if (!(error instanceof ReadRefusal)) throw error;
      const evidence = shortened(error.evidence, longestEvidence);
      const element = error.element === null ? null : shortened(error.element);
      throw new ReadRefusal(error.code, null, `${shortened(file.name)}: ${evidence}${element === null || evidence.includes(element) ? "" : ` (${element})`}`);
    });
    refusedTimesToLive.push(...read.refusedTimesToLive.map((evidence) => ({ file: file.name, evidence })));
    if (read.definitionsId !== null && read.decisions.length > 1) {
      const other = requirementsDefinitions.get(read.definitionsId);
      if (other !== undefined) {
        const [first, second] = other < file.name ? [other, file.name] : [file.name, other];
        throw new ReadRefusal(ReadRefusalCode.SourceDuplicateDefinitionsId, null,
          `${shortened(first)} and ${shortened(second)} both have the definitions id "${shortened(read.definitionsId)}" and more than one decision`);
      }
      requirementsDefinitions.set(read.definitionsId, file.name);
    }
    for (const { id, listed: column } of read.decisions) if (column !== null) listed.set(id, column);
    resources.push(read.resource);
  }
  return { resources, listed, refusedTimesToLive };
}
