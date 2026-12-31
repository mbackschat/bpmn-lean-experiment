/**
 * Admission of data, transcribed from `Kernel/Admission/Data.lean`: expressions, mappings, conditions, element origins
 * and the shared envelope. A refusal carries a stable code.
 *
 * Under `Evaluator.simpleBoolean` every expression the kernel reads is Simple Boolean, a literal or a variable read;
 * under `Evaluator.juel` a condition or a CIB mapping may also be a JUEL node table at the Core level
 * ([expression semantics](../../../../docs/kernel/semantics/EXPRESSION-SEMANTICS-SPEC.md#admission-at-core)).
 */
import {
  DeploymentErrors, Evaluator, ExpressionTag, InstanceCountTag, MappingDialect, MappingSourceTag, ParameterNodeTag, StructuredParameters,
  assertNever,
  elementEnvelope, elementScope, firstOf, integerLexeme, multiInstanceCounterNames, programElement, programProcessOf,
  utf8ByteSize, withinJavaInt, type Bounds, type Envelope, type Expression, type Flow, type Header, type ItemDecl, type ItemRef, type Mapping,
  type MappingSource, type MultiInstance, type ParameterNode, type ProfileOptions, type Program, type Value, ValueTag, mappingExpression,
  unreadExpressionRefusal,
  scriptSourceRefusal,
} from "../il/types.js";
import {
  JuelBinary, JuelCallTag, JuelClock, JuelDateMethod, JuelNodeTag, juelClock, juelDateArguments, juelMethodCounts,
  type JuelBinaryNode, type JuelCallNode, type JuelNode,
} from "../il/types/juel.js";
import { expressionReads } from "../il/reads.js";
import { decimalBound, digitCount, doubleNumeral } from "../il/double.js";
import { inValueDomain } from "../il/values.js";

/**
 * Which Scope items a Data Association at a site may name. `declared`: every item a Scope of the program declares
 * (`scopedItems`); `sources` and `targets`: those a source may read and a target may write there, the items of the
 * Scopes enclosing it, which BPMN 2.0.2 §10.4.1 makes visible to their contents alone; `framed`: those whose declaring
 * occurrence encloses the site wherever it runs, all but the items of a Scope enclosing a compensation handler, which
 * may run after that occurrence ended.
 */
export interface ItemAccess {
  readonly declared: readonly string[];
  readonly sources: readonly string[];
  readonly targets: readonly string[];
  readonly framed: readonly string[];
}

/**
 * What an expression's site lets it read. `counters`: the Multi-Instance counter names are variables there, inside an
 * instance under `MultiInstanceCounters.cibLocals` (CIB-INT-0018); `hidden`: instance names the site may not read,
 * which `admission/multi-instance.ts` `ownInputNames` lists for a Multi-Instance Activity's own input mappings;
 * `items`: the Scope items its Data Associations may name; `typing`: the ItemAwareElements of the site's process
 * (`Program.declarations`), and `outputs`: the Data Outputs its element's record carries, which only a Data Association
 * source names, by its name as the mappings read it.
 */
export interface Site {
  readonly counters: boolean;
  /**
   * A Multi-Instance cardinality, whose empty text CIB refuses at deployment whatever its language
   * (`BpmnParse.java:1826-1829`); the reader reads only an empty JUEL text as an empty text node.
   */
  readonly cardinality?: boolean;
  /**
   * A due date, a follow-up date, a Timer's value or the source of a mapping, which writes a variable, where `now()` and
   * `dateTime()` are read (CIB-EXT-0078).
   */
  readonly dates?: boolean;
  readonly hidden: readonly string[];
  /**
   * Names only the instances of a looping Activity hold, at that Activity's outgoing conditions, which its body evaluates
   * (`admission/multi-instance.ts` `instanceNames`).
   */
  readonly instances?: readonly string[];
  readonly items: ItemAccess;
  readonly typing?: readonly ItemDecl[];
  readonly outputs?: readonly ItemDecl[];
}

/** A site outside every instance. */
export const outsideInstances: Site = { counters: false, hidden: [], items: { declared: [], sources: [], targets: [], framed: [] } };

/**
 * Every item a Sub-Process, Transaction or Event Sub-Process of `program` declares, which exists per Scope occurrence
 * (BPMN 2.0.2 §10.4.1).
 */
export function scopedItems(program: Program): string[] {
  return program.elements.flatMap((element) => elementScope(element)?.[1].items ?? []);
}

/** The name an expression reads when it is a plain variable read. */
function variableName(expression: Expression): string[] {
  switch (expression.tag) {
    case ExpressionTag.Variable:
      return [expression.name];
    case ExpressionTag.Juel:
    case ExpressionTag.SimpleBoolean:
    case ExpressionTag.Literal:
    case ExpressionTag.Foreign:
    case ExpressionTag.Unread:
      return [];
    case ExpressionTag.Script:
      return [];
  }
  return assertNever(expression);
}

/**
 * A reference to the Scope item `name` where `accessible` lists the items it may name: one outside the declaring Scope
 * is invalid (`data.itemInaccessible`, §10.4.1); one whose declaring occurrence may have ended where it runs is the
 * restriction `data.scopedItem`.
 */
function itemReference(access: ItemAccess, accessible: readonly string[], name: string): string | null {
  if (!access.declared.includes(name)) return null;
  if (!accessible.includes(name)) return "data.itemInaccessible";
  return access.framed.includes(name) ? null : "data.scopedItem";
}

/**
 * A Data Store or Data Store Reference where an association or loop reads or writes it, whose data persists beyond the
 * Process (BPMN 2.0.2 §10.4.2), which no instance variable holds (`data.store`, a forward-compatible restriction); a
 * Data Object Reference naming no Data Object there, which no item backs (BPMN 2.0.2 Tables 10.53 and 12.21;
 * `data.objectReferenceUnbound`); an Activity's Data Input or Output no Data
 * Association or loop reference binds, whose availability §10.4.2 leaves open or which it copies nowhere
 * (`data.ioUnassociated`, a forward-compatible restriction); then an ItemAwareElement whose `isCollection` differs from
 * its ItemDefinition's, which BPMN 2.0.2 forbids (Tables 10.52, 10.59, 10.60: it "MUST have the same value as the
 * isCollection attribute of the referenced itemDefinition"); one referencing none, and a Property, which has no
 * `isCollection`, are admitted. Pinned CIB reads neither attribute.
 */
export function declaration(decl: ItemDecl): string | null {
  if (decl.dataStore !== null) return "data.store";
  if (decl.unboundReference) return "data.objectReferenceUnbound";
  if (decl.unassociated) return "data.ioUnassociated";
  if (decl.itemRef === null || decl.collection === null) return null;
  return decl.itemRef.isCollection === decl.collection ? null : "data.itemCollection";
}

/**
 * The ItemDefinition a Data Association endpoint `name` references, where the site declares it; `null` when it declares
 * none, which BPMN 2.0.2 admits (§10.4.1: an ItemAwareElement "MAY be underspecified").
 */
function declaredItem(decls: readonly ItemDecl[], name: string): ItemRef | null {
  return decls.find((decl) => decl.id === name)?.itemRef ?? null;
}

/**
 * A Data Association whose source and target reference different ItemDefinitions: BPMN 2.0.2 §10.4.1 requires "the
 * same ItemDefinition" or a transformation, whose `foreign` source `mapping` refuses anyway; without one the source is
 * the plain read of the one item `sources` names. An endpoint without an ItemDefinition is admitted, and pinned CIB
 * reads no Data Association outside a loop (CIB-LIM-0013).
 */
function associationItem(site: Site, entry: Mapping): string | null {
  if (entry.dialect !== MappingDialect.DataAssociation || sourceNames(entry).length === 0) return null;
  const typing = site.typing ?? [];
  const sourceName = entry.sources[0];
  const read = sourceName === undefined ? null : declaredItem([...(site.outputs ?? []), ...typing], sourceName);
  const written = declaredItem(typing, entry.target);
  return read === null || written === null || read.id === written.id ? null : "data.associationItem";
}

/** A Data Association's target and source checked as Scope item references. A CIB mapping names a variable, not an item. */
function scopedReference(site: Site, entry: Mapping): string | null {
  if (entry.dialect !== MappingDialect.DataAssociation) return null;
  return itemReference(site.items, site.items.targets, entry.target) ??
    firstOf(sourceNames(entry), (name) => itemReference(site.items, site.items.sources, name));
}

/** The variable a mapping's source plainly reads (`variableName`), none for a structured source. */
function sourceNames(entry: Mapping): readonly string[] {
  const body = mappingExpression(entry.source);
  return body === null ? [] : variableName(body);
}

/**
 * What the text of a mapping's source tells people: `plain`, the name whose value it passes on unchanged, `null` where it computes or is
 * fixed, and the `names` in it, of which `any` says that they are not all. Without a value for each of the `needed` no evaluation succeeds,
 * while another name can stand in a branch not taken. `sourceReads` counts a JUEL text as reading every name; an admitted one reads only
 * the names in it, because the objects that find a variable by another way, such as `execution`, are refused (`juelName`). Lean has no
 * counterpart, since nothing is admitted or run by it.
 */
export type NamesInSource = Readonly<{ plain: string | null; names: readonly string[]; any: boolean; needed: readonly string[] }>;

export function namesInSource(source: MappingSource): NamesInSource {
  switch (source.tag) {
    case MappingSourceTag.Expression:
      return namesInExpression(source.body);
    case MappingSourceTag.Structured: {
      const parts = source.nodes.flatMap((node): readonly NamesInSource[] => {
        switch (node.tag) {
          case ParameterNodeTag.Value:
            return [namesInExpression(node.body)];
          case ParameterNodeTag.List:
          case ParameterNodeTag.Several:
            return [];
          case ParameterNodeTag.Map:
            return node.entries.map((entry) => namesInExpression(entry.keyValue));
          case ParameterNodeTag.Script:
            return [{ plain: null, names: [], any: true, needed: [] }];
        }
        return assertNever(node);
      });
      return { plain: null, names: parts.flatMap(({ names }) => names), any: parts.some(({ any }) => any), needed: parts.flatMap(({ needed }) => needed) };
    }
  }
  return assertNever(source);
}

export function namesInExpression(expression: Expression): NamesInSource {
  switch (expression.tag) {
    case ExpressionTag.Variable:
      return { plain: expression.name, names: [expression.name], any: false, needed: [expression.name] };
    case ExpressionTag.Juel: {
      const stated = expression.nodes.map((node) => juelNode(outsideInstances, node));
      const visited = alwaysVisited(stated);
      const named = (among: readonly NodeReading[]): readonly string[] => among.flatMap(({ name }) => name ?? []);
      return { plain: null, names: named(stated), any: false, needed: named(stated.filter((_node, position) => visited.has(position))) };
    }
    case ExpressionTag.Literal:
    case ExpressionTag.SimpleBoolean:
    case ExpressionTag.Foreign:
    case ExpressionTag.Unread:
    case ExpressionTag.Script: {
      const { names, all } = expressionReads(expression);
      return { plain: null, names, any: all, needed: names };
    }
  }
  return assertNever(expression);
}

/** Whether the profile builds a structured source at all (`StructuredParameters`, CIB-EXT-0063). */
function structuredSelection(selected: StructuredParameters): string | null {
  switch (selected) {
    case StructuredParameters.Refused:
      return "mapping.structuredParameter";
    case StructuredParameters.Built:
      return null;
  }
  return assertNever(selected);
}

/** Outside `ioParameter` no syntax writes a structured source, so one is refused whole. */
function structuredDialect(entry: Mapping): string | null {
  return entry.dialect === MappingDialect.IoParameter ? null : "mapping.structuredParameter.dialect";
}

/**
 * A Data Association folded into a Multi-Instance loop, whose names take its first source: one with several sources or
 * none (`data.associationSources`, BPMN 2.0.2 §10.4.2) or a transformation (`mapping.expression`, as `mapping` refuses a
 * Data Association's) would be read as something it does not say.
 */
function foldedAssociation(entry: Mapping): string | null {
  const source = mappingExpression(entry.source);
  if (source === null) return structuredDialect(entry) ?? "mapping.expression";
  switch (source.tag) {
    case ExpressionTag.Variable:
      return null;
    case ExpressionTag.Unread:
      return unreadExpressionRefusal(source.form);
    case ExpressionTag.Foreign:
    case ExpressionTag.Juel:
    case ExpressionTag.SimpleBoolean:
    case ExpressionTag.Literal:
      return "mapping.expression";
    case ExpressionTag.Script:
      return scriptSourceRefusal("mapping.expression", source.source);
  }
  return assertNever(source);
}

/**
 * A Multi-Instance loop's item references: its input collection and the collection it counts are read, its output
 * collection written, each in the context enclosing the loop, which `site` describes: for a Sub-Process, BPMN 2.0.2
 * §10.3.8 makes `loopDataInputRef` and `loopDataOutputRef` collections "in the context that is visible to" it. Its
 * folded Data Associations come first (`foldedAssociation`). Without a `loopDataInputRef` the collection is
 * `camunda:collection`'s, which names a variable, not an item.
 */
function loopItems(site: Site, loop: MultiInstance): string | null {
  const counted = ((): string[] => {
    if (loop.loopDataInputRef === null) return [];
    const count = loop.count;
    switch (count.tag) {
      case InstanceCountTag.Collection:
        return variableName(count.items);
      case InstanceCountTag.Cardinality:
        return [];
      case InstanceCountTag.CountAndCollection:
        return variableName(count.items);
      case InstanceCountTag.Absent:
        return [];
    }
    return assertNever(count);
  })();
  const read = [...(loop.loopDataInputRef === null ? [] : [loop.loopDataInputRef]), ...counted];
  const written = loop.outputCollection === null ? [] : [loop.outputCollection];
  return firstOf(loop.associations, foldedAssociation) ??
    firstOf(read, (name) => itemReference(site.items, site.items.sources, name)) ??
    firstOf(written, (name) => itemReference(site.items, site.items.targets, name));
}

/**
 * A name CIB resolves before any variable, or holds only inside a Multi-Instance instance or a decision task: the
 * engine objects of `VariableScopeElResolver.java:51-90`, the loop counters, which a site inside an instance admits,
 * and a decision task's `decisionResult`.
 */
export function juelName(site: Site, name: string): string | null {
  if (site.hidden.includes(name)) return "multiInstance.ownInputReadsInstance";
  if (["execution", "task", "caseExecution", "externalTask", "authenticatedUserId"].includes(name)) {
    return "expression.juel.engineContext";
  }
  if (!site.counters && multiInstanceCounterNames.includes(name)) {
    return "expression.juel.multiInstanceCounter";
  }
  // CIB binds it only as a transient local of a decision task's execution (`DecisionEvaluationUtil.java:82`), which
  // the kernel does not carry; admission sees no expression's site owner, so the read is refused wherever it stands.
  if (name === "decisionResult") return "expression.juel.decisionResult";
  if (site.instances?.includes(name) === true) return "multiInstance.outflowReadsInstance";
  return null;
}

/**
 * An instance name a Simple Boolean, literal or variable source reads (`expressionReads`) where its site may not, as
 * `juelName` refuses it under JUEL: the restriction is the binding's (`loopReferences`), not the evaluator's.
 */
export function instanceRead(site: Site, body: Expression): string | null {
  return firstOf(expressionReads(body).names, (name) => {
    if (site.hidden.includes(name)) return "multiInstance.ownInputReadsInstance";
    return site.instances?.includes(name) === true ? "multiInstance.outflowReadsInstance" : null;
  });
}

/** The greatest of `sizes`, 0 of none; `Math.max(...sizes)` would put each of them on the stack. */
const greatest = (sizes: readonly number[]): number => sizes.reduce((most, size) => Math.max(most, size), 0);

/**
 * The most levels a node table nests, a leaf one (CIB-LIM-0210). The evaluator recurses over the table, and what a host's
 * stack holds is no answer a model may reach: on the smallest one, Node's 984 KB main thread, it holds 1,200 levels of a
 * sum (Node 26.14.0, 2026-12-27). The deepest expression of this repository's models, CIB Seven's, Camunda's and MIWG's
 * has 6.
 */
const juelDepthLimit = 200;

/**
 * The most nodes one evaluation of a table visits, a shared child as often as it is reached (CIB-LIM-0209), so that a
 * table of few nodes cannot state more work than one that writes each of them. The largest of 2,931 expressions in this
 * repository's models has 12 (2026-12-28).
 */
const juelVisitLimit = 1000;

type JuelMeasure = Readonly<{ levels: number; visits: number }>;

/**
 * A node's levels and visits from those of its children, by position in the table; every count past `juelVisitLimit` is
 * the next number, so the measure never computes with a larger one.
 */
function juelMeasure(measured: readonly JuelMeasure[], children: readonly number[]): JuelMeasure {
  let [levels, visits] = [0, 1];
  for (const index of children) {
    const child = measured[index] ?? { levels: 0, visits: 0 };
    levels = Math.max(levels, child.levels);
    visits = Math.min(juelVisitLimit + 1, visits + child.visits);
  }
  return { levels: levels + 1, visits };
}

/**
 * The first node a Core JUEL table refuses at `site`, in node order: a child that is no earlier node, then the node's own
 * refusal (`juelNode`, `chainRefusal`). A table every node of which is admitted is refused where it uses a Date as only
 * Java's own answers (`dateUse`), then where it nests deeper than `juelDepthLimit`, then where an evaluation
 * may visit more than `juelVisitLimit` nodes. Every site that admits a JUEL text reads its table through this one check.
 */
export function juelNodes(nodes: readonly JuelNode[], site: Site = outsideInstances): string | null {
  if (nodes.length === 0) return "expression.juel.malformed";
  const measured: JuelMeasure[] = [];
  const stated: NodeReading[] = [];
  for (const [at, node] of nodes.entries()) {
    const reading = juelNode(site, node);
    if (!reading.children.every((index) => Number.isInteger(index) && index >= 0 && index < at)) return "expression.juel.malformed";
    const refused = reading.refused ?? chainRefusal(stated, reading);
    if (refused !== null) return refused;
    stated.push(reading);
    measured.push(juelMeasure(measured, reading.children));
  }
  if (stated.at(-1)?.chain === true) return "expression.juel.dateTime";
  const used = dateUse(stated);
  if (used !== null) return used;
  if (measured.some(({ levels }) => levels > juelDepthLimit)) return "expression.juel.depth";
  return measured.some(({ visits }) => visits > juelVisitLimit) ? "expression.juel.visits" : null;
}

/** The language the reader gives a JUEL text outside the pinned grammar (`kernel-reader/data.ts`). */
const juelLanguage = "urn:cibseven:expression-language:juel";

/**
 * The kinds no literal has: a Date at any depth, which no text of a model spells, as CIB reads each as a String, and an
 * opaque value at any depth, whose content only its host holds (CIB-LIM-0196).
 */
function literalKind(value: Value): string | null {
  switch (value.tag) {
    case ValueTag.Date:
      return "value.date";
    case ValueTag.Opaque:
      return "value.opaque";
    case ValueTag.List:
      return firstOf(value.items, literalKind);
    case ValueTag.Map:
      return firstOf(value.entries, ([, item]) => literalKind(item));
    case ValueTag.Null:
    case ValueTag.Bool:
    case ValueTag.Int:
    case ValueTag.Decimal:
    case ValueTag.Double:
    case ValueTag.String:
    case ValueTag.StringList:
      return null;
  }
  return assertNever(value);
}

/**
 * The one check of a literal value, wherever a model states one: its kinds (`literalKind`), then the value domain under
 * `bounds` (`value.outsideDomain`, CIB-LIM-0198). A literal is static, so it is refused here; a Multi-Instance
 * collection's items reach their variables without another check (`feature/multi-instance.ts` `entryInput`).
 */
export function literal(bounds: Bounds, value: Value): string | null {
  return literalKind(value) ?? (inValueDomain(bounds, value) ? null : "value.outsideDomain");
}

/**
 * The bounds a literal that is a name, a business key, is held to: a String of at most `Bounds.keyBytes`. A computed one
 * is held to them where it is evaluated (`ctxIdentifier` in `hooks.ts`).
 */
export const nameBounds = (bounds: Bounds): Bounds => ({ ...bounds, textBytes: Math.min(bounds.textBytes, bounds.keyBytes) });

/**
 * A Multi-Instance loop expression or a User Task field under `Evaluator.juel`: JUEL, a variable read or text (the
 * Multi-Instance and Task fields levels). CIB reads no declared language at either (`BpmnParse.java:1824-1838`,
 * `:2829-2990`), so a declared one is refused; `counters` admits the counter names, which a completion condition and a
 * field inside a Multi-Instance instance read.
 */
export function loopAt(bounds: Bounds, site: Site, expression: Expression): string | null {
  switch (expression.tag) {
    case ExpressionTag.Juel:
      return juelNodes(expression.nodes, site);
    case ExpressionTag.Variable:
      return juelName(site, expression.name);
    case ExpressionTag.Literal:
      return literal(bounds, expression.value);
    case ExpressionTag.SimpleBoolean:
      return "expression.outsideJuel";
    case ExpressionTag.Foreign:
      return expression.language === juelLanguage ? "expression.juel.syntax" : "multiInstance.expressionLanguage";
    case ExpressionTag.Unread:
      return unreadExpressionRefusal(expression.form);
    case ExpressionTag.Script:
      return scriptSourceRefusal("multiInstance.expressionLanguage", expression.source);
  }
  return assertNever(expression);
}

/** A Multi-Instance collection or completion condition under `Evaluator.juel` (`loopAt`). */
export function loopExpression(bounds: Bounds, counters: boolean, expression: Expression): string | null {
  return loopAt(bounds, { ...outsideInstances, counters }, expression);
}

/** A Multi-Instance cardinality under `Evaluator.juel` (`loopAt`), whose empty text is refused. */
export function loopCardinality(bounds: Bounds, count: Expression): string | null {
  return loopAt(bounds, { ...outsideInstances, cardinality: true }, count);
}

/**
 * All a node states of itself: every child, which `juelNodes` checks and measures the depth over, the refusal that holds
 * once the children are earlier nodes, its part in a `dateTime()` chain and what it does with a Date.
 */
type NodeReading = Readonly<{
  children: readonly number[];
  refused: string | null;
  /** A Joda `DateTime`, which only the next call of its chain may read. */
  chain: boolean;
  /** The child that has to be such a `chain`: the receiver of a chain's method. */
  chained: number | null;
  /** A literal that counts no steps of a chain: no whole number, or one beyond `int`. */
  countless: boolean;
  /** A Date whatever the data: `now()`, or a chain `toDate()` ends. */
  date: boolean;
  /** A text literal. */
  literalText: boolean;
  /** The children this node reads as text or asks for a property, which a Date does not answer (CIB-LIM-0211). */
  undated: readonly number[];
  /** Pairs of children of which the first is read so only where the second is a text. */
  undatedByText: ReadonlyArray<readonly [moment: number, text: number]>;
  /** How many of the last children some evaluation of this node leaves out. */
  skipped: number;
  /** The variable this node reads itself, which only `namesInSource` asks for, so Lean states none. */
  name: string | null;
}>;

const nodeReading = (children: readonly number[], refused: string | null = null, over: Partial<NodeReading> = {}): NodeReading =>
  ({ children, refused, chain: false, chained: null, countless: false, date: false, literalText: false, undated: [], undatedByText: [], skipped: 0, name: null, ...over });

/** A new node form answers for all of `NodeReading` here. */
function juelNode(site: Site, node: JuelNode): NodeReading {
  switch (node.tag) {
    case JuelNodeTag.Text:
      return nodeReading([], site.cardinality === true && node.value === "" ? "multiInstance.emptyCardinality" : null, { countless: true });
    case JuelNodeTag.Null:
    case JuelNodeTag.Bool:
      return nodeReading([], null, { countless: true });
    case JuelNodeTag.StringLiteral:
      return nodeReading([], null, { countless: true, literalText: true });
    case JuelNodeTag.Identifier:
      return nodeReading([], juelName(site, node.name), { name: node.name });
    case JuelNodeTag.Integer: {
      const value = integerLexeme(node.digits);
      return value === null ? nodeReading([], "expression.juel.malformed") : nodeReading([], null, { countless: !withinJavaInt(value) });
    }
    case JuelNodeTag.Float:
      return nodeReading([], floatLexeme(node.lexeme), { countless: true });
    case JuelNodeTag.Function: {
      const clock = juelClock(node.payload);
      return nodeReading(node.payload.args, site.dates === true && clock !== null ? null : "expression.juel.function",
        { chain: clock === JuelClock.DateTime, date: clock === JuelClock.Now });
    }
    case JuelNodeTag.Composite:
      return nodeReading(node.parts, null, { undated: node.parts });
    case JuelNodeTag.Dot:
      return nodeReading([node.base], null, { undated: [node.base] });
    case JuelNodeTag.Bracket:
      // A null base answers before its property is read.
      return nodeReading([node.base, node.property], null, { undatedByText: [[node.base, node.property]], skipped: 1 });
    case JuelNodeTag.Call:
      return juelCall(node.payload);
    case JuelNodeTag.ComputedCall:
      return nodeReading([node.payload.receiver, node.payload.name].concat(node.payload.args), "expression.juel.computedMethod");
    case JuelNodeTag.Unary:
      return nodeReading([node.operand]);
    case JuelNodeTag.Binary:
      return juelBinary(node.payload);
    case JuelNodeTag.Choice:
      return nodeReading([node.payload.condition, node.payload.whenTrue, node.payload.whenFalse], null, { skipped: 2 });
  }
  return assertNever(node);
}

/**
 * A `dateTime()` chain is read by its own methods alone, each counting by a whole number, and ends in `toDate()`: CIB
 * deploys a chain without it, and every task or Timer that takes its value then throws.
 */
function chainRefusal(stated: readonly NodeReading[], node: NodeReading): string | null {
  const chain = (child: number): boolean => stated[child]?.chain === true;
  if (node.chained === null) return node.children.some(chain) ? "expression.juel.dateTime" : null;
  const counts = node.children.slice(1);
  if (!chain(node.chained)) return "expression.juel.method";
  if (counts.some(chain)) return "expression.juel.dateTime";
  return counts.some((child) => stated[child]?.countless === true) ? "expression.juel.dateCount" : null;
}

/**
 * The nodes every evaluation of the table visits, or fails before: the root, and of a visited node the children it does
 * not skip. A parent is a later node, so the table is read from its end.
 */
function alwaysVisited(stated: readonly NodeReading[]): ReadonlySet<number> {
  const visited = new Set([stated.length - 1]);
  for (let position = stated.length - 1; position >= 0; position -= 1) {
    if (!visited.has(position)) continue;
    const { children, skipped } = stated[position]!;
    for (const child of children.slice(0, children.length - skipped)) visited.add(child);
  }
  return visited;
}

/**
 * A Date used as only Java's own Date answers, wherever the formula runs (CIB-LIM-0211): joined to a text, compared with a
 * text literal or asked for a property. What a variable or a skipped branch decides is the evaluation's (`juel.dateText`,
 * `juel.beanProperty`), so no formula some run answers is refused.
 */
function dateUse(stated: readonly NodeReading[]): string | null {
  const date = (child: number): boolean => stated[child]?.date === true;
  const visited = alwaysVisited(stated);
  const used = stated.some(({ undated, undatedByText }, position) => visited.has(position) &&
    (undated.some(date) || undatedByText.some(([moment, text]) => date(moment) && stated[text]?.literalText === true)));
  return used ? "expression.juel.dateUse" : null;
}

/** A floating literal of more digits than a text converted while the instance runs may have (CIB-LIM-0209). */
function floatLexeme(lexeme: string): string | null {
  const numeral = doubleNumeral(lexeme);
  if (numeral === null) return "expression.juel.malformed";
  return digitCount(numeral) > decimalBound ? "expression.juel.floatLiteral" : null;
}

/** A method call, refused outside the closed list, by name or by argument count. */
function juelCall({ target, receiver, args }: JuelCallNode): NodeReading {
  const children = [receiver].concat(args);
  const listed = (admits: boolean): string | null => (admits ? null : "expression.juel.method");
  switch (target.tag) {
    case JuelCallTag.Listed:
      return nodeReading(children, listed(juelMethodCounts[target.method].includes(args.length)));
    case JuelCallTag.Date:
      return nodeReading(children, listed(juelDateArguments(target.method) === args.length),
        { chain: target.method !== JuelDateMethod.ToDate, chained: receiver, date: target.method === JuelDateMethod.ToDate });
    case JuelCallTag.Other:
      return nodeReading(children, listed(false));
  }
  return assertNever(target);
}

function juelBinary({ op, left, right }: JuelBinaryNode): NodeReading {
  const children = [left, right];
  switch (op) {
    case JuelBinary.And:
    case JuelBinary.Or:
      return nodeReading(children, null, { skipped: 1 });
    case JuelBinary.Eq:
    case JuelBinary.Ne:
    case JuelBinary.Lt:
    case JuelBinary.Gt:
    case JuelBinary.Le:
    case JuelBinary.Ge:
      return nodeReading(children, null, { undatedByText: [[left, right], [right, left]] });
    case JuelBinary.Add:
    case JuelBinary.Sub:
    case JuelBinary.Mul:
    case JuelBinary.Div:
    case JuelBinary.Mod:
      return nodeReading(children);
  }
  return assertNever(op);
}

/**
 * A structured value's map key: literal text, which CIB's EL reads as that String. A key expression is refused
 * (`mapping.structuredParameter.keyExpression`, CIB-LIM-0085): it is the only source of a null, non-String or
 * incomparable key, which CIB's `TreeMap` throws on and the value domain cannot hold; a text outside the grammar or an
 * unread one is refused as a scalar source's is.
 */
function parameterKey(options: ProfileOptions, site: Site, key: Expression): string | null {
  switch (key.tag) {
    case ExpressionTag.Literal:
      switch (key.value.tag) {
        case ValueTag.String:
          return null;
        case ValueTag.Null:
        case ValueTag.Bool:
        case ValueTag.Int:
        case ValueTag.Decimal:
        case ValueTag.Double:
        case ValueTag.Date:
        case ValueTag.StringList:
        case ValueTag.List:
        case ValueTag.Map:
        case ValueTag.Opaque:
          return "mapping.structuredParameter.keyExpression";
      }
      return assertNever(key.value);
    case ExpressionTag.Foreign:
    case ExpressionTag.Unread:
      return valueSource(options, site, true, key);
    case ExpressionTag.Variable:
    case ExpressionTag.Juel:
    case ExpressionTag.SimpleBoolean:
      return "mapping.structuredParameter.keyExpression";
    case ExpressionTag.Script:
      return valueSource(options, site, true, key);
  }
  return assertNever(key);
}

/** Node `position`'s refusal at `site`; a child must be an earlier node. */
function parameterNode(options: ProfileOptions, site: Site, position: number, node: ParameterNode): string | null {
  const earlier = (children: readonly number[]): string | null =>
    children.every((child) => child < position) ? null : "mapping.structuredParameter.malformed";
  switch (node.tag) {
    case ParameterNodeTag.Value:
      return valueSource(options, site, true, node.body);
    case ParameterNodeTag.List:
      return earlier(node.items);
    case ParameterNodeTag.Map:
      return earlier(node.entries.map((entry) => entry.value)) ??
        (node.entries.some((entry) => entry.key.length === 0) ? "mapping.structuredParameter.entryKey" : null) ??
        firstOf(node.entries, (entry) => parameterKey(options, site, entry.keyValue));
    case ParameterNodeTag.Script:
      return "mapping.parameter.script";
    case ParameterNodeTag.Several:
      return earlier(node.values) ?? "mapping.structuredParameter.severalValues";
  }
  return assertNever(node);
}

/**
 * A structured source (`MappingSource`, CIB-EXT-0063): one `ioParameter` step whose value CIB builds from its node
 * table (`BpmnParseUtil.java:152-239`), admitted under `StructuredParameters.built` where each leaf passes the scalar
 * parameter rule at the mapping's site (`valueSource`) and each map key is literal text (`parameterKey`). Refused:
 * every one under `StructuredParameters.refused` (`mapping.structuredParameter`); one outside `ioParameter`, where no
 * syntax writes one (`mapping.structuredParameter.dialect`); a table without a root or with a child that is no earlier
 * node (`mapping.structuredParameter.malformed`), which the reader never builds; a map entry without a key, which the
 * Camunda extension declares required (`CamundaEntryImpl.java:46-48`) and the reader carries as `""`, as it carries an
 * empty key CIB refuses alike (`mapping.structuredParameter.entryKey`, CIB-LIM-0086), checked at its map node
 * (`parameterNode`); a `camunda:script` at any depth (`mapping.parameter.script`, CIB-LIM-0085), which runs a script
 * engine inside the transaction; and a holder of several values (`mapping.structuredParameter.severalValues`). CIB
 * refuses deploying a keyless entry, a holder of several values and a script without a format, so under
 * `DeploymentErrors.cibDeployment` `mappings` refuses those by `parameterDeployment` before this rule reads any
 * mapping.
 */
function structured(options: ProfileOptions, site: Site, entry: Mapping, nodes: readonly ParameterNode[]): string | null {
  const dialect = structuredSelection(options.structuredParameters) ?? structuredDialect(entry);
  if (dialect !== null) return dialect;
  if (nodes.length === 0) return "mapping.structuredParameter.malformed";
  return firstOf(nodes.map((node, position) => [node, position] as const),
    ([node, position]) => parameterNode(options, site, position, node));
}

/**
 * A structured parameter CIB refuses deploying (`BpmnParseUtil.java:152-227`, CIB-LIM-0075's class), under
 * `DeploymentErrors.cibDeployment` only: a holder of several values (`deployment.parameter.severalValues`), a map entry
 * without a `key` or with an empty one (`deployment.parameter.entryKey`), and a `camunda:script` without a
 * `scriptFormat` (`deployment.parameter.scriptFormat`). The standards reading takes the carried shape.
 */
function parameterDeployment(errors: DeploymentErrors, entry: Mapping): string | null {
  if (errors === DeploymentErrors.BpmnValidity) return null;
  switch (entry.source.tag) {
    case MappingSourceTag.Expression:
      return null;
    case MappingSourceTag.Structured:
      return firstOf(entry.source.nodes, (node) => {
        switch (node.tag) {
          case ParameterNodeTag.Several:
            return "deployment.parameter.severalValues";
          case ParameterNodeTag.Map:
            return node.entries.some((item) => item.key.length === 0) ? "deployment.parameter.entryKey" : null;
          case ParameterNodeTag.Script:
            return node.payload.format.length === 0 ? "deployment.parameter.scriptFormat" : null;
          case ParameterNodeTag.Value:
          case ParameterNodeTag.List:
            return null;
        }
        return assertNever(node);
      });
  }
  return assertNever(entry.source);
}

/** The containers nested in each node of a table, its own included; a malformed child counts as none. */
function containerDepths(nodes: readonly ParameterNode[]): readonly number[] {
  const depths: number[] = [];
  const deepest = (children: readonly number[]): number => greatest(children.map((child) => depths[child] ?? 0));
  const depth = (node: ParameterNode): number => {
    switch (node.tag) {
      case ParameterNodeTag.Value:
      case ParameterNodeTag.Script:
        return 0;
      case ParameterNodeTag.List:
        return 1 + deepest(node.items);
      case ParameterNodeTag.Map:
        return 1 + deepest(node.entries.map((entry) => entry.value));
      case ParameterNodeTag.Several:
        return deepest(node.values);
    }
    return assertNever(node);
  };
  for (const node of nodes) depths.push(depth(node));
  return depths;
}

/**
 * A structured value whose static shape leaves the value domain under `bounds` (DATA-SEMANTICS-SPEC "Values"):
 * containers nested deeper than `containerLevels`, a List with more than `containerMembers` items, a Map with more
 * than `containerMembers` distinct key texts, or a key text over `keyBytes` (`mapping.structuredParameter.bounds`).
 * What a leaf evaluates to is the run's data, so the built value is checked again (`feature/data.ts` `construct`).
 */
function structuredBounds(bounds: Bounds, entry: Mapping): string | null {
  switch (entry.source.tag) {
    case MappingSourceTag.Expression:
      return null;
    case MappingSourceTag.Structured: {
      const { nodes } = entry.source;
      const members = (node: ParameterNode): number => {
        switch (node.tag) {
          case ParameterNodeTag.List:
            return node.items.length;
          case ParameterNodeTag.Map:
            return new Set(node.entries.map((item) => item.key)).size;
          case ParameterNodeTag.Value:
          case ParameterNodeTag.Script:
          case ParameterNodeTag.Several:
            return 0;
        }
        return assertNever(node);
      };
      const keys = (node: ParameterNode): readonly string[] => {
        switch (node.tag) {
          case ParameterNodeTag.Map:
            return node.entries.map((item) => item.key);
          case ParameterNodeTag.Value:
          case ParameterNodeTag.List:
          case ParameterNodeTag.Script:
          case ParameterNodeTag.Several:
            return [];
        }
        return assertNever(node);
      };
      const within = (containerDepths(nodes).at(-1) ?? 0) <= bounds.containerLevels &&
        nodes.every((node) => members(node) <= bounds.containerMembers && keys(node).every((key) => utf8ByteSize(key) <= bounds.keyBytes));
      return within ? null : "mapping.structuredParameter.bounds";
    }
  }
  return assertNever(entry.source);
}

/**
 * A mapping's source at `site`. Under `Evaluator.juel` a CIB mapping (`ioParameter`, `callVariable`) may be JUEL, and
 * an unreadable one is the reader's `foreign`; a Data Association never carries JUEL at Core. A `camunda:in` or
 * `camunda:out` copy marked `local="true"` reads only the source scope's own variables
 * (`CallableElementParameter.java:54-55`), a scope the kernel's variable model does not name, so it is refused under
 * every profile. A structured source is read by `structured`.
 */
function mapping(options: ProfileOptions, site: Site, entry: Mapping): string | null {
  const written: Site = { ...site, dates: true };
  switch (entry.source.tag) {
    case MappingSourceTag.Structured:
      return structured(options, written, entry, entry.source.nodes);
    case MappingSourceTag.Expression:
      if (entry.scopeLocal) return "mapping.local";
      return scopedReference(site, entry) ?? associationItem(site, entry) ??
        valueSource(options, written, entry.dialect !== MappingDialect.DataAssociation, entry.source.body);
  }
  return assertNever(entry.source);
}

/**
 * A value source at `site`, a CIB one (`cib`) or a Data Association's; `mapping` and a Call's business key read their
 * source by it.
 */
export function valueSource(options: ProfileOptions, site: Site, cib: boolean, source: Expression): string | null {
  switch (source.tag) {
    case ExpressionTag.Unread:
      return unreadExpressionRefusal(source.form);
    case ExpressionTag.Foreign:
      return options.evaluator === Evaluator.Juel && cib ? "expression.juel.syntax" : "mapping.expression";
    case ExpressionTag.Juel:
      if (options.evaluator === Evaluator.SimpleBoolean) return "mapping.expression";
      return cib ? juelNodes(source.nodes, site) : "expression.juel.site";
    case ExpressionTag.SimpleBoolean:
      return options.evaluator === Evaluator.Juel ? "expression.outsideJuel" : instanceRead(site, source);
    case ExpressionTag.Literal:
      return literal(options.bounds, source.value);
    case ExpressionTag.Variable:
      return options.evaluator === Evaluator.Juel ? juelName(site, source.name) : instanceRead(site, source);
    case ExpressionTag.Script:
      return scriptSourceRefusal("mapping.parameter.script", source.source);
  }
  return assertNever(source);
}

/**
 * Every mapping one element carries, each list at its own site, in order: a structured parameter CIB refuses deploying
 * before any mapping is read (`parameterDeployment`), then each mapping (`mapping`), then the static bounds of every
 * structured parameter (`structuredBounds`). Every site that admits a mapping reads its lists through this one check, so an Event's structured output passes the same rules as an Activity's.
 */
export function mappings(options: ProfileOptions, lists: ReadonlyArray<readonly [Site, readonly Mapping[]]>): string | null {
  const parameters = lists.flatMap(([, list]) => list);
  return firstOf(parameters, (entry) => parameterDeployment(options.deploymentErrors, entry)) ??
    firstOf(lists, ([site, list]) => firstOf(list, (entry) => mapping(options, site, entry))) ??
    firstOf(parameters, (entry) => structuredBounds(options.bounds, entry));
}

/** Whether a carried source is the empty String literal an empty `sourceExpression` reads as. */
function emptyText(expression: Expression): boolean {
  switch (expression.tag) {
    case ExpressionTag.Literal:
      switch (expression.value.tag) {
        case ValueTag.String:
          return expression.value.value.length === 0;
        case ValueTag.Null:
        case ValueTag.Bool:
        case ValueTag.Int:
        case ValueTag.Decimal:
        case ValueTag.Double:
        case ValueTag.Date:
        case ValueTag.StringList:
        case ValueTag.List:
        case ValueTag.Map:
        case ValueTag.Opaque:
          return false;
      }
      return assertNever(expression.value);
    case ExpressionTag.SimpleBoolean:
    case ExpressionTag.Variable:
    case ExpressionTag.Juel:
    case ExpressionTag.Foreign:
    case ExpressionTag.Unread:
      return false;
    case ExpressionTag.Script:
      return false;
  }
  return assertNever(expression);
}

/** Whether a carried source reads the variable of the empty name, as an empty `source` does. */
function emptyName(expression: Expression): boolean {
  switch (expression.tag) {
    case ExpressionTag.Variable:
      return expression.name.length === 0;
    case ExpressionTag.Literal:
    case ExpressionTag.SimpleBoolean:
    case ExpressionTag.Juel:
    case ExpressionTag.Foreign:
    case ExpressionTag.Unread:
      return false;
    case ExpressionTag.Script:
      return false;
  }
  return assertNever(expression);
}

/**
 * A `camunda:in` or `camunda:out` copy of a Call or a Signal throw that CIB's strict call-parameter validation, its
 * default, refuses at deployment (`BpmnParse.java:4124-4180`, CIB-LIM-0074): an empty `source`, carried as a read of the
 * empty name, an empty `sourceExpression`, carried as the empty text, and an empty `target`. Refused under
 * `DeploymentErrors.cibDeployment`; the standards reading copies them as carried. A Data Association is never one.
 */
function copyRefusal(errors: DeploymentErrors, entry: Mapping): string | null {
  if (errors === DeploymentErrors.BpmnValidity || entry.dialect === MappingDialect.DataAssociation) return null;
  const body = mappingExpression(entry.source);
  if (entry.dialect === MappingDialect.CallVariable && body !== null && emptyName(body)) return "deployment.copy.emptySource";
  if (entry.dialect === MappingDialect.IoParameter && body !== null && emptyText(body)) return "deployment.copy.emptySourceExpression";
  return entry.target.length === 0 ? "deployment.copy.emptyTarget" : null;
}

export function copies(errors: DeploymentErrors, list: readonly Mapping[]): string | null {
  return firstOf(list, (entry) => copyRefusal(errors, entry));
}

/**
 * A Standard Loop, which BPMN 2.0.2 gives operational semantics (§13.3.6) and pinned CIB never reads, so it runs the
 * Activity once (`BpmnParse.java:1797-1801`, CIB-LIM-0067); refused under every profile while carried.
 */
export function standardLoop(fields: Envelope): string | null {
  return fields.standardLoop === null ? null : "activity.standardLoop";
}

/**
 * An Activity's default flow is read by `feature/flow.ts` `ownFlows` (PC-CF-07). The asynchronous continuations are
 * admitted: `step.ts` reads them as transaction boundaries (CIB-EXT-0027). The inputs, the outputs and the loop each
 * have their site; the inputs and outputs are read as one element's mappings (`mappings`).
 */
export function envelope(options: ProfileOptions, inputs: Site, outputs: Site, loop: Site, fields: Envelope): string | null {
  return standardLoop(fields) ?? mappings(options, [[inputs, fields.inputs], [outputs, fields.outputs]]) ??
    (fields.multiInstance === null ? null : loopItems(loop, fields.multiInstance));
}

/**
 * A Sequence Flow condition is read by the profile's evaluator: Simple Boolean, or under `Evaluator.juel` a JUEL table
 * or a plain variable read (CIB-EXT-0030). A literal or `foreign` condition is refused under both.
 */
export function flowCondition(evaluator: Evaluator, site: Site, flow: Flow): string | null {
  const condition = flow.condition;
  if (condition === null) return null;
  switch (condition.tag) {
    case ExpressionTag.SimpleBoolean:
      return evaluator === Evaluator.Juel ? "expression.outsideJuel" : instanceRead(site, condition);
    case ExpressionTag.Juel:
      return evaluator === Evaluator.Juel ? juelNodes(condition.nodes, site) : "flow.condition.foreign";
    case ExpressionTag.Variable:
      return evaluator === Evaluator.Juel ? juelName(site, condition.name) : "flow.condition.foreign";
    case ExpressionTag.Literal:
    case ExpressionTag.Foreign:
      return "flow.condition.foreign";
    case ExpressionTag.Unread:
      return unreadExpressionRefusal(condition.form);
    case ExpressionTag.Script:
      return scriptSourceRefusal("flow.condition.foreign", condition.source);
  }
  return assertNever(condition);
}

/**
 * `origin.sourceId`, and each of the element's boundaries' `sourceId`, is what publication shows, so an identifier is
 * the one its author wrote, or, in a copy of another deployment's process, exactly `<sourceId>@<deploymentId>` with that
 * copy's deploy ordinal, as `bpmn-source`'s assembly renames it (PC-SCOPE-03). Each identifier is thus a function of its
 * process and authored identifier, and identifiers are distinct (`flow.ts` `references`), so two elements of one process
 * have distinct authored identifiers (`Proofs.Former.PublicIdsApart`); a copy accepting either form would admit two
 * elements from one authored element. No element's origin binds a definition.
 */
export function origin(program: Program, header: Header): string | null {
  const stamped = programProcessOf(program, header)?.definition.deployment ?? null;
  const copied = stamped !== program.identity.deployment ? stamped : null;
  const shown = (id: string, source: string): boolean => id === (copied === null ? source : `${source}@${String(copied)}`);
  const element = programElement(program, header.id);
  const boundaries = (element === null ? null : elementEnvelope(element))?.boundaries ?? [];
  if (!shown(header.id, header.origin.sourceId) || boundaries.some((boundary) => !shown(boundary.id, boundary.sourceId))) {
    return "element.origin.sourceId";
  }
  if (header.origin.definition !== null) return "element.origin.definition";
  return null;
}
