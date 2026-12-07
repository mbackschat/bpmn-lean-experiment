import { asElement } from "../moddle-graph.js";
import type { ElementRecord } from "../moddle-graph.js";
import { asyncContinuations, jobSettings } from "./build.js";
import { associationMappings, associationRead, associationSourceId, associationTargetId, associationTargetItem, conditionExpression, valueExpression } from "./data.js";
import { ReadRefusal, ReadRefusalCode, itemName, list, optionalId, text } from "./model.js";
import { scan } from "./schema.js";
import type { XmlElement } from "./schema.js";
import type { ReadContext } from "./model.js";
import { ctor, variable } from "./wire.js";
import type { KernelJson } from "./wire.js";

const optionalItem = (element: ElementRecord | undefined): string | null =>
  element === undefined || optionalId(element) === null ? null : itemName(element);

export type MultiInstanceRead = Readonly<{
  multiInstance: KernelJson;
  /** A Standard Loop, beside which `multiInstance` is `null`. */
  standardLoop: KernelJson;
  /** Data Associations the loop owns, which are not also ordinary envelope mappings. */
  folded: ReadonlySet<ElementRecord>;
}>;

const noLoop: MultiInstanceRead = { multiInstance: null, standardLoop: null, folded: new Set() };

/**
 * A Standard Loop as written (BPMN 2.0.2 §10.3.8, Table 10.28): its `loopCondition`, `testBefore` and `loopMaximum`;
 * admission refuses it (`activity.standardLoop`, CIB-LIM-0067).
 */
function standardLoop(ctx: ReadContext, loop: ElementRecord): MultiInstanceRead {
  const condition = asElement(loop.loopCondition);
  const maximum = loop.loopMaximum;
  return {
    multiInstance: null,
    standardLoop: {
      loopCondition: condition === undefined ? null : conditionExpression(ctx, condition),
      testBefore: loop.testBefore === true,
      loopMaximum: typeof maximum === "number" ? maximum : null,
    },
    folded: new Set(),
  };
}

/**
 * The BPMN loop data are folded into the loop itself: the collection a `loopDataInputRef` reads, the Activity's
 * DataInput an `inputDataItem` feeds, its DataOutput an `outputDataItem` is fed from, and the collection a
 * `loopDataOutputRef` writes (BPMN 2.0.2 §10.2.8). A variable name is the id of the item-aware element holding it.
 * The loop also keeps the literal names CIB binds instead (CIB-INT-0014): the element `loopDataInputRef` names and the
 * `inputDataItem`'s `name`; and its own asynchronous continuations, which mark each instance (CIB-EXT-0027). Each folded
 * association is also carried whole (`associations`), read as any Data Association is, since a name takes only its first
 * source: the collection it counts is that association's read, its one source, its transformation or `unsourced`.
 */
export function readMultiInstance(ctx: ReadContext, activity: ElementRecord): MultiInstanceRead {
  const loop = asElement(activity.loopCharacteristics);
  if (loop === undefined) return noLoop;
  if (loop.$type === "bpmn:StandardLoopCharacteristics") return standardLoop(ctx, loop);
  if (loop.$type !== "bpmn:MultiInstanceLoopCharacteristics") {
    throw new ReadRefusal(ReadRefusalCode.UnknownElement, optionalId(activity), String(loop.$type));
  }
  const inputs = list(activity, "dataInputAssociations");
  const outputs = list(activity, "dataOutputAssociations");
  const folded = new Set<ElementRecord>();

  const inputCollection = asElement(loop.loopDataInputRef);
  const collectionAssociation = inputs.find((association) => associationTargetId(association) === optionalId(inputCollection ?? {}));
  const itemAssociation = inputs.find((association) => associationSourceId(association) === optionalId(asElement(loop.inputDataItem) ?? {}));
  const outputCollection = asElement(loop.loopDataOutputRef);
  const collectionOutput = outputs.find((association) => associationSourceId(association) === optionalId(outputCollection ?? {}));
  const itemOutput = outputs.find((association) => associationTargetId(association) === optionalId(asElement(loop.outputDataItem) ?? {}));
  for (const association of [collectionAssociation, itemAssociation, collectionOutput, itemOutput]) {
    if (association !== undefined) folded.add(association);
  }
  const associations = associationMappings(ctx, [...folded]);

  const cibCollection = ctx.attribute(loop, "collection");
  const collected = optionalItem(inputCollection);
  const collectionRead = collectionAssociation !== undefined ? associationRead(ctx, collectionAssociation)
    : collected === null ? null : variable(collected);
  const cardinality = asElement(loop.loopCardinality);
  const count = loopCount(ctx, activity, cibCollection, collectionRead, cardinality);

  const completion = asElement(loop.completionCondition);
  const inputDataItem = asElement(loop.inputDataItem);
  const itemInputName = itemAssociation === undefined ? optionalId(inputDataItem ?? {}) : associationTargetId(itemAssociation);
  const itemOutputName = itemOutput === undefined ? optionalId(asElement(loop.outputDataItem) ?? {}) : associationSourceId(itemOutput);
  return {
    folded,
    standardLoop: null,
    multiInstance: {
      mode: loop.isSequential === true ? "sequential" : "parallel",
      count,
      elementVariable: ctx.attribute(loop, "elementVariable"),
      completionCondition: completion === undefined ? null : conditionExpression(ctx, completion),
      inputDataItem: itemInputName,
      outputDataItem: itemOutputName,
      outputCollection: collectionOutput === undefined ? optionalItem(outputCollection) : associationTargetItem(collectionOutput),
      ...asyncContinuations(ctx, loop),
      ...jobSettings(ctx, loop),
      loopDataInputRef: optionalItem(inputCollection),
      inputDataItemName: inputDataItem === undefined ? null : text(inputDataItem, "name"),
      associations,
    },
  };
}

/**
 * The loop's count. CIB reads `camunda:collection` as an expression when it contains `{` (`BpmnParse.java:1841-1848`);
 * a loop with both a cardinality and a collection keeps both, which CIB reads together, and one with neither is
 * `absent`. A cardinality is read like a condition, with its declared language, an empty one too; admission refuses
 * both deployment errors.
 */
function loopCount(ctx: ReadContext, activity: ElementRecord, cibCollection: string | null, collectionRead: KernelJson,
  cardinality: ElementRecord | undefined): KernelJson {
  const items = cibCollection !== null
    ? (cibCollection.includes("{") ? valueExpression(cibCollection) : variable(cibCollection))
    : collectionRead;
  if (cardinality === undefined) return items === null ? "absent" : ctor("collection", { items });
  const count = conditionExpression(ctx, cardinality);
  return items === null ? ctor("cardinality", { count }) : ctor("countAndCollection", { count, items });
}

const loopBodies = new Set(["loopCardinality", "completionCondition", "loopDataInputRef"]);
const bpmnNamespace = "http://www.omg.org/spec/BPMN/20100524/MODEL";

/**
 * The first Multi-Instance loop body with a whitespace-only text node, which `moddle-xml` drops
 * (`dist/index.js:839-847`) while CIB keeps it (`util/xml/Element.java:192-196`), read from the exact source bytes:
 * the IL would hold a text CIB never evaluates. Evidence names the body and the nearest enclosing identifier.
 */
export function droppedLoopWhitespace(xml: string): Readonly<{ element: string | null; evidence: string }> | undefined {
  const walk = (element: XmlElement, nearest: string | null): Readonly<{ element: string | null; evidence: string }> | undefined => {
    if (element.namespace === bpmnNamespace && loopBodies.has(element.local) && element.droppedText) {
      return { element: nearest, evidence: `${element.local} of ${nearest ?? "the model"} has a whitespace-only text node` };
    }
    const id = element.attributes.find((attribute) => attribute.prefix === null && attribute.local === "id")?.value ?? nearest;
    for (const child of element.children) {
      const found = walk(child, id);
      if (found !== undefined) return found;
    }
    return undefined;
  };
  const root = scan(xml);
  return root === undefined ? undefined : walk(root, null);
}
