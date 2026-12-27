/**
 * The data arrows modelling tools draw at an Activity without an `ioSpecification`, which pinned CIB never reads
 * (CIB-LIM-0013). Each relation a profile selects lets the reader ignore one form:
 *
 * - an arrow into a User Task (`DrawnDataArrows`, CIB-LIM-0202) is a Data Input Association whose target is a bare
 *   `bpmn:property` of the task, a placeholder. CIB makes the task a scope for the Property (`BpmnParse.java:4195-4247`),
 *   so the Property stays in the program and the arrow leaves it;
 * - the same arrow into another Activity (`DrawnInputArrows`, CIB-LIM-0204) leaves with its Property, which CIB reads on a
 *   User Task alone (`BpmnParse.java:2801`);
 * - an arrow out of an Activity (`DrawnOutputArrows`, CIB-LIM-0203) is a Data Output Association without a source.
 *
 * The arrows are found here before any reading of the Activity, so that none reads one as an input mapping, a loop's
 * collection or a declaration of its other end: a dropped arrow is reported (`ReaderNotice`), never silent. Only the exact
 * forms are accepted, an Activity's Properties and Data Input Associations all together or not at all: any other form is
 * left as it stands, and the containment walk refuses the Property (`PropertyClassTag.Carried`), admission the arrow.
 */
import { asElement } from "../moddle-graph.js";
import type { ElementRecord } from "../moddle-graph.js";
import { carriesOnly, referrersOf } from "./containment.js";
import { FlowElementKind, containerItems, isUnboundReference, itemName, list, namesElement, optionalId, requireId } from "./model.js";
import type { ModelNode, ReadContext, ReaderNotice } from "./model.js";
import { assertNever } from "./wire.js";
import { calledQName, correspondingData } from "./work.js";

/** The relation that ignores a data arrow drawn into a User Task; without it the task's Property is refused. */
export const DrawnDataArrows = "CIB-LIM-0202";
/** The relation that ignores a data arrow drawn out of an Activity; without it admission refuses the unsourced association. */
export const DrawnOutputArrows = "CIB-LIM-0203";
/** The relation that ignores a data arrow drawn into any other Activity, with its Property; without it the Property is refused. */
export const DrawnInputArrows = "CIB-LIM-0204";

export interface DrawnData {
  /** Each accepted User Task's Properties, in document order. */
  readonly properties: ReadonlyMap<ElementRecord, readonly ElementRecord[]>;
  /** The Activities whose Properties leave the program with the arrows into them. */
  readonly dropped: ReadonlySet<ElementRecord>;
  /** The Data Associations no reading sees. */
  readonly ignored: ReadonlySet<ElementRecord>;
  /** One notice per ignored association, its Activities in document order, an Activity's inputs before its outputs. */
  readonly notices: readonly ReaderNotice[];
}

/** What the search needs of the source; `attribute` and `extensions` consume nothing a reading of the source counts. */
export type DrawnSource = Readonly<{
  definitions: ElementRecord;
  processes: ReadonlyArray<ElementRecord>;
  nodes: ReadonlyMap<string, ModelNode>;
}> & Pick<ReadContext, "attribute" | "extensions">;

const propertyKeys: ReadonlySet<string> = new Set(["id", "name"]);
const inputKeys: ReadonlySet<string> = new Set(["id", "sourceRef", "targetRef"]);
const outputKeys: ReadonlySet<string> = new Set(["id", "targetRef"]);

/** The relations that ignore an arrow into and out of an Activity of this kind, `null` where none does. */
function relationsOf(kind: FlowElementKind): Readonly<{ input: string | null; output: string | null }> {
  switch (kind) {
    case FlowElementKind.UserTask:
      return { input: DrawnDataArrows, output: DrawnOutputArrows };
    case FlowElementKind.Task:
    case FlowElementKind.ManualTask:
    case FlowElementKind.ServiceTask:
    case FlowElementKind.SendTask:
    case FlowElementKind.ScriptTask:
    case FlowElementKind.BusinessRuleTask:
    case FlowElementKind.CallActivity:
      return { input: DrawnInputArrows, output: DrawnOutputArrows };
    case FlowElementKind.ReceiveTask:
      // Its output is the Message's payload (BPMN 2.0.2 §10.3.3), so an arrow out of it says what a delivery writes.
      return { input: DrawnInputArrows, output: null };
    case FlowElementKind.SubProcess:
    case FlowElementKind.Transaction:
      // Its Properties are items its content reads (`containerItems`), so an arrow into one is no placeholder's.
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
      return { input: null, output: null };
  }
  return assertNever(kind);
}

/** The Process and Sub-Processes around `node`, whose items its Data Associations may name (BPMN 2.0.2 §10.4.1). */
function enclosing(nodes: ReadonlyMap<string, ModelNode>, node: ModelNode): ElementRecord[] {
  const containers = [node.container];
  for (let parent = node.parent; parent !== null;) {
    const outer = nodes.get(parent);
    if (outer === undefined) break;
    containers.push(outer.container);
    parent = outer.parent;
  }
  return containers;
}

/**
 * Whether the far end of an arrow at a task inside `containers` may be `end`: an item one of them declares, or a Data
 * Store or a reference to one drawn in one of them. Admission never sees the arrow, so this holds what it refuses of an
 * association it does see, an item of another Scope (`data.itemInaccessible`) and a Data Object Reference naming no Data
 * Object (`data.objectReferenceUnbound`).
 */
function accessibleEnd(containers: readonly ElementRecord[], end: ElementRecord): boolean {
  if (end.$type === "bpmn:DataStore") return true;
  if (end.$type === "bpmn:DataStoreReference") return containers.some((container) => list(container, "flowElements").includes(end));
  if (optionalId(end) === null || isUnboundReference(end)) return false;
  const name = itemName(end);
  return containers.some((container) => {
    const io = asElement(container.ioSpecification) ?? {};
    return containerItems(container).includes(name) || [...list(io, "dataInputs"), ...list(io, "dataOutputs")].some((item) => item.id === name);
  });
}

/** The arrows into `node` where its Properties and every Data Input Association have the exact form, else `null`. */
function arrowsInto(nodes: ReadonlyMap<string, ModelNode>, node: ModelNode, properties: readonly ElementRecord[],
  referrers: (target: ElementRecord) => readonly ElementRecord[]): readonly ElementRecord[] | null {
  const { element } = node;
  const arrows = list(element, "dataInputAssociations");
  const containers = enclosing(nodes, node);
  const exact = element.ioSpecification === undefined &&
    properties.every((property) => optionalId(property) !== null && carriesOnly(property, propertyKeys)) &&
    arrows.every((arrow) => {
      const [source, ...others] = list(arrow, "sourceRef");
      return carriesOnly(arrow, inputKeys) && source !== undefined && others.length === 0 &&
        properties.some((property) => arrow.targetRef === property) && accessibleEnd(containers, source);
    }) &&
    properties.every((property) => referrers(property).every((referrer) => arrows.includes(referrer)));
  return exact ? arrows : null;
}

/** The arrows out of `node` of the exact form, whatever its other Data Output Associations are. */
function arrowsOutOf(nodes: ReadonlyMap<string, ModelNode>, node: ModelNode): readonly ElementRecord[] {
  if (node.element.ioSpecification !== undefined) return [];
  const containers = enclosing(nodes, node);
  return list(node.element, "dataOutputAssociations").filter((arrow) => {
    const target = asElement(arrow.targetRef);
    return carriesOnly(arrow, outputKeys) && target !== undefined && accessibleEnd(containers, target);
  });
}

/**
 * The items something the kernel executes reads, or a loop names: a Data Association still read, at any element, a loop's data
 * references and its `camunda:collection`, a Call's `camunda:in` and `camunda:out`, and a called Process's Data Output
 * where a Call's output association names its counterpart (BPMN 2.0.2 §10.3.6). An arrow into such an item is kept, and
 * the model refused: a reader waits for a write only the arrow announced, so without the arrow the model would be admitted
 * and wait for ever. An expression reads the variable of that name and no item: it finds what a completion submitted, or
 * fails as it does in CIB.
 */
function itemsRead(source: DrawnSource, ignored: ReadonlySet<ElementRecord>): ReadonlySet<string> {
  const read = new Set<string>();
  for (const { element, kind } of source.nodes.values()) {
    const kept = (key: string): ElementRecord[] => list(element, key).filter((association) => !ignored.has(association));
    const sources = kept("dataOutputAssociations").flatMap((association) => list(association, "sourceRef"));
    for (const item of [...kept("dataInputAssociations").flatMap((association) => list(association, "sourceRef")), ...sources]) read.add(itemName(item));
    const loop = asElement(element.loopCharacteristics);
    for (const item of [asElement(loop?.loopDataInputRef), asElement(loop?.loopDataOutputRef)]) if (item !== undefined) read.add(itemName(item));
    const collection = loop === undefined ? null : source.attribute(loop, "collection");
    if (collection !== null) read.add(collection);
    if (kind !== FlowElementKind.CallActivity) continue;
    for (const copy of [...source.extensions(element, "in"), ...source.extensions(element, "out")]) {
      if (typeof copy.source === "string") read.add(copy.source);
    }
    const name = calledQName(source.definitions, element);
    const called = source.processes.find((process) => namesElement(name, source.definitions, process));
    for (const item of sources) {
      const counterpart = correspondingData(element, called, "dataOutputs", optionalId(item));
      if (counterpart !== null) read.add(counterpart);
    }
  }
  return read;
}

const noDrawnData: DrawnData = { properties: new Map(), dropped: new Set(), ignored: new Set(), notices: [] };

export function drawnData(source: DrawnSource, relations: readonly string[]): DrawnData {
  const selected = (relation: string | null): relation is string => relation !== null && relations.includes(relation);
  const nodes = [...source.nodes.values()];
  const into = nodes.filter((node) => list(node.element, "properties").length > 0 && selected(relationsOf(node.kind).input));
  const outOf = nodes.filter((node) => selected(relationsOf(node.kind).output))
    .map((node) => [node, arrowsOutOf(source.nodes, node)] as const).filter(([, arrows]) => arrows.length > 0);
  if (into.length === 0 && outOf.length === 0) return noDrawnData;

  const properties = new Map<ElementRecord, readonly ElementRecord[]>();
  const dropped = new Set<ElementRecord>();
  const ignored = new Set<ElementRecord>();
  const notices = new Map<ElementRecord, ReaderNotice[]>();
  const ignore = (element: ElementRecord, arrow: ElementRecord, code: ReaderNotice["code"], far: ElementRecord): void => {
    ignored.add(arrow);
    notices.set(element, [...(notices.get(element) ?? []), { code, element: requireId(element), detail: requireId(far) }]);
  };
  const referrers = into.length === 0 ? new Map<ElementRecord, readonly ElementRecord[]>() : referrersOf(source.definitions);
  for (const node of into) {
    const own = list(node.element, "properties");
    const arrows = arrowsInto(source.nodes, node, own, (target) => referrers.get(target) ?? []);
    if (arrows === null) continue;
    const task = node.kind === FlowElementKind.UserTask;
    if (task) properties.set(node.element, own);
    // Elsewhere only the arrows explain the Properties: one without an arrow says something of its own, which is refused.
    else if (own.every((property) => arrows.some((arrow) => arrow.targetRef === property))) dropped.add(node.element);
    else continue;
    for (const arrow of arrows) {
      ignore(node.element, arrow, task ? "reader.dataArrowIgnored" : "reader.inputArrowIgnored", list(arrow, "sourceRef")[0]!);
    }
  }
  if (outOf.length > 0) {
    // An arrow out has no source, so an ignored one reads nothing and the items read need no second look.
    const read = itemsRead(source, ignored);
    for (const [node, arrows] of outOf) for (const arrow of arrows) {
      const target = asElement(arrow.targetRef)!;
      if (!read.has(itemName(target))) ignore(node.element, arrow, "reader.outputArrowIgnored", target);
    }
  }
  return { properties, dropped, ignored, notices: nodes.flatMap((node) => notices.get(node.element) ?? []) };
}
