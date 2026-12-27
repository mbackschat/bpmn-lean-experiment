/**
 * The data arrows Camunda Modeler draws into a User Task, under a profile selecting `DrawnDataArrows` (CIB-LIM-0202). The
 * Modeler stores such an arrow as a Data Input Association whose target is a bare `bpmn:property` of the task, a
 * placeholder, and writes no `ioSpecification`. Pinned CIB reads no Data Association there, so the arrow does nothing, and
 * makes the task a scope for the Property (`BpmnParse.java:4195-4247`). The arrows are found here before any reading of the
 * Activity, so that none reads one as an input mapping, a loop's collection or a declaration of its source: a dropped
 * arrow is reported (`ReaderNotice`), never silent.
 *
 * Only the exact form is accepted, all of a task's Properties and Data Input Associations or none: a task with any other
 * form is left as it stands, and the containment walk refuses its Property (`PropertyClassTag.Carried`).
 */
import { asElement } from "../moddle-graph.js";
import type { ElementRecord } from "../moddle-graph.js";
import { carriesOnly, referrersOf } from "./containment.js";
import { FlowElementKind, containerItems, isUnboundReference, itemName, list, optionalId, requireId } from "./model.js";
import type { ModelNode, ReaderNotice } from "./model.js";

/** The relation that ignores a data arrow drawn into a User Task; without it the task's Property is refused. */
export const DrawnDataArrows = "CIB-LIM-0202";

export interface DrawnData {
  /** Each accepted User Task's Properties, in document order. */
  readonly properties: ReadonlyMap<ElementRecord, readonly ElementRecord[]>;
  /** The Data Input Associations no reading sees. */
  readonly ignored: ReadonlySet<ElementRecord>;
  /** One notice per ignored association, in document order. */
  readonly notices: readonly ReaderNotice[];
}

const propertyKeys: ReadonlySet<string> = new Set(["id", "name"]);
const arrowKeys: ReadonlySet<string> = new Set(["id", "sourceRef", "targetRef"]);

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
 * Whether an arrow into a task inside `containers` may start at `source`: at an item one of them declares, or at a Data
 * Store or a reference to one drawn in one of them. Admission never sees the arrow, so this holds what it refuses of an
 * association it does see, an item of another Scope (`data.itemInaccessible`) and a Data Object Reference naming no Data
 * Object (`data.objectReferenceUnbound`).
 */
function accessibleSource(containers: readonly ElementRecord[], source: ElementRecord): boolean {
  if (source.$type === "bpmn:DataStore") return true;
  if (source.$type === "bpmn:DataStoreReference") return containers.some((container) => list(container, "flowElements").includes(source));
  if (optionalId(source) === null || isUnboundReference(source)) return false;
  const name = itemName(source);
  return containers.some((container) => {
    const io = asElement(container.ioSpecification) ?? {};
    return containerItems(container).includes(name) || [...list(io, "dataInputs"), ...list(io, "dataOutputs")].some((item) => item.id === name);
  });
}

/** The arrows of the User Task `node` where its Properties and every Data Input Association have the exact form, else `null`. */
function drawnArrows(nodes: ReadonlyMap<string, ModelNode>, node: ModelNode, properties: readonly ElementRecord[],
  referrers: (target: ElementRecord) => readonly ElementRecord[]): readonly ElementRecord[] | null {
  const { element } = node;
  const arrows = list(element, "dataInputAssociations");
  const containers = enclosing(nodes, node);
  const exact = element.ioSpecification === undefined &&
    properties.every((property) => optionalId(property) !== null && carriesOnly(property, propertyKeys)) &&
    arrows.every((arrow) => {
      const [source, ...others] = list(arrow, "sourceRef");
      return carriesOnly(arrow, arrowKeys) && source !== undefined && others.length === 0 &&
        properties.some((property) => arrow.targetRef === property) && accessibleSource(containers, source);
    }) &&
    properties.every((property) => referrers(property).every((referrer) => arrows.includes(referrer)));
  return exact ? arrows : null;
}

export function drawnData(definitions: ElementRecord, nodes: ReadonlyMap<string, ModelNode>, selected: boolean): DrawnData {
  const accepted = new Map<ElementRecord, readonly ElementRecord[]>();
  const ignored = new Set<ElementRecord>();
  const notices: ReaderNotice[] = [];
  const tasks = !selected ? [] : [...nodes.values()].filter((node) =>
    node.kind === FlowElementKind.UserTask && list(node.element, "properties").length > 0);
  if (tasks.length === 0) return { properties: accepted, ignored, notices };
  const referrers = referrersOf(definitions);
  for (const node of tasks) {
    const properties = list(node.element, "properties");
    const arrows = drawnArrows(nodes, node, properties, (target) => referrers.get(target) ?? []);
    if (arrows === null) continue;
    accepted.set(node.element, properties);
    for (const arrow of arrows) {
      ignored.add(arrow);
      notices.push({ code: "reader.dataArrowIgnored", element: requireId(node.element), detail: requireId(list(arrow, "sourceRef")[0]!) });
    }
  }
  return { properties: accepted, ignored, notices };
}
