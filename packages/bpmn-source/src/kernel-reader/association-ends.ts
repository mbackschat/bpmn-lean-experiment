/**
 * Which items the two ends of a Data Association may name (BPMN 2.0.2 §10.4.1): an input association fills an item of its
 * own Activity or Event, an output association copies one out, and the other end is an item of a Scope around the element.
 * The drawn data arrows (`drawn-data.ts`) ask the same question of their far end.
 */
import { asElement } from "../moddle-graph.js";
import type { ElementRecord } from "../moddle-graph.js";
import {
  FlowElementKind, ReadRefusal, ReadRefusalCode, containerItems, dataStoreOf, isUnboundReference, itemName, list, optionalId, requireId,
} from "./model.js";
import type { ModelNode, ReadContext } from "./model.js";
import { assertNever } from "./wire.js";

/** The Process and Sub-Processes around `node`, whose items its Data Associations may name. */
export function scopesAround(nodes: ReadonlyMap<string, ModelNode>, node: ModelNode): ElementRecord[] {
  const containers = [node.container];
  for (let parent = node.parent; parent !== null;) {
    const outer = nodes.get(parent);
    if (outer === undefined) break;
    containers.push(outer.container);
    parent = outer.parent;
  }
  return containers;
}

/** The ids of `items`; one without an id is the end of no association. */
const idsOf = (items: ReadonlyArray<ElementRecord | undefined>): string[] =>
  items.flatMap((item) => (item === undefined ? [] : [optionalId(item)])).filter((id) => id !== null);

/** The Data Inputs or Data Outputs an element's `ioSpecification` declares, by id. */
const parameterIds = (element: ElementRecord, key: "dataInputs" | "dataOutputs"): string[] => idsOf(list(asElement(element.ioSpecification) ?? {}, key));

/**
 * Whether `end` is an item one of `containers` declares, or a Data Store or a reference to one drawn in one of them. A Data
 * Object Reference that names no Data Object is no item.
 */
export function isItemOf(containers: readonly ElementRecord[], end: ElementRecord): boolean {
  if (end.$type === "bpmn:DataStore") return true;
  if (end.$type === "bpmn:DataStoreReference") return containers.some((container) => list(container, "flowElements").includes(end));
  if (optionalId(end) === null || isUnboundReference(end)) return false;
  const name = itemName(end);
  return containers.some((container) =>
    [...containerItems(container), ...parameterIds(container, "dataInputs"), ...parameterIds(container, "dataOutputs")].includes(name));
}

/** The element's own items each end of its associations may name, by id. */
type OwnEnds = Readonly<{
  /** What an input association may fill, and what it may take a value from beside the items around the element. */
  filled: readonly string[];
  takenFrom: readonly string[];
  /** What an output association may copy out, and what it may write beside the items around the element. */
  copied: readonly string[];
  writtenTo: readonly string[];
}>;

/** A Multi-Instance loop gives its Activity the item it takes from the collection, and collects the one the Activity writes. */
function activityEnds(element: ElementRecord, content: readonly string[]): OwnEnds {
  const loop = asElement(element.loopCharacteristics);
  const [taken, collected] = [idsOf([asElement(loop?.inputDataItem)]), idsOf([asElement(loop?.outputDataItem)])];
  const inputs = parameterIds(element, "dataInputs");
  return {
    filled: [...inputs, ...idsOf(list(element, "properties")), ...content],
    takenFrom: taken,
    copied: [...parameterIds(element, "dataOutputs"), ...inputs, ...collected, ...content],
    writtenTo: collected,
  };
}

/** `null` for a node that has no Data Associations. */
function ownEnds({ element, kind }: ModelNode): OwnEnds | null {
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
      return activityEnds(element, []);
    case FlowElementKind.SubProcess:
    case FlowElementKind.Transaction:
      return activityEnds(element, containerItems(element));
    case FlowElementKind.StartEvent:
    case FlowElementKind.IntermediateCatchEvent:
    case FlowElementKind.BoundaryEvent:
      return { filled: [], takenFrom: [], copied: idsOf(list(element, "dataOutputs")), writtenTo: [] };
    case FlowElementKind.EndEvent:
    case FlowElementKind.IntermediateThrowEvent:
      return { filled: idsOf(list(element, "dataInputs")), takenFrom: [], copied: [], writtenTo: [] };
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
 * Refuses a Data Association with any other end (`source.dataAssociationEnd`): BPMN gives the copy no meaning, and an
 * Activity whose source stayed absent would wait for ever. Admission has its own refusal for three far ends, which it
 * keeps: a Data Store (`data.store`), a Data Object Reference without its Data Object (`data.objectReferenceUnbound`) and
 * an item of a Sub-Process that does not contain the element (`data.itemInaccessible`).
 */
export function requireAssociationEnds(ctx: ReadContext): void {
  const nodes = [...ctx.nodes.values()];
  const scopeItems = new Set(nodes.flatMap(({ element, kind }) =>
    (kind === FlowElementKind.SubProcess || kind === FlowElementKind.Transaction ? containerItems(element) : [])));
  const refusedLater = (end: ElementRecord): boolean => dataStoreOf(end) !== null || isUnboundReference(end) || scopeItems.has(itemName(end));
  for (const node of nodes) {
    const own = ownEnds(node);
    if (own === null) continue;
    const containers = scopesAround(ctx.nodes, node);
    const refuse = (name: string, end: ElementRecord, reason: string): never => {
      throw new ReadRefusal(ReadRefusalCode.SourceDataAssociationEnd, requireId(node.element), `${name} ${requireId(end)} is no item ${reason}`);
    };
    const requireOwn = (items: readonly string[], end: ElementRecord, name: string, reason: string): void => {
      if (!items.includes(itemName(end))) refuse(name, end, reason);
    };
    const requireAround = (items: readonly string[], end: ElementRecord, name: string): void => {
      if (!items.includes(itemName(end)) && !isItemOf(containers, end) && !refusedLater(end)) refuse(name, end, "of a Scope around its element");
    };
    for (const association of ctx.dataInputAssociations(node.element)) {
      requireOwn(own.filled, association.targetRef as ElementRecord, "dataInputAssociation.targetRef", "its element fills");
      for (const source of list(association, "sourceRef")) requireAround(own.takenFrom, source, "dataInputAssociation.sourceRef");
    }
    for (const association of ctx.dataOutputAssociations(node.element)) {
      for (const source of list(association, "sourceRef")) requireOwn(own.copied, source, "dataOutputAssociation.sourceRef", "its element copies out");
      requireAround(own.writtenTo, association.targetRef as ElementRecord, "dataOutputAssociation.targetRef");
    }
  }
}
