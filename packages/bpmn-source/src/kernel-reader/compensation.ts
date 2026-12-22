import { asElement } from "../moddle-graph.js";
import type { ElementRecord } from "../moddle-graph.js";
import { firstDefinition, isCompensationDefinition } from "./events.js";
import { list, optionalId, requireId } from "./model.js";
import type { CompensationSubject, ModelNode } from "./model.js";
import { compareIds, ctor } from "./wire.js";

export type CompensationIndex = Readonly<{
  subjects: ReadonlyArray<CompensationSubject>;
  handlers: ReadonlySet<string>;
}>;

const isEventSubProcess = (element: ElementRecord): boolean =>
  element.$type === "bpmn:SubProcess" && element.triggeredByEvent === true;

function startOf(subProcess: ElementRecord): ElementRecord | undefined {
  return list(subProcess, "flowElements").find((element) => element.$type === "bpmn:StartEvent");
}

/**
 * Compensation handlers are read from the model's Associations (an Activity subject's boundary Event linked to its
 * handler) and from compensation Event Sub-Processes (whose subject is the enclosing Sub-Process). Subjects are
 * ordered by subject id, the order the kernel starts handlers in when nothing else separates them. A handler stays in
 * the container that declares it; where it may sit relative to its subject is admission's
 * (`compensation.handlerPlacement`). CIB links an Association only from a scope that holds both its boundary and its
 * handler (`BpmnParse.java:848-883`, CIB-LIM-0060), so each Association keeps the container declaring it, a Process or a
 * Sub-Process (`CompensationAssociation.declaredIn`), for admission to check (`compensation.associationScope`). A
 * handler that names no flow node is left to admission (`il.reference`), and so is an Association naming an Event
 * Sub-Process whose start is not a Compensation start (`compensation.handlerEventSubProcessStart`).
 */
export function indexCompensation(
  nodes: ReadonlyMap<string, ModelNode>,
  containers: ReadonlyArray<ElementRecord>,
): CompensationIndex {
  const subjects: CompensationSubject[] = [];
  for (const container of containers) {
    for (const artifact of list(container, "artifacts")) {
      if (artifact.$type !== "bpmn:Association") continue;
      const boundary = asElement(artifact.sourceRef);
      const handler = asElement(artifact.targetRef);
      if (boundary?.$type !== "bpmn:BoundaryEvent" || handler === undefined || !isCompensationDefinition(firstDefinition(boundary))) continue;
      const subject = asElement(boundary.attachedToRef);
      if (subject === undefined) continue;
      subjects.push({
        subject: requireId(subject),
        handler: requireId(handler),
        boundary: requireId(boundary),
        container: nodes.get(requireId(handler))?.container ?? container,
        declaredIn: ctor(container.$type === "bpmn:Process" ? "process" : "scope", { id: requireId(container) }),
      });
    }
    for (const element of list(container, "flowElements")) {
      if (!isEventSubProcess(element)) continue;
      const start = startOf(element);
      if (start === undefined || !isCompensationDefinition(firstDefinition(start))) continue;
      const subjectId = optionalId(container);
      if (subjectId === null) continue;
      subjects.push({ subject: subjectId, handler: requireId(element), boundary: null, container, declaredIn: null });
    }
  }
  subjects.sort((left, right) => compareIds(left.subject, right.subject));
  return { subjects, handlers: new Set(subjects.map((entry) => entry.handler)) };
}
