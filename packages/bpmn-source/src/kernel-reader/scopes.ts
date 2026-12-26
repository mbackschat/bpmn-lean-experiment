import type { ElementRecord } from "../moddle-graph.js";
import { envelopeFor, headerOf } from "./build.js";
import { eventSubProcessSubscription, firstDefinition } from "./events.js";
import { FlowElementKind, containerItems, list, requireId, text } from "./model.js";
import type { Built, ModelNode, ReadContext } from "./model.js";
import { inputOutputParameters } from "./data.js";
import { readActivityData } from "./work.js";
import { assertNever, ctor, DeploymentForm } from "./wire.js";
import type { KernelJson } from "./wire.js";

/**
 * Children of one container: its own nodes in document order, then the compensation handlers it holds in subject order,
 * each once, however many subjects name it.
 */
export function childIds(ctx: ReadContext, container: ElementRecord): string[] {
  const compensationBoundaries = new Set(ctx.compensation.map((entry) => entry.boundary));
  const own = ctx.childrenOf(container)
    .filter((node) => !compensationBoundaries.has(requireId(node.element)) && !ctx.handlers.has(requireId(node.element)))
    .map((node) => requireId(node.element));
  const handled = ctx.compensation.filter((entry) => entry.container === container);
  return [...own, ...new Set([...handled.filter((entry) => entry.boundary !== null), ...handled.filter((entry) => entry.boundary === null)]
    .map((entry) => entry.handler))];
}

/**
 * An Event Sub-Process's kind, from its start Event with a definition wherever that start stands among its start Events,
 * else from its first. Admission refuses one without a triggered start (`scope.eventSubProcess.withoutTrigger`) and one
 * with a second start (`start.subProcessCombination`), so neither verdict depends on document order.
 */
function eventSubProcessKind(ctx: ReadContext, node: ModelNode): KernelJson {
  const starts = list(node.element, "flowElements").filter((element) => element.$type === "bpmn:StartEvent");
  const start = starts.find((candidate) => firstDefinition(candidate) !== null) ?? starts[0];
  return ctor("eventSubProcess", { start: eventSubProcessSubscription(ctx, start), interrupting: start?.isInterrupting !== false });
}

/**
 * BPMN 2.0.2 `tTransactionMethod` (Semantic.xsd): `##Compensate`, its default, `##Image`, `##Store`, or any URI. Both
 * union members collapse whitespace (XSD Part 2 §4.3.6), so the lexical value is read collapsed.
 */
function transactionMethod(element: ElementRecord): KernelJson {
  const method = (text(element, "method") ?? "##Compensate").replace(/[\t\n\r ]+/gu, " ").trim();
  if (method === "##Compensate") return "compensate";
  if (method === "##Image") return "image";
  if (method === "##Store") return "store";
  return ctor("other", { uri: method });
}

type ScopeKind = FlowElementKind.SubProcess | FlowElementKind.Transaction;

function scopeKind(ctx: ReadContext, node: ModelNode, kind: ScopeKind): KernelJson {
  switch (kind) {
    case FlowElementKind.Transaction:
      return ctor("transaction", { payload: { method: transactionMethod(node.element) } });
    case FlowElementKind.SubProcess:
      return node.element.triggeredByEvent === true ? eventSubProcessKind(ctx, node) : "embedded";
  }
  return assertNever(kind);
}

export function readScope(ctx: ReadContext, node: ModelNode, kind: ScopeKind): Built {
  const id = requireId(node.element);
  const data = readActivityData(ctx, node.element, true);
  // CIB refuses `camunda:inputOutput` on an Event Sub-Process, an empty block included (`BpmnParse.java:4837-4840`),
  // which the IL carries as no parameter at all.
  if (node.element.triggeredByEvent === true && ctx.extensions(node.element, "inputOutput").length > 0) {
    ctx.noteDeploymentFact(DeploymentForm.EventSubProcessInputOutput, id);
  }
  const payload = {
    kind: scopeKind(ctx, node, kind),
    children: childIds(ctx, node.element),
    localVariables: inputOutputParameters(ctx, node.element).targets,
    items: containerItems(node.element),
  };
  return {
    kind: "element",
    id,
    build: (boundaries) => ctor("scope", {
      header: headerOf(node, kind),
      payload: { ...payload, envelope: envelopeFor(ctx, node.element, data, boundaries) },
    }),
  };
}
