import { asElement } from "../moddle-graph.js";
import type { ElementRecord } from "../moddle-graph.js";
import type { Built, ModelNode, ReadContext } from "./model.js";
import { optionalId, requireId } from "./model.js";
import type { KernelJson } from "./wire.js";

/** A read element's identifier is the one its author wrote, so its origin names that identifier in the root process. */
export const headerOf = (node: ModelNode, sourceType: string): KernelJson => {
  const id = requireId(node.element);
  return { id, origin: { definition: null, sourceId: id }, sourceType, parent: node.parent };
};

/** The `default` flow an Activity or Gateway names, `null` when it names none. */
export const defaultFlowOf = (element: ElementRecord): string | null => optionalId(asElement(element.default) ?? {});

export const fixed = (id: string, element: KernelJson): Built => ({ kind: "element", id, build: () => element });

/** CIB `BpmnParse#isAsyncBefore`/`#isAsyncAfter`: exactly the text `true`, and `camunda:async` is `asyncBefore`. */
export function asyncContinuations(ctx: ReadContext, element: ElementRecord): Readonly<{ asyncBefore: boolean; asyncAfter: boolean }> {
  const legacy = ctx.attribute(element, "async") === "true";
  const before = ctx.attribute(element, "asyncBefore") === "true";
  return { asyncBefore: legacy || before, asyncAfter: ctx.attribute(element, "asyncAfter") === "true" };
}

/**
 * The settings of the jobs an element's asynchronous continuations create, each as written: `camunda:exclusive`, read as
 * CIB's `BpmnParse#isExclusive` reads it, exactly `true` is true, and the texts of `camunda:failedJobRetryTimeCycle`,
 * which CIB reads from the element's extensions (`DefaultFailedJobParseListener.java:181-205`).
 */
export function jobSettings(ctx: ReadContext, element: ElementRecord): Readonly<{ exclusive: boolean | null; retryCycles: string[] }> {
  const exclusive = ctx.attribute(element, "exclusive");
  return { exclusive: exclusive === null ? null : exclusive === "true", retryCycles: retryCycles(ctx, element) };
}

/**
 * The texts of an element's `camunda:failedJobRetryTimeCycle` elements in document order; a second, which CIB's
 * `elementNS` refuses (`Element.java:109-111`), is carried for admission to refuse (`job.retryCycleRepeated`).
 */
export function retryCycles(ctx: ReadContext, element: ElementRecord): string[] {
  return ctx.extensions(element, "failedJobRetryTimeCycle").map((cycle) => typeof cycle.$body === "string" ? cycle.$body : "");
}

/**
 * A `camunda:formRef` with its `formRefBinding` and `formRefVersion`, each as written (`BpmnParse.java:2851-2886`); the two
 * are read only beside a `formRef`, so without one they stay unconsumed and the reader refuses them.
 */
export function formRef(ctx: ReadContext, element: ElementRecord): KernelJson {
  const key = ctx.attribute(element, "formRef");
  if (key === null) return null;
  return { key, binding: ctx.attribute(element, "formRefBinding"), version: ctx.attribute(element, "formRefVersion") };
}

/** An Activity's or Scope's envelope around its flow lists; `extra` overrides the empty mapping defaults. */
export function envelopeFor(
  ctx: ReadContext,
  element: ElementRecord,
  extra: Readonly<Record<string, KernelJson>>,
  boundaries: KernelJson[],
): KernelJson {
  const id = requireId(element);
  // Every handler, so that admission sees a second one (`compensation.handlerCount`) instead of the reader erasing it.
  const subjects = ctx.compensation.filter((entry) => entry.subject === id);
  const handlers = subjects.map((entry) => entry.handler);
  const associations = subjects.flatMap((entry) => (entry.declaredIn === null ? [] : [{ handler: entry.handler, declaredIn: entry.declaredIn }]));
  return {
    incoming: ctx.incoming(id),
    outgoing: ctx.outgoing(id),
    inputs: [],
    outputs: [],
    multiInstance: null,
    compensationHandlers: handlers,
    compensationAssociations: associations,
    forCompensation: element.isForCompensation === true,
    defaultFlow: defaultFlowOf(element),
    ...asyncContinuations(ctx, element),
    ...jobSettings(ctx, element),
    structuredInputs: [],
    structuredOutputs: [],
    standardLoop: null,
    ...extra,
    boundaries,
  };
}
