import { asElement } from "../moddle-graph.js";
import type { ElementRecord } from "../moddle-graph.js";
import { declaredImplementation, executionListeners } from "./binding.js";
import { javaTrim, valueSource, type ParameterMappings } from "./data.js";
import { scopesAround } from "./association-ends.js";
import { FlowElementKind, type Built, type ModelNode, type ReadContext, type ReaderNotice } from "./model.js";
import { list, optionalId, requireId, shortened } from "./model.js";
import { assertNever, literalSource, type KernelJson } from "./wire.js";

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
 * which CIB reads from the element's extensions (`DefaultFailedJobParseListener.java:181-205`). `activity` is the element
 * itself or, for loop characteristics, the Activity they stand in, whose kind decides whether CIB reads a cycle.
 */
export function jobSettings(ctx: ReadContext, element: ElementRecord, activity = element): Readonly<{ exclusive: boolean | null; retryCycles: KernelJson[] }> {
  const exclusive = ctx.attribute(element, "exclusive");
  // Read in any case, so that an ignored cycle is not refused as an extension nobody knows.
  const cycles = retryCycles(ctx, element);
  return { exclusive: exclusive === null ? null : exclusive === "true", retryCycles: retryCycleIgnored(activity) ? [] : cycles };
}

/**
 * CIB's `DefaultFailedJobParseListener` has a method for every flow node of CIB that can have a job except the Manual Task,
 * so it reads no cycle there, neither the task's nor its loop's, and any text deploys (CIB-LIM-0219).
 */
const retryCycleIgnored = (activity: ElementRecord): boolean => activity.$type === "bpmn:ManualTask";

const activity = /^bpmn:(?:.*Task|.*SubProcess|CallActivity|Transaction)$/u;
const task = /Task$/u;

/**
 * A notice for each Activity whose own retry cycle or whose loop's counts for nothing: the first one that says anything. At a
 * Manual Task none counts; elsewhere the Activity's own needs its own asynchronous mark and the loop's the loop's
 * (`DefaultFailedJobParseListener.java:161-179`, the kernel's `retryCycleOf`), and the program holds the cycle all the same. A
 * Sub-Process or Call Activity gets a code of its own, since a mark there would not make the cycle count for the steps inside.
 *
 * One with the mark is told where work inside fails by itself. CIB runs that work in the job of the mark, up to the next wait,
 * and so counts it by this cycle, while the kernel counts it by the step's own (CIB-EXT-0049).
 */
export const retryCycleNotices = (ctx: ReadContext): ReaderNotice[] =>
  [...ctx.nodes.values()].flatMap(({ element }) => {
    if (typeof element.$type !== "string" || !activity.test(element.$type)) return [];
    const code = retryCycleIgnored(element) ? "reader.retryCycleIgnored"
      : task.test(element.$type) ? "reader.retryCycleNotAsynchronous" : "reader.retryCycleNotInside";
    const stated = holders(element).flatMap((holder) => {
      const { asyncBefore, asyncAfter } = asyncContinuations(ctx, holder);
      const counts = !retryCycleIgnored(element) && (asyncBefore || asyncAfter);
      return ctx.extensions(holder, "failedJobRetryTimeCycle").map((cycle) => ({ counts, text: cycleText(cycle).trim() }));
    }).filter(({ text }) => text !== "");
    const told = (named: ReaderNotice["code"], text: string): ReaderNotice[] => [{ code: named, element: requireId(element), detail: shortened(text) }];
    const lost = stated.find(({ counts }) => !counts);
    if (lost !== undefined) return told(code, lost.text);
    const [own] = stated;
    return own !== undefined && !task.test(element.$type) && worksInside(ctx, element) ? told("reader.retryCycleOwnJobOnly", own.text) : [];
  });

/** An Activity and its loop, each of which can hold a retry cycle and the marks it needs. */
function holders(element: ElementRecord): ElementRecord[] {
  const loop = asElement(element.loopCharacteristics);
  return loop === undefined ? [element] : [element, loop];
}

/**
 * Whether a step at any depth inside `container` fails by itself and has no job of its own, nor a Sub-Process between the two. What a
 * called Process runs is not known here. The reader does not follow the flows, so a step behind a wait or behind an asynchronous
 * continuation counts as well, and the notice's words except it.
 */
const worksInside = (ctx: ReadContext, container: ElementRecord): boolean =>
  container.$type === "bpmn:CallActivity" || [...ctx.nodes.values()].some((node) => {
    const scopes = scopesAround(ctx.nodes, node);
    const depth = scopes.indexOf(container);
    return depth >= 0 && failsByItself(ctx, node) &&
      ![node.element, ...scopes.slice(0, depth)].some((step) => holders(step).some((holder) => asyncContinuations(ctx, holder).asyncBefore));
  });

/** An external task only waits, for a worker who states the retries (`ExternalTaskActivityBehavior.java:48-55`, `ExternalTaskEntity.java:402-421`). */
const isExternal = (ctx: ReadContext, element: ElementRecord): boolean => declaredImplementation(ctx, element)?.family === "externalTask";

function failsByItself(ctx: ReadContext, { element, kind }: ModelNode): boolean {
  switch (kind) {
    case FlowElementKind.ScriptTask: case FlowElementKind.CallActivity:
      return true;
    case FlowElementKind.ServiceTask: case FlowElementKind.SendTask:
      return !isExternal(ctx, element);
    case FlowElementKind.BusinessRuleTask:
      return ctx.attribute(element, "decisionRef") === null && !isExternal(ctx, element);
    case FlowElementKind.EndEvent: case FlowElementKind.IntermediateThrowEvent:
      return list(element, "eventDefinitions").some((definition) =>
        definition.$type === "bpmn:MessageEventDefinition" && declaredImplementation(ctx, definition) !== null && !isExternal(ctx, definition));
    case FlowElementKind.StartEvent: case FlowElementKind.IntermediateCatchEvent: case FlowElementKind.BoundaryEvent: case FlowElementKind.Task:
    case FlowElementKind.ManualTask: case FlowElementKind.UserTask: case FlowElementKind.ReceiveTask:
    case FlowElementKind.SubProcess: case FlowElementKind.Transaction: case FlowElementKind.ExclusiveGateway:
    case FlowElementKind.InclusiveGateway: case FlowElementKind.ParallelGateway: case FlowElementKind.EventBasedGateway:
    case FlowElementKind.SequenceFlow: case FlowElementKind.DataDeclaration:
      return false;
  }
  return assertNever(kind);
}

const cycleText = (cycle: ElementRecord): string => typeof cycle.$body === "string" ? cycle.$body : "";

/**
 * The texts of an element's `camunda:failedJobRetryTimeCycle` elements in document order; a second, which CIB's
 * `elementNS` refuses (`Element.java:109-111`), is carried for admission to refuse (`job.retryCycleRepeated`). A text
 * is an expression where CIB's `StringUtil.isExpression` holds, its trimmed form beginning `${` or `#{`
 * (`ParseUtil.java:80-84`), not wherever a marker appears, since CIB reads any other text as intervals.
 */
function retryCycles(ctx: ReadContext, element: ElementRecord): KernelJson[] {
  return ctx.extensions(element, "failedJobRetryTimeCycle").map((cycle) => {
    const text = cycleText(cycle);
    return /^[#$]\{/u.test(javaTrim(text)) ? valueSource(text) : literalSource(text);
  });
}

/** The elements whose `camunda:taskPriority` CIB reads, an external task's (`BpmnParse.java:2559`). */
const taskPriorityElements: readonly string[] = ["bpmn:ServiceTask", "bpmn:BusinessRuleTask", "bpmn:SendTask"];

/**
 * An element's or a process's priorities: `camunda:jobPriority`, which CIB reads on every flow node and process
 * (`BpmnParse.java:1915`, `:631`), and `camunda:taskPriority` where `task` holds, on a process (`:632`) and on an
 * implementation element's activity, where CIB reads it for an external task. A Message Event Definition's
 * `taskPriority` stays unconsumed, refused as a retained extension. Admission refuses both (`job.priority`,
 * `work.taskPriority`).
 */
export function priorities(ctx: ReadContext, element: ElementRecord, task: boolean): KernelJson {
  const job = ctx.attribute(element, "jobPriority");
  const external = task ? ctx.attribute(element, "taskPriority") : null;
  return { job: job === null ? null : valueSource(job), task: external === null ? null : valueSource(external) };
}

/**
 * An Event's or Gateway's `EventEnvelope`: its asynchronous continuations and job settings, which CIB parses on every
 * Event and Gateway (`BpmnParse#parseAsynchronousContinuation`), and `parameters`, its `camunda:inputOutput` where CIB
 * parses one, an intermediate catch or throw and an End (`BpmnParse.java:782`, `:1426`, `:2135`, `:3217`); `null`
 * elsewhere, where CIB ignores the block or refuses it at deployment and it stays unconsumed for admission's inert table.
 */
export function eventEnvelope(ctx: ReadContext, element: ElementRecord, parameters: ParameterMappings | null): KernelJson {
  return {
    ...asyncContinuations(ctx, element),
    ...jobSettings(ctx, element),
    inputs: parameters?.inputs ?? [],
    outputs: parameters?.outputs ?? [],
    priorities: priorities(ctx, element, false),
    listeners: executionListeners(ctx, element),
  };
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
    standardLoop: null,
    priorities: priorities(ctx, element, typeof element.$type === "string" && taskPriorityElements.includes(element.$type)),
    listeners: executionListeners(ctx, element),
    ...extra,
    boundaries,
  };
}
