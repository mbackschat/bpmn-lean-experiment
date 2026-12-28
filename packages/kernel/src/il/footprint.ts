/**
 * Read and write footprints, transcribed from `Kernel/IL/Footprint.lean`: what an element reads and writes,
 * over-approximated where the text cannot show it, from what it reads (`il/reads.ts`, re-exported here as the Lean module
 * re-exports `Kernel.IL.Reads`). `admission/flow.ts` compares branch
 * footprints for `BranchSchedule.OrderInvariant`, and `writes` is the one account of what an element writes, which that
 * closure walk and `feature/compensation.ts`'s data dependency both read. The mechanisms whose units those comparisons
 * pair (`QueuingMechanism`) are listed here once.
 */
import {
  allVariables,
  copiedMappings,
  ConditionalRetrigger,
  DeliveryVariables,
  SignalPayload,
  LocalValues,
  SubmissionRule,
  TechnicalFailure,
  assertNever,
  elementActivity,
  elementEnvelope,
  elementEvent,
  elementOutgoing,
  elementScope,
  elementStart,
  eventPayloadCatch,
  eventPayloadThrow,
  programElement,
  programFlow,
  programFramesElement,
  scopeKindStart,
  throwView,
  triggerView,
  workCall,
  workIsExternalTask,
  workIsService,
  workIsUser,
  workReceive,
  workResults,
  userPropertyWrites,
  workUser,
  type ConditionTrigger,
  type Element,
  type ElementId,
  type Program,
  type Subscription,
} from "./types.js";
import {
  armingReads, beginReads, expressionReads, loopEntryReads, mappingReads, meets, multiInstanceItemUnder, noNames, releaseReads, retryReads, union,
  type NameSet,
} from "./reads.js";
import { workReader, workService, type ExternalErrorDefinition } from "./types/work.js";

export { beginReads, expressionReads, mappingReads, meets, noNames, releaseReads, union, type NameSet };

/** What a branch reads and writes within one closure. */
export type Footprint = Readonly<{ reads: NameSet; writes: NameSet }>;

export const joined = (left: Footprint, right: Footprint): Footprint =>
  ({ reads: union(left.reads, right.reads), writes: union(left.writes, right.writes) });

/** Whether one branch's writes meet the other's reads or writes, in either direction. */
export const races = (left: Footprint, right: Footprint): boolean =>
  meets(left.writes, union(right.reads, right.writes)) || meets(right.writes, left.reads);

/**
 * The names through which a write ordered against the opening (`opening`) or the end of a Conditional subscription with
 * `trigger` may change what it fires, or which unit fires it, value-blind. Under `edge` every name the condition reads: a
 * write that can only turn it true fires it after the opening and on arrival alike, but under the writer's unit or the
 * opener's, and the units order what the firing begins. Under `eachWrite`, which fires again on every write its filter
 * passes while the condition holds, every name the filter passes, and against the opening, which ignores the filter, the
 * names the condition reads too.
 */
export function conditionNames(retrigger: ConditionalRetrigger, opening: boolean, trigger: ConditionTrigger): NameSet {
  const reads = expressionReads(trigger.condition);
  switch (retrigger) {
    case ConditionalRetrigger.EachWrite: {
      const filtered: NameSet = trigger.variableName !== null ? { names: [trigger.variableName], all: false } : { names: [], all: true };
      return opening ? union(reads, filtered) : filtered;
    }
    case ConditionalRetrigger.Edge:
      return reads;
  }
  return assertNever(retrigger);
}

/**
 * Whether what `subscription` catches may carry variables of its own, input data whose names admission cannot know: under
 * `DeliveryVariables.Installs` a Message's (CIB-EXT-0025), under `SignalPayload.Variables` a Signal's (CIB-EXT-0043).
 */
export function carriesVariables(program: Program, subscription: Subscription): boolean {
  const view = triggerView(subscription.trigger);
  return (view.message !== null && program.options.deliveryVariables === DeliveryVariables.Installs) ||
    (view.signal !== null && program.options.signalPayload === SignalPayload.Variables);
}

/**
 * Whether an Event Sub-Process writes every name when its start begins it: the begin writes a delivery's own variables
 * (`carriesVariables`) outward from the new occurrence (`step.ts#writeStart`).
 */
export function deliveredWrites(program: Program, element: Element): boolean {
  const scope = elementScope(element);
  const start = scope === null ? null : scopeKindStart(scope[1].kind);
  return start !== null && carriesVariables(program, start);
}

/** What the conditions of `element`'s outgoing flows read. */
const outflowReads = (program: Program, element: Element): NameSet => elementOutgoing(element).flatMap((id) => {
  const condition = programFlow(program, id)?.condition ?? null;
  return condition === null ? [] : [condition];
}).reduce((found, condition) => union(found, expressionReads(condition)), noNames);

/** What `element` reads as it leaves: its outputs' sources, its outgoing conditions and a failed job's retry cycle (`retryReads`). */
const leavingReads = (program: Program, element: Element): NameSet =>
  union(union(mappingReads(elementEnvelope(element)?.outputs ?? []), outflowReads(program, element)), retryReads(element));

/**
 * What `element` reads and writes when it runs through in the closure: it begins, its outputs read their sources and
 * write their targets, a Call maps its inputs and outputs, its outgoing conditions are evaluated, a failed job of it
 * evaluates its retry cycle (`retryReads`), and an Event Sub-Process whose start carries a delivery's variables writes
 * every name (`deliveredWrites`).
 */
export function footprint(program: Program, element: Element): Footprint {
  const outputs = elementEnvelope(element)?.outputs ?? [];
  const activity = elementActivity(element);
  const call = activity === null ? null : workCall(activity[1].work);
  return {
    reads: union(beginReads(program, element), leavingReads(program, element)),
    writes: {
      names: [...outputs.map((mapping) => mapping.target), ...copiedMappings(call?.outputs ?? []).map((mapping) => mapping.target)],
      all: allVariables(call?.outputs ?? []).length > 0 || deliveredWrites(program, element),
    },
  };
}

/**
 * The names a catch writes when it fires: its output mappings' targets and the variables its trigger sets from what it
 * caught, an Error's code and message and an Escalation's code (CIB-EXT-0028).
 */
export function catchWrites(subscription: Subscription): readonly string[] {
  return [...subscription.outputs.map((mapping) => mapping.target), ...triggerView(subscription.trigger).variables];
}

/** The subscription `element` itself is: a catch's, a start's or an Event Sub-Process's start's. */
function ownSubscriptions(element: Element): Subscription[] {
  const event = elementEvent(element);
  const start = elementStart(element);
  const scope = elementScope(element);
  return [event === null ? null : eventPayloadCatch(event[1]), start === null ? null : start[1].subscription,
    scope === null ? null : scopeKindStart(scope[1].kind)].filter((subscription) => subscription !== null);
}

/**
 * What `element` writes when it runs, beside its envelope's and a Call's outputs and an Event Sub-Process start's
 * delivered variables, which need the program's options (`footprint`), and what a boundary writes when it fires
 * (`catchWrites`): its work's results, a User Task's properties' targets, which its entry writes (R-51), its catch's or
 * start's writes, what its Signal throw's receivers install, a Signal's `camunda:in` targets or every name
 * (CIB-EXT-0043), and its loop's output collection. A loop's counters and items stay in scope occurrences of its own.
 */
export function writes(element: Element): NameSet {
  const activity = elementActivity(element);
  const user = activity === null ? null : workUser(activity[1].work);
  const event = elementEvent(element);
  const caught = ownSubscriptions(element);
  const record = event === null ? null : eventPayloadThrow(event[1]);
  const thrown = record === null ? null : throwView(record);
  const collection = elementEnvelope(element)?.multiInstance?.outputCollection ?? null;
  return {
    names: [...(activity === null ? [] : workResults(activity[1].work)), ...(user === null ? [] : userPropertyWrites(user).map(({ target }) => target)),
      ...caught.flatMap(catchWrites), ...(thrown?.installs ?? []),
      ...(collection === null ? [] : [collection])],
    all: thrown?.installsAll === true,
  };
}

/** Whether an external task's worker may write names of its choice in a failed attempt, after which the task stays open (R-N3 E3). */
export function reportsFailures(program: Program, element: Element): boolean {
  const work = elementActivity(element)?.[1].work;
  return work !== undefined && workIsExternalTask(work) && program.options.technicalFailure === TechnicalFailure.Incident;
}

/** The Errors a Service Task declares over its host's report (`feature/work.ts` `definedError`). */
function declaredErrors(element: Element): readonly ExternalErrorDefinition[] {
  const work = elementActivity(element)?.[1].work;
  return (work === undefined ? null : workService(work))?.declared?.errorDefinitions ?? [];
}

/**
 * Whether the result of `element`'s work at a host may write names the model does not show (`feature/work.ts` `effectResult`): every
 * value of a report that raises an Error the task declares, whatever implements the task and whether it has a frame; an
 * external task's worker's variables, under `LocalValues.ActivityLocals` or in a failed attempt (`reportsFailures`); and under
 * `ActivityLocals` the values no output names of a Service Task or a Message throw that has no frame to keep them in, neither
 * its own (`programFramesElement`) nor its instance's.
 */
function reportsNames(program: Program, element: Element): boolean {
  if (reportsFailures(program, element) || declaredErrors(element).length > 0) return true;
  if (program.options.localValues !== LocalValues.ActivityLocals) return false;
  const work = elementActivity(element)?.[1].work, event = elementEvent(element);
  const thrown = event === null ? null : eventPayloadThrow(event[1]);
  const unframed = !programFramesElement(program, element) && (elementEnvelope(element)?.multiInstance ?? null) === null;
  return (work !== undefined && (workIsExternalTask(work) || (workIsService(work) && unframed))) ||
    (thrown !== null && throwView(thrown).effect !== null && unframed);
}

/** What the Errors a Service Task declares evaluate on its host's report (`declaredErrors`). */
const reportReads = (element: Element): NameSet =>
  declaredErrors(element).reduce((found, { expression }) => expression === null ? found : union(found, expressionReads(expression)), noNames);

/**
 * Whether the run chooses names `element` itself writes, so that it may write every name: a User Task's submission under
 * `SubmissionRule.InstallsVariables`, what a host's work reports (`reportsNames`), the operations of a Script Task's script
 * (R-48), and what its own subscription or a Receive Task's Message carries (`carriesVariables`).
 */
export function runNamed(program: Program, element: Element): boolean {
  if (ownSubscriptions(element).some((subscription) => carriesVariables(program, subscription)) || reportsNames(program, element)) return true;
  const work = elementActivity(element)?.[1].work;
  return work !== undefined && ((workIsUser(work) && program.options.submission === SubmissionRule.InstallsVariables) ||
    (workReceive(work) !== null && program.options.deliveryVariables === DeliveryVariables.Installs) || workReader(work)?.script != null);
}

/** Every element declared inside `element`, at any depth. */
export function programInterior(program: Program, element: Element): Element[] {
  const go = (fuel: number, ids: readonly ElementId[]): Element[] =>
    fuel === 0 ? [] : ids.flatMap((id) => {
      const inner = programElement(program, id);
      return inner === null ? [] : [inner, ...go(fuel - 1, elementScope(inner)?.[1].children ?? [])];
    });
  return go(program.elements.length, elementScope(element)?.[1].children ?? []);
}

/** `element`'s own and its boundaries' subscriptions. */
const carriedSubscriptions = (element: Element): Subscription[] =>
  [...(elementEnvelope(element)?.boundaries ?? []).map((boundary) => boundary.subscription), ...ownSubscriptions(element)];

/**
 * What `element`'s own and its boundaries' subscriptions evaluate over their lives: what opening each reads (`armingReads`), its
 * condition, and the keys a Message is matched with as it is delivered (`feature/correlation.ts` `correlationMatches`).
 */
export const heldReads = (element: Element): NameSet =>
  carriedSubscriptions(element).reduce((found, subscription) => {
    const { condition, message } = triggerView(subscription.trigger);
    return [...(condition === null ? [] : [condition.condition]), ...(message?.correlation ?? []).map(({ value }) => value)]
      .reduce((reads, expression) => union(reads, expressionReads(expression)), union(found, armingReads(subscription.trigger)));
  }, noNames);

/**
 * What `element` evaluates between its begin and its leaving, when an input reaches it: through its subscriptions (`heldReads`)
 * and on a report (`reportReads`). What a caller names to select a Message's recipient is none of it: it is the command's condition, which
 * no part of the model states and `element` is not given (COMPENSATION-SEMANTICS-SPEC I1 (c)).
 */
const servedReads = (element: Element): NameSet => union(heldReads(element), reportReads(element));

/**
 * What `element` itself reads and writes over its whole run, over-approximated: the IL's one account of its run
 * (`footprint`, with its work's own reads, `workReads`), what it evaluates when an input reaches it (`servedReads`), what it writes when it runs (`writes`) and what its boundaries
 * write when they fire (`catchWrites`), a Multi-Instance element's output data item, every name where the run chooses the
 * names it (`runNamed`) or a boundary of it (`carriesVariables`) writes, and every name for work whose data the model does
 * not show, a plain or Manual Task (none of User, Service, Call, Receive, Script or Business Rule work), as COMPENSATION-SEMANTICS-SPEC D1 (c)
 * reads it: the account says such work touches no name, which holds for the closure, not for §13.5.5's dependency.
 */
export function runData(program: Program, element: Element): Footprint {
  const attached = (elementEnvelope(element)?.boundaries ?? []).map((boundary) => boundary.subscription);
  const boundaries = attached.flatMap(catchWrites);
  const item = elementEnvelope(element)?.multiInstance?.outputDataItem ?? null;
  const chosen = runNamed(program, element) || attached.some((subscription) => carriesVariables(program, subscription));
  const caught: Footprint = { reads: servedReads(element), writes: union(writes(element), { names: [...boundaries, ...(item === null ? [] : [item])], all: chosen }) };
  const activity = elementActivity(element);
  let work: Footprint = { reads: noNames, writes: noNames };
  if (activity !== null) {
    const kind = activity[1].work;
    const abstract = !(workIsUser(kind) || workIsService(kind) || workCall(kind) !== null || workReceive(kind) !== null || workReader(kind) !== null);
    work = { reads: { names: [], all: abstract }, writes: { names: [], all: abstract } };
  }
  return joined(joined(footprint(program, element), caught), work);
}

/**
 * What a run of the compensation subject `subject` reads and writes, §13.5.5's data dependency, which
 * `feature/compensation.ts`'s `precedes` and admission's compensation order both read: its own and, for a Scope, its
 * interior's.
 */
export function subjectData(program: Program, subject: ElementId): Footprint {
  const element = programElement(program, subject);
  return element === null ? { reads: noNames, writes: noNames }
    : [element, ...programInterior(program, element)].reduce((found, inner) => joined(found, runData(program, inner)), { reads: noNames, writes: noNames });
}

/**
 * What a run of `subject` may read once it has begun, of what `subjectData` says it reads: all but what one occurrence evaluates
 * only as it begins (`beginReads`). Nothing is left out for work whose data the model does not show, for a subject that begins
 * more than once (a loop) and for one that may wait Ready, whose inputs are read again at its release (`releaseReads`).
 */
export function laterReads(program: Program, subject: ElementId): NameSet {
  const element = programElement(program, subject);
  const envelope = element === null ? null : elementEnvelope(element);
  const released = element === null ? noNames : releaseReads(program, element);
  if (element === null || envelope === null || envelope.multiInstance !== null || envelope.standardLoop !== null || released.all || released.names.length > 0 ||
    (runData(program, element).reads.all && !beginReads(program, element).all)) return subjectData(program, subject).reads;
  return programInterior(program, element).reduce((found, inner) => union(found, runData(program, inner).reads),
    union(leavingReads(program, element), servedReads(element)));
}

/** The variables the filters of `subscriptions`' Conditional Events name (`camunda:variableName`). */
const filterNames = (subscriptions: readonly Subscription[]): NameSet => ({
  names: subscriptions.flatMap((subscription) => {
    const name = triggerView(subscription.trigger).condition?.variableName ?? null;
    return name === null ? [] : [name];
  }),
  all: false,
});

/** The names a Receive Task's outputs read its Data Outputs by, which name no variable. */
export function receivedNames(element: Element): string[] {
  const activity = elementActivity(element);
  return ((activity === null ? null : workReceive(activity[1].work))?.dataOutputs ?? []).map((output) => output.name ?? output.id);
}

/**
 * Every variable the model names at `element`, in the scope around it or inside it: what the account of its run holds
 * (`runData`), and what that account only counts as every name or leaves out, since no order turns on it: what a loop reads
 * and the local it holds an item in, the locals its inputs bind, the variable a Conditional Event's filter names, and what
 * a Start Event's form and initiator write.
 */
export function namedHere(program: Program, element: Element): Footprint {
  const binding = program.options.multiInstanceBinding;
  const envelope = elementEnvelope(element);
  const loop = envelope?.multiInstance ?? null;
  const item = loop === null ? null : multiInstanceItemUnder(loop, binding);
  const looped = loop === null ? noNames
    : union(loopEntryReads(binding, loop), loop.completionCondition === null ? noNames : expressionReads(loop.completionCondition));
  const start = elementStart(element)?.[1] ?? null;
  const begun = start === null ? [] : [...start.form.fields.map(([id]) => id), ...(start.initiator === null ? [] : [start.initiator])];
  return joined(runData(program, element), {
    reads: union(looped, filterNames(carriedSubscriptions(element))),
    writes: { names: [...(item === null ? [] : [item]), ...(envelope?.inputs ?? []).map((mapping) => mapping.target), ...begun], all: false },
  });
}

/**
 * Of `namedHere`, what the Scope `element` names in the scope around it: what its inputs, its outgoing conditions and its
 * loop's count or collection read, what its outputs, its loop's collection and its boundaries write, the names its
 * boundaries' Messages and Signals are awaited under, and all an Event Sub-Process's start waits for. Its outputs' sources,
 * its loop's completion condition and its boundaries' Timers and conditions read inside it.
 */
export function namedAround(program: Program, element: Element): NameSet {
  const envelope = elementEnvelope(element);
  const loop = envelope?.multiInstance ?? null;
  const attached = (envelope?.boundaries ?? []).map((boundary) => boundary.subscription);
  const addressed = attached.filter((subscription) => triggerView(subscription.trigger).timer === null);
  const own = ownSubscriptions(element);
  const collected = loop === null || loop.outputCollection === null ? [] : [loop.outputCollection];
  return [
    mappingReads(envelope?.inputs ?? []), loop === null ? noNames : loopEntryReads(program.options.multiInstanceBinding, loop),
    outflowReads(program, element), footprint(program, element).writes, { names: [...collected, ...attached.flatMap(catchWrites)], all: false },
    ...addressed.map((subscription) => armingReads(subscription.trigger)),
    ...(own.length === 0 ? [] : [heldReads(element), filterNames(own)]),
  ].reduce(union, noNames);
}

/**
 * The variables of the called instance a Call names, which no Scope around the Call encloses: those its inputs set and its
 * outputs read.
 */
export function namedCalled(element: Element): NameSet {
  const activity = elementActivity(element);
  const call = activity === null ? null : workCall(activity[1].work);
  return call === null ? noNames
    : union({ names: copiedMappings(call.inputs).map((mapping) => mapping.target), all: false }, mappingReads(copiedMappings(call.outputs)));
}

/**
 * A mechanism of the kernel that queues more than one unit of work in one closure, in an order no input states (P1's
 * census of the queuing sites). Admission's order checks under `BranchSchedule.OrderInvariant` range over
 * `queuingMechanisms`, as `Kernel.Laws.Flow.Concurrent` does in Lean, so a new mechanism takes a case in each.
 */
export enum QueuingMechanism {
  /** A split's branches (BPMN 2.0.2 §13.3.1, Table 13.1). */
  Split = "split",
  /** The children a Scope's entry begins without a start Event (§13.3.4). */
  Entered = "entered",
  /** A parallel Multi-Instance body's instances (§13.3.7). */
  Instances = "instances",
  /** A Signal throw's firings beside its continuation (§10.5.1). */
  Signalled = "signalled",
  /** An Escalation throw's continuation beside its non-interrupting catchers (§10.5.1). */
  Escalated = "escalated",
  /**
   * What one write wakes: the Conditional firings it offers (Tables 10.89, 10.90) and the releases of the held
   * occurrences whose InputSet it may make available (§10.4.2).
   */
  Writes = "writes",
  /** The handler runs one Compensation throw or Cancel End begins (§13.5.5). */
  Compensating = "compensating",
  /** The Conditional items one arming finds true, beside the entry's begun work (§13.4.4). */
  Armed = "armed",
  /** The continuations of the Inclusive joins one quiescent closure offers again (Table 13.3). */
  Rejoined = "rejoined",
}

/**
 * Where a mechanism queues its units, and so where admission checks it: at a Sequence Flow's source, at a looping
 * element, or at an element whose run or entry fans out.
 */
export enum QueuingSite {
  Flow = "flow",
  Loop = "loop",
  Element = "element",
}

export function queuedAt(mechanism: QueuingMechanism): QueuingSite {
  switch (mechanism) {
    case QueuingMechanism.Split:
      return QueuingSite.Flow;
    case QueuingMechanism.Instances:
      return QueuingSite.Loop;
    case QueuingMechanism.Entered:
    case QueuingMechanism.Signalled:
    case QueuingMechanism.Escalated:
    case QueuingMechanism.Writes:
    case QueuingMechanism.Compensating:
    case QueuingMechanism.Armed:
    case QueuingMechanism.Rejoined:
      return QueuingSite.Element;
  }
  return assertNever(mechanism);
}

/**
 * Every mechanism, in the order `admission-registry.ts` `admitLocated` reaches its check: flows, then loops, then each
 * element's fan-outs.
 */
export const queuingMechanisms: readonly QueuingMechanism[] = [
  QueuingMechanism.Split, QueuingMechanism.Instances, QueuingMechanism.Signalled, QueuingMechanism.Escalated,
  QueuingMechanism.Writes, QueuingMechanism.Compensating, QueuingMechanism.Entered, QueuingMechanism.Armed,
  QueuingMechanism.Rejoined,
];
