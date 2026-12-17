/**
 * The closure walk, transcribed from `Kernel/Admission/Flow/Closure.lean`: the work a token, a firing or a raise reaches
 * before it waits, joins or ends, read by the order checks of `admission/flow/concurrency.ts` and the registry's
 * `closureReach`, and the visits one write may wake (`writeWakes`). It builds on `admission/flow.ts`'s structural reading
 * of flows and Scopes.
 */
import {
  ConditionalRetrigger,
  MappingDialect,
  SignalNames,
  assertNever,
  elementActivity,
  elementIsCompensationActivity,
  elementEnvelope,
  elementEvent,
  elementGateway,
  elementHeader,
  elementOutgoing,
  elementScope,
  elementStart,
  eventPayloadCatch,
  eventPayloadThrow,
  definitionRefEquals,
  programBoundary,
  programCalledProcessFor,
  programCallerDeployment,
  programChildren,
  programProcessChildren,
  programElement,
  programInCalledProcess,
  programItemScope,
  programProcessOf,
  programSiblings,
  programTarget,
  scopeKindStart,
  throwView,
  triggerCondition,
  triggerView,
  UndeclaredWrite,
  UnhandledError,
  workCall,
  type Boundary,
  type CalledProcess,
  type DefinitionRef,
  type Element,
  type ElementId,
  type Header,
  type FlowId,
  type Program,
  type SignalTrigger,
  type Subscription,
} from "../../il/types.js";
import { conditionNames, footprint, joined, type Footprint } from "../../il/footprint.js";
import {
  armingReads, beginReads, callInputs, expressionReads, heldLoopReads, mappingReads, meets, multiInstanceItemUnder, noNames, releaseReads, sourceReads,
  union, type NameSet,
} from "../../il/reads.js";
import { onward, programEnteredChildren } from "../../il/paths.js";
import { flowTargets, leaving, routing } from "../flow.js";

/**
 * What a closure walk reads of an element beyond the IL, filled by `admission-registry.ts` `reading` from the
 * admissions that own each part, since this module matches none of `Trigger`, `Throw` or `Work`: what an element writes
 * when it runs through its closure beyond its envelope's outputs and a Call's (its work's result, its catch's outputs
 * and variables, what its Signal's receivers install, a loop's output collection), the names a looping element writes
 * into scope occurrences of its own (its counters and each instance's items), what a boundary writes when it fires,
 * whether an element's run may raise an Error, Escalation or Cancel in its closure, whether a subscription catches such
 * a raise, whether an element begins compensation handlers, whether a subscription starts a Compensation Event
 * Sub-Process, whether a looping element may run no instance and whether completing one of its instances may begin
 * another in the same closure, whether beginning an element removes everything else in its parent's interior (an
 * interrupting Event Sub-Process), the code of an Error an element's run may raise in its closure (`{ code }` for a
 * thrown Error, `{ code: null }` for one of any code a work may raise, `null` for none; a Call's codes are what its
 * called processes let escape, `raisedCodes`, so this reading is not consulted for one), whether a subscription takes
 * every Error of a code (`null`: of any code), and whether an element's run raises an Escalation, after which its
 * thrower goes on unless the catcher interrupts it.
 */
export type Reading = Readonly<{
  writes: (element: Element) => NameSet;
  locals: (element: Element) => readonly string[];
  fires: (attached: Boundary) => readonly string[];
  raises: (element: Element) => boolean;
  catchesRaise: (subscription: Subscription) => boolean;
  compensates: (element: Element) => boolean;
  compensationStart: (subscription: Subscription) => boolean;
  mayRunNone: (element: Element) => boolean;
  nextInstance: (element: Element) => boolean;
  interrupts: (element: Element) => boolean;
  errorCode: (element: Element) => Readonly<{ code: string | null }> | null;
  catchesError: (subscription: Subscription, code: string | null) => boolean;
  escalates: (element: Element) => boolean;
  /** Each Compensation throw and Cancel End with the handlers it may begin (`handlersBegun`), read once per admission check. */
  begins: readonly (readonly [ElementId, readonly ElementId[]])[];
}>;

/**
 * One step of a closure walk: an element a token begins, one that completes, a boundary that fires, an element a raise
 * passes, which writes its outputs (`interruptedOutputs`, a Call's raised outputs) and goes no further, or the release of
 * a held occurrence of an element, which a write may make available and which then begins it as its token's arrival
 * would. A release is no entry: its element holds a token while held, which `closedAt` reads.
 */
export enum VisitTag { Enters = "enters", Completes = "completes", Fires = "fires", Passes = "passes", Released = "released" }

export type Visit =
  | { readonly tag: VisitTag.Enters; readonly element: Element }
  | { readonly tag: VisitTag.Completes; readonly element: Element }
  | { readonly tag: VisitTag.Fires; readonly boundary: Boundary }
  | { readonly tag: VisitTag.Passes; readonly element: Element }
  | { readonly tag: VisitTag.Released; readonly element: Element };

export const toEnter = (element: Element): Visit => ({ tag: VisitTag.Enters, element });
export const toComplete = (element: Element): Visit => ({ tag: VisitTag.Completes, element });
const toFire = (attached: Boundary): Visit => ({ tag: VisitTag.Fires, boundary: attached });
export const toPass = (element: Element): Visit => ({ tag: VisitTag.Passes, element });
export const toRelease = (element: Element): Visit => ({ tag: VisitTag.Released, element });

/**
 * A visit with the called instances it lies in: the Calls of its walk that started them, innermost first, by
 * identifier, none for a visit outside every instance a Call of its walk started (issue #219). Such an instance's Errors
 * and Escalations reach only those Calls' catchers, and its end completes only the innermost (`catchersAlong`,
 * `onwardAlong`), as the run resolves them by the instance's own caller.
 */
export type Taken = readonly [Visit, readonly ElementId[]];

/**
 * A region a closure may remove at once with all the work in it: the interior of `root`, its own occurrence included
 * when `inclusive` (an interrupting boundary's host), else only what it holds (an interrupting Event Sub-Process's or a
 * Terminate End's Scope); `root = null` is the process level of `source`, the element whose run removes it.
 * `everything` is the whole process instance, its callers and called instances included: an Error no catcher takes ends
 * it under `UnhandledError.FailsInstance`.
 */
export type Withdrawal = Readonly<{ source: ElementId; root: ElementId | null; inclusive: boolean; everything: boolean }>;

/**
 * How a unit uses a thing that may stand when its closure begins and that other units use too: a Signal throw resumes a
 * subscription, a write makes a Conditional one true, a Compensation throw or Cancel End compensates a record.
 */
export enum UseTag { Signals = "signals", Writes = "writes", Compensates = "compensates" }

/**
 * A unit's use of the open subscriptions that hang on the element `id` (`anchors`), or of the compensation records of the
 * Activity or Scope `id`. `takes` is whether the use ends them, as resuming a catch and firing an interrupting boundary
 * or Event Sub-Process start do, and as every compensation does.
 */
export type Use = Readonly<{ tag: UseTag; id: ElementId; takes: boolean }>;

/**
 * What a walk found: the footprint of the shared names, whether a token may end, every element and boundary it reached
 * (walked through, stopped at or fired), and the names written into scope occurrences of their own; and what it may do
 * to other work in the instance (`interferes`): the elements it begins and completes, the regions it may remove, the
 * standing things it may act on (`uses`, `usesOf`), and the resumptions of the Signal subscriptions it leaves open
 * (`wakes`). `taken` are the visits the walk took, each with the called instances it lies in (`Taken`); `exposed` are
 * the elements it begins outside every called instance a Call of the walk started, where another unit's removal may
 * reach them, which, as `uses`, `admission/flow/check.ts` `checkedWalk` reads off what the walk found; `checked` is
 * whether `walkChecked` accepted `taken` as closed under the walk's rules, which the search alone never sets.
 */
export type Closure = Readonly<{
  footprint: Footprint;
  ends: boolean;
  reached: readonly ElementId[];
  locals: readonly string[];
  begun: readonly ElementId[];
  exposed: readonly ElementId[];
  completed: readonly ElementId[];
  withdraws: readonly Withdrawal[];
  uses: readonly Use[];
  wakes: readonly Visit[];
  taken: readonly Taken[];
  checked: boolean;
}>;

/** The elements enclosing the element whose parent is `parent`, innermost first. */
export function ancestors(program: Program, parent: ElementId | null): Element[] {
  const found: Element[] = [];
  let id = parent;
  for (let fuel = program.elements.length; fuel > 0 && id !== null; fuel -= 1) {
    const element = programElement(program, id);
    if (element === null) break;
    found.push(element);
    id = elementHeader(element).parent;
  }
  return found;
}

/** The flows a token leaving `id`, an element or a boundary Event, goes on along (`Kernel.Laws.Flow.StepsOn`). */
export function leavingOn(program: Program, id: ElementId): readonly FlowId[] {
  const element = programElement(program, id);
  return element === null ? programBoundary(program, id)?.[1].outgoing ?? [] : onward(program, element);
}

/**
 * The flows a token at `id`, an element or a boundary Event, may leave on next: `leavingOn`'s, and an element's boundary
 * Events' flows (`Kernel.Laws.Flow.StepsAround`).
 */
export function around(program: Program, id: ElementId): readonly FlowId[] {
  const element = programElement(program, id);
  const attached = element === null ? [] : elementEnvelope(element)?.boundaries ?? [];
  return [...leavingOn(program, id), ...attached.flatMap((entry) => entry.outgoing)];
}

/**
 * Whether a token leaving one of `sources`, elements or boundary Events, may reach `target` along Sequence Flows, Link
 * pairs (`onward`) and the flows of the boundary Events of every element it reaches, through any element. Unlike
 * `il/paths.ts` `flowReaches`, which ends a path at an Activity because its record carries the order on, this is every
 * place the token can go next. A source's own boundary Events are left out: a token has left it. Each round visits only
 * elements not visited before, so the element count bounds the walk.
 */
export function reaches(program: Program, sources: readonly ElementId[], target: ElementId): boolean {
  const targets = (flows: readonly FlowId[]): ElementId[] => flows.flatMap((flow) => {
    const reached = programTarget(program, flow);
    return reached === null ? [] : [reached];
  });
  const seen = new Set<ElementId>();
  let next = targets(sources.flatMap((id) => leavingOn(program, id)));
  for (let fuel = program.elements.length + 1; fuel > 0; fuel -= 1) {
    if (next.includes(target)) return true;
    const fresh = [...new Set(next.filter((id) => !seen.has(id)))];
    if (fresh.length === 0) return false;
    for (const id of fresh) seen.add(id);
    next = targets(fresh.flatMap((id) => around(program, id)));
  }
  return false;
}

const eventSubProcessStart = (element: Element): Subscription | null => {
  const scope = elementScope(element);
  return scope === null ? null : scopeKindStart(scope[1].kind);
};

/** The Event Sub-Processes among `level` whose start `starts` takes. */
export const startingSubProcesses = (level: readonly Element[], starts: (subscription: Subscription) => boolean): Element[] =>
  level.filter((element) => {
    const start = eventSubProcessStart(element);
    return start !== null && starts(start);
  });

/** The Call Activities whose called process is `process`. */
export function callers(program: Program, process: CalledProcess): Element[] {
  return program.elements.filter((element) => {
    const activity = elementActivity(element);
    const work = activity === null ? null : workCall(activity[1].work);
    return work !== null && programCalledProcessFor(program, program.options.calledElementResolution,
      programCallerDeployment(program, elementHeader(element)), work).some((called) => definitionRefEquals(called.definition, process.definition));
  });
}

/**
 * Where a raise from `element` may be caught: a boundary of the element itself, if it is an Activity or Scope, or of an
 * enclosing one, whose host it interrupts and passes, an Event Sub-Process of an enclosing Scope or of the process
 * level, and from a called process's level a Call's catchers in its caller. Any raised kind and code counts.
 */
export function catchers(reading: Reading, program: Program, element: Element, fuel: number): Visit[] {
  if (fuel === 0) return [];
  const top = [...(elementEnvelope(element) === null ? [] : [element]), ...ancestors(program, elementHeader(element).parent)].at(-1) ?? element;
  const process = programProcessOf(program, elementHeader(top));
  const caller = process === null ? [] : callers(program, process).flatMap((call) => [toPass(call), ...catchers(reading, program, call, fuel - 1)]);
  return [...levelCatchers(reading, program, element), ...caller];
}

/**
 * The catchers of `element`'s own process level: a catching boundary of it or of an enclosing Activity, which also
 * passes its host, and a catching Event Sub-Process of an enclosing Scope or of the process level.
 */
function levelCatchers(reading: Reading, program: Program, element: Element): Visit[] {
  const chain = [...(elementEnvelope(element) === null ? [] : [element]), ...ancestors(program, elementHeader(element).parent)];
  const atHost = (host: Element): Visit[] => {
    const scope = elementScope(host);
    return [
      ...(elementEnvelope(host)?.boundaries ?? []).filter((attached) => reading.catchesRaise(attached.subscription))
        .flatMap((attached) => [toFire(attached), toPass(host)]),
      ...(scope === null ? [] : startingSubProcesses(programChildren(program, scope[0].id), reading.catchesRaise).map(toEnter)),
    ];
  };
  const top = chain.at(-1) ?? element;
  return [...chain.flatMap(atHost), ...startingSubProcesses(programSiblings(program, elementHeader(top)), reading.catchesRaise).map(toEnter)];
}

/**
 * Where a raise from `element`, lying in the called instances `chain` names (`Taken`), may be caught: its own level's
 * catchers, then the innermost instance's Call, which the raise passes, and that Call's catchers along the rest of the
 * chain, never another Call of the same process, as the run hands an instance's Error or Escalation only to its own
 * caller; outside every such instance, every catcher `catchers` finds.
 */
export function catchersAlong(reading: Reading, program: Program, element: Element, chain: readonly ElementId[]): Taken[] {
  const [id, ...rest] = chain;
  if (id === undefined) return catchers(reading, program, element, program.elements.length + 1).map((visit) => [visit, []] as const);
  const own = levelCatchers(reading, program, element).map((visit) => [visit, chain] as const);
  const call = programElement(program, id);
  return call === null ? own : [...own, [toPass(call), rest] as const, ...catchersAlong(reading, program, call, rest)];
}

/** Whether an element is a compensation handler: a Compensation Activity (`elementIsCompensationActivity`) or a Compensation Event Sub-Process. */
export function handler(reading: Reading, element: Element): boolean {
  const start = eventSubProcessStart(element);
  return elementIsCompensationActivity(element) || (start !== null && reading.compensationStart(start));
}

/** Every element declared in `level` and the Scopes it holds. */
export function declaredIn(program: Program, fuel: number, level: readonly Element[]): Element[] {
  if (fuel === 0) return [];
  return level.flatMap((element) => {
    const scope = elementScope(element);
    return [element, ...(scope === null ? [] : declaredIn(program, fuel - 1, programChildren(program, scope[0].id)))];
  });
}

/**
 * Whether a throw in `level`, `null` a process level, may find a record the handler `element` runs for: one of a subject
 * inside `level` that no Scope between them keeps. A Scope retains its own record in its parent once it completed, and
 * hands the records in it on there unless it has a handler, which then compensates them itself (BPMN 2.0.2 §13.5.5).
 */
export function handedTo(program: Program, level: ElementId | null, element: Element): boolean {
  return subjectsOf(program, element).some((id) => {
    const subject = programElement(program, id);
    if (subject === null) return false;
    const around = ancestors(program, elementHeader(subject).parent);
    const top = level === null ? around.length : around.findIndex((scope) => elementHeader(scope).id === level);
    return top >= 0 && around.slice(0, top).every((scope) => (elementEnvelope(scope)?.compensationHandlers.length ?? 0) === 0);
  });
}

/**
 * The handlers a Compensation throw or Cancel End may begin: every handler declared under the nearest Scope enclosing it
 * that is no Event Sub-Process, or under its process level, whose records may reach it (`handedTo`). Which records it
 * finds is the run's; any may be there.
 */
export function handlersOf(reading: Reading, program: Program, thrower: Element): Element[] {
  const enclosing = ancestors(program, elementHeader(thrower).parent);
  const scope = enclosing.find((candidate) => eventSubProcessStart(candidate) === null) ?? null;
  const level = scope === null ? programSiblings(program, elementHeader(enclosing.at(-1) ?? thrower)) : programChildren(program, elementHeader(scope).id);
  const top = scope === null ? null : elementHeader(scope).id;
  return declaredIn(program, program.elements.length, level).filter((element) => handler(reading, element) && handedTo(program, top, element));
}

/**
 * The subscriptions a Signal or Conditional catch, boundary or Event Sub-Process start of `element` holds, as visits: a
 * catch completes, a boundary fires, an Event Sub-Process begins.
 */
export function catching(picks: (subscription: Subscription) => boolean, element: Element): Visit[] {
  const event = elementEvent(element);
  const caught = event === null ? null : eventPayloadCatch(event[1]);
  const start = eventSubProcessStart(element);
  return [
    ...(caught !== null && picks(caught) ? [toComplete(element)] : []),
    ...(elementEnvelope(element)?.boundaries ?? []).filter((attached) => picks(attached.subscription)).map(toFire),
    ...(start !== null && picks(start) ? [toEnter(element)] : []),
  ];
}

export const signalled = (subscription: Subscription): boolean => triggerView(subscription.trigger).signal !== null;

/**
 * Whether one throw may resume subscriptions to both Signals: they have one address, the `signalRef` under
 * `SignalNames.Identifier` (PC-SIGNAL-02), two that name none alike. Under `SignalNames.Addresses`, whose name may be an
 * expression, any two may. An equality, so that the Signals of a program fall into classes (`broadcasts`).
 */
function sameSignal(program: Program, left: SignalTrigger, right: SignalTrigger): boolean {
  if (program.options.signalNames !== SignalNames.Identifier) return true;
  const [ref, other] = [left.signalRef, right.signalRef];
  return ref === null || other === null ? ref === other : ref.namespace === other.namespace && ref.localName === other.localName;
}

/** The Signal whose subscription `visit` resumes. */
function caughtSignal(visit: Visit): SignalTrigger | null {
  const subscription = visitSubscription(visit);
  return subscription === null ? null : triggerView(subscription.trigger).signal;
}

/** The Signal a run of `element` throws. */
export function thrownSignal(element: Element): SignalTrigger | null {
  const event = elementEvent(element);
  const thrown = event === null ? null : eventPayloadThrow(event[1]);
  return thrown === null ? null : throwView(thrown).signal;
}

/** The Signal subscriptions a Signal throw of `element` may resume, any of the program to its Signal (BPMN 2.0.2 §10.5.1, `sameSignal`). */
export function signalsCaught(program: Program, element: Element): Visit[] {
  const signal = thrownSignal(element);
  if (signal === null) return [];
  return program.elements.flatMap((other) => catching((subscription) => {
    const caught = triggerView(subscription.trigger).signal;
    return caught !== null && sameSignal(program, signal, caught);
  }, other));
}

/** The batches of `wakes`, resumptions of Signal subscriptions: each Signal they catch with all one broadcast of it resumes (`sameSignal`). */
export function broadcasts(program: Program, wakes: readonly Visit[]): (readonly [SignalTrigger, Visit[]])[] {
  const signals = wakes.flatMap((visit) => caughtSignal(visit) ?? []);
  return signals.filter((signal, at) => signals.findIndex((first) => sameSignal(program, first, signal)) === at)
    .map((signal) => [signal, wakes.filter((visit) => {
      const caught = caughtSignal(visit);
      return caught !== null && sameSignal(program, signal, caught);
    })]);
}

export const conditional = (subscription: Subscription): boolean => triggerCondition(subscription.trigger) !== null;

/** Every Conditional catch, boundary and Event Sub-Process start of the program, which a write may resume. */
export function conditionalCatches(program: Program): Visit[] {
  return program.elements.flatMap((element) => catching(conditional, element));
}

/**
 * The visits a token's leaving `element` makes in the same closure beside its flows: the catchers of its raise, the
 * handlers its Compensation throw or Cancel End begins and, when it is a handler that completes, the other handlers of
 * every trigger that may begin it and that trigger's continuation; and every Signal catch a Signal throw may resume in
 * the instance (`signalsCaught`, CIB-OP-0019).
 */
export function beyond(reading: Reading, program: Program, element: Element, completes: boolean): Visit[] {
  const raised = reading.raises(element) ? catchers(reading, program, element, program.elements.length + 1) : [];
  return [...raised, ...besides(reading, program, element, completes)];
}

/** What `beyond` makes besides the catchers of a raise. */
export function besides(reading: Reading, program: Program, element: Element, completes: boolean): Visit[] {
  const compensated = reading.compensates(element) ? handlersOf(reading, program, element).map(toEnter) : [];
  const id = elementHeader(element).id;
  const continued = completes && handler(reading, element)
    ? program.elements.filter((thrower) => reading.compensates(thrower) &&
        handlersOf(reading, program, thrower).some((other) => elementHeader(other).id === id))
      .flatMap((thrower) => [...handlersOf(reading, program, thrower).map(toEnter), toComplete(thrower)])
    : [];
  return [...compensated, ...continued, ...signalsCaught(program, element)];
}

/**
 * `beyond` from a visit lying in the called instances `chain` names (`Taken`): a raise's catchers along the chain
 * (`catchersAlong`); the handlers, fellow handlers and Signal resumptions, which may lie anywhere, outside every such
 * instance.
 */
export function beyondAlong(reading: Reading, program: Program, element: Element, chain: readonly ElementId[]): Taken[] {
  return [
    ...(reading.raises(element) ? catchersAlong(reading, program, element, chain) : []),
    ...besides(reading, program, element, true).map((visit) => [visit, []] as const),
  ];
}

/** The elements `element`'s outgoing flows and throwing Link lead to. */
function continuing(program: Program, element: Element): readonly Element[] {
  return flowTargets(program, onward(program, element));
}

/**
 * How a walk proceeds: `stop` names the elements that only begin, and `ascends` whether a token ending in a Scope may
 * complete it, a called process's end its Calls, and a looping element's instance begin the next (`Reading.nextInstance`).
 * A branch walk does not ascend: completing the Scope that holds the split waits for every branch.
 */
export type Walk = Readonly<{
  stop: (element: Element) => boolean;
  ascends: boolean;
  /**
   * The Scopes and Calls whose completion an ascent may visit: every one when absent, unless a pairwise comparison stops
   * below the Scopes its two units share (`signalFanOut`).
   */
  ascendsInto?: (id: ElementId) => boolean;
  /** The elements of which an occurrence may be held while the unit runs, so that its writes may release it: every one when absent (`heldBeside`). What the unit begins itself it may release whatever this answers. */
  mayWait?: (element: Element) => boolean;
}>;

/** The visits a fired boundary's tokens make, in the called instances `chain` names. */
export function firedAlong(program: Program, attached: Boundary, chain: readonly ElementId[]): Taken[] {
  return flowTargets(program, attached.outgoing).map((target) => [toEnter(target), chain] as const);
}

/**
 * The visits a token leaving `element` makes on its own way: its flows and Link, and under `ascends` its parent's
 * completion or, at a called process's level, its Calls'; a handler completes no parent.
 */
export function onwardVisits(reading: Reading, program: Program, walk: Walk, element: Element): Visit[] {
  const next = continuing(program, element).map(toEnter);
  let ascent: Visit[] = [];
  if (walk.ascends && next.length === 0 && !handler(reading, element)) {
    const parent = elementHeader(element).parent;
    const into = walk.ascendsInto ?? ((): boolean => true);
    if (parent !== null) {
      const enclosing = programElement(program, parent);
      ascent = enclosing === null || !into(parent) ? [] : [toComplete(enclosing)];
    } else {
      const process = programProcessOf(program, elementHeader(element));
      ascent = process === null ? [] : callers(program, process).filter((call) => into(elementHeader(call).id)).map(toComplete);
    }
  }
  return [...next, ...ascent];
}

/**
 * `onwardVisits` from a visit lying in the called instances `chain` names (`Taken`): inside the innermost, a token ending
 * at its process level completes only the Call that started it (`feature/work/call.ts`), the rest of the chain its own;
 * outside them, every Call of its process.
 */
export function onwardAlong(reading: Reading, program: Program, walk: Walk, element: Element, chain: readonly ElementId[]): Taken[] {
  const [id, ...rest] = chain;
  if (id === undefined) return onwardVisits(reading, program, walk, element).map((visit) => [visit, []] as const);
  const next = continuing(program, element).map((target) => [toEnter(target), chain] as const);
  let ascent: Taken[] = [];
  if (walk.ascends && next.length === 0 && !handler(reading, element)) {
    const parent = elementHeader(element).parent;
    const into = walk.ascendsInto ?? ((): boolean => true);
    if (parent !== null) {
      const enclosing = programElement(program, parent);
      ascent = enclosing === null || !into(parent) ? [] : [[toComplete(enclosing), chain] as const];
    } else {
      const call = programElement(program, id);
      ascent = call === null || !into(id) ? [] : [[toComplete(call), rest] as const];
    }
  }
  return [...next, ...ascent];
}

/** The visits after `element` completes: its own way on (`onwardVisits`) and what it makes beside it (`beyond`). */
export function after(reading: Reading, program: Program, walk: Walk, element: Element): Visit[] {
  return [...onwardVisits(reading, program, walk, element), ...beyond(reading, program, element, true)];
}

/**
 * What `element`'s completion queues by signal, beside the tokens of its own way on (`onwardVisits`): what it makes beside
 * it (`beyond`: a raise's catchers, the handlers it begins, a handler's fellows and its trigger's continuation) and a
 * loop's next instance or its body's finish (`feature/multi-instance.ts` `countInstance`), read as the loop running again,
 * since the body stands until then.
 */
export const queuedBeside = (reading: Reading, program: Program, element: Element): Visit[] =>
  [...beyond(reading, program, element, true), ...(elementEnvelope(element)?.multiInstance == null ? [] : [toEnter(element)])];

/** The level a Call's entry opens: the children of the called processes its selector binds at its caller's deployment. */
export function calledLevel(program: Program, element: Element): Element[] {
  const activity = elementActivity(element);
  const work = activity === null ? null : workCall(activity[1].work);
  return work === null ? [] : programCalledProcessFor(program, program.options.calledElementResolution,
    programCallerDeployment(program, elementHeader(element)), work).flatMap((process) => programProcessChildren(program, process));
}

/**
 * The none starts of the level a Call's entry opens. The entry begins only the first of the bound process's
 * (`feature/work/call.ts` `invoke`); every one is taken, since the selector may bind any process of the level.
 */
export function calledStarts(program: Program, element: Element): Element[] {
  return calledLevel(program, element).filter((child) => {
    const start = elementStart(child);
    return start !== null && start[1].subscription === null;
  });
}

/**
 * The chain of the called instance a Call `id` starts from a visit lying in the instances `chain` names (`Taken`): `id`
 * innermost. A Call already on the chain starts a recursive instance, which is taken outside every instance, where its
 * catchers, ends and exposure are the caller-blind ones that hold of any instance (`catchers`, `onwardVisits`), so that
 * the walk stays finite.
 */
export function calledChain(id: ElementId, chain: readonly ElementId[]): readonly ElementId[] {
  return chain.includes(id) ? [] : [id, ...chain];
}

/**
 * What a Call's entry begins in the called instance it starts, in the same closure, as a Scope's entry begins its
 * interior (`entering`): the none starts of the level it opens and the Conditional Event Sub-Process starts that may fire
 * as it arms them (issue #219).
 */
export function calledEntry(program: Program, element: Element): Visit[] {
  return [...calledStarts(program, element).map(toEnter), ...startingSubProcesses(calledLevel(program, element), conditional).map(toEnter)];
}

/**
 * The visits beginning `element` makes in its own process: a Scope's entered children and, as before it completes, its
 * flows; a loop that may run no instance completes at once; a Conditional boundary, an Event Sub-Process Conditional
 * start and an Event-Based Gateway's Conditional arm may fire on entry. A Call's entry into its called instance is
 * `calledEntry`.
 */
export function entering(reading: Reading, program: Program, element: Element): Visit[] {
  const conditions = (elementEnvelope(element)?.boundaries ?? []).filter((attached) => conditional(attached.subscription)).map(toFire);
  const gateway = elementGateway(element);
  const arms = gateway !== null && routing(gateway[1]).waits
    ? flowTargets(program, elementOutgoing(element)).flatMap((arm) => {
      const event = elementEvent(arm);
      const caught = event === null ? null : eventPayloadCatch(event[1]);
      return caught !== null && conditional(caught) ? [toComplete(arm)] : [];
    })
    : [];
  const scope = elementScope(element);
  const nested = scope === null ? [] : [
    ...programEnteredChildren(program, scope[0].id).map(toEnter),
    ...startingSubProcesses(programChildren(program, scope[0].id), conditional).map(toEnter),
  ];
  return [...conditions, ...arms, ...nested, ...(reading.mayRunNone(element) ? [toComplete(element)] : [])];
}

/** Whether a stop runs through anyway: a loop that may run no instance, or a Conditional catch whose condition may hold on arrival. */
export function runsThrough(reading: Reading, element: Element): boolean {
  const event = elementEvent(element);
  const caught = event === null ? null : eventPayloadCatch(event[1]);
  return reading.mayRunNone(element) || (caught !== null && conditional(caught));
}

/** The subscription a visit resumes or catches with: a catch's, a boundary's, an Event Sub-Process's start. */
export function visitSubscription(visit: Visit): Subscription | null {
  switch (visit.tag) {
    case VisitTag.Completes: {
      const event = elementEvent(visit.element);
      return event === null ? null : eventPayloadCatch(event[1]);
    }
    case VisitTag.Fires:
      return visit.boundary.subscription;
    case VisitTag.Enters:
      return eventSubProcessStart(visit.element);
    case VisitTag.Passes:
    case VisitTag.Released:
      return null;
  }
  return assertNever(visit);
}

/**
 * Whether a write of `written` may make true the Conditional subscription `visit` resumes: under
 * `ConditionalRetrigger.Edge` only a write of a name its condition reads can turn it true (BPMN 2.0.2 Tables 10.89,
 * 10.90); under `EachWrite` every write its filters pass fires it while it holds (CIB-EXT-0035).
 */
export function mayMakeTrue(program: Program, written: NameSet, visit: Visit): boolean {
  const subscription = visitSubscription(visit);
  const trigger = subscription === null ? null : triggerCondition(subscription.trigger);
  return trigger !== null && (trigger.variableName === null || written.all || written.names.includes(trigger.variableName)) &&
    (program.options.conditionalRetrigger === ConditionalRetrigger.EachWrite || meets(expressionReads(trigger.condition), written));
}

/**
 * The name a loop of `element` installs in each instance before its work arrives and no later write can supply again: its
 * item local under the profile's binding (`multiInstanceItemUnder`). A command may delete that local, and a later write of
 * its name lands at the instance root under `UndeclaredWrite.AtInstanceRoot`, or under `refused` at the nearest Scope or
 * process declaring it, making it available again; so the item counts only under `refused` where no process or Scope
 * declares its name.
 */
export function instanceItems(program: Program, element: Element): string[] {
  if (program.options.undeclaredWrite === UndeclaredWrite.AtInstanceRoot) return [];
  const loop = elementEnvelope(element)?.multiInstance ?? null;
  const item = loop === null ? null : multiInstanceItemUnder(loop, program.options.multiInstanceBinding);
  return item === null || redeclared(program, item) ? [] : [item];
}

/** Whether a process or a Scope of `program` declares `name`, so that a write may supply it again once deleted. */
function redeclared(program: Program, name: string): boolean {
  return program.variables.includes(name) || program.processes.some((process) => process.variables.includes(name))
    || programItemScope(program, name) !== null;
}

/**
 * Whether `element` has a Data Input Association, its envelope's or a Call's, whose source may be unavailable: one that
 * reads a name no loop around it, or of it, installs in every instance before the instance's work arrives (`instanceItems`).
 */
export function holdsInput(program: Program, element: Element): boolean {
  const provided = [element, ...ancestors(program, elementHeader(element).parent)].flatMap((scope) => instanceItems(program, scope));
  return [...(elementEnvelope(element)?.inputs ?? []), ...callInputs(element)].some((mapping) => {
    const reads = sourceReads(mapping.source);
    return mapping.dialect === MappingDialect.DataAssociation && (reads.all || reads.names.some((name) => !provided.includes(name)));
  });
}

/**
 * Whether an occurrence of `element` may wait in the Ready state for an unavailable InputSet (BPMN 2.0.2 §10.4.2), so
 * that a later write may release it: an Activity, embedded Sub-Process or Transaction with a Data Input Association
 * whose source may be unavailable (`holdsInput`), or a Multi-Instance body under `MultiInstanceInputFailure.Hold` whose
 * count or collection reads a name (`heldLoopReads`), since a literal never leaves it unavailable. An Event Sub-Process
 * holds nothing.
 */
export function mayHold(program: Program, element: Element): boolean {
  const envelope = elementEnvelope(element);
  const scope = elementScope(element);
  if (envelope === null || (scope !== null && scopeKindStart(scope[1].kind) !== null)) return false;
  const loop = heldLoopReads(program, element);
  return holdsInput(program, element) || loop.all || loop.names.length > 0;
}

/** The releases of every element that may hold (`mayHold`). */
export function releasable(program: Program): Visit[] {
  return program.elements.filter((element) => mayHold(program, element)).map(toRelease);
}

/** The releases a write of `written` may make: of every element that may hold, beside the writer, and whose availability reads such a name. */
export function releasedBy(program: Program, written: NameSet, mayWait: (element: Element) => boolean = () => true): Visit[] {
  return program.elements.filter((element) =>
    mayHold(program, element) && meets(releaseReads(program, element), written) && mayWait(element)).map(toRelease);
}

/** What a write of `written` evaluates of the open Conditionals: the condition of each it may make true, every name it reads. */
function wokenReads(program: Program, written: NameSet): NameSet {
  return conditionalCatches(program).filter((visit) => mayMakeTrue(program, written, visit)).reduce((found, visit) => {
    const subscription = visitSubscription(visit);
    const trigger = subscription === null ? null : triggerCondition(subscription.trigger);
    return trigger === null ? found : union(found, expressionReads(trigger.condition));
  }, noNames);
}

/**
 * What one write of `written` may wake: the Conditional resumptions it may make true (`mayMakeTrue`) and the releases of
 * the held occurrences whose availability it may change (`releaseReads`), deletions included.
 */
export function writeWakes(program: Program, written: NameSet): Visit[] {
  return [...conditionalCatches(program).filter((visit) => mayMakeTrue(program, written, visit)), ...releasedBy(program, written)];
}

/**
 * Whether a catcher of `element`'s own process level surely takes an Error of `code` (`null`: any code): a boundary of
 * it or of an enclosing Activity, or an Event Sub-Process of an enclosing Scope or of the process level, whose trigger
 * takes the code (`Reading.catchesError`). A catcher in a caller is not counted, since another caller may lack it.
 */
function caughtWithin(reading: Reading, program: Program, element: Element, code: string | null): boolean {
  return catchers(reading, program, element, 1).some((visit) => {
    const subscription = visitSubscription(visit);
    return subscription !== null && reading.catchesError(subscription, code);
  });
}

/**
 * The codes of the Errors `element`'s run may raise, `null` standing for any code: a thrown Error's and a raising
 * work's (`Reading.errorCode`), and for a Call what its called processes let escape, an Error raised at any depth there
 * that no catcher of that process's level surely takes (`caughtWithin`). A called process already on the path (`seen`)
 * adds nothing a first visit does not, since its codes are only filtered further on the way back. The fuel cut, which
 * would answer an Error of any code and so a removal `surelyRemoves` reads as settled, is never reached from `escapes`'
 * fuel: each step adds a definition `seen` lacks (`Kernel.Laws.Admission.Flow.raisedCodes_settled`).
 */
function raisedCodes(reading: Reading, program: Program, fuel: number, seen: readonly DefinitionRef[], element: Element): (string | null)[] {
  if (fuel === 0) return [null];
  const activity = elementActivity(element);
  const work = activity === null ? null : workCall(activity[1].work);
  if (work === null) {
    const raised = reading.errorCode(element);
    return raised === null ? [] : [raised.code];
  }
  const called = programCalledProcessFor(program, program.options.calledElementResolution,
    programCallerDeployment(program, elementHeader(element)), work);
  return called.filter((process) => !seen.some((definition) => definitionRefEquals(definition, process.definition)))
    .flatMap((process) => declaredIn(program, program.elements.length, programProcessChildren(program, process))
      .flatMap((inner) => raisedCodes(reading, program, fuel - 1, [process.definition, ...seen], inner)
        .filter((code) => !caughtWithin(reading, program, inner, code))));
}

/** Whether an Error `element`'s run may raise is one no catcher of its own process level surely takes. */
function escapes(reading: Reading, program: Program, element: Element): boolean {
  return raisedCodes(reading, program, program.processes.length + 1, [], element).some((code) => !caughtWithin(reading, program, element, code));
}

/**
 * The whole instance an Error that no catcher takes ends under `UnhandledError.FailsInstance` (BPMN 2.0.2 Table 10.88,
 * "termination of the Process instance"; `feature/propagation.ts` `unhandledError`), which removes every sibling
 * branch's and instance's work as an interruption does (issue #81).
 */
function unhandled(reading: Reading, program: Program, element: Element): Withdrawal[] {
  return program.options.unhandledError === UnhandledError.FailsInstance && escapes(reading, program, element)
    ? [{ source: elementHeader(element).id, root: null, inclusive: false, everything: true }]
    : [];
}

/**
 * What `element` contributes when it runs: its reads, its shared and own writes, and the regions its run may remove
 * beyond its flows, the whole instance when it may raise an Error no catcher takes (`unhandled`). Every path that counts
 * a run counts all three.
 */
export type Contribution = Readonly<{ footprint: Footprint; locals: readonly string[]; withdraws: readonly Withdrawal[] }>;

export function contribution(reading: Reading, program: Program, element: Element): Contribution {
  const own = footprint(program, element);
  return {
    footprint: { reads: own.reads, writes: union(own.writes, reading.writes(element)) },
    locals: reading.locals(element),
    withdraws: unhandled(reading, program, element),
  };
}

/**
 * Whether an Error `element`'s run may raise, lying in the called instances `chain` names (`Taken`), is one no catcher
 * of its own process level surely takes, nor one of the level of any Call along the chain, its instances' own callers
 * (`catchersAlong`); past the chain, as `escapes`.
 */
function escapesAlong(reading: Reading, program: Program, element: Element, chain: readonly ElementId[]): boolean {
  return raisedCodes(reading, program, program.processes.length + 1, [], element).some((code) =>
    !caughtWithin(reading, program, element, code) && chain.every((id) => {
      const call = programElement(program, id);
      return call === null || !caughtWithin(reading, program, call, code);
    }));
}

/**
 * `contribution` from a visit lying in the called instances `chain` names (`Taken`): the whole instance only when an
 * Error escapes along the chain (`escapesAlong`).
 */
export function contributionAlong(reading: Reading, program: Program, element: Element, chain: readonly ElementId[]): Contribution {
  return {
    ...contribution(reading, program, element),
    withdraws: program.options.unhandledError === UnhandledError.FailsInstance && escapesAlong(reading, program, element, chain)
      ? [{ source: elementHeader(element).id, root: null, inclusive: false, everything: true }]
      : [],
  };
}

/** A visit's identity: its kind and the element or boundary it visits. */
export function visitKey(visit: Visit): string {
  switch (visit.tag) {
    case VisitTag.Enters:
      return `0:${elementHeader(visit.element).id}`;
    case VisitTag.Completes:
      return `1:${elementHeader(visit.element).id}`;
    case VisitTag.Fires:
      return `2:${visit.boundary.id}`;
    case VisitTag.Passes:
      return `3:${elementHeader(visit.element).id}`;
    case VisitTag.Released:
      return `4:${elementHeader(visit.element).id}`;
  }
  return assertNever(visit);
}

/** Whether `element` is a Terminate End, which ends everything in the Scope or process level it sits in. */
function terminates(element: Element): boolean {
  const event = elementEvent(element);
  const thrown = event === null ? null : eventPayloadThrow(event[1]);
  return thrown !== null && throwView(thrown).terminates;
}

/** The region beginning `element` removes: an interrupting Event Sub-Process's and a Terminate End's parent. */
export function removal(reading: Reading, element: Element): Withdrawal[] {
  const header = elementHeader(element);
  return reading.interrupts(element) || terminates(element) ? [{ source: header.id, root: header.parent, inclusive: false, everything: false }] : [];
}

/**
 * The region completing an instance of `element` may remove: the body of a parallel loop with a completion condition,
 * which the instance that makes it true ends with every instance still running (BPMN 2.0.2 §13.3.7). Under the loop's
 * `asyncAfter` a job counts each instance in a closure of its own (R-04); the Activity's marks the body alone.
 */
function earlyEnd(reading: Reading, element: Element): Withdrawal[] {
  const loop = elementEnvelope(element)?.multiInstance ?? null;
  const id = elementHeader(element).id;
  return loop !== null && !reading.nextInstance(element) && loop.completionCondition !== null && !loop.asyncAfter
    ? [{ source: id, root: id, inclusive: true, everything: false }] : [];
}

/** The region an interrupting boundary's firing removes: its host with everything in it. */
export function interruption(program: Program, attached: Boundary): Withdrawal[] {
  const found = attached.interrupting ? programBoundary(program, attached.id) : null;
  if (found === null) return [];
  const host = elementHeader(found[0]).id;
  return [{ source: host, root: host, inclusive: true, everything: false }];
}

/**
 * The element a resumed Signal subscription waits on: a catch and the Event-Based Gateway it is an arm of, a boundary's
 * host, an Event Sub-Process's Scope or, at a called process's level, the Calls whose entry opens it.
 */
export function anchors(program: Program, visit: Visit): ElementId[] {
  switch (visit.tag) {
    case VisitTag.Completes: {
      const id = elementHeader(visit.element).id;
      return [id, ...program.flows.filter((entry) => entry.target === id).flatMap((entry) => {
        const source = programElement(program, entry.source);
        const gateway = source === null ? null : elementGateway(source);
        return gateway !== null && routing(gateway[1]).waits ? [entry.source] : [];
      })];
    }
    case VisitTag.Fires: {
      const found = programBoundary(program, visit.boundary.id);
      return found === null ? [] : [elementHeader(found[0]).id];
    }
    case VisitTag.Enters: {
      const header = elementHeader(visit.element);
      if (header.parent !== null) return [header.parent];
      const process = programProcessOf(program, header);
      return process === null ? [] : callers(program, process).map((call) => elementHeader(call).id);
    }
    case VisitTag.Passes:
    case VisitTag.Released:
      return [];
  }
  return assertNever(visit);
}

/**
 * The Activities and Scopes whose records a handler compensates: the Activities naming it, and a Compensation Event
 * Sub-Process's Scope.
 */
export function subjectsOf(program: Program, handlerElement: Element): ElementId[] {
  const header = elementHeader(handlerElement);
  const subjects = program.elements.filter((subject) => (elementEnvelope(subject)?.compensationHandlers ?? []).includes(header.id))
    .map((subject) => elementHeader(subject).id);
  return elementIsCompensationActivity(handlerElement) || header.parent === null ? subjects : [...subjects, header.parent];
}

/**
 * The Activities and Scopes whose records a Compensation throw or Cancel End of `element` may compensate: a handler's
 * subject is the Activity naming it, a Compensation Event Sub-Process's its Scope. A record exists only once its subject
 * completed.
 */
function compensated(reading: Reading, program: Program, element: Element): ElementId[] {
  return reading.compensates(element) ? handlersOf(reading, program, element).flatMap((found) => subjectsOf(program, found)) : [];
}

/** Whether a resumption ends the subscription it resumes: a catch's, and that of an interrupting boundary or Event Sub-Process start. */
export function takesSubscription(reading: Reading, visit: Visit): boolean {
  switch (visit.tag) {
    case VisitTag.Completes:
      return true;
    case VisitTag.Fires:
      return visit.boundary.interrupting;
    case VisitTag.Enters:
      return reading.interrupts(visit.element);
    case VisitTag.Passes:
    case VisitTag.Released:
      return false;
  }
  return assertNever(visit);
}

/**
 * The standing things a unit that runs the elements `completed` and writes `written` acts on: what hangs on the anchors
 * of every subscription one of its Signal throws may resume (`signalsCaught`) or its writes may make true
 * (`mayMakeTrue`), and the records its Compensation throws and Cancel Ends may compensate. What resumed the unit itself
 * is not its own use: one batch of signals resumes everything a throw or a write wakes before any token moves.
 */
export function usesOf(reading: Reading, program: Program, completed: readonly ElementId[], written: NameSet): Use[] {
  const ran = [...new Set(completed)].flatMap((id) => programElement(program, id) ?? []);
  const woken = written.all || written.names.length > 0
    ? conditionalCatches(program).filter((visit) => mayMakeTrue(program, written, visit)) : [];
  const resumes = (tag: UseTag) => (visit: Visit): Use[] =>
    anchors(program, visit).map((id) => ({ tag, id, takes: takesSubscription(reading, visit) }));
  return [
    ...ran.flatMap((element) => signalsCaught(program, element)).flatMap(resumes(UseTag.Signals)),
    ...woken.flatMap(resumes(UseTag.Writes)),
    ...ran.flatMap((element) => compensated(reading, program, element)).map((id): Use => ({ tag: UseTag.Compensates, id, takes: true })),
  ];
}

/**
 * The resumptions of the Signal subscriptions beginning `element` opens and leaves waiting: its catch and its boundaries
 * when it `stops` there, an Event-Based Gateway's Signal arms, and the Signal Event Sub-Process starts of a Scope's
 * interior or of the level a Call's entry opens.
 */
function opened(program: Program, element: Element, stops: boolean): Visit[] {
  const event = elementEvent(element);
  const caught = event === null ? null : eventPayloadCatch(event[1]);
  const gateway = elementGateway(element);
  const scope = elementScope(element);
  return [
    ...(stops && caught !== null && signalled(caught) ? [toComplete(element)] : []),
    ...(stops ? (elementEnvelope(element)?.boundaries ?? []).filter((attached) => signalled(attached.subscription)).map(toFire) : []),
    ...(gateway !== null && routing(gateway[1]).waits
      ? flowTargets(program, elementOutgoing(element)).filter((arm) => {
        const armEvent = elementEvent(arm);
        const armCatch = armEvent === null ? null : eventPayloadCatch(armEvent[1]);
        return armCatch !== null && signalled(armCatch);
      }).map(toComplete)
      : []),
    ...(scope === null ? [] : startingSubProcesses(programChildren(program, scope[0].id), signalled).map(toEnter)),
    ...startingSubProcesses(calledLevel(program, element), signalled).map(toEnter),
  ];
}

/**
 * The Scopes enclosing `element`, innermost first, when that list is closed: the parent of `element` and of every member
 * is a member or no element of the program.
 */
export function chainOf(program: Program, element: Element): Element[] | null {
  const chain = ancestors(program, elementHeader(element).parent);
  const closed = [element, ...chain].every((member) => {
    const parent = elementHeader(member).parent;
    return parent === null || chain.some((other) => elementHeader(other).id === parent) || programElement(program, parent) === null;
  });
  return closed ? chain : null;
}

/** Whether `found` holds an element with `element`'s identifier. */
export const holdsId = (found: readonly Element[], element: Element): boolean =>
  found.some((member) => elementHeader(member).id === elementHeader(element).id);

/** The Calls of the called process `element` belongs to, none at the root process's level. */
export function callersOf(program: Program, element: Element): Element[] {
  const process = programProcessOf(program, elementHeader(element));
  return process === null ? [] : callers(program, process);
}

/** `found` and, round by round, the Calls of the called processes its members belong to, until a round adds none. */
export function callerClosure(program: Program, fuel: number, found: readonly Element[]): Element[] {
  let closure = [...found];
  for (let left = fuel; left > 0; left -= 1) {
    const before = closure;
    const fresh = before.flatMap((member) => callersOf(program, member)).filter((call) => !holdsId(before, call));
    if (fresh.length === 0) break;
    closure = [...before, ...fresh];
  }
  return closure;
}

/**
 * `element` and every Call around the called process it belongs to, outward, when that list is closed: every Call of the
 * called process a member belongs to is a member. A call cycle is closed and refuses nothing.
 */
export function originsOf(program: Program, element: Element): Element[] | null {
  const origins = callerClosure(program, program.elements.length, [element]);
  return origins.every((member) => callersOf(program, member).every((call) => holdsId(origins, call))) ? origins : null;
}

/**
 * Whether `withdrawal`'s region holds `element` itself, read from `chain`, the Scopes enclosing it: its root's own
 * occurrence when `inclusive`, an element inside its root, or at `root = null` an element of its source's process level.
 */
function regionHolds(program: Program, withdrawal: Withdrawal, element: Element, chain: readonly Element[]): boolean {
  const root = withdrawal.root;
  if (root !== null) {
    return (withdrawal.inclusive && elementHeader(element).id === root) || chain.some((enclosing) => elementHeader(enclosing).id === root);
  }
  const source = programElement(program, withdrawal.source);
  if (source === null) return false;
  const own = programProcessOf(program, elementHeader(source));
  const there = programProcessOf(program, elementHeader(element));
  return own === null || there === null ? own === there : definitionRefEquals(own.definition, there.definition);
}

/**
 * Whether `withdrawal` removes the element `id`: `id` lies in its region, or in a called process a Call in it calls, read
 * from the closed set of `id`'s element and the Calls around it (`originsOf`) and each one's closed chain (`chainOf`);
 * `null` where a set is not closed, so a search cut short settles nothing.
 */
export function removesChecked(program: Program, withdrawal: Withdrawal, id: ElementId): boolean | null {
  if (withdrawal.everything) return true;
  const element = programElement(program, id);
  if (element === null) return false;
  const origins = originsOf(program, element);
  if (origins === null) return null;
  let removes = false;
  for (const origin of origins) {
    const chain = chainOf(program, origin);
    if (chain === null) return null;
    removes ||= regionHolds(program, withdrawal, origin, chain);
  }
  return removes;
}

/**
 * Whether `id` is one of `handlers`, lies in one, or lies in a called process a Call in one calls; a set that is not closed
 * counts as holding it.
 */
function beneath(program: Program, handlers: ReadonlySet<ElementId>, id: ElementId): boolean {
  const element = handlers.size === 0 ? null : programElement(program, id);
  if (element === null) return false;
  const origins = originsOf(program, element);
  return origins === null || origins.some((origin) => {
    const chain = chainOf(program, origin);
    return chain === null || [origin, ...chain].some((enclosing) => handlers.has(elementHeader(enclosing).id));
  });
}

/**
 * Whether `withdrawal`, whose removed throws may have begun `handlers` (`handlersEnded`), may remove `id`: its region holds
 * it, or `removesChecked` cannot settle that, or such a handler does. Another throw may have begun the handler, so this
 * answers more than the run removes; where a removal excuses a conflict, `surelyRemoves` is asked.
 */
export const mayRemove = (program: Program, withdrawal: Withdrawal, handlers: ReadonlySet<ElementId>, id: ElementId): boolean =>
  (removesChecked(program, withdrawal, id) ?? true) || beneath(program, handlers, id);

/** Each Compensation throw and Cancel End of the program with the handlers it may begin (`handlersOf`): `Reading.begins`. */
export const handlersBegun = (reading: Reading, program: Program): Reading["begins"] =>
  program.elements.filter(reading.compensates)
    .map((thrower) => [elementHeader(thrower).id, handlersOf(reading, program, thrower).map((found) => elementHeader(found).id)]);

/**
 * The handlers the throws `withdrawal` may remove may have begun, with those begun by the throws in such a handler: a
 * throw's handlers run below it (COMPENSATION-SEMANTICS-SPEC I2), also where they are declared outside its Event
 * Sub-Process, so its removal ends them. Each round that adds a handler takes a throw more; once every throw's round has
 * passed, every handler is given.
 */
export function handlersEnded(reading: Reading, program: Program, withdrawal: Withdrawal): ReadonlySet<ElementId> {
  let found: ReadonlySet<ElementId> = new Set();
  for (let left = reading.begins.length; left > 0; left -= 1) {
    const before = found;
    const fresh = reading.begins.filter(([thrower]) => mayRemove(program, withdrawal, before, thrower))
      .flatMap(([, begun]) => begun).filter((handler) => !before.has(handler));
    if (fresh.length === 0) return before;
    found = new Set([...before, ...fresh]);
  }
  return new Set(reading.begins.flatMap(([, begun]) => begun));
}

/** Whether `withdrawal` surely removes `id`: `removesChecked` settles that it does. */
export const surelyRemoves = (program: Program, withdrawal: Withdrawal, id: ElementId): boolean =>
  removesChecked(program, withdrawal, id) ?? false;

/**
 * The names of `subscriptions`' conditions (`conditionNames`) and, as they open, of what opening them evaluates
 * (`armingReads`).
 */
const subscriptionNames = (program: Program, opening: boolean, subscriptions: readonly Subscription[]): NameSet =>
  subscriptions.reduce((found, subscription) => {
    const trigger = triggerCondition(subscription.trigger);
    return union(found, union(trigger === null ? noNames : conditionNames(program.options.conditionalRetrigger, opening, trigger),
      opening ? armingReads(subscription.trigger) : noNames));
  }, noNames);

/**
 * The subscriptions `element` opens as it begins (`opening`) or ends as it completes: its boundaries, its
 * catch, the Event Sub-Process starts of the level its entry opens (a Scope's children, a Call's called processes'), an
 * Event-Based Gateway's arms, and at the opening of a root start Event the root level's starts.
 */
function heldSubscriptions(program: Program, opening: boolean, element: Element): Subscription[] {
  const boundaries = (elementEnvelope(element)?.boundaries ?? []).map((attached) => attached.subscription);
  const event = elementEvent(element);
  const caught = event === null ? null : eventPayloadCatch(event[1]);
  const starts = (level: readonly Element[]): Subscription[] => level.flatMap((child) => {
    const start = eventSubProcessStart(child);
    return start === null ? [] : [start];
  });
  const scope = elementScope(element);
  const header: Header = elementHeader(element);
  const inner = scope !== null ? starts(programChildren(program, scope[0].id)) : [
    ...starts(calledLevel(program, element)),
    ...(opening && elementStart(element) !== null && header.parent === null && !programInCalledProcess(program, header.id)
      ? starts(programSiblings(program, header)) : []),
  ];
  const gateway = elementGateway(element);
  const arms = gateway !== null && routing(gateway[1]).waits
    ? flowTargets(program, elementOutgoing(element)).flatMap((arm) => {
      const armEvent = elementEvent(arm);
      const armCatch = armEvent === null ? null : eventPayloadCatch(armEvent[1]);
      return armCatch === null ? [] : [armCatch];
    })
    : [];
  return [...boundaries, ...(caught === null ? [] : [caught]), ...inner, ...arms];
}

/**
 * The names of the Conditional subscriptions that `withdrawals` end by removing what carries them: a boundary's host, a
 * catch, an Event Sub-Process.
 */
function endedBy(reading: Reading, program: Program, withdrawals: readonly Withdrawal[]): NameSet {
  if (withdrawals.length === 0) return noNames;
  const removals = withdrawals.map((withdrawal) => [withdrawal, handlersEnded(reading, program, withdrawal)] as const);
  return program.elements.reduce((found, element) => {
    if (!removals.some(([withdrawal, handlers]) => mayRemove(program, withdrawal, handlers, elementHeader(element).id))) return found;
    const event = elementEvent(element);
    const caught = event === null ? null : eventPayloadCatch(event[1]);
    const start = eventSubProcessStart(element);
    const own = [...(elementEnvelope(element)?.boundaries ?? []).map((attached) => attached.subscription),
      ...(caught === null ? [] : [caught]), ...(start === null ? [] : [start])];
    return union(found, subscriptionNames(program, false, own.filter(conditional)));
  }, noNames);
}

/**
 * Walk one closure from `begun`. Every element, boundary and passed host is taken at most once per kind of visit and
 * called instance (`Taken`); a write arms every Conditional of the program once, since it may resume one in the same
 * closure (CIB-EXT-0035). A visit that opens or ends a Conditional subscription, by beginning or completing the element
 * that holds it (`heldSubscriptions`) or by removing its carrier (`endedBy`), reads the names through which a write
 * ordered against it changes what it fires (`conditionNames`), so `races` refuses a concurrent unit's write either side
 * of a subscription's lifetime (CIB-OP-0016); opening any other subscription reads what it evaluates once
 * (`armingReads`). Subscriptions one arming may find true together, a contest the input's
 * ranking settles where writes after the opening fire one at a time, are read in full: the Conditional arms of an
 * Event-Based Gateway and an interrupting boundary or Event Sub-Process start may fire on entry (`entering`), so their
 * completion or removal reads every name a write may make them true through.
 *
 * A Call's entry begins the called instance it starts (`calledEntry`, issue #219), whose visits carry that Call
 * innermost on their chain, as everything does that they lead to inside the instance: its Errors and Escalations reach
 * only the catchers of its own callers along the chain (`catchersAlong`, `escapesAlong`), and its end completes only the
 * Call that started it (`onwardAlong`); a recursive instance is taken outside every instance (`calledChain`). The
 * instance is new, so another unit's removal reaches its work only by removing that Call, which `exposed` holds.
 * Handlers, Signal resumptions and the Conditionals a write arms may lie anywhere and are taken outside every instance.
 *
 * A write also evaluates what waits on its names: it releases every held occurrence whose availability reads one
 * (`releasedBy`), whose begin then reads its inputs in this closure, taken outside every instance and each once, when
 * the first such name is written; and it reads the whole condition of each Conditional it may make true (`wokenReads`),
 * so a concurrent unit's write of another name that condition reads is a race.
 */
export function closureWalk(reading: Reading, program: Program, walk: Walk, begun: readonly Visit[]): Closure {
  const boundaries = program.elements.reduce((count, element) => count + (elementEnvelope(element)?.boundaries.length ?? 0), 0);
  const calls = program.elements.filter((element) => {
    const activity = elementActivity(element);
    return activity !== null && workCall(activity[1].work) !== null;
  }).length;
  const size = (program.elements.length + program.flows.length + boundaries + 1) * (calls + 1);
  let frontier: Taken[] = begun.map((visit) => [visit, []] as const);
  const seen = new Set<string>();
  let found: Footprint = { reads: noNames, writes: noNames };
  let ends = false;
  const reached: ElementId[] = [];
  const locals: string[] = [];
  const begunIds: ElementId[] = [];
  const completed: ElementId[] = [];
  const withdraws: Withdrawal[] = [];
  const wakes: Visit[] = [];
  const taken: Taken[] = [];
  let armed = false;
  const add = (part: Contribution): void => {
    found = joined(found, part.footprint);
    locals.unshift(...part.locals);
    withdraws.unshift(...part.withdraws);
  };
  const stopsAt = (element: Element): boolean => walk.stop(element) && !runsThrough(reading, element);
  // Opening or ending a Conditional subscription, by beginning or completing its carrier, reads its condition's names,
  // and opening a Timer, Message or Signal what it evaluates once (`armingReads`).
  const lifetime = (visit: Visit): NameSet => {
    switch (visit.tag) {
      case VisitTag.Enters:
        return union(subscriptionNames(program, true, heldSubscriptions(program, true, visit.element)),
          stopsAt(visit.element) ? noNames : subscriptionNames(program, false, heldSubscriptions(program, false, visit.element)));
      case VisitTag.Completes:
        return subscriptionNames(program, false, heldSubscriptions(program, false, visit.element));
      case VisitTag.Fires:
      case VisitTag.Passes:
      case VisitTag.Released:
        return noNames;
    }
    return assertNever(visit);
  };
  // What one visit adds to the walk and the visits it leads to, each with its chain.
  const visited = (visit: Visit, chain: readonly ElementId[]): Taken[] => {
    const entry = (element: Element): Taken[] => [
      ...entering(reading, program, element).map((next) => [next, chain] as const),
      ...calledEntry(program, element).map((next) => [next, calledChain(elementHeader(element).id, chain)] as const),
    ];
    const following = (element: Element): Taken[] =>
      [...onwardAlong(reading, program, walk, element, chain), ...beyondAlong(reading, program, element, chain)];
    switch (visit.tag) {
      case VisitTag.Fires:
        reached.unshift(visit.boundary.id);
        add({ footprint: { reads: noNames, writes: { names: reading.fires(visit.boundary), all: false } }, locals: [], withdraws: [] });
        withdraws.unshift(...interruption(program, visit.boundary));
        return firedAlong(program, visit.boundary, chain);
      case VisitTag.Passes: {
        reached.unshift(elementHeader(visit.element).id);
        const own = footprint(program, visit.element);
        add({ footprint: { reads: own.reads, writes: union(own.writes, reading.writes(visit.element)) }, locals: [], withdraws: [] });
        return [];
      }
      case VisitTag.Completes:
        reached.unshift(elementHeader(visit.element).id);
        add(contributionAlong(reading, program, visit.element, chain));
        completed.unshift(elementHeader(visit.element).id);
        withdraws.unshift(...earlyEnd(reading, visit.element));
        return [...following(visit.element),
          ...(walk.ascends && reading.nextInstance(visit.element) ? [[toEnter(visit.element), chain] as const] : [])];
      case VisitTag.Released:
        return [[toEnter(visit.element), chain] as const];
      case VisitTag.Enters: {
        const element = visit.element;
        reached.unshift(elementHeader(element).id);
        const stops = stopsAt(element);
        begunIds.unshift(elementHeader(element).id);
        withdraws.unshift(...removal(reading, element));
        wakes.push(...opened(program, element, stops));
        if (stops) {
          found = joined(found, { reads: beginReads(program, element), writes: noNames });
          return entry(element);
        }
        const scope = elementScope(element);
        const onward = [...continuing(program, element), ...(scope === null ? [] : programEnteredChildren(program, scope[0].id))];
        add(contributionAlong(reading, program, element, chain));
        completed.unshift(elementHeader(element).id);
        ends ||= onward.length === 0;
        return [...entry(element), ...following(element)];
      }
    }
    return assertNever(visit);
  };
  // What the writes found release: what may be held beside the unit, or what it began itself.
  const releases = (): Visit[] =>
    releasedBy(program, found.writes, (element) => (walk.mayWait?.(element) ?? true) || begunIds.includes(elementHeader(element).id));
  // Running out of fuel answers what was found, which the walk checker then rejects (`walkChecked`).
  for (let fuel = 8 * size * size; fuel > 0; fuel -= 1) {
    const [head, ...rest] = frontier;
    if (head === undefined) break;
    frontier = rest;
    const [visit, chain] = head;
    const key = JSON.stringify([visitKey(visit), chain]);
    if (seen.has(key)) continue;
    seen.add(key);
    taken.unshift(head);
    const withdrawn = withdraws.length;
    const before = releases().map(visitKey);
    const next = visited(visit, chain);
    const released = releases().filter((entry) => !before.includes(visitKey(entry))).map((entry) => [entry, []] as const);
    // Removing a carrier ends its Conditional subscriptions as completing it does.
    found = joined(found, { reads: union(lifetime(visit), endedBy(reading, program, withdraws.slice(0, withdraws.length - withdrawn))), writes: noNames });
    const arms: boolean = !armed && (found.writes.names.length > 0 || found.writes.all);
    frontier = [...rest, ...next, ...released, ...(arms ? conditionalCatches(program).map((entry) => [entry, []] as const) : [])];
    armed ||= arms;
  }
  found = joined(found, { reads: wokenReads(program, found.writes), writes: noNames });
  return { footprint: found, ends, reached, locals, begun: begunIds, exposed: [], completed, withdraws, uses: [], wakes, taken, checked: false };
}
