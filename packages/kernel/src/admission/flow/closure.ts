/**
 * The closure walk, transcribed from `Kernel/Admission/Flow/Closure.lean`: the work a token, a firing or a raise reaches
 * before it waits, joins or ends, read by the order checks of `admission/flow/concurrency.ts` and the registry's
 * `closureReach`, and the visits one write may wake (`writeWakes`). It builds on `admission/flow.ts`'s structural reading
 * of flows and Scopes.
 */
// guard-exception(10): the part that reads which Errors leave a process level needs the walk's entries and is read by both
// the walk checker and the concurrency checks, so a module of its own is a sixth direct importer of this one, above guard
// 15's limit of five (tried 2026-12-28).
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
  programCaller,
  programChildren,
  programProcessChildren,
  programElement,
  programInCalledProcess,
  programProcessOf,
  programSiblings,
  scopeKindStart,
  throwView,
  triggerCondition,
  triggerView,
  UnhandledError,
  workCall,
  type Boundary,
  type CalledProcess,
  type Element,
  type ElementId,
  type Header,
  type Program,
  type SignalTrigger,
  type Subscription,
} from "../../il/types.js";
import { conditionNames, footprint, joined, type Footprint } from "../../il/footprint.js";
import {
  armingReads, beginReads, callInputs, expressionReads, heldLoopReads, mappingReads, meets, noNames, releaseReads, sourceReads,
  union, type NameSet,
} from "../../il/reads.js";
import { awaitsStimulus, begunInside, continuing, flowTargets, leaving, routing } from "../flow.js";

// What a walk's reader needs beside its closure, as Lean's public imports hand it on.
export { awaitsStimulus, noNames, union, type NameSet };

/**
 * What a closure walk reads of an element beyond the IL, filled by `admission-registry.ts` `reading` from the
 * admissions that own each part, since this module matches none of `Trigger`, `Throw` or `Work`: what an element writes
 * when it runs through its closure beyond its envelope's outputs and a Call's (its work's result, its catch's outputs
 * and variables, what its Signal's receivers install, a loop's output collection), the names a looping element writes
 * into scope occurrences of its own (its counters and each instance's items), what a boundary writes when it fires,
 * whether an element's run may raise an Error, Escalation or Cancel in its closure, whether a subscription catches such
 * a raise, whether an element begins compensation handlers, whether a subscription starts a Compensation Event
 * Sub-Process, whether a looping element may run no instance and whether completing one of its instances may begin
 * another in the same closure, whether its instances run at once, whether beginning an element removes everything else in its parent's interior (an
 * interrupting Event Sub-Process), the code of an Error an element's run may raise in its closure (`{ code }` for a
 * thrown Error, `{ code: null }` for one of any code a work may raise, `null` for none; a Call's codes are what its
 * called processes let escape, `escaping`, so this reading is not consulted for one), whether a subscription takes
 * every Error of a code (`null`: of any code), and whether an element's run raises an Escalation, after which its
 * thrower goes on unless the catcher interrupts it.
 */
export type Reading = Readonly<{
  writes: (element: Element) => NameSet;
  locals: (element: Element) => readonly string[];
  fires: (attached: Boundary) => NameSet;
  raises: (element: Element) => boolean;
  catchesRaise: (subscription: Subscription) => boolean;
  compensates: (element: Element) => boolean;
  exitCompensates: (element: Element) => boolean;
  compensationStart: (subscription: Subscription) => boolean;
  mayRunNone: (element: Element) => boolean;
  nextInstance: (element: Element) => boolean;
  runsAtOnce: (element: Element) => boolean;
  interrupts: (element: Element) => boolean;
  errorCode: (element: Element) => Readonly<{ code: string | null }> | null;
  catchesError: (subscription: Subscription, code: string | null) => boolean;
  escalates: (element: Element) => boolean;
  /**
   * Each Compensation throw and Cancel End with the handlers it may begin, read once per admission check, since every
   * completion of a handler asks it of every throw (`handlersBegun`, which leaves out a throw whose handlers are not settled).
   */
  begins: readonly (readonly [ElementId, readonly ElementId[]])[];
  /**
   * The parked Inclusive joins a token leaving an element may release, read once per admission check, since every closure
   * asks it of every element its tokens leave (`level.ts` `unblocks`).
   */
  releases: ReadonlyMap<ElementId, readonly ElementId[]>;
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
 * A visit with the innermost called instance it lies in, by the Call of its walk that started it, `null` outside every one
 * (issue #219). What happens in an instance does not depend on the Calls around its own until it ends or raises, so a walk
 * takes a visit once per innermost Call, and its `entries` say where a Call's instance goes on (`Entry`).
 */
export type Taken = readonly [Visit, ElementId | null];

/**
 * A Call a walk entered, with the innermost called instance it was entered from. A called instance's end completes its Call
 * there, and its Errors and Escalations reach that Call's catchers there, as the run resolves them by the instance's own
 * caller. The chains of Calls a visit may lie in are the paths along the entries.
 */
export type Entry = readonly [call: ElementId, within: ElementId | null];

/** An element a raise starts from or passes, with the innermost called instance it lies in. */
export type Raise = readonly [Element, ElementId | null];

/** What a walk has still to take: a visit, a Call's entry, or an element a raise starts from or passes. */
export enum TaskTag {
  Visit = "visit",
  Entry = "entry",
  Raise = "raise",
}

export type Task =
  | Readonly<{ tag: TaskTag.Visit; taken: Taken }>
  | Readonly<{ tag: TaskTag.Entry; entry: Entry }>
  | Readonly<{ tag: TaskTag.Raise; raise: Raise }>;

/** The tasks of `visits`, each in the called instance `top` started. */
export const visiting = (visits: readonly Visit[], top: ElementId | null): Task[] =>
  visits.map((visit) => ({ tag: TaskTag.Visit, taken: [visit, top] }));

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
 * (`wakes`). `taken` are the visits the walk took, each with the called instance it lies in (`Taken`), `entries` the Calls
 * it entered and `raises` the elements its raises start from or pass; `exposed` are
 * the elements it begins or completes outside every called instance a Call of the walk started, where another unit's removal may
 * reach them, which, as `uses`, `admission/flow/check.ts` `checkedWalk` reads off what the walk found; `checked` is
 * whether `walkChecked` accepted the answer as closed under the walk's rules, which the search alone never sets.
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
  entries: readonly Entry[];
  raises: readonly Raise[];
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
      programCaller(program, elementHeader(element)), work).some((called) => definitionRefEquals(called.definition, process.definition));
  });
}

/**
 * Where a raise from `element` may be caught: a boundary of the element itself, if it is an Activity or Scope, or of an
 * enclosing one, whose host it interrupts and passes, an Event Sub-Process of an enclosing Scope or of the process
 * level, and from a called process's level a Call's catchers in its caller. Any raised kind and code counts.
 */
export function catchers(reading: Reading, program: Program, element: Element): Visit[] {
  return callerClosure(program, program.elements.length, [element]).flatMap((origin) =>
    [...levelCatchers(reading, program, origin), ...callersOf(program, origin).map(toPass)]);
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

/** The called instances `call` was entered from, as `entries` say. */
export const withins = (entries: readonly Entry[], call: ElementId): (ElementId | null)[] =>
  entries.filter(([entered]) => entered === call).map(([, within]) => within);

/**
 * `found` and, round by round, the instances around its members along `entries`, leaving only a Call `passes` admits,
 * until a round adds none: at most one round per entry.
 */
export function outward(entries: readonly Entry[], passes: (call: ElementId) => boolean, fuel: number, found: readonly (ElementId | null)[]): (ElementId | null)[] {
  let around = [...found];
  for (let left = fuel; left > 0; left -= 1) {
    const before = around;
    const fresh = [...new Set(before.flatMap((top) => top !== null && passes(top) ? withins(entries, top) : []).filter((top) => !before.includes(top)))];
    if (fresh.length === 0) break;
    around = [...before, ...fresh];
  }
  return around;
}

/** Whether a chain of Calls around the instance `entry` was made from may hold its Call, so that it starts a recursive instance. */
export const recurs = (entries: readonly Entry[], [call, within]: Entry): boolean =>
  outward(entries, () => true, entries.length, [within]).includes(call);

/**
 * The elements a raise passes next from `[element, top]`: inside a called instance its Call, wherever it was entered from;
 * outside every one, any Call of the process it lies in.
 */
export function passing(program: Program, entries: readonly Entry[], [element, top]: Raise): Raise[] {
  if (top === null) return callersOf(program, element).map((call) => [call, null] as const);
  const call = programElement(program, top);
  return call === null ? [] : withins(entries, top).map((within) => [call, within] as const);
}

/** What a raise passing `passed` leads to: each Call is passed, which writes its outputs, and the raise goes on from it. */
export const passed = (calls: readonly Raise[]): Task[] =>
  calls.flatMap(([call, within]) => [...visiting([toPass(call)], within), { tag: TaskTag.Raise, raise: [call, within] } as const]);

/**
 * Whether an element is a compensation handler: a Compensation Activity (`elementIsCompensationActivity`) or a
 * Compensation Event Sub-Process. An admitted program marks no Event Sub-Process with another start (`handlerPlacement` in
 * `admission-registry.ts`), whose end completes its parent as a handler's does not.
 */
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

/** The handlers `Reading.begins` lists for the throw `thrower`, `null` where it has no entry. */
export const tabled = (reading: Reading, thrower: Element): readonly ElementId[] | null =>
  reading.begins.find(([id]) => id === elementHeader(thrower).id)?.[1] ?? null;

/**
 * The handlers a Compensation throw or Cancel End may begin, as `Reading.begins` lists them. Which records it finds is the
 * run's; any may be there.
 */
export function handlersOf(reading: Reading, program: Program, thrower: Element): Element[] {
  return (tabled(reading, thrower) ?? []).flatMap((id) => programElement(program, id) ?? []);
}

/**
 * What the completion of the handler `element` makes of the throws that may have begun it: every handler one of them may
 * begin and each one's continuation, each once however many throws share their handlers.
 */
export function fellows(reading: Reading, program: Program, element: Element): Visit[] {
  const id = elementHeader(element).id;
  const own = reading.begins.filter(([, handlers]) => handlers.includes(id));
  const handlers = new Set(own.flatMap(([, listed]) => listed));
  const throwers = new Set(own.map(([thrower]) => thrower));
  return [...program.elements.filter((other) => handler(reading, other) && handlers.has(elementHeader(other).id)).map(toEnter),
    ...program.elements.filter((thrower) => reading.compensates(thrower) && throwers.has(elementHeader(thrower).id)).map(toComplete)];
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
  return [...(reading.raises(element) ? catchers(reading, program, element) : []), ...besides(reading, program, element, completes)];
}

/** What `beyond` makes besides the catchers of a raise. */
export function besides(reading: Reading, program: Program, element: Element, completes: boolean): Visit[] {
  const compensated = reading.compensates(element) ? handlersOf(reading, program, element).map(toEnter) : [];
  const continued = completes && handler(reading, element) ? fellows(reading, program, element) : [];
  return [...compensated, ...continued, ...signalsCaught(program, element)];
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

/** The visits a fired boundary's tokens make. */
export const firedVisits = (program: Program, attached: Boundary): Visit[] => flowTargets(program, attached.outgoing).map(toEnter);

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

/** Whether a token leaving `element` ends at its process level and so, where `walk` ascends into it, completes `call`. */
export const returns = (reading: Reading, program: Program, walk: Walk, element: Element, call: ElementId): boolean =>
  walk.ascends && continuing(program, element).length === 0 && !handler(reading, element) &&
  elementHeader(element).parent === null && (walk.ascendsInto?.(call) ?? true);

/**
 * `onwardVisits` from a visit lying in the called instance `top` started: a token ending at that instance's process level
 * completes only that Call, wherever it was entered from (`feature/work/call.ts`); outside every one, every Call of its
 * process.
 */
export function onwardAlong(reading: Reading, program: Program, walk: Walk, entries: readonly Entry[], element: Element, top: ElementId | null): Task[] {
  if (top === null || elementHeader(element).parent !== null) return visiting(onwardVisits(reading, program, walk, element), top);
  const call = programElement(program, top);
  return [...visiting(continuing(program, element).map(toEnter), top),
    ...(call !== null && returns(reading, program, walk, element, top) ? withins(entries, top).flatMap((within) => visiting([toComplete(call)], within)) : [])];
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
    programCaller(program, elementHeader(element)), work).flatMap((process) => programProcessChildren(program, process));
}

/**
 * The none starts of the level a Call's entry opens. The entry begins only the first of the bound process's
 * (`feature/work/call.ts` `invoke`); every one is taken, since the selector may bind any process of the level.
 */
function calledStarts(program: Program, element: Element): Element[] {
  return calledLevel(program, element).filter((child) => {
    const start = elementStart(child);
    return start !== null && start[1].subscription === null;
  });
}

/**
 * What the entry of `element` begins in the level it opens, a Scope's children or the instance a Call starts: `begun`, its
 * start Events or, without one, the children no flow leads to (`feature/scopes.ts` `behaveSubProcess`), at a Call the called
 * none starts (`feature/work/call.ts` `invoke`); and `fired`, the Event Sub-Processes whose Conditional start may hold already,
 * which the entry evaluates as it opens the level (`step/begin.ts` `afterEntry`, `openInstance`), before anything begun
 * there runs. Nothing for any other element. The one list of what an entry begins: every check that walks from an entry or
 * holds its firings against other work reads it. What only counts the tokens of a level reads that level's elements instead
 * (`begunOnEntry` and `arrivesTwice` along its flows, which join no Event Sub-Process to them; `concurrentLevel`, which counts
 * one that does not interrupt by itself), and whether a walk goes on inside a Scope is `begunInside`. What hangs on the element itself,
 * a boundary or an Event-Based Gateway's arm, lies outside the level, so an instance of a loop begins it no more than a token
 * there does.
 */
export type LevelEntry = Readonly<{ begun: readonly Element[]; fired: readonly Element[] }>;
export function levelEntry(program: Program, element: Element): LevelEntry {
  const scope = elementScope(element);
  return scope === null
    ? { begun: calledStarts(program, element), fired: startingSubProcesses(calledLevel(program, element), conditional) }
    : { begun: begunInside(program, element), fired: startingSubProcesses(programChildren(program, scope[0].id), conditional) };
}

/** The visits of `levelEntry`. */
export function enteredVisits(program: Program, element: Element): Visit[] {
  const { begun, fired } = levelEntry(program, element);
  return [...begun, ...fired].map(toEnter);
}

/**
 * What a Call's entry begins in the called instance it starts, in the same closure (`levelEntry`, issue #219). Apart from
 * `entering`, since these visits lie in that instance and carry the Call.
 */
export const calledEntry = (program: Program, element: Element): Visit[] =>
  elementScope(element) === null ? enteredVisits(program, element) : [];

/**
 * The visits beginning `element` makes in its own process: what a Scope's entry begins in it (`levelEntry`) and, as before it
 * completes, its flows; a loop that may run no instance completes at once; a Conditional boundary and an Event-Based
 * Gateway's Conditional arm may fire on entry. A Call's entry into its called instance is `calledEntry`.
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
  const nested = elementScope(element) === null ? [] : enteredVisits(program, element);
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
 * Whether `element` has a Data Input Association, its envelope's or a Call's, whose source may be unavailable: one that
 * reads a name, since a literal never leaves it unavailable. This is whether an instance's input may hold, distinct
 * from a held Multi-Instance body's count or collection (`heldLoopReads`). No name counts as present, a loop's item
 * included, the element's own instance's too: a command may delete it (`removeVariables`) at any wait before the read,
 * an instance's own `asyncBefore` job included, so the reader may enter the held state; and a write with
 * `WriteRule.own`, which no `UndeclaredWrite` restricts (`landing`: a delivery's locals through `ctxFrameWrite`, a
 * Script's `setLocal`, a worker's locals), may land it again, so a write of it may release the reader (third and fourth
 * K5b reviews, B5-B7: `held-carried-offers` reached, a held framed occurrence without its frame, and a release outside
 * `holders`, on admitted models; `packages/kernel/test/held-loop-item.test.ts`).
 */
export function holdsInput(element: Element): boolean {
  return [...(elementEnvelope(element)?.inputs ?? []), ...callInputs(element)].some((mapping) => {
    const reads = sourceReads(mapping.source);
    return mapping.dialect === MappingDialect.DataAssociation && (reads.all || reads.names.length > 0);
  });
}

/**
 * Whether an occurrence of `element` may wait in the Ready state for an unavailable InputSet (BPMN 2.0.2 §10.4.2), so
 * that a later write may release it: an Activity, embedded Sub-Process or Transaction with a Data Input Association
 * whose source may be unavailable (`holdsInput`), or a Multi-Instance body under `MultiInstanceInputFailure.Hold` whose
 * count or collection reads a name (`heldLoopReads`), since a literal never leaves it unavailable. An Event Sub-Process
 * holds as an Activity does (R-24): its interruption ran at its trigger, so its release enters it.
 */
export function mayHold(program: Program, element: Element): boolean {
  if (elementEnvelope(element) === null) return false;
  const loop = heldLoopReads(program, element);
  return holdsInput(element) || loop.all || loop.names.length > 0;
}

/** Every element that may hold (`mayHold`). It reads the program alone, so a walk settles it once and not per visit. */
export const holders = (program: Program): Element[] => program.elements.filter((element) => mayHold(program, element));

/** The releases of every element that may hold (`mayHold`). */
export const releasable = (program: Program): Visit[] => holders(program).map(toRelease);

/** The releases a write of `written` may make: of every element that may hold, `held`, beside the writer, and whose availability reads such a name. */
export const releasedBy = (program: Program, held: readonly Element[], written: NameSet, mayWait: (element: Element) => boolean = () => true): Visit[] =>
  held.filter((element) => meets(releaseReads(program, element), written) && mayWait(element)).map(toRelease);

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
  return [...conditionalCatches(program).filter((visit) => mayMakeTrue(program, written, visit)), ...releasedBy(program, holders(program), written)];
}

/**
 * The subscriptions a raise is offered on its way outward along `chain`, an element and those that enclose it, as the run's
 * search offers them (`feature/propagation.ts` `searchScopes`): each element's boundaries, then the Event Sub-Processes beside
 * it, none while it is an interrupting one, whose parent starts no new Event Handler (BPMN 2.0.2 §13.5.4), and never itself.
 * Past a compensation handler nothing is offered: its context stands for a subject that has completed. The walk's own
 * catchers (`levelCatchers`) count every one instead, since a visit too many only adds conflicts.
 */
function raiseOffers(reading: Reading, program: Program, chain: readonly Element[]): Subscription[] {
  const found: Subscription[] = [];
  for (const inner of chain) {
    found.push(...(elementEnvelope(inner)?.boundaries ?? []).map(({ subscription }) => subscription));
    if (handler(reading, inner)) break;
    if (reading.interrupts(inner)) continue;
    found.push(...programSiblings(program, elementHeader(inner)).flatMap((start) => {
      const subscription = elementHeader(start).id === elementHeader(inner).id ? null : eventSubProcessStart(start);
      return subscription === null ? [] : [subscription];
    }));
  }
  return found;
}

/**
 * Whether a catcher the run offers a raise from `element` within its own process level (`raiseOffers`) surely takes an Error of
 * `code` (`null`: any code; `Reading.catchesError`). A catcher in a caller is not counted, since another caller may lack it.
 */
function caughtWithin(reading: Reading, program: Program, element: Element, code: string | null): boolean {
  return raiseOffers(reading, program, [element, ...ancestors(program, elementHeader(element).parent)])
    .some((subscription) => reading.catchesError(subscription, code));
}

/** Every Call Activity with the elements declared in the processes its selector binds. */
const callInteriors = (program: Program): (readonly [Element, readonly Element[]])[] => program.elements.flatMap((element) => {
  const activity = elementActivity(element);
  const work = activity === null ? null : workCall(activity[1].work);
  return work === null ? [] : [[element, programCalledProcessFor(program, program.options.calledElementResolution,
    programCaller(program, elementHeader(element)), work)
    .flatMap((process) => declaredIn(program, program.elements.length, programProcessChildren(program, process)))] as const];
});

/**
 * `found` and, round by round, the Calls of `interiors` with a member of `found` inside that `passes` admits, until a round
 * adds none: at most one round per Call.
 */
function raisersOf(interiors: readonly (readonly [Element, readonly Element[]])[], passes: (member: Element) => boolean, fuel: number, found: readonly Element[]): Element[] {
  let raisers = [...found];
  for (let left = fuel; left > 0; left -= 1) {
    const before = raisers;
    const fresh = interiors.filter(([call, inner]) => !holdsId(before, call) && inner.some((member) => holdsId(before, member) && passes(member)));
    if (fresh.length === 0) break;
    raisers = [...before, ...fresh.map(([call]) => call)];
  }
  return raisers;
}

/** An Error some element may raise, its code (`null`: any code), with that element and every Call it may escape to. */
export type Escape = Readonly<{ code: string | null; raisers: readonly Element[] }>;

/**
 * The Errors the program's elements may raise (`Reading.errorCode`), each with the Calls whose called processes let it
 * escape, at any depth there, through elements whose own process level does not surely take it (`caughtWithin`).
 */
export function escaping(reading: Reading, program: Program): Escape[] {
  const interiors = callInteriors(program);
  return program.elements.flatMap((element) => {
    const activity = elementActivity(element);
    const raised = activity !== null && workCall(activity[1].work) !== null ? null : reading.errorCode(element);
    return raised === null ? [] : [{ code: raised.code,
      raisers: raisersOf(interiors, (member) => !caughtWithin(reading, program, member, raised.code), interiors.length, [element]) }];
  });
}

/** The codes of the Errors `element`'s run may raise that no catcher of its own process level surely takes, `null` standing for any code. */
const escapingCodes = (reading: Reading, program: Program, errors: readonly Escape[], element: Element): (string | null)[] =>
  errors.filter(({ code, raisers }) => holdsId(raisers, element) && !caughtWithin(reading, program, element, code)).map(({ code }) => code);

/**
 * The whole instance an Error that no catcher takes ends under `UnhandledError.FailsInstance` (BPMN 2.0.2 Table 10.88,
 * "termination of the Process instance"; `feature/propagation.ts` `unhandledError`), which removes every sibling
 * branch's and instance's work as an interruption does (issue #81).
 */
function unhandled(reading: Reading, program: Program, element: Element): Withdrawal[] {
  return program.options.unhandledError === UnhandledError.FailsInstance && escapingCodes(reading, program, escaping(reading, program), element).length > 0
    ? [{ source: elementHeader(element).id, root: null, inclusive: false, everything: true }]
    : [];
}

/**
 * What `element` contributes when it runs: its reads, its shared and own writes, and the regions its run may remove
 * beyond its flows, the whole instance when it may raise an Error no catcher takes (`unhandled`). Every path that counts
 * a run counts all three.
 */
export type Contribution = Readonly<{ footprint: Footprint; locals: readonly string[]; withdraws: readonly Withdrawal[] }>;

/** `contribution` without the regions, which a walk reads off its finished entries (`escaped`). */
export function running(reading: Reading, program: Program, element: Element): Contribution {
  const own = footprint(program, element);
  return { footprint: { reads: own.reads, writes: union(own.writes, reading.writes(element)) }, locals: reading.locals(element), withdraws: [] };
}

export function contribution(reading: Reading, program: Program, element: Element): Contribution {
  return { ...running(reading, program, element), withdraws: unhandled(reading, program, element) };
}

/**
 * The whole instance for every run a walk took whose Error may escape it: one no catcher of its own process level surely
 * takes, nor one of the level of any Call along some chain of `entries` out of every called instance (issue #81).
 */
export function escaped(reading: Reading, program: Program, entries: readonly Entry[], runs: readonly Raise[]): Withdrawal[] {
  if (program.options.unhandledError !== UnhandledError.FailsInstance) return [];
  const errors = escaping(reading, program);
  return runs.filter(([element, top]) => escapingCodes(reading, program, errors, element).some((code) =>
    outward(entries, (id) => {
      const call = programElement(program, id);
      return call === null || !caughtWithin(reading, program, call, code);
    }, entries.length, [top]).includes(null)))
    .map(([element]) => ({ source: elementHeader(element).id, root: null, inclusive: false, everything: true }));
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

/** `found` and, round by round, what `next` gives for its members, each once, until a round adds none. */
export function outwardFrom(program: Program, next: (member: Element) => readonly Element[], fuel: number, found: readonly Element[]): Element[] {
  let closure = [...found];
  for (let left = fuel; left > 0; left -= 1) {
    const before = closure;
    const around = before.flatMap(next);
    const fresh = program.elements.filter((other) => holdsId(around, other) && !holdsId(before, other));
    if (fresh.length === 0) break;
    closure = [...before, ...fresh];
  }
  return closure;
}

/** `found` and the Calls of the called processes its members belong to, outward (`outwardFrom`). */
const callerClosure = (program: Program, fuel: number, found: readonly Element[]): Element[] =>
  outwardFrom(program, (member) => callersOf(program, member), fuel, found);

/**
 * `element` and every Call around the called process it belongs to, outward, when that list is closed: every Call of the
 * called process a member belongs to is a member. A call cycle is closed and refuses nothing.
 */
export function originsOf(program: Program, element: Element): Element[] | null {
  const origins = callerClosure(program, program.elements.length, [element]);
  return origins.every((member) => callersOf(program, member).every((call) => holdsId(origins, call))) ? origins : null;
}

/** Whether `left` and `right` lie in one process: the root process, or one called process. */
export function sameProcess(program: Program, left: Element, right: Element): boolean {
  const own = programProcessOf(program, elementHeader(left));
  const there = programProcessOf(program, elementHeader(right));
  return own === null || there === null ? own === there : definitionRefEquals(own.definition, there.definition);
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
  return source !== null && sameProcess(program, source, element);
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
 * Where a run of `element` stands: in the Scope that declares it, or at a called process's level in one of its Calls; a
 * compensation handler beside the throw or Cancel End that began it, one of those `Reading.begins` lists it for, which may
 * stand outside the Sub-Process that declares the handler and outlive it (`feature/compensation.ts` `beginHandler`). `null`
 * at the root process's level, which nothing holds, and for a handler while a throw of the program has no entry there.
 */
export function standsIn(reading: Reading, program: Program, element: Element): readonly Element[] | null {
  const { id, parent } = elementHeader(element);
  if (handler(reading, element)) {
    const throwers = program.elements.filter(reading.compensates);
    return throwers.every((thrower) => tabled(reading, thrower) !== null)
      ? throwers.filter((thrower) => tabled(reading, thrower)?.includes(id))
      : null;
  }
  if (parent !== null) {
    const scope = programElement(program, parent);
    return scope === null ? null : [scope];
  }
  const process = programProcessOf(program, elementHeader(element));
  return process === null ? null : callers(program, process);
}

/**
 * Whether a way outward that has reached `member` meets what `withdrawal` removes: its root, when `inclusive`, what the root
 * declares, or at `root = null` an element of its source's process level. A way `standsIn` does not settle, or `found` has
 * not followed, counts as meeting it.
 */
function regionMeets(reading: Reading, program: Program, withdrawal: Withdrawal, found: readonly Element[], member: Element): boolean {
  const { id, parent } = elementHeader(member);
  const { root } = withdrawal;
  const source = programElement(program, withdrawal.source);
  const removed = root === null ? source !== null && sameProcess(program, source, member)
    : (withdrawal.inclusive && id === root) || (!handler(reading, member) && parent === root);
  const around = standsIn(reading, program, member);
  return removed || (around === null ? handler(reading, member) || parent !== null : !around.every((other) => holdsId(found, other)));
}

/**
 * Whether `withdrawal` may remove a run of the element `id`: some way outward from it (`standsIn`) meets the region. A
 * handler ends with a throw in the region that may have begun it, also where it is declared outside the region
 * (COMPENSATION-SEMANTICS-SPEC I2), and outlives a region that declares it where only throws outside begin it. Another
 * throw may have begun the handler, so this answers more than the run removes; what excuses a conflict asks `surelyRemoves`.
 */
export function mayRemove(reading: Reading, program: Program, withdrawal: Withdrawal, id: ElementId): boolean {
  const element = programElement(program, id);
  if (withdrawal.everything || element === null) return withdrawal.everything;
  const found = outwardFrom(program, (member) => standsIn(reading, program, member) ?? [], program.elements.length, [element]);
  return found.some((member) => regionMeets(reading, program, withdrawal, found, member));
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
export function endedBy(reading: Reading, program: Program, withdrawals: readonly Withdrawal[]): NameSet {
  if (withdrawals.length === 0) return noNames;
  return program.elements.reduce((found, element) => {
    if (!withdrawals.some((withdrawal) => mayRemove(reading, program, withdrawal, elementHeader(element).id))) return found;
    const event = elementEvent(element);
    const caught = event === null ? null : eventPayloadCatch(event[1]);
    const start = eventSubProcessStart(element);
    const own = [...(elementEnvelope(element)?.boundaries ?? []).map((attached) => attached.subscription),
      ...(caught === null ? [] : [caught]), ...(start === null ? [] : [start])];
    return union(found, subscriptionNames(program, false, own.filter(conditional)));
  }, noNames);
}

/** Whether a walk stops at `element` and only begins it. */
export const stopsAt = (reading: Reading, walk: Walk, element: Element): boolean => walk.stop(element) && !runsThrough(reading, element);

/** The element a visit runs: one that completes, or that the walk enters and does not stop at. */
export const ranElement = (reading: Reading, walk: Walk, visit: Visit): Element | null =>
  visit.tag === VisitTag.Completes || (visit.tag === VisitTag.Enters && !stopsAt(reading, walk, visit.element)) ? visit.element : null;

/**
 * What a Call's new entry leads to: what its called instance begins, outside every instance too for every entry that may
 * start a recursive one (`recurs`), and, where the walk already ended that instance or raised in it, what that makes in
 * the instance it was entered from.
 */
function entryTasks(reading: Reading, program: Program, walk: Walk, found: Pick<Closure, "taken" | "entries" | "raises">, entry: Entry): Task[] {
  const [id, within] = entry;
  const call = programElement(program, id);
  if (call === null) return [];
  const looped = recurs(found.entries, entry) ? found.entries.filter((other) => recurs(found.entries, other)) : [];
  const ended = found.taken.some(([visit, top]) => {
    const element = top === id ? ranElement(reading, walk, visit) : null;
    return element !== null && returns(reading, program, walk, element, id);
  });
  return [
    ...visiting(calledEntry(program, call), id),
    ...visiting(program.elements.filter((element) => looped.some(([again]) => again === elementHeader(element).id))
      .flatMap((element) => calledEntry(program, element)), null),
    ...(ended ? visiting([toComplete(call)], within) : []),
    ...(found.raises.some(([, top]) => top === id) ? passed([[call, within]]) : []),
  ];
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
 * A Call's entry begins the called instance it starts (`calledEntry`, issue #219), whose visits carry that Call, as
 * everything does that they lead to inside the instance. An end of it completes the Call, and its Errors and Escalations
 * reach the Call's catchers, in every instance the Call was entered from (`Entry`, `onwardAlong`, `passing`), so a Call
 * entered from a further instance is completed and passed there too. A raise climbs once per element and called instance,
 * whatever raised it. A recursive instance (`recurs`) is taken outside every instance too, where its catchers, ends and
 * exposure are the caller-blind ones that hold of any instance. The instance is new, so another unit's removal reaches its
 * work only by removing that Call, which `exposed` holds. Handlers, Signal resumptions and the Conditionals a write arms
 * may lie anywhere and are taken outside every instance.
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
  const held = holders(program);
  const frontier: Task[] = visiting(begun, null);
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
  const entries: Entry[] = [];
  const raises: Raise[] = [];
  let armed = false;
  const add = (part: Contribution): void => {
    found = joined(found, part.footprint);
    locals.unshift(...part.locals);
    withdraws.unshift(...part.withdraws);
  };
  // Opening or ending a Conditional subscription, by beginning or completing its carrier, reads its condition's names,
  // and opening a Timer, Message or Signal what it evaluates once (`armingReads`).
  const lifetime = (visit: Visit): NameSet => {
    switch (visit.tag) {
      case VisitTag.Enters:
        return union(subscriptionNames(program, true, heldSubscriptions(program, true, visit.element)),
          stopsAt(reading, walk, visit.element) ? noNames : subscriptionNames(program, false, heldSubscriptions(program, false, visit.element)));
      case VisitTag.Completes:
        return subscriptionNames(program, false, heldSubscriptions(program, false, visit.element));
      case VisitTag.Fires:
      case VisitTag.Passes:
      case VisitTag.Released:
        return noNames;
    }
    return assertNever(visit);
  };
  // What one visit adds to the walk and what it leads to, each with the called instance it lies in.
  const visited = (visit: Visit, top: ElementId | null): Task[] => {
    const entry = (element: Element): Task[] => [...visiting(entering(reading, program, element), top),
      ...(calledEntry(program, element).length === 0 ? [] : [{ tag: TaskTag.Entry, entry: [elementHeader(element).id, top] } as const])];
    const following = (element: Element): Task[] => [...onwardAlong(reading, program, walk, entries, element, top),
      ...(reading.raises(element) ? [{ tag: TaskTag.Raise, raise: [element, top] } as const] : []),
      ...visiting(besides(reading, program, element, true), null)];
    switch (visit.tag) {
      case VisitTag.Fires:
        reached.unshift(visit.boundary.id);
        add({ footprint: { reads: noNames, writes: reading.fires(visit.boundary) }, locals: [], withdraws: [] });
        withdraws.unshift(...interruption(program, visit.boundary));
        return visiting(firedVisits(program, visit.boundary), top);
      case VisitTag.Passes: {
        reached.unshift(elementHeader(visit.element).id);
        const own = footprint(program, visit.element);
        add({ footprint: { reads: own.reads, writes: union(own.writes, reading.writes(visit.element)) }, locals: [], withdraws: [] });
        return [];
      }
      case VisitTag.Completes:
        reached.unshift(elementHeader(visit.element).id);
        add(running(reading, program, visit.element));
        completed.unshift(elementHeader(visit.element).id);
        withdraws.unshift(...earlyEnd(reading, visit.element));
        return [...following(visit.element),
          ...visiting(walk.ascends && reading.nextInstance(visit.element) ? [toEnter(visit.element)] : [], top)];
      case VisitTag.Released:
        return visiting([toEnter(visit.element)], top);
      case VisitTag.Enters: {
        const element = visit.element;
        reached.unshift(elementHeader(element).id);
        const stops = stopsAt(reading, walk, element);
        begunIds.unshift(elementHeader(element).id);
        withdraws.unshift(...removal(reading, element));
        wakes.push(...opened(program, element, stops));
        if (stops) {
          found = joined(found, { reads: beginReads(program, element), writes: noNames });
          return entry(element);
        }
        add(running(reading, program, element));
        completed.unshift(elementHeader(element).id);
        ends ||= continuing(program, element).length === 0 && begunInside(program, element).length === 0;
        return [...entry(element), ...following(element)];
      }
    }
    return assertNever(visit);
  };
  // What the writes found release: what may be held beside the unit, or what it began itself.
  const releases = (): Visit[] =>
    releasedBy(program, held, found.writes, (element) => (walk.mayWait?.(element) ?? true) || begunIds.includes(elementHeader(element).id));
  // Running out of fuel answers what was found, which the walk checker then rejects (`walkChecked`).
  const fuel = 8 * size * size;
  for (let at = 0; at < fuel; at += 1) {
    const head = frontier[at];
    if (head === undefined) break;
    if (head.tag === TaskTag.Entry) {
      if (entries.some(([call, within]) => call === head.entry[0] && within === head.entry[1])) continue;
      entries.unshift(head.entry);
      frontier.push(...entryTasks(reading, program, walk, { taken, entries, raises }, head.entry));
      continue;
    }
    if (head.tag === TaskTag.Raise) {
      const [element, within] = head.raise;
      if (raises.some(([other, top]) => elementHeader(other).id === elementHeader(element).id && top === within)) continue;
      raises.unshift(head.raise);
      frontier.push(...visiting(levelCatchers(reading, program, element), within), ...passed(passing(program, entries, head.raise)));
      continue;
    }
    const [visit, top] = head.taken;
    const key = JSON.stringify([visitKey(visit), top]);
    if (seen.has(key)) continue;
    seen.add(key);
    taken.unshift(head.taken);
    const withdrawn = withdraws.length;
    const before = releases().map(visitKey);
    const next = visited(visit, top);
    const released = releases().filter((entry) => !before.includes(visitKey(entry)));
    // Removing a carrier ends its Conditional subscriptions as completing it does.
    found = joined(found, { reads: union(lifetime(visit), endedBy(reading, program, withdraws.slice(0, withdraws.length - withdrawn))), writes: noNames });
    const arms: boolean = !armed && (found.writes.names.length > 0 || found.writes.all);
    frontier.push(...next, ...visiting(released, null), ...visiting(arms ? conditionalCatches(program) : [], null));
    armed ||= arms;
  }
  found = joined(found, { reads: wokenReads(program, found.writes), writes: noNames });
  return { footprint: found, ends, reached, locals, begun: begunIds, exposed: [], completed, withdraws, uses: [], wakes, taken, entries, raises, checked: false };
}
