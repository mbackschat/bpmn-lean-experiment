/**
 * Propagation: the catchers a level of the search offers, transcribed from `Kernel/Feature/Propagation/Candidates.lean`.
 *
 * What `feature/propagation.ts`'s search for a catcher offers at each of its levels, and the refusals that rest on where
 * a raise runs: the catcher with the lowest precedence among a level's candidates (`best`); the boundaries on an
 * element; the Event Sub-Processes of a scope occurrence, which a raise passes when it originates inside them
 * (`handlerCandidates`) and which a search reaching the scope occurrence holding a compensated subject's record offers
 * whole (`jumpCandidates`); and what a compensation handler's context offers of its completed subject
 * (`contextCatcher`). Everything here reads the program and the state and changes nothing; where the search decides and
 * what a catch does is the search's.
 */
import {
  assertNever,
  elementEnvelope,
  elementScope,
  programChildren,
  programElement,
  type Boundary,
  type Element,
  type ElementId,
  type Subscription,
  type Trigger,
} from "../../il/types.js";
import {
  scopeOccurrenceParent,
  FailureTag,
  RaisedTag,
  calledRoot,
  childrenOf,
  failed,
  raisedIsCancel,
  type Binding,
  type Compensable,
  type Origin,
  type Raised,
  type Result,
  type ScopeOccurrence,
  type ScopeOccurrenceId,
  type State,
  scopeOf,
  stands,
  orderedAny, orderedSize,
} from "../../state.js";
import { scopeRole, ScopeRole, type Ctx } from "../../hooks.js";

/** The catcher with the lowest precedence among `candidates`, the first in document order on a tie, with what it writes. */
export function best<T>(ctx: Ctx, raised: Raised, trigger: (candidate: T) => Trigger, candidates: readonly T[]): readonly [T, readonly Binding[]] | null {
  let chosen: readonly [number, readonly Binding[], T] | null = null;
  for (const candidate of candidates) {
    const caught = ctx.catches(raised, trigger(candidate));
    if (caught === null) continue;
    if (chosen === null || caught.rank < chosen[0]) chosen = [caught.rank, caught.writes, candidate];
  }
  return chosen === null ? null : [chosen[2], chosen[1]];
}

/**
 * Lean's `Propagation.decidedOnly`: the candidates a raise may take where `decidedAt` holds of the scope occurrence its
 * catch was decided in: every one, or for an Error exit's re-raise only the element its throw decided, and only where
 * `decidedAt` accepts the scope occurrence it decided it in (`Origin.decided`). A level passes its own scope
 * occurrence; the host's boundaries, the scope occurrence the host owns.
 */
export function decidedOnly<T>(origin: Origin, decidedAt: (scope: ScopeOccurrenceId) => boolean,
  element: (candidate: T) => ElementId, candidates: readonly T[]): readonly T[] {
  const decided = origin.decided;
  if (decided === null) return candidates;
  if (!decidedAt(decided.scope)) return [];
  return candidates.filter((candidate) => element(candidate) === decided.element);
}

export function boundariesOf(ctx: Ctx, element: ElementId): readonly Boundary[] {
  const found = programElement(ctx.program, element);
  return (found === null ? null : elementEnvelope(found))?.boundaries ?? [];
}

type Handler = readonly [ElementId, Subscription, boolean];

/** The Event Sub-Processes among `children`, each with its start and whether it interrupts. */
function startsOf(ctx: Ctx, children: readonly Element[]): readonly Handler[] {
  return children.flatMap((child) => {
    const scope = elementScope(child);
    const start = scope === null ? null : ctx.eventStart(scope[1]);
    return scope === null || start === null ? [] : [[scope[0].id, start[0], start[1]] as const];
  });
}

/**
 * The Event Sub-Processes declared directly in `occurrence`, the process included, each with its start and whether it
 * interrupts; a called root's are its called process's (`childrenOf`).
 */
function eventSubProcesses(ctx: Ctx, state: State, occurrence: ScopeOccurrence): readonly Handler[] {
  return startsOf(ctx, childrenOf(state, ctx.program, occurrence.id));
}

/** Whether `inner` is `outer` or declared inside it at any depth of the model; the fuel bounds the walk by the number of elements. */
function within(ctx: Ctx, outer: ElementId, inner: ElementId): boolean {
  let current: ElementId | null = inner;
  for (let fuel = ctx.program.elements.length + 1; fuel > 0 && current !== null; fuel -= 1) {
    if (current === outer) return true;
    current = programElement(ctx.program, current)?.header.parent ?? null;
  }
  return false;
}

/** The scope occurrence held directly in `visited` that the chain from `start` outward passes through, if any. */
function heldOnChain(state: State, visited: ScopeOccurrenceId, start: ScopeOccurrenceId): ScopeOccurrence | null {
  let current: ScopeOccurrenceId | null = start;
  for (let fuel = orderedSize(state.scopes) + 1; fuel > 0 && current !== null; fuel -= 1) {
    const at: ScopeOccurrenceId = current;
    const occurrence = scopeOf(state, at) ?? undefined;
    if (occurrence === undefined) return null;
    if (scopeOccurrenceParent(occurrence) === visited) return occurrence;
    current = scopeOccurrenceParent(occurrence);
  }
  return null;
}

/**
 * Whether `occurrence` only wraps `held`, the scope occurrence directly inside it on the raise's chain, of its own
 * element: a Multi-Instance body's scope occurrence around an instance's, an instance's around the Sub-Process
 * instance's, or a compensation handler's context around the handler Sub-Process's. Its element's Event Sub-Processes
 * belong to the innermost one, the Sub-Process instance, whose `enter` armed them and where the search offered them, or
 * passed the one the raise runs in, already: BPMN 2.0.2 §10.3.5 gives each Sub-Process instance its Event
 * Sub-Processes, and CIB's finders visit each flow scope once, the Multi-Instance body `#multiInstanceBody` declaring
 * none (#158). A called root wraps nothing: its Event Sub-Processes are its called process's, and a recursive Call's
 * root holds a root of the same Call.
 */
function wrapsOwnScope(state: State, occurrence: ScopeOccurrence, held: ScopeOccurrence | null): boolean {
  return held !== null && held.element === occurrence.element && !calledRoot(state, occurrence.id);
}

/**
 * The Event Sub-Processes of `occurrence` that may catch a raise from `origin` (PC-ERROR-02), under every profile. One
 * the raise originates inside, however deep, is no candidate, so a rethrow passes the handler that runs it, or that an
 * interrupting handler's completion is disposing of, to the host's boundaries and outward (BPMN 2.0.2 §13.5.4: "control
 * passes to the boundary Event"; §10.5.6; CIB-INT-0022): an Event Sub-Process is one scope, with no depth inside it.
 * While an interrupting one runs, `occurrence` offers none at all: its parent is Failing or Terminating, and "new Event
 * Handlers MUST NOT be started" (§13.5.4), so a sibling that would catch is passed too (CIB-DEV-0003). The raise then
 * goes on to the host's boundaries, which the project reads as no new Event Handler of the interrupted parent but the
 * propagation of §10.5.1, the raising handler having ended. CIB catches with the running handler again from deeper
 * inside it (CIB-DEV-0015) and starts the sibling; no profile selects either. A scope occurrence that only wraps one of
 * its own element offers none (`wrapsOwnScope`). Where nothing inside `occurrence` is held on the raise's chain, the
 * raise's origin element counts as held there: a raise from an occurrence standing directly in `occurrence` comes from
 * inside that element, so an Event Sub-Process re-raising the Error its emptied interior threw (R-22, `exitOrigin`)
 * passes itself as the throw from inside it did. No other origin names an Event Sub-Process, so no other raise's
 * candidates change.
 */
function handlerCandidates(ctx: Ctx, origin: Origin, state: State, occurrence: ScopeOccurrence): readonly Handler[] {
  const held = heldOnChain(state, occurrence.id, origin.scope);
  if (wrapsOwnScope(state, occurrence, held)) return [];
  const handlers = eventSubProcesses(ctx, state, occurrence);
  const runningElement = held === null ? origin.element : held.element;
  const running = runningElement === null ? undefined : handlers.find(([element]) => element === runningElement);
  if (running === undefined) return handlers;
  const [element, , interrupting] = running;
  return interrupting ? [] : handlers.filter(([candidate]) => candidate !== element);
}

/**
 * What a compensation handler's context offers a raise under `propagatesFromHandler` (#159), as the Event Sub-Processes
 * and the boundaries of `record`'s completed subject, whose place the context stands for: the subject's catchers only
 * when the subject encloses `raising`, the handler the raise runs in, in the model, as CIB's search walks the handler's
 * model flow scopes (`tree/ActivityExecutionHierarchyWalker.java:44-73`); its Event Sub-Processes but one holding that
 * handler, unless the record is a Multi-Instance body's, and its boundaries, unless it is a Multi-Instance instance's,
 * whose boundaries belong to the body (`BpmnParse.java:3290-3295`). An instance's record is retained in a scope
 * occurrence of its own subject, the body's or its group's context.
 */
function contextCandidates(ctx: Ctx, state: State, record: Compensable, raising: ElementId | null):
  readonly [readonly Handler[], readonly Boundary[]] {
  const encloses = raising !== null && within(ctx, record.subject, raising);
  const subject = programElement(ctx.program, record.subject);
  const looping = ((subject === null ? null : elementEnvelope(subject))?.multiInstance ?? null) !== null;
  const perInstance = scopeOf(state, record.scope)?.element === record.subject;
  const handlers = encloses && (!looping || perInstance)
    ? startsOf(ctx, programChildren(ctx.program, record.subject))
      .filter(([element]) => !(raising !== null && within(ctx, element, raising)))
    : [];
  return [handlers, encloses && (!looping || !perInstance) ? boundariesOf(ctx, record.subject) : []];
}

/**
 * The catcher a compensation handler's context offers (`contextCandidates`) that fires. BPMN 2.0.2 defines no catch by
 * a Compensating Activity's own handlers (§13.3.2 allows new non-interrupting handlers only while it is Active), so
 * these are refused, dynamic-only, as they rest on what a running handler raises: an Event Sub-Process that catches,
 * which would start into a completed subject, and a boundary that interrupts, or catches a Cancel, which interrupts
 * whatever the boundary declares (`leaveOccurrence`), both of which CIB fails or strands (CIB-LIM-0095); and a boundary
 * whose flows would leave into a scope occurrence that does not declare the subject, or into a compensation context, a
 * group's, which its run leaves with whatever stands in it once its children are done (`compensation.ts` `advance`),
 * where CIB rolls the raise back (CIB-LIM-0095). What is left is a non-interrupting boundary, which the search fires
 * (`contextFires`), with its catch variables, which CIB sets on the boundary's flow scope, the scope occurrence holding
 * the record (CIB-EXT-0028, `EscalationHandler.java:80-97`): the placement check comes first, so no write lands in a
 * context.
 */
export function contextCatcher(ctx: Ctx, raised: Raised, state: State, record: Compensable, raising: ElementId | null):
  Result<readonly [Boundary, readonly Binding[]] | null> {
  const [handlers, attached] = contextCandidates(ctx, state, record, raising);
  if (best(ctx, raised, ([, subscription]) => subscription.trigger, handlers) !== null) {
    return failed(FailureTag.Unsupported, "compensation-context-event-subprocess"); // dynamic-only(interpretation CIB-LIM-0095): what a running handler raises
  }
  const caught = best(ctx, raised, (boundary) => boundary.subscription.trigger, attached);
  if (caught === null) return { ok: true, value: null };
  const [boundary, writes] = caught;
  if (boundary.interrupting || raisedIsCancel(raised)) {
    return failed(FailureTag.Unsupported, "compensation-context-interrupting-boundary"); // dynamic-only(interpretation CIB-LIM-0095): what a running handler raises
  }
  if (!(stands(state, record.scope) && scopeRole(state, record.scope) !== ScopeRole.CompensationHandler &&
    childrenOf(state, ctx.program, record.scope).some((child) => child.header.id === record.subject))) {
    return failed(FailureTag.Unsupported, "compensation-context-boundary-unplaced"); // dynamic-only(interpretation CIB-LIM-0095): where the record was retained
  }
  return { ok: true, value: [boundary, writes] };
}

/**
 * The Event Sub-Processes of `occurrence`, the scope occurrence holding a compensated subject's record, that a search
 * reaching it from the handler's context offers: all of them, since the chain it came along is not the handler's, and
 * CIB passes only the thrower's own model flow scope (`EscalationEventDefinitionFinder.java:58-61`); none while an
 * interrupting one of them runs there, as `handlerCandidates` offers none beside a running interrupting handler: the
 * parent is Terminating and starts no new Event Handler (BPMN 2.0.2 §13.5.4), where CIB starts one (CIB-DEV-0003,
 * retained `escalation-interrupted-scope-handler-raises`).
 */
function jumpCandidates(ctx: Ctx, state: State, occurrence: ScopeOccurrence): readonly Handler[] {
  const handlers = eventSubProcesses(ctx, state, occurrence);
  // Linear in the scope occurrences, once per interrupting handler: priced debt in docs/PLAN.md#k0-landing-ledger.
  const interrupted = handlers.some(([element, , interrupting]) =>
    interrupting && orderedAny(state.scopes, (_, entry) => scopeOccurrenceParent(entry) === occurrence.id && entry.element === element));
  return interrupted ? [] : handlers;
}

/**
 * The Event Sub-Processes an ordinary scope occurrence offers: `jumpCandidates` when the search reached it from a
 * compensation handler's context (`jumped`), else `handlerCandidates`.
 */
export function levelCandidates(ctx: Ctx, origin: Origin, state: State, occurrence: ScopeOccurrence, jumped: boolean): readonly Handler[] {
  return jumped ? jumpCandidates(ctx, state, occurrence) : handlerCandidates(ctx, origin, state, occurrence);
}
