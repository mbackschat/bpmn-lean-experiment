/**
 * Listeners, transcribed from `Kernel/Feature/Listeners.lean`: what a CIB execution listener does at a stage `step.ts`
 * runs: its host runs it (`HostRequestTag.Listener`), and the answer's variable operations apply in order from the scope
 * occurrence its element runs in (`VariableOp`, Data's `applyOps`), and its BPMN error is raised from the occurrence as
 * its host. A program that
 * declares no listener asks nothing and changes nothing (`Listened.Silent`), today's admission fact (listener design
 * D9); K5b states its listener units generic over the listener list.
 */
import {
  assertNever, type CalledProcess, compareStrings, type ElementId, type ExecutionListener, type Flow, type FlowId, programExecutionListeners, programFlow, programItemScope, type Program,
  type Value,
} from "../il/types.js";
import { Listened, type Ctx, rewriteFrames } from "../hooks.js";
import {
  ActivationRole, activationRoleIsBody, activationRoleIsElement, type Binding, calledProcessAt, committed, declaring, continuationHome, failed, FailureTag, HostRequestTag, instanceOf, LeaveTag, type Leave, ListenerAnswerTag,
  type Issue, ListenerEvent, type ListenerHolder, ListenerHolderTag, listenerAnswer, listenerAnswers, listenerKey, type ListenerRequest, localScope, type Occurrence,
  type OccurrenceName, type Outcome, positionUnit, RaisedTag, type Result, type ScopeOccurrenceId,
  raiseCarrying, requested, roleMember, root, scopeSource, type State, visible, type WriteSource,
  WriteSourceTag, keyOf, markEndRaised, orderedEntries, orderedErase, orderedHas, orderedInsert, type RemovedFrame, scopeParent, stands,
  type OccurrenceId, type VariableOp,
  type FlowSource, SemanticCause, semanticFailure, type WriteEvent,
} from "../state.js";

/**
 * Lean's `ListenersHooks`: what Listeners asks of the features it may not import, which `registry.ts` fills: Data's
 * applier of an answer's variable operations (`applyOps`), each `set` and `remove` first offered to the removed frames a
 * cancelled occurrence's listeners read; Work's own target of a listener's site (`ownTarget`); the bindings a script
 * sees, which a host-run listener sees alike; and Work's called process of a Call.
 */
export interface ListenersHooks {
  readonly apply: (
    held: (chain: readonly RemovedFrame[], name: string, value: Value | null) => readonly RemovedFrame[] | null, ctx: Ctx,
    start: ScopeOccurrenceId, own: () => Result<ScopeOccurrenceId | null>, source: WriteSource,
    operations: readonly VariableOp[], chain: readonly RemovedFrame[], state: State,
  ) => Result<readonly [readonly RemovedFrame[], State]>;
  /** Where a listener's own operations act: at an element occurrence (`element`, `occurrence`), or a take's (`null`). */
  readonly ownTarget: (
    ctx: Ctx, at: readonly [ElementId, OccurrenceId] | null, scope: ScopeOccurrenceId, state: State,
  ) => Result<ScopeOccurrenceId | null>;
  readonly bindings: (variables: readonly Binding[]) => readonly Binding[];
  /** The process the Call `element` calls (Work's `calledProcess`). */
  readonly calledProcess: (ctx: Ctx, element: ElementId) => CalledProcess | null;
}

/** A listener's answer: its variable operations and the BPMN error it raised after them, if any. */
type Heard = readonly [readonly VariableOp[], readonly [string, string | null] | null];

/**
 * Lean's `answer`: the answer `ctx`'s input carries for `request`, or the request for it. A thrown answer rolls the
 * command back as `listener-thrown`, as a parameter's thrown script does (`script-thrown`), as CIB's exception rolls its
 * transaction back (a class-named catch is not imitated, CIB-EXT-0029); an answer's `unsupported` ends the input
 * `unsupported`. A run that needs an answer beyond `Bounds.listenerAnswers` ends `unsupported` instead of requesting it,
 * so the host's reruns stay bounded.
 */
export function answer(ctx: Ctx, request: ListenerRequest): Result<Heard> {
  const given = listenerAnswer(ctx.answers, request.key);
  if (given === null) {
    if (listenerAnswers(ctx.answers).length < ctx.program.options.bounds.listenerAnswers) {
      return requested({ tag: HostRequestTag.Listener, payload: request });
    }
    // dynamic-only(capacity): how many listeners a closure runs is the run's data; admission refuses every listener
    return failed(FailureTag.Unsupported, "listener-answer-bound");
  }
  switch (given.tag) {
    case ListenerAnswerTag.Ran: return committed([given.operations, null] as const);
    case ListenerAnswerTag.Raised: return committed([given.operations, [given.code, given.message] as const] as const);
    case ListenerAnswerTag.Thrown: return failed(FailureTag.RolledBack, "listener-thrown");
    // dynamic-only(via failed): the code the host answered with
    case ListenerAnswerTag.Unsupported: return failed(FailureTag.Unsupported, given.code);
  }
  return assertNever(given);
}

/**
 * Lean's `ListenerPlace`: where a site's listeners run, read off the state each is asked in: the holder their keys name,
 * the holder's text the host finds them under, the scope occurrence their outward operations start from, the scope
 * occurrence their own operations act on (`ListenersHooks.ownTarget`), computed when one asks, and the source they carry.
 */
interface ListenerPlace {
  readonly holder: ListenerHolder;
  readonly text: string;
  readonly scope: ScopeOccurrenceId;
  readonly own: () => Result<ScopeOccurrenceId | null>;
  readonly source: WriteSource;
}

/**
 * Lean's `cancelledOwn`: the own target of a cancelled site, refused, since CIB keeps such a write on the occurrence's own
 * execution or its enclosing one, which may be a frame the cancellation removed (retained `cancelled-end-subprocess`,
 * `cancelled-end-scope-task`, `cancelled-end-event-subprocess`).
 */
// dynamic-only(mechanism PLAN:G): whether an end listener's run is a cancellation's is the run's
const cancelledOwn = (): Result<ScopeOccurrenceId | null> => failed(FailureTag.Unsupported, "listener-local-cancelled");

/** Lean's `occurrencePlace`: an occurrence's listeners run in its own scope occurrence if it has one, else in its scope occurrence. */
function occurrencePlace(hooks: ListenersHooks, ctx: Ctx, occurrence: Occurrence, state: State): ListenerPlace {
  const name: OccurrenceName = {
    processInstanceId: instanceOf(state, occurrence.scope), element: occurrence.element, activation: occurrence.activation,
    ...roleMember(occurrence.role),
  };
  return {
    holder: { tag: ListenerHolderTag.Occurrence, name }, text: occurrence.element,
    scope: localScope(state, occurrence.id) ?? occurrence.scope,
    own: () => hooks.ownTarget(ctx, [occurrence.element, occurrence.id], occurrence.scope, state),
    source: { tag: WriteSourceTag.Occurrence, key: keyOf(state, occurrence) },
  };
}

/**
 * Lean's `takenPlace`: a flow's take listeners run in the scope occurrence its token stands in, under the name of the
 * occurrence `left` that left by it, an element occurrence or a Multi-Instance body.
 */
function takenPlace(
  hooks: ListenersHooks, ctx: Ctx, flow: Flow, scope: ScopeOccurrenceId, left: FlowSource, state: State,
): ListenerPlace {
  const source: OccurrenceName = {
    processInstanceId: instanceOf(state, scope), element: flow.source, activation: left.activation, ...roleMember(left.role),
  };
  return {
    holder: { tag: ListenerHolderTag.Taken, source, flow: flow.id }, text: flow.id, scope,
    own: () => hooks.ownTarget(ctx, null, scope, state), source: scopeSource(state, scope),
  };
}

/**
 * Lean's `itemRemoved`: whether one of the removed frames `chain` is an occurrence of the Scope that declares the item
 * `name`: what stands around it is then read from outside that Scope, and no variable there is the item.
 */
function itemRemoved(program: Program, chain: readonly RemovedFrame[], name: string): boolean {
  const element = programItemScope(program, name);
  return element !== null && chain.some((frame) => frame.entry.element === element);
}

/**
 * Lean's `itemEncloses`: whether an occurrence of the Scope that declares the item `name` encloses a listener that reads
 * through the removed frames `chain` and then from the standing `scope` outward, as `declaring` answers for a standing
 * reader. A called instance's root in `chain` is the top of that instance's variables: nothing of its caller encloses the
 * listener.
 */
function itemEncloses(
  program: Program, state: State, scope: ScopeOccurrenceId, chain: readonly RemovedFrame[], name: string,
): boolean {
  if (itemRemoved(program, chain, name)) return true;
  const element = programItemScope(program, name);
  return element !== null && chain.every((frame) => frame.entry.calledInstance === null) && declaring(state, scope, element) !== null;
}

/**
 * Lean's `removedHolds`: whether `frame`, one of the removed frames `chain` a listener reads through before the variables
 * seen from the standing `scope`, holds `name` for its write or read, as `shows` and Data's `itemOwner` read a standing one:
 * a Scope's item, set or unset, only in an occurrence of that Scope where one encloses the listener; any other name where
 * it is bound.
 */
function removedHolds(
  program: Program, state: State, scope: ScopeOccurrenceId, chain: readonly RemovedFrame[], frame: RemovedFrame, name: string,
): boolean {
  if (itemEncloses(program, state, scope, chain, name)) return frame.entry.element === programItemScope(program, name);
  // A called instance's root is the top of that instance's variables: no write from inside it reaches its caller.
  return frame.entry.calledInstance !== null || orderedHas(frame.variables, name, compareStrings);
}

/**
 * Lean's `removedWrite`: `chain` with `name` set to `value`, or removed for `null`, in the first frame that `holds` it,
 * `null` when none does.
 */
function removedWrite(
  holds: (frame: RemovedFrame) => boolean, chain: readonly RemovedFrame[], name: string, value: Value | null,
): RemovedFrame[] | null {
  const at = chain.findIndex(holds);
  if (at < 0) return null;
  const frame = chain[at]!;
  const variables = value === null
    ? orderedErase(frame.variables, name, compareStrings)
    : orderedInsert(frame.variables, name, value, compareStrings);
  return chain.map((each, index) => index === at ? { ...frame, variables } : each);
}

/**
 * Lean's `runAt`: the listeners at `place` for `event`, from the `position`th on, each asked of the host in turn and its
 * operations applied before the next is asked; none runs after one that raised, whose error it returns. A cancelled
 * occurrence's listeners also read through the removed frames `frames` (`removedChain`) before what `place`'s scope
 * occurrence sees, and a `set` or `remove` of a name a frame holds acts in it, read by later listeners and then
 * dropped; every other one acts outward from `place`'s scope occurrence. It returns the frames as the last listener
 * asked left them. Every other stage passes no frame.
 */
function runAt(
  hooks: ListenersHooks, ctx: Ctx, place: (state: State) => ListenerPlace, event: ListenerEvent, frames: readonly RemovedFrame[],
  position: number, listeners: readonly ExecutionListener[], state: State,
): Result<readonly [State, readonly [string, string | null] | null, readonly RemovedFrame[]]> {
  let current = state;
  let chain = frames;
  for (let at = position; at < position + listeners.length; at += 1) {
    const here = place(current);
    const seen = current;
    const holds = (carried: readonly RemovedFrame[], name: string) => (frame: RemovedFrame): boolean =>
      removedHolds(ctx.program, seen, here.scope, carried, frame, name);
    const read = chain;
    const shown = read.flatMap((frame) => orderedEntries(frame.variables).filter(([name]) => holds(read, name)(frame)));
    // A chain that reaches a called instance's root reads nothing of the caller that `place` stands in.
    const outward = read.some((frame) => frame.entry.calledInstance !== null) ? []
      : visible(current, ctx.program, here.scope).filter(([name]) => !itemRemoved(ctx.program, read, name));
    const request: ListenerRequest = {
      key: listenerKey((issue) => positionUnit(seen.issued, issue), here.holder, event, at),
      holder: here.text, event, position: at,
      bindings: hooks.bindings([...shown, ...outward]),
    };
    const heard = answer(ctx, request);
    if (!heard.ok) return heard;
    const [operations, raised] = heard.value;
    const written = hooks.apply(
      (carried, name, value) => removedWrite(holds(carried, name), carried, name, value), ctx, here.scope, here.own, here.source,
      operations, chain, current,
    );
    if (!written.ok) return written;
    [chain, current] = written.value;
    if (raised !== null) return committed([current, raised, chain] as const);
  }
  return committed([current, null, chain] as const);
}

/** Lean's `runListeners`: the listeners of `occurrence` for `event` (`runAt` at `occurrencePlace`). */
export function runListeners(
  hooks: ListenersHooks, ctx: Ctx, occurrence: Occurrence, event: ListenerEvent, position: number,
  listeners: readonly ExecutionListener[], state: State,
): Result<readonly [State, readonly [string, string | null] | null, readonly RemovedFrame[]]> {
  return runAt(hooks, ctx, (current) => occurrencePlace(hooks, ctx, occurrence, current), event, [], position, listeners, state);
}

/**
 * Lean's `listenersAt`: the listeners a stage runs: the start listeners at a begin (`leave` null), the end listeners at a
 * completion; none of an occurrence raised away, whose listeners the raise's search runs, and none of any occurrence but
 * an element's own: a Multi-Instance body's listeners are its instances', and a job's anchor is no activity instance.
 */
export function listenersAt(ctx: Ctx, occurrence: Occurrence, leave: Leave | null): readonly [ListenerEvent, readonly ExecutionListener[]] {
  const declared = (event: string): readonly ExecutionListener[] =>
    programExecutionListeners(ctx.program, occurrence.element).filter((listener) => listener.event === event);
  if (!activationRoleIsElement(occurrence.role)) return [ListenerEvent.Start, []];
  if (leave === null) return [ListenerEvent.Start, declared("start")];
  switch (leave.tag) {
    case LeaveTag.Raised: return [ListenerEvent.End, []];
    case LeaveTag.Outgoing:
    case LeaveTag.Flows: return [ListenerEvent.End, declared("end")];
  }
  return assertNever(leave);
}

/**
 * Lean's `listen`: `Hooks.listen`, whose raise carries `carried` before the micro-step's unoffered writes. A compensation
 * handler's end listener that raises rolls the input back
 * (`listener-compensation-raised`): CIB ends a handler its compensation throw ran by `endCompensation`, whose
 * `FIRE_ACTIVITY_END` handles no listener failure as a BPMN error.
 */
export function listen(
  hooks: ListenersHooks, ctx: Ctx, occurrence: Occurrence, leave: Leave | null, carried: readonly WriteEvent[], state: State,
): Result<readonly [State, Listened]> {
  const [event, listeners] = listenersAt(ctx, occurrence, leave);
  if (listeners.length === 0) return committed([state, Listened.Silent] as const);
  const ran = runListeners(hooks, ctx, occurrence, event, 0, listeners, state);
  if (!ran.ok) return ran;
  const [after, raised] = ran.value;
  if (raised === null) return committed([after, Listened.Ran] as const);
  const [code, message] = raised;
  const ended = event === ListenerEvent.End || event === ListenerEvent.CancelledEnd;
  if (ended && continuationHome(occurrence.continuation) !== null) return failed(FailureTag.RolledBack, "listener-compensation-raised");
  return committed([raiseCarrying(ended ? markEndRaised(after, occurrence.id) : after, { tag: RaisedTag.Error, code, message }, {
    element: occurrence.element, scope: occurrence.scope, activation: occurrence.activation, thrower: occurrence.id,
    host: occurrence.id, patch: [], decided: null, offers: carried,
  }), Listened.Raised] as const);
}

/**
 * Lean's `take`: `Hooks.take`, the take listeners of `flow`, whose token stands in the scope occurrence `scope`, left by
 * the occurrence `source`, a Multi-Instance body included. They run and write in `scope`, and an error one raises is
 * searched from `scope` with no host and no thrower, named after `source` under its own counter; behind an `asyncAfter`
 * job, `source` is the one the job's anchor kept (`released`, R-18's A1). Every token names its source, so a token
 * without one is an invariant failure.
 */
export function take(
  hooks: ListenersHooks, ctx: Ctx, flow: FlowId, scope: ScopeOccurrenceId, source: FlowSource | null, state: State,
): Result<readonly [State, Listened]> {
  const taken = programFlow(ctx.program, flow);
  if (taken === null || taken.listeners.length === 0) return committed([state, Listened.Silent] as const);
  if (source === null) return semanticFailure(SemanticCause.Invariant, "listener-take-without-source");
  const ran = runAt(
    hooks, ctx, (current) => takenPlace(hooks, ctx, taken, scope, source, current), ListenerEvent.Take, [], 0, taken.listeners, state,
  );
  if (!ran.ok) return ran;
  const [after, raised] = ran.value;
  if (raised === null) return committed([after, Listened.Ran] as const);
  const [code, message] = raised;
  return committed([raiseCarrying(after, { tag: RaisedTag.Error, code, message }, {
    element: taken.source, scope, activation: source.activation, thrower: null, host: null, patch: [], decided: null, role: source.role,
  }), Listened.Raised] as const);
}

/** The declared event a process listener of `event` carries, as Lean's `processListen` names it. */
function listenerEventName(event: ListenerEvent): string {
  switch (event) {
    case ListenerEvent.Start: return "start";
    case ListenerEvent.End: case ListenerEvent.CancelledEnd: return "end";
    case ListenerEvent.Take: return "take";
  }
  return assertNever(event);
}

/**
 * Lean's `listenProcess`: the listeners `listeners` of the process whose instance has the root `at` and whose key is `text`,
 * for `event`, at that root, written from it, whose own variables are the root's but for a cancellation's
 * (`cancelledOwn`); a raise rolls the input back (`listener-process-raised`).
 */
function listenProcess(
  hooks: ListenersHooks, ctx: Ctx, text: string, listeners: readonly ExecutionListener[], event: ListenerEvent, at: ScopeOccurrenceId,
  state: State,
): Outcome {
  const name = listenerEventName(event);
  const place = (current: State): ListenerPlace => ({
    holder: { tag: ListenerHolderTag.Process, name: instanceOf(current, at) }, text, scope: at,
    own: event === ListenerEvent.CancelledEnd ? cancelledOwn : () => committed(at), source: scopeSource(current, at),
  });
  const ran = runAt(hooks, ctx, place, event, [], 0, listeners.filter((listener) => listener.event === name), state);
  if (!ran.ok) return ran;
  const [after, raised] = ran.value;
  return raised === null ? committed(after) : failed(FailureTag.RolledBack, "listener-process-raised");
}

/**
 * Lean's `processListen`: `Hooks.processListen`, the listeners for `event` of the process whose instance has the root `at`,
 * at that root (`listenProcess`): the root process's at the root, a called root's bound process's (`calledProcessAt`) at a
 * called root, and none elsewhere.
 */
export function processListen(hooks: ListenersHooks, ctx: Ctx, event: ListenerEvent, at: ScopeOccurrenceId, state: State): Outcome {
  if (at === root) return listenProcess(hooks, ctx, ctx.program.identity.processId, ctx.program.listeners, event, root, state);
  const process = calledProcessAt(state, ctx.program, at);
  return process === null ? committed(state) : listenProcess(hooks, ctx, process.definition.key, process.listeners, event, at, state);
}

/**
 * Lean's `calledListen`: `WorkHooks.calledListen`, the listeners for `event` of the process a Call called, at the called
 * root `at`, under that process's key, as CIB runs a called instance's start and end listeners as any process instance's
 * (`PvmAtomicOperationProcessStart.java:41-47`, `PvmAtomicOperationProcessEnd.java:37-61`, R-18).
 */
export function calledListen(
  hooks: ListenersHooks, ctx: Ctx, process: CalledProcess, event: ListenerEvent, at: ScopeOccurrenceId, state: State,
): Outcome {
  return listenProcess(hooks, ctx, process.definition.key, process.listeners, event, at, state);
}

/**
 * Lean's `removedChain`: the frames a cancelled occurrence's listeners read from `scope` outward, innermost first, each
 * scope occurrence on the way the running micro-step removed (`Draft.frames`), up to the first that stands, returned with
 * them. A removed scope occurrence the draft holds no frame of shows nothing; the root always stands.
 */
function removedChain(state: State, scope: ScopeOccurrenceId): readonly [RemovedFrame[], ScopeOccurrenceId] {
  const chain: RemovedFrame[] = [];
  let current = scope;
  for (let parent = scopeParent(current); parent !== null && !stands(state, current); parent = scopeParent(current)) {
    const at = current;
    const frame = (state.draft.frames ?? []).find((removed) => removed.entry.id === at);
    if (frame !== undefined) chain.push(frame);
    current = parent;
  }
  return [chain, current];
}

/** Lean's `sealedChain`: `chain` up to the first called instance's root it reaches. */
function sealedChain(chain: readonly RemovedFrame[]): readonly RemovedFrame[] {
  const at = chain.findIndex((frame) => frame.entry.calledInstance !== null);
  return at < 0 ? chain : chain.slice(0, at + 1);
}

/**
 * Lean's `calledEnds`: the end listeners of the process the Call `occurrence` called, flagged cancelled, read and written
 * through the called root's frame this micro-step removed; none when it removed no such frame.
 */
function calledEnds(hooks: ListenersHooks, ctx: Ctx, occurrence: Occurrence, standing: ScopeOccurrenceId, state: State): Outcome {
  const frame = (state.draft.frames ?? []).find((candidate) => candidate.entry.occurrence === occurrence.id && candidate.entry.calledInstance !== null);
  const name = frame?.entry.calledInstance ?? null;
  const process = hooks.calledProcess(ctx, occurrence.element);
  if (frame === undefined || name === null || process === null) return committed(state);
  const listeners = process.listeners.filter((listener) => listener.event === "end");
  const ran = runAt(hooks, ctx, (current) => ({
    holder: { tag: ListenerHolderTag.Process, name }, text: process.definition.key, scope: standing, own: cancelledOwn,
    source: { tag: WriteSourceTag.Occurrence, key: keyOf(current, occurrence) },
  }), ListenerEvent.CancelledEnd, [frame], 0, listeners, state);
  if (!ran.ok) return ran;
  const [after, raised, written] = ran.value;
  return raised === null ? committed(rewriteFrames(after, written)) : failed(FailureTag.RolledBack, "listener-cancel-raised");
}

/**
 * Lean's `cancelledEnds`: `Hooks.cancelled`, the end listeners of `occurrence`, cancelled in the running micro-step, flagged
 * cancelled, read and written through the frames its removal took (`runAt` with them), whose writes into those frames
 * stay in the draft (`rewriteFrames`) for the cancellations after it; a raise rolls the input back. A Multi-Instance body
 * runs none. A Call's called process's end listeners run first (`calledEnds`), and an occurrence inside a called instance
 * reads through its removed chain only up to the called root (`sealedChain`) and takes that instance's name.
 */
export function cancelledEnds(hooks: ListenersHooks, ctx: Ctx, occurrence: Occurrence, entered: State): Outcome {
  const own = (entered.draft.frames ?? []).find((frame) => frame.entry.occurrence === occurrence.id && frame.entry.calledInstance === null);
  const [whole, standing] = removedChain(entered, own?.entry.id ?? occurrence.scope);
  const chain = sealedChain(whole);
  const sealed = chain.at(-1)?.entry.calledInstance ?? null;
  const afterCalled = calledEnds(hooks, ctx, occurrence, standing, entered);
  if (!afterCalled.ok) return afterCalled;
  const state = afterCalled.value;
  const place = (current: State): ListenerPlace => ({
    holder: { tag: ListenerHolderTag.Occurrence, name: {
      processInstanceId: sealed ?? instanceOf(current, standing), element: occurrence.element, activation: occurrence.activation, ...roleMember(occurrence.role),
    } },
    text: occurrence.element, scope: standing, own: cancelledOwn,
    source: { tag: WriteSourceTag.Occurrence, key: keyOf(current, occurrence) },
  });
  if (activationRoleIsBody(occurrence.role)) return committed(state);
  const listeners = programExecutionListeners(ctx.program, occurrence.element).filter((listener) => listener.event === "end");
  if (listeners.length === 0) return committed(state);
  const ran = runAt(hooks, ctx, place, ListenerEvent.CancelledEnd, chain, 0, listeners, state);
  if (!ran.ok) return ran;
  const [after, raised, written] = ran.value;
  return raised === null ? committed(rewriteFrames(after, written)) : failed(FailureTag.RolledBack, "listener-cancel-raised");
}
