/**
 * Listeners, transcribed from `Kernel/Feature/Listeners.lean`: what a CIB execution listener does at a stage `step.ts`
 * runs: its host runs it (`HostRequestTag.Listener`), and the answer's variables are written from the scope occurrence
 * its element runs in outward, in order, and its BPMN error is raised from the occurrence as its host. A program that
 * declares no listener asks nothing and changes nothing (`Listened.Silent`), which is what K5b states (listener design
 * D9).
 */
import { assertNever, programExecutionListeners, type ExecutionListener } from "../il/types.js";
import { Listened, type Ctx } from "../hooks.js";
import {
  activationRoleIsBody, type Binding, committed, failed, FailureTag, HostRequestTag, instanceOf, LeaveTag, type Leave, ListenerAnswerTag,
  ListenerEvent, ListenerHolderTag, listenerAnswer, listenerAnswers, listenerKey, type ListenerRequest, localScope, type Occurrence,
  type OccurrenceName, type Outcome, positionUnit, RaisedTag, type Result, type ScopeOccurrenceId,
  requested, roleMember, signal, SignalTag, type State, visible, WriteRule, WriteSourceTag, type Writer, keyOf,
} from "../state.js";

/**
 * Lean's `ListenersHooks`: what Listeners asks of the features it may not import, which `registry.ts` fills: Data's
 * outward write and the bindings a script sees, which a host-run listener sees alike.
 */
export interface ListenersHooks {
  readonly write: (ctx: Ctx, scope: ScopeOccurrenceId, writes: readonly Binding[], writer: Writer, state: State) => Outcome;
  readonly bindings: (variables: readonly Binding[]) => readonly Binding[];
}

/** A listener's answer: its writes and the BPMN error it raised after them, if any. */
type Heard = readonly [readonly Binding[], readonly [string, string | null] | null];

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
    case ListenerAnswerTag.Ran: return committed([given.writes, null] as const);
    case ListenerAnswerTag.Raised: return committed([given.writes, [given.code, given.message] as const] as const);
    case ListenerAnswerTag.Thrown: return failed(FailureTag.RolledBack, "listener-thrown");
    // dynamic-only(via failed): the code the host answered with
    case ListenerAnswerTag.Unsupported: return failed(FailureTag.Unsupported, given.code);
  }
  return assertNever(given);
}

/**
 * Lean's `runListeners`: the listeners of `occurrence` for `event`, from the `position`th on, each asked of the host in
 * turn and its writes made before the next is asked; none runs after one that raised, whose error it returns.
 */
export function runListeners(
  hooks: ListenersHooks, ctx: Ctx, occurrence: Occurrence, event: ListenerEvent, position: number,
  listeners: readonly ExecutionListener[], state: State,
): Result<readonly [State, readonly [string, string | null] | null]> {
  let current = state;
  for (let at = position; at < position + listeners.length; at += 1) {
    const scope = localScope(current, occurrence.id) ?? occurrence.scope;
    const name: OccurrenceName = {
      processInstanceId: instanceOf(current, occurrence.scope), element: occurrence.element, activation: occurrence.activation,
      ...roleMember(occurrence.role),
    };
    const seen = current;
    const request: ListenerRequest = {
      key: listenerKey((issue) => positionUnit(seen.issued, issue), { tag: ListenerHolderTag.Occurrence, name }, event, at),
      holder: occurrence.element, event, position: at, bindings: hooks.bindings(visible(current, ctx.program, scope)),
    };
    const heard = answer(ctx, request);
    if (!heard.ok) return heard;
    const [writes, raised] = heard.value;
    const written = hooks.write(ctx, scope, writes,
      { rule: WriteRule.Outward, source: { tag: WriteSourceTag.Occurrence, key: keyOf(current, occurrence) } }, current);
    if (!written.ok) return written;
    current = written.value;
    if (raised !== null) return committed([current, raised] as const);
  }
  return committed([current, null] as const);
}

/**
 * Lean's `listenersAt`: the listeners a stage runs: the start listeners at a begin (`leave` null), the end listeners at a
 * completion; none of an occurrence raised away, whose listeners the raise's search runs, and none of a Multi-Instance
 * body, whose listeners are its instances'.
 */
export function listenersAt(ctx: Ctx, occurrence: Occurrence, leave: Leave | null): readonly [ListenerEvent, readonly ExecutionListener[]] {
  const declared = (event: string): readonly ExecutionListener[] =>
    programExecutionListeners(ctx.program, occurrence.element).filter((listener) => listener.event === event);
  if (activationRoleIsBody(occurrence.role)) return [ListenerEvent.Start, []];
  if (leave === null) return [ListenerEvent.Start, declared("start")];
  switch (leave.tag) {
    case LeaveTag.Raised: return [ListenerEvent.End, []];
    case LeaveTag.Outgoing:
    case LeaveTag.Flows: return [ListenerEvent.End, declared("end")];
  }
  return assertNever(leave);
}

/** Lean's `listen`: `Hooks.listen`. */
export function listen(
  hooks: ListenersHooks, ctx: Ctx, occurrence: Occurrence, leave: Leave | null, state: State,
): Result<readonly [State, Listened]> {
  const [event, listeners] = listenersAt(ctx, occurrence, leave);
  if (listeners.length === 0) return committed([state, Listened.Silent] as const);
  const ran = runListeners(hooks, ctx, occurrence, event, 0, listeners, state);
  if (!ran.ok) return ran;
  const [after, raised] = ran.value;
  if (raised === null) return committed([after, Listened.Ran] as const);
  const [code, message] = raised;
  return committed([signal(after, {
    tag: SignalTag.Raise,
    event: { tag: RaisedTag.Error, code, message },
    origin: {
      element: occurrence.element, scope: occurrence.scope, activation: occurrence.activation, thrower: occurrence.id,
      host: occurrence.id, patch: [], decided: null,
    },
  }), Listened.Raised] as const);
}
