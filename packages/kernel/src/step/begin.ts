/**
 * The begin pipeline, transcribed from `Kernel/Step/Begin.lean`: what a begin makes of its occurrence, in R-69's stage
 * order, one unit for every element kind (`runStages`). The counter it numbers on (`roleOf`), then its element's entry
 * (`entryOf`), which evaluates the inputs, enters the scope occurrence the element has, writes an Event Sub-Process start's
 * values (`writeStart`) and opens a catch Event's own item, or holds the occurrence; then what the entry leaves
 * (`Proceeds`, `afterEntry`): the offer of the writes made so far to the items already open (`offerEntry`), the opening of
 * everything else the begin opens, subscriptions first and an Activity's own Timers after its boundaries
 * (`Hooks.openBegun`, `Hooks.openTimers`), the start listeners (R-18, `Hooks.listen`), the first evaluation of the
 * Conditionals it opened (`Hooks.evaluateBegun`), and the behaviour, which runs only while no firing of either offer
 * interrupts the occurrence. CIB runs the start listeners once the scope's subscriptions and Timers stand and before it
 * dispatches the delayed events (`PvmAtomicOperationActivityExecute.java:42-61`). Every begin, queued, deferred or a
 * held occurrence's release (`step/release.ts#rearrive`), runs through here, and so does a staged instance's release
 * (R-01), whose staging opened nothing. The one module besides `step.ts` that calls pipeline hooks
 * (`Hooks.writeOutputs`, `Hooks.written`, guard 17).
 */
import {
  ElementTag, EventRoleTag, assertNever, elementEnvelope, elementHeader, programElement, programSourceType,
  programStandingScopeStart, programStandingStart, triggerTimer,
  type ActivityPayload, type Element, type Envelope, type EventPayload, type GatewayPayload, type Header, type MultiInstance, type Program,
  type FlowId, type ScopePayload, type StartPayload,
} from "../il/types.js";
import {
  ActivationRole, ListenerEvent, SemanticCause, WriteRule, activationRoleIsBody, beginOccurrence, committed, continuationBody, failedWith,
  localScope, occurrenceSource, root, scopeOf, semanticFailure, type BeginRequest, type Binding, type Occurrence, type OccurrenceId,
  scopeSource, type Issue, type Leave, type Outcome, type Result, type ScopeOccurrenceId, type StartTrigger, type State,
  type FlowSource, type WriteEvent,
} from "../state.js";
import { Listened, holdWrites, type Ctx, type Hooks, type ScopeEntry } from "../hooks.js";
import { deferred } from "./jobs.js";
import { requireScope } from "./stale.js";

/** The loop characteristics of a body occurrence, read from any element's envelope. */
export function bodyLoop(element: Element, occurrence: Occurrence): readonly [Envelope, MultiInstance] | null {
  if (!activationRoleIsBody(occurrence.role)) return null;
  const envelope = elementEnvelope(element);
  return envelope === null || envelope.multiInstance === null ? null : [envelope, envelope.multiInstance];
}

/**
 * An Event Sub-Process start's values (`BeginRequest.writes`), written outward from the scope occurrence its begun
 * occurrence `occurrence` entered, never from the parent, so a name the Event Sub-Process declares an item for lands in
 * that item (BPMN 2.0.2 §10.4.2), any other at its nearest owner, as CIB's `setVariables` on the parent's execution does
 * (CIB-EXT-0025). They are written in the begin's own micro-step, after an interrupting start's clearing and the entry,
 * before the subscriptions the entry created are opened (R-69, D5: CIB sets the payload before it creates the scope,
 * `PvmExecutionImpl.java:856-874`). The entered scope occurrence exists because admission refuses a looping Event
 * Sub-Process (`scope.multiInstance`) under every profile (CIB-LIM-0174); `start-writes-without-scope` is therefore
 * unreachable.
 */
export function writeStart(hooks: Hooks, ctx: Ctx, occurrence: OccurrenceId, writes: readonly Binding[], state: State): Outcome {
  if (writes.length === 0) return committed(state);
  const scope = localScope(state, occurrence);
  return scope === null ? semanticFailure(SemanticCause.Invariant, "start-writes-without-scope")
    : hooks.writeOutputs(ctx, scope, writes, { rule: WriteRule.Outward, source: occurrenceSource(state, occurrence) }, state);
}

/**
 * Lean's `offerBegun`: offer the micro-step's writes no stage offered yet to the open Conditional items (`Hooks.written`),
 * and mark them offered (`Draft.offered`), so `step.ts#conclude` does not offer them again: an effect result's writes
 * (`step/inputs.ts`). A begin's stage 4a, which also answers an interruption of the occurrence, is `offerEntry`. The
 * releases those writes make stay `conclude`'s (`queueReleases`), which reads every write.
 */
export function offerBegun(hooks: Hooks, ctx: Ctx, state: State): Outcome {
  const offered = hooks.written(ctx, state.writes.slice(state.draft.offered), state);
  if (!offered.ok) return offered;
  return committed({ ...offered.value, draft: { ...offered.value.draft, offered: state.writes.length } });
}

/**
 * A completion's end listeners (`Hooks.listen`): the state, and whether the completion goes on. A listener's raise ends
 * it, its search taking the occurrence. Where any ran, their writes are offered at CIB's dispatch point between the end
 * listeners and the outputs (R-69's D1), through `Hooks.evaluateBegun` with nothing of its own to open or evaluate. The
 * completing occurrence's own items, its Event Sub-Process starts among them, are closed already (`closeOwnItems`), as
 * CIB offers nothing to the scope it set ENDING (`PvmAtomicOperationActivityLeave.java:42`,
 * `ExecutionEntity.java:1741-1756`, D8). A firing of that offer that interrupts the occurrence ends the completion too,
 * before its outputs (`end-listener-true-outputs`).
 */
export function listenEnd(hooks: Hooks, ctx: Ctx, occurrence: Occurrence, leave: Leave, state: State): Result<readonly [State, boolean]> {
  const listening = hooks.listen(ctx, occurrence, leave, state);
  if (!listening.ok) return listening;
  const [heard, listened] = listening.value;
  if (listened === Listened.Raised) return committed([heard, false] as const);
  if (listened === Listened.Silent) return committed([heard, true] as const);
  const evaluated = hooks.evaluateBegun(ctx, occurrence, false, null, heard.writes.slice(heard.draft.offered), heard);
  if (!evaluated.ok) return evaluated;
  const [after, interrupted] = evaluated.value;
  return committed([markOffered(Listened.Ran, heard, after), !interrupted] as const);
}

/**
 * Lean's `offerCaught`: a caught boundary's start offers the writes the raise it caught left unoffered
 * (`Hooks.evaluateBegun`, nothing of its own to open), with whether a firing interrupts it; nothing where it carries none.
 */
export function offerCaught(
  hooks: Hooks, ctx: Ctx, occurrence: Occurrence, offers: readonly WriteEvent[], state: State,
): Result<readonly [State, boolean]> {
  if (offers.length === 0) return committed([state, false] as const);
  return hooks.evaluateBegun(ctx, occurrence, false, null, offers, state);
}

/**
 * A flow's take listeners (`Hooks.take`) before its token reaches its target: the state, and whether the arrival goes
 * on. CIB runs them after the source's scope is destroyed and before the target's scope or its `asyncBefore` job
 * (`PvmAtomicOperationTransitionDestroyScope.java:49-135`), and behind the source's `asyncAfter` job, which is where the
 * token is made (`leaveBy`). A listener's raise ends the arrival, its search starting at `scope`. Where any ran, their
 * writes are offered (`Hooks.evaluateTaken`), and a firing that removes `scope` ends the arrival too, so the target does
 * not begin.
 */
export function takeFlow(
  hooks: Hooks, ctx: Ctx, flow: FlowId, scope: ScopeOccurrenceId, source: FlowSource | null, state: State,
): Result<readonly [State, boolean]> {
  const missing = requireScope(state, scope);
  if (missing !== null && !missing.ok) return missing;
  const listening = hooks.take(ctx, flow, scope, source, state);
  if (!listening.ok) return listening;
  const [heard, listened] = listening.value;
  if (listened === Listened.Raised) return committed([heard, false] as const);
  if (listened === Listened.Silent) return committed([heard, true] as const);
  const evaluated = hooks.evaluateTaken(ctx, scope, heard.writes.slice(heard.draft.offered), heard);
  if (!evaluated.ok) return evaluated;
  const [after, interrupted] = evaluated.value;
  return committed([markOffered(Listened.Ran, heard, after), !interrupted] as const);
}

/**
 * What an entry that proceeded leaves to its begin's later stages: whether the begin opens the occurrence's boundaries or
 * arms, the scope occurrence whose Event Sub-Process starts it opens, the Timers of its own the Activity opens, and the
 * behaviour.
 */
export type Proceeds = Readonly<{
  boundaries: boolean;
  /** The writes a caught raise left unoffered, which an Event Sub-Process it began offers at stage 4a (`ScopeEntry.offers`). */
  carried: readonly WriteEvent[];
  opened: ScopeOccurrenceId | null;
  timers: (state: State) => Outcome;
  behave: (state: State) => Outcome;
}>;

/** What an element's entry answers: the state it left and what it leaves, `null` when it held the occurrence. */
type Entered = Result<readonly [State, Proceeds | null]>;

/** Lean's defaults of `Proceeds`: an entry that leaves nothing to open but what `over` names. */
const proceeds = (behave: (state: State) => Outcome, over: Partial<Proceeds> = {}): Proceeds =>
  ({ boundaries: false, carried: [], opened: null, timers: committed, behave, ...over });

/**
 * Lean's `offerEntry`, R-69's stage 4a of a begin: offer the micro-step's writes no stage offered yet, an Event
 * Sub-Process's start values among them (`writeStart`), to the items already open, and mark them offered, with whether a
 * firing of that offer interrupts the begun occurrence (`Hooks.evaluateBegun`, asked to open and evaluate nothing of the
 * occurrence's own, none of which is open yet). It runs before the begin opens its own items, which see those writes at
 * their first evaluation instead (`Hooks.armBegun`): a write is offered only to the items open when it was made, but for
 * an instance's delayed writes, which its root start Event's begin offers to the root's Event Sub-Process starts opened
 * after them (`offerDelayed`). CIB
 * dispatches the variable events it delayed to the Conditionals outside the begun scope, skipped as starting, before it
 * evaluates the begun scope's own (`PvmExecutionImpl.java:2215-2223`), and runs no behaviour of an execution that
 * dispatch cancelled (`PvmExecutionImpl.java:2093-2111`).
 */
export function offerEntry(
  hooks: Hooks, ctx: Ctx, occurrence: Occurrence, carried: readonly WriteEvent[], state: State,
): Result<readonly [State, boolean]> {
  const evaluated = hooks.evaluateBegun(ctx, occurrence, false, null, [...carried, ...state.writes.slice(state.draft.offered)], state);
  if (!evaluated.ok) return evaluated;
  const [after, interrupted] = evaluated.value;
  return committed([{ ...after, draft: { ...after.draft, offered: state.writes.length } }, interrupted] as const);
}

/**
 * Stages 4a and 2 of a begin: offer the writes a caught raise carried (`Proceeds.carried`) and those made so far, then
 * open what the begin opens, with whether the offer interrupted the occurrence; nothing where it opens and carries
 * nothing, whose entry writes are frame-local and reach no open item, and which `step.ts#conclude` offers.
 */
export function openStage(hooks: Hooks, ctx: Ctx, occurrence: Occurrence, next: Proceeds, state: State): Result<readonly [State, boolean]> {
  if (!next.boundaries && next.opened === null && next.carried.length === 0) return committed([state, false] as const);
  const offered = offerEntry(hooks, ctx, occurrence, next.carried, state);
  if (!offered.ok) return offered;
  const [entered, cut] = offered.value;
  const opened = hooks.openBegun(ctx, occurrence, next.boundaries, next.opened, entered);
  return opened.ok ? committed([opened.value, cut] as const) : opened;
}

/** `state` with every write of `heard` marked offered, where a listener ran: the evaluation after it offered them. */
export function markOffered(listened: Listened, heard: State, state: State): State {
  return listened === Listened.Ran ? { ...state, draft: { ...state.draft, offered: heard.writes.length } } : state;
}

/**
 * Stages 2 to 5 of a begin whose entry proceeded: offer the writes made so far to the items already open (stage 4a,
 * `offerEntry`); open what the begin opens, unevaluated (stage 2, `Hooks.openBegun`, then `next.timers`); run the start
 * listeners (`Hooks.listen`), as CIB does once the scope's subscriptions and Timers stand and before it dispatches the
 * delayed events, a raise ending the begin; evaluate the Conditionals it opened once, the listeners' writes offered to the
 * other open items first (stage 4b, `Hooks.evaluateBegun`); then the behaviour, unless a firing of either offer
 * interrupts the occurrence (`PvmAtomicOperationActivityExecute.java:42-61`). So an interrupted task has spent the numbers
 * of the Timers it opened, as CIB has created and deleted their jobs. Where stage 4a interrupted, the listeners' writes
 * are left to `step.ts#conclude`, behind the interruption, which withdraws the items they would reach in the occurrence.
 * With no Conditional to open and no listener that ran nothing is evaluated, and `step.ts#conclude` offers the writes.
 */
export function afterEntry(hooks: Hooks, ctx: Ctx, occurrence: Occurrence, next: Proceeds, state: State): Outcome {
  const opened = openStage(hooks, ctx, occurrence, next, state);
  if (!opened.ok) return opened;
  const [entered, cut] = opened.value;
  const timed = next.timers(entered);
  if (!timed.ok) return timed;
  const listening = hooks.listen(ctx, occurrence, null, timed.value);
  if (!listening.ok) return failedWith(listening.failure);
  const [heard, listened] = listening.value;
  if (listened === Listened.Raised || cut) return committed(heard);
  if (!next.boundaries && next.opened === null && listened === Listened.Silent) return next.behave(heard);
  const fresh = listened === Listened.Ran ? heard.writes.slice(heard.draft.offered) : [];
  const evaluated = hooks.evaluateBegun(ctx, occurrence, next.boundaries, next.opened, fresh, heard);
  if (!evaluated.ok) return failedWith(evaluated.failure);
  const [after, interrupted] = evaluated.value;
  const marked = markOffered(listened, heard, after);
  return interrupted ? committed(marked) : next.behave(marked);
}

/** The one begin unit, for every element kind: what its entry answered, then, unless it held, the later stages. */
export function runStages(hooks: Hooks, ctx: Ctx, occurrence: Occurrence, entry: Entered): Outcome {
  if (!entry.ok) return failedWith(entry.failure);
  const [entered, next] = entry.value;
  return next === null ? committed(entered) : afterEntry(hooks, ctx, occurrence, next, entered);
}

/**
 * Whether a begin opens the boundaries of an occurrence whose element carries `envelope`: any it declares, but on a
 * Multi-Instance instance, whose boundaries are its body's.
 */
export function opensBoundaries(envelope: Envelope): boolean {
  return envelope.boundaries.length > 0 && envelope.multiInstance === null;
}

/**
 * Whether a start Event begun in the standing scope occurrence `scope` starts its instance: one begun in the root or a
 * called root, whose Event Sub-Process starts CIB's `PvmAtomicOperationProcessStart` opens and evaluates
 * (`dispatchEvent(null)`) before it runs the start Event, and runs it only while no firing affected the instance (lines
 * 62-77). Only an instance's start begins a start Event there: an Event Sub-Process's or a Sub-Process's lies in the
 * scope occurrence its begin entered.
 */
export function startsInstance(state: State, scope: ScopeOccurrenceId): boolean {
  const entry = scopeOf(state, scope);
  return entry !== null && (entry.id === root || entry.calledInstance !== null);
}

/**
 * Lean's `Step.openRootStart`: the trigger's values written at the root (R1), then the root's Event Sub-Process starts
 * opened. The write stays pending beside the start variables' (`state.ts#initial`), offered to none of those starts here,
 * as CIB delays a starting instance's variable events to its start Event's activity start (`offerDelayed`).
 */
export function openRootStart(hooks: Hooks, ctx: Ctx, payload: StartPayload, trigger: StartTrigger, state: State): Outcome {
  const gone = requireScope(state, root);
  if (gone !== null) return gone;
  const valued = hooks.startValues(ctx, payload, trigger, state);
  if (!valued.ok) return failedWith(valued.failure);
  const [started, values] = valued.value;
  const written = hooks.writeOutputs(ctx, root, values, { rule: WriteRule.Outward, source: scopeSource(started, root) }, started);
  if (!written.ok) return written;
  return hooks.openRoot(ctx, written.value);
}

/**
 * Lean's `Step.offerDelayed`: an instance's start Event's behaviour `arrive` behind the offer of its instance's delayed
 * writes (`offerEntry`), unless a firing of that offer interrupts the start. CIB dispatches them at the start Event's
 * activity start, after its start listeners (`PvmAtomicOperationActivityStart.java:30-34`), so under `eachWrite` a
 * non-interrupting Conditional start of its root fires again for each that passes its filters (CIB-INT-0100); where a listener
 * ran, stage 4b offered them already.
 */
export function offerDelayed(hooks: Hooks, ctx: Ctx, occurrence: Occurrence, arrive: (state: State) => Outcome, state: State): Outcome {
  const offered = offerEntry(hooks, ctx, occurrence, [], state);
  if (!offered.ok) return failedWith(offered.failure);
  const [after, cut] = offered.value;
  return cut ? committed(after) : arrive(after);
}

/**
 * Lean's `Step.openInstance`: the instance-start unit's head, behind every instance start (R-18): the process's start
 * listeners at the instance root `at` (`Hooks.processListen`), then the first evaluation of its Event Sub-Process starts,
 * offering no write (`Hooks.evaluateRoot`, R-69), as CIB's `PROCESS_START` runs them before it starts the start activity
 * (`PvmAtomicOperationProcessStart.java:41-79`). The answer is whether a firing interrupts the instance, so its start Event
 * does not begin, and then the listeners' writes are offered to none; otherwise the start Event's begin offers them after
 * its own start listeners (`offerDelayed`).
 */
export function openInstance(hooks: Hooks, ctx: Ctx, at: ScopeOccurrenceId, state: State): Result<readonly [State, boolean]> {
  const heard = hooks.processListen(ctx, ListenerEvent.Start, at, state);
  if (!heard.ok) return failedWith(heard.failure);
  const evaluation = hooks.evaluateRoot(ctx, at, heard.value);
  if (!evaluation.ok) return failedWith(evaluation.failure);
  const [evaluated, interrupted] = evaluation.value;
  return committed([interrupted ? markOffered(Listened.Ran, heard.value, evaluated) : evaluated, interrupted] as const);
}

/**
 * The entry of a start Event's occurrence. An instance's start offers its instance's delayed writes before its behaviour
 * (`offerDelayed`), and runs the instance-start unit's head first (`openInstance`) unless its root start began at once,
 * whose input ran it (`step/root.ts#beginRoot`): a root start stood as its job and a called instance's start, begun at
 * once or from its job, whose starts its Call opened. Where that interrupts, the start Event's occurrence holds, for the
 * interruption's removal.
 */
function startEntry(hooks: Hooks, ctx: Ctx, header: Header, payload: StartPayload, occurrence: Occurrence, state: State): Entered {
  const arrive = (current: State): Outcome => hooks.arriveStart(ctx, header, payload, occurrence, current);
  if (!startsInstance(state, occurrence.scope)) return committed([state, proceeds(arrive)]);
  const delayed = proceeds((current) => offerDelayed(hooks, ctx, occurrence, arrive, current));
  if (occurrence.scope === root && programStandingStart(ctx.program, header.id) === null) return committed([state, delayed]);
  const started = openInstance(hooks, ctx, occurrence.scope, state);
  if (!started.ok) return failedWith(started.failure);
  const [after, interrupted] = started.value;
  return committed([after, interrupted ? null : delayed]);
}

/**
 * The entry of a Gateway occurrence: an Event-Based Gateway's begin opens its arms. A join's arrival parks, or fires where
 * the profile fires in place, as its behaviour.
 */
function gatewayEntry(hooks: Hooks, ctx: Ctx, header: Header, payload: GatewayPayload, occurrence: Occurrence, state: State): Entered {
  return committed([state, proceeds((current) => hooks.arriveGateway(ctx, header, payload, occurrence, current),
    { boundaries: hooks.opensArms(ctx, header, payload, occurrence) })]);
}

/** The entry of an Activity occurrence of any work kind. */
export function activityEntry(hooks: Hooks, ctx: Ctx, header: Header, payload: ActivityPayload, occurrence: Occurrence, state: State): Entered {
  const entry = hooks.enterActivity(ctx, header, payload, occurrence, state);
  if (!entry.ok) return failedWith(entry.failure);
  const [entered, inputs] = entry.value;
  return committed([entered, inputs === null ? null
    : proceeds((current) => hooks.behaveActivity(ctx, header, payload, occurrence, inputs, state, current),
      { boundaries: opensBoundaries(payload.envelope), timers: (current) => hooks.openTimers(ctx, payload, occurrence, current) })]);
}

/**
 * Lean's `scopeEntry`: the entry of a Scope occurrence, with an Event Sub-Process start's values (`writeStart`) and the
 * writes a raise it caught left unoffered (`ScopeEntry.offers`), left to its stage 4a (`carried`). A held occurrence
 * offers none, a case no admitted model reaches (Lean's `scopeEntry` says why).
 */
export function scopeEntry(
  hooks: Hooks, ctx: Ctx, header: Header, payload: ScopePayload, occurrence: Occurrence, entry: ScopeEntry,
  writes: readonly Binding[], state: State,
): Entered {
  const entered = hooks.enterSubProcess(ctx, header, payload, occurrence, entry, state);
  if (!entered.ok) return failedWith(entered.failure);
  const [after, scope] = entered.value;
  if (scope === null) return committed([holdWrites(after, occurrence.id, writes), null]);
  const written = writeStart(hooks, ctx, occurrence.id, writes, after);
  if (!written.ok) return failedWith(written.failure);
  return committed([written.value, proceeds(scopeBehave(hooks, ctx, header, payload, entry, scope),
    { boundaries: opensBoundaries(payload.envelope), opened: scope, carried: entry.offers ?? [] })]);
}

/**
 * Lean's `installLocals`: the values a Message delivery set on an Event Sub-Process's triggered scope
 * (`ScopeEntry.locals`), written into the scope occurrence `scope` its begin entered as that occurrence's own.
 */
function installLocals(hooks: Hooks, ctx: Ctx, scope: ScopeOccurrenceId, locals: readonly Binding[], state: State): Outcome {
  return locals.length === 0 ? committed(state)
    : hooks.writeOutputs(ctx, scope, locals, { rule: WriteRule.Own, source: scopeSource(state, scope) }, state);
}

/**
 * Lean's `scopeBehave`: what an entered Scope's occurrence runs, the triggered scope's values (`installLocals`), then its
 * start's begin, or, where its start stands its `asyncBefore` as a job (`programStandingScopeStart`, R-37), that job in
 * the begin's place. CIB sets the triggered map as the Event Sub-Process's start Event executes
 * (`PvmExecutionImpl.java:853-857`, `:866-875`): after its start listeners and its Conditionals' evaluation
 * (`afterEntry`), before the start Event begins or its job stands, and not at all where that evaluation interrupts it.
 */
function scopeBehave(
  hooks: Hooks, ctx: Ctx, header: Header, payload: ScopePayload, entry: ScopeEntry, scope: ScopeOccurrenceId,
): (state: State) => Outcome {
  const start = programStandingScopeStart(ctx.program, header.id);
  return (current) => {
    const installed = installLocals(hooks, ctx, scope, entry.locals, current);
    if (!installed.ok) return installed;
    return start === null
      ? hooks.behaveSubProcess(ctx, header, payload, entry, scope, installed.value)
      : hooks.standBefore(ctx, start, null, scope, installed.value);
  };
}

/** The entry of a Multi-Instance body. */
function bodyEntry(
  hooks: Hooks, ctx: Ctx, header: Header, envelope: Envelope, loop: MultiInstance, occurrence: Occurrence, state: State,
): Entered {
  const entered = hooks.enterBody(ctx, header, envelope, loop, occurrence, state);
  if (!entered.ok) return failedWith(entered.failure);
  const [after, scope] = entered.value;
  return committed([after, scope === null ? null
    : proceeds((current) => hooks.behaveBody(ctx, header, envelope, loop, occurrence, scope, current),
      { boundaries: envelope.boundaries.length > 0 })]);
}

/**
 * The entry of an Event occurrence: a catch opens its own item (D5), a throw opens nothing, and both enter their frame with
 * their inputs (`Hooks.enterEvent`, R-16). A throw acts after it, and a Timer takes its time from it; any other catch
 * subscribes first, so its name reads outside the frame, as CIB declares an event scope's subscriptions before it runs the
 * input mapping and its Timers after (`PvmExecutionImpl.java:1304-1318`). A Link has neither.
 */
function eventEntry(hooks: Hooks, ctx: Ctx, header: Header, payload: EventPayload, occurrence: Occurrence, state: State): Entered {
  const role = payload.role;
  switch (role.tag) {
    case EventRoleTag.Catch: {
      const enter = (current: State): Outcome => hooks.enterEvent(ctx, header, payload, occurrence, current);
      const open = (current: State): Outcome => hooks.openCatch(ctx, role.subscription, occurrence, current);
      const [first, second] = triggerTimer(role.subscription.trigger) === null ? [open, enter] : [enter, open];
      const between = first(state);
      if (!between.ok) return failedWith(between.failure);
      const entered = second(between.value);
      if (!entered.ok) return failedWith(entered.failure);
      return committed([entered.value, proceeds((current) => hooks.behaveCatch(ctx, occurrence, current))]);
    }
    case EventRoleTag.Throw: {
      const entered = hooks.enterEvent(ctx, header, payload, occurrence, state);
      if (!entered.ok) return failedWith(entered.failure);
      return committed([entered.value, proceeds((current) => hooks.arriveThrow(ctx, header, payload, role.record, occurrence, current))]);
    }
    case EventRoleTag.LinkCatch:
    case EventRoleTag.LinkThrow:
      return committed([state, proceeds((current) => hooks.arriveLink(ctx, header, payload, occurrence, current))]);
  }
  return assertNever(role);
}

/**
 * The entry a begun occurrence's element gives its begin (`runStages`). A begin of any family but a Scope carries no start
 * values: only an Event Sub-Process's begin does (`feature/subscriptions.ts#fireEventStart`), so one elsewhere is the
 * invariant failure `writeStart` would raise.
 */
function entryOf(
  hooks: Hooks, ctx: Ctx, occurrence: Occurrence, entry: ScopeEntry, writes: readonly Binding[], state: State,
): Entered {
  const written = (entered: () => Entered): Entered =>
    writes.length === 0 ? entered() : semanticFailure(SemanticCause.Invariant, "start-writes-without-scope");
  const element = programElement(ctx.program, occurrence.element);
  if (element === null) return semanticFailure(SemanticCause.Invariant, "begin-without-element");
  const loop = bodyLoop(element, occurrence);
  if (loop !== null) return written(() => bodyEntry(hooks, ctx, elementHeader(element), loop[0], loop[1], occurrence, state));
  switch (element.tag) {
    case ElementTag.Activity:
      return written(() => activityEntry(hooks, ctx, element.header, element.payload, occurrence, state));
    case ElementTag.Scope:
      return scopeEntry(hooks, ctx, element.header, element.payload, occurrence, entry, writes, state);
    case ElementTag.Gateway:
      return written(() => gatewayEntry(hooks, ctx, element.header, element.payload, occurrence, state));
    case ElementTag.Start:
      if (occurrence.incoming !== null) return semanticFailure(SemanticCause.Invariant, "flow-into-start-event");
      return written(() => startEntry(hooks, ctx, element.header, element.payload, occurrence, state));
    case ElementTag.Event:
      return written(() => eventEntry(hooks, ctx, element.header, element.payload, occurrence, state));
  }
  return assertNever(element);
}

/** Dispatch a begun occurrence: the one begin unit over its element's entry. */
export function dispatch(
  hooks: Hooks, ctx: Ctx, occurrence: Occurrence, entry: ScopeEntry, writes: readonly Binding[], state: State,
): Outcome {
  return runStages(hooks, ctx, occurrence, entryOf(hooks, ctx, occurrence, entry, writes, state));
}

/** The counter an occurrence numbers under: a Multi-Instance Activity's body apart from its instances. */
export function roleOf(program: Program, request: BeginRequest): ActivationRole {
  const element = programElement(program, request.element);
  const loops = (element === null ? null : elementEnvelope(element))?.multiInstance != null;
  return continuationBody(request.continuation) === null && loops ? ActivationRole.MultiInstanceBody : ActivationRole.Element;
}

/**
 * Lean's `Step.beginActs`: the occurrence a begin acts on (`SignalRun.acts`). A staged instance's release (R-01) begins
 * its reservation where it stands, as a completion completes its occurrence, so it runs only while that reservation
 * stands (`gone` in `step/stale.ts`); any other begin acts on none, beginning a reservation it names where it finds it, or
 * a fresh occurrence (`beginOccurrence`).
 */
export function beginActs(request: BeginRequest): readonly OccurrenceId[] {
  return continuationBody(request.continuation) !== null && request.reserved !== null ? [request.reserved] : [];
}

/** Begin the occurrence `request` names and run its begin pipeline (`dispatch`). */
export function begin(hooks: Hooks, ctx: Ctx, request: BeginRequest, state: State): Outcome {
  const sourceType = programSourceType(ctx.program, request.element);
  if (sourceType === null) return semanticFailure(SemanticCause.Invariant, "begin-without-element");
  const missing = requireScope(state, request.scope);
  if (missing !== null) return missing;
  const [begun, occurrence] = beginOccurrence(state, request, roleOf(ctx.program, request), sourceType);
  return deferred(ctx.program, begun, dispatch(hooks, ctx, occurrence,
    { inner: request.inner, handled: request.handled, locals: request.locals, offers: request.offers ?? [] }, request.writes, begun));
}
