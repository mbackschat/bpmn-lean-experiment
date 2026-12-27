/**
 * The host's pure decisions, computed from the kernel's host view alone.
 *
 * Planning reads each wait's details, never its kind: a wait with a deadline gets one durable timer, a wait with an
 * effect gets one Activity (a Script Task's effect evaluates its Script instead) once it is due, until when it is a
 * timer like any other, and every other wait is closed by a client's update. Work is keyed by public occurrence identity, so a live timer or Activity whose wait left the view
 * is withdrawn, and a retried effect, which reopens with the same activation and one more recorded failure, is new
 * work. Nothing here touches Temporal, so replay recomputes the same plan from the same committed state.
 */
import {
  Route,
  type Binding,
  type DecodedStimulus,
  type EffectResult,
  type HostView,
  type JsonValue,
  type KernelPort,
  type OccurrenceId,
  type Requirements,
  type ScriptSource,
  type WaitView,
} from "./port.js";
import { failureProjection } from "./capacity.js";
import { Scheduling, type Halt } from "./host-contract.js";

/** One effect Activity's request; `key` names the attempt within its chain, from which the Activity makes the handler's idempotency key. */
export interface EffectRequest {
  readonly key: string;
  readonly occurrence: OccurrenceId;
  readonly protocol: string;
  readonly operation: string;
  readonly arguments: readonly Binding[];
  readonly failures: number;
}

/** One Script evaluation: the Script Task's source over the effect's arguments, read-only. */
export interface ScriptRequest {
  readonly key: string;
  readonly occurrence: OccurrenceId;
  readonly script: ScriptSource;
  readonly context: readonly Binding[];
}

export interface TimerArm {
  readonly key: string;
  readonly timer: OccurrenceId;
  readonly deadlineMs: number;
}

/** The run of an effect a retry cycle moved (`EffectView.dueMs`), by its effect key: its Activity starts once it is due. */
export interface DueRun {
  readonly key: string;
  readonly dueMs: number;
}

/** `cancelTimers` names the live timers of both kinds that no wait needs any more: a deadline's and a moved run's. */
export interface HostPlan {
  readonly armTimers: readonly TimerArm[];
  readonly awaitDue: readonly DueRun[];
  readonly cancelTimers: readonly string[];
  readonly startEffects: readonly EffectRequest[];
  readonly evaluateScripts: readonly ScriptRequest[];
  readonly cancelEffects: readonly string[];
}

/** The timers, a moved run's among them, and the Activities the host owns now, by key; one whose arrival is queued is still live. */
export interface LiveWork {
  readonly timers: ReadonlySet<string>;
  readonly effects: ReadonlySet<string>;
}

/** An identity's parts, its role only when it names one, so an instance's work keys keep their bytes. */
function identity(id: OccurrenceId): readonly (string | number)[] {
  return [id.processInstanceId, id.elementId, id.activation, ...(id.role === undefined ? [] : [id.role])];
}

/** A cycle re-arms its occurrence with a later deadline, which is new work. */
export function timerKey(id: OccurrenceId, deadlineMs: number): string {
  return `timer:${JSON.stringify([...identity(id), deadlineMs])}`;
}

/** One run of an effect's job: a failed run leaves the effect open with fewer `retries`, which is new work. */
export function effectKey(id: OccurrenceId, failures: number, retries: number | null): string {
  return `effect:${JSON.stringify([...identity(id), failures, retries])}`;
}

/**
 * The work `view` needs at `nowMs` beyond `live`, and the live work it no longer has. An effect whose run is due later is
 * no Activity yet but a timer, so it neither holds a draining Run nor crosses into the next, which plans it again from the
 * committed due time. A due time delays a start and never withdraws one: an effect in `live` stays there while its wait is
 * open, though `nowMs` be less than its due time again, as a Workflow's clock may move back, since withdrawing it would start
 * the same run twice. `startEffects = false` while the host drains towards Continue-As-New: no Activity starts, nor a
 * timer that would only start one, so the Run quiesces, and the next Run starts the work afresh.
 */
export function planHost(
  view: HostView,
  live: LiveWork,
  scriptOf: (wait: WaitView) => ScriptSource | null,
  startEffects: boolean,
  nowMs: number,
): HostPlan {
  const timers = view.openWaits.flatMap((wait): TimerArm[] =>
    wait.deadlineMs === undefined ? [] : [{ key: timerKey(wait.id, wait.deadlineMs), timer: wait.id, deadlineMs: wait.deadlineMs }]);
  const effects: EffectRequest[] = [];
  const scripts: ScriptRequest[] = [];
  const moved: DueRun[] = [];
  for (const wait of view.openWaits) {
    if (wait.effect === undefined) continue;
    const key = effectKey(wait.id, wait.effect.failures, wait.effect.retries);
    if (wait.effect.dueMs !== null && wait.effect.dueMs > nowMs && !live.effects.has(key)) {
      moved.push({ key, dueMs: wait.effect.dueMs });
      continue;
    }
    const script = scriptOf(wait);
    if (script === null) {
      effects.push({
        key,
        occurrence: wait.id,
        protocol: wait.effect.protocol,
        operation: wait.effect.operation,
        arguments: wait.effect.arguments,
        failures: wait.effect.failures,
      });
    } else {
      scripts.push({ key, occurrence: wait.id, script, context: wait.effect.arguments });
    }
  }
  const timerKeys = new Set([...timers, ...moved].map((timer) => timer.key));
  const effectKeys = new Set([...effects, ...scripts].map((effect) => effect.key));
  const fresh = <T extends { readonly key: string }>(work: readonly T[]): T[] =>
    startEffects ? work.filter((entry) => !live.effects.has(entry.key)) : [];
  return {
    armTimers: timers.filter((timer) => !live.timers.has(timer.key)),
    awaitDue: startEffects ? moved.filter((run) => !live.timers.has(run.key)) : [],
    cancelTimers: [...live.timers].filter((key) => !timerKeys.has(key)),
    startEffects: fresh(effects),
    evaluateScripts: fresh(scripts),
    cancelEffects: [...live.effects].filter((key) => !effectKeys.has(key)),
  };
}

/**
 * The logical time of an input the host applies to `state` when its clock reads `nowMs`: never before the state's own. A
 * Run's clock is the server host's that serves it, so it may lag the one its predecessor committed by, and the kernel
 * refuses an input before its clock.
 */
export function hostInstant<P, S, I>(port: KernelPort<P, S, I>, state: S | null, nowMs: number): number {
  return state === null ? nowMs : Math.max(nowMs, port.logicalTimeMs(state));
}

/** Logical time is Workflow time in epoch milliseconds; a deadline already passed fires at once. */
export function timerDelayMs(deadlineMs: number, nowMs: number): number {
  return Math.max(0, deadlineMs - nowMs);
}

/** Whether the host itself submits the inputs of `route` under `scheduling`. */
export function hostScheduled(route: Route, scheduling: Scheduling): boolean {
  switch (route) {
    case Route.TimerFire:
    case Route.EffectResult:
      return scheduling === Scheduling.Durable;
    case Route.Start:
    case Route.Command:
    case Route.Deliver:
      return false;
  }
  return assertNever(route);
}

/** The code a caller's input is refused with that the host submits itself (`hostScheduled`). */
export const hostScheduledInput = "host-scheduled-input";

/** The code a host-clocked stimulus that states its own logical time is refused with. */
export const hostOwnsLogicalTime = "host-owns-logical-time";

/**
 * `stimulus` with the host's logical time as its `at`, or `null` when it states a time of its own: the host never
 * silently chooses between two clocks. A stimulus that is no JSON object passes unchanged, for decoding to refuse.
 */
export function clockStimulus(stimulus: JsonValue, atMs: number): JsonValue | null {
  if (stimulus === null || typeof stimulus !== "object" || Array.isArray(stimulus)) return stimulus;
  if ("at" in stimulus) return null;
  return { ...stimulus, at: atMs };
}

/** What a caller sent as the codec reads it, or the code that refuses it. */
export type ReadOrRefused<T> = { readonly read: T } | { readonly refused: string };

/** `read`'s answer, or `<what>: <the codec's reason>`. */
export function readOrRefusal<T>(what: "malformed-command" | "malformed-program" | "malformed-stimulus", read: () => T): ReadOrRefused<T> {
  try {
    return { read: read() };
  } catch (error) {
    return { refused: `${what}: ${error instanceof Error ? error.message : String(error)}` };
  }
}

/** A caller's stimulus as the input `route` takes, or the refusal the caller gets, which both hosts answer alike. */
export function decodeRouted<P, S, I>(port: KernelPort<P, S, I>, route: Route, stimulus: JsonValue): ReadOrRefused<DecodedStimulus<I>> {
  const decoded = readOrRefusal("malformed-stimulus", () => port.decodeStimulus(stimulus));
  return "read" in decoded && port.route(decoded.read.input) !== route ? { refused: "wrong-update" } : decoded;
}

export enum ArrivalKind {
  Timer = "timer",
  Effect = "effect",
  EffectFailure = "effectFailure",
}

/**
 * What the host's own work brought, waiting for its turn: a due timer, an Activity's business result, or the halt that an
 * Activity's failure for good leaves, for which the kernel has no input.
 */
export type Arrival =
  | { readonly kind: ArrivalKind.Timer; readonly key: string; readonly timer: OccurrenceId; readonly deadlineMs: number }
  | { readonly kind: ArrivalKind.Effect; readonly key: string; readonly effect: OccurrenceId; readonly result: EffectResult }
  | { readonly kind: ArrivalKind.EffectFailure; readonly key: string; readonly halt: Halt };

/** An arrival the kernel has an input for. */
export type InputArrival = Exclude<Arrival, { readonly kind: ArrivalKind.EffectFailure }>;

/**
 * The index of the queued arrival to apply next. Arrival order is the recorded schedule, except that timers due
 * together fire by deadline: the kernel refuses a firing earlier than its logical clock, so a later deadline applied
 * first would make the host, not the model, drop the earlier one.
 */
export function nextArrival(queue: readonly Arrival[]): number {
  const head = queue[0];
  if (head === undefined || head.kind !== ArrivalKind.Timer) return 0;
  let chosen = 0;
  queue.forEach((arrival, index) => {
    const best = queue[chosen];
    if (arrival.kind === ArrivalKind.Timer && best?.kind === ArrivalKind.Timer && arrival.deadlineMs < best.deadlineMs) {
      chosen = index;
    }
  });
  return chosen;
}

/**
 * The wait `arrival` is for, if `view` still has it: the Timer at that deadline, or that run of the effect. An arrival
 * whose wait is gone is stale, and only such a one is.
 */
export function awaited(view: HostView, arrival: Arrival | Pick<Arrival, "kind" | "key">): WaitView | null {
  switch (arrival.kind) {
    case ArrivalKind.Timer:
      return view.openWaits.find(({ id, deadlineMs }) => deadlineMs !== undefined && timerKey(id, deadlineMs) === arrival.key) ?? null;
    case ArrivalKind.Effect:
    case ArrivalKind.EffectFailure:
      return view.openWaits.find(({ id, effect }) => effect !== undefined && effectKey(id, effect.failures, effect.retries) === arrival.key) ?? null;
  }
  return assertNever(arrival);
}

/**
 * When the arrival of `wait`'s work is applied, at the host's instant `atMs` or when the work was due, if that is later:
 * a Timer that fired is due, and so is the run of an effect that answered, whatever the clock reads, since a Workflow's
 * clock may move back while the work is under way. The kernel refuses either before that time.
 */
export function arrivalInstant(kind: InputArrival["kind"], wait: WaitView, atMs: number): number {
  switch (kind) {
    case ArrivalKind.Timer: return Math.max(wait.deadlineMs ?? atMs, atMs);
    case ArrivalKind.Effect: return Math.max(wait.effect?.dueMs ?? atMs, atMs);
  }
  return assertNever(kind);
}

/** The kernel input of `arrival`, whose wait is `wait` (`awaited`), applied at its `arrivalInstant`. */
export function arrivalInput<P, S, I>(port: KernelPort<P, S, I>, arrival: InputArrival, wait: WaitView, atMs: number): I {
  switch (arrival.kind) {
    case ArrivalKind.Timer: return port.timerInput(arrival.timer, arrival.deadlineMs, arrivalInstant(arrival.kind, wait, atMs));
    case ArrivalKind.Effect: return port.effectInput(arrival.effect, arrival.result, arrivalInstant(arrival.kind, wait, atMs));
  }
  return assertNever(arrival);
}

/** The command identifier of a host-generated input, stable under replay. */
export function arrivalCommandId(arrival: Pick<Arrival, "key">): string {
  return `host:${arrival.key}`;
}

/** The halt that the work `key` leaves when it failed for good, as `message` says: a failure of the host, which the kernel never saw. */
export function hostFailureHalt(key: string, message: string): Halt {
  return { commandId: arrivalCommandId({ key }), outcome: "hostFailure", code: failureProjection(message) };
}

/** Temporal's default Event History warn limit (`limit.historyCount.warn`); the server suggests Continue-As-New earlier, at 4,096 Events or 4 MiB by default. */
const historyWarningEvents = 10_240;
/** One Workflow Task (scheduled, started, completed) per activation. */
const workflowTaskEvents = 3;
/** An Update's accepted and completed events. */
const updateEvents = 2;
/** A timer's started and fired or cancelled events. */
const timerEvents = 2;
/** An Activity's scheduled, started and completed events, and its cancel request and cancellation when withdrawn. */
const activityEvents = 5;
/** The waits reserved for when the program's shape bounds nothing (`maxConcurrentWaits = null`). */
const unboundedWaitAllowance = 256;

/**
 * The history length at which a Run continues as new. The reserve keeps room for every open wait to settle once
 * after the threshold is crossed, since the Run drains its live Activities before it rolls over; each wait costs the
 * events of the mechanisms the program's requirements name, and an Update besides, since a Signal or Conditional wait,
 * which no flag names, ends on one.
 */
export function historyBudget(requirements: Requirements): number {
  const perWait = workflowTaskEvents + updateEvents +
    (requirements.timers ? timerEvents : 0) +
    (requirements.effects ? activityEvents : 0);
  const waits = requirements.maxConcurrentWaits ?? unboundedWaitAllowance;
  return Math.max(historyWarningEvents / 2, historyWarningEvents - perWait * waits);
}

export type Applied<S> =
  | { readonly committed: true; readonly state: S; readonly view: HostView }
  | { readonly committed: false; readonly rejected: boolean; readonly outcome: string; readonly code: string };

/** One input through the kernel. A refusal leaves `before` untouched; the caller keeps it. */
export function applyInput<P, S, I>(port: KernelPort<P, S, I>, program: P, before: S | null, input: I): Applied<S> {
  const result = port.step(program, before, input);
  if (!result.committed) return result;
  return { committed: true, state: result.state, view: port.hostView(program, result.state) };
}

export function assertNever(value: never): never {
  throw new TypeError(`unexpected variant ${JSON.stringify(value)}`);
}
