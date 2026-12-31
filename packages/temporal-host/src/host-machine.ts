/**
 * The host's pure decisions, computed from the kernel's host view alone.
 *
 * Planning reads how each wait ends, never its kind (`hostWork`): one that a firing ends gets one durable timer, one that
 * an effect's result ends gets one Activity (a Script Task's effect evaluates its Script instead) once it is due, until
 * when it is a timer like any other, and every other wait is closed by a client's update. Work is keyed by public occurrence identity, so a live timer or Activity whose wait left the view
 * is withdrawn, and a retried effect, which reopens with the same activation and one more recorded failure, is new
 * work. Nothing here touches Temporal, so replay recomputes the same plan from the same committed state.
 */
import {
  Route,
  type Binding,
  type DecodedStimulus,
  type EffectView,
  type HostView,
  type JsonValue,
  type KernelPort,
  type OccurrenceId,
  type Requirements,
  type ScriptResult,
  type ScriptSource,
  type StepRefusal,
  type WaitView,
} from "./port.js";
import { chainCapacity } from "./capacity.js";
import { isCount, isRecord } from "./population-attempt.js";
import type { HandlerRequest } from "./handler-contract.js";
import { Scheduling, type HeldStep } from "./host-contract.js";
import { scriptRequest } from "./script-variables.js";

/** One effect Activity's request; `key` names the attempt within its chain, from which the Activity makes the handler's idempotency key. */
export interface EffectRequest extends HandlerRequest {
  readonly key: string;
}

/** What the attempts of one run of an effect hand on: the errors its handler threw so far, and that handler's own last heartbeat, absent where it had no details. */
export interface AttemptRecord {
  readonly handlerErrors: number;
  readonly details?: unknown;
}

/** The record in an Activity's heartbeat details, `null` where no attempt left one. */
export function attemptRecord(found: unknown): AttemptRecord | null {
  return isRecord(found) && isCount(found["handlerErrors"]) ? found as Readonly<Record<string, unknown>> & AttemptRecord : null;
}

/** A variable as a Script is handed it. `unnamed` stands for the value of one that its source does not name (`script-variables.ts`). */
export type ScriptVariable = Binding | { readonly name: string; readonly unnamed: true };

/** One Script evaluation: the Script Task's source over the effect's arguments, read-only. */
export interface ScriptRequest {
  readonly key: string;
  readonly occurrence: OccurrenceId;
  readonly script: ScriptSource;
  readonly context: readonly ScriptVariable[];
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
  /** The effects known to be due, whatever the clock reads: those in the line for a slot (`effect-slots.ts`). */
  readonly due?: ReadonlySet<string>;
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

/** The kinds of work a host does for an open wait, one per input it makes itself. */
export enum WorkKind {
  Timer = "timer",
  Effect = "effect",
}

/** The work a host owes an open wait: the attempt by its key and when that is due, `null` for at once. */
export type HostWork =
  | { readonly kind: WorkKind.Timer; readonly key: string; readonly dueMs: number }
  | { readonly kind: WorkKind.Effect; readonly key: string; readonly dueMs: number | null; readonly effect: EffectView };

/** The work of the host's own that ends `wait`, `null` for a wait a variable write or a caller ends: the one reading of `WaitEnds`. */
export function hostWork({ id, ends }: Pick<WaitView, "id" | "ends">): HostWork | null {
  switch (ends.by) {
    case "write":
    case "caller": return null;
    case "host":
      switch (ends.input) {
        case "timerFire": return { kind: WorkKind.Timer, key: timerKey(id, ends.dueMs), dueMs: ends.dueMs };
        case "effectResult": {
          const { effect } = ends;
          return { kind: WorkKind.Effect, key: effectKey(id, effect.failures, effect.retries), dueMs: effect.dueMs, effect };
        }
      }
      return assertNever(ends);
  }
  return assertNever(ends);
}

/** The Activity that does one run of an effect: its handler's, or the engine's own evaluation of its Script. */
export type EffectRun =
  | { readonly activity: "executeEffect"; readonly request: EffectRequest }
  | { readonly activity: "evaluateScript"; readonly request: ScriptRequest };

/** The run that `work` of `wait` asks for, whenever it is due. */
export function effectRun(wait: WaitView, { key, effect }: Extract<HostWork, { readonly kind: WorkKind.Effect }>,
  scriptOf: (wait: WaitView) => ScriptSource | null): EffectRun {
  const script = scriptOf(wait);
  if (script !== null) return { activity: "evaluateScript", request: scriptRequest({ key, occurrence: wait.id, script }, effect.arguments) };
  const { protocol, operation, failures } = effect;
  return { activity: "executeEffect", request: { key, occurrence: wait.id, protocol, operation, arguments: effect.arguments, failures } };
}

/**
 * The work `view` needs at `nowMs` beyond `live`, and the live work it no longer has. An effect whose run is due later is
 * no Activity yet but a timer, so it neither holds a draining Run nor crosses into the next, which plans it again from the
 * committed due time. A due time delays a start and never withdraws one: an effect in `live` stays there while its wait is
 * open, though `nowMs` be less than its due time again, as a Workflow's clock may move back, since withdrawing it would start
 * the same run twice. `startEffects = false` while the host drains towards Continue-As-New: no Activity starts, nor a
 * timer that would only start one, so the Run quiesces, and the next Run starts the work afresh. Of the runs that are due
 * later only the earliest have a timer, as many as there are slots: when one fires the host plans again, and the next has its.
 */
export function planHost(
  view: HostView,
  live: LiveWork,
  scriptOf: (wait: WaitView) => ScriptSource | null,
  startEffects: boolean,
  nowMs: number,
): HostPlan {
  const timers: TimerArm[] = [];
  const effects: EffectRequest[] = [];
  const scripts: ScriptRequest[] = [];
  const moved: DueRun[] = [];
  const planEffect = (wait: WaitView, work: Extract<HostWork, { readonly kind: WorkKind.Effect }>): void => {
    if (work.dueMs !== null && work.dueMs > nowMs && !live.effects.has(work.key) && live.due?.has(work.key) !== true) {
      moved.push({ key: work.key, dueMs: work.dueMs });
      return;
    }
    const run = effectRun(wait, work, scriptOf);
    if (run.activity === "executeEffect") effects.push(run.request);
    else scripts.push(run.request);
  };
  for (const wait of view.openWaits) {
    const work = hostWork(wait);
    if (work === null) continue;
    switch (work.kind) {
      case WorkKind.Timer: timers.push({ key: work.key, timer: wait.id, deadlineMs: work.dueMs }); break;
      case WorkKind.Effect: planEffect(wait, work); break;
      default: assertNever(work);
    }
  }
  const next = moved.sort((one, other) => one.dueMs - other.dueMs).slice(0, chainCapacity.pendingActivities);
  const timerKeys = new Set([...timers, ...next].map((timer) => timer.key));
  const effectKeys = new Set([...effects, ...scripts].map((effect) => effect.key));
  const fresh = <T extends { readonly key: string }>(work: readonly T[]): T[] =>
    startEffects ? work.filter((entry) => !live.effects.has(entry.key)) : [];
  return {
    armTimers: timers.filter((timer) => !live.timers.has(timer.key)),
    awaitDue: startEffects ? next.filter((run) => !live.timers.has(run.key)) : [],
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

/** The instance an input is about to be applied to. */
export interface Receiver<P, S> {
  readonly program: P;
  readonly state: S;
}

/** The kind of a value in a User Task's completion that stands for the value which that name of the task has now. */
const keptKind = "kept";

/** A kept value has no other member: one with a value beside it stays as it is, for the codec to refuse. */
const isKept = (binding: JsonValue): binding is { readonly name: string } =>
  isRecord(binding) && typeof binding["name"] === "string" && isRecord(binding["value"]) && binding["value"]["kind"] === keptKind &&
  Object.keys(binding["value"]).length === 1;

/**
 * `stimulus` with each kept value of a User Task's completion replaced by the value the task shows under its name in
 * `now` (`KernelPort.taskValues`), or by null where it shows none. The kernel then takes a completion like any other: a
 * host applies it to the very state the value is read from, so no write between a form's reading and its completion is
 * undone. A task that is not open has no values, and the kernel rejects the completion itself.
 */
function withKeptValues<P, S, I>(port: KernelPort<P, S, I>, now: Receiver<P, S> | null, stimulus: JsonValue): JsonValue {
  if (!isRecord(stimulus) || !isRecord(stimulus["action"])) return stimulus;
  const { occurrence, action } = stimulus as Readonly<Record<string, JsonValue>> & { readonly action: Readonly<Record<string, JsonValue>> };
  const values = action["values"];
  if (action["kind"] !== "completeUserTask" || !Array.isArray(values) || !values.some(isKept)) return stimulus;
  const held = now === null ? null
    : port.taskValues(now.program, now.state, occurrence as unknown as OccurrenceId, values.filter(isKept).map(({ name }) => name)) as readonly Binding[] | null;
  const present = new Map((held ?? []).map(({ name, value }) => [name, value]));
  return { ...stimulus, action: { ...action, values: values.map((binding: JsonValue) =>
    isKept(binding) ? { ...binding, value: present.get(binding.name) ?? { kind: "null" } } : binding) } } as JsonValue;
}

/** A caller's stimulus as the input `route` takes on the instance `now`, or the refusal the caller gets, which both hosts answer alike. */
export function decodeRouted<P, S, I>(port: KernelPort<P, S, I>, route: Route, stimulus: JsonValue,
  now: Receiver<P, S> | null): ReadOrRefused<DecodedStimulus<I>> {
  const decoded = readOrRefusal("malformed-stimulus", () => port.decodeStimulus(withKeptValues(port, now, stimulus)));
  return "read" in decoded && port.route(decoded.read.input) !== route ? { refused: "wrong-update" } : decoded;
}

export enum ArrivalKind {
  Timer = "timer",
  Effect = "effect",
  EffectFailure = "effectFailure",
}

/**
 * What the host's own work brought, waiting for its turn: a due timer, an Activity's business result, or an Activity's
 * failure for good or unusable answer, for which the kernel has no input, so its step is held for `cause`.
 */
export type Arrival =
  | { readonly kind: ArrivalKind.Timer; readonly key: string; readonly timer: OccurrenceId; readonly deadlineMs: number }
  | { readonly kind: ArrivalKind.Effect; readonly key: string; readonly effect: OccurrenceId; readonly result: ScriptResult }
  | { readonly kind: ArrivalKind.EffectFailure; readonly key: string; readonly cause: Pick<HeldStep, "reason" | "received"> };

/** An arrival the kernel has an input for. */
export type InputArrival = Exclude<Arrival, { readonly kind: ArrivalKind.EffectFailure }>;

/**
 * The index of the queued arrival to apply next. Arrival order is the recorded schedule, except that timers due
 * together fire by deadline: the kernel refuses a firing earlier than its logical clock, so a later deadline applied
 * first would make the host, not the model, drop the earlier one.
 */
export function nextArrival(queue: readonly Arrival[]): number {
  const head = queue[0];
  let earliest = head === undefined ? null : firesAt(head);
  if (earliest === null) return 0;
  let chosen = 0;
  for (const [index, arrival] of queue.entries()) {
    const deadlineMs = firesAt(arrival);
    if (deadlineMs !== null && deadlineMs < earliest) [chosen, earliest] = [index, deadlineMs];
  }
  return chosen;
}

/** The deadline an arrival takes its turn by, `null` for one that takes it as it came. */
function firesAt(arrival: Arrival): number | null {
  switch (arrival.kind) {
    case ArrivalKind.Timer: return arrival.deadlineMs;
    case ArrivalKind.Effect:
    case ArrivalKind.EffectFailure: return null;
  }
  return assertNever(arrival);
}

/** The kernel's status name for an instance that has not ended (`Kernel.InstanceStatus.statusName`). */
export const running = "running";
export const hasEnded = (view: HostView): boolean => view.status !== running;

/**
 * The wait `arrival` is for, if `view` still has it: the Timer at that deadline, or that run of the effect. An arrival
 * whose wait is gone is stale, and only such a one is.
 */
export function awaited(view: HostView, arrival: Pick<Arrival, "key">): WaitView | null {
  return view.openWaits.find((wait) => hostWork(wait)?.key === arrival.key) ?? null;
}

/**
 * When the arrival of `wait`'s work is applied, at the host's instant `atMs` or when the work was due, if that is later:
 * a Timer that fired is due, and so is the run of an effect that answered, whatever the clock reads, since a Workflow's
 * clock may move back while the work is under way. The kernel refuses either before that time.
 */
export function arrivalInstant(wait: WaitView, atMs: number): number {
  return Math.max(hostWork(wait)?.dueMs ?? atMs, atMs);
}

/** The kernel input of `arrival`, whose wait is `wait` (`awaited`), applied at its `arrivalInstant`. */
export function arrivalInput<P, S, I>(port: KernelPort<P, S, I>, arrival: InputArrival, wait: WaitView, atMs: number): I {
  switch (arrival.kind) {
    case ArrivalKind.Timer: return port.timerInput(arrival.timer, arrival.deadlineMs, arrivalInstant(wait, atMs));
    case ArrivalKind.Effect: return port.effectInput(arrival.effect, arrival.result, arrivalInstant(wait, atMs));
  }
  return assertNever(arrival);
}

/** The command identifier of a host-generated input, stable under replay. */
export function arrivalCommandId(arrival: Pick<Arrival, "key">): string {
  return `host:${arrival.key}`;
}

/**
 * Whether a Run told to continue as new may do so: no Activity is under way, since the next Run hears
 * no answer of it, no arrival waits for its turn, and the instance goes on.
 */
export function mayRoll({ activities, arrivals, over }: { readonly activities: number; readonly arrivals: number; readonly over: boolean }): boolean {
  return activities === 0 && arrivals === 0 && !over;
}

/** Temporal's default Event History warn limit (`limit.historyCount.warn`); the server suggests Continue-As-New earlier, at 4,096 Events or 4 MiB by default. */
const historyWarningEvents = 10_240;
/** One Workflow Task (scheduled, started, completed) per activation, and the mark it leaves (`change-mark.ts`). */
const workflowTaskEvents = 4;
/** An Update's accepted and completed events. */
const updateEvents = 2;
/** A timer's started and fired or cancelled events. */
const timerEvents = 2;
/**
 * An Activity's scheduled, started and completed events; for a withdrawn one its cancel request and cancellation instead of the
 * last, and the second mark of the Workflow Task that withdraws it.
 */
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
  | StepRefusal;

/** One input through the kernel. A refusal leaves `before` untouched; the caller keeps it. */
export function applyInput<P, S, I>(port: KernelPort<P, S, I>, program: P, before: S | null, input: I): Applied<S> {
  const result = port.step(program, before, input);
  if (!result.committed) return result;
  return { committed: true, state: result.state, view: port.hostView(program, result.state) };
}

export function assertNever(value: never): never {
  throw new TypeError(`unexpected variant ${JSON.stringify(value)}`);
}
