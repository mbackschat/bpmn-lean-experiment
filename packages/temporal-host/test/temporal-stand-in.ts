/**
 * Temporal in one process, for tests that decide the order of events: the compiled Workflows, Activities and clients run
 * unchanged against this stand-in for the server, the Worker and `@temporalio/workflow`, and a `Scheduler` picks which
 * request, Workflow Task or timer goes next, what is lost and when a Run is told to continue as new. Importing this
 * module makes the compiled host's imports of `@temporalio/workflow` resolve to it; every export is the SDK's own but the
 * functions that need a Workflow context, so one the host starts to use and this module lacks fails outside a Workflow.
 *
 * It states these rules of Temporal Server 1.31.2 and SDK 1.27.0, and nothing else of either:
 *
 * - A Run holds at most ten unfinished Updates, admitted ones included, and the next is refused as RESOURCE_EXHAUSTED
 *   (`service/history/workflow/update/registry.go`, `checkInFlightLimit`; `history.maxInFlightUpdates`). A finished
 *   Update frees its place when its Workflow Task completes.
 * - A client makes a call up to ten times: one refused as RESOURCE_EXHAUSTED, and one whose answer did not arrive
 *   (UNAVAILABLE), which it sends again as it was, the Update ID the client gave it included (`@temporalio/client`
 *   `grpc-retry.js`, `savedSendMessage`; an Activity's connection `sdk-core/crates/client/src/retry.rs`). A start sent
 *   again so is answered with the Run it began, by its request ID (`service/history/api/startworkflow/api.go`).
 * - A repeated Update is known by its ID only to the Run that took it, a closed one included while it is the last or when
 *   the caller names it; the next Run takes it anew (`service/history/api/updateworkflow/api.go`,
 *   `multioperation/api.go`). A rejected one is forgotten.
 * - Everything that reached the server before a Workflow Task is in that task, and a Query is answered after it
 *   (`service/history/api/queryworkflow/api.go`: "The events are treated as coming before the query in time"). So a task
 *   is one move here, and what arrives while it runs is what arrives after it. Only of an Update that is another matter when
 *   the task ends the Run, which then never accepts it: `meets` has one arrive so.
 * - A Query is put to the current Run, a closed one included, in this order (same file): one sent with the condition NOT_OPEN
 *   is rejected with the status of a Run that is closed (lines 91-102), without a Worker; then a closed Run that completed no
 *   Workflow Task answers none, as FAILED_PRECONDITION (lines 115-119, `ErrWorkflowClosedBeforeWorkflowTaskStarted`); then
 *   a Run whose Workflow Task failed until its third attempt answers none, with the same code, one that closed since too
 *   (lines 134-145). The server repeats a task that fails, so one that failed here is at that attempt whenever it is asked.
 * - Such a Run takes no Update either while it runs (`updateworkflow/api.go` 132-145, FAILED_PRECONDITION).
 * - A Worker that cannot run a chain (`breaks`) fails its Workflow Tasks, which then do nothing, and a Query its replay fails
 *   for (`sdk-core/crates/sdk-core/src/worker/workflow/mod.rs`, `handle_activation_failed`) is INVALID_ARGUMENT to the client
 *   (`service/matching/matching_engine.go` 1126-1127, `serviceerror.QueryFailed`), as one its handler throws for or lacks.
 * - An Update is accepted when the Workflow Task that ran its validator completes. One a Run closed before that is not found,
 *   then and later; but a Run that continued as new still finds it, for as long as the server keeps the Run in memory, which is
 *   always here, and answers it RESOURCE_EXHAUSTED each time (`update/abort_reason.go`, `ErrWorkflowClosing`; `update/update.go`,
 *   `abort`, which removes nothing). One it had accepted and not finished keeps the server's own failure. The outcome
 *   of an Update is read by its ID, of the Run that is named, without a Worker (`service/history/api/pollupdate/api.go`).
 * - A Run's Event History is read without a Worker, a closed one's too. Its first Event holds the Run's argument, for the next
 *   Run of a chain the one it was handed, and each Workflow Task that completed leaves an Event of its own.
 * - A Run asked to cancel is told in a Workflow Task, where everything it waits for fails as cancelled; it closes as cancelled
 *   when its Workflow function ends with that failure (`@temporalio/workflow` `internals.js`, `cancelWorkflow`,
 *   `handleWorkflowFailure`).
 * - A Signal is recorded without a Worker, to the Run it names, and refused as not found once that Run closed; one that no
 *   handler takes yet waits for the handler (`service/history/api/signalworkflow/api.go`; `internals.js`, `signalWorkflow`).
 * - A Signal that a Run sends is stored after its Workflow Task, and never once that Run closed: the server drops what it had not
 *   sent by then (`service/history/transfer_queue_active_task_executor.go`, `processSignalExecution`).
 * - In an activation Signals and Updates come before other jobs, in the order they came
 *   (`sdk-core/crates/sdk-core/src/worker/workflow/mod.rs`, `variant_ordinal`, and a stable sort). Each job
 *   runs up to its first `await`; conditions are evaluated after each job and what they wake runs after the last one
 *   (`@temporalio/workflow` `worker-interface.js`, `activate`, `tryUnblockConditions`), so a waiter may wake to a condition
 *   a later job made false again. An activation of nothing but rejected Updates evaluates none (`worker` `vm-shared.js`). None may
 *   read what each Workflow Task refreshes (`lasting-info.ts`).
 *   An Update without a handler at the end of an activation is rejected (`rejectBufferedUpdates`).
 * - A Run keeps the Task Queue it was started on, over Continue-As-New too, and an Activity goes to the queue it names or else
 *   to its Run's. One on a queue no Worker polls waits, without an attempt, until one does (`stopPolling`, `startPolling`).
 * - An Activity runs at least once: an attempt whose answer is lost took its effect and is made again after a backoff. Its
 *   retry options decide on the next attempt (`pauseAfter`), and between two attempts nothing is recorded: its start is an
 *   Event only once it closed. An operator may fail it whatever they say, and once its Run closed it is not tried again.
 *   One with a time in all fails when that is over, whatever its attempt is at (`scheduleToCloseTimeout`).
 *
 * A replay runs no validator and no Query, so each of them here fails its test if it writes anything (`fixtures/written-by.ts`).
 *
 * It models no replay, no Worker cache, no payload limit and no attempt that outlives its own timeout beside the next one.
 * The hosted tests (`*.temporal-test.ts`) meet the server's own behavior.
 */
import { AsyncLocalStorage } from "node:async_hooks";
import { registerHooks } from "node:module";

import {
  ActivityFailure, ApplicationFailure, CancelledFailure, QueryNotRegisteredError, ServiceError, TemporalFailure, WorkflowExecutionAlreadyStartedError,
  TerminatedFailure, TimeoutFailure, WorkflowFailedError, WorkflowNotFoundError, WorkflowUpdateFailedError, defaultPayloadConverter, type Client,
} from "@temporalio/client";
import { MockActivityEnvironment } from "@temporalio/testing";
import { DefaultLogger } from "@temporalio/worker";

import { admittingPort } from "@bpmn-lean/temporal-host/memory-host";
import { currentTransmissions, runIsClosing } from "@bpmn-lean/temporal-host/transmissions";

import type { ProgramVerdict } from "../src/host-contract.ts";
import type { JsonValue } from "../src/port.ts";
import { infoAsRead, lasting } from "./fixtures/lasting-info.ts";
import { overQueryService, type QueryAnswer, type ServedQuery } from "./fixtures/query-service.ts";
import { writesNothing } from "./fixtures/written-by.ts";

export * from "@temporalio/workflow";

const compiledHost = /\/packages\/temporal-host\/dist\/[^/]+\.js$/u;
registerHooks({
  resolve: (specifier, context, next) => specifier === "@temporalio/workflow" && compiledHost.test(context.parentURL ?? "")
    ? { url: import.meta.url, format: "module-typescript", shortCircuit: true } : next(specifier, context),
});

/** What the engine's Worker hands an instance's Run beside its argument (`EngineWorker`), found at once. */
function verdictOf(args: unknown): ProgramVerdict {
  try {
    return { refused: admittingPort.admit(admittingPort.decodeProgram((args as { readonly program: JsonValue }).program)) };
  } catch {
    return { refused: null };
  }
}

/** The server's default `history.maxInFlightUpdates`. */
export const serverPlaces = 10;
/** How many Updates a Run takes in all, finished ones included (`history.maxTotalUpdates`), refused ones forgotten. */
export const serverUpdates = 2_000;
/**
 * When the server suggests to continue as new, by default: at nine tenths of the Updates
 * (`history.maxTotalUpdates.suggestContinueAsNewThreshold`), and by `limit.historyCount` and `limit.historySize`.
 */
const suggested = { updates: 1_800, events: 4_096, bytes: 4_194_304 } as const;
const signalLimitExceeded = "The per-workflow signal limit was exceeded";
/** About what an event takes beside the payload it carries. */
const eventBytes = 200;
/** gRPC's INVALID_ARGUMENT, NOT_FOUND, RESOURCE_EXHAUSTED, FAILED_PRECONDITION and UNAVAILABLE. */
const grpc = { invalidArgument: 3, notFound: 5, resourceExhausted: 8, failedPrecondition: 9, unavailable: 14 } as const;
/** `temporal.api.enums.v1.WorkflowExecutionStatus`, by the SDK's names. */
const statusCodes: Readonly<Record<Run["status"], number>> = { RUNNING: 1, COMPLETED: 2, FAILED: 3, CANCELLED: 4, TERMINATED: 5, CONTINUED_AS_NEW: 6 };
/** How often a client makes one call at most, and how long it waits at first for each reason to repeat it. */
const clientAttempts = 10;
const clientWaits = { refused: 1_000, unanswered: 100 } as const;

/** One thing that can happen next: `actor` is who waits for it, `timer` whether virtual time must pass for it. */
export interface Move {
  readonly actor: string;
  readonly label: string;
  readonly timer: boolean;
}

/** Decides the order of events. A label names one move of a run, and the same one in every run that decided alike before it. */
export interface Scheduler {
  /** The index of the move to make; `open` is in the order the moves came up, a timer last. */
  readonly pick: (open: readonly Move[]) => number;
  /**
   * Whether nobody is left to take the answer that arrives by `move`: the caller's process died or its client gave up, so
   * whoever wants the answer calls anew, an Update without an ID of the host's under another one.
   */
  readonly loses: (move: Move) => boolean;
  /** Whether that answer does not arrive but its client is there still and makes the same call again; without it, never. */
  readonly repeats?: (move: Move) => boolean;
  /** Whether that request is held up on its way while its client hears an error and makes the same call again (`arrive`); without it, never. */
  readonly delays?: (move: Move) => boolean;
  /** Whether the Update `request` reaches the server while the Workflow Task `task` is under way; without it, never. */
  readonly meets?: (request: Move, task: Move) => boolean;
  /** Whether the Workflow Task `task` tells its Run that Continue-As-New is suggested, as it stays told. */
  readonly suggests: (task: Move) => boolean;
}

/** Requests in the order they were made, time only when nothing else can happen, nothing lost and no Run suggested to end. */
export const inOrder: Scheduler = {
  pick: (open) => Math.max(0, open.findIndex(({ timer }) => !timer)),
  loses: () => false,
  suggests: () => false,
};

type Handler = (...args: unknown[]) => unknown;
type Definition = Readonly<{ type: string; name: string }>;
/** What a client may name an Update or a Query by. */
type Named = Definition | string;
const nameOf = (named: Named): string => typeof named === "string" ? named : named.name;
type Activities = Readonly<Record<string, (request: never) => Promise<unknown>>>;
type WorkflowFunction = (args: never, ...given: never[]) => Promise<unknown>;
type Settled = Readonly<{ value: unknown } | { error: unknown }>;
/** What applying a request brought: the answer, or the promise of an Update's. */
type Applied<T> = Readonly<{ outcome: T | Promise<unknown> }>;

/** An Update the server holds: its outcome, once its Workflow Task completed. */
interface Update {
  readonly name: string;
  readonly id: string;
  readonly args: readonly unknown[];
  readonly outcome: Promise<unknown>;
  readonly answer: (outcome: Settled) => void;
  /** Whether a Workflow Task that ran its validator completed. */
  accepted: boolean;
}

type UpdateWithStart = Readonly<{
  args?: readonly unknown[]; updateId?: string;
  startWorkflowOperation: { readonly workflowTypeOrFunc: string; readonly options: Readonly<Record<string, unknown>> };
}>;

/** What a Run is told about itself; a test may set the last three. */
export interface RunInfo {
  readonly workflowId: string;
  readonly runId: string;
  readonly firstExecutionRunId: string;
  readonly taskQueue: string;
  historyLength: number;
  historySize: number;
  continueAsNewSuggested: boolean;
}

interface Job {
  readonly kind: "signal" | "update" | "other";
  readonly apply: () => void;
}

/** One Workflow Run. */
export interface Run {
  readonly info: RunInfo;
  readonly type: string;
  readonly args: unknown;
  memo: unknown;
  /** The identifier of the client's request that began it, `null` for the next Run of a chain. */
  readonly requestId: string | null;
  /** Its place among the Runs of its Workflow ID, from 1. */
  readonly ordinal: number;
  readonly startedMs: number;
  /** The Run it continued, empty for one that continued none, as the server writes it. */
  readonly continues: string;
  status: "RUNNING" | "COMPLETED" | "FAILED" | "CANCELLED" | "TERMINATED" | "CONTINUED_AS_NEW";
  /** The result or the failure it closed with. */
  closed: Settled | null;
  /** The error a Workflow Task failed with, which the server repeats without end: the Run stands still. */
  taskFailure: unknown;
  /** The names of the Updates that hold a place, in the order admitted. */
  readonly unfinished: string[];
  readonly handlers: Map<string, Readonly<{ run: Handler; validator: Handler | undefined }>>;
  readonly conditions: Set<Readonly<{ holds: () => boolean; resolve: () => void }>>;
  /** What fails everything it waits for once it is cancelled, `null` from then on. */
  cancels: Set<() => void> | null;
  readonly updates: Map<string, Update>;
  readonly jobs: Job[];
  buffered: Update[];
  /** The Signals no handler took yet, by their names. */
  signals: (readonly [name: string, args: readonly unknown[]])[];
  /** Every Signal the server recorded, in order, and whether a Workflow Task that completed took it. */
  readonly signaled: { readonly name: string; readonly args: readonly unknown[]; heard: boolean }[];
  /** What the Workflow Task under way sends when it completes. */
  commands: (() => void)[];
  finished: (() => void)[];
  readonly end: { continued: ContinuedAsNew | null };
  running: number;
  /** How often the Workflow Task under way made it wait. */
  waits: number;
  begun: boolean;
  /** The Activities it scheduled, in order, each with its arguments and its Task Queue. */
  readonly scheduled: (readonly [string, readonly unknown[], string])[];
  /** What fails each of its Activities that did not close yet, by the name. */
  readonly pending: Set<Readonly<{ name: string; left: () => unknown; fail: (cause: ApplicationFailure) => void; complete: (answer: unknown) => void }>>;
  /** Whether it completed a Workflow Task. */
  tasked: boolean;
  /** Whether the Workflow Task under way is a step that leaves a mark (`change-mark.ts`), which this SDK's stand-in writes itself. */
  stepped: boolean;
  /** The mark of its last step, which the next Run of its chain does not begin with. */
  mark: number | null;
  checks: boolean;
  now: number;
  /** The Queries compared since its last Workflow Task (`written-by.ts`): until the next one each does the same again. `null` while one runs. */
  compared: Set<string> | null;
}

/** Thrown by `continueAsNew`, as the SDK throws its own. */
class ContinuedAsNew extends Error {
  readonly args: unknown;
  constructor(args: unknown) {
    super("continued as new");
    this.args = args;
  }
}

/** Takes the worker's warning that an attempt failed, which a lost answer makes ordinary here. */
const silent = new DefaultLogger("ERROR", () => undefined);

/** Who acts: a Run's code, or the client or Activity attempt named `actor`. */
interface Context {
  readonly temporal: TemporalStandIn;
  readonly run: Run | null;
  readonly actor: string;
  readonly scope: CancellationScope | null;
  /** The Update whose validator or handler runs. */
  readonly update?: Readonly<{ id: string; name: string }>;
}
const acting = new AsyncLocalStorage<Context>();
const inWorkflow = (): Context & { readonly run: Run } => {
  const context = acting.getStore();
  if (context === undefined || context.run === null) throw new Error("no Workflow runs here");
  return context as Context & { readonly run: Run };
};

const copy = <T>(value: T): T => value === undefined ? value : JSON.parse(JSON.stringify(value)) as T;
const sizeOf = (value: unknown): number => value === undefined ? 0 : JSON.stringify(value).length;
/** Counts what the server records of `run`. */
const record = (run: Run, events: number, payload: number): void => {
  run.info.historyLength += events;
  run.info.historySize += events * eventBytes + payload;
};
/** Lets every promise that can go on do so. */
const drained = (): Promise<void> => new Promise((resolve) => setImmediate(resolve));
const serviceError = (message: string, code: number, details: readonly Uint8Array[] = []): ServiceError =>
  new ServiceError(message, { cause: Object.assign(new Error(message), { code, details: message,
    metadata: { get: (key: string) => key === "grpc-status-details-bin" ? details : [] } }) });

/** The value of `grpc-status-details-bin` for the status `code` with the failure `name`. */
export const detailOf = (code: number, name: string, value: Uint8Array): Uint8Array => {
  const field = (number: number, content: Uint8Array): Uint8Array => Buffer.concat([Buffer.of(number << 3 | 2, content.length), content]);
  const type = field(1, Buffer.from(`type.googleapis.com/temporal.api.errordetails.v1.${name}`));
  return Buffer.concat([Buffer.of(8, code), field(3, value.length === 0 ? type : Buffer.concat([type, field(2, value)]))]);
};

/** What the server answers an Update of a Run that continued as new without accepting it (`ErrWorkflowClosing`). */
const closing = (): ServiceError => serviceError("workflow operation can not be applied because workflow is closing", grpc.resourceExhausted,
  [detailOf(grpc.resourceExhausted, "ResourceExhaustedFailure", Uint8Array.of(8, 5, 16, 1))]);

/** Whether the client repeats no request that brought `error` (`@temporalio/client` `grpc-retry.js`, `retryableCodes`). */
const isFinal = (error: ServiceError): boolean => {
  const code = codeOf(error);
  return code === grpc.failedPrecondition || code === grpc.invalidArgument;
};
const codeOf = (error: ServiceError): number | undefined => (error.cause as { readonly code?: number } | undefined)?.code;

// Code under a stand-in reads its clock and waits by it: a Run at its activation's time, a client or an Activity at the server's.
const real = { now: Date.now, setTimeout: globalThis.setTimeout, clearTimeout: globalThis.clearTimeout, random: Math.random };
Date.now = () => {
  const context = acting.getStore();
  return context === undefined ? real.now.call(Date) : context.run?.now ?? context.temporal.read();
};
Math.random = () => acting.getStore() === undefined ? real.random.call(Math) : 0.5;
globalThis.setTimeout = ((callback: (...args: unknown[]) => void, ms: number, ...args: unknown[]) => {
  const context = acting.getStore();
  if (context === undefined || context.run !== null) return real.setTimeout(callback, ms, ...args);
  const timer = { withdraw: context.temporal.after(ms, context.actor, `${context.actor} waited`, () => { callback(...args); }), unref: () => timer };
  return timer;
}) as unknown as typeof globalThis.setTimeout;
globalThis.clearTimeout = ((timer: ReturnType<typeof real.setTimeout> | { readonly withdraw: () => void } | undefined) => {
  if (typeof timer === "object" && "withdraw" in timer) timer.withdraw();
  else real.clearTimeout(timer);
}) as typeof globalThis.clearTimeout;

export interface StandInOptions {
  /** The Workflow functions by type. */
  readonly workflows: Readonly<Record<string, WorkflowFunction>>;
  readonly activities: Activities;
  /** The verdict of the Worker on an instance's program, the kernel's own without it. */
  readonly verdict?: () => ProgramVerdict;
  /** The Activity that judges a program to be registered, the kernel's own admission without it: its process would answer in no order the scheduler knows. */
  readonly judges?: (request: { readonly program: JsonValue }) => Promise<ProgramVerdict>;
  readonly scheduler?: Scheduler;
  /** A short name for a Workflow ID in labels; its type and arguments tell one from another. */
  readonly nameOf?: (type: string, workflowId: string, args: unknown) => string | null;
  readonly now?: number;
  /** The time Workflows, Activities and clients read, instead of the server's `now`: a test's own logical clock. */
  readonly clock?: () => number;
  /** How many Signals the server takes in one Run, 10,000 by default (`history.maximumSignalsPerExecution`). */
  readonly signalsOfARun?: number;
  /** The turn of its Worker that a Workflow Task waits for; what comes for the Run meanwhile is done in the same one. Without it each is done at once. */
  readonly turnOf?: (workflowId: string, type: string) => Promise<void>;
  /** Told what every request brought, by its label without a number, before its answer can be lost. */
  readonly heard?: (request: string, value: unknown) => void;
}

type Span = number | `${number}${"ms" | "s" | "m"}`;
const milliseconds = (span: Span): number => {
  if (typeof span === "number") return span;
  const [, count, unit] = /^(\d+)(ms|s|m)$/u.exec(span) ?? [];
  if (unit === undefined) throw new Error(`the stand-in reads no time ${span}`);
  return Number(count) * { ms: 1, s: 1_000, m: 60_000 }[unit as "ms" | "s" | "m"];
};
type Retry = Readonly<{ initialInterval?: Span; backoffCoefficient?: number; maximumInterval?: Span; maximumAttempts?: number; nonRetryableErrorTypes?: readonly string[] }>;
type Timed = Readonly<{ startToCloseTimeout: Span; scheduleToCloseTimeout?: Span; scheduleToStartTimeout?: Span; taskQueue?: string; retry?: Retry }>;

/**
 * The pause after the attempt `attempt` failed with `error`, `null` for an answer that was lost, or why there is no next one.
 * The server decides that; SDK 1.27.0 states the same rule for the attempts it decides itself (`@temporalio/core-bridge`,
 * `sdk-core/crates/sdk-core/src/retry_logic.rs`, `should_retry`), and what it makes of an error that is no
 * `ApplicationFailure` (`@temporalio/common` `failure.js`, `ensureApplicationFailure`).
 */
function pauseAfter(attempt: number, error: unknown, { initialInterval = "1s", backoffCoefficient = 2, maximumInterval, maximumAttempts = 0, nonRetryableErrorTypes = [] }: Retry): number | "NON_RETRYABLE_FAILURE" | "MAXIMUM_ATTEMPTS_REACHED" {
  if (maximumAttempts > 0 && attempt >= maximumAttempts) return "MAXIMUM_ATTEMPTS_REACHED";
  const failure = error instanceof ApplicationFailure ? error : null;
  const type = failure === null ? (error as Error | null)?.constructor.name : failure.type;
  if (failure?.nonRetryable === true || nonRetryableErrorTypes.some((named) => named.toLowerCase() === type?.toLowerCase())) return "NON_RETRYABLE_FAILURE";
  if (failure?.nextRetryDelay != null) return milliseconds(failure.nextRetryDelay as Span);
  const first = milliseconds(initialInterval);
  return Math.min(maximumInterval === undefined ? 100 * first : milliseconds(maximumInterval), first * backoffCoefficient ** (attempt - 1));
}

/** How often one Workflow Task may wake its Run or make it wait anew; one that goes on for ever fails with this in its error. */
const wakesOfATask = 10_000;

/** Ends a client's wait for a result. */
const waitsUntil = new AsyncLocalStorage<AbortSignal>();

/** The server, its Worker and its clients. */
export class TemporalStandIn {
  now: number;
  /** Every Run by Workflow ID, the current one last. */
  readonly executions = new Map<string, Run[]>();
  /** What the Workflows logged. */
  readonly logged: { readonly message: string; readonly attributes: Readonly<Record<string, unknown>> }[] = [];
  /** The labels of the moves made, in order, and what they brought about. */
  readonly history: string[] = [];
  private readonly moves: (Move & { readonly make: () => void | Promise<void> })[] = [];
  private timers: { readonly at: number; readonly move: Move; readonly make: () => void }[] = [];
  /** The requests `delays` holds up. */
  private onTheWay: { readonly actor: string; readonly label: string; readonly make: () => Promise<void> }[] = [];
  private readonly counted = new Map<string, number>();
  private readonly names = new Map<string, string>();
  /** What the Worker fails every activation of a chain with that it cannot run, by Workflow ID. */
  private readonly broken = new Map<string, Error>();
  /** The typed detail with which the service says that it holds no such Workflow. */
  private missing: readonly Uint8Array[] = [detailOf(grpc.notFound, "NotFoundFailure", new Uint8Array())];
  /** The Runs whose Workflow Task waits for a turn of its Worker. */
  private readonly inLine = new Set<Run>();
  /** What waits on each Task Queue no Worker polls. */
  private readonly unpolled = new Map<string, (() => void)[]>();
  private readonly options: StandInOptions;
  private readonly scheduler: Scheduler;
  private ordinal = 0;

  constructor(options: StandInOptions) {
    this.options = options;
    this.scheduler = options.scheduler ?? inOrder;
    this.now = options.now ?? 1_000_000;
  }

  /** The current Run of `workflowId`. */
  run(workflowId: string): Run | undefined {
    return this.executions.get(workflowId)?.at(-1);
  }

  /** The time that is read now, which a Run keeps for a whole activation. */
  read(): number {
    return this.options.clock?.() ?? this.now;
  }

  /** What `workflowId`'s Query handler answers now, no move made and no task run for it; `undefined` before its first task. */
  peek(workflowId: string, query: string, ...args: readonly unknown[]): unknown {
    const run = this.run(workflowId);
    return run === undefined ? undefined
      : copy(acting.run({ temporal: this, run, actor: workflowId, scope: null }, () => this.answered(run, query, args)));
  }

  /** Whether the move `label` can be made and was not yet. */
  waits(label: string): boolean {
    return this.moves.some((move) => move.label === label);
  }

  /** Lets the requests held up on their way arrive, whose answers nobody waits for. */
  arrive(): void {
    for (const { actor, label, make } of this.onTheWay.splice(0)) this.move(actor, label, make);
  }

  /** The acting client's turn to begin something: a move of its own. */
  turn(label: string): Promise<void> {
    return new Promise((begin) => { this.move(this.actor(), label, () => { begin(); }); });
  }

  /** Makes moves until `reached` holds or nothing is left to do, time included unless `patient` is false; whether `reached` holds. */
  async settle(reached: () => boolean = () => false, { patient = true, limit = 50_000 } = {}): Promise<boolean> {
    for (let made = 0; ; made += 1) {
      await drained();
      if (reached()) return true;
      const timer = patient ? this.earliest() : null;
      const open: readonly Move[] = timer === null ? this.moves : [...this.moves, timer.move];
      if (open.length === 0) return false;
      if (made === limit) throw new Error(`the stand-in made ${String(limit)} moves and is not settled`);
      const index = this.scheduler.pick(open);
      if (index === this.moves.length && timer !== null) {
        this.timers = this.timers.filter((held) => held !== timer);
        this.now = Math.max(this.now, timer.at);
        this.history.push(timer.move.label);
        timer.make();
        continue;
      }
      const [move] = this.moves.splice(index, 1);
      if (move === undefined) throw new Error(`the scheduler picked move ${String(index)} of ${String(open.length)}`);
      this.history.push(move.label);
      await move.make();
    }
  }

  /** Runs `work` as the client `actor` and answers a promise that `settle` brings to its end. */
  as<T>(actor: string, work: () => Promise<T>): Promise<T> {
    return acting.run({ temporal: this, run: null, actor, scope: null }, work);
  }

  /** `make` once `ms` of the server's time have passed, never before an earlier timer. */
  after(ms: number, actor: string, label: string, make: () => void): () => void {
    const timer = { at: this.now + Math.max(1, ms), move: { actor, label: this.once(label), timer: true }, make };
    this.timers.push(timer);
    return () => { this.timers = this.timers.filter((held) => held !== timer); };
  }

  /** How many durable timers of the Workflow `id` wait for their time. */
  sleeping(id: string): number {
    return this.timers.filter(({ move }) => move.actor === `timer of ${this.name(id)}`).length;
  }

  /** A client of this server. A call is a request and an answer, each a move of the acting client or Activity attempt. */
  client(): Client {
    const handle = (workflowId: string, runId?: string) => ({
      workflowId,
      query: async (definition: Named, ...args: unknown[]) => {
        const answer = await this.queried({ workflowId, runId, name: nameOf(definition), args, rejectsClosed: false }).catch((error: unknown): never => {
          // The SDK's client drops the cause (`_queryWorkflowHandler`).
          throw error instanceof ServiceError && codeOf(error) === grpc.invalidArgument ? new QueryNotRegisteredError(error.message, grpc.invalidArgument) : error;
        });
        if ("rejected" in answer) throw new Error("a Query without a condition was rejected");
        return answer.answered;
      },
      executeUpdate: (definition: Named, { args = [], updateId = this.fresh("update") }: { readonly args?: readonly unknown[]; readonly updateId?: string }) =>
        this.exchange(`${nameOf(definition)} ${this.name(workflowId)}`, () => {
          return { outcome: this.admit(this.known(workflowId, runId), nameOf(definition), args, updateId) };
        }),
      /** As `startUpdateWithStart` below, one call with the wait for the outcome. */
      startUpdate: async (definition: Named, { args = [], updateId = this.fresh("update") }: { readonly args?: readonly unknown[]; readonly updateId?: string }) => {
        const settled = await this.exchange(`${nameOf(definition)} ${this.name(workflowId)}`, () =>
          ({ outcome: this.admit(this.known(workflowId, runId), nameOf(definition), args, updateId) }))
          .then((value) => ({ value }), (error: unknown) => ({ error }));
        if ("error" in settled && !(settled.error instanceof WorkflowUpdateFailedError)) throw settled.error;
        return { updateId, workflowId, result: async () => {
          if ("error" in settled) throw settled.error;
          return settled.value;
        } };
      },
      getUpdateHandle: (updateId: string) => ({ result: () => this.exchange(`outcome of an Update of ${this.name(workflowId)}`, () => {
        const update = this.known(workflowId, runId).updates.get(updateId);
        if (update === undefined) throw new WorkflowNotFoundError(`update "${updateId}" not found`, workflowId, runId);
        return { outcome: update.outcome };
      }) }),
      signal: (definition: Named, ...args: unknown[]) => this.exchange(`${nameOf(definition)} ${this.name(workflowId)}`, () => {
        this.signal(this.known(workflowId, runId), nameOf(definition), args);
        return { outcome: undefined };
      }),
      describe: () => this.exchange(`describe ${this.name(workflowId)}`, () => {
        const run = this.known(workflowId, runId);
        return { outcome: { workflowId, type: run.type, taskQueue: run.info.taskQueue, status: { name: run.status, code: statusCodes[run.status] },
          memo: run.mark === null ? run.memo : { ...run.memo as object, changeMark: run.mark }, searchAttributes: {}, runId: run.info.runId,
          raw: { workflowExecutionInfo: { firstRunId: run.info.firstExecutionRunId } } } };
      }),
      result: async () => {
        for (;;) {
          waitsUntil.getStore()?.throwIfAborted();
          const closed = await this.exchange(`result ${this.name(workflowId)}`, () => ({ outcome: this.known(workflowId, runId).closed }));
          if (closed !== null) {
            if ("error" in closed) throw closed.error;
            return copy(closed.value);
          }
          await new Promise<void>((resolve) => { this.after(1_000, this.actor(), `${this.actor()} waited`, resolve); });
        }
      },
    });
    /** The client's wait for the outcome of an accepted Update is one call with the request here, `waitForStage` or not. */
    const startUpdate = async (definition: Definition, { args = [], updateId = this.fresh("update"), startWorkflowOperation }: UpdateWithStart) => {
      const { workflowTypeOrFunc: type, options } = startWorkflowOperation;
      const requestId = this.fresh("request");
      let run: Run | undefined;
      const settled = await this.exchange(`${definition.name} ${this.begun(type, options)}`, () => {
        run = this.begin(type, options, updateId, requestId);
        return { outcome: this.admit(run, definition.name, args, updateId) };
      }).then((value) => ({ value }), (error: unknown) => ({ error }));
      if ("error" in settled && !(settled.error instanceof WorkflowUpdateFailedError)) throw settled.error;
      return { updateId, workflowId: run?.info.workflowId, workflowRunId: run?.info.runId, result: async () => {
        if ("error" in settled) throw settled.error;
        return settled.value;
      } };
    };
    const workflow = overQueryService({
      getHandle: handle,
      start: (type: string, options: Readonly<Record<string, unknown>>, requestId = this.fresh("request")) => this.exchange(`start ${this.begun(type, options)}`, () => {
        const { info: { workflowId, runId } } = this.begin(type, options, null, requestId);
        return { outcome: { workflowId, firstExecutionRunId: runId } };
      }),
      signalWithStart: (type: string, options: Readonly<Record<string, unknown>>) => this.exchange(`signal or start ${this.begun(type, options)}`, () => {
        const run = this.begin(type, options, null);
        this.signal(run, nameOf(options["signal"] as Named), options["signalArgs"] as readonly unknown[]);
        return { outcome: undefined };
      }),
      startUpdateWithStart: startUpdate,
      executeUpdateWithStart: async (definition: Definition, options: UpdateWithStart) => (await startUpdate(definition, options)).result(),
    }, (query) => this.queried(query));
    interface PollRequest { readonly updateRef: { readonly workflowExecution: { readonly workflowId: string; readonly runId: string }; readonly updateId: string } }
    interface HistoryRequest { readonly execution: { readonly workflowId: string; readonly runId: string | null }; readonly nextPageToken: Uint8Array | null }
    const payloads = (values: readonly unknown[]) => ({ payloads: values.map((value) => defaultPayloadConverter.toPayload(value)) });
    const notFound = (): Error => Object.assign(new Error("workflow not found"), { code: grpc.notFound, details: "workflow not found",
      metadata: { get: () => this.missing } });
    /**
     * The Events of a Run that a reader of its history looks for, in order, but that all its Workflow Tasks which completed are two:
     * the first, and one behind every Signal that one of them took.
     */
    const eventsOf = ({ workflowId, runId }: HistoryRequest["execution"]): readonly object[] => {
      // The server takes an empty Run ID for the current Run (Temporal 1.31.2, service/history/api/get_workflow_util.go).
      const run = runId === null || runId === "" ? this.run(workflowId) : this.executions.get(workflowId)?.find(({ info }) => info.runId === runId);
      if (run === undefined) throw notFound();
      const started = { workflowExecutionStartedEventAttributes: { input: payloads([run.args]), continuedExecutionRunId: run.continues } };
      const signaled = (heard: boolean) => run.signaled.filter((signal) => signal.heard === heard).map(({ name: signalName, args }) =>
        ({ workflowExecutionSignaledEventAttributes: { signalName, input: payloads(args) } }));
      if (!run.tasked) return [started, ...signaled(false)];
      const scheduled = run.scheduled.map(([name, args, taskQueue]) => ({ activityTaskScheduledEventAttributes: { activityType: { name }, taskQueue: { name: taskQueue }, input: payloads(args) } }));
      const completed = run.closed !== null && "value" in run.closed ? [{ workflowExecutionCompletedEventAttributes: { result: payloads([run.closed.value]) } }] : [];
      const taskCompleted = { workflowTaskCompletedEventAttributes: {} };
      return [started, taskCompleted, ...scheduled, ...signaled(true), taskCompleted, ...signaled(false), ...completed];
    };
    // The service itself throws the call's own error, which the SDK's handles turn into theirs.
    const workflowService = {
      describeWorkflowExecution: ({ execution: { workflowId } }: Pick<HistoryRequest, "execution">) => this.exchange(`describe ${this.name(workflowId)}`, () => {
        const run = this.run(workflowId);
        if (run === undefined) throw notFound();
        const { info: { firstExecutionRunId: firstRunId, historyLength }, startedMs } = run;
        const long = (value: number) => ({ toNumber: () => value });
        return { outcome: { workflowExecutionInfo: { status: statusCodes[run.status], execution: { workflowId, runId: run.info.runId }, firstRunId, historyLength: long(historyLength),
          startTime: { seconds: long(Math.floor(startedMs / 1_000)), nanos: startedMs % 1_000 * 1_000_000 } },
        pendingActivities: [...run.pending].map(({ name, left }) => ({ activityType: { name }, heartbeatDetails: left() === undefined ? null : payloads([left()]) })) } };
      }),
      pollWorkflowExecutionUpdate: ({ updateRef: { workflowExecution: { workflowId, runId }, updateId } }: PollRequest) => this.exchange(`poll of an Update of ${this.name(workflowId)}`, () => {
        if (this.executions.get(workflowId)?.find(({ info }) => info.runId === runId)?.updates.has(updateId) !== true) throw notFound();
        return { outcome: {} };
      }),
      getWorkflowExecutionHistory: ({ execution }: HistoryRequest) => this.exchange(`history of ${this.name(execution.workflowId)}`, () =>
        ({ outcome: { history: { events: eventsOf(execution) }, nextPageToken: null } })),
      getWorkflowExecutionHistoryReverse: ({ execution, nextPageToken }: HistoryRequest) => this.exchange(`history of ${this.name(execution.workflowId)} from its end`, () => {
        const events = eventsOf(execution).toReversed();
        const from = nextPageToken?.[0] ?? 0;
        return { outcome: { history: { events: events.slice(from, from + 1) }, nextPageToken: from + 1 < events.length ? Uint8Array.of(from + 1) : null } };
      }),
      describeNamespace: async () => ({ config: { workflowExecutionRetentionTtl: null } }),
    };
    return {
      workflow, workflowService, withAbortSignal: (signal: AbortSignal, call: () => Promise<unknown>) => waitsUntil.run(signal, call), withDeadline: (_until: number, call: () => Promise<unknown>) => call(),
      options: { namespace: "default", loadedDataConverter: { payloadConverter: defaultPayloadConverter, payloadCodecs: [] } },
    } as unknown as Client;
  }

  /** The server's answer to a Query, by the rules above. */
  private queried({ workflowId, runId, name, args, rejectsClosed }: ServedQuery): Promise<QueryAnswer> {
    return this.exchange(`${name}? ${this.name(workflowId)}`, async (): Promise<{ readonly outcome: QueryAnswer }> => {
      const run = this.known(workflowId, runId);
      if (run.status !== "RUNNING") {
        if (rejectsClosed) return { outcome: { rejected: statusCodes[run.status] } };
        if (!run.tasked) throw serviceError("Workflow execution closed before WorkflowTaskStarted event", grpc.failedPrecondition);
      } else if (run.jobs.length > 0 || !run.begun) await this.activate(run);
      if (run.taskFailure !== null) throw serviceError("Unable to query workflow due to Workflow Task in failed state.", grpc.failedPrecondition);
      const broken = this.broken.get(workflowId);
      if (broken !== undefined) throw serviceError(broken.message, grpc.invalidArgument);
      const handler = run.handlers.get(name);
      if (handler === undefined) throw new Error(`${run.type} has no ${name} handler`);
      return { outcome: { answered: copy(acting.run({ temporal: this, run, actor: workflowId, scope: null }, () => this.answered(run, name, copy(args)))) } };
    });
  }

  private answered(run: Run, query: string, args: readonly unknown[]): unknown {
    const handler = run.handlers.get(query)?.run;
    if (handler === undefined) return undefined;
    // All that a handler reads beside the Run's own state, which a test may set.
    const again = JSON.stringify([query, args, run.info]);
    if (run.compared?.has(again) === true) return handler(...args);
    run.compared?.add(again);
    return writesNothing(`the Query ${query}`, handler, () => handler(...args));
  }

  /** Starts a Run as a client's request does, without the move a client's request is. */
  begin(type: string, options: Readonly<Record<string, unknown>>, updateId: string | null, requestId = this.fresh("request")): Run {
    const workflowId = options["workflowId"] as string;
    this.begun(type, options);
    const held = this.run(workflowId);
    if (held !== undefined) {
      if (held.requestId === requestId || (updateId !== null && held.updates.has(updateId))) return held;
      if (held.status === "RUNNING" && options["workflowIdConflictPolicy"] === "USE_EXISTING") return held;
      const policy = options["workflowIdReusePolicy"];
      if (held.status === "RUNNING" || policy === "REJECT_DUPLICATE" || (policy === "ALLOW_DUPLICATE_FAILED_ONLY" && held.status === "COMPLETED")) {
        throw new WorkflowExecutionAlreadyStartedError("Workflow execution already started", workflowId, type);
      }
    }
    return this.open(workflowId, type, (options["args"] as readonly unknown[])[0], copy(options["memo"]), requestId, options["taskQueue"] as string);
  }

  /** Records a Signal of `run` as a client's request does, without the move a client's request is. */
  signal(run: Run, name: string, args: readonly unknown[] = []): void {
    if (run.status !== "RUNNING") throw new WorkflowNotFoundError("workflow execution already completed", run.info.workflowId, run.info.runId);
    if (run.signaled.length >= (this.options.signalsOfARun ?? 10_000)) throw new Error(signalLimitExceeded);
    const given = copy(args);
    record(run, 1, sizeOf(given));
    const recorded = { name, args: given, heard: false };
    run.signaled.push(recorded);
    this.enqueue(run, { kind: "signal", apply: () => {
      run.finished.push(() => { recorded.heard = true; });
      const handler = run.handlers.get(name);
      if (handler === undefined) run.signals.push([name, given]);
      else this.hear(run, handler.run, given);
    } });
  }

  /** The SDK's `signalWorkflow`: `allHandlersFinished` counts the handler of a Signal too, until all that it awaits is there. */
  hear(run: Run, handler: Handler, args: readonly unknown[]): void {
    run.running += 1;
    void (async () => handler(...args))().catch((error: unknown) => { run.taskFailure = error; }).finally(() => { run.running -= 1; });
  }

  /** Ends the current Run of `workflowId` as an operator does, whatever it is at; one that closed is not found. */
  terminate(workflowId: string): void {
    const run = this.known(workflowId);
    if (run.status !== "RUNNING") throw new WorkflowNotFoundError("workflow execution already completed", workflowId, undefined);
    run.status = "TERMINATED";
    run.closed = { error: new WorkflowFailedError("Workflow execution terminated", new TerminatedFailure("terminated"), "NON_RETRYABLE_FAILURE") };
    this.history.push(`  terminated: ${this.name(workflowId)}`);
    this.endUpdates(run);
  }

  /**
   * Lets the Run of `workflowId` that was terminated go on where it stood. A Reset to its last Workflow Task begins another Run
   * instead, under the same first one, which replays what this one keeps in memory: the hosted tests make a real one.
   */
  reset(workflowId: string): void {
    const run = this.known(workflowId);
    if (run.status !== "TERMINATED") throw new Error(`${workflowId} was not terminated`);
    run.status = "RUNNING";
    run.closed = null;
  }

  /** The server knows nothing of `workflowId` any more, as once its retention passed, until what this returns puts it back. */
  remove(workflowId: string): () => void {
    this.known(workflowId);
    const runs = this.executions.get(workflowId)!;
    this.executions.delete(workflowId);
    return () => { this.executions.set(workflowId, runs); };
  }

  /** The server removed the Run of `workflowId` with the place `ordinal`, a closed one, as each once its own retention passed. */
  removeRun(workflowId: string, ordinal: number): void {
    this.executions.set(workflowId, this.executions.get(workflowId)!.filter((run) => run.ordinal !== ordinal));
  }

  /** From now on a not-found of the service itself comes with `details`, as from something in between, which sends none. */
  says(details: readonly Uint8Array[]): void {
    this.missing = details;
  }

  /** From now on the Worker cannot run the chain `workflowId`, as one whose new code does not replay its history. */
  breaks(workflowId: string): void {
    this.broken.set(workflowId, new Error("the Worker cannot run the chain"));
  }

  /** From now on the Worker runs the chain again, whose Workflow Task that failed the server repeats. */
  mends(workflowId: string): void {
    const broken = this.broken.get(workflowId);
    this.broken.delete(workflowId);
    const run = this.run(workflowId);
    if (run === undefined || run.taskFailure !== broken) return;
    run.taskFailure = null;
    this.schedule(run);
  }

  /** Asks the current Run of `workflowId` to cancel, as an operator does. */
  cancel(workflowId: string): void {
    const run = this.known(workflowId);
    this.enqueue(run, { kind: "other", apply: () => {
      const cancels = run.cancels ?? new Set();
      run.cancels = null;
      for (const cancel of cancels) cancel();
    } });
  }

  /** `workflowId`'s name in labels. */
  name(workflowId: string): string {
    return this.names.get(workflowId) ?? workflowId;
  }

  private actor(): string {
    return acting.getStore()?.actor ?? "a client";
  }

  /** `label`, numbered from its second use on, so each names one event. */
  private once(label: string): string {
    const count = (this.counted.get(label) ?? 0) + 1;
    this.counted.set(label, count);
    return count === 1 ? label : `${label} #${String(count)}`;
  }

  private earliest() {
    return this.timers.reduce<(typeof this.timers)[number] | null>((least, timer) => least === null || timer.at < least.at ? timer : least, null);
  }

  /** `make` is told the move, its label numbered. */
  private move(actor: string, label: string, make: (move: Move) => void | Promise<void>): void {
    const move = { actor, label: this.once(label), timer: false };
    this.moves.push({ ...move, make: () => make(move) });
  }

  /**
   * A request `label` of the acting client, applied by `apply` when it arrives, and its answer, which may be lost. An
   * Update's outcome may still be open when its request was applied; other moves go on meanwhile. The client's connection
   * records the transmissions of its call as a deployment's does (`transmissions.ts`).
   */
  private async exchange<T>(label: string, apply: () => Applied<T> | Promise<Applied<T>>): Promise<T> {
    const actor = this.actor();
    const transmissions = currentTransmissions();
    transmissions?.seen();
    for (let attempt = 1; ; attempt += 1) {
      const applied = await new Promise<{ readonly settled: Promise<Settled> } | null>((resolve) => {
        this.move(actor, label, async (move) => {
          if (attempt < clientAttempts && this.scheduler.delays?.(move) === true) {
            this.history.push(`  held up: ${move.label}`);
            this.onTheWay.push({ actor, label: `late ${move.label}`, make: async () => { await apply(); } });
            return resolve(null);
          }
          try {
            const { outcome } = await apply();
            resolve({ settled: Promise.resolve(outcome).then((value) => ({ value }), (error: unknown) => ({ error })) });
          } catch (error) {
            resolve({ settled: Promise.resolve({ error }) });
          }
        });
      });
      if (applied === null) {
        transmissions?.unanswered();
        await this.backoff(actor, clientWaits.unanswered, attempt);
        continue;
      }
      const settled = await applied.settled;
      const decided = transmissions !== undefined && "error" in settled && runIsClosing(settled.error);
      if ("error" in settled && settled.error instanceof ServiceError && !isFinal(settled.error) && !decided && attempt < clientAttempts) {
        if (codeOf(settled.error) !== grpc.resourceExhausted) transmissions?.unanswered();
        await this.backoff(actor, clientWaits.refused, attempt);
        continue;
      }
      if ("value" in settled) this.options.heard?.(label, settled.value);
      const answered = `answer of ${label}`;
      const arrives = await new Promise<boolean>((resolve, reject) => {
        this.move(actor, answered, (move) => {
          if (!this.scheduler.loses(move)) {
            const repeats = attempt < clientAttempts && this.scheduler.repeats?.(move) === true;
            if (repeats) this.history.push(`  repeated: ${move.label}`);
            return resolve(!repeats);
          }
          this.history.push(`  lost: ${move.label}`);
          reject(serviceError(`the ${answered} was lost`, grpc.unavailable));
        });
      });
      if (!arrives) {
        transmissions?.unanswered();
        await this.backoff(actor, clientWaits.unanswered, attempt);
        continue;
      }
      if ("error" in settled) throw settled.error;
      return settled.value as T;
    }
  }

  /** What a client waits before it makes a call again after `attempt` of them. */
  private backoff(actor: string, initialMs: number, attempt: number): Promise<void> {
    return new Promise((again) => { this.after(Math.min(5_000, initialMs * 1.7 ** attempt), actor, `${actor} waited`, again); });
  }

  /** The current Run of `workflowId`, or the one `runId` names. */
  private known(workflowId: string, runId?: string): Run {
    const run = runId === undefined ? this.run(workflowId) : this.executions.get(workflowId)?.find(({ info }) => info.runId === runId);
    if (run === undefined) throw new WorkflowNotFoundError("workflow not found", workflowId, undefined);
    return run;
  }

  private begun(type: string, options: Readonly<Record<string, unknown>>): string {
    const workflowId = options["workflowId"] as string;
    if (!this.names.has(workflowId)) {
      const name = this.options.nameOf?.(type, workflowId, (options["args"] as readonly unknown[])[0]);
      if (name !== undefined && name !== null) this.names.set(workflowId, name);
    }
    return this.name(workflowId);
  }

  /** An identifier no request had before, which its client keeps when it makes the call again. */
  private fresh(what: string): string {
    this.ordinal += 1;
    return `${what}-${String(this.ordinal)}`;
  }

  private open(workflowId: string, type: string, args: unknown, memo: unknown, requestId: string | null, taskQueue: string, first: string | null = null): Run {
    const runs = this.executions.get(workflowId) ?? [];
    this.executions.set(workflowId, runs);
    this.ordinal += 1;
    const runId = `run-${String(this.ordinal)}`;
    const run: Run = {
      info: { workflowId, runId, firstExecutionRunId: first ?? runId, taskQueue, historyLength: 3, historySize: 1_000, continueAsNewSuggested: false },
      type, args: copy(args), memo, requestId, ordinal: runs.length + 1, startedMs: this.read(), continues: first === null ? "" : runs.at(-1)?.info.runId ?? "", status: "RUNNING", closed: null, taskFailure: null, unfinished: [], handlers: new Map(),
      conditions: new Set(), cancels: new Set(), updates: new Map(), jobs: [], buffered: [], signals: [], signaled: [], commands: [], finished: [], end: { continued: null }, running: 0, waits: 0,
      begun: false, scheduled: [], pending: new Set(), tasked: false, stepped: false, mark: null, checks: false, now: this.read(), compared: new Set(),
    };
    runs.push(run);
    this.schedule(run);
    return run;
  }

  /** A Workflow Task of `run`, if none waits for its Worker. */
  private schedule(run: Run): void {
    const label = `task ${this.name(run.info.workflowId)}`;
    if (this.moves.some((move) => move.actor === label) || this.inLine.has(run)) return;
    const { turnOf } = this.options;
    if (turnOf !== undefined) {
      this.inLine.add(run);
      void acting.run({ temporal: this, run: null, actor: label, scope: null }, () => turnOf(run.info.workflowId, run.type)).then(() => { this.inLine.delete(run); this.task(run, label); });
      return;
    }
    this.task(run, label);
  }
  private task(run: Run, label: string): void {
    this.move(label, label, async (move) => {
      if (run.status !== "RUNNING" || (run.begun && run.jobs.length === 0)) return;
      if (this.scheduler.suggests(move)) {
        run.info.continueAsNewSuggested = true;
        this.history.push(`  suggested to continue as new: ${this.name(run.info.workflowId)}`);
      }
      await this.activate(run, move);
    });
  }

  /** Gives the Run a job for its next Workflow Task. */
  enqueue(run: Run, job: Job): void {
    run.jobs.push(job);
    this.schedule(run);
  }

  /** An Update as it reaches the server: attached to the one of its ID, refused without a place, else given to the Run. */
  private async admit(run: Run, name: string, args: readonly unknown[], id: string): Promise<unknown> {
    if (run.status === "RUNNING" && run.taskFailure !== null) {
      throw serviceError("Unable to perform workflow execution update due to Workflow Task in failed state.", grpc.failedPrecondition);
    }
    const held = run.updates.get(id);
    if (held !== undefined) return held.outcome;
    if (run.status !== "RUNNING") throw new WorkflowNotFoundError("workflow execution already completed", run.info.workflowId, undefined);
    if (run.unfinished.length >= serverPlaces) {
      this.history.push(`  no place for ${name} at ${this.name(run.info.workflowId)}`);
      throw serviceError(`limit on number of concurrent in-flight updates has been reached (${String(serverPlaces)})`, grpc.resourceExhausted);
    }
    if (run.updates.size >= serverUpdates) {
      this.history.push(`  no Update left for ${name} at ${this.name(run.info.workflowId)}`);
      throw serviceError(`The limit on the total number of distinct updates in this workflow has been reached (${String(serverUpdates)})`, grpc.failedPrecondition);
    }
    run.unfinished.push(name);
    let open = true;
    const { promise: outcome, resolve, reject } = Promise.withResolvers<unknown>();
    outcome.catch(() => undefined);
    const update: Update = { name, id, args: copy(args), outcome, accepted: false, answer: (settled) => {
      if (!open) return;
      open = false;
      run.unfinished.splice(run.unfinished.indexOf(name), 1);
      if ("error" in settled) reject(settled.error);
      else resolve(settled.value);
    } };
    run.updates.set(id, update);
    this.enqueue(run, { kind: "update", apply: () => { this.handle(run, update); } });
    return outcome;
  }

  /** The SDK's `doUpdate`: the validator, then the handler up to its first `await`; without a handler it waits for one. */
  handle(run: Run, update: Update): void {
    const handler = run.handlers.get(update.name);
    if (handler === undefined) {
      run.buffered.push(update);
      return;
    }
    const failed = (error: unknown) => (): void => {
      if (error instanceof TemporalFailure) update.answer({ error: new WorkflowUpdateFailedError("Workflow Update failed", error) });
      else run.taskFailure = error;
    };
    const within = <T>(call: () => T): T => acting.run({ ...inWorkflow(), update: { id: update.id, name: update.name } }, call);
    try {
      const { validator } = handler;
      if (validator !== undefined) within(() => writesNothing(`the validator of ${update.name}`, validator, () => validator(...copy(update.args))));
    } catch (error) {
      const failure = error instanceof TemporalFailure ? error : ApplicationFailure.create({ message: String(error), cause: error as Error });
      run.finished.push(() => {
        run.updates.delete(update.id);
        failed(failure)();
      });
      return;
    }
    run.checks = true;
    run.stepped = true;
    run.running += 1;
    run.finished.push(() => { update.accepted = true; });
    record(run, 2, sizeOf(update.args));
    void within(async () => handler.run(...copy(update.args))).then((value) => (): void => {
      record(run, 0, sizeOf(value));
      update.answer({ value: copy(value) });
    }, failed)
      .then((finish) => {
        run.running -= 1;
        run.finished.push(finish);
      });
  }

  /** One Workflow Task: every job that waits, then whatever they make possible, then what the Run sends. */
  private async activate(run: Run, task?: Move): Promise<void> {
    const broken = this.broken.get(run.info.workflowId);
    if (broken !== undefined) {
      run.taskFailure = broken;
      this.complete(run);
      return;
    }
    const jobs = run.jobs.splice(0);
    run.compared = null;
    run.now = this.read();
    run.waits = 0;
    record(run, 3, 0);
    run.info.continueAsNewSuggested ||= run.updates.size >= suggested.updates || run.info.historyLength >= suggested.events ||
      run.info.historySize >= suggested.bytes;
    run.checks = jobs.some(({ kind }) => kind !== "update");
    run.stepped = !run.begun || run.checks;
    acting.run({ temporal: this, run, actor: run.info.workflowId, scope: null }, () => {
      for (const { apply } of [...jobs.filter(({ kind }) => kind !== "other"), ...jobs.filter(({ kind }) => kind === "other")]) {
        apply();
        this.unblock(run);
      }
      if (run.begun) return;
      run.begun = true;
      run.checks = true;
      this.main(run);
      this.unblock(run);
    });
    do await drained(); while (this.unblock(run));
    for (const request of task === undefined ? [] : this.moves.filter((move) => this.scheduler.meets?.(move, task) === true)) {
      this.moves.splice(this.moves.indexOf(request), 1);
      this.history.push(request.label);
      await request.make();
    }
    this.complete(run);
    run.compared = new Set();
  }

  private main(run: Run): void {
    const workflow = this.options.workflows[run.type];
    if (workflow === undefined) throw new Error(`no Workflow of type ${run.type}`);
    const verdict = run.type === "runProcess" ? [this.options.verdict?.() ?? verdictOf(run.args)] : [];
    void (async () => workflow(copy(run.args) as never, ...verdict as never[]))().then((value) => { run.closed = { value: copy(value) }; }, (error: unknown) => {
      if (error instanceof ContinuedAsNew) run.end.continued = error;
      else if (error instanceof TemporalFailure) run.closed = { error };
      else run.taskFailure = error;
    });
  }

  /** Wakes every waiter whose condition holds now; none runs before the last job of the activation did. */
  private unblock(run: Run): boolean {
    if (!run.checks) return false;
    let met = false;
    for (let again = true; again;) {
      again = false;
      for (const waiting of run.conditions) {
        if (!acting.run({ temporal: this, run: lasting(run), actor: run.info.workflowId, scope: null }, waiting.holds)) continue;
        run.conditions.delete(waiting);
        waiting.resolve();
        met = again = true;
      }
    }
    return met;
  }

  private complete(run: Run): void {
    const failure = run.taskFailure;
    if (failure !== null) {
      // The server repeats a failed Workflow Task, which fails again: the Run never answers anyone.
      this.history.push(`  failing Workflow Task of ${this.name(run.info.workflowId)}: ${failure instanceof Error ? failure.stack ?? failure.message : String(failure)}`);
      return;
    }
    run.tasked = true;
    for (const update of run.buffered.splice(0)) {
      run.updates.delete(update.id);
      update.answer({ error: new WorkflowUpdateFailedError("Workflow Update failed",
        ApplicationFailure.nonRetryable(`No registered handler for update: ${update.name}`)) });
    }
    for (const finish of run.finished.splice(0)) finish();
    for (const command of run.commands.splice(0)) command();
    if (run.closed === null && run.end.continued === null) {
      if (!run.stepped || run.type !== "runProcess") return;
      run.mark = run.info.historyLength;
      record(run, 1, sizeOf(run.mark));
      return;
    }
    this.endUpdates(run);
    // What came for this Run during its last task has no other one; the next Run's would else count as scheduled.
    const late = this.moves.findIndex(({ actor }) => actor === `task ${this.name(run.info.workflowId)}`);
    if (late >= 0) this.moves.splice(late, 1);
    run.conditions.clear();
    const name = this.name(run.info.workflowId);
    if (run.end.continued === null) {
      run.status = run.closed === null || !("error" in run.closed) ? "COMPLETED"
        : run.cancels === null && run.closed.error instanceof CancelledFailure ? "CANCELLED" : "FAILED";
      this.history.push(`  closed: ${name}`);
      return;
    }
    run.status = "CONTINUED_AS_NEW";
    this.history.push(`  continued as new: ${name}`);
    this.open(run.info.workflowId, run.type, run.end.continued.args, run.memo, null, run.info.taskQueue, run.info.firstExecutionRunId);
  }

  /**
   * The server ends the Updates of a Run that closes: those whose handlers had not returned with its own failure, and those
   * the Run had not accepted with an error, which stays theirs when the Run continues as new.
   */
  private endUpdates(run: Run): void {
    for (const update of [...run.updates.values()]) {
      if (!update.accepted && run.end.continued !== null) {
        update.answer({ error: closing() });
        continue;
      }
      if (!update.accepted) {
        run.updates.delete(update.id);
        update.answer({ error: new WorkflowNotFoundError("workflow update was aborted by closing workflow", run.info.workflowId, undefined) });
        continue;
      }
      update.answer({ error: new WorkflowUpdateFailedError("Workflow Update failed", ApplicationFailure.create({
        message: "Workflow Update failed because the Workflow completed before the Update completed.",
        type: "AcceptedUpdateCompletedWorkflow", nonRetryable: true })) });
    }
  }

  /** A command the Workflow Task under way sends when it completes, unless it was withdrawn by then. */
  command(run: Run, send: () => void): () => void {
    run.commands.push(send);
    return () => { run.commands = run.commands.filter((held) => held !== send); };
  }

  /** A Signal of `run` to the current Run of another chain, a request and its answer as a client's (probe of the scalable intake). */
  external(run: Run, workflowId: string, name: string, args: readonly unknown[], resolve: () => void, reject: (error: Error) => void): void {
    record(run, 1, sizeOf(args));
    this.move(`Signals of ${this.name(run.info.workflowId)}`, `${name} to ${this.name(workflowId)}`, () => {
      if (run.status !== "RUNNING") return;
      let failed: Error | null = null;
      // The words of SDK 1.27.0 (`signal_external_state_machine.rs`), which has no failure of its own for either.
      try { this.signal(this.known(workflowId), name, args); } catch (error) {
        const reason = error instanceof WorkflowNotFoundError ? "it was not found" : (error as Error).message;
        failed = ApplicationFailure.nonRetryable(`Unable to signal external workflow because ${reason}`);
      }
      record(run, 1, 0);
      if (run.status === "RUNNING") this.enqueue(run, { kind: "other", apply: () => { if (failed === null) resolve(); else reject(failed); } });
    });
  }

  /** No Worker takes an Activity from `taskQueue` any more. */
  stopPolling(taskQueue: string): void {
    this.unpolled.set(taskQueue, []);
  }

  /** A Worker polls `taskQueue` again and finds what waits there. */
  startPolling(taskQueue: string): void {
    const waiting = this.unpolled.get(taskQueue) ?? [];
    this.unpolled.delete(taskQueue);
    for (const taken of waiting) taken();
  }

  /** Fails the Activity `name` that the current Run of `workflowId` waits for, as an operator does (`temporal activity fail`). */
  failActivity(workflowId: string, name: string): void {
    this.pendingActivity(workflowId, name).fail(ApplicationFailure.nonRetryable("failed by an operator"));
  }

  /**
   * Completes the Activity `name` that the current Run of `workflowId` waits for with `answer`, as anybody with access to the
   * server can (`temporal activity complete`), whether a Worker has it or not. Bytes arrive as they are, all else as JSON.
   */
  completeActivity(workflowId: string, name: string, answer: unknown): void {
    this.pendingActivity(workflowId, name).complete(answer instanceof Uint8Array ? answer : copy(answer));
  }

  private pendingActivity(workflowId: string, name: string) {
    const pending = [...this.known(workflowId).pending].find((held) => held.name === name);
    if (pending === undefined) throw new Error(`no pending Activity ${name}`);
    return pending;
  }

  /** Runs the Activity `name` until an attempt's answer arrives or its options know no next one; what it returns ends that. */
  perform(run: Run, name: string, args: readonly unknown[], options: Timed, resolve: (value: unknown) => void, reject: (error: Error) => void): () => void {
    const label = this.once(`${name} of ${this.name(run.info.workflowId)}`);
    const activity = (name === "judgeProgram" ? this.options.judges ?? (async (request: unknown) => verdictOf(request))
      : this.options.activities[name]) as Handler | undefined;
    if (activity === undefined) throw new Error(`no Activity ${name}`);
    const taskQueue = options.taskQueue ?? run.info.taskQueue;
    record(run, 1, sizeOf(args));
    run.scheduled.push([name, copy(args), taskQueue]);
    let open = true;
    let stopWaiting = (): void => undefined;
    let closes = (): void => undefined;
    const ends = (): void => {
      open = false;
      stopWaiting();
      closes();
      run.pending.delete(pending);
    };
    const arrives = (settled: () => void, answer?: unknown): void => {
      ends();
      record(run, 2, sizeOf(answer));
      if (run.status === "RUNNING") this.enqueue(run, { kind: "other", apply: settled });
    };
    const fails = (cause: Error, why: "NON_RETRYABLE_FAILURE" | "MAXIMUM_ATTEMPTS_REACHED" | "TIMEOUT"): void => {
      arrives(() => { reject(new ActivityFailure("Activity task failed", name, label, why, "worker", cause)); });
    };
    let heartbeatDetails: unknown;
    const pending = { name, left: () => heartbeatDetails, fail: (cause: ApplicationFailure): void => { fails(cause, "NON_RETRYABLE_FAILURE"); },
      complete: (answer: unknown): void => { arrives(() => { resolve(answer); }, answer); } };
    run.pending.add(pending);
    const attempts = async (): Promise<void> => {
      const scheduledTimestampMs = this.now;
      for (let attempt = 1; open && run.status === "RUNNING"; attempt += 1) {
        const waiting = this.unpolled.get(taskQueue);
        if (waiting !== undefined) {
          // Only an attempt that has to wait can run out of the time to take it, which begins anew with every attempt.
          const { scheduleToStartTimeout: lent } = options;
          if (lent !== undefined) {
            stopWaiting = this.after(milliseconds(lent), label, `${label} was not taken`, () => {
              const untaken = new TimeoutFailure("activity ScheduleToStart timeout", heartbeatDetails, "SCHEDULE_TO_START");
              // As the server names the end of the attempt before, which the SDK leaves in `failure` alone (`temporal-premises.temporal-test.ts`).
              untaken.failure = attempt === 1 ? {} : { cause: { message: "the attempt before" } };
              if (open) fails(untaken, "TIMEOUT");
            });
          }
          await new Promise<void>((taken) => { waiting.push(taken); });
          stopWaiting();
          if (!open) return;
        }
        // Whole milliseconds, to which the SDK rounds what the server tells (`tsToMs`, @temporalio/common 1.27.0).
        const currentAttemptScheduledTimestampMs = Math.floor(this.now);
        const answered = await acting.run({ temporal: this, run: null, actor: label, scope: null }, async (): Promise<Settled | null> => {
          await new Promise<void>((begin) => { this.move(label, `${label} begins`, () => { begin(); }); });
          const environment = new MockActivityEnvironment({ taskQueue, attempt, scheduledTimestampMs, currentAttemptScheduledTimestampMs, startToCloseTimeoutMs: milliseconds(options.startToCloseTimeout), heartbeatDetails, workflowExecution: { workflowId: run.info.workflowId, runId: run.info.runId } }, { client: this.client(), logger: silent });
          environment.on("heartbeat", (details: unknown) => { heartbeatDetails = copy(details); });
          const settled = await environment.run(activity as (...given: unknown[]) => Promise<unknown>, ...copy(args)).then(
            (value: unknown) => ({ value: copy(value) }), (error: unknown) => ({ error }));
          return new Promise((arrive) => {
            this.move(label, `answer of ${label}`, (move) => {
              const lost = this.scheduler.loses(move);
              if (lost) this.history.push(`  lost: ${move.label}`);
              arrive(lost ? null : settled);
            });
          });
        });
        if (!open) return;
        if (answered !== null && "value" in answered) return arrives(() => { resolve(answered.value); }, answered.value);
        const pause = pauseAfter(attempt, answered?.error ?? null, options.retry ?? {});
        if (typeof pause === "string") return fails(answered?.error as Error, pause);
        await new Promise<void>((again) => { stopWaiting = this.after(pause, label, `${label} waited`, again); });
      }
    };
    if (options.scheduleToCloseTimeout !== undefined) {
      const inTime = this.after(milliseconds(options.scheduleToCloseTimeout), label, `${label} ran out of time`, () => {
        if (open) fails(new TimeoutFailure("activity ScheduleToClose timeout", undefined, "SCHEDULE_TO_CLOSE"), "TIMEOUT");
      });
      closes = inTime;
    }
    void attempts();
    return ends;
  }
}

// What a Workflow context provides, as far as the host uses it.
export const log = {
  error: (message: string, attributes: Readonly<Record<string, unknown>> = {}): void => { inWorkflow().temporal.logged.push({ message, attributes }); },
  warn: (message: string, attributes: Readonly<Record<string, unknown>> = {}): void => { inWorkflow().temporal.logged.push({ message, attributes }); },
};
export const workflowInfo = (): RunInfo => infoAsRead(inWorkflow().run.info);
export const setHandler = (definition: Definition, handler: Handler, options?: Readonly<{ validator?: Handler }>): void => {
  const { temporal, run } = inWorkflow();
  run.handlers.set(definition.name, { run: handler, validator: options?.validator });
  if (definition.type === "signal") {
    const waiting = run.signals.filter(([name]) => name === definition.name);
    run.signals = run.signals.filter(([name]) => name !== definition.name);
    for (const [, args] of waiting) temporal.hear(run, handler, args);
  }
  if (definition.type !== "update") return;
  const waiting = run.buffered.filter(({ name }) => name === definition.name);
  run.buffered = run.buffered.filter(({ name }) => name !== definition.name);
  for (const update of waiting) temporal.handle(run, update);
};
export const currentUpdateInfo = (): Context["update"] => inWorkflow().update;
export const allHandlersFinished = (): boolean => inWorkflow().run.running === 0;
export function condition(holds: () => boolean): Promise<void>;
/** With a time it answers whether the condition came first; the timer is withdrawn then. */
export function condition(holds: () => boolean, timeout: number): Promise<boolean>;
export function condition(holds: () => boolean, timeout?: number): Promise<void | boolean> {
  if (timeout !== undefined) {
    const timer = new CancellationScope();
    return Promise.race([condition(holds).then(() => { timer.cancel(); return true; }), timer.run(() => sleep(timeout)).then(() => false)]);
  }
  const { run } = inWorkflow();
  run.waits += 1;
  if (run.waits > wakesOfATask) throw new Error(`a Workflow Task waited more than ${String(wakesOfATask)} times (wakesOfATask)`);
  if (run.cancels === null) return Promise.reject(new CancelledFailure("cancelled"));
  const { cancels } = run;
  return holds() ? Promise.resolve() : new Promise((resolve, reject) => {
    const waiting = { holds, resolve: () => { cancels.delete(cancel); resolve(); } };
    const cancel = (): void => { run.conditions.delete(waiting); reject(new CancelledFailure("cancelled")); };
    run.conditions.add(waiting);
    cancels.add(cancel);
  });
}
export const continueAsNew = async (args: unknown): Promise<never> => { throw new ContinuedAsNew(args); };

/** The SDK's scope, as far as the host uses it: cancelling one fails the timers and Activities started in it. */
export class CancellationScope {
  private readonly cancels = new Set<() => void>();
  run<T>(work: () => Promise<T>): Promise<T> {
    return acting.run({ ...inWorkflow(), scope: this }, work);
  }
  cancel(): void {
    for (const cancel of this.cancels) cancel();
    this.cancels.clear();
  }
  own(cancel: () => void): void {
    this.cancels.add(cancel);
  }
}
/** What `start` begins once the Workflow Task completes, failed when the scope around it is cancelled. */
function cancellable<T>(start: (run: Run, temporal: TemporalStandIn, resolve: (value: T) => void, reject: (error: Error) => void) => (() => void) | void): Promise<T> {
  const { temporal, run, scope } = inWorkflow();
  return new Promise<T>((resolve, reject) => {
    let stop: (() => void) | void;
    const withdraw = temporal.command(run, () => { stop = start(run, temporal, resolve, reject); });
    const cancel = (): void => {
      withdraw();
      stop?.();
      reject(new CancelledFailure("cancelled"));
    };
    if (run.cancels === null) return cancel();
    run.cancels.add(cancel);
    scope?.own(cancel);
  });
}
export const upsertMemo = (memo: Readonly<Record<string, unknown>>): void => { const { run } = inWorkflow(); run.memo = { ...run.memo as object, ...copy(memo) as object }; };
export const sleep = (ms: number): Promise<void> => cancellable<void>((run, temporal, resolve) => {
  const actor = `timer of ${temporal.name(run.info.workflowId)}`;
  record(run, 1, 0);
  return temporal.after(ms, actor, actor, () => {
    record(run, 1, 0);
    if (run.status === "RUNNING") temporal.enqueue(run, { kind: "other", apply: resolve });
  });
});
export const scheduleActivity = (name: string, args: readonly unknown[], options: Timed): Promise<unknown> => {
  const given = copy(args);
  return cancellable<unknown>((run, temporal, resolve, reject) => temporal.perform(run, name, given, options, resolve, reject));
};
export const proxyActivities = (options: Timed): Readonly<Record<string, (...args: unknown[]) => Promise<unknown>>> =>
  new Proxy({}, { get: (_target, name: string) => (...args: unknown[]) => scheduleActivity(name, args, options) });
/** Its difference, that it runs inside the Workflow Task, is not modeled. */
export const proxyLocalActivities = proxyActivities;
export const getExternalWorkflowHandle = (workflowId: string) => ({ workflowId, signal: (definition: Definition, ...args: readonly unknown[]): Promise<void> => {
  const given = copy(args);
  return cancellable<void>((run, temporal, resolve, reject) => { temporal.external(run, workflowId, definition.name, given, resolve, reject); });
} });
