/**
 * The Worker that runs the engine's Workflows: `sdk-worker.ts`'s, which has the program of a Run judged before it builds the Workflow (`run-verdict.ts`)
 * and lets the Runs that have to be rebuilt pass one at a time (`rebuild-gate.ts`).
 */
import type { Client } from "@temporalio/client";
import type { NativeConnection, WorkerOptions } from "@temporalio/worker";
import { EvictionReason } from "@temporalio/worker/lib/replay";
import type { Workflow } from "@temporalio/worker/lib/workflow/interface";
import type { WorkflowCodecRunner } from "@temporalio/worker/lib/workflow-codec-runner";

import { programAdmission } from "./admission-service.js";
import { runEnd } from "./closed-chain.js";
import { rejectionType, workflowType, type ProgramVerdict } from "./host-contract.js";
import { GateEvent, GivenBack, RebuildGate, type Attempt, type Leave, type Rebuild } from "./rebuild-gate.js";
import { UnfitRelease, programVerdict } from "./run-verdict.js";
import { DiscardableWorker } from "./sdk-worker.js";
import { StepMinutes } from "./step-minutes.js";
import { isServersNotFound } from "./status-detail.js";
import type { OpenedWorker } from "./worker-group.js";

/** The parameters of `createWorkflow` as the SDK's declarations name them through its own modules: the protobuf classes are no dependency of this package. */
type Activation = Parameters<Workflow["activate"]>[0];
type Init = NonNullable<NonNullable<Activation["jobs"]>[number]["initializeWorkflow"]>;

/** How long opening waits for the first answer of the admission's process; a new one took about 0.1 s (2026-12-31). */
const readyMs = 20_000;

/** How far apart two lines on one Workflow and cause stand at least: its Task is repeated twice a minute at first, and fails the same way. */
const toldAgainMs = 600_000;

/** What the log says of a step that cannot be carried out: the Workflow and the kind of cause, never the error, whose message can hold a value of the instance. */
export interface StepFault {
  readonly workflowId: string;
  readonly runId: string;
  readonly cause: "this release cannot continue it" | "the step failed";
}

/** What ends a line or steers a terminal; `JSON.stringify` escapes only a part of it. */
const unprintable = /[\p{Cc}\p{Zl}\p{Zp}]/gu;

/** The message itself holds the Workflow ID, since the SDK's logger spreads what stands beside it over further lines. A caller can have chosen the ID, so it is quoted. */
export function faultLine({ workflowId, cause }: Pick<StepFault, "workflowId" | "cause">): string {
  const quoted = JSON.stringify(workflowId).replace(unprintable, (character) => `\\u${character.charCodeAt(0).toString(16).padStart(4, "0")}`);
  return `The engine cannot carry out a step of the Workflow ${quoted}: ${cause}`;
}

/**
 * Which Workflows fail at their step and were not merely given back, for the log. sdk-core writes of a failed Workflow Task at its first
 * attempt alone (1.27.0, `worker/workflow/mod.rs`, `handle_activation_failed`), so nothing would name an instance that lost that one in
 * the line of the rebuilds. At a first attempt both write: only the core's line has the error, and only this one the Workflow ID.
 * The Worker itself can be at fault too, as where the check of programs does not run. A Run dropped as `FATAL` is not told: an
 * answer too large for Temporal ends so, but so does each healthy Run while the server is away.
 *
 * A step that breaks where an Update's validator judges it fails no Workflow Task: the SDK refuses the Update with the error and the Run goes on
 * (1.27.0, `workflow/src/internals.ts`, `doUpdate`). `broke` takes that from the Run's own answer (`breaksInJudging`).
 */
export class StepFaults {
  readonly #tell: (fault: StepFault) => void;
  readonly #clock: () => number;
  /** The Runs that are in memory or being built, and what their building threw. */
  readonly #runs = new Map<string, Readonly<{ workflowId: string; threw?: unknown }>>();
  readonly #toldMs = new Map<string, number>();

  constructor(tell: (fault: StepFault) => void, clock: () => number) {
    this.#tell = tell;
    this.#clock = clock;
  }

  builds(workflowId: string, runId: string): void { this.#runs.set(runId, { workflowId }); }

  threw(runId: string, threw: unknown): void {
    const run = this.#runs.get(runId);
    if (run !== undefined) this.#runs.set(runId, { ...run, threw });
  }

  /** The core lets go of a Run for `reason`, as it does after each failed attempt at a step. */
  dropped(runId: string, reason: EvictionReason | null | undefined): void {
    const run = this.#runs.get(runId);
    this.#runs.delete(runId);
    if (run === undefined || run.threw instanceof GivenBack || (reason !== EvictionReason.NONDETERMINISM && reason !== EvictionReason.LANG_FAIL)) return;
    const { workflowId, threw } = run;
    this.#told({ workflowId, runId, cause: reason === EvictionReason.NONDETERMINISM || threw instanceof UnfitRelease ? "this release cannot continue it" : "the step failed" });
  }

  /** A step of the Run broke while it judged an Update. */
  broke(runId: string): void {
    const run = this.#runs.get(runId);
    if (run !== undefined) this.#told({ workflowId: run.workflowId, runId, cause: "the step failed" });
  }

  #told(fault: StepFault): void {
    const now = this.#clock();
    for (const [told, atMs] of this.#toldMs) if (now - atMs >= toldAgainMs) this.#toldMs.delete(told);
    const key = JSON.stringify([fault.workflowId, fault.cause]);
    if (this.#toldMs.has(key)) return;
    this.#toldMs.set(key, now);
    this.#tell(fault);
  }
}

type Completion = Awaited<ReturnType<Workflow["activate"]>>;

/**
 * Whether a Run refused an Update because its own code broke. It answered, so it is neither silent nor one this release cannot replay, whose
 * Workflow Task fails. Whoever refuses on purpose says that a repeat is of no use: the Workflow (`rejectionType`), and the SDK where no handler takes
 * the Update. The SDK makes a failure that may be repeated of an error that nobody meant alone (1.27.0, `ensureApplicationFailure`).
 */
const breaksInJudging = ({ successful }: Completion): boolean => (successful?.commands ?? []).some(({ updateResponse }) => {
  const failure = updateResponse?.rejected?.applicationFailureInfo;
  return failure != null && failure.nonRetryable !== true && failure.type !== rejectionType;
});

/** `workflow`, which calls `broke` at each activation in which a step breaks as an Update is judged. */
const judging = (workflow: Workflow, broke: () => void): Workflow => ({
  activate: async (activation) => {
    const completion = await workflow.activate(activation);
    if (breaksInJudging(completion)) broke();
    return completion;
  },
  getAndResetSinkCalls: () => workflow.getAndResetSinkCalls(),
  dispose: () => workflow.dispose(),
});

class JudgingWorker extends DiscardableWorker {
  readonly #stopping = new AbortController();
  readonly #minutes = new StepMinutes(this.options.taskQueue, this.#stopping.signal);
  readonly #faults = this.#listening();
  readonly #gate = new RebuildGate(this.#stopping.signal, (event, rebuild, cause) => { this.#tell(event, rebuild, cause); });

  /**
   * The SDK tells why the core lets go of a Run by this emitter alone, which its own `runReplayHistories` reads as well (`@temporalio/worker` 1.27.0,
   * `src/worker.ts`, `handleActivation`); it is protected, so `engine-worker.test.ts` has a version without it noticed. The core
   * would say the same by its log at DEBUG, with the error.
   */
  #listening(): StepFaults {
    const faults = new StepFaults((fault) => { this.logger.warn(faultLine(fault), { workflowId: fault.workflowId, runId: fault.runId }); }, () => performance.now());
    this.evictionsEmitter.on("eviction", ({ runId, evictJob }: Readonly<{ runId: string; evictJob: Readonly<{ reason?: EvictionReason | null }> }>) => {
      this.#minutes.dropped(runId, evictJob.reason);
      // What fails as the Worker stops says nothing of the Workflow, and the next Worker repeats it.
      if (!this.#stopping.signal.aborted) faults.dropped(runId, evictJob.reason);
    });
    return faults;
  }

  /** PROBE: counts and times each activation (`step-minutes.ts`). */
  protected override handleActivation(...given: Parameters<DiscardableWorker["handleActivation"]>): ReturnType<DiscardableWorker["handleActivation"]> {
    const { runId, isReplaying, timestamp, jobs } = given[1].activation;
    const isEviction = jobs.every((job) => job.removeFromCache != null);
    if (!this.#minutes.isOn || isEviction) return super.handleActivation(...given);
    const is = jobs.some((job) => job.queryWorkflow != null) ? "question" : isReplaying ? "repetition" : "step";
    const startedMs = timestamp == null ? null : Number(timestamp.seconds ?? 0) * 1_000 + (timestamp.nanos ?? 0) / 1e6;
    return this.#minutes.turn(runId, is, startedMs, () => super.handleActivation(...given));
  }

  /**
   * The SDK builds each Workflow here, in the Worker's own thread, asynchronously and outside the 5 s it gives a Workflow's
   * code: at a start, a continuation, and every time a Run that the cache dropped is replayed (`@temporalio/worker` 1.27.0,
   * `src/worker.ts`, `createWorkflow`, called in `handleActivation`). The method is protected and no part of the SDK's
   * published interface; `engine-worker.test.ts` replays a history through it, so an SDK version without it is noticed.
   * An interceptor of the Workflow runs inside those 5 s, and an Activity interceptor sees no Workflow Task.
   */
  protected override async createWorkflow(activation: Activation, init: Init, codec: WorkflowCodecRunner) {
    const runId = activation.runId ?? "";
    this.#faults.builds(init.workflowId ?? "", runId);
    this.#minutes.names(runId, init.workflowType ?? "unknown");
    try {
      const built = await this.#judged(activation, init, codec);
      return init.workflowType === workflowType ? { ...built, workflow: judging(built.workflow, () => { this.#faults.broke(runId); }) } : built;
    } catch (error) {
      this.#faults.threw(runId, error);
      throw error;
    }
  }

  async #judged(activation: Activation, init: Init, codec: WorkflowCodecRunner) {
    if (init.workflowType === workflowType) {
      const [first] = init.arguments ?? [];
      const verdict = await programVerdict({
        workflowId: init.workflowId ?? "",
        args: first?.data == null ? null : JSON.parse(Buffer.from(first.data).toString()),
        replaying: activation.isReplaying ?? false,
        taskTimeoutMs: Number(init.workflowTaskTimeout?.seconds ?? 0) * 1_000,
      }, {
        admit: (program, waitMs, report) => programAdmission.admit(program, waitMs, report),
        // A replay Worker has no server and replays closed Runs only (`replayClosedRuns`).
        end: async () => this.client === undefined ? "unknown" : runEnd(this.client, init.workflowId ?? "", activation.runId ?? ""),
        warn: (message, about) => { this.logger.warn(message, about); },
        stopping: this.#stopping.signal,
      });
      // The Run's own argument and the verdict, and nothing else that a caller may have sent.
      init.arguments = [...(first === undefined ? [] : [first]), payloadOf(verdict)] as NonNullable<Init["arguments"]>;
    }
    const build = () => super.createWorkflow(activation as never, init as never, codec);
    const { client } = this;
    const { runId } = activation;
    // A replay Worker has no server and rebuilds one Run after the other. A Workflow of another type has little to rebuild.
    if (client === undefined || runId == null || !passesGate(init.workflowType) || activation.isReplaying !== true) return build();
    const workflowId = init.workflowId ?? "";
    const leave = await this.#gate.enter({ workflowId, runId, taskMs: Number(init.workflowTaskTimeout?.seconds ?? 0) * 1_000, attempt: () => attemptOf(client, workflowId, runId) });
    try {
      const fromMs = performance.now();
      const built = await build();
      return { ...built, workflow: leaving(built.workflow, (answered) => { this.#minutes.rebuilt(runId, performance.now() - fromMs); leave(answered); }) };
    } catch (error) {
      leave(false);
      throw error;
    }
  }

  #tell(event: GateEvent, { workflowId, runId, taskMs }: Rebuild, cause: unknown): void {
    this.#minutes.passes(runId, event, event === GateEvent.Waits);
    if (event === GateEvent.OpenedOverIt) {
      this.logger.warn("An instance takes longer to be rebuilt from its history than its Workflow Task may last, and others are rebuilt beside it now", { workflowId, runId, taskMs });
    }
    if (event === GateEvent.Unanswered) {
      this.logger.warn("Temporal does not say whether an instance that waits to be rebuilt still has time for it, so some may be rebuilt in vain; this is told once", { workflowId, runId, cause: String(cause) });
    }
  }

  override shutdown(): void {
    super.shutdown();
    this.#stopping.abort();
  }
}

/** The attempt at the Workflow Task of the Run that the server has under way, `null` for none and for a Run that it does not hold any more. */
async function attemptOf(client: Client, workflowId: string, runId: string): Promise<Attempt | null> {
  try {
    const { pendingWorkflowTask: task } = await client.workflowService.describeWorkflowExecution({ namespace: client.options.namespace, execution: { workflowId, runId } });
    return task?.startedTime == null ? null : { number: task.attempt ?? 0, startedMs: Number(task.startedTime.seconds ?? 0) * 1_000 + (task.startedTime.nanos ?? 0) / 1e6 };
  } catch (error) {
    if (isServersNotFound(error)) return null;
    throw error;
  }
}

/** `workflow`, which calls `leave` once it is rebuilt: it answered what its history does not hold, a Query included, or it failed, or the core drops it. */
export const leaving = (workflow: Workflow, leave: Leave): Workflow => ({
  activate: async (activation) => {
    // The core marks an activation of Queries alone as a replay (1.27.0, `workflow_machines.rs`).
    const live = activation.isReplaying !== true || (activation.jobs ?? []).some((job) => job.queryWorkflow != null);
    let [ends, answered] = [true, false];
    try {
      const completion = await workflow.activate(activation);
      answered = live && completion.failed == null;
      ends = live || completion.failed != null;
      return completion;
    } finally {
      if (ends) leave(answered);
    }
  },
  getAndResetSinkCalls: () => workflow.getAndResetSinkCalls(),
  dispose: async () => {
    leave(false);
    await workflow.dispose();
  },
});

/**
 * Every Workflow is rebuilt one at a time, of which one Worker may hold hundreds, but for those named here with their reason: a new kind that
 * nobody thought of is rather slow than in the way of all others.
 */
const ungated: Readonly<Record<string, string>> = {
  runPopulationIngress: "every command of its population waits for it",
  runRegistryShard: "every Message waits for it",
  runKeyShard: "every start and Message with a key waits for it",
  runDeployment: "every start of its process waits for it",
  runTimerDriver: "there is one for each population, and its Timers are due",
  runTimerStartFiring: "it ends with its first answer",
};
export const passesGate = (type: string | null | undefined): boolean => !Object.hasOwn(ungated, type ?? "");

/** `JudgingWorker`, whose declaration would name a type that the SDK keeps to itself. */
export const EngineWorker: typeof DiscardableWorker = JudgingWorker;

/** As the SDK's own converter writes it. */
const payloadOf = (verdict: ProgramVerdict) =>
  ({ metadata: { encoding: Buffer.from("json/plain") }, data: Buffer.from(JSON.stringify(verdict)) });

/** Opens an engine's Worker once the admission's process answered, so that none polls for Runs it could not judge. */
export async function openEngineWorker(options: WorkerOptions & { readonly connection: NativeConnection }): Promise<OpenedWorker> {
  const ready = await programAdmission.admit({}, readyMs, () => undefined);
  if (ready !== "undecodable") throw new Error("the admission of programs does not run in this process", { cause: "unfinished" in ready ? ready.unfinished : ready });
  return EngineWorker.create(options) as Promise<DiscardableWorker>;
}
