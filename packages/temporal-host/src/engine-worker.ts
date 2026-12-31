/**
 * The Worker that runs the engine's Workflows: `sdk-worker.ts`'s, which has the program of a Run judged before it builds the Workflow (`run-verdict.ts`)
 * and lets the Runs that have to be rebuilt pass one at a time (`rebuild-gate.ts`).
 */
import type { Client } from "@temporalio/client";
import type { NativeConnection, WorkerOptions } from "@temporalio/worker";
import type { Workflow } from "@temporalio/worker/lib/workflow/interface";
import type { WorkflowCodecRunner } from "@temporalio/worker/lib/workflow-codec-runner";

import { programAdmission } from "./admission-service.js";
import { runEnd } from "./closed-chain.js";
import { workflowType, type ProgramVerdict } from "./host-contract.js";
import { GateEvent, RebuildGate, type Attempt, type Leave, type Rebuild } from "./rebuild-gate.js";
import { programVerdict } from "./run-verdict.js";
import { DiscardableWorker } from "./sdk-worker.js";
import { isServersNotFound } from "./status-detail.js";
import type { OpenedWorker } from "./worker-group.js";

/** The parameters of `createWorkflow` as the SDK's declarations name them through its own modules: the protobuf classes are no dependency of this package. */
type Activation = Parameters<Workflow["activate"]>[0];
type Init = NonNullable<NonNullable<Activation["jobs"]>[number]["initializeWorkflow"]>;

/** How long opening waits for the first answer of the admission's process; a new one took about 0.1 s (2026-12-31). */
const readyMs = 20_000;

class JudgingWorker extends DiscardableWorker {
  readonly #stopping = new AbortController();
  /** For the measurement alone: hears what the gate does, and takes it away as `null`. */
  onGate: ((event: string, runId: string) => void) | null = () => undefined;
  readonly #gate = new RebuildGate(this.#stopping.signal, (event, rebuild, cause) => { this.#tell(event, rebuild, cause); });

  /**
   * The SDK builds each Workflow here, in the Worker's own thread, asynchronously and outside the 5 s it gives a Workflow's
   * code: at a start, a continuation, and every time a Run that the cache dropped is replayed (`@temporalio/worker` 1.27.0,
   * `src/worker.ts`, `createWorkflow`, called in `handleActivation`). The method is protected and no part of the SDK's
   * published interface; `engine-worker.test.ts` replays a history through it, so an SDK version without it is noticed.
   * An interceptor of the Workflow runs inside those 5 s, and an Activity interceptor sees no Workflow Task.
   */
  protected override async createWorkflow(activation: Activation, init: Init, codec: WorkflowCodecRunner) {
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
    if (this.onGate === null || client === undefined || runId == null || init.workflowType !== workflowType || activation.isReplaying !== true) return build();
    const workflowId = init.workflowId ?? "";
    const leave = await this.#gate.enter({ workflowId, runId, taskMs: Number(init.workflowTaskTimeout?.seconds ?? 0) * 1_000, attempt: () => attemptOf(client, workflowId, runId) });
    try {
      const built = await build();
      return { ...built, workflow: leaving(built.workflow, leave) };
    } catch (error) {
      leave(false);
      throw error;
    }
  }

  #tell(event: GateEvent, { workflowId, runId, taskMs }: Rebuild, cause: unknown): void {
    this.onGate?.(event, runId);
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
