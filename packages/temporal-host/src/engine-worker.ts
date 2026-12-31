/** The Worker that runs the engine's Workflows: `sdk-worker.ts`'s, which has the program of a Run judged before it builds the Workflow (`run-verdict.ts`). */
import type { Client } from "@temporalio/client";
import type { NativeConnection, WorkerOptions } from "@temporalio/worker";
import type { Workflow } from "@temporalio/worker/lib/workflow/interface";
import type { WorkflowCodecRunner } from "@temporalio/worker/lib/workflow-codec-runner";

import { programAdmission } from "./admission-service.js";
import { runEnd } from "./closed-chain.js";
import { workflowType, type ProgramVerdict } from "./host-contract.js";
import { RebuildGate, type GateEvent } from "./rebuild-gate.js";
import { programVerdict } from "./run-verdict.js";
import { DiscardableWorker } from "./sdk-worker.js";
import type { OpenedWorker } from "./worker-group.js";

/** The parameters of `createWorkflow` as the SDK's declarations name them through its own modules: the protobuf classes are no dependency of this package. */
type Activation = Parameters<Workflow["activate"]>[0];
type Init = NonNullable<NonNullable<Activation["jobs"]>[number]["initializeWorkflow"]>;

/** How long opening waits for the first answer of the admission's process; a new one took about 0.1 s (2026-12-31). */
const readyMs = 20_000;

class JudgingWorker extends DiscardableWorker {
  readonly #stopping = new AbortController();
  /** For the measurement alone: hears what the gate does, and takes it away as `null`. */
  onGate: ((event: GateEvent, runId: string, waiting: number) => void) | null = () => undefined;
  readonly #gate = new RebuildGate(this.#stopping.signal, (...told) => { this.onGate?.(...told); });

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
    const { client } = this;
    const { runId } = activation;
    // A replay Worker has no server and rebuilds one Run after the other. Whoever is not a process has little to rebuild.
    if (this.onGate === null || client === undefined || init.workflowType !== workflowType || activation.isReplaying !== true || runId == null) {
      return super.createWorkflow(activation as never, init as never, codec);
    }
    const leave = await this.#gate.enter({ runId, turnMs: Number(init.workflowTaskTimeout?.seconds ?? 0) * 1_000,
      attempt: () => attemptOf(client, init.workflowId ?? "", runId) });
    try {
      const built = await super.createWorkflow(activation as never, init as never, codec);
      return { ...built, workflow: leaving(built.workflow, leave) };
    } catch (error) {
      leave();
      throw error;
    }
  }

  override shutdown(): void {
    super.shutdown();
    this.#stopping.abort();
  }
}

/** The attempt at the Workflow Task of the Run that the server has under way: its number begins anew with each Event that came meanwhile, so the start tells too. */
async function attemptOf(client: Client, workflowId: string, runId: string): Promise<string | null> {
  const { pendingWorkflowTask: task } = await client.workflowService.describeWorkflowExecution({ namespace: client.options.namespace, execution: { workflowId, runId } });
  return task == null ? null : `${String(task.attempt)} ${String(task.startedTime?.seconds)}.${String(task.startedTime?.nanos)}`;
}

/** `workflow`, which calls `leave` once it is rebuilt: it answered what its history does not hold, a Query included, or it failed, or the core drops it. */
const leaving = (workflow: Workflow, leave: () => void): Workflow => ({
  activate: async (activation) => {
    // The core marks an activation of Queries alone as a replay (1.27.0, `workflow_machines.rs`).
    const live = activation.isReplaying !== true || (activation.jobs ?? []).some((job) => job.queryWorkflow != null);
    let ends = true;
    try {
      const completion = await workflow.activate(activation);
      ends = live || completion.failed != null;
      return completion;
    } finally {
      if (ends) leave();
    }
  },
  getAndResetSinkCalls: () => workflow.getAndResetSinkCalls(),
  dispose: async () => {
    leave();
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
