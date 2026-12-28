/** The Worker that runs the engine's Workflows: `sdk-worker.ts`'s, which has the program of a Run judged before it builds the Workflow (`run-verdict.ts`). */
import type { NativeConnection, WorkerOptions } from "@temporalio/worker";
import type { Workflow } from "@temporalio/worker/lib/workflow/interface";
import type { WorkflowCodecRunner } from "@temporalio/worker/lib/workflow-codec-runner";

import { programAdmission } from "./admission-service.js";
import { workflowType, type ProgramVerdict } from "./host-contract.js";
import { programVerdict } from "./run-verdict.js";
import { DiscardableWorker } from "./sdk-worker.js";
import type { OpenedWorker } from "./worker-group.js";

/** The parameters of `createWorkflow` as the SDK's declarations name them through its own modules: the protobuf classes are no dependency of this package. */
type Activation = Parameters<Workflow["activate"]>[0];
type Init = NonNullable<NonNullable<Activation["jobs"]>[number]["initializeWorkflow"]>;

/** How long opening waits for the first answer of the admission's thread; a new one took about 0.2 s (2026-12-28). */
const readyMs = 20_000;

class JudgingWorker extends DiscardableWorker {
  readonly #stopping = new AbortController();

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
        open: async () => this.client !== undefined &&
          (await this.client.workflow.getHandle(init.workflowId ?? "", activation.runId ?? undefined).describe()).status.name === "RUNNING",
        warn: (message, about) => { this.logger.warn(message, about); },
        stopping: this.#stopping.signal,
      });
      // The Run's own argument and the verdict, and nothing else that a caller may have sent.
      init.arguments = [...(first === undefined ? [] : [first]), payloadOf(verdict)] as NonNullable<Init["arguments"]>;
    }
    return super.createWorkflow(activation as never, init as never, codec);
  }

  override shutdown(): void {
    super.shutdown();
    this.#stopping.abort();
  }
}

/** `JudgingWorker`, whose declaration would name a type that the SDK keeps to itself. */
export const EngineWorker: typeof DiscardableWorker = JudgingWorker;

/** As the SDK's own converter writes it. */
const payloadOf = (verdict: ProgramVerdict) =>
  ({ metadata: { encoding: Buffer.from("json/plain") }, data: Buffer.from(JSON.stringify(verdict)) });

/** Opens an engine's Worker once the admission's thread answered, so that none polls for Runs it could not judge. */
export async function openEngineWorker(options: WorkerOptions & { readonly connection: NativeConnection }): Promise<OpenedWorker> {
  const ready = await programAdmission.admit({}, readyMs, () => undefined);
  if (ready !== "undecodable") throw new Error("the admission of programs does not run in this process", { cause: "unfinished" in ready ? ready.unfinished : ready });
  return EngineWorker.create(options) as Promise<DiscardableWorker>;
}
