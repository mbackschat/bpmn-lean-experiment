/** The SDK's `Worker` with the two things it lacks: an end for a Worker that never ran, and word of one that failed. */
import { Worker, type NativeConnection, type WorkerOptions } from "@temporalio/worker";

import type { OpenedWorker } from "./worker-group.js";

export class DiscardableWorker extends Worker implements OpenedWorker {
  /**
   * A Worker holds its connection from `create` on and lets go of it only at the end of `run` (`@temporalio/worker` 1.27.0,
   * `src/worker.ts`, `create` and `runInternal`), `shutdown` refuses one that does not run, and `NativeConnection.close`
   * refuses while a Worker holds it (`src/connection.ts`). So it runs here, but told to stop first: the native Worker then
   * answers each poll that it is shut down and sends the server none, only one `ShutdownWorker` call (`@temporalio/core-bridge`
   * 1.27.0, `sdk-core/crates/sdk-core/src/pollers/poll_buffer.rs`, `LongPollBuffer::new`). Finalizing it without a run would hang,
   * as an Activity Worker's shutdown waits for a poll to be answered so (`src/worker/activities.rs`, `shutdown`).
   */
  async discard(): Promise<void> {
    this.nativeWorker.initiateShutdown();
    await this.run();
  }

  /**
   * After a failure `run` waits for the native Worker to end, which may wait for an Activity poll that nobody makes any
   * more (TD-009, `docs/TEMPORAL-DEFECTS-LEDGER.md`). The SDK tells its state by this subject alone.
   */
  onFailed(tell: () => void): void {
    this.stateSubject.subscribe((state) => { if (state === "FAILED") tell(); });
  }
}

/**
 * `create` constructs the class it is called on, though its type names the SDK's. It asks for a connection, without which the SDK
 * opens one to this computer in the clear.
 */
export function openWorker(options: WorkerOptions & { readonly connection: NativeConnection }): Promise<OpenedWorker> {
  return DiscardableWorker.create(options) as Promise<DiscardableWorker>;
}
