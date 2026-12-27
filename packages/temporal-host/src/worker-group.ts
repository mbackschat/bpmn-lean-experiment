/**
 * Several Workers of one process that serve together or not at all. It knows Temporal's Workers only by the three
 * methods below, so its rules are tested without a server.
 */

/** What the group uses of the SDK's `Worker`, as of 1.27.0: `run` is `RUNNING` before it returns, and `shutdown` throws outside it. */
export interface GroupedWorker {
  run(): Promise<void>;
  shutdown(): void;
  getState(): WorkerState;
}

/** The SDK's `State`, which `worker.ts` holds this against where it groups the SDK's Workers. */
export type WorkerState = "INITIALIZED" | "RUNNING" | "STOPPING" | "DRAINING" | "DRAINED" | "STOPPED" | "FAILED";

/** The states from the one that says most about a group to the one that needs every Worker. */
const telling: readonly WorkerState[] = ["FAILED", "STOPPING", "DRAINING", "DRAINED", "STOPPED", "INITIALIZED", "RUNNING"];

/**
 * `workers` as one. `run` starts all of them and settles when the last has stopped, with the failure of the first that
 * failed; one that ends for whatever reason stops the others, so a process never goes on serving a part of its work.
 * `shutdown` stops them all and may be called again; as with one Worker, calling it before `run` is an error.
 * `getState` is `RUNNING` only while each of them runs.
 */
export function workerGroup(workers: readonly GroupedWorker[]): GroupedWorker {
  const getState = (): WorkerState => {
    const states = new Set(workers.map((worker) => worker.getState()));
    return telling.find((state) => states.has(state)) ?? "STOPPED";
  };
  const stop = (): void => {
    for (const worker of workers) if (worker.getState() === "RUNNING") worker.shutdown();
  };
  return {
    getState,
    shutdown: () => {
      if (getState() === "INITIALIZED") throw new Error("the Workers do not run yet");
      stop();
    },
    run: async () => {
      const failures: unknown[] = [];
      await Promise.all(workers.map((worker) => worker.run().catch((error: unknown) => { failures.push(error); }).then(stop)));
      if (failures.length > 0) throw failures[0];
    },
  };
}
