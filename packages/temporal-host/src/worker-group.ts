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

/** A Worker that a group owns from the moment it is open. */
export interface OpenedWorker extends GroupedWorker {
  /** Ends a Worker that never ran, without a poll, so that its connection can be closed. */
  discard(): Promise<void>;
}

/** The SDK's `State`, which `sdk-worker.ts` holds this against where it extends the SDK's Worker. */
export type WorkerState = "INITIALIZED" | "RUNNING" | "STOPPING" | "DRAINING" | "DRAINED" | "STOPPED" | "FAILED";

/** The states from the one that says most about a group to the one that needs every Worker. */
const telling: readonly WorkerState[] = ["FAILED", "STOPPING", "DRAINING", "DRAINED", "STOPPED", "INITIALIZED", "RUNNING"];

/**
 * The one failure of `failures`, or all of them with the first as the cause: what fails later is often what the first one
 * left behind, such as a Worker that cannot be ended.
 */
export function combined(failures: readonly [unknown, ...unknown[]]): unknown {
  const [first, ...later] = failures;
  if (later.length === 0) return first;
  const text = (error: unknown): string => error instanceof Error ? error.message : String(error);
  return new AggregateError(later, later.reduce<string>((told, error) => `${told}; then: ${text(error)}`, text(first)), { cause: first });
}

/** `task`, whose failure goes to `failures`, one that is thrown at once included. */
async function attempt(task: () => Promise<void>, failures: unknown[]): Promise<void> {
  try {
    await task();
  } catch (error) {
    failures.push(error);
  }
}

/**
 * The Workers of `openings` as one group, none of which runs yet. When one does not open, every other is still waited for
 * and discarded, since each holds the connection they share, and only then the group fails.
 */
export async function openWorkers(openings: readonly (() => Promise<OpenedWorker>)[]): Promise<GroupedWorker> {
  const opened = new Map<number, OpenedWorker>();
  const failures: unknown[] = [];
  await Promise.all(openings.map((open, index) => attempt(async () => { opened.set(index, await open()); }, failures)));
  const workers = openings.flatMap((_, index) => opened.get(index) ?? []);
  if (failures.length === 0) return workerGroup(workers);
  await Promise.all(workers.map((worker) => attempt(() => worker.discard(), failures)));
  throw combined(failures as [unknown, ...unknown[]]);
}

/**
 * `workers` as one. `run` starts all of them and settles when the last has stopped, with the first failure and any later
 * ones (`combined`); one that ends for whatever reason stops the others, so a process never goes on serving a part of its
 * work, and discards those that did not start yet.
 * `shutdown` stops them all and may be called again; as with one Worker, calling it before `run` is an error.
 * `getState` is `RUNNING` only while each of them runs.
 */
export function workerGroup(workers: readonly OpenedWorker[]): GroupedWorker {
  const getState = (): WorkerState => {
    const states = new Set(workers.map((worker) => worker.getState()));
    return telling.find((state) => states.has(state)) ?? "STOPPED";
  };
  let over = false;
  const stop = (): void => {
    over = true;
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
      await Promise.all(workers.map((worker) => attempt(async () => {
        try {
          await (over ? worker.discard() : worker.run());
        } finally {
          stop();
        }
      }, failures)));
      if (failures.length > 0) throw combined(failures as [unknown, ...unknown[]]);
    },
  };
}
