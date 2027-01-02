/**
 * Several Workers of one process that serve together or not at all. It knows Temporal's Workers only by the methods
 * below, so its rules are tested without a server.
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
  /** Calls `tell` once the Worker is `FAILED`, in that same turn: its `run` may stay pending from then on (`sdk-worker.ts`). */
  onFailed(tell: () => void): void;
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

/** How long a failed Worker's `run` may take to tell the reason, which it does at once where it does at all (SDK 1.27.0, measured on 2026-12-27 for a failure beside an open poll). */
const reasonMs = 1_000;

/**
 * `workers` as one. `run` starts all of them and settles when the last has stopped, with the first failure and any later
 * ones (`combined`); one that ends or fails for whatever reason stops the others, so a process never goes on serving a
 * part of its work, and discards those that did not start yet. A failed one counts as stopped though its own `run` never
 * settles; it then still holds its connection, which cannot be closed.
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
      // In the order in which the Workers failed: a reason that comes later takes the place its Worker already has.
      const failures = new Map<OpenedWorker, unknown>();
      await Promise.all(workers.map(async (worker) => {
        let waiting: ReturnType<typeof setTimeout> | undefined;
        try {
          if (over) return await worker.discard();
          const givenUp = new Promise<void>((resolve) => {
            worker.onFailed(() => {
              failures.set(worker, new Error("a Worker failed and its run did not end; the Worker's log entry \"Worker failed\" names the reason"));
              waiting = setTimeout(resolve, reasonMs);
              stop();
            });
          });
          await Promise.race([worker.run(), givenUp]);
        } catch (error) {
          failures.set(worker, error);
        } finally {
          clearTimeout(waiting);
          stop();
        }
      }));
      if (failures.size > 0) throw combined([...failures.values()] as [unknown, ...unknown[]]);
    },
  };
}
