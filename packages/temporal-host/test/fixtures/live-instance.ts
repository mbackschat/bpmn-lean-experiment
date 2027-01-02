/** What the hosted tests share to serve an instance on a real server and to wait for what it shows. */
import type { HostSnapshot } from "@bpmn-lean/temporal-host/client";
import { createHostWorker } from "@bpmn-lean/temporal-host/worker";

const deadlineMs = 20_000;

/** What names the handler of a plain Service Task (`service-tasks.ts`, `service`). */
export const probe = { protocol: "urn:bpmn-lean:effect-protocol:activity-v1", operation: "urn:bpmn-lean:effect-operation:probe-v1" };

export const hasUserTask = (name: string) => (snapshot: HostSnapshot): boolean =>
  snapshot.view?.openWaits.some((wait) => wait.id.elementId === name) ?? false;

export async function until<T>(label: string, read: () => Promise<T>, done: (value: T) => boolean, withinMs = deadlineMs): Promise<T> {
  const stop = Date.now() + withinMs;
  for (;;) {
    const value = await read();
    if (done(value)) return value;
    if (Date.now() > stop) throw new Error(`${label} not reached within ${String(withinMs)} ms`);
    await new Promise((resolve) => setTimeout(resolve, 50));
  }
}

type WorkerOptions = Parameters<typeof createHostWorker>[0];

/** Lets a Worker with `effects`, `callsPerHandler` of each at once, serve `queue` while `work` goes on. */
export async function servedBy(connection: WorkerOptions["connection"], queue: string, effects: WorkerOptions["effects"], work: () => Promise<void>, callsPerHandler = 1): Promise<void> {
  const serving = await createHostWorker({ connection, taskQueue: queue, scriptTimeoutMs: 1_000, callsPerHandler, effects });
  const over = serving.run();
  try {
    await work();
  } finally {
    serving.shutdown();
    await over;
  }
}
