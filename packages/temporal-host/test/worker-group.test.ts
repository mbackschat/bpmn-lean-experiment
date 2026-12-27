/** The rules by which one process's Workers serve together (`worker-group.ts`), on Workers that behave as the SDK's do. */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { GroupedWorker, WorkerState } from "../src/worker-group.ts";

const { workerGroup } = await import(new URL("../dist/worker-group.js", import.meta.url).href) as typeof import("../src/worker-group.ts");

/** A Worker as the SDK's: it drains once told to stop, until `drained`, and `fails` whenever a test says so. */
class Standing implements GroupedWorker {
  state: WorkerState = "INITIALIZED";
  stops = 0;
  private settle: { resolve: () => void; reject: (error: Error) => void } | undefined;

  getState(): WorkerState {
    return this.state;
  }

  run(): Promise<void> {
    this.state = "RUNNING";
    return new Promise((resolve, reject) => { this.settle = { resolve, reject }; });
  }

  shutdown(): void {
    if (this.state !== "RUNNING") throw new Error(`Not running. Current state: ${this.state}`);
    this.stops += 1;
    this.state = "DRAINING";
  }

  drained(): void {
    this.state = "STOPPED";
    this.settle?.resolve();
  }

  fails(message: string): void {
    this.state = "FAILED";
    this.settle?.reject(new Error(message));
  }
}

const three = () => [new Standing(), new Standing(), new Standing()] as const;
const turn = (): Promise<void> => new Promise((resolve) => setImmediate(resolve));

test("the group runs once each Worker runs, and one shutdown stops them all and waits for the last", async () => {
  const workers = three();
  const group = workerGroup(workers);
  assert.equal(group.getState(), "INITIALIZED");
  assert.throws(() => { group.shutdown(); }, /do not run yet/u);
  let over = false;
  const running = group.run().then(() => { over = true; });
  assert.equal(group.getState(), "RUNNING");
  group.shutdown();
  group.shutdown();
  assert.deepEqual(workers.map(({ stops }) => stops), [1, 1, 1], "a second shutdown reaches no Worker again");
  workers[0].drained();
  workers[2].drained();
  await turn();
  assert.deepEqual([over, group.getState()], [false, "DRAINING"], "one Worker still has work under way");
  workers[1].drained();
  await running;
  assert.equal(group.getState(), "STOPPED");
});

test("a Worker that fails stops the others, whose work ends first, and the group fails with the first failure", async () => {
  const workers = three();
  const group = workerGroup(workers);
  const running = group.run();
  let settled = false;
  running.catch(() => { settled = true; });
  workers[1].fails("lost its server");
  await turn();
  assert.deepEqual([workers[0].stops, workers[2].stops, group.getState(), settled], [1, 1, "FAILED", false]);
  workers[0].fails("lost it too");
  workers[2].drained();
  await assert.rejects(running, /lost its server/u);
});

test("a Worker that stops by itself stops the others", async () => {
  const workers = three();
  const running = workerGroup(workers).run();
  workers[0].drained();
  await turn();
  assert.deepEqual([workers[1].stops, workers[2].stops], [1, 1]);
  workers[1].drained();
  workers[2].drained();
  await running;
});
