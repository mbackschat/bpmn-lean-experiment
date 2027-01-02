/** The rules by which one process's Workers serve together (`worker-group.ts`), on Workers that behave as the SDK's do. */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { OpenedWorker, WorkerState } from "../src/worker-group.ts";

const { openWorkers, workerGroup } = await import(new URL("../dist/worker-group.js", import.meta.url).href) as typeof import("../src/worker-group.ts");

/** A Worker as the SDK's: it drains once told to stop, until `drained`, and `fails` whenever a test says so. */
class Standing implements OpenedWorker {
  state: WorkerState = "INITIALIZED";
  runs = 0;
  stops = 0;
  discards = 0;
  /** What `discard` fails with. */
  stuck: Error | null = null;
  private readonly told: (() => void)[] = [];
  private settle: { resolve: () => void; reject: (error: Error) => void } | undefined;

  getState(): WorkerState {
    return this.state;
  }

  onFailed(tell: () => void): void {
    this.told.push(tell);
  }

  async discard(): Promise<void> {
    if (this.state !== "INITIALIZED") throw new Error(`Not new. Current state: ${this.state}`);
    this.discards += 1;
    await turn();
    if (this.stuck !== null) throw this.stuck;
    this.state = "STOPPED";
  }

  run(): Promise<void> {
    this.runs += 1;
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

  /** Fails as the SDK's does while a poll is still to be answered: its `run` stays pending. */
  failsWithoutEnd(): void {
    this.state = "FAILED";
    for (const tell of this.told) tell();
  }

  fails(message: string): void {
    this.failsWithoutEnd();
    this.ends(message);
  }

  /** The run of a failed Worker ends after all. */
  ends(message: string): void {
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

test("a Worker that fails while its run stays pending stops the others at once, and the group fails without that run", async (context) => {
  context.mock.timers.enable({ apis: ["setTimeout"] });
  const workers = three();
  const running = workerGroup(workers).run();
  let settled = false;
  running.catch(() => { settled = true; });
  workers[1].failsWithoutEnd();
  assert.deepEqual([workers[0].stops, workers[2].stops], [1, 1]);
  workers[0].fails("lost it too");
  await turn();
  context.mock.timers.tick(1_000);
  await turn();
  assert.equal(settled, false, "one Worker still has work under way");
  workers[2].drained();
  await assert.rejects(running, (error) => {
    assert.ok(error instanceof AggregateError);
    assert.match(error.message, /its run did not end.*; then: lost it too/u, "the first to fail is the cause, though its run tells nothing");
    return true;
  });
});

test("a group of one fails though the run of its Worker stays pending", async (context) => {
  context.mock.timers.enable({ apis: ["setTimeout"] });
  const [worker] = three();
  const running = workerGroup([worker]).run();
  running.catch(() => undefined);
  worker.failsWithoutEnd();
  await turn();
  context.mock.timers.tick(1_000);
  await assert.rejects(Promise.race([running, turn()]), /its run did not end/u);
});

test("a failed Worker whose run still ends gives its own reason, and no timer outlives the group", async () => {
  const timers = (): number => process.getActiveResourcesInfo().filter((name) => name === "Timeout").length;
  const before = timers();
  const [failing, other] = three();
  const running = workerGroup([failing, other]).run();
  running.catch(() => undefined);
  failing.failsWithoutEnd();
  other.drained();
  await turn();
  failing.ends("lost its server");
  await assert.rejects(running, /^Error: lost its server$/u);
  assert.equal(timers(), before);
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

test("a Worker that cannot be opened discards the others, one that opens later included, before the group fails with its reason", async () => {
  const [early, late] = three();
  const reason = new Error("no such Namespace");
  const opening = Promise.withResolvers<OpenedWorker>();
  let settled = false;
  const group = openWorkers([async () => early, () => Promise.reject(reason), () => opening.promise]);
  group.catch(() => { settled = true; });
  await turn();
  assert.equal(settled, false, "a Worker that may still open is waited for");
  opening.resolve(late);
  await assert.rejects(group, (error) => error === reason);
  assert.deepEqual([early, late].map(({ runs, discards, state }) => [runs, discards, state]), [[0, 1, "STOPPED"], [0, 1, "STOPPED"]]);
});

test("an opening that throws at once skips none of the others", async () => {
  const [before, after] = three();
  const reason = new Error("a bad option");
  await assert.rejects(openWorkers([async () => before, () => { throw reason; }, async () => after]), (error) => error === reason);
  assert.deepEqual([before.discards, after.discards], [1, 1]);
});

test("a Worker that cannot be discarded is reported with the first failure as the cause, and the others are discarded", async () => {
  const [stuck, other] = three();
  stuck.stuck = new Error("the native Worker is still in use");
  const reason = new Error("no such Namespace");
  await assert.rejects(openWorkers([async () => stuck, () => Promise.reject(reason), async () => other]), (error) => {
    assert.ok(error instanceof AggregateError);
    assert.deepEqual([error.cause, error.errors], [reason, [stuck.stuck]]);
    assert.match(error.message, /no such Namespace.*still in use/u);
    return true;
  });
  assert.equal(other.discards, 1);
});

test("Workers that all open are one group, none of which runs yet", async () => {
  const workers = three();
  const group = await openWorkers(workers.map((worker) => async () => worker));
  assert.deepEqual([group.getState(), ...workers.map(({ runs, discards }) => runs + discards)], ["INITIALIZED", 0, 0, 0]);
});

test("a Worker whose run throws at once stops those that run and discards those that do not yet", async () => {
  const [running, throwing, next] = three();
  throwing.run = () => { throw new Error("cannot run"); };
  const group = workerGroup([running, throwing, next]).run();
  group.catch(() => undefined);
  await turn();
  assert.deepEqual([running.stops, next.runs, next.discards], [1, 0, 1]);
  running.drained();
  await assert.rejects(group, /cannot run/u);
});
