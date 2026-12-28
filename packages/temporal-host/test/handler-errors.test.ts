/**
 * How many errors of its own a handler has within one run of its effect (`handler-errors.ts`), in the SDK's Activity environment.
 * What a failed attempt last heartbeat is handed to the next as the server does it, which `effect-serving.temporal-test.ts` shows.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { ApplicationFailure, CompleteAsyncError, Context, activityInfo, heartbeat } from "@temporalio/activity";
import { MockActivityEnvironment } from "@temporalio/testing";

import type { EffectHandler } from "../src/handler-contract.ts";
import type { EffectResult } from "../src/port.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { createEffectActivities } = await load("effect-activities") as typeof import("../src/effect-activities.ts");
const { handlerErrorBudget } = await load("handler-contract") as typeof import("../src/handler-contract.ts");

const success = { kind: "success", outputs: [] } as unknown as EffectResult;
const request = { key: "k", occurrence: { processInstanceId: "W", elementId: "S", activation: 1 }, protocol: "p", operation: "o", arguments: [], failures: 0 };

/** One Activity that runs `handler`: each `attempt` gets what the one before it left, and tells its answer or its error. */
function activity(handler: EffectHandler, left?: unknown, before?: number) {
  const { executeEffect } = createEffectActivities(handler);
  const logged: { readonly message: string; readonly meta: Readonly<Record<string, unknown>> }[] = [];
  const note = (message: string, meta = {}): void => { logged.push({ message, meta }); };
  const quiet = (): void => undefined;
  const logger = { log: quiet, trace: quiet, debug: quiet, info: quiet, warn: note, error: note };
  let heartbeatDetails = left;
  const attempt = async (during: (environment: MockActivityEnvironment) => void = quiet) => {
    const environment = new MockActivityEnvironment({ heartbeatDetails }, { logger });
    environment.on("heartbeat", (details: unknown) => { heartbeatDetails = JSON.parse(JSON.stringify(details)); });
    const outcome = environment.run(executeEffect, request, before).then((answer) => answer.kind as string, (error: unknown) => error);
    during(environment);
    return outcome;
  };
  return { attempt, logged };
}
const attempts = async (run: ReturnType<typeof activity>, count: number): Promise<unknown[]> => {
  const outcomes = [];
  for (let nth = 0; nth < count; nth += 1) outcomes.push(await run.attempt());
  return outcomes;
};

test("the fifth error a handler throws in one run is its technical failure, and each before it fails its attempt as it is", async () => {
  assert.equal(handlerErrorBudget, 5);
  const errors = Array.from({ length: 5 }, (_, index) => new Error(`error ${String(index + 1)}`));
  let calls = 0;
  // Thrown before a promise as well, as a handler that is no async function does.
  const run = activity(() => { throw errors[calls++]!; });
  assert.deepEqual(await attempts(run, 5), [...errors.slice(0, 4), "technicalFailure"]);
  const told = run.logged.filter(({ message }) => message !== "Activity failed");
  assert.deepEqual(told.map(({ meta }) => [meta["handlerErrors"], meta["error"]]), [[5, errors[4]]], "a returned failure logs nothing by itself");
});

test("an Activity goes on from the errors its run had under those before it, and from its own attempts' count once there is one", async () => {
  let calls = 0;
  const run = activity(() => { calls += 1; throw new Error("always"); }, undefined, 3);
  const outcomes = await attempts(run, 2);
  assert.deepEqual([calls, (outcomes[0] as Error).message, outcomes[1]], [2, "always", "technicalFailure"]);
});

test("a handler keeps its own heartbeats beside the count: it reads back what it left, and never the count", async () => {
  const read: unknown[] = [];
  let calls = 0;
  const run = activity(async () => {
    calls += 1;
    read.push(activityInfo().heartbeatDetails, Context.current().info.heartbeatDetails);
    if (calls === 2) heartbeat({ row: 1 });
    if (calls === 3) Context.current().heartbeat({ row: 2 });
    if (calls === 4) heartbeat();
    throw new Error("again");
  });
  const outcomes = await attempts(run, 5);
  assert.deepEqual(read, [undefined, undefined, undefined, undefined, { row: 1 }, { row: 1 }, { row: 2 }, { row: 2 }, undefined, undefined]);
  assert.deepEqual([outcomes.length, outcomes[4]], [5, "technicalFailure"]);
});

test("a handler heartbeats, goes on and learns of its end by what it is given, and a library that asks Temporal finds the same", async () => {
  const read: unknown[] = [];
  let calls = 0;
  const run = activity(async (_request, { heartbeat: tell, heartbeatDetails, cancellationSignal }) => {
    calls += 1;
    read.push([heartbeatDetails, activityInfo().heartbeatDetails, Context.current().cancellationSignal === cancellationSignal]);
    if (calls === 1) tell({ row: 1 });
    if (calls === 2) heartbeat({ row: 2 });
    if (calls === 3) {
      tell({ row: 3 });
      // The Worker is lost: this heartbeat is the last that anybody hears of the attempt.
      return new Promise<never>(() => undefined);
    }
    throw new Error("again");
  });
  const before = await attempts(run, 2);
  void run.attempt();
  await new Promise((resolve) => setImmediate(resolve));
  const after = await attempts(run, 3);
  assert.deepEqual(read, [undefined, ...[1, 2, 3, 3, 3].map((row) => ({ row }))].map((details) => [details, details, true]));
  assert.deepEqual([...before, ...after].map((outcome) => outcome instanceof Error), [true, true, true, true, false]);
  assert.equal(after[2], "technicalFailure", "neither way takes an error back");
});

test("the signal a handler is given aborts when its attempt is over", async () => {
  const seen: boolean[] = [];
  const run = activity(async (_request, { cancellationSignal }) => {
    seen.push(cancellationSignal.aborted);
    await new Promise((resolve) => { cancellationSignal.addEventListener("abort", resolve); });
    seen.push(cancellationSignal.aborted);
    return success;
  });
  await run.attempt((environment) => { environment.cancel("TIMED_OUT"); });
  await new Promise((resolve) => setImmediate(resolve));
  assert.deepEqual(seen, [false, true]);
});

test("the handler's context is the Activity's own but for its details and its heartbeat", async () => {
  const client = { withAbortSignal: (_signal: AbortSignal, call: () => unknown) => call() } as unknown as NonNullable<ConstructorParameters<typeof MockActivityEnvironment>[1]>["client"];
  const environment = new MockActivityEnvironment({}, { client: client! });
  const { executeEffect } = createEffectActivities(async () => {
    const context = Context.current();
    assert.ok(context instanceof Context);
    assert.equal(context.client, client);
    assert.equal(context.cancellationDetails, undefined);
    assert.equal(context.cancellationSignal, environment.context.cancellationSignal);
    return success;
  });
  assert.deepEqual(await environment.run(executeEffect, request), success);
});

test("details that a handler changes in place and never sends are not handed on", async () => {
  const read: unknown[] = [];
  const run = activity(async () => {
    const details = activityInfo().heartbeatDetails as { row: number } | undefined;
    read.push(details?.row);
    if (details === undefined) heartbeat({ row: 1 });
    else details.row += 10;
    throw new Error("again");
  });
  await attempts(run, 4);
  assert.deepEqual(read, [undefined, 1, 1, 1]);
});

test("a heartbeat that comes after the handler threw does not take its error back", async () => {
  const run = activity(async () => {
    // The throw is caught before this runs.
    setImmediate(heartbeat, "late");
    throw new Error("own");
  });
  const outcomes = [];
  for (let nth = 0; nth < 5; nth += 1) {
    outcomes.push(await run.attempt());
    await new Promise((resolve) => setTimeout(resolve, 5));
  }
  assert.equal(outcomes[4], "technicalFailure");
});

test("a handler that wants its Activity completed from outside is refused for good, at whatever count, and told why", async () => {
  for (const before of [0, 4]) {
    let calls = 0;
    const run = activity(async () => { throw calls++ < before ? new Error("own") : new CompleteAsyncError(); });
    await attempts(run, before);
    const refusal = await run.attempt();
    assert.ok(refusal instanceof ApplicationFailure, String(refusal));
    assert.deepEqual([refusal.type, refusal.nonRetryable], ["CompleteAsyncError", true]);
    assert.match(refusal.message, /must return its answer/u);
  }
});

test("a heartbeat may carry any JSON value, and a member without a value reads the same", async () => {
  for (const details of [null, "text", 1.5, false, [], [1, [null]], { row: 1, next: undefined, inner: { list: ["a"] } }, Object.assign(Object.create(null), { row: 1 })]) {
    const seen: unknown[] = [];
    const run = activity(async () => {
      seen.push(activityInfo().heartbeatDetails);
      heartbeat(details);
      throw new Error("own");
    });
    await attempts(run, 2);
    assert.deepEqual(seen[1], JSON.parse(JSON.stringify(details)));
  }
});

test("a heartbeat the count could not travel with, or JSON would change, is refused in the handler, whose error it then is", async () => {
  class Place { readonly row = 1; }
  const cyclic: unknown[] = [];
  cyclic.push(cyclic);
  for (const details of [1n, () => undefined, Symbol("s"), "x".repeat(70_000), new Uint8Array([1, 2]), new ArrayBuffer(2), new Map([["row", 1]]), new Set([1]), new Date(0),
    new Place(), Number.NaN, Infinity, [undefined], new Array(2), { inner: { bytes: Buffer.from("b") } }, { call: () => 1 }, cyclic]) {
    let refused: unknown;
    const run = activity(async () => {
      heartbeat("kept");
      try { heartbeat(details); } catch (error) { refused = error; throw error; }
      return success;
    });
    const outcomes = await attempts(run, 5);
    assert.ok(refused instanceof TypeError);
    assert.equal(outcomes[4], "technicalFailure");
  }
});

test("only the handler's own errors count: none of an attempt that is over or whose Worker stops, none that is final, and no answer the host refuses", async () => {
  const failing = { throws: (): unknown => new Error("own") };
  const run = activity(async () => {
    await new Promise((resolve) => setImmediate(resolve));
    const next = failing.throws();
    if (next instanceof Error) throw next;
    return next as EffectResult;
  });
  await attempts(run, 4);
  const own = failing.throws;
  for (const reason of ["TIMED_OUT", "WORKER_SHUTDOWN", "CANCELLED"] as const) {
    assert.ok(await run.attempt((environment) => { environment.cancel(reason); }) instanceof Error, reason);
  }
  const final = ApplicationFailure.nonRetryable("the account is closed");
  failing.throws = () => final;
  assert.equal(await run.attempt(), final);
  failing.throws = () => ({ kind: "none known" });
  assert.equal((await run.attempt() as ApplicationFailure).type, "malformed-effect-result");
  failing.throws = own;
  assert.equal(await run.attempt(), "technicalFailure", "the fifth of its own");
});

test("a count nobody can read begins anew", async () => {
  for (const left of [null, "text", [4], { handlerErrors: -1 }, { handlerErrors: "4" }, { row: 4 }]) {
    const seen: unknown[] = [];
    const run = activity(async () => { seen.push(activityInfo().heartbeatDetails); throw new Error("own"); }, left);
    const outcomes = await attempts(run, 5);
    assert.deepEqual([outcomes.map((outcome) => outcome instanceof Error), outcomes[4], seen[0]], [[true, true, true, true, false], "technicalFailure", undefined]);
  }
});
