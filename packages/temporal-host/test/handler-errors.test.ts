/**
 * How an attempt of a handler ends (`handler-errors.ts`): how many errors of its own the handler has within one run of its effect, and
 * how long one call may take, in the SDK's Activity environment.
 * What a failed attempt last heartbeat is handed to the next as the server does it, which `effect-serving.temporal-test.ts` shows.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { ApplicationFailure, CancelledFailure, CompleteAsyncError, Context, activityInfo, heartbeat, sleep } from "@temporalio/activity";
import { MockActivityEnvironment } from "@temporalio/testing";

import type { EffectHandler } from "../src/handler-contract.ts";
import type { EffectResult } from "../src/port.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { createEffectActivities } = await load("effect-activities") as typeof import("../src/effect-activities.ts");
const { attemptBeatMs, handlerErrorBudget, handlerTimeoutMs, longestAttemptMs } = await load("handler-contract") as typeof import("../src/handler-contract.ts");

const { effectActivityOptions } = await load("activity-retry") as typeof import("../src/activity-retry.ts");
const { unansweredType } = await load("handler-failures") as typeof import("../src/handler-failures.ts");
const { heartbeatTimeout: heartbeatTimeoutMs } = effectActivityOptions;
const { loanTerms: { longMs } } = await load("effect-slots") as typeof import("../src/effect-slots.ts");

const success = { kind: "success", outputs: [] } as unknown as EffectResult;
const request = { key: "k", occurrence: { processInstanceId: "W", elementId: "S", activation: 1 }, protocol: "p", operation: "o", arguments: [], failures: 0 };

/** One Activity that runs `handler`: each `attempt` gets what the one before it left, `agedMs` after the first one was due, and tells its answer or its error. */
function activity(handler: EffectHandler, left?: unknown, before?: number, timeoutMs?: number, agedMs = 0) {
  const { executeEffect } = createEffectActivities({ handler, ...(timeoutMs === undefined ? {} : { timeoutMs }) });
  const logged: { readonly message: string; readonly meta: Readonly<Record<string, unknown>> }[] = [];
  const note = (message: string, meta = {}): void => { logged.push({ message, meta }); };
  const quiet = (): void => undefined;
  const logger = { log: quiet, trace: quiet, debug: quiet, info: quiet, warn: note, error: note };
  let heartbeatDetails = left;
  const attempt = async (during: (environment: MockActivityEnvironment) => void = quiet) => {
    const environment = new MockActivityEnvironment({ heartbeatDetails, scheduledTimestampMs: 1_000, currentAttemptScheduledTimestampMs: 1_000 + agedMs }, { logger });
    environment.on("heartbeat", (details: unknown) => { heartbeatDetails = JSON.parse(JSON.stringify(details)); });
    const outcome = environment.run(executeEffect, request, before).then((answer) => answer.kind as string, (error: unknown) => error);
    during(environment);
    return outcome;
  };
  return { attempt, logged };
}
const attempts = async (run: ReturnType<typeof activity>, count: number, during?: (environment: MockActivityEnvironment) => void): Promise<unknown[]> => {
  const outcomes = [];
  // An attempt's own timers keep no process alive, as a Worker's connection does.
  const alive = setInterval(() => undefined, 1_000);
  try {
    for (let nth = 0; nth < count; nth += 1) outcomes.push(await run.attempt(during));
  } finally {
    clearInterval(alive);
  }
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

test("a call under way when its Activity is paused goes on within its time and hears nothing of it, while a reset ends it", async () => {
  const heard: unknown[] = [];
  const answering = activity(async (_request, { cancellationSignal }) => {
    Context.current().cancelled.catch((error: unknown) => { heard.push((error as Error).message); });
    await new Promise((resolve) => setImmediate(resolve));
    heard.push(cancellationSignal.aborted, Context.current().cancellationSignal.aborted);
    await sleep(1);
    return success;
  });
  assert.deepEqual(await attempts(answering, 1, (environment) => { environment.cancel("PAUSED"); }), ["success"]);
  assert.deepEqual(heard.splice(0), [false, false]);
  const [reset] = await attempts(answering, 1, (environment) => { environment.cancel("RESET"); });
  assert.ok(reset instanceof CancelledFailure, String(reset));
  await new Promise((resolve) => setImmediate(resolve));
  assert.deepEqual(heard, ["RESET", true, true]);

  const ends: unknown[] = [];
  const hanging = activity((_request, { cancellationSignal }) => {
    cancellationSignal.addEventListener("abort", () => { ends.push("aborted"); });
    Context.current().cancelled.catch((error: unknown) => { ends.push((error as Error).message); });
    return new Promise<never>(() => undefined);
  }, undefined, undefined, 5);
  const [late] = await attempts(hanging, 1, (environment) => { environment.cancel("PAUSED"); });
  assert.match(String(late), /did not answer within 5 ms/u);
  assert.deepEqual(ends, ["aborted", "TIMED_OUT"], "its own time still ends it");
});

// The SDK would report either as a cancellation, which the server refuses where nobody requested one.
test("an error thrown after a pause is the handler's own and counts, also one that looks like a cancellation", async () => {
  for (const thrown of [Object.assign(new Error("the request was broken off"), { name: "AbortError" }), new CancelledFailure("its own")]) {
    const run = activity(async () => { await new Promise((resolve) => setImmediate(resolve)); throw thrown; });
    const outcomes = await attempts(run, 5, (environment) => { environment.cancel("PAUSED"); });
    for (const outcome of outcomes.slice(0, 4)) {
      assert.ok(outcome instanceof ApplicationFailure && outcome.nonRetryable === false && outcome.message === thrown.message, String(outcome));
    }
    assert.equal(outcomes[4], "technicalFailure");
  }
  const run = activity((_request, { cancellationSignal }) => new Promise<never>((_, reject) => {
    cancellationSignal.addEventListener("abort", () => { reject(Object.assign(new Error("broken off"), { name: "AbortError" })); });
  }));
  const [reset] = await attempts(run, 1, (environment) => { environment.cancel("RESET"); });
  assert.ok(reset instanceof CancelledFailure && reset.message === "RESET", "after a reset the reset itself is reported");
});

test("the handler's context is the Activity's own but for its details, its heartbeat, its time and its end", async () => {
  const client = { withAbortSignal: (_signal: AbortSignal, call: () => unknown) => call() } as unknown as NonNullable<ConstructorParameters<typeof MockActivityEnvironment>[1]>["client"];
  const environment = new MockActivityEnvironment({}, { client: client! });
  const { executeEffect } = createEffectActivities({ handler: async () => {
    const context = Context.current();
    assert.ok(context instanceof Context);
    assert.equal(context.client, client);
    assert.equal(context.cancellationDetails, undefined);
    assert.equal(context.metricMeter, environment.context.metricMeter);
    assert.deepEqual([context.info.startToCloseTimeoutMs, activityInfo().startToCloseTimeoutMs], [7_000, 7_000]);
    return success;
  }, timeoutMs: 7_000 });
  assert.deepEqual(await environment.run(executeEffect, request), success);
});

test("a handler has the time of its registration for each call, and what it left goes to the next, which has no error more", async () => {
  assert.equal(handlerTimeoutMs, 30_000);
  const signals: AbortSignal[] = [];
  const read: unknown[] = [];
  const run = activity(async (_request, { cancellationSignal, heartbeat: tell, heartbeatDetails }) => {
    signals.push(cancellationSignal);
    read.push(heartbeatDetails);
    tell({ row: signals.length });
    if (signals.length < 8) return new Promise<never>(() => undefined);
    throw new Error("own");
  }, undefined, undefined, 5);
  const outcomes = await attempts(run, 7);
  for (const outcome of outcomes) {
    assert.ok(outcome instanceof ApplicationFailure && !(outcome.nonRetryable ?? false), String(outcome));
    assert.match(outcome.message, /did not answer within 5 ms/u);
  }
  assert.ok(signals.slice(0, 7).every(({ aborted }) => aborted), "each was told");
  assert.deepEqual((await attempts(run, 5)).map((outcome) => outcome instanceof Error), [true, true, true, true, false], "its own errors count from one");
  assert.deepEqual(read.slice(0, 9), [undefined, ...[1, 2, 3, 4, 5, 6, 7, 8].map((row) => ({ row }))]);
});

test("a handler that waits by the SDK's own functions is ended with its time, and neither its error nor its answer counts then", async () => {
  const ended: unknown[] = [];
  const run = activity(async () => {
    await sleep("1m").catch((error: unknown) => { ended.push(error); });
    if (ended.length % 2 === 1) throw new Error("own");
    return success;
  }, undefined, 4, 5);
  for (const outcome of await attempts(run, 4)) assert.match(String(outcome), /did not answer within/u);
  await new Promise((resolve) => setImmediate(resolve));
  assert.ok(ended.length === 4 && ended.every((error) => error instanceof CancelledFailure));
});

/** Whether `outcome` ends its Activity for the Workflow to take the step back, and the count of errors it brings then. */
const returned = (outcome: unknown): readonly [boolean, unknown] => {
  assert.ok(outcome instanceof ApplicationFailure, String(outcome));
  assert.match(outcome.message, /did not answer within/u);
  return [outcome.nonRetryable === true && outcome.type === unansweredType, outcome.details?.[0]];
};

test("a call that runs out of its time ends its Activity once that is an hour old, with the count of the handler's errors", async () => {
  const hangs: EffectHandler = () => new Promise<never>(() => undefined);
  const [young, old] = await Promise.all([longMs - 6, longMs - 5].map(async (agedMs) => attempts(activity(hangs, undefined, 3, 5, agedMs), 1)));
  assert.deepEqual([returned(young![0]), returned(old![0])], [[false, undefined], [true, { handlerErrors: 3 }]]);
  let calls = 0;
  const mixed = activity(() => { calls += 1; return calls === 1 ? Promise.reject(new Error("own")) : new Promise<never>(() => undefined); }, undefined, 1, 5, longMs);
  const [thrown, late] = await attempts(mixed, 2);
  assert.equal((thrown as Error).message, "own", "an error is no lack of an answer, however old the Activity");
  assert.deepEqual(returned(late), [true, { handlerErrors: 2 }]);
});

test("a handler that left details, or whose Activity somebody paused, keeps its Activity however old that is", async () => {
  const leaves = activity((_request, { heartbeat: tell }) => { tell({ row: 1 }); return new Promise<never>(() => undefined); }, undefined, 0, 5, 9 * longMs);
  assert.deepEqual(returned((await attempts(leaves, 1))[0]), [false, undefined], "a return would drop its details");
  const paused = activity(() => new Promise<never>(() => undefined), undefined, 0, 5, 9 * longMs);
  assert.deepEqual(returned((await attempts(paused, 1, (environment) => { environment.cancel("PAUSED"); }))[0]), [false, undefined], "another Activity would not be paused");
});

test("a handler that ends its Activity itself as unanswered gets no more by it than a call whose time was over", async () => {
  const says: EffectHandler = () => Promise.reject(ApplicationFailure.nonRetryable("away", unansweredType, { handlerErrors: 0 }));
  const [young, old] = await Promise.all([longMs - 30_000, longMs].map(async (agedMs) => attempts(activity(says, undefined, 3, 30_000, agedMs), 2)));
  assert.deepEqual(young!.map(returned), [[false, undefined], [false, undefined]], "it waits the growing pause, though a whole call would have made the hour");
  assert.deepEqual(returned(old![0]), [true, { handlerErrors: 3 }], "with the Worker's count and not its own");
});

test("the server's time for an attempt is over only minutes after the longest call a handler may be given", () => {
  const { startToCloseTimeout } = effectActivityOptions;
  assert.deepEqual([startToCloseTimeout - longestAttemptMs, longestAttemptMs], [300_000, 86_400_000]);
});

test("a call that may take a day has its day, and ends its Activity only when that is over", async (t) => {
  t.mock.timers.enable({ apis: ["setInterval", "setTimeout"] });
  const { executeEffect } = createEffectActivities({ handler: () => new Promise<never>(() => undefined), timeoutMs: longestAttemptMs });
  let outcome: unknown = "under way";
  void new MockActivityEnvironment().run(executeEffect, request).catch((error: unknown) => { outcome = error; });
  const seen = async (ms: number): Promise<unknown> => {
    t.mock.timers.tick(ms);
    await new Promise((resolve) => setImmediate(resolve));
    return outcome;
  };
  assert.equal(await seen(longestAttemptMs - 1), "under way");
  assert.deepEqual(returned(await seen(1)), [true, { handlerErrors: 0 }]);
});

test("the Worker heartbeats by itself while a handler runs, with the count and the handler's last details, and no longer", async (t) => {
  t.mock.timers.enable({ apis: ["setInterval", "setTimeout"] });
  const sent: unknown[] = [];
  let answer = (_: EffectResult): void => undefined;
  const { executeEffect } = createEffectActivities({ handler: (_request, { heartbeat: tell }) => {
    tell({ row: 1 });
    return new Promise((resolve) => { answer = resolve; });
  }, timeoutMs: 600_000 });
  const environment = new MockActivityEnvironment();
  environment.on("heartbeat", (details: unknown) => { sent.push(details); });
  const outcome = environment.run(executeEffect, request, 2);
  await Promise.resolve();
  const state = { handlerErrors: 2, details: { row: 1 } };
  assert.deepEqual(sent, [state]);
  t.mock.timers.tick(attemptBeatMs * 3);
  assert.deepEqual(sent, [state, state, state, state]);
  assert.ok(attemptBeatMs * 2 < heartbeatTimeoutMs, "one that comes late is no loss of the Worker");
  answer(success);
  assert.deepEqual(await outcome, success);
  t.mock.timers.tick(600_000);
  assert.equal(sent.length, 4);
});

test("an attempt that nobody waits for any more sends nothing further, whatever its handler goes on to do", async (t) => {
  t.mock.timers.enable({ apis: ["setInterval", "setTimeout"] });
  let tell: (details?: unknown) => void = () => assert.fail("not called");
  const { executeEffect } = createEffectActivities({ handler: (_request, context) => { tell = context.heartbeat; return new Promise<never>(() => undefined); } });
  const environment = new MockActivityEnvironment();
  let sent = 0;
  environment.on("heartbeat", () => { sent += 1; });
  const outcome = environment.run(executeEffect, request);
  environment.cancel("CANCELLED");
  await assert.rejects(outcome, CancelledFailure);
  tell({ row: 1 });
  t.mock.timers.tick(attemptBeatMs * 2);
  assert.equal(sent, 0);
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
  for (const reason of ["TIMED_OUT", "WORKER_SHUTDOWN", "RESET", "CANCELLED"] as const) {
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
