/**
 * What an effect Activity gives its handler, a host refusal raised inside it, and why the Workflow holds the step for it.
 * The Activity half runs in the SDK's Activity environment; the Workflow half receives the failure in the form Temporal delivers it, an `ActivityFailure` whose
 * cause is the Activity's own `ApplicationFailure`. The hosted witness of the whole path is the effect-result test in
 * `host-capacity.temporal-test.ts`.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { CancelledFailure } from "@temporalio/activity";
import { MockActivityEnvironment } from "@temporalio/testing";
import { ActivityFailure, ApplicationFailure } from "@temporalio/workflow";

import type { EffectHandler } from "../src/handler-contract.ts";
import type { EffectResult, JsonValue } from "../src/port.ts";
import * as fx from "./fixtures/capacity-journey.ts";

const { createHostActivities } = await import(new URL("../dist/activities.js", import.meta.url).href) as
  typeof import("../src/activities.ts");
const { effectFailureCause } = await import(new URL("../dist/workflow-host.js", import.meta.url).href) as
  typeof import("../src/workflow-host.ts");

const request = {
  key: "effect-key",
  occurrence: { processInstanceId: fx.instanceId, elementId: "Send", activation: 1 },
  protocol: "urn:bpmn-lean:effect:probe-v1",
  operation: "",
  arguments: [],
  failures: 0,
};
/** The effect Activity over `effects`, called by the chain `workflowId` of `namespace`, as Temporal's `attempt` in the Run `runId`. */
const calledBy = (effects: EffectHandler, namespace = "default", workflowId = "W", { runId, attempt } = { runId: "r", attempt: 1 }) => {
  const { executeEffect } = createHostActivities({ effects, scriptTimeoutMs: 1_000 });
  return { executeEffect: (given: typeof request): Promise<EffectResult> =>
    new MockActivityEnvironment({ namespace, attempt, activityId: `${runId}/${String(attempt)}`, workflowExecution: { workflowId, runId } }).run(executeEffect, given) };
};
const answering = (outcome: JsonValue) => calledBy(async () => outcome as EffectResult);

/** The failure as the Workflow receives it: the server names the wrapper "Activity task failed". */
const delivered = (cause: Error): ActivityFailure =>
  new ActivityFailure("Activity task failed", "executeEffect", "1", "NON_RETRYABLE_FAILURE", "worker", cause);

test("a handler's idempotency key is one chain's in one Namespace, the same for every attempt and Run, and the request offers it no narrower one", async () => {
  const keyOf = async (namespace: string, workflowId: string, key = "effect-key", at?: { runId: string; attempt: number }): Promise<string> => {
    const seen: string[] = [];
    await calledBy(async (given, { idempotencyKey }) => {
      assert.ok(!("key" in given));
      seen.push(idempotencyKey);
      return fx.effectOutcomeAtBound(0) as EffectResult;
    }, namespace, workflowId, at).executeEffect({ ...request, key });
    return seen[0] ?? assert.fail("the handler was asked");
  };
  const key = await keyOf("default", "W");
  assert.equal(await keyOf("default", "W", "effect-key", { runId: "r2", attempt: 2 }), key);
  // Two populations give one instance identity each its own Workflow, and the effect key names only the instance.
  const others = [await keyOf("default", "W2"), await keyOf("other", "W"), await keyOf("default", "W", "effect-key-2")];
  assert.equal(new Set([key, ...others]).size, 4);
});

test("an effect result of exactly the bound returns, and one byte more fails the Activity for good with the bound's code", async () => {
  assert.deepEqual(await answering(fx.effectOutcomeAtBound(0)).executeEffect(request), fx.effectOutcomeAtBound(0));
  await assert.rejects(answering(fx.effectOutcomeAtBound(1)).executeEffect(request), (error: unknown) => {
    assert.ok(error instanceof ApplicationFailure);
    assert.deepEqual([error.type, error.nonRetryable], ["host.capacity.effectResult", true]);
    return true;
  });
});

test("an effect result over its bound holds the step as too large an answer, as the arrival loop does", async () => {
  const refusal = await answering(fx.effectOutcomeAtBound(1)).executeEffect(request).then(() => null, (error: unknown) => error);
  assert.ok(refusal instanceof ApplicationFailure);
  assert.deepEqual(effectFailureCause(delivered(refusal)), { reason: "answerTooLarge", received: "answer" });
});

test("an answer the kernel cannot read fails the Activity for good with the reason, and one it can read returns", async () => {
  const output = (name: string) => ({ name, value: { kind: "string", value: "v" } });
  const success = (...names: readonly string[]) => ({ kind: "success", outputs: names.map(output) });
  const failure = { kind: "businessFailure", code: "E", message: null, outputs: [] };
  const nestedLists = (depth: number): JsonValue => Array.from({ length: depth }).reduce<JsonValue>((inner) => ({ kind: "list", value: [inner] }), { kind: "null" });
  const repeated = "effect outputs: codec.bindingOrder: a name-value list repeats a name or breaks canonical order";
  const malformed: readonly (readonly [unknown, string])[] = [
    [undefined, "it is no JSON value"], [{ kind: "success", outputs: [1n] }, "it is no JSON value"],
    [null, "it names no known kind of result"], [{ kind: "done", outputs: [] }, "it names no known kind of result"],
    [success("a", "a"), repeated], [success("b", "a", "b"), repeated],
    [{ kind: "success", outputs: [{ name: "a", value: nestedLists(1_500) }] }, "effect outputs: codec.depth: more than 200 levels of arrays and objects"],
    [{ kind: "success" }, "effect outputs: expected JSON array"],
    [{ ...failure, code: 7 }, "code is not text"], [{ ...failure, message: 7 }, "message is not text"], [{ kind: "unsupported" }, "code is not text"],
    [{ kind: "technicalFailure", scriptFailure: "script-time-exceeded" }, "it names no known failure of a Script"],
  ];
  for (const [answer, reason] of malformed) {
    await assert.rejects(answering(answer as JsonValue).executeEffect(request), (error: unknown) => {
      assert.ok(error instanceof ApplicationFailure);
      assert.deepEqual([error.message, error.nonRetryable], [`malformed-effect-result: ${reason}`, true]);
      return true;
    });
  }
  for (const answer of [success("a", "b"), failure, { kind: "businessFailure", code: "E", outputs: [] }, { kind: "technicalFailure" }, { kind: "unsupported", code: "x" }]) {
    assert.deepEqual(await answering(answer as JsonValue).executeEffect(request), answer);
  }
});

test("the Activity puts a handler's outputs in the kernel's order of names, which is not that of UTF-16 code units", async () => {
  const output = (name: string, value: string) => ({ name, value: { kind: "string", value } });
  const [bmp, astral] = ["\uff5e", "\u{1f600}"];
  for (const rest of [{ kind: "success" }, { kind: "businessFailure", code: "E", message: null }]) {
    const answer = { ...rest, outputs: [output(astral, "4"), output("b", "2"), output(bmp, "3"), output("a", "1")] };
    assert.deepEqual(await answering(answer).executeEffect(request),
      { ...rest, outputs: [output("a", "1"), output("b", "2"), output(bmp, "3"), output(astral, "4")] });
  }
});

test("every other failure of an Activity for good says whether an answer, a failure or nothing came, by the refusal's type", async () => {
  const script = { key: "k", occurrence: request.occurrence, script: { format: "groovy", source: "1", resultVariable: null, resultBounds: { textBytes: 8_192, canonicalBytes: 16_384 } }, context: [] };
  const { evaluateScript } = createHostActivities({ effects: async () => assert.fail("no effect"), scriptTimeoutMs: 1_000 });
  const raised = async (call: () => Promise<unknown>): Promise<Error> => call().then(() => assert.fail("it is refused"), (error: Error) => error);
  const language = await raised(() => new MockActivityEnvironment().run(evaluateScript, script));
  const malformed = await raised(() => answering({ kind: "done" }).executeEffect(request));
  assert.deepEqual([language, malformed, ApplicationFailure.nonRetryable("the account is closed", "AccountClosed")].map((cause) => effectFailureCause(delivered(cause))), [
    { reason: "scriptLanguage", received: "none" }, { reason: "answerUnreadable", received: "answer" }, { reason: "stepFailed", received: "failure" },
  ]);
  assert.deepEqual([delivered(new Error("no refusal of the Activity's own")), new Error("none at all")].map(effectFailureCause),
    [{ reason: "unknown", received: "unknown" }, { reason: "unknown", received: "unknown" }]);
});

// An evaluation depends on its request alone, so a second attempt would end as the first, and Temporal repeats a Script's Activity without end.
test("a Script that could not be evaluated at all fails its Activity for good, so its step is held and seen", async () => {
  const { evaluateScript } = createHostActivities({ effects: async () => assert.fail("no effect"), scriptTimeoutMs: 1_000 });
  const script = { key: "k", occurrence: request.occurrence, script: { format: "javascript", source: "1", resultVariable: null, resultBounds: { textBytes: 8_192, canonicalBytes: 16_384 } }, context: [{ name: "broken", value: "no value" }] };
  await assert.rejects(new MockActivityEnvironment().run(evaluateScript, script as never), (error: unknown) => {
    assert.ok(error instanceof ApplicationFailure && error.nonRetryable === true, String(error));
    assert.match(error.message, /malformed script argument/u);
    assert.deepEqual(effectFailureCause(delivered(error)), { reason: "stepFailed", received: "failure" });
    return true;
  });
});

/** An effect Activity whose first handler never returns before `release`, and what became of its attempts. */
function hanging() {
  let release: () => void = () => undefined;
  let runs = 0;
  const { executeEffect } = createHostActivities({ scriptTimeoutMs: 1_000, effects: async () => {
    runs += 1;
    if (runs === 1) await new Promise<void>((resolve) => { release = resolve; });
    return { kind: "success", outputs: [] } as unknown as EffectResult;
  } });
  const attempt = () => {
    const environment = new MockActivityEnvironment();
    return { environment, outcome: environment.run(executeEffect, request).then((answer) => answer.kind as string, (error: unknown) => error) };
  };
  return { attempt, release: () => { release(); }, runs: () => runs };
}
const soon = <T>(outcome: Promise<T>): Promise<T | "unsettled"> => Promise.race([outcome, new Promise<"unsettled">((resolve) => { setTimeout(resolve, 200, "unsettled"); })]);

test("an effect whose attempt is over settles though its handler still runs, and the next attempt runs beside it", async () => {
  const { attempt, release, runs } = hanging();
  const first = attempt();
  await new Promise((resolve) => setImmediate(resolve));
  // The Worker's own timer cancels an attempt past its start-to-close time with this reason.
  first.environment.cancel("TIMED_OUT");
  const settled = await soon(first.outcome);
  assert.ok(settled instanceof CancelledFailure, `the first attempt is ${String(settled)}`);
  assert.equal(await soon(attempt().outcome), "success");
  assert.equal(runs(), 2);
  release();
});

// The attempt's time is not over then, so its answer still counts, and abandoning it would only repeat the effect.
test("an effect a stopping Worker has under way ends with its handler's answer", async () => {
  const { attempt, release } = hanging();
  const { environment, outcome } = attempt();
  await new Promise((resolve) => setImmediate(resolve));
  environment.cancel("WORKER_SHUTDOWN");
  assert.equal(await soon(outcome), "unsettled");
  release();
  assert.equal(await soon(outcome), "success");
});

// A result that comes after its attempt's time is dropped: every attempt would run the Script again to the same end. The tests
// above left a process ready, whose start would count toward the attempt's time.
for (const [startToCloseTimeoutMs, scriptTimeoutMs, below] of [[600, 1_500, 600], [60_000, 200, 1_000]] as const) {
  test(`a Script of a ${String(scriptTimeoutMs)} ms limit fails within its attempt's ${String(startToCloseTimeoutMs)} ms`, async () => {
    const { evaluateScript } = createHostActivities({ effects: () => assert.fail("no effect runs"), scriptTimeoutMs });
    const begun = performance.now();
    const answer = await new MockActivityEnvironment({ startToCloseTimeoutMs }).run(evaluateScript, {
      key: "effect-key", occurrence: request.occurrence, script: { format: "javascript", source: "while (true) {}", resultVariable: null, resultBounds: { textBytes: 8_192, canonicalBytes: 16_384 } }, context: [] });
    const tookMs = performance.now() - begun;
    assert.deepEqual(answer, { kind: "technicalFailure", scriptFailure: "script-time-exceeded" });
    assert.ok(tookMs < below, `it took ${String(Math.round(tookMs))} ms`);
  });
}
