/**
 * What an effect Activity gives its handler, a host refusal raised inside it, and the halt the Workflow derives from it.
 * The Activity half runs in the SDK's Activity environment; the Workflow half receives the failure in the form Temporal delivers it, an `ActivityFailure` whose
 * cause is the Activity's own `ApplicationFailure`. The hosted witness of the whole path is the effect-result test in
 * `host-capacity.temporal-test.ts`.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { MockActivityEnvironment } from "@temporalio/testing";
import { ActivityFailure, ApplicationFailure } from "@temporalio/workflow";

import type { EffectHandler } from "../src/activities.ts";
import type { EffectResult, JsonValue } from "../src/port.ts";
import * as fx from "./fixtures/capacity-journey.ts";

const { createHostActivities } = await import(new URL("../dist/activities.js", import.meta.url).href) as
  typeof import("../src/activities.ts");
const { effectFailureHalt } = await import(new URL("../dist/workflow-host.js", import.meta.url).href) as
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

test("an effect result over its bound halts the chain unsupported with the bound's code, as the arrival loop does", async () => {
  const refusal = await answering(fx.effectOutcomeAtBound(1)).executeEffect(request).then(() => null, (error: unknown) => error);
  assert.ok(refusal instanceof ApplicationFailure);
  assert.deepEqual(effectFailureHalt(request.key, delivered(refusal)),
    { commandId: "host:effect-key", outcome: "unsupported", code: "host.capacity.effectResult" });
});

test("an answer the kernel cannot read fails the Activity for good with the reason, and one it can read returns", async () => {
  const output = (name: string) => ({ name, value: { kind: "string", value: "v" } });
  const success = (...names: readonly string[]) => ({ kind: "success", outputs: names.map(output) });
  const failure = { kind: "businessFailure", code: "E", message: null, outputs: [] };
  const repeated = "effect outputs: codec.bindingOrder: a name-value list repeats a name or breaks canonical order";
  const malformed: readonly (readonly [unknown, string])[] = [
    [undefined, "it is no JSON value"], [{ kind: "success", outputs: [1n] }, "it is no JSON value"],
    [null, "it names no known kind of result"], [{ kind: "done", outputs: [] }, "it names no known kind of result"],
    [success("a", "a"), repeated], [success("b", "a", "b"), repeated],
    [{ kind: "success" }, "effect outputs: expected JSON array"],
    [{ ...failure, code: 7 }, "code is not text"], [{ ...failure, message: 7 }, "message is not text"], [{ kind: "unsupported" }, "code is not text"],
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

test("any other non-retryable Activity refusal halts as a host failure carrying the refusal's own message", () => {
  const refusal = ApplicationFailure.nonRetryable("Script format groovy is not run by this host", "UnsupportedScriptFormat");
  assert.deepEqual(effectFailureHalt(request.key, delivered(refusal)),
    { commandId: "host:effect-key", outcome: "hostFailure", code: "Script format groovy is not run by this host" });
});
