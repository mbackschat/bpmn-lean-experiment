/**
 * The example's handlers (`examples/effect-worker`) against the model they are written for, called with nothing but the contract, as
 * their author can test them: neither Temporal nor a Worker takes part. `example-worker.temporal-test.ts` runs the process itself.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { EffectContext, EffectRegistration } from "../src/handler-contract.ts";
import type { HostConfig } from "../src/host-contract.ts";
import type { EffectView, JsonValue, WaitView } from "../src/port.ts";
import { exampleModel, orderOf } from "./fixtures/example-worker.ts";
import { effectOf } from "./fixtures/host-views.ts";

const { handlers } = await import(new URL("../../../examples/effect-worker/src/handlers.ts", import.meta.url).href) as { readonly handlers: readonly EffectRegistration[] };
const { createMemoryProcessHost } = await import(new URL("../dist/memory-host.js", import.meta.url).href) as typeof import("../src/memory-host.ts");

/** A context as an outsider can make one; `left` is what the handler heartbeats. */
const contextOf = (idempotencyKey: string, left: unknown[] = []): EffectContext => ({ idempotencyKey,
  cancellationSignal: new AbortController().signal, heartbeatDetails: left.at(-1), heartbeat: (details) => { left.push(details); } });

/** Calls the handler of `wait`'s effect until it answers, each time with the details it left; `thrown` counts its errors. */
async function answered(wait: WaitView, { protocol, operation, arguments: given, failures }: EffectView) {
  const registered = handlers.find((entry) => entry.protocol === protocol && entry.operation === operation);
  assert.ok(registered !== undefined, `the example serves ${operation}`);
  const left: unknown[] = [];
  for (let thrown = 0; thrown < 5; thrown += 1) {
    try {
      return { answer: await registered.handler({ occurrence: wait.id, protocol, operation, arguments: given, failures }, contextOf("k", left)), thrown, left };
    } catch { /* The next call goes on where this one stopped. */ }
  }
  return assert.fail("the handler answers within its errors");
}

for (const [card, reaches] of [["valid", "Done"], ["expired", "Ask"]] as const) {
  test(`the example's handlers take its model to ${reaches} with a card that is ${card}`, async () => {
    const host = createMemoryProcessHost({ taskQueue: "q", now: () => 1_000 });
    await host.start({ workflowId: "W", program: await exampleModel(), config: { scheduling: "durable" as HostConfig["scheduling"], effectStartToCloseMs: 30_000, historyEventBudget: null },
      start: { kind: "start", commandId: "start", instanceId: "W", variables: orderOf(`order-${card}`, card) } });
    const thrown = [];
    for (;;) {
      const [wait] = (await host.hostView("W")).view!.openWaits;
      const effect = effectOf(wait);
      if (effect === undefined) {
        assert.equal(wait!.id.elementId, reaches);
        break;
      }
      const { answer, ...calls } = await answered(wait!, effect);
      thrown.push([calls.thrown, calls.left]);
      const outcome = await host.arrive("W", { kind: "effectResult", commandId: "the test's own", occurrence: wait!.id, outcome: answer } as unknown as JsonValue);
      assert.equal(outcome.outcome, "committed", outcome.code ?? "");
    }
    assert.deepEqual(thrown, [[1, [1, 2, 3, 4].map((page) => ({ page }))], [0, []]], "one error on purpose, and no page twice");
  });
}

test("an order is charged once though the next run of its step has another idempotency key", async (context) => {
  const { handler } = handlers.find(({ operation }) => operation === "charge-card")!;
  const log = context.mock.method(console, "log", () => undefined);
  const request = { occurrence: { processInstanceId: "W", elementId: "Charge", activation: 1 }, protocol: "p", operation: "charge-card",
    arguments: orderOf("4711", "valid") as never, failures: 0 };
  const first = await handler(request, contextOf("the first run's"));
  const second = await handler({ ...request, failures: 1 }, contextOf("the run's after a repair"));
  assert.deepEqual(second, first);
  assert.deepEqual(first, { kind: "success", outputs: [{ name: "receipt", value: { kind: "string", value: "receipt-4711" } }] });
  assert.deepEqual(log.mock.calls.map(({ arguments: [line] }) => line as unknown), ["charged 4711"]);
});
