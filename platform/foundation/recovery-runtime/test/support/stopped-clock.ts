/** Time that passes only when a test moves it on. */
import assert from "node:assert/strict";
import { syncBuiltinESMExports } from "node:module";
import type { TestContext } from "node:test";

/** Stops the clock and every timer, the loop's pauses included, until the test moves them on. */
export function stoppedClock(context: TestContext): void {
  context.mock.timers.enable({ apis: ["setTimeout", "Date"], now: 0 });
  // The loop imports the timer by its name, which follows the mocked one only so.
  syncBuiltinESMExports();
  context.mock.method(performance, "now", () => Date.now());
  context.after(() => {
    context.mock.timers.reset();
    syncBuiltinESMExports();
  });
}

/** Moves the stopped clock on in steps of `stepMs` until `running` ends; each step comes only once the loop has nothing left to do. */
export async function movedOnUntilOver(context: TestContext, running: Promise<void>, stepMs: number): Promise<void> {
  let over = false;
  const ended = running.finally(() => { over = true; });
  // It is awaited only below.
  ended.catch(() => undefined);
  for (let turn = 0; !over && turn < 10_000; turn += 1) {
    await new Promise((resolve) => { setImmediate(resolve); });
    if (!over) context.mock.timers.tick(stepMs);
  }
  assert.ok(over, "the loop never ended");
  await ended;
}
