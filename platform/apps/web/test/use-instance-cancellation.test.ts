/** When the page of an instance reads it again by itself beside a cancellation. */
import assert from "node:assert/strict";
import { test } from "node:test";
import type { TestContext } from "node:test";

import type { CurrentCommittedExecution, IncidentActionResult } from "@bpmn-lean/platform-contracts";

import { IncidentOperationsApiError } from "../src/incident-operations-api.ts";
import { useInstanceCancellation } from "../src/use-instance-cancellation.ts";
import { pageOf } from "./hook-page.ts";

const statusOf = (status: string) => ({ revision: 3, state: { status } }) as unknown as CurrentCommittedExecution;
const outcome = (state: string) => () => ({ actionId: "cancel", interaction: { kind: "cancelInstance", processInstanceId: "order-1" }, state }) as unknown as IncidentActionResult;
const lost = () => { throw new TypeError("network unavailable"); };
const conflict = () => { throw new IncidentOperationsApiError(409, "conflict", "The incident action conflicts with the current state."); };

test("an open outcome is read again ever less often until the status shows an end, which also takes the note that it is open", async (t) => {
  for (const [answer, stands] of [[lost, false], [outcome("indeterminate"), false], [outcome("outcomeUnknown"), true]] as const) {
    const page = mounted(t, [answer]);
    await page.cancel();
    const first = page.reads;
    page.pass(1_000);
    assert.equal(page.reads, first + 1);
    page.show(statusOf("running"));
    page.pass(1_999);
    assert.equal(page.reads, first + 1);
    page.pass(1);
    assert.equal(page.reads, first + 2);
    page.show(statusOf("cancelled"));
    page.pass(600_000);
    assert.equal(page.reads, first + 2);
    assert.equal(page.cancellation.notice !== null, stands);
    page.leave();
  }
});

test("a reading that fails or brings nothing new does not end the rereading", async (t) => {
  const page = mounted(t, [lost]);
  await page.cancel();
  page.pass(1_000);
  page.pass(2_000);
  page.show(null);
  page.pass(4_000);
  assert.equal(page.reads, 3);
  page.leave();
});

test("nothing is read while the reader is at another tab, and the reading goes on when the reader is back", async (t) => {
  const page = mounted(t, [outcome("committed")]);
  await page.cancel(() => { page.look(false); });
  assert.equal(page.cancellation.notice?.message, "The instance is cancelled.");
  page.pass(600_000);
  assert.equal(page.reads, 0);
  page.look(true);
  page.pass(1_000);
  assert.equal(page.reads, 1);
  page.look(false);
  page.pass(600_000);
  assert.equal(page.reads, 1);
  page.leave();
});

test("a repeat after a lost answer that finds the instance over tells the end and leaves nothing to ask", async (t) => {
  const page = mounted(t, [lost, conflict]);
  await page.cancel();
  assert.equal(page.cancellation.notice?.resubmit, true);
  await page.ask();
  assert.deepEqual(page.cancellation.notice, { message: "The instance is over.", tone: "status", resubmit: false, end: "known" });
  page.leave();
});

/** The page of a running instance, which `answers` tell in turn how its cancellation stands. */
function mounted(t: TestContext, answers: (() => IncidentActionResult)[]) {
  t.mock.timers.enable({ apis: ["setTimeout"] });
  const api = { submitAction: async () => answers.shift()!() };
  let current: CurrentCommittedExecution | null = statusOf("running");
  let isRead = true;
  let reads = 0;
  const read = () => { reads += 1; };
  const page = pageOf(() => useInstanceCancellation(api, "order-1", current, isRead ? read : null));
  return {
    get cancellation() { return page.result; },
    get reads() { return reads; },
    cancel: async (meanwhile = () => undefined as void) => { page.result.cancel(); meanwhile(); await page.settle(); },
    ask: async () => { page.result.resubmit(); await page.settle(); },
    show: (next: CurrentCommittedExecution | null) => { current = next; page.draw(); page.draw(); },
    look: (next: boolean) => { isRead = next; page.draw(); },
    pass: (milliseconds: number) => { t.mock.timers.tick(milliseconds); page.draw(); },
    leave: () => { page.leave(); t.mock.timers.reset(); },
  };
}
