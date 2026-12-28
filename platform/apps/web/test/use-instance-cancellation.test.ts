/** When the page of an instance reads it again by itself beside a cancellation. */
import assert from "node:assert/strict";
import { test } from "node:test";
import type { TestContext } from "node:test";

import type { CurrentCommittedExecution, IncidentActionResult } from "@bpmn-lean/platform-contracts";
import { createElement } from "react";
import { flushSync } from "react-dom";
import { createRoot } from "react-dom/client";
import type { Container } from "react-dom/client";

import { IncidentOperationsApiError } from "../src/incident-operations-api.ts";
import { useInstanceCancellation } from "../src/use-instance-cancellation.ts";
import type { InstanceCancellation } from "../src/use-instance-cancellation.ts";

const statusOf = (status: string) => ({ revision: 3, state: { status } }) as unknown as CurrentCommittedExecution;
const outcome = (state: string) => () => ({ actionId: "cancel", interaction: { kind: "cancelInstance", processInstanceId: "order-1" }, state }) as unknown as IncidentActionResult;
const lost = () => { throw new TypeError("network unavailable"); };
const conflict = () => { throw new IncidentOperationsApiError(409, "conflict", "The incident action conflicts with the current state."); };

// All of a browser that React asks for before it draws an element; set here, since React decides at its import whether it is in one.
Object.assign(globalThis, { window: { event: undefined, HTMLIFrameElement: class {} } });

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
  assert.deepEqual(page.cancellation.notice, { message: "The instance has ended.", tone: "status", resubmit: false, end: "known" });
  page.leave();
});

/** Runs the hook in React itself, on a page that draws nothing and so needs no more of a browser than the root's events. */
function mounted(t: TestContext, answers: (() => IncidentActionResult)[]) {
  t.mock.timers.enable({ apis: ["setTimeout"] });
  const document = { nodeType: 9, addEventListener: () => undefined, activeElement: null, body: null };
  const container = { nodeType: 1, nodeName: "DIV", tagName: "DIV", namespaceURI: "http://www.w3.org/1999/xhtml", ownerDocument: document, addEventListener: () => undefined };
  const root = createRoot(container as unknown as Container);
  const api = { submitAction: async () => answers.shift()!() };
  let current: CurrentCommittedExecution | null = statusOf("running");
  let isRead = true;
  let reads = 0;
  let cancellation!: InstanceCancellation;
  const read = () => { reads += 1; };
  function Page() {
    cancellation = useInstanceCancellation(api, "order-1", current, isRead ? read : null);
    return null;
  }
  const draw = () => { flushSync(() => { root.render(createElement(Page)); }); };
  const settled = async () => {
    for (let turn = 0; turn < 5; turn += 1) await new Promise(setImmediate);
    draw();
  };
  draw();
  return {
    get cancellation() { return cancellation; },
    get reads() { return reads; },
    cancel: async (meanwhile = () => undefined as void) => { cancellation.cancel(); meanwhile(); await settled(); },
    ask: async () => { cancellation.resubmit(); await settled(); },
    show: (next: CurrentCommittedExecution | null) => { current = next; draw(); draw(); },
    look: (next: boolean) => { isRead = next; draw(); },
    pass: (milliseconds: number) => { t.mock.timers.tick(milliseconds); draw(); },
    leave: () => { flushSync(() => { root.unmount(); }); t.mock.timers.reset(); },
  };
}
