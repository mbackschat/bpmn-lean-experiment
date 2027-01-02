/** What the routes of a Signal say of their own; how they read, store and refuse is that of the Messages (`sent-message-http-routes.test.ts`). */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodePublicSentSignals, decodeSentSignal, sentSignalPath, sentSignalsPath } from "@bpmn-lean/platform-contracts";
import type { SentSignal, SignalResult } from "@bpmn-lean/platform-contracts";
import { SentSignalHttpRoutes } from "@bpmn-lean/platform-operate";
import type { SendSignalAnswer } from "@bpmn-lean/platform-operate";

const signal = (result: SignalResult): SentSignal => ({ commandId: "prices", sentAt: "2027-01-02T10:00:00.000Z", name: "price list changed", result });
const reached = { kind: "broadcast", delivered: 0, started: 0, noLongerWaiting: 0, failed: 0, failedReceivers: [], cutShort: false, startsNotAsked: 0 } as const;

function routes(answer: SendSignalAnswer) {
  const sent: unknown[] = [];
  const handler = new SentSignalHttpRoutes({
    signals: {
      send: async (...given) => { sent.push(given); return answer; },
      find: async () => answer.kind === "sent" ? answer.signal : answer.kind === "forbidden" ? "forbidden" : null,
      list: async () => answer.kind === "sent" ? { signals: [{ ...answer.signal, sentBy: "shop" }], next: null } : null,
    },
    reportInternalFailure: ({ error }) => { assert.ifError(error); },
  });
  const ask = async (method: string, path: string, body?: unknown) => {
    const response = await handler.handle(new Request(`http://platform.test${path}`, { method, ...body === undefined ? {} : { body: JSON.stringify(body), headers: { "content-type": "application/json" } } }));
    return response === null ? null : { status: response.status, retryAfter: response.headers.get("retry-after"), body: await response.json() as { error: { code: string; message: string } } };
  };
  return { ask, sent };
}

test("a PUT and a GET answer with the whole Signal under the status of its result, and the list with who sent it", async () => {
  for (const [result, status, retryAfter] of [[reached, 200, null], [{ kind: "tooManyReceivers" }, 422, null], [{ kind: "undecided" }, 503, "5"], [{ kind: "mayHaveBeenDelivered" }, 503, null]] as const) {
    const { ask, sent } = routes({ kind: "sent", signal: signal(result) });
    for (const answer of [await ask("PUT", sentSignalPath("prices"), { name: "price list changed" }), await ask("GET", sentSignalPath("prices"))]) {
      assert.deepEqual([answer?.status, answer?.retryAfter, decodeSentSignal(answer?.body)], [status, retryAfter, signal(result)], result.kind);
    }
    assert.deepEqual(sent, [["prices", { name: "price list changed" }]]);
    assert.deepEqual(decodePublicSentSignals((await ask("GET", sentSignalsPath()))?.body).signals[0]?.sentBy, "shop");
  }
});

test("a Signal meant for one receiver is refused before anything is sent, and only the operations group sends one or sees it", async () => {
  const { ask, sent } = routes({ kind: "sent", signal: signal(reached) });
  for (const member of ["executionId", "tenantId", "withoutTenantId"]) {
    const answer = await ask("PUT", sentSignalPath("prices"), { name: "price list changed", [member]: "x" });
    assert.deepEqual([answer?.status, answer?.body.error.code], [400, "invalidRequest"]);
    assert.match(answer!.body.error.message, new RegExp(`"${member}".*everybody`, "u"));
  }
  assert.deepEqual(sent, []);
  const forbidden = await routes({ kind: "forbidden" }).ask("PUT", sentSignalPath("prices"), { name: "S" });
  assert.equal(forbidden?.status, 403);
  assert.match(forbidden!.body.error.message, /operations group.*everybody/u);
  assert.equal((await routes({ kind: "forbidden" }).ask("GET", sentSignalsPath()))?.status, 403);
  const unseen = await routes({ kind: "forbidden" }).ask("GET", sentSignalPath("prices"));
  assert.deepEqual([unseen?.status, unseen?.body.error], [403, { code: "forbidden", message: "Only the operations group sees what became of a Signal." }]);
  assert.equal((await routes({ kind: "conflict" }).ask("GET", sentSignalPath("prices")))?.status, 404);
  assert.equal(await ask("PUT", "/api/v1/messages/a", { name: "S" }), null);
});
