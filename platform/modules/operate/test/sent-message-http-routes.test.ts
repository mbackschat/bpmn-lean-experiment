import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeSentMessage, sendMessageRequestByteLimit, sentMessagePath } from "@bpmn-lean/platform-contracts";
import type { MessageResult, SentMessage } from "@bpmn-lean/platform-contracts";
import { SentMessageHttpRoutes } from "@bpmn-lean/platform-operate";
import type { SendMessageAnswer } from "@bpmn-lean/platform-operate";

const instance = { processInstanceId: "waiting", hostingProcessInstanceId: "waiting" };
const message = (result: MessageResult): SentMessage => ({ commandId: "order 1", sentAt: "2027-01-01T10:00:00.000Z", name: "paid", receivers: "waiting", result });
const body = JSON.stringify({ name: "paid", receivers: "waiting" });

function routes(answer: SendMessageAnswer | Error, found: SentMessage | null | Error = null) {
  const sent: unknown[] = [];
  const reports: unknown[] = [];
  const handler = new SentMessageHttpRoutes({
    messages: {
      send: async (...given) => { sent.push(given); if (answer instanceof Error) throw answer; return answer; },
      find: async () => { if (found instanceof Error) throw found; return found; },
    },
    reportInternalFailure: ({ error }) => { reports.push(error); },
  });
  const ask = async (method: string, given: string | undefined = body, path = sentMessagePath("order 1"), type = "application/json") => {
    const response = await handler.handle(new Request(`http://platform.test${path}`, { method, ...method === "GET" ? {} : { body: given ?? "", headers: { "content-type": type } } }));
    return response === null ? null : {
      status: response.status, retryAfter: response.headers.get("retry-after"), allow: response.headers.get("allow"),
      body: await response.json() as { error: { code: string; message: string } },
    };
  };
  return { ask, sent, reports };
}

test("each answer of a PUT has its status with the whole message as its body, and a GET has the same", async () => {
  for (const [result, status, retryAfter] of [
    [{ kind: "delivered", instance, signalsUnderWay: true }, 200, null],
    [{ kind: "started", instance }, 200, null],
    [{ kind: "noReceiver" }, 409, null],
    [{ kind: "severalReceivers" }, 409, null],
    [{ kind: "noLongerWaiting", instance }, 409, null],
    [{ kind: "instanceFull", instance }, 409, null],
    [{ kind: "instanceSilent", instance: null }, 409, null],
    [{ kind: "engineUnable", code: "host.population.historyBudget" }, 409, null],
    [{ kind: "undecided" }, 503, "5"],
    [{ kind: "notTaken", code: "engine.notTaken" }, 503, "5"],
    [{ kind: "operatorNeeded", code: "host.message" }, 503, null],
    [{ kind: "mayHaveBeenDelivered", instance: null }, 503, null],
  ] as const) {
    const { ask } = routes({ kind: "sent", message: message(result) }, message(result));
    for (const method of ["PUT", "GET"]) {
      const answer = await ask(method);
      assert.deepEqual([answer?.status, answer?.retryAfter, decodeSentMessage(answer?.body)], [status, retryAfter, message(result)], `${method} ${result.kind}`);
    }
  }
});

test("a request that nothing is sent for says so, and what would be another", async () => {
  const delivered = { kind: "sent", message: message({ kind: "delivered", instance }) } as const;
  const { ask, sent } = routes(delivered);
  for (const [given, told] of [
    ["{", /one JSON object/u], ["[]", /one JSON object/u], [JSON.stringify({ messageName: "paid" }), /"name"/u],
    [JSON.stringify({ name: "paid" }), /waitingOrStart/u], [JSON.stringify({ name: "paid", receivers: "waiting", all: true }), /one for each/u],
  ] as const) {
    const answer = await ask("PUT", given);
    assert.deepEqual([answer?.status, answer?.body.error.code], [400, "invalidRequest"], given);
    assert.match(answer!.body.error.message, told);
  }
  assert.equal((await ask("PUT", body, sentMessagePath("x"), "text/plain"))?.status, 415);
  assert.equal((await ask("PUT", " ".repeat(sendMessageRequestByteLimit + 1)))?.status, 413);
  assert.equal((await ask("PUT", body, `${sentMessagePath("x")}?all=true`))?.status, 400);
  assert.match((await ask("PUT", body, `/api/v1/messages/${"x".repeat(256)}`))!.body.error.message, /255/u);
  const other = await ask("DELETE");
  assert.deepEqual([other?.status, other?.allow], [405, "GET, PUT"]);
  assert.deepEqual(sent, []);
  for (const path of ["/api/v1/messages", "/api/v1/message", "/api/v1/messages/a/b"]) assert.equal(await ask("PUT", body, path), null);

  const conflict = await routes({ kind: "conflict" }).ask("PUT");
  assert.deepEqual([conflict?.status, conflict?.body.error.code], [409, "conflict"]);
  assert.match(conflict!.body.error.message, /Nothing was sent/u);
  const forbidden = await routes({ kind: "forbidden" }).ask("PUT");
  assert.deepEqual([forbidden?.status, forbidden?.body.error.code], [403, "forbidden"]);
  assert.equal((await routes(delivered).ask("GET"))?.status, 404);
});

test("a store that fails is told to whoever runs the platform, and the sender may send the same again", async () => {
  const failure = new Error("the database is gone");
  const { ask, reports } = routes(failure, failure);
  const sending = await ask("PUT");
  assert.deepEqual([sending?.status, sending?.body.error.code], [500, "internalFailure"]);
  assert.match(sending!.body.error.message, /same identifier/u);
  assert.doesNotMatch(JSON.stringify(sending), /gone/u);
  assert.equal((await ask("GET"))?.status, 500);
  assert.deepEqual(reports, [failure, failure]);
});
