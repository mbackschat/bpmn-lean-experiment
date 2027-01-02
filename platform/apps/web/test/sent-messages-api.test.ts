/** The page's client of the Messages that are sent by their names. */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { MessageResult } from "@bpmn-lean/platform-contracts";

import { DefinitionApiError, DefinitionProtocolError } from "../src/definitions-api.ts";
import { NotAdmittedError } from "../src/page-person.ts";
import { MessageUnansweredError, SentMessagesApiClient } from "../src/sent-messages-api.ts";

const request = { name: "paid", receivers: "waiting", businessKey: "4711" } as const;
const sentAt = "2027-01-01T10:00:00.000Z";
const message = (result: MessageResult, over: object = {}) => ({ commandId: "m/1", sentAt, name: "paid", receivers: "waiting", result, ...over });

function client(answer: () => Response) {
  const asked: string[] = [];
  const api = new SentMessagesApiClient("http://platform.test/app", async (input, init) => {
    const { pathname, search } = new URL(String(input));
    asked.push(`${init?.method ?? ""} ${pathname}${search} ${String(init?.body)}`);
    return answer();
  });
  return { api, asked };
}

test("each result arrives under its own status, and another one's answer is none", async () => {
  for (const [result, status] of [[{ kind: "noReceiver" }, 409], [{ kind: "undecided" }, 503], [{ kind: "delivered", instance: { processInstanceId: "i", hostingProcessInstanceId: "i" } }, 200]] as const) {
    const { api, asked } = client(() => Response.json(message(result), { status }));
    assert.deepEqual((await api.send("m/1", request)).result, result);
    assert.deepEqual((await api.find("m/1"))?.result, result);
    assert.deepEqual(asked, [`PUT /api/v1/messages/m%2F1 ${JSON.stringify(request)}`, "GET /api/v1/messages/m%2F1 undefined"]);
    await assert.rejects(client(() => Response.json(message(result), { status: status === 200 ? 409 : 200 })).api.send("m/1", request), DefinitionProtocolError);
  }
  for (const over of [{ commandId: "m2" }, { name: "other" }, { receivers: "start" }]) {
    await assert.rejects(client(() => Response.json(message({ kind: "noReceiver" }, over), { status: 409 })).api.send("m/1", request), DefinitionProtocolError);
  }
});

test("a refusal keeps its words, a Message that nobody knows is none, and no answer is told apart from an ended sign-in", async () => {
  const refused = client(() => Response.json({ error: { code: "forbidden", message: "Only operators." } }, { status: 403 }));
  await assert.rejects(refused.api.send("m/1", request), (error: unknown) => error instanceof DefinitionApiError && error.status === 403 && error.message === "Only operators.");
  assert.equal(await client(() => Response.json({ error: { code: "notFound", message: "None." } }, { status: 404 })).api.find("m/1"), null);
  await assert.rejects(client(() => { throw new TypeError("network"); }).api.send("m/1", request), MessageUnansweredError);
  await assert.rejects(client(() => { throw new NotAdmittedError("ended"); }).api.send("m/1", request), NotAdmittedError);
});

test("the list is read on from the place that a page named", async () => {
  const next = { sentAt, commandId: "a,b" };
  const { api, asked } = client(() => Response.json({ messages: [{ ...message({ kind: "noReceiver" }), sentBy: "shop", businessKey: null }], next }));
  assert.deepEqual((await api.list()).next, next);
  await api.list(next);
  assert.deepEqual(asked, ["GET /api/v1/messages undefined", "GET /api/v1/messages?before=2027-01-01T10%3A00%3A00.000Z,a%2Cb undefined"]);
});
