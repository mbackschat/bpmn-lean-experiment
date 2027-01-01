/** Sending a Message by its name through the composed local server, to processes as they are made for CIB Seven. */
import assert from "node:assert/strict";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";
import { setTimeout } from "node:timers/promises";

import { decodePublicSentMessages, decodeSentMessage, definitionVersionStartPath, sentMessagePath, sentMessagesPath } from "@bpmn-lean/platform-contracts";
import type { SendMessageRequest } from "@bpmn-lean/platform-contracts";

import { withSilenceableServer } from "./support/silenceable-server.ts";

const head = `<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="Definitions" targetNamespace="urn:test:shop">`;
const order = `${head}
  <bpmn:message id="Paid" name="payment received"/>
  <bpmn:process id="Order" isExecutable="true">
    <bpmn:startEvent id="Start"/><bpmn:receiveTask id="Wait" messageRef="Paid"/><bpmn:endEvent id="End"/>
    <bpmn:sequenceFlow id="In" sourceRef="Start" targetRef="Wait"/><bpmn:sequenceFlow id="Out" sourceRef="Wait" targetRef="End"/>
  </bpmn:process>
</bpmn:definitions>`;
const complaint = `${head}
  <bpmn:message id="Complained" name="complaint received"/>
  <bpmn:process id="Complaint" isExecutable="true">
    <bpmn:startEvent id="Start"><bpmn:messageEventDefinition id="Trigger" messageRef="Complained"/></bpmn:startEvent><bpmn:userTask id="Answer" camunda:candidateGroups="reviewers"/><bpmn:endEvent id="End"/>
    <bpmn:sequenceFlow id="In" sourceRef="Start" targetRef="Answer"/><bpmn:sequenceFlow id="Out" sourceRef="Answer" targetRef="End"/>
  </bpmn:process>
</bpmn:definitions>`;

test("a payment reaches the order that waits for it, a complaint begins its process, and each answer stands over a silence and a restart", { timeout: 60_000 }, async () => {
  await withSilenceableServer(async ({ engine, failures, send, deploy, restart }) => {
    const version = await deploy("order.bpmn", "cibseven-2.2.0", order);
    await deploy("complaint.bpmn", "cibseven-2.2.0", complaint);
    const orderOf = async (businessKey: string) => {
      const { status, body } = await send("PUT", definitionVersionStartPath(version.processId, version.version, businessKey), JSON.stringify({ initialVariables: [], businessKey }));
      assert.equal(status, 201, JSON.stringify(body));
      return (body as Readonly<{ instance: Readonly<{ processInstanceId: string }> }>).instance.processInstanceId;
    };
    const put = async (id: string, request: SendMessageRequest) => {
      const { status, body } = await send("PUT", sentMessagePath(id), JSON.stringify(request));
      return [status, decodeSentMessage(body).result] as const;
    };
    const get = async (id: string) => {
      const { status, body } = await send("GET", sentMessagePath(id));
      return [status, decodeSentMessage(body).result] as const;
    };
    const payment = (businessKey: string): SendMessageRequest => ({ name: "payment received", receivers: "waiting", businessKey, variables: [{ name: "amount", value: { kind: "integer", value: 12 } }] });

    const [first, second] = [await orderOf("4711"), await orderOf("4712")];
    const delivered = (processInstanceId: string) => [200, { kind: "delivered", instance: { processInstanceId, hostingProcessInstanceId: processInstanceId } }] as const;
    assert.deepEqual(await put("none", payment("4713")), [409, { kind: "noReceiver" }]);
    assert.deepEqual(await put("several", { name: "payment received", receivers: "waitingOrStart" }), [409, { kind: "severalReceivers" }]);
    assert.deepEqual(await put("paid 4711", payment("4711")), delivered(first));
    assert.deepEqual(await put("paid 4711", payment("4711")), delivered(first), "once");
    assert.deepEqual(await put("paid 4711 again", payment("4711")), [409, { kind: "noReceiver" }]);
    assert.equal((await send("PUT", sentMessagePath("paid 4711"), JSON.stringify(payment("4712")))).status, 409);

    const [status, begun] = await put("complaint", { name: "complaint received", receivers: "start", businessKey: "4711" });
    assert.deepEqual([status, begun.kind], [200, "started"]);

    // The server tells it at four fifths of the limit, which leaves a slow computer the rest.
    await restart(3_000);
    engine.fallSilent();
    assert.deepEqual(await put("paid 4712", payment("4712")), [503, { kind: "undecided" }]);
    assert.deepEqual(await get("paid 4712"), [503, { kind: "undecided" }]);
    assert.deepEqual(await get("paid 4711"), delivered(first), "the engine is not asked for an answer that stands");
    engine.answerAgain();
    for (const deadline = Date.now() + 10_000; (await get("paid 4712"))[0] !== 200 && Date.now() < deadline;) await setTimeout(20);
    assert.deepEqual(await get("paid 4712"), delivered(second), "the sending went on after its request");
    await restart();
    assert.deepEqual(await put("paid 4712", payment("4712")), delivered(second));
    assert.deepEqual(await get("none"), [409, { kind: "noReceiver" }]);
    assert.equal((await send("GET", sentMessagePath("unknown"))).status, 404);
    const { messages } = decodePublicSentMessages((await send("GET", sentMessagesPath())).body);
    assert.deepEqual(messages.map(({ commandId, businessKey, result: { kind } }) => [commandId, businessKey, kind]), [
      ["complaint", "4711", "started"], ["none", "4713", "noReceiver"], ["paid 4711", "4711", "delivered"], ["paid 4711 again", "4711", "noReceiver"],
      ["paid 4712", "4712", "delivered"], ["several", null, "severalReceivers"],
    ], "all in the one moment at which the clock of this server stands");
    assert.deepEqual(failures.reports.map(({ error }) => error), []);
  });
});

test("local mode learns by itself what became of a Message whose server ended before it stored the answer", { timeout: 60_000 }, async () => {
  await withSilenceableServer(async ({ dataDirectory, engine, send, deploy, close, restart }) => {
    await deploy("complaint.bpmn", "cibseven-2.2.0", complaint);
    assert.equal((await send("PUT", sentMessagePath("open"), JSON.stringify({ name: "complaint received", receivers: "start" }))).status, 200);
    await close();
    const database = new DatabaseSync(join(dataDirectory, "process-instances.sqlite"));
    try { assert.equal(database.prepare("UPDATE sent_commands SET result_json = NULL, answered_at_epoch_ms = NULL").run().changes, 1); } finally { database.close(); }
    await restart(undefined, undefined, undefined, 20);
    await setTimeout(200);
    assert.equal((await send("GET", sentMessagePath("open"))).status, 503, "not asked for in its first half minute");
    engine.pass(31_000);
    for (const deadline = Date.now() + 10_000; (await send("GET", sentMessagePath("open"))).status !== 200 && Date.now() < deadline;) await setTimeout(20);
    assert.equal(decodeSentMessage((await send("GET", sentMessagePath("open"))).body).result.kind, "started", "nobody sent it again");
  });
});

test("a person outside the operations group begins a process, reaches no instance that waits and is told nothing of others' Messages", { timeout: 60_000 }, async () => {
  await withSilenceableServer(async ({ send, deploy, restart, signIn }) => {
    await deploy("complaint.bpmn", "cibseven-2.2.0", complaint);
    const put = async (id: string, receivers: SendMessageRequest["receivers"]) => await send("PUT", sentMessagePath(id), JSON.stringify({ name: "complaint received", receivers }));
    assert.equal((await put("an operator's", "start")).status, 200);
    signIn("clerk", ["reviewers"]);
    await restart();
    for (const receivers of ["waiting", "waitingOrStart"] as const) {
      const { status, body } = await put("m", receivers);
      assert.deepEqual([status, (body as Readonly<{ error: Readonly<{ code: string }> }>).error.code], [403, "forbidden"]);
    }
    assert.equal((await send("GET", sentMessagePath("m"))).status, 404, "nothing was kept");
    assert.equal((await put("m", "start")).status, 200);
    assert.equal((await send("GET", sentMessagePath("m"))).status, 200);
    assert.equal((await send("GET", sentMessagesPath())).status, 403);
    assert.equal((await send("GET", sentMessagePath("an operator's"))).status, 404);
  });
});
