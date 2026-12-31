/** Every entry that has the engine do something, on the composed server, while an engine without a Worker answers nothing. */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { createServer } from "node:http";
import { test } from "node:test";
import { setTimeout } from "node:timers/promises";

import {
  decodeWorkTaskSnapshot,
  definitionCorrelatedMessagePublicationPath,
  definitionVersionStartPath,
  incidentActionPath,
  messageStartPublicationPath,
  workTaskClaimPath,
  workTaskCompletionPath,
  workTasksPath,
} from "@bpmn-lean/platform-contracts";
import { defaultAnswerLimitMs } from "@bpmn-lean/platform-server";

import { deploying, repositoryFile, withSilenceableServer } from "./support/silenceable-server.ts";
import type { Sent } from "./support/silenceable-server.ts";

const answerLimitMs = 400;
/** What a publication to the settlement version names (`message-key-correlation/process.bpmn`). */
const settlementMessage = {
  channel: { kind: "operationMessage", interfaceId: "Interface_ClearingHouse", interfaceOperationId: "Operation_ConfirmSettlement", messageId: "Message_SettlementConfirmed" },
  correlationKeyId: "CorrelationKey_SettlementReference",
};

test("every entry is answered in time while the engine answers nothing, and the server closes", { timeout: 30_000 }, async () => {
  await withSilenceableServer(async ({ engine, failures, send, deploy, close, restart }) => {
    const reviewSource = await readFile(repositoryFile("scenarios/user-task-assignment-form-metadata/process.bpmn"));
    const review = await deploy("review.bpmn", "cibseven-2.2.0", reviewSource);
    const messageStart = await deploy("message-start.bpmn", "cibseven-2.2.0", await readFile(repositoryFile("scenarios/message-start-event/process.bpmn")));
    const settlement = await deploy("settlement.bpmn", "bpmn-2.0.2", await readFile(repositoryFile("scenarios/message-key-correlation/process.bpmn")));
    const startPath = (startId: string) => definitionVersionStartPath(review.processId, review.version, startId);
    const started = await send("PUT", startPath("first"), JSON.stringify({ initialVariables: [] }));
    assert.equal(started.status, 201, JSON.stringify(started.body));
    const { processInstanceId } = (started.body as Readonly<{ instance: Readonly<{ processInstanceId: string }> }>).instance;
    const [open] = decodeWorkTaskSnapshot((await send("GET", workTasksPath())).body).tasks;
    assert.ok(open !== undefined);
    const claimed = await send("PUT", workTaskClaimPath(open.task.id), JSON.stringify({ actionId: "claim", expectedGeneration: 0 }));
    assert.equal(claimed.status, 201, JSON.stringify(claimed.body));

    const occurrence = open.task.id;
    const entries: Readonly<Record<string, Sent>> = {
      start: ["PUT", startPath("second"), JSON.stringify({ initialVariables: [] })],
      deployment: deploying("review.bpmn", "cibseven-2.2.0", reviewSource),
      "Message start": ["PUT", messageStartPublicationPath("publication"), JSON.stringify({
        definition: { processId: messageStart.processId, version: messageStart.version }, messageStart: messageStart.startCapabilities.messageStarts[0],
      })],
      "correlated Message": ["PUT",
        definitionCorrelatedMessagePublicationPath(settlement.processId, settlement.version, "command"),
        JSON.stringify({ ...settlementMessage, payload: { kind: "string", value: "settlement" } })],
      "incident action": ["PUT", incidentActionPath("retry"), JSON.stringify({ kind: "retryIncident", incidentId: { effectId: occurrence, generation: 1 } })],
      "one more attempt": ["PUT", incidentActionPath("release"), JSON.stringify({ kind: "releaseHeldStep", heldStepId: { life: "life", number: 1, occurrence } })],
      cancellation: ["PUT", incidentActionPath("cancel"), JSON.stringify({ kind: "cancelInstance", processInstanceId })],
      "task completion": ["PUT", workTaskCompletionPath("complete"), JSON.stringify({ taskId: open.task.id, expectedClaimGeneration: 1, submittedValues: [{ key: "approved", value: { kind: "boolean", value: true } }] })],
    };
    await restart(answerLimitMs);
    engine.fallSilent();
    for (const [entry, sent] of Object.entries(entries)) {
      const asked = engine.unanswered();
      const { status, body } = await send(...sent);
      assert.deepEqual([entry, status, body], entry === "correlated Message"
        ? [entry, 503, { error: { code: "engineUnanswered", message: "The request got no answer in time, and the Message may still be delivered. Send exactly the same request again: the answer then tells what became of it, and it is not delivered twice." } }]
        : [entry, 500, { error: { code: "internalFailure", message: "The request got no answer in time. It may still take effect." } }]);
      // The request goes on after its answer, so on a slow computer it may ask only then.
      for (const deadline = Date.now() + 5_000; engine.unanswered() === asked && Date.now() < deadline;) await setTimeout(10);
      assert.ok(engine.unanswered() > asked, `${entry} asked the engine nothing`);
    }
    assert.equal(failures.reports.length, Object.keys(entries).length);

    // One request still waits when the server is told to close, as at a signal.
    const waiting = send(...entries["cancellation"]!);
    await setTimeout(answerLimitMs / 4);
    const begun = performance.now();
    await close();
    assert.ok(performance.now() - begun < answerLimitMs * 3, "closing waited for the engine");
    assert.equal((await waiting).status, 500);
  });
});

test("the evaluation set-up leaves the server the time to answer what still waits", async () => {
  const [, service] = /^ {2}platform-api:\n((?: {4}.*\n)+)/mu.exec(await readFile(repositoryFile("compose.yaml"), "utf8"))!;
  const [, seconds] = /^ {4}stop_grace_period: (\d+)s$/mu.exec(service!)!;
  // Node keeps the connection of such an answer for five more seconds (`Server.keepAliveTimeout`).
  assert.ok(Number(seconds) * 1_000 > defaultAnswerLimitMs + createServer().keepAliveTimeout);
});
