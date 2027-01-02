/** Every entry that has the engine do something, on the composed server, while an engine without a Worker answers nothing. */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { createServer } from "node:http";
import { test } from "node:test";
import { setTimeout } from "node:timers/promises";

import {
  DiagnosedFailure,
  FailureDiagnosis,
  decodeWorkTaskSnapshot,
  definitionCorrelatedMessagePublicationPath,
  definitionSchedulePath,
  definitionVersionStartPath,
  incidentActionPath,
  messageStartPublicationPath,
  workTaskClaimPath,
  workTaskCompletionPath,
  workTasksPath,
} from "@bpmn-lean/platform-contracts";
import { unansweredDefinitionRequest } from "@bpmn-lean/platform-definitions";
import { defaultAnswerLimitMs } from "@bpmn-lean/platform-server";

import { deploying, repositoryFile, withSilenceableServer } from "./support/silenceable-server.ts";
import type { Sent } from "./support/silenceable-server.ts";

const answerLimitMs = 400;
/** What a publication to the settlement version names (`message-key-correlation/process.bpmn`). */
const settlementMessage = {
  channel: { kind: "operationMessage", interfaceId: "Interface_ClearingHouse", interfaceOperationId: "Operation_ConfirmSettlement", messageId: "Message_SettlementConfirmed" },
  correlationKeyId: "CorrelationKey_SettlementReference",
};

const unknownSubject = [503, { error: { code: "incidentSnapshotUnavailable", message: "Whether this incident or held step is still current is not known at the moment. Try again in a moment." } }] as const;
/** What the entries are told that ask the engine something first, or have stored what they send, before their time is over. */
const toldInTime = (processInstanceId: string): Readonly<Record<string, readonly [number, object]>> => ({
  "incident action": unknownSubject,
  "one more attempt": unknownSubject,
  cancellation: [202, { state: "indeterminate", actionId: "cancel", interaction: { kind: "cancelInstance", processInstanceId } }],
  "task completion": [503, { error: { code: "workSnapshotUnavailable", message: "This task cannot be read at the moment. Nothing was changed, and a claim on it stays as it is. Try again in a moment." } }],
});
/** What the entries are told at the limit that can be repeated without a second effect. */
const unansweredWith: Readonly<Record<string, readonly [number, object]>> = {
  start: [503, { error: { code: "startUndecided", message: "It cannot be confirmed yet whether the instance was started; it may already exist. Wait, then repeat this request to exactly the same URL with the same body: that cannot create a second instance. Another version or another startId can." } }],
  "Message start": [503, { error: { code: "startUndecided", message: "It cannot be confirmed yet whether this publication started an instance; one may already exist. Wait, then send exactly the same PUT again: that cannot start a second instance. Another publication ID can." } }],
  "correlated Message": [503, { error: { code: "engineUnanswered", message: "The request got no answer in time, and the Message may still be delivered. Send exactly the same request again: the answer then tells what became of it, and it is not delivered twice." } }],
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
    const inTime = toldInTime(processInstanceId);
    for (const [entry, sent] of Object.entries(entries)) {
      const asked = engine.unanswered();
      const { status, body } = await send(...sent);
      assert.deepEqual([entry, status, body], [entry, ...inTime[entry] ?? unansweredWith[entry] ?? [500, { error: { code: "internalFailure", message: "The request got no answer in time. It may still take effect." } }]]);
      // The request goes on after its answer, so on a slow computer it may ask only then.
      for (const deadline = Date.now() + 5_000; engine.unanswered() === asked && Date.now() < deadline;) await setTimeout(10);
      assert.ok(engine.unanswered() > asked, `${entry} asked the engine nothing`);
    }
    // The Message start goes on without its row, so nobody may read that there is none.
    const looked = await send("GET", entries["Message start"]![1]);
    assert.deepEqual([looked.status, looked.body], unansweredWith["Message start"]);
    // On a computer that stands still for long the look reaches the limit too, and the deployment, which goes on after its answer, tells after ten seconds how it ended.
    const isOfDelay = ({ route, method, error }: typeof failures.reports[number]) => error instanceof DiagnosedFailure && (method === "GET"
      ? error.diagnosis === FailureDiagnosis.RequestUnanswered
      : route === "DefinitionHttpRoutes" && error.diagnosis === FailureDiagnosis.EngineVersionsUntold);
    assert.deepEqual(failures.reports.filter((report) => !isOfDelay(report)).map(({ method, path }) => `${method} ${path}`),
      Object.entries(entries).filter(([entry]) => inTime[entry] === undefined).map(([, [method, path]]) => `${method} ${path.split("?")[0]!}`));

    // One request still waits when the server is told to close, as at a signal. It is another cancellation: one of the same action ID shares the first one's
    // submission, which still waits for the engine, and asks nothing itself.
    const asked = engine.unanswered();
    const waiting = send("PUT", incidentActionPath("cancel-while-closing"), JSON.stringify({ kind: "cancelInstance", processInstanceId }));
    for (const deadline = Date.now() + 5_000; engine.unanswered() === asked && Date.now() < deadline;) await setTimeout(1);
    assert.ok(engine.unanswered() > asked, "the request has not come as far as the engine");
    const begun = performance.now();
    await close();
    assert.ok(performance.now() - begun < answerLimitMs * 3, "closing waited for the engine");
    assert.equal((await waiting).status, 202);
  });
});

test("a start whose engine answers only after the limit is one instance, which the same request again tells", { timeout: 30_000 }, async () => {
  await withSilenceableServer(async ({ engine, failures, send, deploy, restart }) => {
    const review = await deploy("review.bpmn", "cibseven-2.2.0", await readFile(repositoryFile("scenarios/user-task-assignment-form-metadata/process.bpmn")));
    const start = async () => await send("PUT", definitionVersionStartPath(review.processId, review.version, "late"), JSON.stringify({ initialVariables: [] }));
    await restart(answerLimitMs);
    engine.fallSilent();
    assert.deepEqual([(await start()).status, failures.reports.length], [503, 1]);
    engine.answerAgain();
    const told = await start();
    assert.ok(told.status === 200 || told.status === 201, JSON.stringify(told));
    assert.deepEqual([(await start()).body, decodeWorkTaskSnapshot((await send("GET", workTasksPath())).body).tasks.length], [told.body, 1]);
  });
});

test("only a start by hand and a Message start are told at the limit to send the same request again after five seconds", () => {
  const told = (method: string, path: string) => {
    const response = unansweredDefinitionRequest(new Request(`https://platform.example${path}`, { method }));
    return response === null ? null : [response.status, response.headers.get("retry-after")];
  };
  assert.deepEqual(told("PUT", definitionVersionStartPath("Process/1", 2, "start 1")), [503, "5"]);
  for (const method of ["PUT", "GET"]) assert.deepEqual(told(method, messageStartPublicationPath("publication/1")), [503, "5"]);
  for (const [method, path] of [
    ["GET", definitionVersionStartPath("Process", 2, "start")],
    ["PUT", definitionSchedulePath("Process", 2, "date")],
    ["POST", "/api/v1/definitions"],
    ["PUT", "/api/v1/message-start-publications/%"],
  ] as const) assert.equal(told(method, path), null, path);
});

test("the evaluation set-up leaves the server the time to answer what still waits", async () => {
  const [, service] = /^ {2}platform-api:\n((?: {4}.*\n)+)/mu.exec(await readFile(repositoryFile("compose.yaml"), "utf8"))!;
  const [, seconds] = /^ {4}stop_grace_period: (\d+)s$/mu.exec(service!)!;
  // Node keeps the connection of such an answer for five more seconds (`Server.keepAliveTimeout`).
  assert.ok(Number(seconds) * 1_000 > defaultAnswerLimitMs + createServer().keepAliveTimeout);
});
