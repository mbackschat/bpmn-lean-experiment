/** What a request is told once the engine has no population, which nobody but whoever runs the platform can cure. */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import { FailureDiagnosis, definitionCorrelatedMessagePublicationPath, definitionCorrelatedMessagesPath, definitionSchedulePath, definitionVersionStartPath, messageStartPublicationPath } from "@bpmn-lean/platform-contracts";
import type { DefinitionCorrelatedMessageCapabilities, DefinitionCorrelatedMessagePublication, PublicApiErrorResponse } from "@bpmn-lean/platform-contracts";

import { deploying, repositoryFile, withSilenceableServer } from "./support/silenceable-server.ts";

const started = `<?xml version="1.0" encoding="UTF-8"?><definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:orders">
  <message id="Order" name="order"/><interface id="Orders" name="orders"><operation id="Place" name="place"><inMessageRef>Order</inMessageRef></operation></interface>
  <process id="Shipping" isExecutable="true"><startEvent id="Start"><messageEventDefinition messageRef="Order"><operationRef>Place</operationRef></messageEventDefinition></startEvent>
  <endEvent id="End"/><sequenceFlow id="f" sourceRef="Start" targetRef="End"/></process></definitions>`;

test("without the engine's population no answer asks for a repeat that cannot help, and the log names the reason each time", { timeout: 30_000 }, async () => {
  await withSilenceableServer(async ({ deploy, engine, failures, send }) => {
    const { processId, version } = await deploy("settlement.bpmn", "bpmn-2.0.2", await readFile(repositoryFile("scenarios/message-key-correlation/process.bpmn")));
    const shipping = await deploy("shipping.bpmn", "bpmn-2.0.2", started);
    const { messages: [message] } = (await send("GET", definitionCorrelatedMessagesPath(processId, version))).body as DefinitionCorrelatedMessageCapabilities;
    assert.ok(message !== undefined);
    const planned = await deploy("dated.bpmn", "bpmn-2.0.2", dated);
    engine.losePopulation();

    const { channel, correlationKeyId } = message;
    const published = await send("PUT", definitionCorrelatedMessagePublicationPath(processId, version, "first"),
      JSON.stringify({ channel, correlationKeyId, payload: { kind: "string", value: "ref-1" } }));
    assert.equal(published.status, 503);
    assert.deepEqual((published.body as DefinitionCorrelatedMessagePublication).resolution, { kind: "notAccepted", commandId: "first", code: "host.population.absent" });

    const start = await send("PUT", definitionVersionStartPath(processId, version, "first"), JSON.stringify({ initialVariables: [] }));
    const messageStart = await send("PUT", messageStartPublicationPath("first"),
      JSON.stringify({ definition: { processId: shipping.processId, version: shipping.version }, messageStart: shipping.startCapabilities.messageStarts[0] }));
    const date = await send("PUT", definitionSchedulePath(planned.processId, planned.version, "first"), JSON.stringify({ dueAt: "2100-01-01T00:00:00.000Z" }));
    for (const { status, body } of [start, messageStart, date]) {
      const { code, message: text } = (body as PublicApiErrorResponse<string>).error;
      assert.deepEqual([status, code], [503, "operatorNeeded"]);
      assert.match(text, /^Nothing was stored or started\. .*no population.*tell whoever runs the platform/u);
      assert.doesNotMatch(text, /again|wait, then/iu);
    }
    assert.equal((await send("GET", messageStartPublicationPath("first"))).status, 404, "nothing was stored that a recovery would send");
    assert.deepEqual(failures.reports.map(({ error }) => (error as Error).message), Array.from({ length: 4 }, () => FailureDiagnosis.EnginePopulationGone));
  });
});

const dated = `<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:orders"><process id="Dated" isExecutable="true">
  <startEvent id="Start"><timerEventDefinition><timeDate>2100-01-01T00:00:00Z</timeDate></timerEventDefinition></startEvent>
  <endEvent id="End"/><sequenceFlow id="f" sourceRef="Start" targetRef="End"/></process></definitions>`;

const calling = `<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="https://bpmn-lean.org/scenarios/message-key-correlation">
  <process id="Order" isExecutable="true"><startEvent id="Start"/><callActivity id="Settle" calledElement="Process_SettlementCorrelation"/><endEvent id="End"/>
  <sequenceFlow id="f" sourceRef="Start" targetRef="Settle"/><sequenceFlow id="g" sourceRef="Settle" targetRef="End"/></process></definitions>`;

test("a Message for a process of another file is told to be impossible without the engine's population, and so are the Messages of its version", { timeout: 30_000 }, async () => {
  await withSilenceableServer(async ({ deploy, engine, failures, send }) => {
    await deploy("settlement.bpmn", "bpmn-2.0.2", await readFile(repositoryFile("scenarios/message-key-correlation/process.bpmn")));
    const { processId, version } = await deploy("order.bpmn", "bpmn-2.0.2", calling);
    const { messages: [message] } = (await send("GET", definitionCorrelatedMessagesPath(processId, version))).body as DefinitionCorrelatedMessageCapabilities;
    assert.ok(message !== undefined);
    engine.losePopulation();

    const { channel, correlationKeyId } = message;
    const answers = [
      await send("PUT", definitionCorrelatedMessagePublicationPath(processId, version, "first"), JSON.stringify({ channel, correlationKeyId, payload: { kind: "string", value: "ref-1" } })),
      await send("GET", definitionCorrelatedMessagesPath(processId, version)),
    ];
    for (const { status, body } of answers) {
      const { code, message: text } = (body as PublicApiErrorResponse<string>).error;
      assert.deepEqual([status, code], [503, "correlationUnavailable"]);
      assert.match(text, /no population.*tell whoever runs the platform/u);
      assert.doesNotMatch(text, /send .*again/iu);
    }
    assert.deepEqual(failures.reports.map(({ error }) => (error as Error).message), Array.from({ length: 2 }, () => FailureDiagnosis.EnginePopulationGone));
  });
});

test("a deployment without the engine's population says what is so and who ends it", { timeout: 30_000 }, async () => {
  await withSilenceableServer(async ({ engine, send }) => {
    engine.losePopulation();
    const { status, body } = await send(...deploying("shipping.bpmn", "bpmn-2.0.2", started));
    const { code, message } = (body as PublicApiErrorResponse<string>).error;
    assert.deepEqual([status, code], [503, "engineVersionsUnavailable"]);
    assert.match(message, /Nothing was stored\. .*no population.*tell whoever runs the platform/u);
    assert.doesNotMatch(message, /in time|try again/iu);
  });
});
