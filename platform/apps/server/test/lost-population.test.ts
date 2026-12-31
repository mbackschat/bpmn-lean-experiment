/** What a request is told once the engine's population has ended, which nobody but whoever runs the platform can cure. */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import { FailureDiagnosis, definitionCorrelatedMessagePublicationPath, definitionCorrelatedMessagesPath, definitionVersionStartPath, messageStartPublicationPath } from "@bpmn-lean/platform-contracts";
import type { DefinitionCorrelatedMessageCapabilities, DefinitionCorrelatedMessagePublication, PublicApiErrorResponse } from "@bpmn-lean/platform-contracts";

import { repositoryFile, withSilenceableServer } from "./support/silenceable-server.ts";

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
    engine.losePopulation();

    const { channel, correlationKeyId } = message;
    const published = await send("PUT", definitionCorrelatedMessagePublicationPath(processId, version, "first"),
      JSON.stringify({ channel, correlationKeyId, payload: { kind: "string", value: "ref-1" } }));
    assert.equal(published.status, 503);
    assert.deepEqual((published.body as DefinitionCorrelatedMessagePublication).resolution, { kind: "notAccepted", commandId: "first", code: "host.population.ended" });

    const start = await send("PUT", definitionVersionStartPath(processId, version, "first"), JSON.stringify({ initialVariables: [] }));
    const messageStart = await send("PUT", messageStartPublicationPath("first"),
      JSON.stringify({ definition: { processId: shipping.processId, version: shipping.version }, messageStart: shipping.startCapabilities.messageStarts[0] }));
    for (const { status, body } of [start, messageStart]) {
      assert.equal(status, 500);
      const { code, message: text } = (body as PublicApiErrorResponse).error;
      assert.equal(code, "internalFailure");
      assert.doesNotMatch(text, /repeat|again/iu);
    }
    assert.equal((await send("GET", messageStartPublicationPath("first"))).status, 404, "nothing was stored that a recovery would send");
    assert.deepEqual(failures.reports.map(({ error }) => (error as Error).message), Array.from({ length: 3 }, () => FailureDiagnosis.EnginePopulationGone));
  });
});
