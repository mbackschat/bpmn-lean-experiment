/**
 * Signals that a program sends by their names, over a real Temporal and a real PostgreSQL in shared mode: to every offer that waits and to
 * the catalogue that begins with one, both as models made for CIB Seven have them, beside one under the BPMN profile, which no name reaches.
 * The server ends twice, once after the engine reached all and once while it still does.
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import { setTimeout as delay } from "node:timers/promises";

import { decodePublicSentSignals, decodeSentSignal, sentSignalPath, sentSignalsPath } from "@bpmn-lean/platform-contracts";
import type { SendSignalRequest, SignalResult } from "@bpmn-lean/platform-contracts";

import { withPlatform } from "../restore/restore-support.ts";
import type { Platform } from "../restore/restore-support.ts";
import { definitions, deploy, isWritingAnAnswer, loseTheFirstAnswer, sentCommandsHost, startInstance, untilStatus } from "./sent-support.ts";

const head = definitions("sent-signals");
/** One that waits for the same Signal twice in a row, so that one that arrives twice would end it. */
const waitingTwice = (processId: string): string => `${head}<bpmn:signal id="Changed" name="price list changed"/><bpmn:process id="${processId}" isExecutable="true">
  <bpmn:startEvent id="Start"/><bpmn:intermediateCatchEvent id="First"><bpmn:signalEventDefinition id="FirstSignal" signalRef="Changed"/></bpmn:intermediateCatchEvent>
  <bpmn:intermediateCatchEvent id="Second"><bpmn:signalEventDefinition id="SecondSignal" signalRef="Changed"/></bpmn:intermediateCatchEvent><bpmn:endEvent id="End"/>
  <bpmn:sequenceFlow id="A" sourceRef="Start" targetRef="First"/><bpmn:sequenceFlow id="B" sourceRef="First" targetRef="Second"/><bpmn:sequenceFlow id="C" sourceRef="Second" targetRef="End"/>
</bpmn:process></bpmn:definitions>`;
const catalogue = `${head}<bpmn:signal id="Changed" name="price list changed"/><bpmn:process id="Catalogue" isExecutable="true">
  <bpmn:startEvent id="Start"><bpmn:signalEventDefinition id="Trigger" signalRef="Changed"/></bpmn:startEvent><bpmn:endEvent id="End"/><bpmn:sequenceFlow id="A" sourceRef="Start" targetRef="End"/>
</bpmn:process></bpmn:definitions>`;

const { database, temporal } = sentCommandsHost("signals");
const change: SendSignalRequest = { name: "price list changed" };
const reached = (delivered: number): SignalResult => ({ kind: "broadcast", delivered, started: 1, noLongerWaiting: 0, failed: 0, failedReceivers: [], cutShort: false, startsNotAsked: 0 });

test("a Signal reaches every offer once and begins the catalogue, however often it is sent, and no model under the BPMN profile", async (context) => {
  await withPlatform(database, temporal(), async (platform) => {
    await deploy(platform, "offer.bpmn", waitingTwice("Offer"));
    await deploy(platform, "catalogue.bpmn", catalogue);
    await deploy(platform, "standard.bpmn", waitingTwice("Standard"), "bpmn-2.0.2");
    const offers = [await startInstance(platform, "Offer", "1"), await startInstance(platform, "Offer", "2"), await startInstance(platform, "Offer", "3")];
    const standard = await startInstance(platform, "Standard", "1");
    const sentAt = Date.now();
    assert.deepEqual(await sent(platform, "first"), [200, reached(3)]);
    context.diagnostic(`a Signal to three offers and the catalogue was answered after ${String(Date.now() - sentAt)} ms`);
    for (let time = 0; time < 3; time += 1) assert.deepEqual(await sent(platform, "first"), [200, reached(3)]);
    for (const offer of offers) await untilStatus(platform, offer, "running");
    assert.deepEqual(await sent(platform, "second"), [200, reached(3)]);
    for (const offer of offers) await untilStatus(platform, offer, "completed");
    await untilStatus(platform, standard, "running");
    assert.deepEqual(await sent(platform, "third"), [200, reached(0)]);
    const { signals } = decodePublicSentSignals((await platform.ask("GET", sentSignalsPath())).body);
    assert.deepEqual(signals.map(({ commandId }) => commandId), ["third", "second", "first"]);
  });
});

test("a server that is killed after the engine reached all, and before it stored that, reaches nobody twice", async (context) => {
  const offers = await withPlatform(database, temporal(), async (platform) => {
    const waiting = [await startInstance(platform, "Offer", "4"), await startInstance(platform, "Offer", "5")];
    await loseTheFirstAnswer(database, "stored", 20);
    const unanswered = put(platform, "stored").then(() => "answered", () => "broken off");
    for (const endsAt = Date.now() + 20_000; !await isWritingAnAnswer(database); await delay(100)) {
      if (Date.now() > endsAt) throw new Error("the server never wrote the answer");
    }
    await platform.killServer();
    assert.equal(await unanswered, "broken off");
    return waiting;
  });
  await withPlatform(database, temporal(), async (platform) => {
    const from = Date.now();
    assert.deepEqual(await sent(platform, "stored"), [200, reached(2)]);
    context.diagnostic(`the next server told the answer after ${String(Date.now() - from)} ms`);
    for (const offer of offers) await untilStatus(platform, offer, "running");
    assert.deepEqual(await sent(platform, "after stored"), [200, reached(2)], "both offers still wait for the second one");
    for (const offer of offers) await untilStatus(platform, offer, "completed");
  });
});

test("a server that is killed while the engine still goes from one receiver to the next passes nobody over and reaches nobody twice", async () => {
  const count = 30;
  await withPlatform(database, temporal(), async (platform) => {
    for (let offer = 0; offer < count; offer += 1) await startInstance(platform, "Offer", `many ${String(offer)}`);
    const unanswered = put(platform, "spread").then(() => "answered", () => "broken off");
    await delay(200);
    await platform.killServer();
    assert.equal(await unanswered, "broken off", "or the server would have been killed after the sending and not in the middle of it");
  });
  await withPlatform(database, temporal(), async (platform) => {
    assert.deepEqual(await sent(platform, "spread"), [200, reached(count)]);
    assert.deepEqual(await sent(platform, "after spread"), [200, reached(count)], "every offer still waits for the second one");
  });
});

const put = async (platform: Platform, commandId: string) => await platform.ask("PUT", sentSignalPath(commandId), { type: "application/json", content: JSON.stringify(change) });

/** Sends the Signal, and sends it again where the answer asks for that, as a program does. */
async function sent(platform: Platform, commandId: string): Promise<readonly [number, SignalResult]> {
  for (let attempt = 1; ; attempt += 1) {
    const { status, body, headers } = await put(platform, commandId);
    if (status !== 503 || headers.get("retry-after") === null || attempt === 5) return [status, decodeSentSignal(body).result];
    await delay(1_000);
  }
}
