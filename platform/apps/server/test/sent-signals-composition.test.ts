/** Sending a Signal by its name through the composed local server, to models made for CIB Seven and to one under the BPMN profile beside them. */
import assert from "node:assert/strict";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";
import { setTimeout } from "node:timers/promises";

import { decodePublicSentSignals, decodeSentSignal, decodeWorkTaskSnapshot, definitionVersionStartPath, sentSignalPath, sentSignalsPath, workTasksPath } from "@bpmn-lean/platform-contracts";
import type { SendSignalRequest, SignalResult } from "@bpmn-lean/platform-contracts";

import { withSilenceableServer } from "./support/silenceable-server.ts";
import type { SilenceableServer } from "./support/silenceable-server.ts";

const model = (id: string, body: string) => `<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="Definitions" targetNamespace="urn:test:${id}">
  <bpmn:signal id="Prices" name="price list changed"/><bpmn:process id="${id}" isExecutable="true">${body}</bpmn:process></bpmn:definitions>`;
const flow = (id: string, from: string, to: string) => `<bpmn:sequenceFlow id="${id}" sourceRef="${from}" targetRef="${to}"/>`;
const trigger = `<bpmn:signalEventDefinition id="Trigger" signalRef="Prices"/>`;
/** Waits for the Signal and then asks somebody to check the offer. */
const offer = (id: string, check: string) => model(id, `<bpmn:startEvent id="Start"/><bpmn:intermediateCatchEvent id="Wait">${trigger}</bpmn:intermediateCatchEvent>${check}<bpmn:endEvent id="End"/>
  ${flow("a", "Start", "Wait")}${flow("b", "Wait", "Check")}${flow("c", "Check", "End")}`);
const task = (id: string) => `<bpmn:userTask id="${id}" camunda:candidateGroups="reviewers"/>`;
/** Begins with it. */
const catalogue = model("Catalogue", `<bpmn:startEvent id="Start">${trigger}</bpmn:startEvent>${task("Print")}<bpmn:endEvent id="End"/>${flow("a", "Start", "Print")}${flow("b", "Print", "End")}`);

const reached = (delivered: number, started: number): SignalResult => ({ kind: "broadcast", delivered, started, noLongerWaiting: 0, failed: 0, failedReceivers: [], cutShort: false, startsNotAsked: 0 });
const prices: SendSignalRequest = { name: "price list changed", variables: [{ name: "percent", value: { kind: "integer", value: 3 } }] };

function using({ dataDirectory, send, deploy, close }: SilenceableServer) {
  const ask = async (method: "GET" | "PUT", id: string, request?: SendSignalRequest) => {
    const { status, body } = await send(method, sentSignalPath(id), ...request === undefined ? [] : [JSON.stringify(request)]);
    return [status, decodeSentSignal(body).result] as const;
  };
  return {
    put: async (id: string, request = prices) => await ask("PUT", id, request),
    get: async (id: string) => await ask("GET", id),
    deployOffer: async (id = "Offer", profile = "cibseven-2.2.0", check = task("Check")) => {
      const { processId, version } = await deploy(`${id}.bpmn`, profile, offer(id, check));
      return async (startId: string) => { assert.equal((await send("PUT", definitionVersionStartPath(processId, version, startId), JSON.stringify({ initialVariables: [] }))).status, 201); };
    },
    /** The steps that somebody has to do in whom the Signal moved on. The platform finds those that it began only later, by its search. */
    tasks: async () => decodeWorkTaskSnapshot((await send("GET", workTasksPath())).body).tasks.map(({ task: { id } }) => id.elementId).sort(),
    /** What a server leaves behind that ended after the engine was done with the Signal and before its answer was stored. */
    endBeforeStoring: async () => {
      await close();
      const database = new DatabaseSync(join(dataDirectory, "process-instances.sqlite"));
      try { assert.equal(database.prepare("UPDATE sent_commands SET result_json = NULL, answered_at_epoch_ms = NULL WHERE kind = 'signal'").run().changes, 1); } finally { database.close(); }
    },
  };
}

test("a Signal wakes every offer and begins the catalogue, and a model of the same Signal name under the BPMN profile sleeps on", { timeout: 60_000 }, async () => {
  await withSilenceableServer(async (server) => {
    const { put, get, deployOffer, tasks } = using(server);
    const offered = await deployOffer();
    const standard = await deployOffer("Standard", "bpmn-2.0.2", `<bpmn:userTask id="Check"/>`);
    await server.deploy("catalogue.bpmn", "cibseven-2.2.0", catalogue);
    for (const id of ["a", "b"]) await offered(id);
    await standard("c");
    assert.deepEqual(await put("prices-2027-01"), [200, reached(2, 1)], "three wait for a Signal of that name");
    assert.deepEqual(await tasks(), ["Check", "Check"], "the third one waits on");
    assert.deepEqual(await put("prices-2027-01"), [200, reached(2, 1)]);
    assert.deepEqual(await put("nobody", { name: "stock changed" }), [200, reached(0, 0)], "nobody there is an end too");
    await offered("later");
    assert.deepEqual(await get("nobody"), [200, reached(0, 0)]);
    assert.deepEqual(await tasks(), ["Check", "Check"], "nothing is kept for whoever comes later");
    const { signals } = decodePublicSentSignals((await server.send("GET", sentSignalsPath())).body);
    assert.deepEqual(signals.map(({ commandId, sentBy }) => [commandId, sentBy]), [["nobody", "demo-user"], ["prices-2027-01", "demo-user"]]);
    await server.actAs("reviewers");
    assert.deepEqual([(await server.send("PUT", sentSignalPath("x"), JSON.stringify(prices))).status, (await server.send("GET", sentSignalsPath())).status, (await server.send("GET", sentSignalPath("nobody"))).status], [403, 403, 403],
      "its sender, who has left the group, is somebody else from then on");
    assert.deepEqual(server.failures.reports, []);
  });
});

for (const [name, learn] of [
  ["its sender, who sends it again", async ({ put }: ReturnType<typeof using>) => await put("prices")],
  ["the server itself", async ({ get }: ReturnType<typeof using>, pass: () => void) => {
    assert.deepEqual(await get("prices"), [503, { kind: "undecided" }]);
    pass();
    for (const deadline = Date.now() + 10_000; (await get("prices"))[0] !== 200 && Date.now() < deadline;) await setTimeout(20);
    return await get("prices");
  }],
] as const) {
  test(`a server that ends after the engine reached all and before it stored that reaches nobody twice: ${name} learns it`, { timeout: 60_000 }, async () => {
    await withSilenceableServer(async (server) => {
      const signals = using(server);
      const offered = await signals.deployOffer();
      await server.deploy("catalogue.bpmn", "cibseven-2.2.0", catalogue);
      for (const id of ["a", "b"]) await offered(id);
      assert.deepEqual(await signals.put("prices"), [200, reached(2, 1)]);
      await signals.endBeforeStoring();
      await server.restart(undefined, undefined, undefined, 20);
      await offered("later");
      assert.deepEqual(await learn(signals, () => { server.engine.pass(31_000); }), [200, reached(2, 1)]);
      assert.deepEqual(await signals.tasks(), ["Check", "Check"], "nobody was reached again, nor whoever came since");
      assert.deepEqual(await signals.put("another"), [200, reached(1, 1)], "only the one that came since waited");
    });
  });
}

test("a server that ends while the engine still has the Signal before it passes nobody over", { timeout: 60_000 }, async () => {
  await withSilenceableServer(async (server) => {
    const signals = using(server);
    const offered = await signals.deployOffer();
    for (const id of ["a", "b"]) await offered(id);
    await server.restart(3_000);
    server.engine.fallSilent((name) => name === "command");
    assert.deepEqual(await signals.put("prices"), [503, { kind: "undecided" }]);
    await server.close();
    server.engine.answerAgain();
    await server.restart();
    assert.deepEqual(await signals.put("prices"), [200, reached(2, 0)]);
    assert.deepEqual(await signals.tasks(), ["Check", "Check"]);
  });
});
