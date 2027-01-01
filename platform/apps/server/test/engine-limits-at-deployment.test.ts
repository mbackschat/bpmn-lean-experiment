/** What the engine takes at most of one model: a deployment over such a limit says so over HTTP, and leaves neither a version nor a used-up number. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { definitionVersionsPath } from "@bpmn-lean/platform-contracts";

import { deploying, withSilenceableServer } from "./support/silenceable-server.ts";

const cib = "cibseven-2.2.0";

/** A process that begins with one Message for each of `names`. */
function begunBy(processId: string, names: readonly string[]): string {
  const messages = names.map((name, index) => `<bpmn:message id="Message_${index}" name="${name}"/>`);
  const starts = names.map((_, index) => `<bpmn:startEvent id="Start_${index}"><bpmn:messageEventDefinition id="Trigger_${index}" messageRef="Message_${index}"/></bpmn:startEvent>
    <bpmn:sequenceFlow id="Flow_${index}" sourceRef="Start_${index}" targetRef="End"/>`);
  return `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" id="Definitions_1" targetNamespace="http://bpmn.io/schema/bpmn">
  ${messages.join("")}<bpmn:process id="${processId}" isExecutable="true">${starts.join("")}<bpmn:endEvent id="End"/></bpmn:process></bpmn:definitions>`;
}

type Refusal = Readonly<{ diagnostics?: readonly Readonly<{ code: string; evidence: string }>[] }>;

test("a model that begins with more Messages than the engine takes is refused with the limit, and no attempt is stored or uses up a number", { timeout: 30_000 }, async () => {
  await withSilenceableServer(async (server) => {
    const names = ["By shop", "By phone", "By mail", "By letter", "By fax"];
    for (const _attempt of [1, 2]) {
      const { status, body } = await server.send(...deploying("order.bpmn", cib, begunBy("Order", names)));
      assert.deepEqual([status, (body as Refusal).diagnostics], [422, [{ code: "host.population.deploymentMessageStartsBound", element: null,
        evidence: "`Order` begins with 5 Messages of different names. The engine takes at most 4. Divide it into processes that begin with at most 4 each and call a process with what they have in common." }]]);
    }
    assert.equal((await server.deploy("order.bpmn", cib, begunBy("Order", names.slice(0, 4)))).version, 1);
    assert.deepEqual(server.failures.reports, []);
  });
});

test("the first process too many with one Message name is refused with the limit, and is not left waiting", { timeout: 60_000 }, async () => {
  await withSilenceableServer(async (server) => {
    for (let number = 1; number <= 64; number += 1) await server.deploy("shared.bpmn", "bpmn-2.0.2", begunBy(`Process_${number}`, ["Prices changed"]));
    const { status, body } = await server.send(...deploying("shared.bpmn", "bpmn-2.0.2", begunBy("Process_65", ["Prices changed"])));
    assert.deepEqual([status, (body as Refusal).diagnostics?.map(({ code }) => code)], [422, ["host.population.messageStartSubscribersBound"]], JSON.stringify(body));
    assert.deepEqual((await server.send("GET", definitionVersionsPath("Process_65"))).body, { processId: "Process_65", versions: [] });
    assert.equal((await server.deploy("shared.bpmn", "bpmn-2.0.2", begunBy("Process_65", ["Prices dropped"]))).version, 1);
    assert.deepEqual(server.failures.reports, []);
  });
});

test("where two deployments come at once for the last place of a Message name, the one that waits is told the name, the limit and what helps, and so are those behind it", { timeout: 90_000 }, async () => {
  await withSilenceableServer(async (server) => {
    const message = (body: unknown): string => (body as Readonly<{ error: { message: string } }>).error.message;
    const place = (processId: string, name = "Prices changed") => server.send(...deploying("shared.bpmn", "bpmn-2.0.2", begunBy(processId, [name])));
    for (let number = 1; number <= 63; number += 1) await server.deploy("shared.bpmn", "bpmn-2.0.2", begunBy(`Process_${number}`, ["Prices changed"]));
    server.engine.fallSilent((name) => name === "registerDeployment");
    const both = [place("Process_64"), place("Process_65")];
    while (server.engine.unanswered() < 2) await new Promise((resolve) => { setTimeout(resolve, 5); });
    server.engine.answerAgain();
    const answers = await Promise.all(both);
    assert.deepEqual(answers.map(({ status }) => status).toSorted(), [201, 409]);
    const waiting = answers[0]!.status === 409 ? "Process_64" : "Process_65";
    const cause = "64 other processes begin with a Message named `Prices changed`. The engine takes at most 64. " +
      "Deploy a new version of one of them that does not begin with it; the version that waits is then taken by itself, which can take up to five minutes. " +
      `A new version of \`${waiting}\` would wait too. To go on at once, deploy the model under another process ID and give the Message another name there.`;
    assert.equal(message(answers.find(({ status }) => status === 409)!.body), `Version 1 of \`${waiting}\` is saved. The engine has not taken it yet. ${cause}`);
    const later = await place(waiting, "Prices dropped");
    assert.deepEqual([later.status, message(later.body)], [409, `Version 2 of \`${waiting}\` is saved. The engine has not taken version 1, which comes first, yet. ${cause}`]);
    await server.deploy("shared.bpmn", "bpmn-2.0.2", begunBy("Process_1", ["Prices dropped"]));
    assert.equal((await server.deploy("shared.bpmn", "bpmn-2.0.2", begunBy(waiting, ["Prices dropped"]))).version, 3, "the advice works");
  });
});

test("in a CIB model a Message name belongs to one process: a second one is told so", { timeout: 30_000 }, async () => {
  await withSilenceableServer(async (server) => {
    await server.deploy("order.bpmn", cib, begunBy("Order", ["Order received"]));
    const { status, body } = await server.send(...deploying("billing.bpmn", cib, begunBy("Billing", ["Order received"])));
    assert.equal(status, 409, JSON.stringify(body));
    assert.match(JSON.stringify(body), /another process already starts by a message of the same name/u);
    assert.equal((await server.deploy("order.bpmn", cib, begunBy("Order", ["Order received"]))).version, 2, "the process itself may keep it");
  });
});
