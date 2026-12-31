/** A start that the engine takes and refuses on the way to its first wait: nothing runs, and whoever sent it is told why, each time. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { definitionVersionStartPath, messageStartPublicationPath } from "@bpmn-lean/platform-contracts";
import type { DeployedDefinitionVersion } from "@bpmn-lean/platform-contracts";

import { withSilenceableServer } from "./support/silenceable-server.ts";
import type { Answer, SilenceableServer } from "./support/silenceable-server.ts";

const flow = (from: string, to: string) => `<bpmn:sequenceFlow id="${from}_${to}" sourceRef="${from}" targetRef="${to}"/>`;
const file = (body: string, declared = "") => `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance" id="Definitions" targetNamespace="urn:refused">${declared}
  <bpmn:process id="Refused" isExecutable="true">${body}</bpmn:process></bpmn:definitions>`;
const [start, end] = ['<bpmn:startEvent id="Start"/>', '<bpmn:endEvent id="End"/>'];

/** One task for each unit of the variable `count`. */
const counted = file(`${start}<bpmn:userTask id="Task"><bpmn:multiInstanceLoopCharacteristics><bpmn:loopCardinality xsi:type="bpmn:tFormalExpression">\${count}</bpmn:loopCardinality>
  </bpmn:multiInstanceLoopCharacteristics></bpmn:userTask>${end}${flow("Start", "Task")}${flow("Task", "End")}`);
const count = (value: number) => ({ initialVariables: [{ name: "count", value: { kind: "integer", value } }] });

/** A task that is handed the texts `a` and `b` as one. */
const joined = file(`${start}<bpmn:userTask id="Task"><bpmn:extensionElements><camunda:inputOutput><camunda:inputParameter name="both">\${a}\${b}</camunda:inputParameter></camunda:inputOutput></bpmn:extensionElements></bpmn:userTask>${end}
  ${flow("Start", "Task")}${flow("Task", "End")}`);
const texts = (length: number) => ({ initialVariables: ["a", "b"].map((name) => ({ name, value: { kind: "string", value: name.repeat(length) } })) });

/** More Timers at once than the engine keeps, behind a Start Event of the kind `begun`. */
const timers = (begun: string, declared = "") => file(`${begun}<bpmn:parallelGateway id="Fork"/>${flow("Start", "Fork")}${Array.from({ length: 65 }, (_, index) =>
  `<bpmn:intermediateCatchEvent id="Wait${String(index)}"><bpmn:timerEventDefinition><bpmn:timeDuration xsi:type="bpmn:tFormalExpression">PT1H</bpmn:timeDuration></bpmn:timerEventDefinition></bpmn:intermediateCatchEvent>
  <bpmn:endEvent id="End${String(index)}"/>${flow("Fork", `Wait${String(index)}`)}${flow(`Wait${String(index)}`, `End${String(index)}`)}`).join("")}`, declared);

const starting = (server: SilenceableServer, { processId, version }: DeployedDefinitionVersion) => (startId: string, command: unknown): Promise<Answer> =>
  server.send("PUT", definitionVersionStartPath(processId, version, startId), JSON.stringify(command));
const refusalOf = ({ status, body }: Answer) => {
  assert.equal(status, 422, JSON.stringify(body));
  const { status: told, refusal } = body as Readonly<{ status: string; refusal: unknown }>;
  assert.equal(told, "refused");
  return refusal;
};

const usedUp = (id: string) => ({ error: { code: "conflict",
  message: `The engine refused the start with this ${id}, and nothing runs under it. The ${id} is used up all the same, so this request started nothing. To start an instance with these details, send them with a new ${id}.` } });

test("a start whose values the model cannot take is refused with what the engine says, the same for each repeat and after a restart", { timeout: 30_000 }, async () => {
  await withSilenceableServer(async (server) => {
    const start = starting(server, await server.deploy("counted.bpmn", "cibseven-2.2.0", counted));
    const refusal = { outcome: "rolledBack", code: "multiInstance.negativeCount" };
    assert.deepEqual(refusalOf(await start("minus", count(-1))), refusal);
    assert.deepEqual(refusalOf(await start("minus", count(-1))), refusal);
    await server.restart();
    assert.deepEqual(refusalOf(await start("minus", count(-1))), refusal);
    assert.deepEqual(await start("minus", count(1)), { status: 409, body: usedUp("start ID") }, "the start ID is used up, also for other values");
    assert.equal((await start("plus", count(1))).status, 201);
    assert.deepEqual(server.failures.reports, [], "it is no failure of the server's");
  });
});

test("a refused start has the reason that a completion would have", { timeout: 30_000 }, async () => {
  await withSilenceableServer(async (server) => {
    const start = starting(server, await server.deploy("joined.bpmn", "cibseven-2.2.0", joined));
    const { outcome, reason } = refusalOf(await start("long", texts(4_097))) as Readonly<{ outcome: string; reason: string }>;
    assert.deepEqual([outcome, reason], ["unsupported", "resultNotStorable"]);
    assert.equal((await start("short", texts(4_096))).status, 201);
  });
});

test("two requests of one start at once are both told that it was refused", { timeout: 30_000 }, async () => {
  await withSilenceableServer(async (server) => {
    const start = starting(server, await server.deploy("counted.bpmn", "cibseven-2.2.0", counted));
    const answers = await Promise.all(Array.from({ length: 4 }, () => start("both", count(-1))));
    for (const answer of answers) if (answer.status !== 503) assert.deepEqual(refusalOf(answer), { outcome: "rolledBack", code: "multiInstance.negativeCount" });
    assert.ok(answers.some(({ status }) => status === 422));
  });
});

test("once the engine has forgotten a refused start, a repeat is told that nothing runs and that the reason is no longer known", { timeout: 30_000 }, async () => {
  await withSilenceableServer(async (server) => {
    const start = starting(server, await server.deploy("counted.bpmn", "cibseven-2.2.0", counted));
    refusalOf(await start("minus", count(-1)));
    server.engine.forget();
    assert.equal(refusalOf(await start("minus", count(-1))), null);
    assert.deepEqual(await start("minus", count(1)), { status: 409, body: usedUp("start ID") });
  });
});

test("a refused Message start is told as such by its publication, for each repeat and to whoever reads it", { timeout: 30_000 }, async () => {
  await withSilenceableServer(async (server) => {
    const declared = '<bpmn:message id="Order" name="order"/><bpmn:interface id="Orders" name="orders"><bpmn:operation id="Place" name="place"><bpmn:inMessageRef>Order</bpmn:inMessageRef></bpmn:operation></bpmn:interface>';
    const definition = await server.deploy("timers.bpmn", "bpmn-2.0.2",
      timers('<bpmn:startEvent id="Start"><bpmn:messageEventDefinition messageRef="Order"><bpmn:operationRef>Place</bpmn:operationRef></bpmn:messageEventDefinition></bpmn:startEvent>', declared));
    const [messageStart] = definition.startCapabilities.messageStarts;
    const publish = (own: object = {}) => server.send("PUT", messageStartPublicationPath("order-1"),
      JSON.stringify({ definition: { processId: definition.processId, version: definition.version }, messageStart, ...own }));
    const refusal = { outcome: "rejected", code: "host.capacity.pendingTimers", reason: "tooManyTimers" };
    assert.deepEqual(refusalOf(await publish()), refusal);
    assert.deepEqual(refusalOf(await publish()), refusal);
    await server.restart();
    const read = await server.send("GET", messageStartPublicationPath("order-1"));
    assert.deepEqual([read.status, (read.body as Readonly<{ refusal: unknown }>).refusal], [200, refusal]);
    assert.deepEqual(await publish({ businessKey: "Order 1" }), { status: 409, body: usedUp("publication ID") });
    server.engine.forget();
    assert.equal(refusalOf(await publish()), null);
    assert.deepEqual(await publish({ businessKey: "Order 1" }), { status: 409, body: usedUp("publication ID") });
    assert.deepEqual(server.failures.reports, []);
  });
});
