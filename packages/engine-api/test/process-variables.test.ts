/**
 * The variable commands from outside: where a write addressed to an open step or Sub-Process lands, who sees it, and
 * what a caller is told when nothing was written.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  EngineDefinitionStartStatus,
  completeWork,
  engineProcessLocatorForCanonicalProcess,
  removeEngineProcessVariables,
  setEngineProcessVariables,
  startBpmnDefinitionVersion,
  type EngineBinding,
  type EngineHost,
  type EngineVariableSubject,
} from "@bpmn-lean/engine-api";
import { NotTakenError } from "@bpmn-lean/temporal-host/host";

import { cibProfile, deployed, limits, sha256, standardProfile, testHost, testPopulation, type TestHost } from "./support.ts";

const instance = "variables-instance";
const locator = engineProcessLocatorForCanonicalProcess(testPopulation, instance);
const workflowId = decodeURIComponent(locator.slice("bpmn-process:".length));

const definitions = (processes: string): Uint8Array => new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn"
  xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance" id="Definitions" targetNamespace="urn:variables">${processes}</bpmn:definitions>`);

/** Beside each other: a Sub-Process with an `amount` of its own around the User Task `Check`, a User Task before a service that is given `amount`, and a wait for `ready`. */
const model = definitions(`<bpmn:process id="Order" isExecutable="true">
  <bpmn:startEvent id="Start"/><bpmn:parallelGateway id="Fork"/>
  <bpmn:subProcess id="Payment">
    <bpmn:extensionElements><camunda:inputOutput><camunda:inputParameter name="amount">\${amount}</camunda:inputParameter></camunda:inputOutput></bpmn:extensionElements>
    <bpmn:startEvent id="PaymentStart"/><bpmn:userTask id="Check"/><bpmn:endEvent id="PaymentEnd"/>
    <bpmn:sequenceFlow id="p1" sourceRef="PaymentStart" targetRef="Check"/><bpmn:sequenceFlow id="p2" sourceRef="Check" targetRef="PaymentEnd"/>
  </bpmn:subProcess>
  <bpmn:userTask id="Pack"/>
  <bpmn:serviceTask id="Ship" camunda:type="external" camunda:topic="ship">
    <bpmn:extensionElements><camunda:inputOutput><camunda:inputParameter name="charged">\${amount}</camunda:inputParameter></camunda:inputOutput></bpmn:extensionElements>
  </bpmn:serviceTask>
  <bpmn:intermediateCatchEvent id="Ready"><bpmn:conditionalEventDefinition><bpmn:condition xsi:type="bpmn:tFormalExpression">\${ready == true}</bpmn:condition></bpmn:conditionalEventDefinition></bpmn:intermediateCatchEvent>
  <bpmn:userTask id="Announce"/><bpmn:parallelGateway id="Join"/><bpmn:endEvent id="End"/>
  <bpmn:sequenceFlow id="f1" sourceRef="Start" targetRef="Fork"/><bpmn:sequenceFlow id="f2" sourceRef="Fork" targetRef="Payment"/>
  <bpmn:sequenceFlow id="f3" sourceRef="Fork" targetRef="Pack"/><bpmn:sequenceFlow id="f4" sourceRef="Fork" targetRef="Ready"/>
  <bpmn:sequenceFlow id="f5" sourceRef="Pack" targetRef="Ship"/><bpmn:sequenceFlow id="f6" sourceRef="Ready" targetRef="Announce"/>
  <bpmn:sequenceFlow id="f7" sourceRef="Payment" targetRef="Join"/><bpmn:sequenceFlow id="f8" sourceRef="Ship" targetRef="Join"/>
  <bpmn:sequenceFlow id="f9" sourceRef="Announce" targetRef="Join"/><bpmn:sequenceFlow id="f10" sourceRef="Join" targetRef="End"/>
</bpmn:process>`);

const integer = (name: string, value: number): EngineBinding => ({ name, value: { kind: "integer", value } });
const text = (name: string, value: string): EngineBinding => ({ name, value: { kind: "string", value } });
const at = (elementId: string, activation = 1): EngineVariableSubject => ({ occurrence: { processInstanceId: instance, elementId, activation } });

async function started(): Promise<TestHost> {
  const host = testHost();
  const start = await startBpmnDefinitionVersion(await deployed({
    host, bytes: model, sourceId: "order", expectedSha256: await sha256(model), profile: await cibProfile(),
    expectedProcessId: "Order", version: 1, processInstanceId: instance,
    initialVariables: [integer("amount", 10), { name: "ready", value: { kind: "boolean", value: false } }], limits,
  }));
  assert.equal(start.status, EngineDefinitionStartStatus.Started, JSON.stringify(start));
  return host;
}

let commands = 0;
const address = (host: EngineHost, subject: EngineVariableSubject, commandId = `command-${String(commands += 1)}`) =>
  ({ host, locator, hostingProcessInstanceId: instance, commandId, subject });
const set = (host: EngineHost, subject: EngineVariableSubject, values: readonly EngineBinding[], local?: boolean) =>
  setEngineProcessVariables({ ...address(host, subject), values, ...(local === undefined ? {} : { local }) }, Infinity);
const remove = (host: EngineHost, subject: EngineVariableSubject, names: readonly string[], local?: boolean) =>
  removeEngineProcessVariables({ ...address(host, subject), names, ...(local === undefined ? {} : { local }) }, Infinity);

type State = Readonly<{
  revision: number;
  variables: readonly EngineBinding[];
  scopes: readonly Readonly<{ scope: Readonly<{ elementId: string }>; variables: readonly EngineBinding[] }>[];
  openWaits: readonly Readonly<{ id: Readonly<{ elementId: string }>; detail: Readonly<Record<string, unknown>> }>[];
}>;
const state = async (host: TestHost): Promise<State> => await host.processes.observation(workflowId) as unknown as State;
const payment = async (host: TestHost) => (await state(host)).scopes.find(({ scope }) => scope.elementId === "Payment")?.variables;
const root = async (host: TestHost, name: string) => (await state(host)).variables.find((binding) => binding.name === name);
const verdict = async (result: ReturnType<typeof set>) => {
  const answer = await result;
  return answer.kind === "semantic" ? `${answer.outcome} ${String(answer.code)}` : answer.kind;
};

test("a write at a task goes to the nearest scope that has the name, and a new name to the instance's top level", async () => {
  const host = await started();
  assert.equal(await verdict(set(host, at("Check"), [integer("amount", 20), text("remark", "checked")])), "committed null");
  assert.deepEqual(await payment(host), [integer("amount", 20)]);
  assert.deepEqual([await root(host, "amount"), await root(host, "remark")], [integer("amount", 10), text("remark", "checked")]);
  assert.equal(await verdict(set(host, at("Pack"), [integer("amount", 30)])), "committed null");
  assert.deepEqual([await payment(host), await root(host, "amount")], [[integer("amount", 20)], integer("amount", 30)]);
});

test("an open Sub-Process and any open wait are addresses too, and a removal searches as a write does", async () => {
  const host = await started();
  assert.equal(await verdict(set(host, at("Payment"), [integer("amount", 20)])), "committed null");
  assert.deepEqual([await payment(host), await root(host, "amount")], [[integer("amount", 20)], integer("amount", 10)]);
  assert.equal(await verdict(remove(host, at("Check"), ["amount", "never set"])), "committed null");
  assert.deepEqual([await payment(host) ?? [], await root(host, "amount")], [[], integer("amount", 10)]);
  assert.equal(await verdict(remove(host, at("Ready"), ["amount"])), "committed null");
  assert.equal(await root(host, "amount"), undefined);
});

test("a command at the instance acts at its top level, a local one alike, and fires the condition that waits there", async () => {
  for (const local of [undefined, true]) {
    const host = await started();
    const whole = { processInstanceId: instance };
    assert.equal(await verdict(set(host, whole, [integer("amount", 30), { name: "ready", value: { kind: "boolean", value: true } }, text("remark", "new")], local)), "committed null");
    assert.deepEqual([await payment(host), await root(host, "amount"), await root(host, "remark")],
      [[integer("amount", 10)], integer("amount", 30), text("remark", "new")]);
    assert.deepEqual((await state(host)).openWaits.map(({ id }) => id.elementId).sort(), ["Announce", "Check", "Pack"]);
    assert.equal(await verdict(remove(host, whole, ["amount", "never set"], local)), "committed null");
    assert.deepEqual([await payment(host), await root(host, "amount")], [[integer("amount", 10)], undefined]);
  }
});

test("a write fires the condition that waits for it, and a service under way keeps the value it was given", async () => {
  const host = await started();
  await completeWork({ host, locator, hostingProcessInstanceId: instance, completion: { commandId: "pack", taskId: { processInstanceId: instance, elementId: "Pack", activation: 1 }, values: [] } }, Infinity);
  const given = async () => (await state(host)).openWaits.find(({ id }) => id.elementId === "Ship")?.detail;
  const before = await given();
  assert.match(JSON.stringify(before), /"charged"/u);
  assert.equal(await verdict(set(host, at("Ship"), [integer("amount", 99), { name: "ready", value: { kind: "boolean", value: true } }])), "committed null");
  assert.deepEqual(await given(), before);
  const open = (await state(host)).openWaits.map(({ id }) => id.elementId).sort();
  assert.deepEqual(open, ["Announce", "Check", "Ship"]);
});

test("sent again unchanged a command is answered as the first time and writes nothing twice", async () => {
  const host = await started();
  const request = { ...address(host, at("Pack"), "write-1"), values: [text("remark", "first")] };
  const committed = { kind: "semantic", commandId: "write-1", outcome: "committed", code: null };
  assert.deepEqual(await setEngineProcessVariables(request, Infinity), committed);
  await set(host, at("Pack"), [text("remark", "second")]);
  const { revision } = await state(host);
  assert.deepEqual(await setEngineProcessVariables(request, Infinity), committed);
  assert.deepEqual(await setEngineProcessVariables({ ...request, local: false }, Infinity), committed, "the same content, said in full");
  assert.deepEqual([(await state(host)).revision, await root(host, "remark")], [revision, text("remark", "second")]);
});

test("every kind of value arrives as it was sent", async () => {
  const host = await started();
  const values: readonly EngineBinding[] = [
    { name: "date", value: { kind: "date", epochMs: "1798416000123" } },
    { name: "decimal", value: { kind: "decimal", coefficient: "-1234567", scale: 6 } },
    { name: "double", value: { kind: "double", bits: "4607182418800017408" } },
    { name: "largest", value: { kind: "integer", value: Number.MAX_SAFE_INTEGER } },
    { name: "list", value: { kind: "list", value: [{ kind: "null" }, { kind: "map", value: [text("a", "b")] }] } },
    { name: "notANumber", value: { kind: "double", bits: "9221120237041090560" } },
  ];
  assert.equal(await verdict(set(host, at("Pack"), values)), "committed null");
  const names = new Set(values.map(({ name }) => name));
  assert.deepEqual((await state(host)).variables.filter(({ name }) => names.has(name)), values);
  assert.equal(await verdict(remove(host, at("Pack"), [...names])), "committed null");
  assert.deepEqual((await state(host)).variables.filter(({ name }) => names.has(name)), []);
});

test("a step of a called instance is an address too, and a new name stays in that instance", async () => {
  const flows = (inside: string) => `<bpmn:startEvent id="Start"/>${inside}<bpmn:endEvent id="End"/>
    <bpmn:sequenceFlow id="f1" sourceRef="Start" targetRef="Step"/><bpmn:sequenceFlow id="f2" sourceRef="Step" targetRef="End"/>`;
  const bytes = definitions(`<bpmn:process id="Caller" isExecutable="true">${flows('<bpmn:callActivity id="Step" calledElement="Callee"/>')}</bpmn:process>
    <bpmn:process id="Callee" isExecutable="true">${flows('<bpmn:userTask id="Step"/>').replace(/(id|sourceRef|targetRef)="/gu, '$1="Called')}</bpmn:process>`);
  const host = testHost();
  const start = await startBpmnDefinitionVersion(await deployed({
    host, bytes, sourceId: "order", expectedSha256: await sha256(bytes), profile: await cibProfile(),
    expectedProcessId: "Caller", version: 1, processInstanceId: instance, initialVariables: [integer("amount", 10)], limits,
  }));
  assert.equal(start.status, EngineDefinitionStartStatus.Started, JSON.stringify(start));
  const waits = (await state(host)).openWaits as unknown as readonly Readonly<{ id: { processInstanceId: string; elementId: string; activation: number } }>[];
  const occurrence = waits.find(({ id }) => id.elementId === "CalledStep")?.id;
  assert.ok(occurrence !== undefined && occurrence.processInstanceId !== instance, JSON.stringify(waits));
  assert.equal(await verdict(set(host, { occurrence }, [integer("amount", 20)])), "committed null");
  assert.deepEqual(await root(host, "amount"), integer("amount", 10));
  assert.match(JSON.stringify((await state(host)).scopes), /"name":"amount","value":\{"kind":"integer","value":20\}/u);
  assert.equal(await verdict(set(host, { processInstanceId: occurrence.processInstanceId }, [integer("amount", 30)])), "committed null");
  assert.deepEqual(await root(host, "amount"), integer("amount", 10));
  assert.match(JSON.stringify((await state(host)).scopes), /"name":"amount","value":\{"kind":"integer","value":30\}/u);
});

test("a refused command writes nothing, and says why by a code", async () => {
  const host = await started();
  const before = await state(host);
  const good = integer("amount", 77);
  const refused: readonly (readonly [string, RegExp, ReturnType<typeof set>])[] = [
    ["a step that is not open", /^rejected unknown-occurrence$/u, set(host, at("Announce"), [good])],
    ["a later visit of an open step", /^rejected unknown-occurrence$/u, remove(host, at("Check", 2), ["amount"])],
    ["a text beyond the bound", /^rejected value-outside-domain$/u, set(host, at("Pack"), [good, text("remark", "x".repeat(8_193))])],
    ["negative zero", /^rejected malformed-stimulus: stimulus: codec\.valueOutsideDomain: /u, set(host, at("Pack"), [good, { name: "zero", value: { kind: "double", bits: "9223372036854775808" } }])],
    ["an integer beyond the range", /^rejected malformed-stimulus: stimulus: codec\.valueOutsideDomain: /u, set(host, at("Pack"), [integer("amount", 2 ** 53)])],
    ["a name given twice", /^rejected malformed-stimulus: stimulus: codec\.bindingOrder: /u, set(host, at("Pack"), [good, good])],
    ["an instance this one did not call", /^rejected unknown-process-instance$/u, set(host, { processInstanceId: "another" }, [good])],
    ["a local write at a scope", /^unsupported variable-local$/u, set(host, at("Payment"), [good], true)],
    ["a local removal at a step without a scope", /^unsupported variable-local-without-scope$/u, remove(host, at("Pack"), ["amount"], true)],
  ];
  for (const [what, expected, result] of refused) assert.match(await verdict(result), expected, what);
  assert.deepEqual(await state(host), before);
});

test("a profile that lets only declared names be written refuses another", async () => {
  const plain = definitions(`<bpmn:process id="Order" isExecutable="true"><bpmn:startEvent id="Start"/><bpmn:userTask id="Pack"/><bpmn:endEvent id="End"/>
    <bpmn:sequenceFlow id="f1" sourceRef="Start" targetRef="Pack"/><bpmn:sequenceFlow id="f2" sourceRef="Pack" targetRef="End"/></bpmn:process>`);
  const host = testHost();
  const start = await startBpmnDefinitionVersion(await deployed({
    host, bytes: plain, sourceId: "order", expectedSha256: await sha256(plain), profile: standardProfile,
    expectedProcessId: "Order", version: 1, processInstanceId: instance, initialVariables: [integer("amount", 10)], limits,
  }));
  assert.equal(start.status, EngineDefinitionStartStatus.Started);
  assert.equal(await verdict(set(host, at("Pack"), [integer("amount", 11)])), "committed null");
  assert.match(await verdict(set(host, at("Pack"), [integer("other", 1)])), / undeclared-write$/u);
});

test("an ended, an unknown and a crowded instance answer apart, and a lost answer is thrown", async () => {
  const host = await started();
  const elsewhere = { ...address(host, at("Pack"), "write"), hostingProcessInstanceId: "someone-else", values: [] };
  assert.deepEqual(await setEngineProcessVariables(elsewhere, Infinity), { kind: "processUnknown", commandId: "write", processInstanceId: "someone-else" });
  const refusing = (error: Error) => ({ ...host, processes: { ...host.processes, command: () => Promise.reject(error) } });
  assert.equal(await verdict(set(refusing(new NotTakenError("host.capacity.updatesInFlight")), at("Pack"), [])), "notTaken");
  await assert.rejects(set(refusing(new Error("connection lost")), at("Pack"), []), /connection lost/u);
  await host.processes.command(workflowId, { kind: "cancelInstance", commandId: "end", processInstanceId: instance, externallyTerminated: true });
  assert.deepEqual(await removeEngineProcessVariables({ ...address(host, at("Pack"), "late"), names: ["amount"] }, Infinity),
    { kind: "processClosed", commandId: "late", receipt: { processInstanceId: instance, status: "cancelled" } });
});
