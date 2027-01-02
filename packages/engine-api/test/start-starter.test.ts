/**
 * Who asks for a start, and the variable that the model names for it with `camunda:initiator` (CIB-EXT-0062): the engine binds the name that
 * its caller hands over, and a process begins nothing twice because of it.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  compileBpmnDefinition,
  EngineDefinitionMessageStartStatus,
  EngineDefinitionStartStatus,
  EngineStartReadinessStatus,
  engineDefinitionMessageStartWorkflowId,
  engineStarterValueCode,
  prepareBpmnDefinitionMessageStart,
  prepareBpmnDefinitionVersionStart,
  readyBpmnDefinitionMessageStart,
  readyBpmnDefinitionVersionStart,
  startBpmnDefinitionVersion,
  startPreparedBpmnDefinitionVersion,
  readDefinitionNotices,
  type EngineBinding,
  type EngineDefinitionNotice,
  type EngineDefinitionStartRequest,
  type EngineHost,
} from "@bpmn-lean/engine-api";

import { cibProfile, deployed, limits, sha256, testHost, testPopulation, type TestHost } from "./support.ts";

const instance = "asked-for";
const workflowId = engineDefinitionMessageStartWorkflowId(testPopulation, instance);
const text = (name: string, value: string): EngineBinding => ({ name, value: { kind: "string", value } });
const anna = text("starter", "anna");

const definitions = (starter: string, beside = "", message = ""): Uint8Array => new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn"
  xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance" id="Definitions" targetNamespace="urn:starter"><bpmn:message id="Order" name="Order"/><bpmn:process id="Request" isExecutable="true">
  <bpmn:startEvent id="Start"${starter}>${message}</bpmn:startEvent><bpmn:userTask id="Check"/><bpmn:endEvent id="End"/>
  <bpmn:sequenceFlow id="f1" sourceRef="Start" targetRef="Check"/><bpmn:sequenceFlow id="f2" sourceRef="Check" targetRef="End"/>${beside}
</bpmn:process></bpmn:definitions>`);
const named = ' camunda:initiator="starter"';

const messageStart = { startEventId: "Start", channel: { kind: "directMessage" as const, messageId: "Order" } };
const expectedStarts = [{ startEventId: "Start", trigger: { kind: "message" as const, channel: messageStart.channel, messageName: "Order" }, schedule: null }];

/** An Event Sub-Process `Notice` with one User Task, which begins on a condition that is true from the start. */
const notice = (filters: string, isInterrupting: boolean): string => `<bpmn:subProcess id="Notice" triggeredByEvent="true">
  <bpmn:startEvent id="NoticeStart" isInterrupting="${String(isInterrupting)}"><bpmn:conditionalEventDefinition${filters}>
    <bpmn:condition xsi:type="bpmn:tFormalExpression">\${amount == 'large'}</bpmn:condition></bpmn:conditionalEventDefinition></bpmn:startEvent>
  <bpmn:userTask id="Tell"/><bpmn:endEvent id="NoticeEnd"/>
  <bpmn:sequenceFlow id="n1" sourceRef="NoticeStart" targetRef="Tell"/><bpmn:sequenceFlow id="n2" sourceRef="Tell" targetRef="NoticeEnd"/></bpmn:subProcess>`;

async function start(host: EngineHost, bytes: Uint8Array, change: Partial<EngineDefinitionStartRequest> = {}): Promise<EngineDefinitionStartRequest> {
  return await deployed({
    host, bytes, sourceId: "request", expectedSha256: await sha256(bytes), profile: await cibProfile(), expectedProcessId: "Request", version: 1,
    processInstanceId: instance, initialVariables: [], limits, ...change,
  });
}

/** What the author of the model is told, by its compilation as by its reading alone. */
async function noticesOf(bytes: Uint8Array): Promise<readonly EngineDefinitionNotice[]> {
  const request = { bytes, sourceId: "request", profile: await cibProfile(), limits };
  const [read, compiled] = [await readDefinitionNotices(request), await compileBpmnDefinition(request)];
  assert.ok("notices" in read && "notices" in compiled, JSON.stringify([read, compiled]));
  assert.deepEqual(compiled.notices, read.notices);
  return read.notices;
}

/** The instance's variables, and the steps that wait in it. */
async function begun(host: TestHost) {
  const { variables, openWaits } = await host.processes.observation(workflowId) as unknown as
    Readonly<{ variables: readonly EngineBinding[]; openWaits: readonly Readonly<{ id: Readonly<{ elementId: string }> }>[] }>;
  return { variables, waits: openWaits.map(({ id }) => id.elementId).sort() };
}

const started = async (bytes: Uint8Array, change: Partial<EngineDefinitionStartRequest>) => {
  const host = testHost();
  const answer = await startBpmnDefinitionVersion(await start(host, bytes, change));
  assert.equal(answer.status, EngineDefinitionStartStatus.Started, JSON.stringify(answer));
  return await begun(host);
};

test("the variable that the model names holds who asked for the start, among the values of the start, and is empty without a name", async () => {
  const given = [text("amount", "small"), text("unit", "EUR")];
  assert.deepEqual((await started(definitions(named), { initialVariables: given, starter: "anna" })).variables, [given[0], anna, given[1]]);
  for (const change of [{}, { starter: null }]) {
    assert.deepEqual((await started(definitions(named), change)).variables, [{ name: "starter", value: { kind: "null" } }]);
  }
});

test("a value of the caller's own is refused beside who asked, before anything starts, and stands alone as before", async () => {
  const host = testHost();
  const forged = await start(host, definitions(named), { initialVariables: [text("starter", "carl")], starter: "anna" });
  const answer = await startBpmnDefinitionVersion(forged);
  assert.ok(answer.status === EngineDefinitionStartStatus.Rejected);
  assert.deepEqual(answer.failure, { code: engineStarterValueCode, evidence: "This process records who started it in `starter`. Leave this value out." });
  assert.equal(await host.processes.describe(workflowId), null);
  assert.deepEqual((await started(definitions(named), { initialVariables: [text("starter", "carl")] })).variables, [text("starter", "carl")]);
});

test("a model that names no variable takes the same start with a name and without, and one that does takes the name into its intent", async () => {
  const intent = async (bytes: Uint8Array, starter?: string) => {
    const prepared = await prepareBpmnDefinitionVersionStart(await start(testHost(), bytes, starter === undefined ? {} : { starter }));
    assert.ok(prepared.status === EngineDefinitionStartStatus.Admitted);
    return prepared.intent.intentSha256;
  };
  assert.equal(await intent(definitions(""), "anna"), await intent(definitions("")));
  const intents = [await intent(definitions(named)), await intent(definitions(named), "anna"), await intent(definitions(named), "carl")];
  assert.equal(new Set(intents).size, 3);
  assert.deepEqual((await started(definitions(""), { starter: "anna" })).variables, []);
});

test("a stored start is made ready with the name it was prepared with, and with no other", async () => {
  const host = testHost();
  const request = await start(host, definitions(named), { starter: "anna" });
  const prepared = await prepareBpmnDefinitionVersionStart(request);
  assert.ok(prepared.status === EngineDefinitionStartStatus.Admitted);
  const { intent: expectedIntent, deployment } = prepared;
  for (const starter of ["carl", null]) {
    assert.equal((await readyBpmnDefinitionVersionStart({ ...request, starter, expectedIntent, deployment })).status, EngineStartReadinessStatus.IntegrityFailure);
  }
  assert.equal((await startPreparedBpmnDefinitionVersion({ ...request, expectedIntent, deployment })).status, EngineDefinitionStartStatus.Started);
  assert.deepEqual((await begun(host)).variables, [anna]);
});

// Who asked may stand beside a stored start whose intent was made without the name. It was accepted, so it is sent as it was made.
test("a stored start whose intent lacks the name of its starter is sent without it, also with a value of the caller's own", async () => {
  for (const initialVariables of [[], [text("starter", "carl")]]) {
    const host = testHost();
    const request = await start(host, definitions(named), { initialVariables });
    const prepared = await prepareBpmnDefinitionVersionStart(request);
    assert.ok(prepared.status === EngineDefinitionStartStatus.Admitted);
    const ready = await readyBpmnDefinitionVersionStart({ ...request, starter: "anna", expectedIntent: prepared.intent, deployment: null });
    assert.ok(ready.status === EngineStartReadinessStatus.Ready, JSON.stringify(ready));
    assert.equal((await ready.send()).status, EngineDefinitionStartStatus.Started);
    assert.deepEqual((await begun(host)).variables, initialVariables.length === 0 ? [{ name: "starter", value: { kind: "null" } }] : initialVariables);
  }
  // An intent that fits neither is no start that was accepted here, whatever value the caller gave.
  const neither = { ...await start(testHost(), definitions(named), { initialVariables: [text("starter", "carl")] }), starter: "anna", deployment: null,
    expectedIntent: { protocol: "bpmn-direct-start-v1", intentSha256: "0".repeat(64) } };
  const unready = await readyBpmnDefinitionVersionStart(neither);
  assert.ok(unready.status === EngineStartReadinessStatus.IntegrityFailure, JSON.stringify(unready));
  assert.equal(unready.failure.code, "directStartConstructorDrift");
  const host = testHost();
  const request = await messageRequest(host);
  const prepared = await prepareBpmnDefinitionMessageStart({ ...request, expectedStarts });
  assert.ok(prepared.status === EngineDefinitionMessageStartStatus.Admitted);
  const ready = await readyBpmnDefinitionMessageStart({ ...request, starter: "anna", expectedIntent: prepared.intent });
  assert.ok(ready.status === EngineStartReadinessStatus.Ready, JSON.stringify(ready));
  assert.equal((await ready.send()).status, EngineDefinitionMessageStartStatus.Started);
  assert.deepEqual((await begun(host)).variables, [{ name: "starter", value: { kind: "null" } }]);
});

// The instance holds the same value either way, so only the intent can tell who put it there.
test("a name that the caller gives as its own value is another start than the same name as who asked", async () => {
  for (const [first, second] of [[{ starter: "anna" }, { initialVariables: [anna] }], [{ initialVariables: [anna] }, { starter: "anna" }]]) {
    const host = testHost();
    const request = await start(host, definitions(named));
    assert.equal((await startBpmnDefinitionVersion({ ...request, ...first })).status, EngineDefinitionStartStatus.Started);
    assert.deepEqual((await begun(host)).variables, [anna]);
    const other = await startBpmnDefinitionVersion({ ...request, ...second });
    assert.ok(other.status === EngineDefinitionStartStatus.IntegrityFailure, JSON.stringify(other));
    assert.equal(other.failure.code, "startAddressTaken");
  }
});

// A caller that lost its record of a start gets it back by asking again, and could not tell whose it is otherwise.
test("a start found again tells that it is its asker's only where its intent holds their name", async () => {
  const told = async (model: Uint8Array, change: Partial<EngineDefinitionStartRequest>, later = change) => {
    const host = testHost();
    const request = await start(host, model, change);
    const prepared = await prepareBpmnDefinitionVersionStart(request);
    assert.ok(prepared.status === EngineDefinitionStartStatus.Admitted);
    const send = async (asked: Partial<EngineDefinitionStartRequest>) => {
      const answer = await startPreparedBpmnDefinitionVersion({ ...request, ...asked, expectedIntent: prepared.intent, deployment: prepared.deployment });
      assert.ok(answer.status === EngineDefinitionStartStatus.Started, JSON.stringify(answer));
      return [answer.found, answer.provesStarter];
    };
    return [await send(change), await send(later)];
  };
  const first = [undefined, undefined];
  assert.deepEqual(await told(definitions(named), { starter: "anna" }), [first, [true, true]]);
  assert.deepEqual(await told(definitions(named), {}, { starter: "anna" }), [first, [true, undefined]], "one from before the name went along");
  assert.deepEqual(await told(definitions(""), { starter: "anna" }), [first, [true, undefined]]);
  assert.deepEqual(await told(definitions(named, notice("", false)), { starter: "anna" }), [first, [true, undefined]], "where the engine gives no name");
  for (const isNamed of [true, false]) {
    const host = testHost();
    const request = { ...await messageRequest(host), starter: isNamed ? "anna" : null };
    const prepared = await prepareBpmnDefinitionMessageStart({ ...request, expectedStarts });
    assert.ok(prepared.status === EngineDefinitionMessageStartStatus.Admitted);
    const answers = [];
    for (const _ of [1, 2]) {
      const ready = await readyBpmnDefinitionMessageStart({ ...request, starter: "anna", expectedIntent: prepared.intent });
      assert.ok(ready.status === EngineStartReadinessStatus.Ready);
      answers.push(await ready.send());
    }
    const { Started: status } = EngineDefinitionMessageStartStatus;
    assert.deepEqual(answers, [{ status }, { status, found: true, ...(isNamed ? { provesStarter: true } : {}) }]);
  }
});

// The engine sets the variable empty before the start values, so the name is a change of it, which can begin such a start once more.
for (const [filters, isInterrupting, keeps] of [
  ["", false, false],
  [' camunda:variableName="starter"', false, false],
  [' camunda:variableEvents="create, update"', false, false],
  [' camunda:variableName="starter" camunda:variableEvents="update"', false, false],
  [' camunda:variableName="amount"', false, true],
  [' camunda:variableEvents="create"', false, true],
  [' camunda:variableEvents="delete"', false, true],
  ["", true, true],
] as const) {
  test(`beside ${isInterrupting ? "an interrupting" : "a"} start on a condition${filters} the name ${keeps ? "stands" : "stays empty"}, and nothing begins more often than without one`, async () => {
    const model = definitions(named, notice(filters, isInterrupting));
    const initialVariables = [text("amount", "large")];
    const without = await started(model, { initialVariables });
    const withName = await started(model, { initialVariables, starter: "anna" });
    assert.ok(without.waits.includes("Tell"));
    assert.deepEqual(await noticesOf(model), keeps ? [] : [{ code: "engine.starterNotGiven", element: "Start", detail: "starter" }], "its author is told where the name stays empty");
    // Given by the caller itself, as CIB's callers can, the same value does begin it once more.
    const byItself = await started(model, { initialVariables: [...initialVariables, anna] });
    assert.equal(byItself.waits.length > without.waits.length, !keeps, JSON.stringify(byItself.waits));
    assert.deepEqual(withName, { waits: without.waits, variables: keeps ? [initialVariables[0], anna] : without.variables });
    // Where the engine leaves the variable alone it is the caller's, as in CIB, whose start variable wins over the user.
    const own = { initialVariables: [...initialVariables, text("starter", "carl")] };
    const beside = await startBpmnDefinitionVersion(await start(testHost(), model, { ...own, starter: "anna" }));
    assert.equal(beside.status, keeps ? EngineDefinitionStartStatus.Rejected : EngineDefinitionStartStatus.Started);
    if (!keeps) assert.deepEqual(await started(model, { ...own, starter: "anna" }), await started(model, own));
  });
}

test("where the start waits for its job the changes of the start begin nothing, so the name stands, whatever the process's other starts do", async () => {
  const begin = async (model: Uint8Array, change: Partial<EngineDefinitionStartRequest>) => {
    const host = testHost();
    const answer = await startBpmnDefinitionVersion(await start(host, model, { initialVariables: [text("amount", "large")], ...change }));
    assert.equal(answer.status, EngineDefinitionStartStatus.Started, JSON.stringify(answer));
    const before = await begun(host);
    if (!before.waits.includes("Start")) return before;
    await host.processes.arrive(workflowId, { kind: "timerFire", commandId: "job", logicalTimeMs: 1_000, occurrence: { processInstanceId: instance, elementId: "Start", activation: 1, role: "job" } });
    return await begun(host);
  };
  const waiting = `${named} camunda:asyncBefore="true"`;
  const model = definitions(waiting, notice("", false));
  const without = await begin(model, {});
  assert.ok(without.waits.includes("Tell") && without.waits.includes("Check"), JSON.stringify(without.waits));
  assert.deepEqual(await begin(model, { starter: "anna" }), { waits: without.waits, variables: [text("amount", "large"), anna] });
  const atOnce = `<bpmn:startEvent id="Ordered"><bpmn:messageEventDefinition messageRef="Order"/></bpmn:startEvent><bpmn:sequenceFlow id="f4" sourceRef="Ordered" targetRef="Check"/>`;
  const both = definitions(waiting, `${atOnce}${notice("", false)}`);
  assert.deepEqual((await begin(both, { starter: "anna" })).variables, [text("amount", "large"), anna]);
  // The same version, begun by the Message: its start has no job, so the change would count.
  const ordered = { startEventId: "Ordered", channel: messageStart.channel };
  const request = { ...await start(testHost(), both), expectedByteLength: both.byteLength, messageStart: ordered, commandId: "send", workflowId,
    expectedStarts: [{ startEventId: "Start", trigger: { kind: "none" as const }, schedule: null }, { ...expectedStarts[0]!, startEventId: "Ordered" }] };
  assert.deepEqual([await noticesOf(model), await noticesOf(both)], [[], [{ code: "engine.starterNotGiven", element: "Ordered", detail: "starter" }]]);
  const unnamed = await prepareBpmnDefinitionMessageStart(request);
  assert.equal(unnamed.status, EngineDefinitionMessageStartStatus.Admitted, JSON.stringify(unnamed));
  assert.deepEqual(await prepareBpmnDefinitionMessageStart({ ...request, starter: "anna" }), unnamed);
});

test("such a start inside a Sub-Process sees nothing of the start, so the name stands", async () => {
  const inside = `<bpmn:subProcess id="Inner"><bpmn:startEvent id="InnerStart"/><bpmn:endEvent id="InnerEnd"/>
    <bpmn:sequenceFlow id="i1" sourceRef="InnerStart" targetRef="InnerEnd"/>${notice("", false)}</bpmn:subProcess>
    <bpmn:sequenceFlow id="f3" sourceRef="Check" targetRef="Inner"/>`;
  assert.deepEqual((await started(definitions(named, inside), { initialVariables: [text("amount", "large")], starter: "anna" })).variables, [text("amount", "large"), anna]);
});

const messageRequest = async (host: EngineHost) => {
  const bytes = definitions(named, "", '<bpmn:messageEventDefinition messageRef="Order"/>');
  return { ...await start(host, bytes), expectedByteLength: bytes.byteLength, messageStart, commandId: "send", workflowId };
};

// A start that the version before admitted is confirmed or sent by this one under the intent that stands in its row, so the two hashes are written down.
test("without a name a start has the intent that it had before the engine took one", async () => {
  const direct = await prepareBpmnDefinitionVersionStart(await start(testHost(), definitions(named), { initialVariables: [text("amount", "small")] }));
  assert.ok(direct.status === EngineDefinitionStartStatus.Admitted);
  const byMessage = await prepareBpmnDefinitionMessageStart({ ...await messageRequest(testHost()), expectedStarts });
  assert.ok(byMessage.status === EngineDefinitionMessageStartStatus.Admitted);
  assert.deepEqual([direct.intent.intentSha256, byMessage.intent.intentSha256], ["0a898e976ff24fcf1c03ed99e64cd22ac1e1f2d979533c63611f1482ffc485ec", "d2979913f0eba7c25d4f60a57958332d215674853bd89450910e696bda43cf28"]);
});

test("a Message start carries the name as a start by hand does", async () => {
  const host = testHost();
  const request = await messageRequest(host);
  const intents = [];
  for (const starter of [undefined, "anna"]) {
    const prepared = await prepareBpmnDefinitionMessageStart({ ...request, expectedStarts, ...(starter === undefined ? {} : { starter }) });
    assert.ok(prepared.status === EngineDefinitionMessageStartStatus.Admitted, JSON.stringify(prepared));
    intents.push(prepared.intent);
  }
  const ready = await readyBpmnDefinitionMessageStart({ ...request, starter: "anna", expectedIntent: intents[1]! });
  assert.ok(ready.status === EngineStartReadinessStatus.Ready, JSON.stringify(ready));
  assert.equal((await ready.send()).status, EngineDefinitionMessageStartStatus.Started);
  assert.notDeepEqual(intents[0], intents[1]);
  assert.deepEqual((await begun(host)).variables, [anna]);
});
