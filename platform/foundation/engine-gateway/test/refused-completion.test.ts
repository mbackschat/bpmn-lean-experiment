/** Why the engine refuses the completion of a task, each public reason met by a model and not by a code written here. */
import assert from "node:assert/strict";
import { readFileSync, readdirSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";

import { engineComputedValueCodes, engineEndsWithOutputsCode, engineEntriesExpectedCode, engineKeyUnreadableCodes, engineTaskNotOpenCode, engineTooManyStepsCodes, engineValueTooLargeCodes } from "@bpmn-lean/engine-api";
import { CompletionRefusalReason } from "@bpmn-lean/platform-contracts";
import { BpmnEngineGateway, BpmnProcessWorkGateway, DefinitionStartStatus, type ProcessWorkCompletionValue, type RefusedCompletion } from "@bpmn-lean/platform-engine-gateway";

import { limits, register, sha256, testHost } from "./support.ts";

const profile = "cibseven-2.2.0";
/** The relations that the shipped deployment runs this profile under. */
const deployment = /engine-deployment '(.*)'/u.exec(readFileSync(new URL("../../../../compose.yaml", import.meta.url), "utf8"))?.[1] ?? "";
const relations = (JSON.parse(deployment) as { profiles: Record<string, readonly string[]> }).profiles[profile] ?? null;

const flow = (from: string, to: string, condition = "") =>
  `<bpmn:sequenceFlow id="${from}_${to}" sourceRef="${from}" targetRef="${to}">${condition}</bpmn:sequenceFlow>`;
const task = (id = "Task", extension = "") => `<bpmn:userTask id="${id}">${extension}</bpmn:userTask>`;
const text = (value: string): ProcessWorkCompletionValue => ({ kind: "string", value });

/** An instance of the process with `body`, which begins at the event `Start` beside the `declared` root elements, and how one completes its tasks. */
async function started(body: string, declared = "") {
  const bytes = new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn"
  xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance" id="Definitions" targetNamespace="urn:refused">${declared}
  <bpmn:process id="Refused" isExecutable="true"><bpmn:startEvent id="Start"/>${body}</bpmn:process></bpmn:definitions>`);
  const host = testHost();
  const gateway = new BpmnEngineGateway({ ...limits, host, profileRelations: () => relations });
  const request = {
    bytes, resources: [], sourceId: "refused", expectedSha256: await sha256(bytes), semanticProfile: profile,
    expectedProcessId: "Refused", version: 1, processInstanceId: "I", initialVariables: [],
  };
  await register(gateway, request);
  assert.equal((await gateway.startDefinitionVersion(request)).status, DefinitionStartStatus.Started);
  const refused: RefusedCompletion[] = [];
  const work = new BpmnProcessWorkGateway(host, (refusal) => { refused.push(refusal); });
  const complete = async (commandId: string, values: Readonly<Record<string, ProcessWorkCompletionValue>>, elementId = "Task", activation = 1) => {
    const result = await work.completeWork({
      locator: work.canonicalLocator("I"), hostingProcessInstanceId: "I",
      stimulus: {
        kind: "completeUserTaskInstance", commandId, taskId: { processInstanceId: "I", elementId, activation },
        submittedValues: Object.entries(values).map(([name, value]) => ({ name, value })),
      },
    }, Infinity);
    assert.ok(result.kind === "semantic");
    return result.outcome === "committed" ? "committed" : result.reason;
  };
  return { complete, refused };
}

const straight = task() + '<bpmn:endEvent id="End"/>' + flow("Start", "Task") + flow("Task", "End");

test("a text too long to store and a task that is not open", async () => {
  const { complete } = await started(straight);
  assert.equal(await complete("long", { note: text("a".repeat(8_193)) }), CompletionRefusalReason.ValueTooLarge);
  assert.equal(await complete("gone", {}, "Task", 2), CompletionRefusalReason.TaskNotOpen);
  assert.equal(await complete("fits", { note: text("a".repeat(8_192)) }), "committed");
});

test("two texts that each fit and that the model joins to one too long, which shorter ones complete", async () => {
  const { complete } = await started(straight.replace(task(), task("Task",
    '<bpmn:extensionElements><camunda:inputOutput><camunda:outputParameter name="both">${a}${b}</camunda:outputParameter></camunda:inputOutput></bpmn:extensionElements>')));
  assert.equal(await complete("long", { a: text("a".repeat(4_097)), b: text("b".repeat(4_097)) }), CompletionRefusalReason.ResultNotStorable);
  assert.equal(await complete("short", { a: text("a".repeat(4_096)), b: text("b".repeat(4_096)) }), "committed");
});

test("a text that the next task takes as its assignee, longer than a name can be, while every other text may have more", async () => {
  const next = '<bpmn:userTask id="Next" camunda:assignee="${who}"/><bpmn:endEvent id="End"/>';
  const { complete } = await started(task() + next + flow("Start", "Task") + flow("Task", "Next") + flow("Next", "End"));
  assert.equal(await complete("long", { who: text("a".repeat(1_025)) }), CompletionRefusalReason.ResultNotStorable);
  assert.equal(await complete("fits", { note: text("a".repeat(1_025)), who: text("a".repeat(1_024)) }), "committed");
});

test("an entry that leads into a loop without an end, which another entry avoids", async () => {
  const again = '<bpmn:conditionExpression xsi:type="bpmn:tFormalExpression">${choice == \'again\'}</bpmn:conditionExpression>';
  const { complete } = await started(`${task()}<bpmn:exclusiveGateway id="Choice" default="Choice_End"/><bpmn:manualTask id="Step"/><bpmn:endEvent id="End"/>
    ${flow("Start", "Task")}${flow("Task", "Choice")}${flow("Choice", "Step", again)}${flow("Step", "Choice")}${flow("Choice", "End")}`);
  assert.equal(await complete("again", { choice: text("again") }), CompletionRefusalReason.TooManySteps);
  assert.equal(await complete("stop", { choice: text("stop") }), "committed");
});

test("an instance that would end at a step with output parameters, which another entry leads past and no repeat does", async () => {
  const outputs = '<bpmn:extensionElements><camunda:inputOutput><camunda:outputParameter name="out">done</camunda:outputParameter></camunda:inputOutput></bpmn:extensionElements>';
  const last = '<bpmn:conditionExpression xsi:type="bpmn:tFormalExpression">${choice == \'last\'}</bpmn:conditionExpression>';
  const { complete } = await started(`${task()}<bpmn:exclusiveGateway id="Choice" default="Choice_End"/><bpmn:subProcess id="Last">${outputs}<bpmn:startEvent id="In"/><bpmn:endEvent id="Out"/>${flow("In", "Out")}</bpmn:subProcess><bpmn:endEvent id="End"/>
    ${flow("Start", "Task")}${flow("Task", "Choice")}${flow("Choice", "Last", last)}${flow("Choice", "End")}`);
  assert.equal(await complete("last", { choice: text("last") }), CompletionRefusalReason.EndsWithOutputs);
  assert.equal(await complete("again", { choice: text("last") }), CompletionRefusalReason.EndsWithOutputs);
  assert.equal(await complete("past", { choice: text("other") }), "committed");

  const alone = await started(task("Task", outputs) + flow("Start", "Task"));
  assert.equal(await alone.complete("any", { choice: text("other") }), CompletionRefusalReason.EndsWithOutputs, "where the task itself is that step no entry helps");
  const ended = await started(task("Task", outputs) + '<bpmn:endEvent id="End"/>' + flow("Start", "Task") + flow("Task", "End"));
  assert.equal(await ended.complete("any", {}), "committed", "an End Event behind the step is enough");
});

test("a completion after which more Timers would wait than the engine keeps", async () => {
  const timers = Array.from({ length: 65 }, (_, index) => `<bpmn:intermediateCatchEvent id="Wait${String(index)}"><bpmn:timerEventDefinition>
    <bpmn:timeDuration xsi:type="bpmn:tFormalExpression">PT1H</bpmn:timeDuration></bpmn:timerEventDefinition></bpmn:intermediateCatchEvent>
    <bpmn:endEvent id="End${String(index)}"/>${flow("Fork", `Wait${String(index)}`)}${flow(`Wait${String(index)}`, `End${String(index)}`)}`);
  const { complete } = await started(`${task()}<bpmn:parallelGateway id="Fork"/>${flow("Start", "Task")}${flow("Task", "Fork")}${timers.join("")}`);
  assert.equal(await complete("wait", {}), CompletionRefusalReason.TooManyTimers);
});

test("entries that would make the instance hold more data than the engine takes", async () => {
  const names = Array.from({ length: 7 }, (_, index) => `Task${String(index)}`);
  const { complete } = await started(`${names.map((name) => task(name)).join("")}<bpmn:endEvent id="End"/>
    ${flow("Start", "Task0")}${names.map((name, index) => flow(name, names[index + 1] ?? "End")).join("")}`);
  // The host stores equal texts once, so each differs.
  const full = (variable: string): ProcessWorkCompletionValue =>
    ({ kind: "stringList", value: Array.from({ length: 15 }, (_, index) => `${variable} ${String(index)} `.padEnd(1_024, "a")) });
  const answers: unknown[] = [];
  for (const name of names) {
    answers.push(await complete(name, Object.fromEntries(["a", "b", "c"].map((letter) => [name + letter, full(name + letter)])), name));
    if (answers.at(-1) !== "committed") break;
  }
  assert.ok(answers.length > 1);
  assert.equal(answers.at(-1), CompletionRefusalReason.TooMuchData);
});

test("entries that a Signal would pass on with more data than the engine hands its receivers", async () => {
  const { complete } = await started(`${task("First")}${task()}<bpmn:intermediateThrowEvent id="Throw"><bpmn:signalEventDefinition signalRef="Told">
    <bpmn:extensionElements><camunda:in variables="all"/></bpmn:extensionElements></bpmn:signalEventDefinition></bpmn:intermediateThrowEvent>
    <bpmn:endEvent id="End"/>${flow("Start", "First")}${flow("First", "Task")}${flow("Task", "Throw")}${flow("Throw", "End")}`, '<bpmn:signal id="Told" name="told"/>');
  const texts = (letters: string) => Object.fromEntries([...letters].map((letter) => [letter, text(letter.repeat(8_192))]));
  assert.equal(await complete("first", texts("abcd"), "First"), "committed");
  assert.equal(await complete("eight", texts("efgh")), CompletionRefusalReason.TooMuchData, "whether an instance waits for the Signal or not");
  assert.equal(await complete("seven", texts("efg")), "committed");
});

test("a refusal is told once with what an operator looks for, the engine's code included and no submitted value", async () => {
  const { complete, refused } = await started(straight);
  await complete("action-1", { note: text(`secret${"a".repeat(8_193)}`) });
  await complete("action-1", { note: text(`secret${"a".repeat(8_193)}`) });
  assert.deepEqual(refused, [{
    actionId: "action-1", hostingProcessInstanceId: "I", taskProcessInstanceId: "I", elementId: "Task", activation: 1,
    outcome: "rejected", code: "value-outside-domain", reason: "valueTooLarge",
  }]);
  await complete("action-2", {});
  assert.equal(refused.length, 1, "a committed completion is none");
});

test("a code that carries a text of its own is told without it, and a reporter that fails changes no answer", async () => {
  const told: RefusedCompletion[] = [];
  const host = { ...testHost(), processes: { command: async () => ({ outcome: "rejected", code: `malformed-stimulus: secret ${"x".repeat(500)}`, revision: null }) } } as never;
  const at = { locator: new BpmnProcessWorkGateway(testHost()).canonicalLocator("I"), hostingProcessInstanceId: "I",
    stimulus: { kind: "completeUserTaskInstance", commandId: "c", taskId: { processInstanceId: "I", elementId: "T", activation: 1 }, submittedValues: [] } } as const;
  const answer = await new BpmnProcessWorkGateway(host, (refusal) => { told.push(refusal); throw new Error("no sink"); }).completeWork(at, Infinity);
  assert.deepEqual(answer, { kind: "semantic", commandId: "c", outcome: "rejected", reason: null });
  assert.deepEqual(told.map(({ code, reason }) => [code, reason]), [["malformed-stimulus…", null]]);
});

test("entries that lead to a script that names more text than the engine hands to one", async () => {
  const { complete } = await started(`${task("First")}${task()}<bpmn:scriptTask id="Script" scriptFormat="javascript"><bpmn:script>1 // in this order</bpmn:script></bpmn:scriptTask>
    <bpmn:endEvent id="End"/>${flow("Start", "First")}${flow("First", "Task")}${flow("Task", "Script")}${flow("Script", "End")}`);
  const texts = (letters: string) => Object.fromEntries([...letters].map((letter) => [letter, text(letter.repeat(8_192))]));
  assert.equal(await complete("first", texts("abcd"), "First"), "committed");
  assert.equal(await complete("eight", texts("efgh")), CompletionRefusalReason.TooMuchForScript);
  assert.equal(await complete("seven", texts("efg")), "committed");
});

test("the kernel still answers each code of its own that a reason is read from", () => {
  const kernel = new URL("../../../../packages/kernel/src/", import.meta.url).pathname;
  const sources = readdirSync(kernel, { recursive: true, encoding: "utf8" }).filter((file) => file.endsWith(".ts")).map((file) => readFileSync(join(kernel, file), "utf8")).join("\n");
  const codes = [engineTaskNotOpenCode, engineEntriesExpectedCode, engineEndsWithOutputsCode, ...engineValueTooLargeCodes, ...engineTooManyStepsCodes, ...engineComputedValueCodes, ...engineKeyUnreadableCodes].filter((code) => !code.startsWith("host."));
  assert.ok(codes.length > 8);
  for (const code of codes) assert.ok(sources.includes(`"${code}"`), code);
});
