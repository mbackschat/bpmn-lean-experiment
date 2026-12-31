/** Where the reader keeps `camunda:failedJobRetryTimeCycle`, and what it tells of one that counts for nothing (CIB-EXT-0013, CIB-LIM-0219). */
import assert from "node:assert/strict";
import { test } from "node:test";

import { kernelProfileOptions, readKernelProgram } from "@bpmn-lean/bpmn-source";
import type { KernelRead } from "@bpmn-lean/bpmn-source";

type Json = Record<string, any>;

const model = (body: string): string => `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="D" targetNamespace="urn:t">
<bpmn:process id="P" isExecutable="true">${body}</bpmn:process></bpmn:definitions>`;

const read = (xml: string): Promise<KernelRead> => readKernelProgram({
  bytes: new TextEncoder().encode(xml), overlay: null, profile: "any-profile", limits: { maxBytes: 1 << 20, parserDeadlineMs: 2_000 },
}, kernelProfileOptions([]));

async function program(xml: string): Promise<Json> {
  const result = await read(xml);
  assert.equal(result.kind, "read", JSON.stringify(result));
  return (result as Extract<KernelRead, { kind: "read" }>).program as Json;
}

const element = (p: Json, id: string): Json => {
  const found = p.elements.find((entry: Json) => (Object.values(entry)[0] as Json).header.id === id);
  assert.ok(found, `element ${id}`);
  return found;
};

test("a retry cycle is an expression where CIB's isExpression holds, its trimmed text beginning with a marker", async () => {
  const cycles = async (text: string): Promise<unknown> =>
    element(await program(model(`<bpmn:task id="T" camunda:asyncBefore="true"><bpmn:extensionElements>
      <camunda:failedJobRetryTimeCycle>${text}</camunda:failedJobRetryTimeCycle></bpmn:extensionElements></bpmn:task>`)), "T")
      .activity.payload.envelope.retryCycles;
  assert.deepEqual(await cycles("\${cycle}"), [{ expression: { body: { variable: { name: "cycle" } } } }]);
  // CIB trims only to decide; the expression keeps the leading space, a composite as `createExpression` builds it.
  assert.deepEqual(Object.keys(((await cycles(" #{cycle}")) as Json[])[0] as object), ["expression"]);
  // CIB reads any other text as intervals (`ParseUtil.java:80-86`), so a marker inside it stays literal text.
  assert.deepEqual(await cycles("R3/\${period}"), [{ literal: { value: "R3/${period}" } }]);
});

test("a retry cycle at a Manual Task or at its loop is dropped with a notice, whatever it says, since CIB reads none there", async () => {
  const cycle = (text: string): string => `<camunda:failedJobRetryTimeCycle>${text}</camunda:failedJobRetryTimeCycle>`;
  const kept = (...cycles: string[]): string => cycles.length === 0 ? "" : `<bpmn:extensionElements>${cycles.map(cycle).join("")}</bpmn:extensionElements>`;
  const task = (kind: string, own: string, ofLoop: string | null = null): string => model(`<bpmn:${kind} id="T" camunda:asyncBefore="true" camunda:asyncAfter="true">${own}${ofLoop === null ? ""
    : `<bpmn:multiInstanceLoopCharacteristics camunda:asyncBefore="true">${ofLoop}<bpmn:loopCardinality>2</bpmn:loopCardinality></bpmn:multiInstanceLoopCharacteristics>`}</bpmn:${kind}>`);
  const accepted = async (xml: string) => {
    const result = await read(xml);
    assert.equal(result.kind, "read", JSON.stringify(result));
    const { program: { identity: _, ...rest }, notices } = result as Omit<Extract<KernelRead, { kind: "read" }>, "program"> & { readonly program: Readonly<Record<string, unknown>> };
    return { rest, notices };
  };
  const ignored = (detail: string) => [{ code: "reader.retryCycleIgnored", element: "T", detail }];
  const [plain, looping] = [await accepted(task("manualTask", "")), await accepted(task("manualTask", "", ""))];
  assert.deepEqual([plain.notices, looping.notices], [[], []]);
  // CIB's listener has no method for a Manual Task, so nothing there reads a second cycle, an expression or a text that is no cycle.
  for (const cycles of [["R1/PT1M"], ["${cycle}"], ["soon"], ["R1/PT1M", "R2/PT2M"], [" \n R1/PT1M "]]) {
    assert.deepEqual(await accepted(task("manualTask", kept(...cycles))), { ...plain, notices: ignored(cycles[0]!.trim()) });
  }
  assert.deepEqual(await accepted(task("manualTask", "", kept("PT1M,PT5M"))), { ...looping, notices: ignored("PT1M,PT5M") });
  // One notice for a task: its own cycle stands for its loop's too.
  assert.deepEqual(await accepted(task("manualTask", kept("R1/PT1M"), kept("R2/PT2M"))), { ...looping, notices: ignored("R1/PT1M") });
  // An empty element states no cycle, so nothing the author meant is lost.
  assert.deepEqual(await accepted(task("manualTask", kept(" "))), plain);
  assert.deepEqual(await accepted(task("manualTask", kept(" "), kept("R2/PT2M"))), { ...looping, notices: ignored("R2/PT2M") });
  const long = (await accepted(task("manualTask", kept("PT1M,".repeat(200))))).notices[0]?.detail;
  assert.ok(long !== undefined && long.length <= 80 && long.startsWith("PT1M,PT1M,"), "a long list is shortened");

  const other = await read(task("task", kept("R1/PT1M"), kept("R2/PT2M")));
  assert.ok(other.kind === "read" && other.notices.length === 0, "a task of another kind keeps its cycles");
  const { envelope } = element(other.program as Json, "T").activity.payload;
  assert.deepEqual([envelope.retryCycles, envelope.multiInstance.retryCycles], [[{ literal: { value: "R1/PT1M" } }], [{ literal: { value: "R2/PT2M" } }]]);
});

test("a retry cycle at an Activity or a loop that is not asynchronous is told, since neither CIB nor the kernel counts by it", async () => {
  const kept = (text: string): string => `<bpmn:extensionElements><camunda:failedJobRetryTimeCycle>${text}</camunda:failedJobRetryTimeCycle></bpmn:extensionElements>`;
  const step = (marks: string, own: string, loop = ""): string => model(`<bpmn:serviceTask id="T" ${marks} camunda:expression="\${true}">${own}${loop}</bpmn:serviceTask>`);
  const loop = (marks: string, own: string): string => `<bpmn:multiInstanceLoopCharacteristics ${marks}>${own}<bpmn:loopCardinality>2</bpmn:loopCardinality></bpmn:multiInstanceLoopCharacteristics>`;
  const noticesOf = async (xml: string) => {
    const result = await read(xml);
    assert.equal(result.kind, "read", JSON.stringify(result));
    return (result as Extract<KernelRead, { kind: "read" }>).notices;
  };
  const told = (detail: string) => [{ code: "reader.retryCycleNotAsynchronous", element: "T", detail }];
  const cycle = kept("R5/PT10M");
  assert.deepEqual(await noticesOf(step("", cycle)), told("R5/PT10M"));
  assert.deepEqual(await noticesOf(step(`camunda:asyncBefore="false"`, cycle)), told("R5/PT10M"));
  for (const marks of [`camunda:asyncBefore="true"`, `camunda:asyncAfter="true"`, `camunda:async="true"`]) assert.deepEqual(await noticesOf(step(marks, cycle)), []);
  assert.deepEqual(await noticesOf(step("", kept(" "))), []);
  // The task's marks are its body's, and the loop's own are each repetition's.
  assert.deepEqual(await noticesOf(step(`camunda:asyncBefore="true"`, cycle, loop("", kept("R2/PT1M")))), told("R2/PT1M"));
  assert.deepEqual(await noticesOf(step("", cycle, loop(`camunda:asyncBefore="true"`, kept("R2/PT1M")))), told("R5/PT10M"));
  assert.deepEqual(await noticesOf(step(`camunda:asyncBefore="true"`, cycle, loop(`camunda:asyncBefore="true"`, kept("R2/PT1M")))), []);
  // What fails there is a step inside, for which no mark at the element or its loop makes the cycle count.
  const inside = `<bpmn:startEvent id="In"/><bpmn:sequenceFlow id="Go" sourceRef="In" targetRef="Out"/><bpmn:endEvent id="Out"/>`;
  for (const [tag, attributes, body] of [["subProcess", "", inside], ["callActivity", `calledElement="Other"`, ""]] as const) {
    const around = (marks: string, looped = "") => model(`<bpmn:${tag} id="T" ${attributes} ${marks}>${cycle}${looped}${body}</bpmn:${tag}>`);
    assert.deepEqual(await noticesOf(around("")), [{ code: "reader.retryCycleNotInside", element: "T", detail: "R5/PT10M" }], tag);
    // Nobody can tell from here what the called Process runs.
    assert.deepEqual(await noticesOf(around(`camunda:asyncBefore="true"`)),
      tag === "callActivity" ? [{ code: "reader.retryCycleOwnJobOnly", element: "T", detail: "R5/PT10M" }] : [], tag);
    assert.deepEqual(await noticesOf(around(`camunda:asyncBefore="true"`, loop("", kept("R2/PT1M")))), [{ code: "reader.retryCycleNotInside", element: "T", detail: "R2/PT1M" }], tag);
  }
});

test("a retry cycle at an asynchronous Sub-Process is told where a step inside fails by itself, which CIB counts by that cycle", async () => {
  const kept = (text: string): string => `<bpmn:extensionElements><camunda:failedJobRetryTimeCycle>${text}</camunda:failedJobRetryTimeCycle></bpmn:extensionElements>`;
  const around = (inside: string, marks = `camunda:asyncBefore="true"`, cycle = kept("R5/PT10M")) => model(`<bpmn:subProcess id="T" ${marks}>${cycle}
    <bpmn:startEvent id="In"/><bpmn:sequenceFlow id="A" sourceRef="In" targetRef="W"/>${inside}<bpmn:sequenceFlow id="B" sourceRef="W" targetRef="Out"/><bpmn:endEvent id="Out"/></bpmn:subProcess>`);
  const noticesOf = async (xml: string) => {
    const result = await read(xml);
    assert.equal(result.kind, "read", JSON.stringify(result));
    return (result as Extract<KernelRead, { kind: "read" }>).notices;
  };
  const service = (marks: string, loop = ""): string => `<bpmn:serviceTask id="W" ${marks} camunda:expression="\${true}">${loop}</bpmn:serviceTask>`;
  const repeated = (marks: string): string => `<bpmn:multiInstanceLoopCharacteristics ${marks}><bpmn:loopCardinality>2</bpmn:loopCardinality></bpmn:multiInstanceLoopCharacteristics>`;
  const deeper = `<bpmn:subProcess id="W"><bpmn:startEvent id="In2"/><bpmn:sequenceFlow id="A2" sourceRef="In2" targetRef="W2"/><bpmn:scriptTask id="W2" scriptFormat="javascript"><bpmn:script>1</bpmn:script></bpmn:scriptTask><bpmn:sequenceFlow id="B2" sourceRef="W2" targetRef="Out2"/><bpmn:endEvent id="Out2"/></bpmn:subProcess>`;
  const sent = `<bpmn:intermediateThrowEvent id="W"><bpmn:messageEventDefinition camunda:expression="\${true}"/></bpmn:intermediateThrowEvent>`;
  const told = [{ code: "reader.retryCycleOwnJobOnly", element: "T", detail: "R5/PT10M" }];
  for (const inside of [service(""), service(`camunda:asyncAfter="true"`), service("", repeated("")), deeper, sent]) assert.deepEqual(await noticesOf(around(inside)), told, inside);
  assert.deepEqual(await noticesOf(around(service(""), `camunda:asyncAfter="true"`)), told);
  // Neither a job of the step's own nor one of a Sub-Process around it is counted by the outer cycle in CIB. A User Task or a plain one
  // fails nothing there, and an external task only waits for its worker, which states the retries.
  for (const inside of [service(`camunda:asyncBefore="true"`), service("", repeated(`camunda:asyncBefore="true"`)), `<bpmn:userTask id="W"/>`, `<bpmn:task id="W"/>`,
    ...["external", "EXTERNAL"].map((type) => `<bpmn:serviceTask id="W" camunda:type="${type}" camunda:topic="pay"/>`),
    ...[`<bpmn:subProcess id="W" camunda:asyncBefore="true">`, `<bpmn:subProcess id="W">${repeated(`camunda:asyncBefore="true"`)}`].map((tag) => deeper.replace(`<bpmn:subProcess id="W">`, tag))]) {
    assert.deepEqual(await noticesOf(around(inside)), [], inside);
  }
  assert.deepEqual(await noticesOf(around(service(""), `camunda:asyncBefore="true"`, kept(" "))), []);
});
