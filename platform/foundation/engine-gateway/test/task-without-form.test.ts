/** What the engine does with the empty completion of a task that has no form, and what its definition says of it before. */
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

import { CompletionRefusalReason } from "@bpmn-lean/platform-contracts";
import {
  BpmnDefinitionUserTaskGateway, BpmnEngineGateway, BpmnProcessWorkGateway, DefinitionCompilationStatus, DefinitionStartStatus, gatewayContext,
  type RefusedCompletion,
} from "@bpmn-lean/platform-engine-gateway";

import { limits, register, sha256, testHost } from "./support.ts";

/** The relations that the shipped deployment runs its profiles under. */
const shipped = (JSON.parse(/engine-deployment '(.*)'/u.exec(readFileSync(new URL("../../../../compose.yaml", import.meta.url), "utf8"))?.[1] ?? "") as
  { profiles: Record<string, readonly string[]> }).profiles;
const cib = "cibseven-2.2.0";
const standard = "bpmn-2.0.2";

const flow = (from: string, to: string) => `<bpmn:sequenceFlow id="${from}_${to}" sourceRef="${from}" targetRef="${to}"/>`;
const task = (id: string, inside = "") => `<bpmn:userTask id="${id}" camunda:candidateGroups="reviewers">${inside}</bpmn:userTask>`;
const process = (id: string, body: string) => `<bpmn:process id="${id}" isExecutable="true">${body}</bpmn:process>`;
const straight = (inside: string, before = "") => `${before}<bpmn:startEvent id="Start"/>${task("T", inside)}<bpmn:endEvent id="End"/>${flow("Start", "T")}${flow("T", "End")}`;
const output = `<bpmn:ioSpecification><bpmn:dataOutput id="Out"/><bpmn:inputSet/><bpmn:outputSet><bpmn:dataOutputRefs>Out</bpmn:dataOutputRefs></bpmn:outputSet></bpmn:ioSpecification>
  <bpmn:dataOutputAssociation><bpmn:sourceRef>Out</bpmn:sourceRef><bpmn:targetRef>Result</bpmn:targetRef></bpmn:dataOutputAssociation>`;
const result = '<bpmn:property id="Result"/>';

/** An instance of the process `P`, the empty completion of each task that opens in it, and what its definition says of them. */
async function started(profile: string, body: string, initialVariables: readonly { name: string; value: { kind: "string"; value: string } | { kind: "stringList"; value: readonly string[] } }[] = []) {
  const bytes = new TextEncoder().encode(`<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn"
    xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance" id="Definitions" targetNamespace="urn:without-form"><bpmn:error id="Error" errorCode="E"/>${body}</bpmn:definitions>`);
  const host = testHost();
  const options = { ...limits, host, profileRelations: (id: string) => shipped[id] ?? null };
  const gateway = new BpmnEngineGateway(options);
  const digest = await sha256(bytes);
  const compiled = await gateway.compileDefinition({ bytes, resources: [], sourceId: "p", semanticProfile: profile, expectedSha256: digest });
  assert.ok(compiled.status === DefinitionCompilationStatus.Accepted, JSON.stringify(compiled.diagnostics));
  const request = {
    bytes, resources: [], sourceId: "p", expectedSha256: digest, semanticProfile: profile, expectedProcessId: "P", version: 1, processInstanceId: "I", initialVariables,
  };
  await register(gateway, request);
  assert.equal((await gateway.startDefinitionVersion(request)).status, DefinitionStartStatus.Started);
  const described = await new BpmnDefinitionUserTaskGateway(gatewayContext(limits, host, options.profileRelations)).describeUserTasks({
    bytes, sourceOverlay: null, resources: [], definition: { processId: "P", version: 1, source: compiled.source, semanticProfile: profile, startCapabilities: compiled.startCapabilities },
  });
  assert.deepEqual(described, compiled.userTasks, "a stored version says of its tasks what its deployment said");
  const refused: RefusedCompletion[] = [];
  const work = new BpmnProcessWorkGateway(host, (refusal) => { refused.push(refusal); });
  const at = { locator: work.canonicalLocator("I"), hostingProcessInstanceId: "I" };
  let commands = 0;
  const open = async () => {
    const observed = await work.observeOpenWork(at);
    return observed.status === "open" ? observed.openUserTasks.map(({ id }) => id) : [];
  };
  const complete = async (taskId: Awaited<ReturnType<typeof open>>[number]) => {
    const answer = await work.completeWork({ ...at, stimulus: { kind: "completeUserTaskInstance", commandId: `c${String(commands += 1)}`, taskId, submittedValues: [] } }, Infinity);
    return answer.kind === "semantic" ? answer.reason ?? answer.outcome : answer.kind;
  };
  const values = async (taskId: Awaited<ReturnType<typeof open>>[number], ...inputVariableNames: string[]) => {
    const read = await work.readWorkDetail({ ...at, taskId, inputVariableNames });
    return read.status === "found" ? read.detail.inputVariables.map(({ name, value }) => [name, "value" in value ? value.value : value.kind]) : read.status;
  };
  return { tasks: compiled.userTasks, open, complete, refused, values };
}

for (const profile of [cib, standard]) {
  test(`${profile}: a task without entries is completed once`, async () => {
    const { tasks, open, complete } = await started(profile, process("P", straight("")));
    assert.deepEqual(tasks, [{ elementId: "T", claimHindrance: null, expectedEntries: null }]);
    const [only, ...others] = await open();
    assert.ok(only !== undefined && others.length === 0);
    assert.equal(await complete(only), "committed");
    assert.deepEqual(await open(), []);
    assert.equal(await complete(only), "processClosed");
  });

  test(`${profile}: a task of a called process is completed once`, async () => {
    const { open, complete } = await started(profile, process("P",
      `<bpmn:startEvent id="Start"/><bpmn:callActivity id="Call" calledElement="Called"/><bpmn:endEvent id="End"/>${flow("Start", "Call")}${flow("Call", "End")}`) +
      process("Called", straight("").replaceAll("Start", "Begin").replaceAll("End", "Finish")));
    const [only, ...others] = await open();
    assert.ok(only !== undefined && only.processInstanceId !== "I" && others.length === 0);
    assert.equal(await complete(only), "committed");
    assert.deepEqual(await open(), []);
  });

  test(`${profile}: a task with a Data Output is refused, stays open and is known beforehand`, async () => {
    const { tasks, open, complete, refused } = await started(profile, process("P", straight(output, result)));
    assert.deepEqual(tasks, [{
      elementId: "T", claimHindrance: null,
      expectedEntries: { names: ["Out"], standIns: profile === cib ? [{ from: "Out", to: "Result", isCovered: false }] : null },
    }]);
    const before = await open();
    assert.equal(await complete(before[0]!), CompletionRefusalReason.EntriesExpected);
    assert.deepEqual(await open(), before);
    assert.deepEqual(refused.map(({ code }) => code), ["output-unavailable"]);
  });

  test(`${profile}: whether a variable of the instance stands in for the Data Output is told alike`, async () => {
    const { tasks, open, complete } = await started(profile, process("P", straight(output, result)), [{ name: "Out", value: { kind: "string", value: "known" } }]);
    const [only] = await open();
    assert.equal(await complete(only!) === "committed", tasks[0]?.expectedEntries?.standIns !== null);
  });
}

for (const [kind, expected] of [["true", [1, 1]], ["false", [2, 1]]] as const) {
  test(`each instance of a repeated task is completed once, one after the other: ${kind}`, async () => {
    const { open, complete } = await started(cib, process("P", straight(
      `<bpmn:multiInstanceLoopCharacteristics isSequential="${kind}"><bpmn:loopCardinality xsi:type="bpmn:tFormalExpression">2</bpmn:loopCardinality></bpmn:multiInstanceLoopCharacteristics>`)));
    const counts: number[] = [];
    const activations = new Set<number>();
    for (let tasks = await open(); tasks.length > 0; tasks = await open()) {
      counts.push(tasks.length);
      assert.equal(await complete(tasks[0]!), "committed");
      assert.notEqual(await complete(tasks[0]!), "committed");
      activations.add(tasks[0]!.activation);
    }
    assert.deepEqual([counts, activations.size], [expected, 2]);
  });
}

/** A repeated task that names an item for a list of its results. */
const collecting = (isSequential: boolean) => `${result}<bpmn:dataObject id="Results" isCollection="true"/>${
  straight(`<bpmn:multiInstanceLoopCharacteristics isSequential="${String(isSequential)}"><bpmn:loopCardinality xsi:type="bpmn:tFormalExpression">2</bpmn:loopCardinality>
    <bpmn:loopDataOutputRef>Results</bpmn:loopDataOutputRef><bpmn:outputDataItem id="Item"/></bpmn:multiInstanceLoopCharacteristics>`)}`;

for (const profile of [cib, "cibseven-2.2.0-scope-chain"]) {
  test(`${profile}: the item of a repeated task's results is expected of nobody, since the engine does not read it`, async () => {
    for (const isSequential of [true, false]) {
      const { tasks, open, complete } = await started(profile, process("P", collecting(isSequential)));
      assert.deepEqual(tasks, [{ elementId: "T", claimHindrance: null, expectedEntries: null }]);
      assert.equal(await complete((await open())[0]!), "committed");
    }
  });
}

test(`${standard}: the item of a repeated task's results is expected beforehand, since the engine reads it`, async () => {
  const retained = readFileSync(new URL("../../../../scenarios/parallel-multi-instance/process.bpmn", import.meta.url), "utf8");
  const body = retained.slice(retained.indexOf("<bpmn:itemDefinition"), retained.indexOf("</bpmn:process>") + "</bpmn:process>".length)
    .replace("Process_ParallelMultiInstanceReview", "P").replaceAll(/ structureRef="xsd:string"\n/gu, "\n").replace(/<bpmn:completionCondition.*<\/bpmn:completionCondition>/u, "");
  const { tasks, open, complete } = await started(standard, body, [{ name: "DataObject_InputItems", value: { kind: "stringList", value: ["security", "privacy"] } }]);
  assert.deepEqual(tasks[0]?.expectedEntries, { names: ["DataOutput_CurrentResult"], standIns: null });
  assert.equal(await complete((await open())[0]!), CompletionRefusalReason.EntriesExpected);
});

test("a task in an Event Sub-Process is completed once", async () => {
  const { open, complete } = await started(cib, process("P", `<bpmn:startEvent id="Start"/><bpmn:endEvent id="Fail"><bpmn:errorEventDefinition errorRef="Error"/></bpmn:endEvent>${flow("Start", "Fail")}
    <bpmn:subProcess id="Handler" triggeredByEvent="true"><bpmn:startEvent id="Caught"><bpmn:errorEventDefinition errorRef="Error"/></bpmn:startEvent>${task("T")}<bpmn:endEvent id="Done"/>
    ${flow("Caught", "T")}${flow("T", "Done")}</bpmn:subProcess>`));
  const tasks = await open();
  assert.equal(tasks.length, 1);
  assert.equal(await complete(tasks[0]!), "committed");
  assert.deepEqual(await open(), []);
});

/** `P` with the task `T`, which copies `Out` to `Result`, and a task after it that shows what became of `Result`. */
const twoTasks = (inside: string) => `${result}<bpmn:startEvent id="Start"/>${task("T", `${inside}${output}`)}${task("U")}<bpmn:endEvent id="End"/>${flow("Start", "T")}${flow("T", "U")}${flow("U", "End")}`;
const held = [{ name: "Out", value: { kind: "string", value: "old value" } }, { name: "Result", value: { kind: "string", value: "entered by Anna" } }] as const;

test("the variable that stands in for a Data Output replaces what its target holds, and both are known beforehand", async () => {
  const { tasks, open, complete, values } = await started(cib, process("P", twoTasks("")), held);
  assert.deepEqual(tasks[0]?.expectedEntries?.standIns, [{ from: "Out", to: "Result", isCovered: false }]);
  const [first] = await open();
  assert.deepEqual(await values(first!, "Out", "Result"), [["Out", "old value"], ["Result", "entered by Anna"]]);
  assert.equal(await complete(first!), "committed");
  const [next] = await open();
  assert.deepEqual(await values(next!, "Result"), [["Result", "old value"]]);
});

test("an input of the task that has the entry's name stands in for it, and not the variable around the task that it hides", async () => {
  const input = '<bpmn:extensionElements><camunda:inputOutput><camunda:inputParameter name="Out">its own</camunda:inputParameter></camunda:inputOutput></bpmn:extensionElements>';
  const { tasks, open, complete, values } = await started(cib, process("P", twoTasks(input)), held);
  assert.deepEqual(tasks[0]?.expectedEntries, { names: ["Out"], standIns: [{ from: "Out", to: "Result", isCovered: false }] });
  const [first] = await open();
  assert.deepEqual(await values(first!, "Out"), [["Out", "its own"]]);
  assert.equal(await complete(first!), "committed");
  assert.deepEqual(await values((await open())[0]!, "Out", "Result"), [["Out", "old value"], ["Result", "its own"]]);
});

test("an input of the task that has the target's name hides what is replaced, and is told to", async () => {
  const input = '<bpmn:extensionElements><camunda:inputOutput><camunda:inputParameter name="Result">its own</camunda:inputParameter></camunda:inputOutput></bpmn:extensionElements>';
  const { tasks, open, values } = await started(cib, process("P", twoTasks(input)), held);
  assert.deepEqual(tasks[0]?.expectedEntries?.standIns, [{ from: "Out", to: "Result", isCovered: true }]);
  assert.deepEqual(await values((await open())[0]!, "Result"), [["Result", "its own"]]);
});

test("a called process with a Data Output is refused or takes over like any other, though its caller's definition says nothing of it", async () => {
  const calling = (profile: string, passed: string, variables: Parameters<typeof started>[2] = []) => started(profile, process("P",
    `<bpmn:startEvent id="Start"/><bpmn:callActivity id="Call" calledElement="Called">${passed}</bpmn:callActivity><bpmn:endEvent id="End"/>${flow("Start", "Call")}${flow("Call", "End")}`) +
    process("Called", straight(output, result).replaceAll("Start", "Begin").replaceAll("End", "Finish")), variables);
  for (const profile of [cib, standard]) {
    const { open, complete } = await calling(profile, "");
    const [only] = await open();
    assert.equal(await complete(only!), CompletionRefusalReason.EntriesExpected, profile);
    assert.deepEqual(await open(), [only]);
  }
  const { open, complete } = await calling(cib, '<bpmn:extensionElements><camunda:in source="Out" target="Out"/></bpmn:extensionElements>', held);
  assert.equal(await complete((await open())[0]!), "committed");
});

test("a definition says why nobody can claim a task, in whatever process of the file, and what only an expression decides", async () => {
  const reasonsOf = async (attributes: string, inside = "") => {
    const { tasks } = await started(cib, process("P", `<bpmn:startEvent id="S"/><bpmn:userTask id="A" ${attributes}>${inside}</bpmn:userTask>${flow("S", "A")}`), ["group", "person"].map((name) => ({ name, value: { kind: "string", value: name } })));
    return tasks[0]?.claimHindrance;
  };
  const group = 'camunda:candidateGroups="reviewers"';
  const fields = (...ids: string[]) => `<bpmn:extensionElements><camunda:formData>${ids.map((id) => `<camunda:formField id="${id}" type="string"/>`).join("")}</camunda:formData></bpmn:extensionElements>`;
  const noGroup = { reason: "noGroup", always: true };
  assert.deepEqual(await Promise.all([
    reasonsOf(group), reasonsOf('camunda:candidateGroups="${group}"'), reasonsOf(group, fields("a")),
    reasonsOf(""), reasonsOf('camunda:candidateGroups=""'), reasonsOf('camunda:assignee="mary"'),
    reasonsOf(`${group} camunda:assignee="mary"`), reasonsOf(`${group} camunda:candidateUsers="mary,john"`), reasonsOf(`${group} camunda:formKey="app:form"`),
    reasonsOf('camunda:candidateGroups="reviewers,managers"'), reasonsOf(group, fields("a", "b")),
    reasonsOf(`${group} camunda:assignee="\${person}"`), reasonsOf('camunda:candidateGroups="${group}" camunda:candidateUsers="${person}"'), reasonsOf('camunda:assignee="${person}"'),
  ]), [
    null, null, null, noGroup, noGroup, noGroup,
    { reason: "assignee", always: true }, { reason: "candidateUsers", always: true }, { reason: "formKey", always: true },
    { reason: "severalGroups", always: true }, { reason: "severalFormFields", always: true },
    { reason: "assignee", always: false }, { reason: "candidateUsers", always: false }, noGroup,
  ]);
});
