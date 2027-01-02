/**
 * Human work through an opaque locator: the open User Task waits of a running process, one task's detail with the
 * requested instance variables, completion as the kernel's command, and the closed and unknown cases.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  EngineDefinitionStartStatus,
  EngineOpenWorkStatus,
  EngineWorkDetailStatus,
  completeWork,
  engineProcessLocatorForCanonicalProcess,
  engineProcessWorkflowId,
  observeOpenWork,
  readWorkDetail,
  setEngineProcessVariables,
  startBpmnDefinitionVersion,
} from "@bpmn-lean/engine-api";

import type { EngineCompletionValue, EngineOccurrenceId, EngineProfile, EngineValue } from "@bpmn-lean/engine-api";
import { NotTakenError } from "@bpmn-lean/temporal-host/host";

import { cibProfile, deployed, limits, scenarioBytes, sha256, standardProfile, testHost, testPopulation, type TestHost } from "./support.ts";

const taskId = { processInstanceId: "work-instance", elementId: "UserTask_Approve", activation: 1 };
const locator = engineProcessLocatorForCanonicalProcess(testPopulation, "work-instance");

async function started(): Promise<TestHost> {
  const host = testHost();
  const bytes = await scenarioBytes("user-task-preserved-notation/process.bpmn");
  const start = await startBpmnDefinitionVersion(await deployed({
    host,
    bytes,
    sourceId: "approval",
    expectedSha256: await sha256(bytes),
    profile: standardProfile,
    expectedProcessId: "Process_SequentialUserTask",
    version: 1,
    processInstanceId: "work-instance",
    initialVariables: [{ name: "requester", value: { kind: "string", value: "ada" } }],
    limits,
  }));
  assert.equal(start.status, EngineDefinitionStartStatus.Started);
  return host;
}

test("a running process shows its open User Task with the kernel's task detail", async () => {
  const host = await started();
  const work = await observeOpenWork({ host, locator, hostingProcessInstanceId: "work-instance" });
  assert.equal(work.status, EngineOpenWorkStatus.Open);
  if (work.status !== EngineOpenWorkStatus.Open) return;
  assert.equal(work.openUserTasks.length, 1);
  assert.deepEqual(work.openUserTasks[0]?.id, taskId);
  assert.equal(work.openUserTasks[0]?.detail.kind, "userTask");
});

test("a standards task without a Data Output of the name asked shows no value, and one that is not open is not found", async () => {
  const host = await started();
  const detail = await readWorkDetail({
    host, locator, hostingProcessInstanceId: "work-instance", taskId, inputVariableNames: ["absent", "requester"] });
  assert.equal(detail.status, EngineWorkDetailStatus.Found);
  if (detail.status === EngineWorkDetailStatus.Found) assert.deepEqual(detail.detail.inputVariables, []);
  const other = await readWorkDetail({
    host, locator, hostingProcessInstanceId: "work-instance", taskId: { ...taskId, activation: 2 }, inputVariableNames: [] });
  assert.equal(other.status, EngineWorkDetailStatus.NotFound);
});

test("a completion sent again is told the one commit, though it ended the process; another finds it closed", async () => {
  const host = await started();
  const completion = { commandId: "complete-1", taskId, values: [] };
  const committed = { kind: "semantic", commandId: "complete-1", outcome: "committed", code: null };
  assert.deepEqual(await completeWork({ host, locator, hostingProcessInstanceId: "work-instance", completion }, Infinity), committed);
  assert.deepEqual(await observeOpenWork({ host, locator, hostingProcessInstanceId: "work-instance" }),
    { status: EngineOpenWorkStatus.Closed });
  assert.deepEqual(await completeWork({ host, locator, hostingProcessInstanceId: "work-instance", completion }, Infinity), committed);
  assert.deepEqual(await completeWork({ host, locator, hostingProcessInstanceId: "work-instance", completion: { ...completion, commandId: "complete-2" } }, Infinity),
    { kind: "processClosed", commandId: "complete-2", receipt: { processInstanceId: "work-instance", status: "completed" } });
});

test("a stale completion is the kernel's rejection with its code", async () => {
  const host = await started();
  const result = await completeWork({
    host, locator, hostingProcessInstanceId: "work-instance",
    completion: { commandId: "stale", taskId: { ...taskId, activation: 7 }, values: [] },
  }, Infinity);
  assert.equal(result.kind, "semantic");
  if (result.kind === "semantic") {
    assert.equal(result.outcome, "rejected");
    assert.notEqual(result.code, null);
  }
});

test("a locator the host does not know, or one minted for another instance, is unknown", async () => {
  const host = await started();
  assert.deepEqual(await observeOpenWork({
    host, locator: engineProcessLocatorForCanonicalProcess(testPopulation, "nobody"), hostingProcessInstanceId: "nobody" }),
    { status: EngineOpenWorkStatus.Unknown });
  assert.deepEqual(await observeOpenWork({ host, locator, hostingProcessInstanceId: "someone-else" }),
    { status: EngineOpenWorkStatus.Unknown });
});

test("completion through a locator the host holds no chain for is processUnknown, never processClosed", async () => {
  const host = await started();
  const completion = { commandId: "complete-1", taskId: { ...taskId, processInstanceId: "nobody" }, values: [] };
  assert.deepEqual(await completeWork({
    host, locator: engineProcessLocatorForCanonicalProcess(testPopulation, "nobody"), hostingProcessInstanceId: "nobody", completion }, Infinity),
    { kind: "processUnknown", commandId: "complete-1", processInstanceId: "nobody" });
  assert.deepEqual(await completeWork({ host, locator, hostingProcessInstanceId: "nobody", completion: { ...completion, taskId } }, Infinity),
    { kind: "processUnknown", commandId: "complete-1", processInstanceId: "nobody" }, "a locator minted for another instance");
});

test("a completion the chain has no room for at that moment is not taken, and a lost answer is thrown", async () => {
  const host = await started();
  const refusing = (error: Error) => ({ ...host, processes: { ...host.processes, command: () => Promise.reject(error) } });
  const completion = { commandId: "complete-1", taskId, values: [] };
  assert.deepEqual(await completeWork({
    host: refusing(new NotTakenError("host.capacity.updatesInFlight")), locator, hostingProcessInstanceId: "work-instance", completion }, Infinity),
    { kind: "notTaken", commandId: "complete-1", code: "host.capacity.updatesInFlight" });
  assert.deepEqual(await completeWork({
    host: refusing(new NotTakenError("host.capacity.history", true)), locator, hostingProcessInstanceId: "work-instance", completion }, Infinity),
    { kind: "notTaken", commandId: "complete-1", code: "host.capacity.history", waitsForService: true });
  await assert.rejects(completeWork({
    host: refusing(new Error("connection lost")), locator, hostingProcessInstanceId: "work-instance", completion }, Infinity), /connection lost/u);
});

const documented = new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" id="Definitions" targetNamespace="urn:documented">
<bpmn:process id="Documented" isExecutable="true">
  <bpmn:startEvent id="Start"/>
  <bpmn:userTask id="Review"><bpmn:documentation>Review the claim.</bpmn:documentation></bpmn:userTask>
  <bpmn:endEvent id="End"/>
  <bpmn:sequenceFlow id="f1" sourceRef="Start" targetRef="Review"/><bpmn:sequenceFlow id="f2" sourceRef="Review" targetRef="End"/>
</bpmn:process></bpmn:definitions>`);

/** The documented task's open-work detail when its model runs under `profile`. */
async function reviewDetail(profile: EngineProfile): Promise<Readonly<Record<string, unknown>>> {
  const host = testHost();
  const start = await startBpmnDefinitionVersion(await deployed({
    host, bytes: documented, sourceId: "documented", expectedSha256: await sha256(documented), profile,
    expectedProcessId: "Documented", version: 1, processInstanceId: "work-instance", initialVariables: [], limits,
  }));
  assert.equal(start.status, EngineDefinitionStartStatus.Started);
  const work = await observeOpenWork({ host, locator, hostingProcessInstanceId: "work-instance" });
  assert.equal(work.status, EngineOpenWorkStatus.Open);
  return work.status === EngineOpenWorkStatus.Open ? work.openUserTasks[0]!.detail : {};
}

test("an open task carries its documentation as its description only under a profile that publishes it (CIB-EXT-0050)", async () => {
  assert.equal((await reviewDetail(await cibProfile()))["description"], "Review the claim.");
  assert.equal("description" in await reviewDetail(standardProfile), false);
});

/** `Order` calls `Check` of its own file and gives it `limit` as `amount`; both processes have a variable `amount`. */
const calling = new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="Definitions" targetNamespace="urn:calling">
<bpmn:process id="Order" isExecutable="true" camunda:historyTimeToLive="P1D">
  <bpmn:startEvent id="Start"/>
  <bpmn:callActivity id="Call" calledElement="Check"><bpmn:extensionElements><camunda:in source="limit" target="amount"/></bpmn:extensionElements></bpmn:callActivity>
  <bpmn:userTask id="Review" camunda:candidateGroups="reviewers"/>
  <bpmn:endEvent id="End"/>
  <bpmn:sequenceFlow id="f1" sourceRef="Start" targetRef="Call"/><bpmn:sequenceFlow id="f2" sourceRef="Call" targetRef="Review"/>
  <bpmn:sequenceFlow id="f3" sourceRef="Review" targetRef="End"/>
</bpmn:process>
<bpmn:process id="Check" isExecutable="true" camunda:historyTimeToLive="P1D">
  <bpmn:startEvent id="CheckStart"/>
  <bpmn:userTask id="Confirm" camunda:candidateGroups="clerks"><bpmn:extensionElements><camunda:formData>
    <camunda:formField id="amount" type="string"/></camunda:formData></bpmn:extensionElements></bpmn:userTask>
  <bpmn:endEvent id="CheckEnd"/>
  <bpmn:sequenceFlow id="g1" sourceRef="CheckStart" targetRef="Confirm"/><bpmn:sequenceFlow id="g2" sourceRef="Confirm" targetRef="CheckEnd"/>
</bpmn:process></bpmn:definitions>`);

test("a called process's task shows the variables of its own instance, never the caller's of the same name", async () => {
  const host = testHost();
  const text = (value: string) => ({ kind: "string", value }) as const;
  const start = await startBpmnDefinitionVersion(await deployed({
    host, bytes: calling, sourceId: "calling", expectedSha256: await sha256(calling), profile: await cibProfile(),
    expectedProcessId: "Order", version: 1, processInstanceId: "work-instance", limits,
    initialVariables: [{ name: "amount", value: text("the caller's") }, { name: "limit", value: text("the called process's") }],
  }));
  assert.equal(start.status, EngineDefinitionStartStatus.Started);
  const at = { host, locator, hostingProcessInstanceId: "work-instance" };
  const openTask = async () => {
    const work = await observeOpenWork(at);
    assert.ok(work.status === EngineOpenWorkStatus.Open);
    const [task, ...others] = work.openUserTasks;
    assert.ok(task !== undefined && others.length === 0);
    return task;
  };
  const shown = async (task: Awaited<ReturnType<typeof openTask>>) => {
    const detail = await readWorkDetail({ ...at, taskId: task.id, inputVariableNames: ["amount", "limit"] });
    assert.ok(detail.status === EngineWorkDetailStatus.Found);
    return detail.detail.inputVariables;
  };

  const confirm = await openTask();
  assert.deepEqual([confirm.id.elementId, confirm.definition?.key], ["Confirm", "Check"]);
  assert.notEqual(confirm.id.processInstanceId, "work-instance");
  assert.deepEqual(await shown(confirm), [{ name: "amount", value: text("the called process's") }]);

  const completed = await completeWork({ ...at, completion: {
    commandId: "confirm", taskId: confirm.id, values: [{ name: "amount", value: text("confirmed") }] } }, Infinity);
  assert.ok(completed.kind === "semantic" && completed.outcome === "committed");
  const review = await openTask();
  assert.deepEqual([review.id.elementId, review.definition], ["Review", null]);
  assert.deepEqual(await shown(review),
    [{ name: "amount", value: text("the caller's") }, { name: "limit", value: text("the called process's") }]);
});

type Name = Readonly<{ name: string; value: EngineValue }>;
const text = (value: string): EngineValue => ({ kind: "string", value });
const amounts = (value: EngineValue): readonly Name[] => [{ name: "amount", value }];
const form = `<camunda:formData><camunda:formField id="amount" type="string"/></camunda:formData>`;
const inputs = (parameters: string) => `<camunda:inputOutput>${parameters}</camunda:inputOutput>`;
const parameter = (name: string, value: string) => `<camunda:inputParameter name="${name}">${value}</camunda:inputParameter>`;
const extended = (content: string) => `<bpmn:extensionElements>${content}</bpmn:extensionElements>`;
const each = (sequential: boolean) => `<bpmn:multiInstanceLoopCharacteristics isSequential="${String(sequential)}" camunda:collection="items" camunda:elementVariable="amount"/>`;
/** The elements `[id, element]` in one sequence from a start to an end. */
const sequence = (prefix: string, ...steps: readonly (readonly [id: string, element: string])[]) => {
  const ids = [`${prefix}Start`, ...steps.map(([id]) => id), `${prefix}End`];
  return `<bpmn:startEvent id="${prefix}Start"/>${steps.map(([, element]) => element).join("")}<bpmn:endEvent id="${prefix}End"/>` +
    ids.slice(1).map((id, index) => `<bpmn:sequenceFlow id="${prefix}${String(index)}" sourceRef="${ids[index]!}" targetRef="${id}"/>`).join("");
};
const confirm = (extensions = "", loop = "") =>
  ["Confirm", `<bpmn:userTask id="Confirm" camunda:candidateGroups="clerks">${extended(form + extensions)}${loop}</bpmn:userTask>`] as const;
const last = ["Last", `<bpmn:userTask id="Last" camunda:candidateGroups="clerks"/>`] as const;
const inner = (content: string, extensions = "", loop = "") =>
  ["Inner", `<bpmn:subProcess id="Inner">${extended(extensions)}${loop}${content}</bpmn:subProcess>`] as const;
const call = (id: string, called: string, passed: string) =>
  [id, `<bpmn:callActivity id="${id}" calledElement="${called}">${extended(passed)}</bpmn:callActivity>`] as const;
const processOf = (id: string, content: string) => `<bpmn:process id="${id}" isExecutable="true" camunda:historyTimeToLive="P1D">${content}</bpmn:process>`;
const own = (value: string) => inputs(parameter("amount", value));

/** An instance of `Main` in the file of `processes`, begun with `initialVariables`; every step is asserted to have happened. */
async function working(processes: string, initialVariables: readonly Name[]) {
  const bytes = new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="Definitions" targetNamespace="urn:nearest">${processes}</bpmn:definitions>`);
  const host = testHost();
  const start = await startBpmnDefinitionVersion(await deployed({
    host, bytes, sourceId: "nearest", expectedSha256: await sha256(bytes), profile: await cibProfile(),
    expectedProcessId: "Main", version: 1, processInstanceId: "work-instance", limits, initialVariables,
  }));
  assert.equal(start.status, EngineDefinitionStartStatus.Started, JSON.stringify(start));
  const at = { host, locator, hostingProcessInstanceId: "work-instance" };
  const open = async (elementId: string) => {
    const work = await observeOpenWork(at);
    assert.ok(work.status === EngineOpenWorkStatus.Open);
    return work.openUserTasks.filter((task) => task.id.elementId === elementId).map(({ id }) => id);
  };
  const shown = async (taskId: EngineOccurrenceId, inputVariableNames: readonly string[] = ["amount"]) => {
    const detail = await readWorkDetail({ ...at, taskId, inputVariableNames });
    assert.ok(detail.status === EngineWorkDetailStatus.Found, detail.status);
    return detail.detail.inputVariables;
  };
  const complete = async (taskId: EngineOccurrenceId, values: readonly Readonly<{ name: string; value: EngineCompletionValue }>[]) => {
    const commandId = `complete-${taskId.processInstanceId}-${taskId.elementId}-${String(taskId.activation)}`;
    const completed = await completeWork({ ...at, completion: { commandId, taskId, values } }, Infinity);
    assert.ok(completed.kind === "semantic" && completed.outcome === "committed", JSON.stringify(completed));
  };
  const published = async () => await host.processes.observation(engineProcessWorkflowId(testPopulation, "work-instance")) as unknown as
    Readonly<{ variables: readonly Name[]; scopes: readonly Readonly<{ variables: readonly Name[] }>[] }>;
  /** Every value that a variable `amount` of the instance has, the started instance's own first. */
  const values = async () => {
    const { variables, scopes } = await published();
    return [variables, ...scopes.map((scope) => scope.variables)]
      .map((held) => held.find(({ name }) => name === "amount")?.value).filter((value) => value !== undefined);
  };
  return { open, shown, complete, values };
}

const top = amounts(text("the top's"));
const nearest: readonly Readonly<{ where: string; processes: string; start: readonly Name[]; shows: EngineValue | null; after: readonly EngineValue[] }>[] = [
  { where: "a Sub-Process with its own", processes: processOf("Main", sequence("m", inner(sequence("i", confirm(), last), own("the Sub-Process's")))),
    start: top, shows: text("the Sub-Process's"), after: [text("the top's"), text("typed")] },
  { where: "a Sub-Process with its own and none at the top", processes: processOf("Main", sequence("m", inner(sequence("i", confirm(), last), own("the Sub-Process's")))),
    start: [], shows: text("the Sub-Process's"), after: [text("typed")] },
  { where: "an input parameter of the task", processes: processOf("Main", sequence("m", confirm(own("the task's")), last)),
    start: top, shows: text("the task's"), after: [text("the top's")] },
  { where: "a Sub-Process without its own", processes: processOf("Main", sequence("m", inner(sequence("i", confirm(), last)))),
    start: top, shows: text("the top's"), after: [text("typed")] },
  { where: "a value of another type at the top", processes: processOf("Main", sequence("m", inner(sequence("i", confirm(), last), own("the Sub-Process's")))),
    start: amounts({ kind: "integer", value: 7 }), shows: text("the Sub-Process's"), after: [{ kind: "integer", value: 7 }, text("typed")] },
  { where: "a null at the Sub-Process", processes: processOf("Main", sequence("m", inner(sequence("i", confirm(), last), own("${nothing}")))),
    start: [...top, { name: "nothing", value: { kind: "null" } }], shows: { kind: "null" }, after: [text("the top's"), text("typed")] },
  { where: "a variable set nowhere", processes: processOf("Main", sequence("m", inner(sequence("i", confirm(), last)))),
    start: [], shows: null, after: [text("typed")] },
  { where: "a called process that was not given it",
    processes: processOf("Main", sequence("m", call("Call", "Check", ""))) + processOf("Check", sequence("c", confirm(), last)),
    start: top, shows: null, after: [text("the top's"), text("typed")] },
  { where: "a Sub-Process of a called process of a called process",
    processes: processOf("Main", sequence("m", call("Call", "Middle", `<camunda:in sourceExpression="the middle's" target="amount"/>`))) +
      processOf("Middle", sequence("n", call("Deeper", "Check", `<camunda:in sourceExpression="the deepest's" target="amount"/>`))) +
      processOf("Check", sequence("c", inner(sequence("i", confirm(), last)))),
    start: top, shows: text("the deepest's"), after: [text("the top's"), text("the middle's"), text("typed")] },
];

for (const { where, processes, start, shows, after } of nearest) {
  test(`a task's form shows the value that its completion replaces: ${where}`, async () => {
    const { open, shown, complete, values } = await working(processes, start);
    const [task, ...others] = await open("Confirm");
    assert.ok(task !== undefined && others.length === 0);
    assert.deepEqual(await shown(task), shows === null ? [] : amounts(shows));
    await complete(task, amounts(text("typed")));
    assert.equal((await open("Last")).length, 1, "the instance still stands");
    assert.deepEqual(new Set((await values()).map((value) => JSON.stringify(value))), new Set(after.map((value) => JSON.stringify(value))));
  });
}

const items: Name = { name: "items", value: { kind: "stringList", value: ["one", "two"] } };

test("each repetition of a task shows its own item, one after the other", async () => {
  const { open, shown, complete } = await working(processOf("Main", sequence("m", confirm("", each(true)), last)), [...top, items]);
  for (const item of ["one", "two"]) {
    const [task, ...others] = await open("Confirm");
    assert.ok(task !== undefined && others.length === 0);
    assert.deepEqual(await shown(task), amounts(text(item)));
    await complete(task, amounts(text(`typed ${item}`)));
  }
  const [after] = await open("Last");
  assert.deepEqual(await shown(after!), top);
});

test("tasks open side by side in a repeated Sub-Process each show the item of their own repetition", async () => {
  const { open, shown, complete } = await working(processOf("Main", sequence("m", inner(sequence("i", confirm(), last), "", each(false)))), [...top, items]);
  const tasks = await open("Confirm");
  assert.deepEqual(await Promise.all(tasks.map((task) => shown(task))), [amounts(text("one")), amounts(text("two"))]);
  await complete(tasks[0]!, amounts(text("typed")));
  assert.deepEqual(await shown(tasks[1]!), amounts(text("two")), "the other repetition keeps its item");
  const [behind] = await open("Last");
  assert.deepEqual(await shown(behind!), amounts(text("typed")));
});

test("sending back what a form showed changes no variable, wherever each stands", async () => {
  const { open, shown, complete, values } = await working(processOf("Main", sequence("m",
    inner(sequence("i", confirm(inputs(parameter("note", "the task's"))), last), own("the Sub-Process's")))),
  [...top, { name: "limit", value: { kind: "integer", value: 7 } }, { name: "note", value: text("the top's note") }]);
  const names = ["absent", "amount", "limit", "note"];
  const [task] = await open("Confirm");
  const read = await shown(task!, names);
  assert.deepEqual(read, [
    ...amounts(text("the Sub-Process's")), { name: "limit", value: { kind: "integer", value: 7 } }, { name: "note", value: text("the task's") }]);
  const before = await values();
  await complete(task!, read);
  assert.deepEqual(await values(), before);
  const [behind] = await open("Last");
  assert.deepEqual(await shown(behind!, names), [...read.slice(0, 2), { name: "note", value: text("the top's note") }]);
});

const integer = (value: number): EngineValue => ({ kind: "integer", value });
const outputs = ["approvedAmount", "costCenter", "expenseDate", "notifySubmitter", "requestReference", "resolution", "resolutionReason", "riskFlags"];

/** The shipped expense review with a task behind "changes requested", so that what the completion wrote can be read. */
async function reviewing(initialVariables: readonly Name[]) {
  const shipped = new TextDecoder().decode(await scenarioBytes("expense-exception-review/process.bpmn"));
  // The rendering is read by the platform alone; the engine under test here has no reader for it.
  const bytes = new TextEncoder().encode(shipped.replace(/<bpmn:rendering [^]*<\/bpmn:rendering>/u, "")
    .replace(`<bpmn:endEvent id="End_ChangesRequested" name="Changes requested">
      <bpmn:incoming>Flow_ChangesRequested</bpmn:incoming>`, `<bpmn:userTask id="Change"/><bpmn:sequenceFlow id="Flow_Changed" sourceRef="Change" targetRef="End_ChangesRequested"/>
    <bpmn:endEvent id="End_ChangesRequested" name="Changes requested">`)
    .replace('sourceRef="Resolution" targetRef="End_ChangesRequested"', 'sourceRef="Resolution" targetRef="Change"'));
  const host = testHost();
  const start = await startBpmnDefinitionVersion(await deployed({
    host, bytes, sourceId: "expenses", expectedSha256: await sha256(bytes), profile: standardProfile,
    expectedProcessId: "Process_ExpenseExceptionReview", version: 1, processInstanceId: "work-instance", limits, initialVariables,
  }));
  assert.equal(start.status, EngineDefinitionStartStatus.Started, JSON.stringify(start));
  const at = { host, locator, hostingProcessInstanceId: "work-instance" };
  const review = { processInstanceId: "work-instance", elementId: "ReviewException", activation: 1 };
  const shown = async () => {
    const detail = await readWorkDetail({ ...at, taskId: review, inputVariableNames: outputs });
    assert.ok(detail.status === EngineWorkDetailStatus.Found, detail.status);
    return detail.detail.inputVariables;
  };
  const requestChanges = async (approvedAmount: EngineCompletionValue) => {
    const typed: Readonly<Record<string, EngineCompletionValue>> = { approvedAmount, resolution: text("changes-requested") };
    const completed = await completeWork({ ...at, completion: { commandId: "request-changes", taskId: review,
      values: outputs.map((name) => ({ name, value: typed[name] ?? { kind: "null" } })) } }, Infinity);
    assert.ok(completed.kind === "semantic" && completed.outcome === "committed", JSON.stringify(completed));
    const work = await observeOpenWork(at);
    assert.deepEqual(work.status === EngineOpenWorkStatus.Open && work.openUserTasks.map(({ id }) => id.elementId), ["Change"]);
  };
  const amount = async () => {
    const { variables } = await host.processes.observation(engineProcessWorkflowId(testPopulation, "work-instance")) as unknown as
      Readonly<{ variables: readonly Name[] }>;
    return variables.find(({ name }) => name === "Property_ApprovedAmount")?.value;
  };
  return { at, shown, requestChanges, amount };
}

test("the shipped expense review shows the amount stored in its Property, and requesting changes, which hides it, leaves it", async () => {
  const { shown, requestChanges, amount } = await reviewing([
    { name: "Property_ApprovedAmount", value: integer(500) }, { name: "Property_RequestReference", value: text("R-1") },
    { name: "approvedAmount", value: integer(7) }, { name: "costCenter", value: text("sales") }]);
  assert.deepEqual(await shown(), [{ name: "approvedAmount", value: integer(500) }, { name: "requestReference", value: text("R-1") }]);
  await requestChanges({ kind: "kept" });
  assert.deepEqual(await amount(), integer(500));
});

test("a kept value is the one of the moment of completion, not of the moment the form was read", async () => {
  const { at, shown, requestChanges, amount } = await reviewing([{ name: "Property_ApprovedAmount", value: integer(100) }]);
  assert.deepEqual(await shown(), [{ name: "approvedAmount", value: integer(100) }]);
  const set = await setEngineProcessVariables({ ...at, commandId: "set", subject: { processInstanceId: "work-instance" },
    values: [{ name: "Property_ApprovedAmount", value: integer(120) }] }, Infinity);
  assert.ok(set.kind === "semantic" && set.outcome === "committed", JSON.stringify(set));
  await requestChanges({ kind: "kept" });
  assert.deepEqual(await amount(), integer(120));
});

test("a kept value of an item without a value is null, since a completion writes every Data Output", async () => {
  const { shown, requestChanges, amount } = await reviewing([]);
  assert.deepEqual([await shown(), await amount()], [[], undefined]);
  await requestChanges({ kind: "kept" });
  assert.deepEqual(await amount(), { kind: "null" });
  const clearing = await reviewing([{ name: "Property_ApprovedAmount", value: integer(500) }]);
  await clearing.requestChanges({ kind: "null" });
  assert.deepEqual(await clearing.amount(), { kind: "null" }, "a null that is submitted still clears the item");
});

test("a kept value may be one that the form's field cannot show", async () => {
  const several: EngineValue = { kind: "stringList", value: ["one", "two"] };
  const { requestChanges, amount } = await reviewing([{ name: "Property_ApprovedAmount", value: several }]);
  await requestChanges({ kind: "kept" });
  assert.deepEqual(await amount(), several);
});

test("under cibseven-2.2.0 a kept value stays as the task sees it, null removes it and an entry replaces it", async () => {
  const several: EngineValue = { kind: "stringList", value: ["one", "two"] };
  for (const [value, after] of [[{ kind: "kept" }, several], [{ kind: "null" }, { kind: "null" }], [text("typed"), text("typed")]] as const) {
    const { open, complete, values } = await working(processOf("Main", sequence("m", confirm(), last)), amounts(several));
    const [task] = await open("Confirm");
    await complete(task!, [{ name: "amount", value }]);
    assert.equal((await open("Last")).length, 1, "the instance still stands");
    assert.deepEqual(await values(), [after]);
  }
});

test("under cibseven-2.2.0 the variable nearest to the task is kept, and an outer one of the same name is untouched", async () => {
  const { open, complete, values } = await working(processOf("Main", sequence("m", inner(sequence("i", confirm(), last), own("the Sub-Process's")))), top);
  const before = await values();
  const [task] = await open("Confirm");
  await complete(task!, [{ name: "amount", value: { kind: "kept" } }]);
  assert.deepEqual(await values(), before);
});

test("keeping a value of a task that is no longer open is the kernel's own rejection", async () => {
  const host = await started();
  const result = await completeWork({ host, locator, hostingProcessInstanceId: "work-instance", completion: {
    commandId: "stale", taskId: { ...taskId, activation: 7 }, values: [{ name: "amount", value: { kind: "kept" } }] } }, Infinity);
  assert.ok(result.kind === "semantic" && result.outcome === "rejected" && result.code === "unknown-user-task", JSON.stringify(result));
});

test("a finished instance has no form to show, and a Worker that does not know the question is told as unavailable, not as a form without values", async () => {
  const host = await started();
  const asking = (processes: TestHost["processes"], inputVariableNames: readonly string[]) => readWorkDetail({
    host: { ...host, processes }, locator, hostingProcessInstanceId: "work-instance", taskId, inputVariableNames });
  const older = Object.assign(Object.create(host.processes) as TestHost["processes"], {
    describe: (id: string) => host.processes.describe(id), hostView: (id: string) => host.processes.hostView(id),
    observation: (id: string) => host.processes.observation(id),
    taskObservation: () => Promise.reject(new Error("Workflow did not register a handler for taskObservation")),
  });
  assert.equal((await asking(older, ["requester"])).status, EngineWorkDetailStatus.Unavailable);
  assert.equal((await asking(older, [])).status, EngineWorkDetailStatus.Found, "who asks for no value needs no such Worker");
  await completeWork({ host, locator, hostingProcessInstanceId: "work-instance", completion: { commandId: "finish", taskId, values: [] } }, Infinity);
  assert.equal((await asking(host.processes, ["requester"])).status, EngineWorkDetailStatus.Closed);
});
