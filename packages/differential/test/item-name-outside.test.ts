/**
 * What a name means that is also the `id` of a Property the Sub-Process `B` declares. BPMN 2.0.2 §10.4.1 lets only `B`
 * and its contents access the Property, so inside an occurrence of `B` the name is the item's, set or unset, and anywhere
 * else it is an ordinary variable's (the data semantics, "Scope data"). CIB reads no Property of a Sub-Process and has one
 * variable of the name; where only one side uses it both engines agree, and where both do they differ (CIB-LIM-0213).
 * Each case is a BPMN text admitted under CIB's cumulative profile; no answer here is CIB's.
 */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import path from "node:path";
import { test } from "node:test";

import { cmp, decision, input, lit, output, resource, rule, table, tests } from "../../kernel/test/decision-support.ts";
import { admit, decodeProgram, runScenario, step, stimulusFromJson, valuesOf, variablesOf } from "../../kernel/test/lean-paired.ts";
import type * as States from "../../kernel/src/state.ts";
import type * as Calls from "../../kernel/src/state/called.ts";
import { cibCumulativeProfile, readCaseKernelProgram } from "./kernel-program.ts";
import { projectRoot } from "./pipeline-target-support.ts";

// guard-exception(16): lean-law Kernel.State.visibleOutside: the module that holds the internal reading.
const states = await import(path.join(projectRoot, "packages/kernel/dist/state.js")) as typeof States;
// guard-exception(16): lean-law Kernel.State.enterCalled: the module that enters a called instance's root.
const calls = await import(path.join(projectRoot, "packages/kernel/dist/state/called.js")) as typeof Calls;

type Json = Record<string, unknown>;
type Binding = Readonly<{ name: string; value: Readonly<{ kind: string; value: unknown }> }>;
type State = Readonly<{
  variables: readonly Binding[];
  scopes: readonly Readonly<{ scope: { elementId: string }; variables: readonly Binding[] }>[];
  openWaits: readonly Readonly<{ id: { elementId: string }; detail: { inputs?: readonly Binding[]; arguments?: readonly Binding[] } }>[];
}>;
/** The outcome of each command, then the last state: the process's variables, each scope's, and what each open wait reads. */
type Shown = Readonly<{ outcomes: readonly string[]; root: Json; scopes: Json; waits: Json }>;

const flow = (id: string, from: string, to: string, condition = ""): string =>
  `<bpmn:sequenceFlow id="${id}" sourceRef="${from}" targetRef="${to}">${condition === "" ? ""
    : `<bpmn:conditionExpression xsi:type="bpmn:tFormalExpression">${condition}</bpmn:conditionExpression>`}</bpmn:sequenceFlow>`;
const userTask = (id: string, parameters = ""): string => `<bpmn:userTask id="${id}">${parameters === "" ? ""
  : `<bpmn:extensionElements><camunda:inputOutput>${parameters}</camunda:inputOutput></bpmn:extensionElements>`}</bpmn:userTask>`;
/** The input parameter `seen = \${x}`, which shows at an open User Task what `x` means there. */
const seen = `<camunda:inputParameter name="seen">\${x}</camunda:inputParameter>`;
/** `B`, `BS → In → BE`, which declares the Property `x`. */
const region = (inside = userTask("In"), last = "In"): string => `<bpmn:subProcess id="B"><bpmn:property id="x" />
  <bpmn:startEvent id="BS" />${inside}<bpmn:endEvent id="BE" />${flow("b1", "BS", "In")}${flow("b2", last, "BE")}</bpmn:subProcess>`;
const definitions = (body: string, more = ""): string => `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn"
  xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance" id="D" targetNamespace="urn:bpmn-lean:test:item-name-outside">
<bpmn:signal id="Sig" name="sig" /><bpmn:process id="P" isExecutable="true" camunda:historyTimeToLive="1">
<bpmn:startEvent id="S" />${body}<bpmn:endEvent id="E" /></bpmn:process>${more}</bpmn:definitions>`;
/** `S → node → B → E`, the element `Out` before the Sub-Process. */
const before = (node: string, more = "", inside?: string): string =>
  definitions(`${node}${region(inside)}${flow("f1", "S", "Out")}${flow("f2", "Out", "B")}${flow("f3", "B", "E")}`, more);
/** `S → B → Out → E`, the element `Out` after the Sub-Process. */
const after = (node: string): string =>
  definitions(`${region()}${node}${flow("f1", "S", "B")}${flow("f2", "B", "Out")}${flow("f3", "Out", "E")}`);

const integer = (name: string, value: number): Json => ({ name, value: { kind: "integer", value } });
const start = (...variables: Json[]): Json => ({ kind: "start", commandId: "start", instanceId: "I", variables });
const complete = (elementId: string, ...values: Json[]): Json => ({
  kind: "command", commandId: `complete-${elementId}`, occurrence: { processInstanceId: "I", elementId, activation: 1 },
  action: { kind: "completeUserTask", values },
});

const named = (bindings: readonly Binding[]): Json => Object.fromEntries(bindings.map(({ name, value }) => [name, value.value]));

async function programOf(bpmn: string): Promise<Json> {
  const bytes = new TextEncoder().encode(bpmn);
  const sha256 = createHash("sha256").update(bytes).digest("hex");
  return JSON.parse(JSON.stringify(await readCaseKernelProgram({ relativePath: "item-name-outside.bpmn", bytes, sha256, overlay: null },
    cibCumulativeProfile()))) as Json;
}

function shown(program: Json, ...stimuli: Json[]): Shown {
  const decoded = decodeProgram(program);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  assert.equal(admit(decoded.value), null);
  const { trace } = runScenario(program, { kind: "scenario", id: "case", profile: "case", stimuli }) as { trace: Json[] };
  const state = trace.findLast(({ kind }) => kind === "state") as State | undefined;
  assert.ok(state !== undefined, JSON.stringify(trace));
  return {
    outcomes: trace.filter(({ kind }) => kind === "command")
      .map(({ outcome, code }) => code === undefined ? String(outcome) : `${String(outcome)} ${String(code)}`),
    root: named(state.variables),
    scopes: Object.fromEntries(state.scopes.map(({ scope, variables }) => [scope.elementId, named(variables)])),
    waits: Object.fromEntries(state.openWaits.map(({ id, detail }) => [id.elementId, named(detail.inputs ?? detail.arguments ?? [])])),
  };
}
const run = async (bpmn: string, ...stimuli: Json[]): Promise<Shown> => shown(await programOf(bpmn), ...stimuli);
const committed = (count: number): string[] => Array<string>(count).fill("committed");

const script = `<bpmn:scriptTask id="Out" scriptFormat="javascript"><bpmn:script>1</bpmn:script></bpmn:scriptTask>`;
const conditional = `<bpmn:intermediateCatchEvent id="Out"><bpmn:conditionalEventDefinition id="cd">
  <bpmn:condition xsi:type="bpmn:tFormalExpression">\${x == 5}</bpmn:condition></bpmn:conditionalEventDefinition></bpmn:intermediateCatchEvent>`;
/** `S → B → G`, whose condition `\${x == 5}` leads to the User Task `Accept` and whose default flow to `Reject`. */
const gatewayAfter = definitions(`${region()}<bpmn:exclusiveGateway id="G" default="g2" />${userTask("Accept")}${userTask("Reject")}
  ${flow("f1", "S", "B")}${flow("f2", "B", "G")}${flow("g1", "G", "Accept", "${x == 5}")}${flow("g2", "G", "Reject")}
  ${flow("f3", "Accept", "E")}${flow("f4", "Reject", "E")}`);
/** A Signal throw `Out` with the payload entry `copy`, beside `B`, whose catch `In` takes it and whose task `After` shows its `x`. */
const signalled = (copy: string): string => definitions(`<bpmn:parallelGateway id="G" />${userTask("Go")}
  <bpmn:intermediateThrowEvent id="Out"><bpmn:signalEventDefinition id="sd" signalRef="Sig"><bpmn:extensionElements>${copy}</bpmn:extensionElements>
    </bpmn:signalEventDefinition></bpmn:intermediateThrowEvent>
  ${region(`<bpmn:intermediateCatchEvent id="In"><bpmn:signalEventDefinition id="sc" signalRef="Sig" /></bpmn:intermediateCatchEvent>${userTask("After")}
    ${flow("b3", "In", "After")}`, "After")}<bpmn:endEvent id="E2" />
  ${flow("f0", "S", "G")}${flow("f1", "G", "B")}${flow("f2", "G", "Go")}${flow("f3", "Go", "Out")}${flow("f4", "Out", "E2")}${flow("f5", "B", "E")}`);

test("a Script Task outside the declaring Sub-Process gets the process's variable of the item's name", async () => {
  assert.deepEqual((await run(before(script), start(integer("x", 5)))).waits, { Out: { x: 5 } });
});

test("a gateway after the Sub-Process reads the process's variable, not the item that ended with it", async () => {
  const only = await run(gatewayAfter, start(integer("x", 5)), complete("In"));
  assert.deepEqual([only.outcomes, Object.keys(only.waits)], [committed(2), ["Accept"]]);
  const both = await run(gatewayAfter, start(integer("x", 1)), complete("In", integer("x", 5)));
  assert.deepEqual([both.outcomes, Object.keys(both.waits), both.root], [committed(2), ["Reject"], { x: 1 }]);
});

test("a decision outside the Sub-Process takes the process's variable as its input", async () => {
  const program = await programOf(before(`<bpmn:businessRuleTask id="Out" camunda:decisionRef="d" camunda:resultVariable="grade"
    camunda:mapDecisionResult="singleEntry" />`));
  const grades = decision("d", table("unique", [input("x")], [output("grade")], [rule("r1", [tests(cmp("lt", 10))], [lit.str("rated")])]));
  const ran = shown({ ...program, decisionResources: [resource([grades])] }, start(integer("x", 5)));
  assert.deepEqual([ran.outcomes, ran.root], [committed(1), { grade: "rated", x: 5 }]);
});

test("a Conditional Event outside the Sub-Process fires on the process's variable", async () => {
  const before5 = await run(before(conditional), start(integer("x", 5)));
  assert.deepEqual(Object.keys(before5.waits), ["In"]);
  const written = await run(before(conditional), start(integer("x", 1)), {
    kind: "command", commandId: "set", processInstanceId: "I", action: { kind: "setVariables", values: [integer("x", 5)] },
  });
  assert.deepEqual([written.outcomes, Object.keys(written.waits)], [committed(2), ["In"]]);
});

test("a Signal throw outside the Sub-Process copies the process's variable, one by one and with every variable", async () => {
  const one = await run(signalled(`<camunda:in source="x" target="y" />`), start(integer("x", 5)), complete("Go"));
  assert.deepEqual([one.outcomes, one.root], [committed(2), { x: 5, y: 5 }]);
  const every = await run(signalled(`<camunda:in variables="all" />`), start(integer("x", 5)), complete("Go"));
  // The catch inside `B` writes the item, which no value of the process's variable reaches otherwise.
  assert.deepEqual([every.outcomes, every.root, every.scopes], [committed(2), { x: 5 }, { B: { x: 5 } }]);
});

test("a called process reads its own variable of an item's name its caller declares", async () => {
  const call = `<bpmn:callActivity id="In" calledElement="Called"><bpmn:extensionElements>
    <camunda:in sourceExpression="\${3}" target="x" /></bpmn:extensionElements></bpmn:callActivity>`;
  const called = `<bpmn:process id="Called" isExecutable="true" camunda:historyTimeToLive="1"><bpmn:startEvent id="CS" />
    ${userTask("CU", seen)}<bpmn:endEvent id="CE" />${flow("c1", "CS", "CU")}${flow("c2", "CU", "CE")}</bpmn:process>`;
  const ran = await run(before(userTask("Out"), called, call), start(integer("x", 5)), complete("Out"));
  assert.deepEqual([ran.outcomes, ran.waits.CU], [committed(2), { seen: 3 }]);
});

test("inside the Sub-Process the item hides the process's variable, set or unset", async () => {
  const twice = region(`${userTask("In")}${userTask("Next", seen)}${flow("b3", "In", "Next")}`, "Next");
  const bpmn = definitions(`${twice}${flow("f1", "S", "B")}${flow("f3", "B", "E")}`);
  const set = await run(bpmn, start(integer("x", 1)), complete("In", integer("x", 5)));
  assert.deepEqual([set.outcomes, set.root, set.waits], [committed(2), { x: 1 }, { Next: { seen: 5 } }]);
  // BPMN: the unset item is unavailable and the outer variable does not stand in for it. CIB would read the 1.
  assert.deepEqual((await run(bpmn, start(integer("x", 1)), complete("In"))).outcomes, ["committed", "rolledBack unknown-variable"]);
});

test("after the Sub-Process has ended the process's variable is unchanged and read again", async () => {
  const ran = await run(after(userTask("Out", seen)), start(integer("x", 1)), complete("In", integer("x", 5)));
  assert.deepEqual([ran.outcomes, ran.root, ran.waits], [committed(2), { x: 1 }, { Out: { seen: 1 } }]);
});

test("a compensation handler of the completed Sub-Process reads the item its snapshot kept", async () => {
  const handled = region(`${userTask("In")}<bpmn:boundaryEvent id="Undo" attachedToRef="In" cancelActivity="false"><bpmn:compensateEventDefinition id="ce" />
    </bpmn:boundaryEvent>${userTask("Handler", seen).replace("<bpmn:userTask", `<bpmn:userTask isForCompensation="true"`)}`)
    .replace("</bpmn:subProcess>", `<bpmn:association id="a" associationDirection="One" sourceRef="Undo" targetRef="Handler" /></bpmn:subProcess>`);
  const bpmn = definitions(`${handled}<bpmn:intermediateThrowEvent id="Out"><bpmn:compensateEventDefinition id="ct" /></bpmn:intermediateThrowEvent>
    ${flow("f1", "S", "B")}${flow("f2", "B", "Out")}${flow("f3", "Out", "E")}`);
  const ran = await run(bpmn, start(integer("x", 1)), complete("In", integer("x", 5)));
  assert.deepEqual([ran.outcomes, ran.root, ran.waits.Handler], [committed(2), { x: 1 }, { seen: 5 }]);
});

test("the Compensation Event Sub-Process of the completed Sub-Process reads the item its snapshot kept and writes its copy", async () => {
  const bpmn = definitions(`${region().replace("</bpmn:subProcess>", `<bpmn:subProcess id="Undo" triggeredByEvent="true">
      <bpmn:startEvent id="US"><bpmn:compensateEventDefinition id="ce" /></bpmn:startEvent>${userTask("Handler", seen)}<bpmn:endEvent id="UE" />
      ${flow("u1", "US", "Handler")}${flow("u2", "Handler", "UE")}</bpmn:subProcess></bpmn:subProcess>`)}
    <bpmn:intermediateThrowEvent id="Out"><bpmn:compensateEventDefinition id="ct" /></bpmn:intermediateThrowEvent>${userTask("After", seen)}
    ${flow("f1", "S", "B")}${flow("f2", "B", "Out")}${flow("f3", "Out", "After")}${flow("f4", "After", "E")}`);
  const handling = await run(bpmn, start(integer("x", 1)), complete("In", integer("x", 5)));
  assert.deepEqual([handling.outcomes, handling.root, handling.waits.Handler], [committed(2), { x: 1 }, { seen: 5 }]);
  const after = await run(bpmn, start(integer("x", 1)), complete("In", integer("x", 5)), complete("Handler", integer("x", 9)));
  assert.deepEqual([after.outcomes, after.root, after.waits], [committed(3), { x: 1 }, { After: { seen: 1 } }]);
});

/** `B` with the output parameter `y = \${x}`; `inside` its elements between `BS` and `BE`. */
const copying = (inside?: string): string => region(inside).replace("<bpmn:property", `<bpmn:extensionElements><camunda:inputOutput>
  <camunda:outputParameter name="y">\${x}</camunda:outputParameter></camunda:inputOutput></bpmn:extensionElements><bpmn:property`);

test("an output parameter of the Sub-Process reads the item, and an unset item is no outer variable", async () => {
  const bpmn = definitions(`${copying()}${flow("f1", "S", "B")}${flow("f3", "B", "E")}`);
  const set = await run(bpmn, start(integer("x", 1)), complete("In", integer("x", 5)));
  assert.deepEqual([set.outcomes, set.root], [committed(2), { x: 1, y: 5 }]);
  // CIB would read the outer 1 and complete (CIB-LIM-0213).
  assert.deepEqual((await run(bpmn, start(integer("x", 1)), complete("In"))).outcomes, ["committed", "rolledBack unknown-variable"]);
});

test("an output parameter the Error boundary of the Sub-Process runs reads no outer variable for the unset item", async () => {
  const failing = copying(`${userTask("In")}<bpmn:endEvent id="Fail"><bpmn:errorEventDefinition id="ee" errorRef="Err" /></bpmn:endEvent>${flow("b3", "In", "Fail")}
    <bpmn:task id="Never" />`).replace(flow("b2", "In", "BE"), flow("b2", "Never", "BE"));
  const bpmn = definitions(`${failing}<bpmn:boundaryEvent id="Caught" attachedToRef="B"><bpmn:errorEventDefinition id="ce" errorRef="Err" /></bpmn:boundaryEvent>
    ${userTask("Handle")}${flow("f1", "S", "B")}${flow("f2", "B", "E")}${flow("f3", "Caught", "Handle")}${flow("f4", "Handle", "E")}`,
  `<bpmn:error id="Err" errorCode="failed" />`);
  const set = await run(bpmn, start(integer("x", 1)), complete("In", integer("x", 5)));
  assert.deepEqual([set.outcomes, set.root, Object.keys(set.waits)], [committed(2), { x: 1, y: 5 }, ["Handle"]]);
  assert.deepEqual((await run(bpmn, start(integer("x", 1)), complete("In"))).outcomes, ["committed", "rolledBack unknown-variable"]);
});

/** `B` with a non-interrupting Event Sub-Process whose Signal start is named \`\${<name>}\`. */
const awaiting = (name: string): string => definitions(`${region().replace("</bpmn:subProcess>", `<bpmn:subProcess id="H" triggeredByEvent="true">
  <bpmn:startEvent id="HS" isInterrupting="false"><bpmn:signalEventDefinition id="hs" signalRef="Named" /></bpmn:startEvent><bpmn:endEvent id="HE" />
  ${flow("h1", "HS", "HE")}</bpmn:subProcess></bpmn:subProcess>`)}${flow("f1", "S", "B")}${flow("f3", "B", "E")}`,
`<bpmn:signal id="Named" name="\${${name}}" />`);

test("the name of an Event Sub-Process's start in the Sub-Process reads no outer variable for the item", async () => {
  const text = (name: string): Json => ({ name, value: { kind: "string", value: "ready" } });
  assert.deepEqual((await run(awaiting("z"), start(text("z")))).outcomes, committed(1));
  await assert.rejects(run(awaiting("x"), start(text("x"))), /unknown-variable/);
});

test("an input parameter of the Sub-Process, read before it stands, means the outer variable", async () => {
  const taking = region(userTask("In", `<camunda:inputParameter name="seen">\${y}</camunda:inputParameter>`)).replace("<bpmn:property", `<bpmn:extensionElements><camunda:inputOutput>
    <camunda:inputParameter name="y">\${x}</camunda:inputParameter></camunda:inputOutput></bpmn:extensionElements><bpmn:property`);
  const once = await run(definitions(`${taking}${flow("f1", "S", "B")}${flow("f3", "B", "E")}`), start(integer("x", 5)));
  assert.deepEqual([once.outcomes, once.waits], [committed(1), { In: { seen: 5 } }]);
});

/** `S → B`, whose outgoing flow `\${x == 5}` leads to the User Task `Yes` and whose default flow to `No`. */
const leaving = (subProcess: string): string => definitions(`${subProcess.replace(`<bpmn:subProcess id="B">`, `<bpmn:subProcess id="B" default="g2">`)}
  ${userTask("Yes")}${userTask("No")}${flow("f1", "S", "B")}${flow("g1", "B", "Yes", "${x == 5}")}${flow("g2", "B", "No")}${flow("f3", "Yes", "E")}${flow("f4", "No", "E")}`);

test("a condition on the Sub-Process's own outgoing flow means the outer variable, as a gateway after it does", async () => {
  const only = await run(leaving(region()), start(integer("x", 5)), complete("In"));
  assert.deepEqual([only.outcomes, Object.keys(only.waits)], [committed(2), ["Yes"]]);
  const both = await run(leaving(region()), start(integer("x", 1)), complete("In", integer("x", 5)));
  assert.deepEqual([both.outcomes, Object.keys(both.waits)], [committed(2), ["No"]]);
  const parameter = region().replace("<bpmn:property", `<bpmn:extensionElements><camunda:inputOutput><camunda:inputParameter name="y">4</camunda:inputParameter>
    </camunda:inputOutput></bpmn:extensionElements><bpmn:property`);
  const own = await run(leaving(parameter).replace("${x == 5}", "${y == 4}"), start(), complete("In"));
  assert.deepEqual([own.outcomes, Object.keys(own.waits)], [committed(2), ["Yes"]], "the Sub-Process's own input parameter stays readable");
});

test("an input parameter of the Sub-Process with its item's name sets the item, so nothing outside reads it", async () => {
  const parameter = region(userTask("In", seen)).replace("<bpmn:property", `<bpmn:extensionElements><camunda:inputOutput><camunda:inputParameter name="x">5</camunda:inputParameter>
    </camunda:inputOutput></bpmn:extensionElements><bpmn:property`);
  const program = leaving(parameter).replace("${x == 5}", "${x == '5'}");
  const inside = await run(program, start(integer("x", 1)));
  assert.deepEqual([inside.outcomes, inside.waits, inside.scopes.B], [committed(1), { In: { seen: "5" } }, { x: "5" }]);
  const written = await run(program, start(integer("x", 1)), {
    kind: "command", commandId: "set", occurrence: { processInstanceId: "I", elementId: "In", activation: 1 },
    action: { kind: "setVariables", values: [integer("x", 7)] },
  });
  assert.deepEqual(written.scopes.B, { x: 7 }, "one variable holds both, so the parameter's value is not told apart from the item's");
  // CIB would read the parameter's 5 and take the other flow (CIB-LIM-0213).
  const left = await run(program, start(integer("x", 1)), complete("In"));
  assert.deepEqual([left.outcomes, Object.keys(left.waits)], [committed(2), ["No"]]);
});

test("a name only the inside writes fails the Sub-Process's own outgoing condition until an outer variable has it", async () => {
  const failed = ["committed", "rolledBack unknown-variable"];
  const inner = complete("In", integer("x", 5));
  const stuck = await run(leaving(region()), start(), inner);
  assert.deepEqual([stuck.outcomes, Object.keys(stuck.waits)], [failed, ["In"]]);
  const outer: Json = { kind: "command", commandId: "set", processInstanceId: "I", action: { kind: "setVariables", values: [integer("x", 5)] } };
  const freed = await run(leaving(region()), start(), outer, inner);
  assert.deepEqual([freed.outcomes, Object.keys(freed.waits)], [committed(3), ["Yes"]]);
  const loop = `<bpmn:loopCardinality>2</bpmn:loopCardinality><bpmn:completionCondition xsi:type="bpmn:tFormalExpression">\${x == 5}</bpmn:completionCondition>`;
  const looped = await run(around(looping(loop).replace(`name="y">\${x}`, `name="y">0`)), start(), inner);
  assert.deepEqual([looped.outcomes, Object.keys(looped.waits)], [failed, ["In"]], "a loop's completion condition alike");
});

test("what a site outside an element reads ends at a called instance's root, though the root has the element of its Call", async () => {
  const decoded = decodeProgram(await programOf(after(userTask("Out"))));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const stimulus = stimulusFromJson(start(integer("caller", 1)));
  assert.ok(stimulus.ok, stimulus.ok ? "" : stimulus.refusal);
  const started = step(decoded.value, null, stimulus.value[1]);
  assert.ok(started.ok, JSON.stringify(started));
  const call = valuesOf(started.value.occurrences).find(({ element }) => element === "In");
  assert.ok(call !== undefined);
  const value = variablesOf(started.value.variables)[0]?.[1][0]?.[1];
  assert.ok(value !== undefined);
  // Admission refuses a called process that holds its own Call (`work.call.cycle`), so the frames are entered by hand.
  const [called, root] = calls.enterCalled(started.value, decoded.value, call, [["callee", value]],
    { key: "Called", namespace: null, version: null, versionTag: null, deployment: null, tenant: null, sourceSha256: null });
  const [entered, own] = states.enterScope(called, call.element, root, [["own", value]], null);
  assert.deepEqual(states.visibleOutside(entered, decoded.value, call.element, own).map(([name]) => name), ["own", "callee"]);
  assert.deepEqual(states.visibleOutside(started.value, decoded.value, call.element, call.scope).map(([name]) => name), ["caller"]);
});

/** `S → B → E` with the boundary Event `Border` of `B`, which `trigger` defines, to the User Task `Handle`. */
const bordered = (trigger: string): string => definitions(`${region()}<bpmn:boundaryEvent id="Border" attachedToRef="B">${trigger}</bpmn:boundaryEvent>
  ${userTask("Handle")}${flow("f1", "S", "B")}${flow("f2", "B", "E")}${flow("f3", "Border", "Handle")}${flow("f4", "Handle", "E")}`);
const borderCondition = `<bpmn:conditionalEventDefinition id="bc"><bpmn:condition xsi:type="bpmn:tFormalExpression">\${x == 5}</bpmn:condition></bpmn:conditionalEventDefinition>`;

test("a Conditional boundary Event of the Sub-Process reads the outer variable, at its begin and at every later write", async () => {
  assert.deepEqual(Object.keys((await run(bordered(borderCondition), start(integer("x", 5)))).waits), ["Handle"]);
  const written = await run(bordered(borderCondition), start(integer("x", 1)), {
    kind: "command", commandId: "set", processInstanceId: "I", action: { kind: "setVariables", values: [integer("x", 5)] },
  });
  assert.deepEqual([written.outcomes, Object.keys(written.waits)], [committed(2), ["Handle"]]);
  const inside: Json = { kind: "command", commandId: "set", occurrence: { processInstanceId: "I", elementId: "In", activation: 1 },
    action: { kind: "setVariables", values: [integer("x", 5)] } };
  assert.deepEqual(Object.keys((await run(bordered(borderCondition), start(integer("x", 1)), inside)).waits).sort(), ["Border", "In"]);
  const standing = bordered(borderCondition).replace(`attachedToRef="B"`, `attachedToRef="B" cancelActivity="false"`);
  const once = await run(standing, start(integer("x", 5)));
  assert.deepEqual([once.outcomes, Object.keys(once.waits).sort()], [committed(1), ["Border", "Handle", "In"]]);
  const twice = await run(standing, start(integer("x", 5)), inside, complete("Handle"));
  assert.deepEqual([twice.outcomes, Object.keys(twice.waits).sort()], [committed(3), ["Border", "In"]], "a write of the item is none of the outer variable");
});

test("a Timer boundary Event of the Sub-Process takes its duration from the outer variable", async () => {
  const timer = `<bpmn:timerEventDefinition id="bt"><bpmn:timeDuration xsi:type="bpmn:tFormalExpression">\${x}</bpmn:timeDuration></bpmn:timerEventDefinition>`;
  const ran = await run(bordered(timer), start({ name: "x", value: { kind: "string", value: "PT5M" } }));
  assert.deepEqual([ran.outcomes, Object.keys(ran.waits).sort()], [committed(1), ["Border", "In"]]);
});

/** `region` as a Multi-Instance Sub-Process of `loop` in `mode`, whose input parameter `y` reads `x`. */
const looping = (loop: string, mode = `isSequential="true"`): string => region(userTask("In", `<camunda:inputParameter name="seen">\${y}</camunda:inputParameter>`))
  .replace(`<bpmn:property id="x" />`, `<bpmn:extensionElements><camunda:inputOutput><camunda:inputParameter name="y">\${x}</camunda:inputParameter>
    </camunda:inputOutput></bpmn:extensionElements><bpmn:property id="x" /><bpmn:multiInstanceLoopCharacteristics ${mode}>${loop}</bpmn:multiInstanceLoopCharacteristics>`);
const around = (subProcess: string): string => definitions(`${subProcess}${userTask("Out")}${flow("f1", "S", "B")}${flow("f2", "B", "Out")}${flow("f3", "Out", "E")}`);

test("an input parameter of a Multi-Instance Sub-Process means the outer variable", async () => {
  const ran = await run(around(looping("<bpmn:loopCardinality>2</bpmn:loopCardinality>")), start(integer("x", 5)));
  assert.deepEqual([ran.outcomes, ran.waits], [committed(1), { In: { seen: 5 } }]);
});

test("a completion condition of a Multi-Instance Sub-Process means the outer variable: the ended instance's item is gone", async () => {
  const until = (condition: string): string => around(looping(`<bpmn:loopCardinality>2</bpmn:loopCardinality>
    <bpmn:completionCondition xsi:type="bpmn:tFormalExpression">${condition}</bpmn:completionCondition>`));
  const outer = await run(until("${x == 5}"), start(integer("x", 5)), complete("In"));
  assert.deepEqual([outer.outcomes, Object.keys(outer.waits)], [committed(2), ["Out"]]);
  const inner = await run(until("${x == 5}"), start(integer("x", 1)), complete("In", integer("x", 5)));
  assert.deepEqual([inner.outcomes, Object.keys(inner.waits)], [committed(2), ["In"]]);
  const counted = await run(until("${nrOfCompletedInstances == 1}"), start(integer("x", 1)), complete("In"));
  assert.deepEqual([counted.outcomes, Object.keys(counted.waits)], [committed(2), ["Out"]], "the loop's counters stay readable");
});

test("a loop counts an outer collection variable that has the name of an item it is no reference to", async () => {
  const list = { name: "x", value: { kind: "stringList", value: ["a", "b"] } };
  const outside = `<bpmn:userTask id="Out"><bpmn:multiInstanceLoopCharacteristics camunda:collection="x" camunda:elementVariable="one" /></bpmn:userTask>`;
  const task = await run(before(outside), start(list));
  assert.deepEqual([task.outcomes, Object.keys(task.waits)], [committed(1), ["Out"]]);
  const own = around(looping("", `isSequential="true" camunda:collection="\${x}" camunda:elementVariable="one"`)
    .replace("\${y}", "\${one}").replace(`name="y">\${x}`, `name="y">0`));
  const first = await run(own, start(list));
  assert.deepEqual([first.outcomes, first.waits], [committed(1), { In: { seen: "a" } }]);
  const second = await run(own, start(list), complete("In", { name: "x", value: { kind: "string", value: "inner" } }));
  assert.deepEqual([second.outcomes, second.waits], [committed(2), { In: { seen: "b" } }]);
});
