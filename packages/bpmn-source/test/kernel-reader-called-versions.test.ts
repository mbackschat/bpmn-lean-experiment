/**
 * The program a deployment registers with (PC-SCOPE-03): its own document's, plus one copy of each process its Calls
 * reach in other deployments, taken from the programs those registered with. `packages/differential` holds that the
 * kernel binds in it what it binds in the program that carries every version.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { CallBindingKind, UnboundCause, boundCalls, callAt, kernelProfileOptions, openCalls, programWithCalled, readKernelProgram } from "@bpmn-lean/bpmn-source";
import type { BoundProgram, KernelJson, KernelRead, RegisteredProgram } from "@bpmn-lean/bpmn-source";

type Json = Record<string, any>;

/** A Call's text is the key. The standards reading, with no relation selected, takes it as a QName. */
const cibKey = ["CIB-EXT-0045"];

const definitions = (body: string, namespace = "urn:a"): string => `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn"
  xmlns:a="urn:a" xmlns:b="urn:b" id="D" targetNamespace="${namespace}">${body}</bpmn:definitions>`;
const task = (key: string, id = "Work"): string => `<bpmn:process id="${key}" isExecutable="true"><bpmn:task id="${id}"/></bpmn:process>`;
const calling = (key: string, ...called: readonly string[]): string => `<bpmn:process id="${key}" isExecutable="true">
  ${called.map((target, index) => `<bpmn:callActivity id="Call${String(index + 1)}" ${target.includes("=") ? target : `calledElement="${target}"`}/>`).join("")}
</bpmn:process>`;

async function read(xml: string, relations: readonly string[] = cibKey): Promise<KernelJson> {
  const result: KernelRead = await readKernelProgram({
    bytes: new TextEncoder().encode(xml), overlay: null, profile: "any-profile", limits: { maxBytes: 1 << 20, parserDeadlineMs: 2_000 },
  }, kernelProfileOptions([...relations]));
  assert.equal(result.kind, "read", JSON.stringify(result));
  return (result as Extract<KernelRead, { kind: "read" }>).program;
}

const registered = (deploymentId: number, program: KernelJson, ...versions: (readonly [string, number])[]): RegisteredProgram =>
  ({ deploymentId, versions, program });
const bound = (answer: BoundProgram): Json => {
  assert.ok("program" in answer, JSON.stringify(answer));
  return answer.program as Json;
};
const carried = (program: Json): string[] => program["processes"].map(({ definition }: Json) =>
  `${String(definition.key)} ${String(definition.version)} of ${String(definition.deployment)}`);
const elementIds = (program: Json): string[] => program["elements"].map((entry: Json) => (Object.values(entry)[0] as Json)["header"].id);

test("a program's open Calls name the processes its own document does not declare, each once per element", async () => {
  const program = await read(definitions(calling("Order", "Check", "Own", "Order", "Score") + task("Own")));
  assert.deepEqual(openCalls(program).map(({ element, key, binding }) => [element, key, binding]),
    [["Call1", "Check", CallBindingKind.Latest], ["Call4", "Score", CallBindingKind.Latest]]);
  assert.deepEqual(openCalls(await read(definitions(task("Check")))), []);
});

test("under QName resolution a process of the document in another namespace leaves its Call open", async () => {
  const xml = definitions(calling("Order", "b:Own") + task("Own"));
  assert.deepEqual(openCalls(await read(xml, [])), [{ element: "Call1", key: "Own", namespace: "urn:b", binding: CallBindingKind.Latest, fixed: null }]);
  assert.deepEqual(openCalls(await read(definitions(calling("Order", "a:Own") + task("Own")), [])), []);
});

test("the caller is stamped with its number and versions, and carries the called process of the registered program", async () => {
  const order = await read(definitions(calling("Order", "Check") + task("Own")));
  const program = bound(programWithCalled(order, { deploymentId: 7, versions: [["Order", 3], ["Own", 2]] },
    [registered(4, await read(definitions(task("Check"))), ["Check", 2])]));
  assert.equal(program["identity"].deployment, 7);
  assert.deepEqual(carried(program), ["Own 2 of 7", "Check 2 of 4"]);
  assert.deepEqual(elementIds(program), ["Call1", "Work", "Work@4"]);
});

test("a chain takes the copies its called process registered with as they are, however new their processes are now", async () => {
  const check = bound(programWithCalled(await read(definitions(calling("Check", "Score"))), { deploymentId: 2, versions: [["Check", 1]] },
    [registered(1, await read(definitions(task("Score"))), ["Score", 1])]));
  const program = bound(programWithCalled(await read(definitions(calling("Order", "Check", "Score"))), { deploymentId: 4, versions: [["Order", 1]] },
    [registered(2, check, ["Check", 1]), registered(3, await read(definitions(task("Score"))), ["Score", 2])]));
  assert.deepEqual(carried(program), ["Check 1 of 2", "Score 1 of 1", "Score 2 of 3"]);
  assert.deepEqual(elementIds(program), ["Call1", "Call2", "Call1@2", "Work@1", "Work@3"]);
});

test("a process that two called processes carry is carried once", async () => {
  const score = registered(1, await read(definitions(task("Score"))), ["Score", 1]);
  const check = bound(programWithCalled(await read(definitions(calling("Check", "Score"))), { deploymentId: 2, versions: [["Check", 1]] }, [score]));
  const bill = bound(programWithCalled(await read(definitions(calling("Bill", "Score"))), { deploymentId: 3, versions: [["Bill", 1]] }, [score]));
  const program = bound(programWithCalled(await read(definitions(calling("Order", "Check", "Bill", "Score"))), { deploymentId: 4, versions: [["Order", 1]] },
    [registered(2, check, ["Check", 1]), registered(3, bill, ["Bill", 1]), score]));
  assert.deepEqual(carried(program), ["Bill 1 of 3", "Check 1 of 2", "Score 1 of 1"]);
  assert.equal(new Set(elementIds(program)).size, elementIds(program).length);
});

test("a called process brings the processes of its own document that it calls, and no other", async () => {
  const file = await read(definitions(calling("Check", "Inner") + task("Inner") + task("Aside", "Other")));
  const program = bound(programWithCalled(await read(definitions(calling("Order", "Check"))), { deploymentId: 9, versions: [["Order", 1]] },
    [registered(5, file, ["Check", 1], ["Inner", 4], ["Aside", 1])]));
  assert.deepEqual(carried(program), ["Check 1 of 5", "Inner 4 of 5"]);
});

test("of a process that a registered program carries in two versions, a process takes the one its Call was bound to and no other", async () => {
  const [first, second] = [registered(1, await read(definitions(task("Check"))), ["Check", 1]), registered(3, await read(definitions(task("Check"))), ["Check", 2])];
  const order = registered(2, bound(programWithCalled(await read(definitions(calling("Order", "Check"))), { deploymentId: 2, versions: [["Order", 1]] }, [first])), ["Order", 1]);
  const file = await read(definitions(calling("Shop", "Order", "Check") + calling("Side", "Check").replace("Call1", "Call3")));
  const shop = registered(4, bound(programWithCalled(file, { deploymentId: 4, versions: [["Shop", 1], ["Side", 1]] }, [order, second])), ["Shop", 1], ["Side", 1]);
  assert.deepEqual(carried(shop.program as Json), ["Side 1 of 4", "Check 1 of 1", "Check 2 of 3", "Order 1 of 2"]);
  const calls = async (key: string) => carried(bound(programWithCalled(await read(definitions(calling("Top", key))), { deploymentId: 5, versions: [["Top", 1]] }, [shop])));
  assert.deepEqual(await calls("Side"), ["Check 2 of 3", "Side 1 of 4"]);
  // The copy of the older caller keeps the version it was deployed with.
  assert.deepEqual(await calls("Shop"), ["Check 1 of 1", "Check 2 of 3", "Order 1 of 2", "Shop 1 of 4"]);
});

test("a second process of a registered document is called as its first is", async () => {
  const file = await read(definitions(calling("Check", "Inner") + task("Inner")));
  const program = bound(programWithCalled(await read(definitions(calling("Order", "Inner"))), { deploymentId: 9, versions: [["Order", 1]] },
    [registered(5, file, ["Check", 1], ["Inner", 4])]));
  assert.deepEqual(carried(program), ["Inner 4 of 5"]);
});

const causes = (answer: BoundProgram): unknown => "unbound" in answer ? answer.unbound.map((each) => [each.cause, "found" in each ? each.found : null]) : answer;

test("a Call that finds no registered process is unbound for want of it", async () => {
  const answer = programWithCalled(await read(definitions(calling("Order", "Check"))), { deploymentId: 2, versions: [["Order", 1]] }, []);
  assert.deepEqual(answer, { unbound: [{ cause: UnboundCause.Missing, call: { element: "Call1", key: "Check", namespace: null, binding: CallBindingKind.Latest, fixed: null }, found: null }] });
});

test("every process that no registered one stands for is told, each once, and a lost one apart from one never deployed", async () => {
  const check = registered(1, await read(definitions(task("Check"))), ["Check", 1]);
  const answer = programWithCalled(await read(definitions(calling("Order", "Missing", "Check", "Gone", "Missing"))), { deploymentId: 2, versions: [["Order", 1]] }, [check], ["Gone"]);
  assert.ok("unbound" in answer);
  assert.deepEqual(answer.unbound.map(({ cause, call }) => [cause, call.element, call.key]), [[UnboundCause.Missing, "Call1", "Missing"], [UnboundCause.Lost, "Call3", "Gone"]]);
});

test("a Call bound by version, tag or deployment is unbound, whatever is registered", async () => {
  const check = registered(1, await read(definitions(task("Check"))), ["Check", 1]);
  for (const [binding, value] of [[CallBindingKind.Version, `camunda:calledElementVersion="1"`], [CallBindingKind.Deployment, ""],
    [CallBindingKind.VersionTag, `camunda:calledElementVersionTag="t"`]] as const) {
    const answer = programWithCalled(await read(definitions(calling("Order", `calledElement="Check" camunda:calledElementBinding="${binding}" ${value}`))),
      { deploymentId: 2, versions: [["Order", 1]] }, [check]);
    assert.ok("unbound" in answer, binding);
    assert.deepEqual(answer.unbound.map(({ cause, call }) => [cause, call.binding]), [[UnboundCause.Binding, binding]], binding);
  }
});

test("the newest process of a key in another namespace is no substitute for an older one in the Call's", async () => {
  const newer = registered(3, await read(definitions(task("Check"), "urn:b"), []), ["Check", 2]);
  const answer = programWithCalled(await read(definitions(calling("Order", "a:Check")), []), { deploymentId: 4, versions: [["Order", 1]] }, [newer]);
  assert.deepEqual(causes(answer), [[UnboundCause.Namespace, { deploymentId: 3, version: 2, namespace: "urn:b" }]]);
});

test("a called process registered under other options is unbound, though its profile has the caller's name", async () => {
  const order = await read(definitions(calling("Order", "Check")));
  const answer = programWithCalled(order, { deploymentId: 2, versions: [["Order", 1]] },
    [registered(1, await read(definitions(task("Check")), [...cibKey, "CIB-LIM-0022"]), ["Check", 1])]);
  assert.deepEqual(causes(answer), [[UnboundCause.Options, { deploymentId: 1, version: 1, namespace: "urn:a" }]]);
});

const waiting = (key: string, name: string, rest = ""): string => `<bpmn:message id="Message_1" name="${name}"/>
  <bpmn:process id="${key}" isExecutable="true"><bpmn:intermediateCatchEvent id="Wait"><bpmn:messageEventDefinition messageRef="Message_1"/></bpmn:intermediateCatchEvent>${rest}</bpmn:process>`;
const callCheck = `<bpmn:callActivity id="Call" calledElement="Check"/>`;

test("a Message id that stands for another Message in the called process is refused, by its name where names address", async () => {
  const relations = [...cibKey, "CIB-LIM-0022"];
  const as = { deploymentId: 2, versions: [["Order", 1]] } as const;
  const check = registered(1, await read(definitions(waiting("Check", "Paid")), relations), ["Check", 1]);
  const answer = programWithCalled(await read(definitions(waiting("Order", "Cancelled", callCheck)), relations), as, [check]);
  assert.deepEqual(answer, { unbound: [{ cause: UnboundCause.Message, call: { element: "Call", key: "Check", namespace: null, binding: CallBindingKind.Latest, fixed: null },
    messageId: "Message_1", held: { name: "Cancelled", process: null, through: [] },
    met: { name: "Paid", process: { key: "Check", version: 1, deploymentId: 1 }, through: [] } }] });
  // The same file saved under two names: one Message, whichever process waits for it.
  assert.deepEqual(carried(bound(programWithCalled(await read(definitions(waiting("Order", "Paid", callCheck)), relations), as, [check]))), ["Check 1 of 1"]);
});

test("a Message id whose Message was renamed between two versions of a process names both, and through which process each is reached", async () => {
  const relations = [...cibKey, "CIB-LIM-0022"];
  const model = (body: string) => read(definitions(body), relations);
  const paid = registered(1, await model(waiting("Check", "Paid")), ["Check", 1]);
  const bill = registered(2, bound(programWithCalled(await model(calling("Bill", "Check")), { deploymentId: 2, versions: [["Bill", 1]] }, [paid])), ["Bill", 1]);
  const order = registered(3, bound(programWithCalled(await model(calling("Order", "Bill")), { deploymentId: 3, versions: [["Order", 1]] }, [bill])), ["Order", 1]);
  const settled = registered(4, await model(waiting("Check", "Settled")), ["Check", 2]);
  const older = { name: "Paid", process: { key: "Check", version: 1, deploymentId: 1 }, through: ["Bill", "Order"] };
  const newer = { name: "Settled", process: { key: "Check", version: 2, deploymentId: 4 }, through: [] };
  for (const [first, last, held, met] of [["Order", "Check", older, newer], ["Check", "Order", newer, older]] as const) {
    const answer = programWithCalled(await model(calling("Shop", first, last)), { deploymentId: 5, versions: [["Shop", 1]] }, [order, settled]);
    assert.ok("unbound" in answer);
    const [clash] = answer.unbound;
    assert.ok(clash.cause === UnboundCause.Message);
    assert.deepEqual([clash.messageId, clash.held, clash.met], ["Message_1", held, met]);
  }
});

test("where a Message is its QName, one of the same id and name in another namespace is another Message", async () => {
  const check = registered(1, await read(definitions(waiting("Check", "Paid"), "urn:b"), []), ["Check", 1]);
  const answer = programWithCalled(await read(definitions(waiting("Order", "Paid", `<bpmn:callActivity id="Call" calledElement="b:Check"/>`)), []),
    { deploymentId: 2, versions: [["Order", 1]] }, [check]);
  assert.deepEqual(causes(answer), [[UnboundCause.Message, null]]);
});

test("the list of relations and the order of an object's names make no other options", async () => {
  const check = await read(definitions(task("Check"))) as Json;
  const reversed = (value: any): any => Array.isArray(value) ? value.map(reversed) : value !== null && typeof value === "object"
    ? Object.fromEntries(Object.entries(value).reverse().map(([name, entry]) => [name, reversed(entry)])) : value;
  const stored = reversed({ ...check, options: { ...check["options"], relations: ["CIB-AGR-0001"] } }) as KernelJson;
  assert.deepEqual(carried(bound(programWithCalled(await read(definitions(calling("Order", "Check"))), { deploymentId: 2, versions: [["Order", 1]] },
    [registered(1, stored, ["Check", 1])]))), ["Check 1 of 1"]);
});

test("what it was given is left as it was", async () => {
  const [order, check] = [await read(definitions(calling("Order", "Check"))), await read(definitions(task("Check")))];
  const before = structuredClone([order, check]);
  programWithCalled(order, { deploymentId: 2, versions: [["Order", 1]] }, [registered(1, check, ["Check", 1])]);
  assert.deepEqual([order, check], before);
});

test("a registered program tells which version each Call reached, those of its copies too, by the identifiers their authors wrote", async () => {
  const score = await read(definitions(task("Score")));
  const checkFile = await read(definitions(calling("Check", "Score")));
  const as = { deploymentId: 2, versions: [["Check", 2]] } as const;
  const check = registered(2, bound(programWithCalled(checkFile, as, [registered(1, score, ["Score", 1])])) as KernelJson, ["Check", 2]);
  const newer = registered(3, score, ["Score", 2]);
  const order = await read(definitions(calling("Order", "Check", "Own", "Score") + calling("Own", "Score").replace("Call1", "Inner")));
  const versions = [["Order", 4], ["Own", 1]] as const;
  const program = bound(programWithCalled(order, { deploymentId: 5, versions }, [check, newer]));
  assert.deepEqual(boundCalls(registered(5, program as KernelJson, ...versions)).map(({ caller, element, called }) =>
    `${caller.key} ${String(caller.version)} ${element} ${called.key} ${String(called.version)} of ${String(called.deploymentId)}`),
  ["Order 4 Call1 Check 2 of 2", "Order 4 Call2 Own 1 of 5", "Order 4 Call3 Score 2 of 3", "Own 1 Inner Score 2 of 3", "Check 2 Call1 Score 1 of 1"]);
  assert.deepEqual(boundCalls(registered(1, score, ["Score", 1])), []);
});

test("the way through a neighbour in the called file is told, marked as a Call within one file", async () => {
  const score = registered(1, await read(definitions(task("Score"))), ["Score", 1]);
  const credit = bound(programWithCalled(await read(definitions(calling("P", "Q") + calling("Q", "Score").replace("Call1", "Inner"))), { deploymentId: 2, versions: [["P", 1], ["Q", 1]] }, [score]));
  const told = (each: RegisteredProgram) => boundCalls(each).map(({ caller, called, within }) => `${caller.key} ${within ? "has" : "calls"} ${called.key} ${String(called.version)}`);
  const file = registered(2, credit as KernelJson, ["P", 1], ["Q", 1]);
  assert.deepEqual(told(file), ["P has Q 1", "Q calls Score 1"]);
  const shop = bound(programWithCalled(await read(definitions(calling("Shop", "P"))), { deploymentId: 3, versions: [["Shop", 1]] }, [file]));
  assert.deepEqual(told(registered(3, shop as KernelJson, ["Shop", 1])).sort(), ["P has Q 1", "Q calls Score 1", "Shop calls P 1"]);
});

test("a registered Call is told by whatever binding it has", async () => {
  const called = `<bpmn:process id="Own" isExecutable="true" camunda:versionTag="stable"><bpmn:task id="Own_T"/></bpmn:process>`;
  for (const [binding, isBound] of [["", true], [`camunda:calledElementBinding="deployment"`, true],
    [`camunda:calledElementBinding="version" camunda:calledElementVersion="4"`, true], [`camunda:calledElementBinding="version" camunda:calledElementVersion="3"`, false],
    [`camunda:calledElementBinding="versionTag" camunda:calledElementVersionTag="stable"`, true],
    [`camunda:calledElementBinding="versionTag" camunda:calledElementVersionTag="other"`, false]] as const) {
    const program = await read(definitions(calling("Order", `calledElement="Own" ${binding}`) + called));
    assert.deepEqual(boundCalls(registered(1, program, ["Order", 1], ["Own", 4])).map((call) => [call.called.key, call.called.version]), isBound ? [["Own", 4]] : [], binding);
  }
});

test("a Call tells the version or tag its binding writes out", async () => {
  const file = (binding: string) => read(definitions(calling("Order", `calledElement="Check" ${binding}`)));
  assert.equal(callAt(await file(`camunda:calledElementBinding="version" camunda:calledElementVersion="2"`), "Call1")?.fixed, "2");
  assert.equal(openCalls(await file(`camunda:calledElementBinding="versionTag" camunda:calledElementVersionTag="stable"`))[0]?.fixed, "stable");
  assert.equal(callAt(await file(""), "Call1")?.fixed, null);
  assert.equal(callAt(await file(""), "Nothing"), null);
});
