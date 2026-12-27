/**
 * The data arrows modelling tools draw at an Activity without an `ioSpecification`, each relation read alone. CIB-LIM-0202:
 * one into a User Task, whose bare `bpmn:property` the reader carries without a write; CIB-LIM-0204: one into another
 * Activity, whose Property leaves the program with it; CIB-LIM-0203: one out of an Activity, without a source. The reader
 * drops each arrow of the exact form before anything reads it and reports it. Every other form, every other element and
 * every profile without the relation keeps its refusal: `reader.unknownProperty` for a Property, and for an arrow out the
 * unsourced association that admission refuses (`data.associationSources`).
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { kernelProfileOptions, readKernelProgram } from "@bpmn-lean/bpmn-source";
import type { KernelRead } from "@bpmn-lean/bpmn-source";

type Json = any;
type Accepted = Extract<KernelRead, { kind: "read" }>;

const relation = "CIB-LIM-0202";

/** A process holding `body` and the Data Object `O` with its Reference `R`, then `artifacts`; `roots` stand before it. */
const model = (body: string, roots = "", artifacts = ""): string => `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn"
  xmlns:c="http://camunda.org/schema/1.0/bpmn" xmlns:activiti="http://activiti.org/bpmn" xmlns:x="urn:x"
  xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance" id="D" targetNamespace="urn:t">
${roots}<bpmn:process id="P" isExecutable="true">${body}<bpmn:dataObject id="O" name="request"/>
<bpmn:dataObjectReference id="R" name="request" dataObjectRef="O"/>${artifacts}</bpmn:process></bpmn:definitions>`;

const read = (xml: string, relations: readonly string[] = [relation]): Promise<KernelRead> => readKernelProgram({
  bytes: new TextEncoder().encode(xml), overlay: null, profile: "drawn-data", limits: { maxBytes: 1 << 20, parserDeadlineMs: 2_000 },
}, kernelProfileOptions(relations));

async function accepted(xml: string): Promise<Accepted> {
  const result = await read(xml);
  assert.equal(result.kind, "read", JSON.stringify(result));
  return result as Accepted;
}

const placeholder = `<bpmn:property id="Prop" name="__targetRef_placeholder"/>`;
const arrow = (id: string, source = "R", target = "Prop", more = ""): string =>
  `<bpmn:dataInputAssociation id="${id}"><bpmn:sourceRef>${source}</bpmn:sourceRef><bpmn:targetRef>${target}</bpmn:targetRef>${more}</bpmn:dataInputAssociation>`;
const task = (content: string, type = "userTask"): string => `<bpmn:${type} id="T">${content}</bpmn:${type}>`;

const activityOf = (read: Accepted, id = "T"): Json => (read.program as Json).elements
  .map((element: Json) => element.activity).find((activity: Json) => activity?.header.id === id).payload;

test("a bare property on a User Task is carried without a write, with and without a name", async () => {
  for (const [property, name] of [[placeholder, "__targetRef_placeholder"], [`<bpmn:property id="Prop"/>`, null]] as const) {
    const result = await accepted(model(task(property)));
    assert.deepEqual(activityOf(result).work.user.payload.properties, [{ id: "Prop", name, write: null }]);
    assert.deepEqual(result.notices, []);
  }
  assert.deepEqual((await accepted(model(task("")))).notices, []);
});

test("a drawn arrow leaves no mapping and no declaration of its source, and one notice that names the source", async () => {
  const bare = await accepted(model(task(placeholder)));
  const store = `<bpmn:dataStore id="DS" name="ledger"/>`;
  const drawn: Array<[string, string, string[]]> = [
    [task(placeholder + arrow("A")), "", ["R"]],
    [task(placeholder + arrow("A").replace(` id="A"`, "")), "", ["R"]],
    [task(placeholder + arrow("B") + arrow("A", "O") + arrow("C")), "", ["R", "O", "R"]],
    [`${task(placeholder + arrow("A", "SR"))}<bpmn:dataStoreReference id="SR" dataStoreRef="DS"/>`, store, ["SR"]],
    [`${task(placeholder + arrow("A", "SR"))}<bpmn:dataStoreReference id="SR"/>`, "", ["SR"]],
    [task(placeholder + arrow("A", "DS")), store, ["DS"]],
  ];
  for (const [body, roots, sources] of drawn) {
    const result = await accepted(model(body, roots));
    assert.deepEqual(activityOf(result), activityOf(bare), body);
    assert.deepEqual((result.program as Json).declarations, (bare.program as Json).declarations, body);
    assert.deepEqual(result.notices, sources.map((detail) => ({ code: "reader.dataArrowIgnored", element: "T", detail })), body);
  }
});

test("a drawn arrow inside a Sub-Process may start at an item of any Scope around it, and an arrow out of the task is kept", async () => {
  const inner = `<bpmn:property id="Own"/>${task(placeholder + arrow("A") + arrow("B", "Own") + arrow("C", "Kept"))}`;
  const nested = await accepted(model(`<bpmn:property id="Kept"/><bpmn:subProcess id="Sub">${inner}</bpmn:subProcess>`));
  assert.deepEqual(nested.notices.map(({ detail }) => detail), ["R", "Own", "Kept"]);
  const both = await accepted(model(task(`${placeholder}${arrow("A")}<bpmn:dataOutputAssociation id="Out"><bpmn:targetRef>R</bpmn:targetRef></bpmn:dataOutputAssociation>`)));
  assert.deepEqual([activityOf(both).envelope.inputs, activityOf(both).envelope.outputs.map(({ target }: Json) => target)], [[], ["O"]]);
});

const loop = (attributes: string, content = ""): string =>
  `<bpmn:multiInstanceLoopCharacteristics ${attributes}>${content}</bpmn:multiInstanceLoopCharacteristics>`;

test("a drawn arrow is no collection and no item of the task's loop", async () => {
  const looping = (inputs: string): string => model(task(`${inputs}${loop(`camunda:collection="items" camunda:elementVariable="item"`)}`));
  const [drawn, bare] = [await accepted(looping(placeholder + arrow("A"))), await accepted(looping(placeholder))];
  assert.deepEqual(activityOf(drawn), activityOf(bare));
  assert.deepEqual(activityOf(drawn).envelope.multiInstance.associations, []);
});

const expression = `<bpmn:transformation xsi:type="bpmn:tFormalExpression">x</bpmn:transformation>`;
const io = `<bpmn:ioSpecification id="IO"><bpmn:inputSet id="IS"/><bpmn:outputSet id="OS"/></bpmn:ioSpecification>`;
const attributed = (attributes: string): string => `<bpmn:property id="Prop" name="p" ${attributes}/>`;
const containing = (content: string): string => `<bpmn:property id="Prop" name="p">${content}</bpmn:property>`;

/** Each form as the content of the User Task `T`, or a whole process body holding it, with its roots. */
const refused: ReadonlyArray<Readonly<{ description: string; content?: string; body?: string; roots?: string; artifacts?: string }>> = [
  { description: "a property without an id", content: `<bpmn:property name="p"/>` },
  { description: "a property with an itemSubjectRef", content: attributed(`itemSubjectRef="Item"`), roots: `<bpmn:itemDefinition id="Item"/>` },
  { description: "a property with a dataState", content: containing(`<bpmn:dataState id="State"/>`) },
  { description: "a property with documentation", content: containing(`<bpmn:documentation>why</bpmn:documentation>`) },
  { description: "a property with extension elements", content: containing(`<bpmn:extensionElements><x:y/></bpmn:extensionElements>`) },
  { description: "a property with an attribute of another namespace", content: attributed(`x:y="1"`) },
  ...["src", "srcExpr", "dst", "dstExpr", "link", "linkExpr", "type"].map((name) =>
    ({ description: `a property with camunda:${name}`, content: attributed(`camunda:${name}="v"`) })),
  { description: "a property with camunda:src under another prefix", content: attributed(`c:src="v"`) },
  { description: "a property with activiti:src", content: attributed(`activiti:src="v"`) },
  { description: "one bare property beside one that writes", content: `${placeholder}<bpmn:property id="Q" camunda:src="v"/>` },
  { description: "an arrow without a source", content: `${placeholder}<bpmn:dataInputAssociation id="A"><bpmn:targetRef>Prop</bpmn:targetRef></bpmn:dataInputAssociation>` },
  { description: "an arrow with two sources", content: placeholder + arrow("A").replace("<bpmn:targetRef>", "<bpmn:sourceRef>O</bpmn:sourceRef><bpmn:targetRef>") },
  { description: "an arrow with a transformation", content: placeholder + arrow("A", "R", "Prop", expression) },
  { description: "an arrow with an assignment", content: placeholder + arrow("A", "R", "Prop",
    `<bpmn:assignment id="As"><bpmn:from xsi:type="bpmn:tFormalExpression">a</bpmn:from><bpmn:to xsi:type="bpmn:tFormalExpression">b</bpmn:to></bpmn:assignment>`) },
  { description: "an arrow with an attribute of another namespace", content: placeholder + arrow("A").replace(` id="A"`, ` id="A" x:y="1"`) },
  { description: "one exact arrow beside one into another item", content: placeholder + arrow("A") + arrow("B", "R", "O") },
  { description: "an arrow from an item of a Sub-Process beside the task",
    body: `${task(placeholder + arrow("A", "Inner"))}<bpmn:subProcess id="Sub"><bpmn:dataObject id="Inner"/></bpmn:subProcess>` },
  { description: "an arrow from a Data Store Reference of a Sub-Process beside the task",
    body: `${task(placeholder + arrow("A", "SR"))}<bpmn:subProcess id="Sub"><bpmn:dataStoreReference id="SR"/></bpmn:subProcess>` },
  { description: "an arrow from a reference bound to no Data Object",
    body: `${task(placeholder + arrow("A", "Loose"))}<bpmn:dataObjectReference id="Loose"/>` },
  { description: "an arrow from the property itself", content: placeholder + arrow("A", "Prop") },
  { description: "a property an output association reads", content: `${placeholder}<bpmn:dataOutputAssociation id="Out"><bpmn:sourceRef>Prop</bpmn:sourceRef><bpmn:targetRef>R</bpmn:targetRef></bpmn:dataOutputAssociation>` },
  { description: "a property an arrow of another task enters", body: `${task(placeholder)}<bpmn:userTask id="U">${arrow("A")}</bpmn:userTask>` },
  { description: "a property an Association names", content: placeholder,
    artifacts: `<bpmn:textAnnotation id="Note"/><bpmn:association id="As" sourceRef="Prop" targetRef="Note"/>` },
  { description: "an ioSpecification beside the property", content: io + placeholder },
  { description: "a property its loop reads as its collection", content: placeholder + arrow("A") + loop("", `<bpmn:loopDataInputRef>Prop</bpmn:loopDataInputRef>`) },
  { description: "an arrow from the item of the task's loop", content: placeholder + arrow("A", "Each") + loop(`camunda:collection="items"`, `<bpmn:inputDataItem id="Each"/>`) },
];

for (const { description, content = "", body = task(content), roots, artifacts } of refused) {
  test(`${description} keeps reader.unknownProperty`, async () => {
    const result = await read(model(body, roots, artifacts));
    assert.deepEqual([result.kind, result.kind === "refused" ? [result.code, result.element, result.evidence] : null],
      ["refused", ["reader.unknownProperty", "T", "bpmn:UserTask.properties"]], JSON.stringify(result));
  });
}

test("every other Activity type refuses the form a User Task may carry", async () => {
  for (const type of ["task", "manualTask", "serviceTask", "sendTask", "receiveTask", "scriptTask", "businessRuleTask", "callActivity"]) {
    const result = await read(model(task(placeholder + arrow("A"), type)));
    assert.equal(result.kind === "refused" ? result.code : result.kind, "reader.unknownProperty", type);
  }
});

test("a profile without the relation refuses every property on a task", async () => {
  for (const content of [placeholder, placeholder + arrow("A"), ...refused.flatMap((row) => row.content ?? [])]) {
    const result = await read(model(task(content), `<bpmn:itemDefinition id="Item"/>`), []);
    assert.equal(result.kind === "refused" ? result.code : result.kind, "reader.unknownProperty", content);
  }
});

const [outputRelation, inputRelation] = ["CIB-LIM-0203", "CIB-LIM-0204"];
const outArrow = (target = "R", id = "Out", more = ""): string =>
  `<bpmn:dataOutputAssociation id="${id}">${more}<bpmn:targetRef>${target}</bpmn:targetRef></bpmn:dataOutputAssociation>`;

async function acceptedUnder(relations: readonly string[], xml: string): Promise<Accepted> {
  const result = await read(xml, relations);
  assert.equal(result.kind, "read", JSON.stringify(result));
  return result as Accepted;
}

/** The Activity kinds an ignored arrow may leave; an ignored one enters these and the Receive Task, the User Task aside. */
const outputKinds = ["userTask", "serviceTask", "sendTask", "businessRuleTask", "scriptTask", "manualTask", "task", "callActivity"];
const inputKinds = [...outputKinds.filter((kind) => kind !== "userTask"), "receiveTask"];

const program = ({ program: { options, identity, ...rest } }: Json): Json => rest;
const outputNotice = (detail: string, element = "T"): Json => ({ code: "reader.outputArrowIgnored", element, detail });

test("an arrow out of an Activity leaves the program it would have without it, and one notice that names the target", async () => {
  const store = `<bpmn:dataStore id="DS" name="ledger"/>`;
  const reference = `<bpmn:dataStoreReference id="SR" dataStoreRef="DS"/>`;
  for (const kind of outputKinds) {
    const bare = await acceptedUnder([outputRelation], model(task("", kind) + reference, store));
    for (const [arrows, targets] of [
      [outArrow(), ["R"]], [outArrow().replace(` id="Out"`, ""), ["R"]], [outArrow("O") + outArrow("SR", "B") + outArrow("DS", "A"), ["O", "SR", "DS"]],
    ] as const) {
      const drawn = await acceptedUnder([outputRelation], model(task(arrows, kind) + reference, store));
      assert.deepEqual(program(drawn), program(bare), kind);
      assert.deepEqual(drawn.notices, targets.map((target) => outputNotice(target)), kind);
    }
  }
});

test("an arrow out of a looping Activity is neither its loop's output nor its collection", async () => {
  const looping = (outputs: string): string => model(task(`${outputs}${loop(`camunda:collection="items" camunda:elementVariable="item"`)}`));
  assert.deepEqual(program(await acceptedUnder([outputRelation], looping(outArrow()))), program(await acceptedUnder([outputRelation], looping(""))));
});

/** What stands in the way of ignoring the arrow out of `T`, as `T`'s content and type or a whole process body. */
const keptOutputs: ReadonlyArray<Readonly<{ description: string; content?: string; type?: string; body?: string }>> = [
  { description: "an arrow with a transformation", content: outArrow().replace("</bpmn:dataOutputAssociation>", `${expression}</bpmn:dataOutputAssociation>`) },
  { description: "an arrow with an assignment", content: outArrow().replace("</bpmn:dataOutputAssociation>",
    `<bpmn:assignment id="As"><bpmn:from xsi:type="bpmn:tFormalExpression">a</bpmn:from><bpmn:to xsi:type="bpmn:tFormalExpression">b</bpmn:to></bpmn:assignment></bpmn:dataOutputAssociation>`) },
  { description: "an arrow with documentation", content: outArrow("R", "Out", "<bpmn:documentation>why</bpmn:documentation>") },
  { description: "an arrow with an attribute of another namespace", content: outArrow().replace(` id="Out"`, ` id="Out" x:y="1"`) },
  { description: "an ioSpecification beside the arrow", content: io + outArrow() },
  { description: "an arrow to an item of a Sub-Process beside the task",
    body: `${task(outArrow("Inner"))}<bpmn:subProcess id="Sub"><bpmn:dataObject id="Inner"/></bpmn:subProcess>` },
  { description: "an arrow to a reference bound to no Data Object", body: `${task(outArrow("Loose"))}<bpmn:dataObjectReference id="Loose"/>` },
  { description: "an arrow out of a Receive Task", content: outArrow(), type: "receiveTask" },
  { description: "an arrow out of a Sub-Process", content: outArrow(), type: "subProcess" },
  { description: "an arrow out of a Transaction", content: outArrow(), type: "transaction" },
];

/** The unsourced association of `T` in the program, wherever its reading puts it: admission refuses it as unsourced. */
const unsourced = (read: Accepted): boolean => JSON.stringify((read.program as Json).elements).includes(`{"unread":{"form":"unsourced"}}`);

for (const { description, content = "", type, body = task(content, type) } of keptOutputs) {
  test(`${description} keeps the answer it has without the relation`, async () => {
    const [selected, unselected] = [await read(model(body), [outputRelation]), await read(model(body), [])];
    assert.deepEqual(selected.kind === "read" ? [program(selected), selected.notices] : selected,
      unselected.kind === "read" ? [program(unselected), []] : unselected);
    assert.ok(selected.kind === "refused" || content.includes("transformation") || unsourced(selected));
  });
}

test("an arrow out of a catch Event is no arrow of an Activity", async () => {
  const caught = `<bpmn:intermediateCatchEvent id="T">${outArrow()}<bpmn:messageEventDefinition id="M"/></bpmn:intermediateCatchEvent>`;
  assert.ok(unsourced(await acceptedUnder([outputRelation], model(caught))));
});

const declaredInput = (source: string): string => `<bpmn:ioSpecification id="UIO"><bpmn:dataInput id="DI"/><bpmn:inputSet id="UIS">` +
  `<bpmn:dataInputRefs>DI</bpmn:dataInputRefs></bpmn:inputSet><bpmn:outputSet id="UOS"/></bpmn:ioSpecification>${arrow("UA", source, "DI")}`;
const calledTask = `<bpmn:userTask id="C">${outArrow("QO", "QOut")}</bpmn:userTask>`;
const callOutput = `<bpmn:ioSpecification id="CIO"><bpmn:dataOutput id="CO"/><bpmn:inputSet id="CIS"/><bpmn:outputSet id="COS">` +
  `<bpmn:dataOutputRefs>CO</bpmn:dataOutputRefs></bpmn:outputSet></bpmn:ioSpecification>` +
  `<bpmn:dataOutputAssociation id="CA"><bpmn:sourceRef>CO</bpmn:sourceRef><bpmn:targetRef>R</bpmn:targetRef></bpmn:dataOutputAssociation>`;
/** A called Process `Q` with the Data Output `QO`, into which its User Task's arrow is drawn. */
const called = `<bpmn:process id="Q" isExecutable="true"><bpmn:ioSpecification id="QIO"><bpmn:dataOutput id="QO"/><bpmn:inputSet id="QIS"/>` +
  `<bpmn:outputSet id="QOS"><bpmn:dataOutputRefs>QO</bpmn:dataOutputRefs></bpmn:outputSet></bpmn:ioSpecification>${calledTask}</bpmn:process>`;
const call = (content: string): string => `<bpmn:callActivity id="Call" calledElement="Q" xmlns="urn:t">${content}</bpmn:callActivity>`;

/** Each Data Association taking a value from the arrow's target `O`, beside `T` with the arrow to its Reference `R`; `free` beside an ignored one. */
const readers: ReadonlyArray<Readonly<{ description: string; reader: string; free: string }>> = [
  { description: "a declared input", reader: `<bpmn:userTask id="U">${declaredInput("R")}</bpmn:userTask>`, free: `<bpmn:userTask id="U">${declaredInput("O9")}</bpmn:userTask>` },
  { description: "a declared input inside a Sub-Process", reader: `<bpmn:subProcess id="Sub"><bpmn:userTask id="U">${declaredInput("O")}</bpmn:userTask></bpmn:subProcess>`,
    free: `<bpmn:subProcess id="Sub"><bpmn:userTask id="U"/></bpmn:subProcess>` },
  { description: "a throw Event's input", reader: `<bpmn:endEvent id="U">${arrow("EA", "R", "O9")}<bpmn:messageEventDefinition id="ED"/></bpmn:endEvent>`,
    free: `<bpmn:endEvent id="U"><bpmn:messageEventDefinition id="ED"/></bpmn:endEvent>` },
];

for (const { description, reader, free } of readers) {
  test(`an arrow whose target ${description} reads stays an unsourced association`, async () => {
    const beside = (other: string): string => model(`${task(outArrow())}${other}<bpmn:dataObject id="O9"/>`);
    const kept = await acceptedUnder([outputRelation], beside(reader));
    assert.deepEqual([kept.notices, unsourced(kept)], [[], true]);
    const ignored = await acceptedUnder([outputRelation], beside(free));
    assert.deepEqual([ignored.notices, unsourced(ignored)], [[outputNotice("R")], false]);
  });
}

/** What names the arrow's target `O` or its Reference `R` and waits for no value of it. */
const unawaiting: ReadonlyArray<Readonly<{ description: string; reader: string }>> = [
  { description: "a loop's loopDataInputRef", reader: `<bpmn:userTask id="U">${loop("", `<bpmn:loopDataInputRef>R</bpmn:loopDataInputRef>`)}</bpmn:userTask>` },
  { description: "a loop's loopDataOutputRef",
    reader: `<bpmn:userTask id="U">${loop(`camunda:collection="items"`, `<bpmn:loopDataOutputRef>O</bpmn:loopDataOutputRef>`)}</bpmn:userTask>` },
  { description: "a loop's camunda:collection", reader: `<bpmn:userTask id="U">${loop(`camunda:collection="O"`)}</bpmn:userTask>` },
  { description: "a Call's camunda:in", reader: call(`<bpmn:extensionElements><camunda:in source="O" target="x"/></bpmn:extensionElements>`) },
  { description: "a Call's camunda:out", reader: call(`<bpmn:extensionElements><camunda:out source="O" target="x"/></bpmn:extensionElements>`) },
];

for (const { description, reader } of unawaiting) {
  test(`an arrow whose target ${description} names leaves the program it would have without it`, async () => {
    const drawn = await acceptedUnder([outputRelation], model(task(outArrow()) + reader));
    assert.deepEqual(program(drawn), program(await acceptedUnder([outputRelation], model(task("") + reader))));
    assert.deepEqual(drawn.notices, [outputNotice("R")]);
  });
}

test("an arrow to a called Process's Data Output is kept where a Call's output association reads it", async () => {
  const calling = (content: string): string => model(call(content)).replace("</bpmn:definitions>", `${called}</bpmn:definitions>`);
  const kept = await acceptedUnder([outputRelation], calling(callOutput));
  assert.deepEqual([kept.notices, unsourced(kept)], [[], true]);
  assert.deepEqual((await acceptedUnder([outputRelation], calling(""))).notices, [outputNotice("QO", "C")]);
});

test("an ignored input arrow is no reader of an output arrow's target", async () => {
  const chain = `${task(outArrow())}<bpmn:userTask id="U">${placeholder}${arrow("A")}</bpmn:userTask>`;
  const result = await acceptedUnder([relation, outputRelation], model(chain));
  assert.deepEqual(result.notices, [outputNotice("R"), { code: "reader.dataArrowIgnored", element: "U", detail: "R" }]);
});

test("an arrow into any other Activity leaves the program it would have without it, and one notice that names the source", async () => {
  for (const kind of inputKinds) {
    const bare = await acceptedUnder([inputRelation], model(task("", kind)));
    const two = `<bpmn:property id="Prop"/><bpmn:property id="Prop2"/>${arrow("A")}${arrow("B", "O", "Prop2")}${arrow("C", "O")}`;
    for (const [content, sources] of [[placeholder + arrow("A"), ["R"]], [two, ["R", "O", "O"]]] as const) {
      const drawn = await acceptedUnder([inputRelation], model(task(content, kind)));
      assert.deepEqual(program(drawn), program(bare), kind);
      assert.deepEqual(drawn.notices, sources.map((detail) => ({ code: "reader.inputArrowIgnored", element: "T", detail })), kind);
    }
  }
});

test("arrows into and out of one Activity are both ignored, the inputs reported first", async () => {
  for (const kind of outputKinds) {
    const result = await acceptedUnder([relation, outputRelation, inputRelation], model(task(placeholder + arrow("A") + outArrow(), kind)));
    assert.deepEqual(result.notices.map(({ code }) => code),
      [kind === "userTask" ? "reader.dataArrowIgnored" : "reader.inputArrowIgnored", "reader.outputArrowIgnored"], kind);
  }
});

test("every other Property of an Activity keeps reader.unknownProperty", async () => {
  const forms = [
    { description: "a bare Property without an arrow", content: placeholder },
    { description: "a Property without an arrow beside one with one", content: `${placeholder}<bpmn:property id="Q"/>${arrow("A")}` },
    ...refused.flatMap((row) => (row.content === undefined ? [] : [{ description: row.description, content: row.content, roots: row.roots }])),
  ];
  for (const kind of inputKinds) for (const form of forms) {
    const result = await read(model(task(form.content, kind), "roots" in form ? form.roots : undefined), [inputRelation]);
    assert.equal(result.kind === "refused" ? result.code : result.kind, "reader.unknownProperty", `${kind}: ${form.description}`);
  }
});

test("each relation reads its own arrows alone", async () => {
  const all = [relation, outputRelation, inputRelation];
  const without = (omitted: string): string[] => all.filter((entry) => entry !== omitted);
  assert.equal((await read(model(task(placeholder + arrow("A"))), without(relation))).kind, "refused");
  assert.equal((await read(model(task(placeholder + arrow("A"), "task")), without(inputRelation))).kind, "refused");
  assert.ok(unsourced(await acceptedUnder(without(outputRelation), model(task(outArrow())))));
});

test("a Sub-Process keeps its Properties and its arrows under every relation", async () => {
  for (const kind of ["subProcess", "transaction"]) for (const content of [placeholder, placeholder + arrow("A"), outArrow()]) {
    const [selected, unselected] = [await acceptedUnder([relation, outputRelation, inputRelation], model(task(content, kind))), await acceptedUnder([], model(task(content, kind)))];
    assert.deepEqual([program(selected), selected.notices], [program(unselected), []]);
  }
});
