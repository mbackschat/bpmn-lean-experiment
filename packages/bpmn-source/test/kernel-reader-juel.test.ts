/**
 * The JUEL reader (`kernel-reader/juel.ts`) through `readKernelProgram`: each row is one `camunda:inputParameter` text
 * and the IL source it reads to, a node table in post-order or the `foreign` text the pinned grammar refuses. The
 * oracle is the pinned `cibseven-juel` `Scanner` and `Parser`, cited per row in the expression semantics
 * (docs/kernel/semantics/EXPRESSION-SEMANTICS-SPEC.md#grammar-at-core); the reader is checked against them here and
 * against the retained CIB evidence end to end. The defect rows lock the two reader fixes of PC-DATA-04 and PC-DATA-07.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { kernelProfileOptions, readKernelProgram } from "@bpmn-lean/bpmn-source";
import type { KernelJson } from "@bpmn-lean/bpmn-source";

const camunda = "http://camunda.org/schema/1.0/bpmn";
const xsi = "http://www.w3.org/2001/XMLSchema-instance";
const juelLanguage = "urn:cibseven:expression-language:juel";

const escapeXml = (text: string): string => text.replaceAll("&", "&amp;").replaceAll("<", "&lt;").replaceAll(">", "&gt;");

function model(body: string): string {
  return `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="${camunda}" xmlns:xsi="${xsi}" id="D" targetNamespace="urn:t">
<bpmn:process id="P" isExecutable="true">${body}</bpmn:process></bpmn:definitions>`;
}

async function program(xml: string): Promise<Record<string, unknown>> {
  const read = await readKernelProgram({
    bytes: new TextEncoder().encode(xml),
    overlay: null,
    profile: "juel-reader",
    limits: { maxBytes: 1 << 20, parserDeadlineMs: 2_000 },
  }, kernelProfileOptions([]));
  assert.equal(read.kind, "read", JSON.stringify(read));
  return (read as unknown as { program: Record<string, unknown> }).program;
}

const elementOf = (read: Record<string, unknown>, id: string): Record<string, unknown> => {
  const elements = read.elements as Array<Record<string, Record<string, unknown>>>;
  const entry = elements.map((element) => Object.values(element)[0] as Record<string, unknown>)
    .find((payload) => (payload.header as Record<string, unknown>).id === id);
  assert.ok(entry !== undefined, id);
  return entry;
};

/** The source an input parameter with `text` reads to. */
async function inputSource(text: string): Promise<KernelJson> {
  const xml = model(`<bpmn:userTask id="U"><bpmn:extensionElements><camunda:inputOutput>
<camunda:inputParameter name="value">${escapeXml(text)}</camunda:inputParameter></camunda:inputOutput></bpmn:extensionElements></bpmn:userTask>`);
  const payload = elementOf(await program(xml), "U").payload as Record<string, Record<string, unknown>>;
  const inputs = payload.envelope?.inputs as Array<{ source: { expression: { body: KernelJson } } }>;
  return inputs[0]?.source.expression.body ?? null;
}

const nodes = (...table: KernelJson[]): KernelJson => ({ juel: { nodes: table } });
/** A mapping source reading `body`, and a mapping as a Call's value copy. */
const expression = (body: KernelJson): KernelJson => ({ expression: { body } });
const copied = (mapping: KernelJson): KernelJson => ({ copy: { mapping } });
const id = (name: string): KernelJson => ({ identifier: { name } });
const int = (digits: string): KernelJson => ({ integer: { digits } });
const str = (value: string): KernelJson => ({ stringLiteral: { value } });
const text = (value: string): KernelJson => ({ text: { value } });
const bin = (op: string, left: number, right: number): KernelJson => ({ binary: { payload: { op, left, right } } });
const foreign = (source: string): KernelJson => ({ foreign: { language: juelLanguage, source } });

const rows: ReadonlyArray<readonly [string, string, KernelJson]> = [
  ["a single variable read stays a variable", "${amount}", { variable: { name: "amount" } }],
  ["text without an eval is a String literal", "plain", { literal: { value: { kind: "string", value: "plain" } } }],
  ["precedence: * before +", "${a + b * 2}", nodes(id("a"), id("b"), int("2"), bin("mul", 1, 2), bin("add", 0, 3))],
  ["left associativity", "${a - b - 1}", nodes(id("a"), id("b"), bin("sub", 0, 1), int("1"), bin("sub", 2, 3))],
  ["word operators", "${a gt 1 and not b}", nodes(id("a"), int("1"), bin("gt", 0, 1), id("b"), { unary: { op: "not", operand: 3 } }, bin("and", 2, 4))],
  ["choice is right-nested", "${a ? 1 : b ? 2 : 3}", nodes(id("a"), int("1"), id("b"), int("2"), int("3"),
    { choice: { payload: { condition: 2, whenTrue: 3, whenFalse: 4 } } },
    { choice: { payload: { condition: 0, whenTrue: 1, whenFalse: 5 } } })],
  ["parentheses leave no node", "${(a)}", { variable: { name: "a" } }],
  ["string escapes: only the backslash and the quote", "${'it\\'s \\\\'}", nodes(str("it's \\"))],
  ["leading zeros are an integer literal", "${007}", nodes(int("007"))],
  ["a point makes a floating literal", "${1.5}", nodes({ float: { lexeme: "1.5" } })],
  ["an exponent without digits ends the integer", "${2e}", foreign("${2e}")],
  ["composite of text and evals", "n=${a}!", nodes(text("n="), id("a"), text("!"), { composite: { parts: [0, 1, 2] } })],
  ["an escaped delimiter is text", "\\${a}", { literal: { value: { kind: "string", value: "${a}" } } }],
  ["a backslash before an escape stays armed", "\\\\${a}", { literal: { value: { kind: "string", value: "\\${a}" } } }],
  ["mixed delimiters are a syntax error", "${a}#{b}", foreign("${a}#{b}")],
  ["deferred delimiter alone", "#{a + 1}", nodes(id("a"), int("1"), bin("add", 0, 1))],
  ["dot and bracket access", "${order.lines[0]}", nodes(id("order"), { dot: { base: 0, property: "lines" } }, int("0"), { bracket: { base: 1, property: 2 } })],
  // The reader keeps the method name as written; the kernel codecs look it up among the listed methods.
  ["a method call keeps its written name", "${s.substring(1, 2)}", nodes(id("s"), int("1"), int("2"),
    { call: { payload: { receiver: 0, target: "substring", args: [1, 2] } } })],
  ["an unlisted method keeps its name too", "${s.getClass()}", nodes(id("s"), { call: { payload: { receiver: 0, target: "getClass", args: [] } } })],
  ["a method named by a bracket", "${s['length']()}", nodes(id("s"), str("length"), { computedCall: { payload: { receiver: 0, name: 1, args: [] } } })],
  ["a namespaced function", "${f:g(1)}", nodes(int("1"), { function: { payload: { qualifier: "f", name: "g", args: [0] } } })],
  ["a keyword after a dot is a syntax error", "${word.empty}", foreign("${word.empty}")],
  ["instanceof has no production", "${a instanceof b}", foreign("${a instanceof b}")],
  ["a non-ASCII identifier is unparsed", "${größe}", foreign("${größe}")],
  ["non-ASCII whitespace is unparsed", "${a　+ 1}", foreign("${a　+ 1}")],
  ["non-ASCII text in a string literal is read", "${'größe'}", nodes(str("größe"))],
  ["an integer literal beyond Long is a syntax error", "${9223372036854775808}", foreign("${9223372036854775808}")],
  ["assignment is EL 3.0", "${a = 1}", foreign("${a = 1}")],
];

for (const [name, source, expected] of rows) {
  test(`juel reader: ${name}`, async () => {
    assert.deepEqual(await inputSource(source), expected);
  });
}

// Defect (PC-DATA-04, found 2026-11-10): `${null}` and every EL reserved word were read as a variable of that name.
test("juel reader: a reserved word is never a variable name", async () => {
  assert.deepEqual(await inputSource("${null}"), nodes("null"));
  assert.deepEqual(await inputSource("${true}"), nodes({ bool: { value: true } }));
  assert.deepEqual(await inputSource("${empty a}"), nodes(id("a"), { unary: { op: "empty", operand: 0 } }));
});

// Defect (PC-DATA-07, found 2026-11-10): a `camunda:in` `sourceExpression` read an absent name as null, as a `source` copy
// does (CIB-EXT-0021), where CIB's `ElValueProvider` fails the evaluation.
test("juel reader: a Call sourceExpression is an ioParameter mapping, a source copy a callVariable one", async () => {
  const xml = model(`<bpmn:callActivity id="C" calledElement="Q"><bpmn:extensionElements>
<camunda:in sourceExpression="\${missing + 1}" target="x"/><camunda:in source="y" target="z"/></bpmn:extensionElements></bpmn:callActivity>`)
    .replace("</bpmn:process>", `</bpmn:process><bpmn:process id="Q" isExecutable="true"><bpmn:task id="QT"/></bpmn:process>`);
  const payload = elementOf(await program(xml), "C").payload as Record<string, Record<string, unknown>>;
  const work = (payload.work as Record<string, Record<string, unknown>>).call?.payload as Record<string, unknown>;
  assert.deepEqual(work.inputs, [
    copied({ target: "x", source: expression(nodes(id("missing"), int("1"), bin("add", 0, 1))), dialect: "ioParameter", sources: [], scopeLocal: false }),
    copied({ target: "z", source: expression({ variable: { name: "y" } }), dialect: "callVariable", sources: [], scopeLocal: false }),
  ]);
});

// Defect (A1, found 2026-12-07): a copy with both attributes read its `sourceExpression`, where CIB reads `source`
// whenever it is present (`BpmnParse.java:4136-4152`); an empty attribute is carried as written, for admission.
test("juel reader: a Call copy with both a source and a sourceExpression copies the source, and an empty one is carried", async () => {
  const xml = model(`<bpmn:callActivity id="C" calledElement="Q"><bpmn:extensionElements>
<camunda:in source="y" sourceExpression="\${b}" target="z"/><camunda:in source="" target="e"/><camunda:out sourceExpression="" target=""/>
</bpmn:extensionElements></bpmn:callActivity>`)
    .replace("</bpmn:process>", `</bpmn:process><bpmn:process id="Q" isExecutable="true"><bpmn:task id="QT"/></bpmn:process>`);
  const payload = elementOf(await program(xml), "C").payload as Record<string, Record<string, unknown>>;
  const work = (payload.work as Record<string, Record<string, unknown>>).call?.payload as Record<string, unknown>;
  assert.deepEqual(work.inputs, [
    copied({ target: "z", source: expression({ variable: { name: "y" } }), dialect: "callVariable", sources: [], scopeLocal: false }),
    copied({ target: "e", source: expression({ variable: { name: "" } }), dialect: "callVariable", sources: [], scopeLocal: false }),
  ]);
  assert.deepEqual(work.outputs, [
    copied({ target: "", source: expression({ literal: { value: { kind: "string", value: "" } } }), dialect: "ioParameter", sources: [], scopeLocal: false }),
  ]);
});

test("juel reader: an undeclared condition is JUEL, text alone included; a language on the element makes it a script", async () => {
  const condition = (attributes: string, body: string): string => model(`<bpmn:startEvent id="S"/><bpmn:exclusiveGateway id="G"/>
<bpmn:endEvent id="E"/><bpmn:sequenceFlow id="F0" sourceRef="S" targetRef="G"/>
<bpmn:sequenceFlow id="F1" sourceRef="G" targetRef="E"><bpmn:conditionExpression xsi:type="bpmn:tFormalExpression"${attributes}>${body}</bpmn:conditionExpression></bpmn:sequenceFlow>`);
  const conditionOf = async (xml: string): Promise<KernelJson> =>
    ((await program(xml)).flows as Array<Record<string, KernelJson>>).find((flow) => flow.id === "F1")?.condition ?? null;
  assert.deepEqual(await conditionOf(condition("", "${a &gt; 1}")), nodes(id("a"), int("1"), bin("gt", 0, 1)));
  assert.deepEqual(await conditionOf(condition("", "true")), nodes(text("true")));
  assert.deepEqual(await conditionOf(condition(` language="javascript"`, "a")), { script: { format: "javascript", source: { inline: { text: "a" } } } });
});

test("juel reader: a script condition is the element's own language, trimmed as CIB trims it; the Definitions default stays foreign", async () => {
  // CIB reads a condition as a script only when its own element names a `language`, trimming the text first
  // (`BpmnParse.java:4399-4416`); it never reads the Definitions `expressionLanguage` there.
  const flowModel = (attributes: string, body: string, definitions = ""): string => model(`<bpmn:startEvent id="S"/><bpmn:exclusiveGateway id="G"/>
<bpmn:endEvent id="E"/><bpmn:sequenceFlow id="F0" sourceRef="S" targetRef="G"/>
<bpmn:sequenceFlow id="F1" sourceRef="G" targetRef="E"><bpmn:conditionExpression xsi:type="bpmn:tFormalExpression"${attributes}>${body}</bpmn:conditionExpression></bpmn:sequenceFlow>`)
    .replace(` id="D"`, `${definitions} id="D"`);
  const conditionOf = async (xml: string): Promise<KernelJson> =>
    ((await program(xml)).flows as Array<Record<string, KernelJson>>).find((flow) => flow.id === "F1")?.condition ?? null;
  const inline = (text: string): KernelJson => ({ script: { format: "javascript", source: { inline: { text } } } });
  assert.deepEqual(await conditionOf(flowModel(` language="javascript"`, "\n  a &gt; 1\t ")), inline("a > 1"));
  assert.deepEqual(await conditionOf(flowModel(` language="javascript"`, " ${a} ")), inline("${a}"));
  assert.deepEqual(await conditionOf(flowModel("", " a ", ` expressionLanguage="javascript"`)), { foreign: { language: "javascript", source: " a " } });
  assert.deepEqual(await conditionOf(flowModel(` language="javascript"`, "a", ` expressionLanguage="urn:x"`)), inline("a"));
  const event = model(`<bpmn:intermediateCatchEvent id="C"><bpmn:conditionalEventDefinition>
<bpmn:condition xsi:type="bpmn:tFormalExpression" language="javascript"> a </bpmn:condition></bpmn:conditionalEventDefinition></bpmn:intermediateCatchEvent>`);
  type Caught = { role: { catch: { subscription: { trigger: { condition: { payload: { condition: KernelJson } } } } } } };
  const eventCondition = async (xml: string): Promise<KernelJson> =>
    (elementOf(await program(xml), "C").payload as Caught).role.catch.subscription.trigger.condition.payload.condition;
  assert.deepEqual(await eventCondition(event), inline("a"));
  const defaulted = model(`<bpmn:intermediateCatchEvent id="C"><bpmn:conditionalEventDefinition>
<bpmn:condition xsi:type="bpmn:tFormalExpression"> a </bpmn:condition></bpmn:conditionalEventDefinition></bpmn:intermediateCatchEvent>`)
    .replace(` id="D"`, ` expressionLanguage="javascript" id="D"`);
  assert.deepEqual(await eventCondition(defaulted), { foreign: { language: "javascript", source: " a " } });
});

test("juel reader: a Conditional Event's undeclared condition is trimmed as CIB trims a Sequence Flow's", async () => {
  // CIB parses the Conditional Event's condition through the Sequence Flow's `parseConditionExpression`
  // (`BpmnParse.java:3839`), which applies Java `String.trim` (`:4400`), so a pretty-printed condition reads as its
  // trimmed text rather than as a composite text around the expression.
  const event = (body: string): string => model(`<bpmn:intermediateCatchEvent id="C"><bpmn:conditionalEventDefinition>
<bpmn:condition xsi:type="bpmn:tFormalExpression">${body}</bpmn:condition></bpmn:conditionalEventDefinition></bpmn:intermediateCatchEvent>`);
  type Caught = { role: { catch: { subscription: { trigger: { condition: { payload: { condition: KernelJson } } } } } } };
  const conditionOf = async (xml: string): Promise<KernelJson> =>
    (elementOf(await program(xml), "C").payload as Caught).role.catch.subscription.trigger.condition.payload.condition;
  assert.deepEqual(await conditionOf(event("\n  ${approved}\t ")), await conditionOf(event("${approved}")));
  assert.deepEqual(await conditionOf(event(" ${a &gt; 1} ")), await conditionOf(event("${a &gt; 1}")));
});

test("juel reader: a Sequence Flow's undeclared condition is trimmed as CIB trims it; the Multi-Instance loop bodies are not", async () => {
  // CIB applies Java `String.trim` to a Sequence Flow condition (`BpmnParse.java:4394`, `:4400`) but reads
  // `loopCardinality` and `completionCondition` untrimmed (`:1826`, `:1836`). A Simple Boolean body keeps its text: that
  // language forbids surrounding whitespace.
  const flowCondition = (attributes: string, body: string): string => model(`<bpmn:startEvent id="S"/><bpmn:exclusiveGateway id="G"/>
<bpmn:endEvent id="E"/><bpmn:sequenceFlow id="F0" sourceRef="S" targetRef="G"/>
<bpmn:sequenceFlow id="F1" sourceRef="G" targetRef="E"><bpmn:conditionExpression xsi:type="bpmn:tFormalExpression"${attributes}>${body}</bpmn:conditionExpression></bpmn:sequenceFlow>`);
  const conditionOf = async (xml: string): Promise<KernelJson> =>
    ((await program(xml)).flows as Array<Record<string, KernelJson>>).find((flow) => flow.id === "F1")?.condition ?? null;
  assert.deepEqual(await conditionOf(flowCondition("", "\n  ${approved}\t ")), { variable: { name: "approved" } });
  assert.deepEqual(await conditionOf(flowCondition("", " ${a &gt; 1} ")), nodes(id("a"), int("1"), bin("gt", 0, 1)));
  const simpleBoolean = "urn:bpmn-lean:expression:simple-boolean:v1";
  assert.deepEqual(await conditionOf(flowCondition(` language="${simpleBoolean}"`, " true ")), { foreign: { language: simpleBoolean, source: " true " } });
  const loop = model(`<bpmn:userTask id="U"><bpmn:multiInstanceLoopCharacteristics>
<bpmn:loopCardinality> 2 </bpmn:loopCardinality><bpmn:completionCondition> \${done} </bpmn:completionCondition>
</bpmn:multiInstanceLoopCharacteristics></bpmn:userTask>`);
  const multiInstance = (elementOf(await program(loop), "U").payload as Record<string, Record<string, Record<string, KernelJson>>>).envelope?.multiInstance;
  assert.deepEqual(multiInstance?.count, { cardinality: { count: nodes(text(" 2 ")) } });
  assert.deepEqual(multiInstance?.completionCondition, nodes(text(" "), id("done"), text(" "), { composite: { parts: [0, 1, 2] } }));
});

test("juel reader: a condition's camunda:resource and a Call copy's local flag are carried for admission to refuse", async () => {
  const program = async (xml: string): Promise<Record<string, unknown>> => {
    const read = await readKernelProgram({
      bytes: new TextEncoder().encode(xml), overlay: null, profile: "juel-reader", limits: { maxBytes: 1 << 20, parserDeadlineMs: 2_000 },
    }, kernelProfileOptions([]));
    assert.equal(read.kind, "read", JSON.stringify(read));
    return (read as Extract<typeof read, { kind: "read" }>).program as Record<string, unknown>;
  };
  const flows = (await program(model(`<bpmn:startEvent id="S"/><bpmn:exclusiveGateway id="G"/><bpmn:endEvent id="E"/>
<bpmn:sequenceFlow id="F0" sourceRef="S" targetRef="G"/><bpmn:sequenceFlow id="F1" sourceRef="G" targetRef="E">
<bpmn:conditionExpression xsi:type="bpmn:tFormalExpression" language="javascript" camunda:resource="r.js">\${a}</bpmn:conditionExpression></bpmn:sequenceFlow>`))).flows as Array<Record<string, unknown>>;
  assert.deepEqual(flows.find((flow) => flow.id === "F1")?.condition,
    { script: { format: "javascript", source: { resource: { name: "r.js" } } } });
  // Without a `language` CIB reads the text as UEL and ignores the resource (`BpmnParse.java:4410-4411`).
  const unnamed = (await program(model(`<bpmn:startEvent id="S"/><bpmn:exclusiveGateway id="G"/><bpmn:endEvent id="E"/>
<bpmn:sequenceFlow id="F0" sourceRef="S" targetRef="G"/><bpmn:sequenceFlow id="F1" sourceRef="G" targetRef="E">
<bpmn:conditionExpression xsi:type="bpmn:tFormalExpression" camunda:resource="r.js">\${a}</bpmn:conditionExpression></bpmn:sequenceFlow>`))).flows as Array<Record<string, unknown>>;
  assert.deepEqual(unnamed.find((flow) => flow.id === "F1")?.condition,
    { unread: { form: { resource: { payload: { language: null, resource: "r.js", body: "${a}" } } } } });
  const elements = (await program(model(`<bpmn:callActivity id="C" calledElement="Q"><bpmn:extensionElements>
<camunda:in source="y" target="z" local="true"/></bpmn:extensionElements></bpmn:callActivity>`)
    .replace("</bpmn:process>", `</bpmn:process><bpmn:process id="Q" isExecutable="true"><bpmn:task id="QT"/></bpmn:process>`))).elements as
    Array<{ activity?: { header: { id: string }; payload: { work: { call: { payload: { inputs: unknown } } } } } }>;
  const call = elements.find((entry) => entry.activity?.header.id === "C");
  assert.deepEqual(call?.activity?.payload.work.call.payload.inputs,
    [copied({ target: "z", source: expression({ variable: { name: "y" } }), dialect: "callVariable", sources: [], scopeLocal: true })]);
});

/** The Multi-Instance loop of a User Task `T` whose characteristics are `body`, or the refusal code and evidence. */
async function loopRead(body: string, attributes = ""): Promise<unknown> {
  const read = await readKernelProgram({
    bytes: new TextEncoder().encode(model(`<bpmn:userTask id="T"><bpmn:multiInstanceLoopCharacteristics${attributes}>
${body}</bpmn:multiInstanceLoopCharacteristics></bpmn:userTask>`)),
    overlay: null, profile: "juel-reader", limits: { maxBytes: 1 << 20, parserDeadlineMs: 2_000 },
  }, kernelProfileOptions([]));
  if (read.kind === "refused") return [read.code, read.evidence];
  return (elementOf((read as unknown as { program: Record<string, unknown> }).program, "T").payload as
    Record<string, Record<string, unknown>>).envelope?.multiInstance;
}

test("juel reader: a camunda:collection containing a brace is an expression, as CIB tests it", async () => {
  // `BpmnParse.java:1841-1848` tests `contains("{")`, so `{items}` is the JUEL text `{items}`, a String literal.
  const loop = await loopRead("", ` camunda:collection="{items}"`) as Record<string, unknown>;
  assert.deepEqual(loop.count, { collection: { items: { literal: { value: { kind: "string", value: "{items}" } } } } });
});

test("juel reader: a loop with both a cardinality and a collection carries both", async () => {
  const loop = await loopRead("<bpmn:loopCardinality>${n}</bpmn:loopCardinality>", ` camunda:collection="items"`) as Record<string, unknown>;
  assert.deepEqual(loop.count, { countAndCollection: { count: { variable: { name: "n" } }, items: { variable: { name: "items" } } } });
});

test("juel reader: a cardinality with an expression marker keeps its declared language", async () => {
  const loop = await loopRead(`<bpmn:loopCardinality xsi:type="bpmn:tFormalExpression" language="javascript">\${n}</bpmn:loopCardinality>`) as Record<string, unknown>;
  assert.deepEqual(loop.count, { cardinality: { count: { foreign: { language: "javascript", source: "${n}" } } } });
});

test("juel reader: a loop body with a whitespace-only text node bpmn-moddle drops is refused; an empty cardinality is read for admission", async () => {
  // CIB keeps every text node (`util/xml/Element.java:192-196`); `moddle-xml` drops a whitespace-only one
  // (`dist/index.js:839-847`), so the IL would hold a text CIB never evaluates.
  assert.deepEqual(await loopRead("<bpmn:loopCardinality> <![CDATA[${n}]]> </bpmn:loopCardinality>"),
    ["source.loopBodyWhitespace", "loopCardinality of T has a whitespace-only text node"]);
  assert.deepEqual(await loopRead("<bpmn:loopCardinality>   </bpmn:loopCardinality>"),
    ["source.loopBodyWhitespace", "loopCardinality of T has a whitespace-only text node"]);
  assert.deepEqual(await loopRead(`<bpmn:loopCardinality>3</bpmn:loopCardinality><bpmn:completionCondition>
<![CDATA[\${done}]]></bpmn:completionCondition>`), ["source.loopBodyWhitespace", "completionCondition of T has a whitespace-only text node"]);
  const kept = await loopRead("<bpmn:loopCardinality><![CDATA[ ${n} ]]></bpmn:loopCardinality>") as Record<string, unknown>;
  assert.deepEqual(kept.count, { cardinality: { count: nodes(text(" "), id("n"), text(" "), { composite: { parts: [0, 1, 2] } }) } });
  const empty = await loopRead("<bpmn:loopCardinality></bpmn:loopCardinality>") as Record<string, unknown>;
  assert.deepEqual(empty.count, { cardinality: { count: nodes(text("")) } });
});

test("juel reader: a text nests at most 200 levels, each parenthesis, argument, bracket, branch and sign one more", async () => {
  // The levels leave no trace in the table where they are parentheses alone, so admission cannot count them.
  const nests: Readonly<Record<string, (levels: number) => string>> = {
    parentheses: (levels) => `${"(".repeat(levels - 1)}1${")".repeat(levels - 1)}`,
    arguments: (levels) => `${"a.concat(".repeat(levels - 1)}a${")".repeat(levels - 1)}`,
    brackets: (levels) => `${"a[".repeat(levels - 1)}a${"]".repeat(levels - 1)}`,
    signs: (levels) => `${"!".repeat(levels - 1)}a`,
    branches: (levels) => `${"a ? 1 : ".repeat(levels - 1)}2`,
  };
  const outcome = async (text: string): Promise<string> => {
    const xml = model(`<bpmn:userTask id="U"><bpmn:extensionElements><camunda:inputOutput>
<camunda:inputParameter name="value">\${${text}}</camunda:inputParameter></camunda:inputOutput></bpmn:extensionElements></bpmn:userTask>`);
    const read = await readKernelProgram({ bytes: new TextEncoder().encode(xml), overlay: null, profile: "juel-reader",
      limits: { maxBytes: 1 << 20, parserDeadlineMs: 2_000 } }, kernelProfileOptions([]));
    return read.kind === "refused" ? read.code : read.kind;
  };
  for (const [name, text] of Object.entries(nests)) {
    assert.deepEqual([await outcome(text(200)), await outcome(text(201)), await outcome(text(20_000))],
      ["read", "source.expressionDepth", "source.expressionDepth"], name);
  }
  // A chain nests nothing: its table is deep, which admission bounds.
  assert.equal(await outcome(`1${" + 1".repeat(5_000)}`), "read");
});

test("juel reader: an explicit tExpression condition on a Sequence Flow is carried as informal, which CIB refuses", async () => {
  // `BpmnParse.java:4404-4407` accepts only `tFormalExpression` as an explicit type; admission refuses it
  // (`expression.informal`).
  const read = await readKernelProgram({
    bytes: new TextEncoder().encode(model(`<bpmn:startEvent id="S"/><bpmn:exclusiveGateway id="G"/><bpmn:endEvent id="E"/>
<bpmn:sequenceFlow id="F0" sourceRef="S" targetRef="G"/><bpmn:sequenceFlow id="F1" sourceRef="G" targetRef="E">
<bpmn:conditionExpression xsi:type="bpmn:tExpression">\${a}</bpmn:conditionExpression></bpmn:sequenceFlow>`)),
    overlay: null, profile: "juel-reader", limits: { maxBytes: 1 << 20, parserDeadlineMs: 2_000 },
  }, kernelProfileOptions([]));
  assert.equal(read.kind, "read", JSON.stringify(read));
  const flows = ((read as Extract<typeof read, { kind: "read" }>).program as Record<string, unknown>).flows as Array<Record<string, unknown>>;
  assert.deepEqual(flows.find((flow) => flow.id === "F1")?.condition, { unread: { form: { informal: { body: "${a}" } } } });
});
