/**
 * The reader's DMN resources and decision tasks (PC-AUTO-07, DECISION-SEMANTICS-SPEC "Parser and source binding" and
 * item 4): the FEEL unary-test subset read to the kernel IL's entries, a resource bound by its exact bytes, and every
 * form the reader cannot read faithfully refused with its stable code. Kinds and domains are admission's to check.
 */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { test } from "node:test";
import { isDeepStrictEqual } from "node:util";

import { kernelProfileOptions, readKernelProgram, ReadRefusalCode } from "@bpmn-lean/bpmn-source";
import type { KernelRead } from "@bpmn-lean/bpmn-source";

type Json = Record<string, any>;

const dmn13 = "https://www.omg.org/spec/DMN/20191111/MODEL/";
const bpmn = (tasks: string): string => `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="D" targetNamespace="urn:t">
<bpmn:process id="P" isExecutable="true">${tasks}</bpmn:process></bpmn:definitions>`;
const ruleTask = `<bpmn:businessRuleTask id="R" camunda:decisionRef="d" camunda:mapDecisionResult="singleEntry" camunda:resultVariable="r"/>`;

/** A DMN document with one decision `d` whose table has `body`; `root` adds attributes to `definitions`. */
const dmn = (body: string, root = "", namespace = dmn13): string => `<?xml version="1.0" encoding="UTF-8"?>
<definitions xmlns="${namespace}" id="Defs" name="Decisions" namespace="urn:t"${root}>
  <decision id="d" name="D"><decisionTable id="T">${body}</decisionTable></decision>
</definitions>`;
const scoreTable = (entries: string[], outputs: string[] = ["\"x\""], header = "") => `${header}
  <input id="I1" label="Score"><inputExpression id="IE1" typeRef="integer"><text>score</text></inputExpression></input>
  <output id="O1" name="grade" typeRef="string"/>
  ${entries.map((entry, index) => `<rule id="R${index}"><inputEntry id="E${index}"><text>${entry}</text></inputEntry>${
    outputs.map((output, at) => `<outputEntry id="OE${index}_${at}"><text>${output}</text></outputEntry>`).join("")}</rule>`).join("")}`;

/** The relations that select decision tables and the rule of a time to live. */
const cibRelations = ["CIB-EXT-0032", "CIB-AGR-0034"];

async function read(dmnText: string | readonly string[], tasks = ruleTask, sha256?: string, relations: readonly string[] = []): Promise<KernelRead> {
  const texts = typeof dmnText === "string" ? [dmnText] : dmnText;
  return readKernelProgram({
    bytes: new TextEncoder().encode(bpmn(tasks)), overlay: null, profile: "any-profile",
    limits: { maxBytes: 1 << 20, parserDeadlineMs: 2_000 },
    decisions: texts.map((text, index) => {
      const bytes = new TextEncoder().encode(text);
      return { name: `rules-${index + 1}.dmn`, bytes, sha256: sha256 ?? createHash("sha256").update(bytes).digest("hex") };
    }),
  }, kernelProfileOptions(relations));
}

/** What a source selecting `cibRelations` is refused with. */
async function refused(dmnText: string | readonly string[], relations: readonly string[] = cibRelations) {
  const result = await read(dmnText, ruleTask, undefined, relations);
  assert.equal(result.kind, "refused", JSON.stringify(result).slice(0, 300));
  return result as Extract<KernelRead, { kind: "refused" }>;
}

/** The read program and notices under `cibRelations`. */
async function accepted(dmnText: string | readonly string[], tasks = ruleTask) {
  const result = await read(dmnText, tasks, undefined, cibRelations);
  assert.equal(result.kind, "read", JSON.stringify(result).slice(0, 600));
  const { program, notices, refusedTimesToLive } = result as Extract<KernelRead, { kind: "read" }>;
  return { resources: (program as Json).decisionResources as Json[], notices, facts: (program as Json).deploymentFacts as Json[], refusedTimesToLive };
}

async function resource(dmnText: string): Promise<Json> {
  const result = await read(dmnText);
  assert.equal(result.kind, "read", JSON.stringify(result));
  return ((result as Extract<KernelRead, { kind: "read" }>).program as Json).decisionResources[0];
}

/** The input entries of a one-input table whose rules have the given entry texts. */
async function entries(...texts: string[]): Promise<unknown[]> {
  const read_ = await resource(dmn(scoreTable(texts)));
  return read_.decisions[0].logic.table.value.rules.map((rule: Json) => rule.inputs[0]);
}

async function refusal(dmnText: string, tasks = ruleTask, sha256?: string): Promise<unknown> {
  const result = await read(dmnText, tasks, sha256);
  return result.kind === "refused" ? result.code : JSON.stringify(result).slice(0, 200);
}

const num = (coefficient: string, scale = 0) => ({ number: { coefficient, scale } });
const literal = (value: unknown) => ({ literal: { value } });
const testsOf = (negated: boolean, ...unary: unknown[]) => ({ tests: { value: { negated, first: unary[0], rest: unary.slice(1) } } });
const foreign = (text: string, language: string | null = null) => ({ foreign: { value: { language, text } } });

test("a resource is read with its namespace, digest and one decision table", async () => {
  const text = dmn(scoreTable(["&lt; 50"]), ` expressionLanguage="https://www.omg.org/spec/DMN/20191111/FEEL/"`);
  const read_ = await resource(text);
  assert.equal(read_.namespace, dmn13);
  assert.equal(read_.sourceSha256, createHash("sha256").update(text).digest("hex"));
  assert.equal(read_.expressionLanguage, "https://www.omg.org/spec/DMN/20191111/FEEL/");
  assert.deepEqual(read_.decisions[0], {
    id: "d",
    requires: [],
    version: null,
    versionTag: null,
    logic: { table: { value: {
      hitPolicy: "unique",
      aggregation: null,
      inputs: [{ expression: { variable: { name: "score" } }, typeRef: "integer" }],
      outputs: [{ name: "grade", typeRef: "string" }],
      rules: [{ id: "R0", inputs: [testsOf(false, { compare: { operator: "lt", bound: num("50") } })], outputs: [literal({ string: { value: "x" } })] }],
    } } },
  });
});

test("the FEEL subset: literals, comparisons, intervals, lists, negation, dash and empty text", async () => {
  assert.deepEqual(await entries("-", "", " - ", "&lt;= -1.50", "&gt;=.5", "5", "\"a \\\"b\\\" \\\\\"", "true", "false", "null"), [
    "any", "any", "any",
    testsOf(false, { compare: { operator: "le", bound: num("-150", 2) } }),
    testsOf(false, { compare: { operator: "ge", bound: num("5", 1) } }),
    testsOf(false, literal(num("5"))),
    testsOf(false, literal({ string: { value: "a \"b\" \\" } })),
    testsOf(false, literal({ bool: { value: true } })),
    testsOf(false, literal({ bool: { value: false } })),
    testsOf(false, literal("null")),
  ]);
  const interval = (lowClosed: boolean, highClosed: boolean) =>
    ({ interval: { value: { low: num("40"), lowClosed, high: num("70"), highClosed } } });
  assert.deepEqual(await entries("[40..70]", "]40..70[", "(40 .. 70]", "[40..70)", "\"web\",\"app\"", "not( \"a\" , &gt; 3 )"), [
    testsOf(false, interval(true, true)),
    testsOf(false, interval(false, false)),
    testsOf(false, interval(false, true)),
    testsOf(false, interval(true, false)),
    testsOf(false, literal({ string: { value: "web" } }), literal({ string: { value: "app" } })),
    testsOf(true, literal({ string: { value: "a" } }), { compare: { operator: "gt", bound: num("3") } }),
  ]);
});

test("date and time(…) is one literal, its text as written, wherever a literal or a bound stands", async () => {
  const at = (text: string) => ({ dateTime: { text } });
  const [low, high] = ["2026-01-01T00:00:00", "2026-02-01T00:00:00"];
  assert.deepEqual(await entries(`date and time("${low}")`, `&lt; date and time( "${low}" )`, `&gt;=date and time ("${low}")`,
    `[date and time("${low}")..date and time("${high}"))`, `not(date and time("${low}"), date and time("soon"))`, "[1..date and time(\"x\")]"), [
    testsOf(false, literal(at(low))),
    testsOf(false, { compare: { operator: "lt", bound: at(low) } }),
    testsOf(false, { compare: { operator: "ge", bound: at(low) } }),
    testsOf(false, { interval: { value: { low: at(low), lowClosed: true, high: at(high), highClosed: false } } }),
    testsOf(true, literal(at(low)), literal(at("soon"))),
    testsOf(false, { interval: { value: { low: num("1"), lowClosed: true, high: at("x"), highClosed: true } } }),
  ]);
  const others = ["date(\"2026-01-01\")", "&lt; date(\"2026-01-01\")", "@\"2026-01-01T00:00:00\"", "date and time(due)", "Date and time(\"x\")", "date  and time(\"x\")",
    "date and time(\"2026-01-01\", \"00:00:00\")", "date and time(\"x\"", "-date and time(\"x\")", "now()", "&lt; \"2026-01-01\""];
  assert.deepEqual(await entries(...others), others.map((text) => foreign(text.replace("&lt;", "<"))));
  const table = await resource(dmn(scoreTable(["-"], [`date and time("${low}Z")`])));
  assert.deepEqual(table.decisions[0].logic.table.value.rules[0].outputs, [literal(at(`${low}Z`))]);
});

test("a text outside the grammar is foreign, never a guess", async () => {
  const texts = ["score &gt; 5", "trueish", "1e3", "+5", "\"a\\nb\"", "date(\"2020-01-01\")", "not \"a\"", "[1..]", "1,", " 5", "--"];
  assert.deepEqual(await entries(...texts), texts.map((text) => foreign(text.replace("&gt;", ">"))));
});

test("outputs: a literal, a blank entry, a foreign text, an element-level language", async () => {
  const table = await resource(dmn(scoreTable(["-"], ["-5", "", "\"a\" + \"b\""], "").replace(
    `<output id="O1" name="grade" typeRef="string"/>`,
    `<output id="O1" name="a" typeRef="integer"/><output id="O2" name="b"/><output id="O3" name="c" typeRef="Integer"/>`)));
  assert.deepEqual(table.decisions[0].logic.table.value.outputs,
    [{ name: "a", typeRef: "integer" }, { name: "b", typeRef: null }, { name: "c", typeRef: { foreign: { name: "Integer" } } }]);
  assert.deepEqual(table.decisions[0].logic.table.value.rules[0].outputs, [literal(num("-5")), "blank", foreign("\"a\" + \"b\"")]);
  const languages = await resource(dmn(scoreTable(["-"])).replace(`<inputEntry id="E0">`, `<inputEntry id="E0" expressionLanguage="juel">`));
  assert.deepEqual(languages.decisions[0].logic.table.value.rules[0].inputs, [foreign("-", "juel")]);
});

test("hit policies, aggregators, a literal-expression decision and information requirements are carried", async () => {
  const policy = async (attributes: string) =>
    (await resource(dmn(scoreTable(["-"])).replace(`id="T"`, `id="T" ${attributes}`))).decisions[0].logic.table.value;
  assert.equal((await policy(`hitPolicy="RULE ORDER"`)).hitPolicy, "ruleOrder");
  assert.equal((await policy(`hitPolicy="OUTPUT ORDER"`)).hitPolicy, "outputOrder");
  assert.deepEqual([(await policy(`hitPolicy="COLLECT" aggregation="SUM"`)).aggregation], ["sum"]);
  const literalDecision = await resource(`<?xml version="1.0" encoding="UTF-8"?>
<definitions xmlns="${dmn13}" id="Defs" name="Decisions" namespace="urn:t">
  <decision id="d" name="D"><informationRequirement id="IR"><requiredDecision href="#e"/></informationRequirement>
    <variable id="V" name="grade" typeRef="long"/>
    <literalExpression id="L" expressionLanguage="juel"><text>1</text></literalExpression></decision>
</definitions>`);
  assert.deepEqual(literalDecision.decisions[0], { id: "d", logic: { literalExpression: { value: {
    variable: { name: "grade", typeRef: "long" }, language: "juel", text: "1" } } }, requires: ["#e"], version: null,
    versionTag: null });
});

test("the six typeRef names CIB registers a transformer for are read; another spelling is foreign", async () => {
  const typed = (typeRef: string) => dmn(scoreTable(["-"])).replace(`name="grade" typeRef="string"`, `name="grade" typeRef="${typeRef}"`);
  const outputType = async (typeRef: string) => (await resource(typed(typeRef))).decisions[0].logic.table.value.outputs[0].typeRef;
  for (const name of ["string", "integer", "boolean", "long", "double", "date"]) assert.equal(await outputType(name), name);
  assert.deepEqual(await outputType("Long"), { foreign: { name: "Long" } });
});

test("a literal-expression decision without a variable carries none, which CIB refuses at deployment", async () => {
  const bare = await resource(`<?xml version="1.0" encoding="UTF-8"?>
<definitions xmlns="${dmn13}" id="Defs" name="Decisions" namespace="urn:t">
  <decision id="d" name="D"><literalExpression id="L"><text>"A"</text></literalExpression></decision>
</definitions>`);
  assert.deepEqual(bare.decisions[0].logic, { literalExpression: { value: { variable: null, language: null, text: "\"A\"" } } });
});

test("a decision table's variable, which CIB reads only beside a literal expression, is refused as unread", async () => {
  assert.equal(await refusal(dmn(scoreTable(["-"])).replace(`<decision id="d" name="D">`,
    `<decision id="d" name="D"><variable id="V" name="grade" typeRef="string"/>`)), ReadRefusalCode.UnknownElement);
});

test("another DMN namespace is kept with its namespace alone, for admission to refuse whole", async () => {
  const older = await resource(dmn(scoreTable(["-"]), "", "http://www.omg.org/spec/DMN/20180521/MODEL/"));
  assert.deepEqual(older, { sourceSha256: older.sourceSha256, namespace: "http://www.omg.org/spec/DMN/20180521/MODEL/",
    expressionLanguage: null, decisions: [], deployment: null, tenant: null });
});

test("a decision task names its decision literally and carries its tenant; a delegate beside it is not carried", async () => {
  const result = await read(dmn(scoreTable(["-"])),
    `<bpmn:businessRuleTask id="R" camunda:decisionRef="d" camunda:decisionRefTenantId="t"/>`);
  assert.equal(result.kind, "read", JSON.stringify(result));
  const task = ((result as Extract<KernelRead, { kind: "read" }>).program as Json).elements
    .find((entry: Json) => entry.activity?.header.id === "R");
  assert.deepEqual(task.activity.payload.work.rule.payload.tenant, { literal: { value: "t" } });
  const delegate = await read(dmn(scoreTable(["-"])), `<bpmn:businessRuleTask id="R" camunda:decisionRef="d" camunda:class="x.Y"/>`);
  assert.deepEqual(delegate.kind === "read" && (delegate.program as Json).retainedExtensions.map((entry: Json) => entry.name.localName),
    ["class"]);
});

test("what the reader cannot read faithfully is refused with its stable code", async () => {
  const ok = dmn(scoreTable(["-"]));
  assert.equal(await refusal(ok, ruleTask, "0".repeat(64)), ReadRefusalCode.SourceIdentityMismatch);
  assert.equal(await refusal(ok.replace(`<decisionTable id="T">`, `<decisionTable id="T"><unknownElement/>`)), ReadRefusalCode.ParserWarning);
  assert.equal(await refusal(ok.replace(`<decision id="d" name="D">`, `<decision id="d" name="D" extra="1">`)), ReadRefusalCode.ParserWarning);
  // Without the relations that give them a meaning, CIB's attributes of a decision are unknown.
  for (const attribute of [`historyTimeToLive="1"`, `versionTag="v1"`]) {
    assert.equal(await refusal(ok.replace(`<decision id="d" name="D">`,
      `<decision id="d" name="D" xmlns:camunda="http://camunda.org/schema/1.0/dmn" camunda:${attribute}>`)), ReadRefusalCode.UnknownAttribute);
  }
  assert.equal(await refusal(ok.replace(` name="D"`, "")), ReadRefusalCode.DecisionSchema);
  assert.equal(await refusal(ok.replace(`<decisionTable id="T">`, `<decisionTable id="T" hitPolicy="LAST">`)), ReadRefusalCode.DecisionSchema);
  assert.equal(await refusal(ok.replace(`<decisionTable id="T">`, `<decisionTable id="T" hitPolicy="COLLECT" aggregation="AVG">`)),
    ReadRefusalCode.DecisionSchema);
  assert.equal(await refusal(ok.replace(/<outputEntry[^]*?<\/outputEntry>/u, "")), ReadRefusalCode.DecisionSchema);
  assert.equal(await refusal(ok.replace(/<output id="O1"[^>]*\/>/u, "")), ReadRefusalCode.DecisionSchema);
  assert.equal(await refusal(ok.replace(/<inputExpression[^]*?<\/inputExpression>/u, "")), ReadRefusalCode.DecisionSchema);
  assert.equal(await refusal(ok.replace(`<inputEntry id="E0"><text>-</text></inputEntry>`, `<inputEntry id="E0"/>`)),
    ReadRefusalCode.DecisionSchema);
  assert.equal(await refusal(`<?xml version="1.0"?><other/>`), ReadRefusalCode.ParserFailure);
});

/** The one-table document as an editor saves it: its own attributes, layout, drawing, input data and comments around the same table. */
const savedByEditor = `<?xml version="1.0" encoding="UTF-8"?>
<definitions xmlns="${dmn13}" xmlns:dmndi="https://www.omg.org/spec/DMN/20191111/DMNDI/" xmlns:dc="http://www.omg.org/spec/DMN/20180521/DC/"
  xmlns:di="http://www.omg.org/spec/DMN/20180521/DI/" xmlns:layout="http://bpmn.io/schema/dmn/biodi/2.0" xmlns:tool="http://camunda.org/schema/modeler/1.0"
  xmlns:cib="http://camunda.org/schema/1.0/dmn" id="Defs" name="Decisions" namespace="urn:t" exporter="Camunda Modeler" exporterVersion="5.25.0"
  tool:executionPlatform="Camunda Platform" tool:executionPlatformVersion="7.21.0">
  <decision id="d" name="D" cib:historyTimeToLive="P180D" cib:versionTag="v1">
    <extensionElements><layout:bounds x="1" y="2" width="3" height="4"/></extensionElements>
    <informationRequirement id="IR"><requiredInput href="#Data"/></informationRequirement>
    <authorityRequirement id="AR"><requiredAuthority href="#Source"/></authorityRequirement>
    <decisionTable id="T" preferredOrientation="Rule-as-Row" outputLabel="Grade" layout:annotationsWidth="400">
      <input id="I1" label="Score" layout:width="192"><inputExpression id="IE1" typeRef="integer"><text>score</text></inputExpression></input>
      <output id="O1" label="Grade" name="grade" typeRef="string"/>
      <annotation name="Why"/>
      <rule id="R0"><description>note</description><inputEntry id="E0"><text>-</text></inputEntry>
        <outputEntry id="OE0" typeRef="string"><text>"x"</text></outputEntry><annotationEntry><text>why</text></annotationEntry></rule>
    </decisionTable>
  </decision>
  <inputData id="Data" name="Score"><variable id="DV" name="score" typeRef="integer"/></inputData>
  <knowledgeSource id="Source" name="Policy" locationURI="urn:policy"><authorityRequirement id="AR2"><requiredInput href="#Data"/></authorityRequirement>
    <type>text</type><owner href="#d"/></knowledgeSource>
  <textAnnotation id="Note"><text>why</text></textAnnotation>
  <association id="Line"><sourceRef href="#Note"/><targetRef href="#d"/></association>
  <dmndi:DMNDI><dmndi:DMNDiagram id="Diagram"><dmndi:DMNShape id="S" dmnElementRef="d"><dc:Bounds height="80" width="180" x="160" y="100"/></dmndi:DMNShape>
    <dmndi:DMNEdge id="Edge" dmnElementRef="IR"><di:waypoint x="1" y="2"/></dmndi:DMNEdge></dmndi:DMNDiagram></dmndi:DMNDI>
</definitions>`;

test("a file as an editor saves it reads as its table alone, its version tag carried", async () => {
  const saved = await accepted(savedByEditor);
  const reduced = await accepted(dmn(scoreTable(["-"])));
  assert.deepEqual(saved.resources[0]!.decisions, [{ ...reduced.resources[0]!.decisions[0], versionTag: "v1" }]);
  assert.deepEqual(saved.notices, []);
});

test("the schema's own place on the definitions is skipped, anywhere else and under another name refused", async () => {
  const instance = "http://www.w3.org/2001/XMLSchema-instance";
  const location = `s:schemaLocation="${dmn13} DMN13.xsd"`;
  const table = scoreTable(["-"]);
  for (const prefix of ["s", "xsi"]) {
    const placed = dmn(table, ` xmlns:${prefix}="${instance}" ${location.replace("s:", `${prefix}:`)}`);
    assert.deepEqual((await accepted(placed)).resources[0]?.decisions, (await accepted(dmn(table))).resources[0]?.decisions, prefix);
  }
  for (const text of [dmn(table, ` ${location.replace("s:", "xsi:")}`), dmn(table, ` xmlns:s="urn:other" ${location}`),
    dmn(table, ` xmlns:xsi="urn:other" ${location.replace("s:", "xsi:")}`), dmn(table, ` xmlns:s="${instance}" s:nil="true"`),
    dmn(table, ` xmlns:s="${instance}"`).replace(`<decision id="d"`, `<decision id="d" ${location}`)]) {
    assert.equal((await refused(text)).code, ReadRefusalCode.UnknownAttribute, text);
  }
});

test("an editor's attributes are known by their namespace, never by their prefix", async () => {
  const stranger = await refused(savedByEditor.replace("http://camunda.org/schema/modeler/1.0", "urn:other"));
  assert.equal(stranger.code, ReadRefusalCode.UnknownAttribute);
  const prefixed = (attribute: string, namespace: string) =>
    dmn(scoreTable(["-"])).replace(`<decision id="d" name="D">`, `<decision id="d" name="D" xmlns:camunda="${namespace}" camunda:${attribute}>`);
  assert.equal((await refused(prefixed(`historyTimeToLive="5"`, "http://camunda.org/schema/1.0/bpmn"))).code, ReadRefusalCode.UnknownAttribute);
  assert.equal((await refused(prefixed(`other="5"`, "http://camunda.org/schema/1.0/dmn"))).code, ReadRefusalCode.UnknownAttribute);
  assert.equal((await refused(savedByEditor.replaceAll("https://www.omg.org/spec/DMN/20191111/DMNDI/", "urn:drawing"))).code, ReadRefusalCode.UnknownElement);
  const extension = await refused(savedByEditor.replace("<layout:bounds ", "<layout:bounds xmlns:layout=\"urn:other\" "));
  assert.equal(extension.code, ReadRefusalCode.UnknownExtension);
});

test("a history time to live is checked on every decision of the file, one no task names included", async () => {
  const table = dmn(scoreTable(["-"])).replace("</definitions>", `<decision id="unused" name="U" xmlns:c="http://camunda.org/schema/1.0/dmn" c:historyTimeToLive="VALUE">
    <decisionTable id="T2"><output id="O2" name="o" typeRef="string"/><rule id="R9"><outputEntry id="OE9"><text>"x"</text></outputEntry></rule></decisionTable></decision></definitions>`);
  for (const value of ["P5D", "5", "+5", "0"]) assert.deepEqual((await accepted(table.replace("VALUE", value))).facts, [], value);
  // The fact a Process's value records, which admission refuses (`deployment.historyTimeToLive`), without the decision's id.
  for (const value of ["-1", "P5d", "P-1D"]) {
    const { facts, refusedTimesToLive } = await accepted(table.replace("VALUE", value));
    assert.deepEqual(facts, [{ kind: "historyTimeToLiveInvalid", element: null }], value);
    assert.deepEqual(refusedTimesToLive, [{ file: "rules-1.dmn", evidence: `decision "unused": historyTimeToLive "${value}"` }]);
  }
  const both = await accepted([table.replace("VALUE", "P5d"), table.replaceAll(`"unused"`, `"P"`).replaceAll(`"d"`, `"e"`).replace(`"Defs"`, `"Defs2"`).replace("VALUE", "-1")]);
  assert.deepEqual(both.facts, [{ kind: "historyTimeToLiveInvalid", element: null }], "one fact for all, also beside a decision with the Process's id");
  assert.deepEqual(both.refusedTimesToLive, [{ file: "rules-1.dmn", evidence: `decision "unused": historyTimeToLive "P5d"` },
    { file: "rules-2.dmn", evidence: `decision "P": historyTimeToLive "-1"` }]);
});

const listed = (list: string, column = "input") => column === "input"
  ? dmn(scoreTable(["-"])).replace("</inputExpression></input>", `</inputExpression>${list}</input>`)
  : dmn(scoreTable(["-"])).replace(`<output id="O1" name="grade" typeRef="string"/>`, `<output id="O1" name="grade" typeRef="string">${list}</output>`);
const inputValues = `<inputValues id="IV"><text>"gold","silver"</text></inputValues>`;
const outputValues = `<outputValues id="OV"><text>"x","y"</text></outputValues>`;

test("a list of allowed values is skipped with one notice for each task and decision where decision tables are selected, and refused elsewhere", async () => {
  const plain = await accepted(dmn(scoreTable(["-"])));
  const second = ruleTask.replace(`id="R"`, `id="R2"`);
  const both = listed(inputValues).replace(`typeRef="string"/>`, `typeRef="string">${outputValues}</output>`);
  const read_ = await accepted(both, `${ruleTask}${second}`);
  assert.deepEqual(read_.resources[0]!.decisions, plain.resources[0]!.decisions);
  assert.deepEqual(read_.notices, ["R", "R2"].map((element) => ({ code: "reader.valueListIgnored", element, detail: "I1" })));
  assert.deepEqual((await accepted(listed(outputValues, "output"))).notices, [{ code: "reader.valueListIgnored", element: "R", detail: "O1" }]);
  // A decision no task names is never evaluated.
  assert.deepEqual((await accepted(listed(inputValues), ruleTask.replace(`decisionRef="d"`, `decisionRef="other"`))).notices, []);
  for (const text of [listed(inputValues), listed(outputValues, "output")]) {
    const { code, evidence } = await refused(text, ["CIB-AGR-0034"]);
    assert.equal(code, ReadRefusalCode.UnknownElement);
    assert.match(evidence, /^rules-1\.dmn: decision "d": /u);
  }
});

test("a default output is refused with its own code, which says that CIB ignores it", async () => {
  const { code, element, evidence } = await refused(listed(`<defaultOutputEntry id="DO"><text>"z"</text></defaultOutputEntry>`, "output"));
  assert.deepEqual([code, element], ["source.defaultOutputEntry", null], "an element is one of the BPMN source");
  assert.match(evidence, /^rules-1\.dmn: decision "d": .*CIB ignores it/u);
});

test("definitions, an input, an output and a rule need an id, as in CIB", async () => {
  const ok = dmn(scoreTable(["-"]));
  for (const id of ["Defs", "I1", "O1", "R0"]) {
    const { code, evidence } = await refused(ok.replace(` id="${id}"`, ""));
    assert.equal(code, ReadRefusalCode.DecisionSchema, id);
    assert.match(evidence, id === "R0" ? /^rules-1\.dmn: decision "d": rule 1: / : /^rules-1\.dmn: /u);
  }
});

test("an empty id is no id, and a column without one is named by its position", async () => {
  const ok = dmn(scoreTable(["-"]));
  for (const id of ["Defs", "d", "I1", "O1", "R0"]) {
    assert.ok(ok.includes(`id="${id}"`), id);
    assert.equal((await refused(ok.replace(`id="${id}"`, `id=""`))).code, ReadRefusalCode.DecisionSchema, id);
  }
  const second = `</input><input><inputExpression id="IE2" typeRef="integer"><text>x</text></inputExpression></input>`;
  assert.equal((await refused(ok.replace("</input>", second))).evidence, `rules-1.dmn: decision "d": input 2 without an id`);
  assert.equal((await refused(ok.replace(`<output id="O1" `, "<output "))).evidence, `rules-1.dmn: decision "d": output 1 without an id`);
});

// CIB's model reads an empty attribute as an absent one (`DomElementImpl.getAttribute`); CIB deployed `time-to-live-empty`.
test("an empty attribute is read as an absent one", async () => {
  const ok = dmn(scoreTable(["-"])).replace("<definitions ", `<definitions xmlns:c="http://camunda.org/schema/1.0/dmn" `);
  const answer = async (text: string) => {
    const result = await read(text, ruleTask, undefined, cibRelations);
    if (result.kind === "refused") return result.code;
    const { decisionResources: [{ sourceSha256: _own, ...resource }], deploymentFacts } = result.program as Json;
    return { resource, deploymentFacts };
  };
  const typed = ` typeRef="integer"><text>score</text>`;
  const output = `<output id="O1" name="grade" typeRef="string"/>`;
  const different: string[] = [];
  for (const [place, empty, absent] of [
    [`<decision id="d" name="D">`, `<decision id="d" name="D" c:historyTimeToLive="">`, `<decision id="d" name="D">`],
    [`<decision id="d" name="D">`, `<decision id="d" name="D" c:versionTag="">`, `<decision id="d" name="D">`],
    [`<input id="I1" `, `<input id="I1" c:inputVariable="" `, `<input id="I1" `],
    ["<definitions ", `<definitions expressionLanguage="" `, "<definitions "],
    [typed, ` expressionLanguage=""${typed}`, typed],
    [typed, ` typeRef=""><text>score</text>`, "><text>score</text>"],
    [output, `<output id="O1" name="grade" typeRef=""/>`, `<output id="O1" name="grade"/>`],
    [output, `<output id="O1" name="" typeRef="string"/>`, `<output id="O1" typeRef="string"/>`],
    ["<inputEntry ", `<inputEntry expressionLanguage="" `, "<inputEntry "],
    ["<outputEntry ", `<outputEntry expressionLanguage="" `, "<outputEntry "],
  ] as const) {
    assert.ok(ok.includes(place), place);
    if (!isDeepStrictEqual(await answer(ok.replace(place, empty)), await answer(ok.replace(place, absent)))) different.push(empty);
  }
  assert.deepEqual(different, []);
});

test("an empty attribute the schema refuses stays refused, and one it only wants to be there is enough", async () => {
  const ok = dmn(scoreTable(["-"]));
  for (const attribute of [`hitPolicy=""`, `hitPolicy="COLLECT" aggregation=""`]) {
    assert.equal((await refused(ok.replace(`<decisionTable id="T">`, `<decisionTable id="T" ${attribute}>`))).code, ReadRefusalCode.DecisionSchema, attribute);
  }
  assert.deepEqual((await accepted(ok.replace(`name="D"`, `name=""`))).facts, []);
  const reference = `<informationRequirement id="IR"><requiredDecision href=""/></informationRequirement>`;
  const [read] = (await accepted(ok.replace("<decisionTable ", `${reference}<decisionTable `))).resources;
  assert.deepEqual((read!.decisions as Json[])[0]!.requires, [""], "which admission refuses as every required decision");
  const inputVariable = await refused(ok.replace(`<input id="I1" `, `<input id="I1" xmlns:c="http://camunda.org/schema/1.0/dmn" c:inputVariable="x" `));
  assert.equal(inputVariable.code, ReadRefusalCode.UnknownAttribute);
});

test("two files with one definitions id are refused where each holds more than one decision", async () => {
  const file = (...ids: string[]) => dmn("").replace(/<decision [^]*<\/decision>/u, ids.map((id) => `<decision id="${id}" name="D"><decisionTable id="T_${id}">
    <output id="O_${id}" name="o" typeRef="string"/></decisionTable></decision>`).join(""));
  const { code, evidence } = await refused([file("d", "e"), file("f", "g")]);
  assert.equal(code, "source.duplicateDefinitionsId");
  assert.match(evidence, /rules-1\.dmn.*rules-2\.dmn/u);
  assert.equal((await accepted([file("d"), file("f")])).resources.length, 2);
  assert.equal((await accepted([file("d", "e"), file("f")])).resources.length, 2);
  assert.equal((await accepted([file("d", "e"), file("f", "g").replace(`id="Defs"`, `id="Others"`)])).resources.length, 2);
});

// moddle keeps the last of two single children without a warning; CIB's schema refuses the file.
test("a single child that is there twice is refused, never read as its last one", async () => {
  const table = `<decisionTable id="T2"><output id="O2" name="o" typeRef="string"/></decisionTable>`;
  const ok = dmn(scoreTable(["-"]));
  const requirement = `<informationRequirement id="IR"><requiredDecision href="#a"/><requiredDecision href="#b"/></informationRequirement>`;
  for (const [text, what] of [
    [ok.replace("<text>-</text>", "<text>&gt; 5</text><text>&lt; 1</text>"), "2 text"],
    [ok.replace("</inputExpression>", `</inputExpression><inputExpression id="IE2" typeRef="integer"><text>other</text></inputExpression>`), "2 inputExpression"],
    [ok.replace("</decision>", `${table}</decision>`), "2 decisionLogic"],
    [ok.replace("</decision>", `<literalExpression id="L"><text>1</text></literalExpression></decision>`), "2 decisionLogic"],
    [ok.replace("<decisionTable ", `${requirement}<decisionTable `), "2 requiredDecision"],
  ] as const) {
    const { code, evidence } = await refused(text);
    assert.equal(code, ReadRefusalCode.DecisionSchema, text);
    assert.match(evidence, new RegExp(`^rules-1\\.dmn: decision "d": .*${what}`, "u"));
  }
});

test("what looks like a harmless neighbour and is none stays refused", async () => {
  const decision = `<decision id="d" name="D">`;
  const ok = dmn(scoreTable(["-"]));
  const required = await accepted(ok.replace(decision, `${decision}<informationRequirement id="A"><requiredInput href="#i"/></informationRequirement>
    <informationRequirement id="B"><requiredDecision href="#e"/></informationRequirement>`));
  // Admission refuses the program for it (`decision.requirements`).
  assert.deepEqual(required.resources[0]!.decisions[0].requires, ["#e"]);
  for (const requirement of ["", `<requiredInput href="#i"/><requiredDecision href="#e"/>`]) {
    assert.equal((await refused(ok.replace(decision, `${decision}<informationRequirement id="A">${requirement}</informationRequirement>`))).code,
      ReadRefusalCode.DecisionSchema);
  }
  const beside = (element: string) => ok.replace("  <decision ", `${element}<decision `);
  for (const text of [
    beside(`<businessKnowledgeModel id="BKM" name="B"/>`),
    beside(`<import name="I" namespace="urn:i" importType="urn:t"/>`),
    beside(`<itemDefinition id="Item" name="I"><typeRef>string</typeRef></itemDefinition>`),
    beside(`<decisionService id="S" name="S"/>`),
    ok.replace(decision, `${decision}<knowledgeRequirement id="K"><requiredKnowledge href="#BKM"/></knowledgeRequirement>`),
  ]) {
    const { code, evidence } = await refused(text);
    assert.equal(code, ReadRefusalCode.ParserWarning);
    assert.match(evidence, /^rules-1\.dmn: [^]*line: [0-9]+/u);
  }
  // Carried for admission to refuse: another language (`decision.expressionLanguage`, `decision.feel`) and an empty output (`decision.blankOutput`).
  assert.equal((await accepted(ok.replace(` id="Defs"`, ` id="Defs" expressionLanguage="juel"`))).resources[0]!.expressionLanguage, "juel");
  assert.deepEqual((await accepted(dmn(scoreTable(["-"], [""])))).resources[0]!.decisions[0].logic.table.value.rules[0].outputs, ["blank"]);
});

test("a refusal inside a rule names the file, the decision and the rule", async () => {
  const { evidence } = await refused(dmn(scoreTable(["-", "-"])).replace(`<inputEntry id="E1"><text>-</text></inputEntry>`, `<inputEntry id="E1"/>`));
  assert.match(evidence, /^rules-1\.dmn: decision "d": rule 2 \(R1\): /u);
});

test("the root element is the first one outside the comments, whatever they quote", async () => {
  const good = dmn(scoreTable(["-"]));
  const plain = await resource(good);
  const beside = (text: string) => good.replace("<definitions ", `${text}<definitions `);
  for (const text of [
    beside("<!-- by <sales@example.org> -->"),
    beside(`<!-- was <definitions xmlns="http://www.omg.org/spec/DMN/20151101/dmn.xsd"> -->`),
    beside("<?editor <definitions>?>"),
    good.replace(`name="Decisions"`, `name="a > b"`).replace(` xmlns="${dmn13}"`, "").replace(` namespace="urn:t"`, ` namespace="urn:t" xmlns="${dmn13}"`),
  ]) {
    const { sourceSha256: _, ...read_ } = await resource(text);
    assert.deepEqual({ sourceSha256: plain.sourceSha256, ...read_ }, plain, text.slice(0, 160));
  }
  for (const text of ["<!-- <definitions> -->", "", `<other xmlns="${dmn13}"/>`, `<definitionsX xmlns="${dmn13}"/>`]) {
    const { code, evidence } = await refused(text);
    assert.deepEqual([code, evidence], [ReadRefusalCode.ParserFailure, "rules-1.dmn: no DMN definitions root"], text);
  }
});

test("the time to find the root element does not grow with the square of the file", async () => {
  for (const text of [`<${"a".repeat(60_000)}`, "<".repeat(60_000), `<a${" b".repeat(30_000)}>`, `<definitions${" ".repeat(60_000)}`]) {
    const before = process.cpuUsage();
    assert.equal((await refused(text)).code, ReadRefusalCode.ParserFailure);
    // 60,000 letters took 5.6 s when every length of the name was tried (2026-12-28); a linear reading takes a few milliseconds.
    assert.ok(process.cpuUsage(before).user < 1_000_000, text.slice(0, 20));
  }
});

test("a refusal shortens a long id and never repeats what a file holds at length", async () => {
  const long = `d${"x".repeat(5_000)}y`;
  const { evidence } = await refused(dmn(scoreTable(["-"])).replace(`<decision id="d"`, `<decision id="${long}"`).replace(`<rule id="R0">`, "<rule>"));
  assert.equal(evidence, `rules-1.dmn: decision "d${"x".repeat(50)}...${"x".repeat(25)}y": rule 1: a rule without an id`);
  const policy = await refused(dmn(scoreTable(["-"])).replace(`<decisionTable id="T"`, `<decisionTable id="T" hitPolicy="${long}"`));
  assert.equal(policy.code, ReadRefusalCode.DecisionSchema);
  assert.ok(policy.evidence.length < 1_200, String(policy.evidence.length));
});
