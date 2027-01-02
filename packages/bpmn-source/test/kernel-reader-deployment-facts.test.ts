/**
 * The reader's deployment facts (`Program.deploymentFacts`): each source form CIB refuses deploying although BPMN 2.0.2
 * or the Camunda extension schema allows it, in content the IL carries nothing else of, recorded with the element it is
 * about whatever the profile, and none recorded for the corrected form beside it. Admission alone decides by the
 * profile's `deploymentErrors` (CIB-LIM-0075); the CIB line each form fails at is cited on its kind
 * (`Kernel.DeploymentFactKind`).
 */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { test } from "node:test";

import { kernelProfileOptions, readKernelProgram } from "@bpmn-lean/bpmn-source";
import type { KernelSource } from "@bpmn-lean/bpmn-source";

const namespaces = [
  `xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL"`,
  `xmlns:camunda="http://camunda.org/schema/1.0/bpmn"`,
  `xmlns:bpmndi="http://www.omg.org/spec/BPMN/20100524/DI"`,
  `xmlns:dc="http://www.omg.org/spec/DD/20100524/DC"`,
  `xmlns:di="http://www.omg.org/spec/DD/20100524/DI"`,
].join(" ");

const flow = (id: string, source: string, target: string): string =>
  `<bpmn:sequenceFlow id="${id}" sourceRef="${source}" targetRef="${target}"/>`;
/** `S -> T -> E`, where `T` is the given Task element. */
const around = (task: string): string =>
  `<bpmn:startEvent id="S"/>${task}<bpmn:endEvent id="E"/>${flow("f1", "S", "T")}${flow("f2", "T", "E")}`;
const plain = around(`<bpmn:task id="T"/>`);

/** A Definitions of `roots`, the process `P` holding `body`, then `after` (diagrams, a second collaboration). */
function model(body: string, roots = "", after = ""): string {
  return `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions ${namespaces} id="D" targetNamespace="urn:t">${roots}<bpmn:process id="P" isExecutable="true">${body}</bpmn:process>${after}</bpmn:definitions>`;
}

async function factsOf(xml: string, relations: readonly string[] = []): Promise<unknown> {
  const read = await readKernelProgram({
    bytes: new TextEncoder().encode(xml),
    overlay: null,
    profile: "deployment-facts",
    limits: { maxBytes: 1 << 20 },
  }, kernelProfileOptions(relations));
  assert.equal(read.kind, "read", JSON.stringify(read));
  return (read as unknown as { program: { deploymentFacts: unknown } }).program.deploymentFacts;
}

const extensions = (inner: string): string => `<bpmn:extensionElements>${inner}</bpmn:extensionElements>`;
const io = (inner = ""): string => `<camunda:inputOutput>${inner}</camunda:inputOutput>`;
const userTask = (inner: string): string => around(`<bpmn:userTask id="T">${extensions(inner)}</bpmn:userTask>`);
const field = (constraints: string): string =>
  `<camunda:formData><camunda:formField id="f" type="string"><camunda:validation>${constraints}</camunda:validation></camunda:formField></camunda:formData>`;
const fieldWith = (attributes: string): string =>
  `<camunda:formData><camunda:formField id="f" ${attributes}/></camunda:formData>`;
const diagram = (plane: string, shown: string): string =>
  `<bpmndi:BPMNDiagram id="DG"><bpmndi:BPMNPlane id="PL"${plane}>${shown}</bpmndi:BPMNPlane></bpmndi:BPMNDiagram>`;
const shape = (attributes: string): string =>
  `<bpmndi:BPMNShape id="Sh"${attributes}><dc:Bounds x="0" y="0" width="10" height="10"/></bpmndi:BPMNShape>`;
const edge = (attributes: string): string =>
  `<bpmndi:BPMNEdge id="Ed"${attributes}><di:waypoint x="0" y="0"/><di:waypoint x="1" y="0"/></bpmndi:BPMNEdge>`;
const collaboration = (id: string): string =>
  `<bpmn:collaboration id="${id}"><bpmn:participant id="${id}p" processRef="P"/></bpmn:collaboration>`;
/** `T` becomes an embedded Sub-Process beside the Event Sub-Process `K`, whose extension elements are `inner`. */
const eventSubProcess = (inner: string): string => around(`<bpmn:subProcess id="T"><bpmn:startEvent id="TS"/><bpmn:endEvent id="TE"/>${flow("t1", "TS", "TE")}`
  + `<bpmn:subProcess id="K" triggeredByEvent="true">${inner}<bpmn:startEvent id="KS"><bpmn:timerEventDefinition><bpmn:timeDuration>PT1M</bpmn:timeDuration></bpmn:timerEventDefinition></bpmn:startEvent>`
  + `<bpmn:endEvent id="KE"/>${flow("k1", "KS", "KE")}</bpmn:subProcess></bpmn:subProcess>`);

type Row = Readonly<{ kind: string; element: string | null; description: string; recorded: string; control: string }>;

const rows: readonly Row[] = [
  {
    kind: "signalNameRepeated", element: "G2", description: "a root Signal repeating an earlier Signal's name",
    recorded: model(plain, `<bpmn:signal id="G1" name="g"/><bpmn:signal id="G2" name="g"/>`),
    control: model(plain, `<bpmn:signal id="G1" name="g"/><bpmn:signal id="G2" name="h"/>`),
  },
  {
    kind: "signalWithoutId", element: null, description: "a root Signal without an id",
    recorded: model(plain, `<bpmn:signal name="g"/>`), control: model(plain, `<bpmn:signal id="G" name="g"/>`),
  },
  {
    kind: "signalWithoutName", element: "G", description: "a root Signal without a name",
    recorded: model(plain, `<bpmn:signal id="G"/>`), control: model(plain, `<bpmn:signal id="G" name="g"/>`),
  },
  {
    kind: "errorWithoutId", element: null, description: "a root Error without an id",
    recorded: model(plain, `<bpmn:error errorCode="X"/>`), control: model(plain, `<bpmn:error id="R" errorCode="X"/>`),
  },
  {
    kind: "escalationWithoutId", element: null, description: "a root Escalation without an id",
    recorded: model(plain, `<bpmn:escalation escalationCode="X"/>`), control: model(plain, `<bpmn:escalation id="X1" escalationCode="X"/>`),
  },
  {
    kind: "messageNameUnparsed", element: "M", description: "an unreferenced root Message whose name JUEL does not parse",
    recorded: model(plain, `<bpmn:message id="M" name="\${a +}"/>`), control: model(plain, `<bpmn:message id="M" name="\${a + 1}"/>`),
  },
  {
    kind: "signalNameUnparsed", element: "G", description: "an unreferenced root Signal whose name JUEL does not parse",
    recorded: model(plain, `<bpmn:signal id="G" name="\${a +}"/>`), control: model(plain, `<bpmn:signal id="G" name="\${a + 1}"/>`),
  },
  {
    kind: "collaborationRepeated", element: "C2", description: "a second Collaboration",
    recorded: model(plain, collaboration("C1") + collaboration("C2")), control: model(plain, collaboration("C1")),
  },
  {
    kind: "planeWithoutElement", element: "PL", description: "a BPMNPlane without bpmnElement",
    recorded: model(plain, "", diagram("", "")), control: model(plain, "", diagram(` bpmnElement="P"`, "")),
  },
  {
    kind: "shapeWithoutElement", element: "Sh", description: "a BPMNShape without bpmnElement",
    recorded: model(plain, "", diagram(` bpmnElement="P"`, shape(""))),
    control: model(plain, "", diagram(` bpmnElement="P"`, shape(` bpmnElement="T"`))),
  },
  {
    kind: "edgeWithoutElement", element: "Ed", description: "a BPMNEdge without bpmnElement",
    recorded: model(plain, "", diagram(` bpmnElement="P"`, edge(""))),
    control: model(plain, "", diagram(` bpmnElement="P"`, edge(` bpmnElement="f1"`))),
  },
  {
    kind: "inputOutputRepeated", element: "T", description: "a second camunda:inputOutput of one element",
    recorded: model(userTask(io() + io())),
    control: model(userTask(io(`<camunda:inputParameter name="a">b</camunda:inputParameter>`))),
  },
  {
    kind: "eventSubProcessInputOutput", element: "K", description: "an empty camunda:inputOutput on an Event Sub-Process",
    recorded: model(eventSubProcess(extensions(io()))), control: model(eventSubProcess("")),
  },
  {
    kind: "formDataRepeated", element: "T", description: "a second camunda:formData of one element",
    recorded: model(userTask(`<camunda:formData/><camunda:formData/>`)), control: model(userTask(`<camunda:formData/>`)),
  },
  {
    kind: "validatorWithoutConfig", element: "T", description: "a form field's validator constraint with an empty config",
    recorded: model(userTask(field(`<camunda:constraint name="validator" config=""/>`))),
    control: model(userTask(field(`<camunda:constraint name="validator" config="org.example.Check"/>`))),
  },
  {
    kind: "constraintUnregistered", element: "T", description: "a form field constraint no default validator has",
    recorded: model(userTask(field(`<camunda:constraint name="pattern" config="x"/>`))),
    control: model(userTask(field(`<camunda:constraint name="maxlength" config="3"/>`))),
  },
  {
    // CIB-LIM-0098: the control's label is an expression too, which parses.
    kind: "labelUnparsed", element: "T", description: "a form field whose label JUEL does not parse",
    recorded: model(userTask(fieldWith(`type="string" label="\${missing"`))),
    control: model(userTask(fieldWith(`type="string" label="\${'Decision'}"`))),
  },
  {
    kind: "defaultValueUnparsed", element: "T", description: "a form field whose defaultValue JUEL does not parse",
    recorded: model(userTask(fieldWith(`type="long" defaultValue="\${1 +}"`))),
    control: model(userTask(fieldWith(`type="long" defaultValue="\${1 + 1}"`))),
  },
  {
    kind: "datePatternRejected", element: "T", description: "a date form field whose datePattern SimpleDateFormat rejects",
    recorded: model(userTask(fieldWith(`type="date" datePattern="yyyy-qq"`))),
    control: model(userTask(fieldWith(`type="date" datePattern="yyyy-MM"`))),
  },
  {
    // CIB compiles a datePattern only on a `date` field (`FormTypes.java:49`), so the same pattern elsewhere is inert.
    kind: "datePatternRejected", element: "T", description: "a rejected datePattern, recorded on a date field only",
    recorded: model(userTask(fieldWith(`type="date" datePattern="'open"`))),
    control: model(userTask(fieldWith(`type="string" datePattern="'open"`))),
  },
];

for (const row of rows) {
  test(`deployment facts: ${row.description} is recorded as ${row.kind}`, async () => {
    assert.deepEqual(await factsOf(row.recorded), [{ kind: row.kind, element: row.element }]);
    // The reader records the same fact under a CIB profile: it reads no profile option to find one.
    assert.deepEqual(await factsOf(row.recorded, ["CIB-LIM-0075"]), [{ kind: row.kind, element: row.element }]);
    assert.deepEqual(await factsOf(row.control), [], "the corrected form records none");
  });
}

test("deployment facts: a date pattern is rejected exactly where Java 21's SimpleDateFormat.compile throws", async () => {
  // `SimpleDateFormat.compile` and `encode`: an unquoted ASCII letter outside `patternChars`, an unterminated quote and a
  // run of four or more `X` throw; two quotes are one literal quote, inside quoted text too; other characters are literal.
  const rejected = ["yyyy-qq", "b", "'open", "yyyy'", "XXXX", "''''XXXX"];
  const accepted = ["yyyy-MM-dd", "dd.MM.yyyy HH:mm:ss.SSS", "''", "'o''clock' h", "XXX", "XX-XX", "X'a'XXX", "äöü yyyy", "EEEE, MMMM L u"];
  const recorded = async (pattern: string): Promise<boolean> =>
    ((await factsOf(model(userTask(fieldWith(`type="date" datePattern="${pattern}"`))))) as readonly unknown[]).length > 0;
  for (const pattern of rejected) assert.equal(await recorded(pattern), true, pattern);
  for (const pattern of accepted) assert.equal(await recorded(pattern), false, pattern);
});

test("deployment facts: a Signal repeating a name is recorded once per Signal, and only after an earlier Signal with an id", async () => {
  // CIB compares a Signal only with the Signals it stored, each having an id and a name (`BpmnParse.java:478-492`).
  assert.deepEqual(await factsOf(model(plain, `<bpmn:signal name="g"/><bpmn:signal id="G2" name="g"/><bpmn:signal id="G3" name="g"/>`)),
    [{ kind: "signalWithoutId", element: null }, { kind: "signalNameRepeated", element: "G3" }]);
});

test("deployment facts: a Shape whose bpmnElement is empty is refused by the reader under every profile, before any fact", async () => {
  // CIB reads an empty attribute as an absent one (`BpmnParse.java:4610-4612`); the empty reference resolves to no element,
  // which the reader refuses (a parser warning, or `source.reference` where a relation admits the warning).
  for (const relations of [[], ["CIB-LIM-0075"]]) {
    const read = await readKernelProgram({
      bytes: new TextEncoder().encode(model(plain, "", diagram(` bpmnElement="P"`, shape(` bpmnElement=""`)))),
      overlay: null,
      profile: "deployment-facts",
      limits: { maxBytes: 1 << 20 },
    }, kernelProfileOptions(relations));
    assert.equal(read.kind === "refused" ? read.element : read.kind, "Sh");
  }
});

test("deployment facts: a Process's historyTimeToLive CIB's parse refuses under enforcement is recorded on that Process", async () => {
  // `ParseUtil.java:37-74`: `P<int>D` or a Java `Integer.parseInt` of 0 or more; the kernel reads ASCII digits only and no
  // line terminator after `P<int>D`, refusing the further spellings CIB accepts under the same code.
  const ttl = (value: string, executable = "true"): string =>
    model(plain).replace(`<bpmn:process id="P" isExecutable="true">`, `<bpmn:process id="P" isExecutable="${executable}" camunda:historyTimeToLive="${value}">`);
  const refused = [{ kind: "historyTimeToLiveInvalid", element: "P" }];
  for (const value of ["", "P-1D", "P+5D", "-1", "P5d", " 5", "P99999999999D", "2147483648", "+", "٣", "5.0", "P5D&#10;"]) {
    assert.deepEqual(await factsOf(ttl(value)), refused, JSON.stringify(value));
  }
  for (const value of ["P5D", "5", "+5", "-0", "007", "P007D", "2147483647", "P2147483647D"]) {
    assert.deepEqual(await factsOf(ttl(value)), [], value);
  }
});

/** What the reader says of the days of `xml`'s own Process, and its notices about days. */
async function daysOf(xml: string, overlay: KernelSource["overlay"] = null): Promise<unknown> {
  const read = await readKernelProgram({ bytes: new TextEncoder().encode(xml), overlay, profile: "history-days", limits: { maxBytes: 1 << 20 } }, kernelProfileOptions([]));
  assert.ok(read.kind === "read", JSON.stringify(read));
  return [read.historyTimeToLive, read.notices.map(({ code, element, detail }) => [code, element, detail])];
}

const withDays = (value: string): string => model(plain).replace(`<bpmn:process id="P"`, `<bpmn:process id="P" camunda:historyTimeToLive="${value}"`);

test("a Process's days of history are a number, none or not understood, and no other answer passes for none", async () => {
  for (const [value, days] of [["P180D", 180], ["5", 5], ["+5", 5], ["007", 7], ["0", 0], ["-0", 0], ["P0D", 0], ["2147483647", 2147483647]] as const) {
    // The strict comparison tells a negative zero from zero.
    assert.deepEqual(await daysOf(withDays(value)), [{ kind: "days", days }, []], value);
  }
  assert.deepEqual(await daysOf(model(plain)), [{ kind: "none" }, []], "only an attribute that is not there is none");
  for (const text of ["P1Y", "", " 5", "-1", "P5d", "2147483648", "${days}"]) {
    assert.deepEqual(await daysOf(withDays(text)), [{ kind: "notUnderstood", text }, [["reader.historyDaysNotUnderstood", "P", JSON.stringify(text)]]], JSON.stringify(text));
  }
});

test("a text in place of the days is told in at most 80 letters, and a line end in it breaks no line of the notice", async () => {
  const [state, notices] = await daysOf(withDays("x".repeat(5_000))) as [{ text: string }, [string, string, string][]];
  assert.equal(state.text.length, 80);
  assert.equal(notices[0]?.[2], JSON.stringify(state.text));
  assert.deepEqual(await daysOf(withDays("P5D&#10;")), [{ kind: "notUnderstood", text: "P5D\n" }, [["reader.historyDaysNotUnderstood", "P", `"P5D\\n"`]]]);
  assert.deepEqual((await daysOf(withDays("5&#xD800;")) as [unknown])[0], { kind: "notUnderstood", text: "5\uFFFD" }, "half a letter, which no store can keep");
});

test("the days are those of the Process that the version stands for, and one notice for the file tells what others say that is not the same", async () => {
  const beside = (xml: string, ...others: readonly (readonly [string, string])[]): string => xml.replace("</bpmn:definitions>", `${others.map(([id, attribute]) =>
    `<bpmn:process id="${id}" isExecutable="true"${attribute}><bpmn:startEvent id="${id}S"/><bpmn:endEvent id="${id}E"/>${flow(`${id}f`, `${id}S`, `${id}E`)}</bpmn:process>`).join("")}</bpmn:definitions>`);
  const ttl = (value: string): string => ` camunda:historyTimeToLive="${value}"`;
  const elsewhere = (detail: string) => [["reader.historyDaysOfOtherProcess", "P", detail]];
  const five = { kind: "days", days: 5 };
  assert.deepEqual(await daysOf(beside(withDays("P5D"), ["Q", ""])), [five, []]);
  assert.deepEqual(await daysOf(beside(withDays("P5D"), ["Q", ttl("P30D")])), [five, elsewhere(`Q "P30D"`)]);
  assert.deepEqual(await daysOf(beside(withDays("P5D"), ["Q", ttl("P5D")], ["R", ttl("5")])), [five, []], "the same days, however they are written");
  assert.deepEqual(await daysOf(beside(withDays("P5D"), ["Q", ttl("5")], ["R", ttl("6")])), [five, elsewhere(`R "6"`)], "only the one that differs is named");
  assert.deepEqual(await daysOf(beside(withDays("P5d"), ["Q", ttl("P5d")])),
    [{ kind: "notUnderstood", text: "P5d" }, [["reader.historyDaysNotUnderstood", "P", `"P5d"`], ...elsewhere(`Q "P5d"`)]], "what was not understood is the same as nothing");
  assert.deepEqual(await daysOf(beside(withDays("P5D"), ["Q", ttl("P5d")])), [five, elsewhere(`Q "P5d"`)]);
  assert.deepEqual(await daysOf(beside(model(plain), ["Q", ttl("P3650D")])), [{ kind: "none" }, elsewhere(`Q "P3650D"`)], "the version names no days although its file does");
  assert.deepEqual(await daysOf(beside(model(plain), ["Q", ttl("1")], ["R", ttl("2")], ["X", ttl("")], ["U", ttl("4")], ["V", ttl("5")])),
    [{ kind: "none" }, elsewhere(`Q "1", R "2", X "", and 2 more`)]);
  assert.deepEqual(await factsOf(beside(model(plain), ["Q", ttl("P5d")])), [{ kind: "historyTimeToLiveInvalid", element: "Q" }], "the CIB profiles refuse it as before");
});

test("days under a name that the profile does not read are not understood, and leave the program as it was", async () => {
  const operaton = "http://operaton.org/schema/1.0/bpmn";
  const bytes = new TextEncoder().encode(JSON.stringify({ kind: "bpmnSourceOverlay", id: "o", semanticProfile: "history-days", effectBindings: [],
    inertAttributes: [{ elementType: "bpmn:Process", expandedName: { namespaceUri: operaton, localName: "historyTimeToLive" } }] }));
  const overlay = { id: "o", bytes, sha256: createHash("sha256").update(bytes).digest("hex") };
  const other = (attributes: string): string => model(plain).replace(`<bpmn:process id="P"`, `<bpmn:process id="P" xmlns:operaton="${operaton}"${attributes}`);
  const foreign = ` operaton:historyTimeToLive="P3650D"`;
  const notUnderstood = [{ kind: "notUnderstood", text: "P3650D" }, [["reader.historyDaysNameNotRead", "P", `operaton:historyTimeToLive="P3650D"`]]];
  assert.deepEqual(await daysOf(other(foreign), overlay), notUnderstood, "an operator's default must not reach what the model keeps for ten years");
  assert.deepEqual(await daysOf(other(foreign)), notUnderstood);
  assert.deepEqual(await daysOf(other(` xmlns:activiti="http://activiti.org/bpmn" activiti:historyTimeToLive="P9D"`)),
    [{ kind: "notUnderstood", text: "P9D" }, [["reader.historyDaysNameNotRead", "P", `activiti:historyTimeToLive="P9D"`]]]);
  const unread = (detail: string) => ["reader.historyDaysNameNotRead", "P", detail];
  const long = `operaton:historyTimeToLive="P3650D"`;
  assert.deepEqual(await daysOf(other(`${foreign} camunda:historyTimeToLive="P5D"`), overlay), [{ kind: "days", days: 5 }, [unread(long)]], "the name that is read decides, and the other is told");
  assert.deepEqual(await daysOf(other(`${foreign} camunda:historyTimeToLive="3650"`), overlay), [{ kind: "days", days: 3650 }, []], "the same days, however they are written");
  assert.deepEqual(await daysOf(other(`${foreign} camunda:historyTimeToLive="P5d"`), overlay),
    [{ kind: "notUnderstood", text: "P5d" }, [["reader.historyDaysNotUnderstood", "P", `"P5d"`], unread(long)]]);
  const second = `<bpmn:process id="Q" isExecutable="true" camunda:historyTimeToLive="P5D"${foreign}><bpmn:startEvent id="QS"/><bpmn:endEvent id="QE"/>${flow("Qf", "QS", "QE")}</bpmn:process></bpmn:definitions>`;
  assert.deepEqual(await daysOf(other(` camunda:historyTimeToLive="P5D"`).replace("</bpmn:definitions>", second).replace("<bpmn:definitions", `<bpmn:definitions xmlns:operaton="${operaton}"`), overlay),
    [{ kind: "days", days: 5 }, [["reader.historyDaysOfOtherProcess", "P", `Q ${long}`]]], "nor does another Process say it in silence");

  const programOf = async (xml: string): Promise<unknown> => {
    const read = await readKernelProgram({ bytes: new TextEncoder().encode(xml), overlay, profile: "history-days", limits: { maxBytes: 1 << 20 } }, kernelProfileOptions([]));
    assert.ok(read.kind === "read", JSON.stringify(read));
    const program = read.program as Readonly<{ identity: Readonly<Record<string, unknown>> }>;
    return { ...program, identity: { ...program.identity, sourceSha256: "" } };
  };
  assert.deepEqual(await programOf(other(foreign)), await programOf(other("")), "what an overlay declares inert is neither in the program nor refused");
});
