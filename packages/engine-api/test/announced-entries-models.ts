/**
 * Models of one User Task `T` for `announced-entries.integration-test.ts`: what the task copies out, where it stands and what its
 * instance holds as it opens, each combined with each. They are no scenarios, since they ask how the engine's own announcement and its
 * own answer agree, and no CIB answer says anything of that.
 */
import type { JsonValue } from "@bpmn-lean/kernel";

export const cib = "cibseven-2.2.0";
export const standard = "bpmn-2.0.2";
const profileNames = [cib, standard] as const;

/** What becomes of a completion without entries, by what the task and its instance have. */
export type TrialKind = "nothingNeeded" | "alwaysRefused" | "itemOfRepeatedTask" | "standInMissing" | "standInPresent" | "standInCovered";

export type AnnouncedModel = Readonly<{
  name: string;
  profile: typeof cib | typeof standard;
  /** The files in the order of their deployment, each by the key of its Process; an instance of the last one is started. */
  files: readonly Readonly<{ key: string; text: string }>[];
  variables: JsonValue;
  /** The kind of trial that each `T` is as it opens for the first time, and how many of them open then. */
  kind: TrialKind;
  opening: number;
}>;

/** What the instance holds of the names that `T` copies: nothing, a variable of each, one without a value, or one in an outer scope and one in a nearer. */
const holdings = ["nothing", "variable", "null", "covered"] as const;
type Held = typeof holdings[number];

const parameters = (names: readonly string[], text: (name: string) => string, written: Shape["written"] = {}): string => names.length + Object.keys(written).length === 0 ? ""
  : `<camunda:inputOutput>${names.map((name) => `<camunda:inputParameter name="${name}">${text(name)}</camunda:inputParameter>`).join("")}${
    Object.entries(written).map(([name, value]) => `<camunda:outputParameter name="${name}">${value}</camunda:outputParameter>`).join("")}</camunda:inputOutput>`;
const extended = (inside: string): string => inside === "" ? "" : `<extensionElements>${inside}</extensionElements>`;

type Shape = Readonly<{
  name: string;
  /** The copies out of `T`, each by the Data Output it reads and the item it writes: `Far` and `Beside` of the Process, `Near` of the scope around `T`. */
  copies: readonly (readonly [from: string, to: "Near" | "Far" | "Beside"])[];
  fields: readonly string[];
  /** The names of inputs of `T` that are none of its entries. */
  inputs?: readonly string[];
  /** What output parameters of `T` write, by the name each writes. */
  written?: Readonly<Record<string, string>>;
  profiles?: readonly AnnouncedModel["profile"][];
}>;

const shapes: readonly Shape[] = [
  { name: "no entry", copies: [], fields: ["Other"] },
  { name: "one entry without a form", copies: [["A", "Far"]], fields: [] },
  { name: "one entry with its form", copies: [["A", "Near"]], fields: ["A"] },
  { name: "two entries, the form lacking one", copies: [["A", "Far"], ["B", "Near"]], fields: ["A"] },
  { name: "one entry copied to two places beside another", copies: [["A", "Far"], ["B", "Beside"], ["A", "Near"]], fields: [] },
  { name: "an input over the target", copies: [["A", "Near"]], fields: [], inputs: ["Near"], profiles: [cib] },
  { name: "two entries copied to one place", copies: [["A", "Far"], ["B", "Far"]], fields: [] },
  { name: "two entries copied to one place, the first to another too", copies: [["A", "Near"], ["A", "Far"], ["B", "Far"]], fields: ["B"] },
  { name: "an output parameter over the target", copies: [["A", "Far"]], fields: [], written: { Far: "the parameter" } },
  { name: "an output parameter that passes an entry on over its own target", copies: [["A", "Far"]], fields: [], written: { Far: "${A}" } },
  { name: "an output parameter that passes another entry on", copies: [["A", "Far"], ["B", "Beside"]], fields: [], written: { Far: "${B}" } },
  { name: "an output parameter that computes from the entry", copies: [["A", "Far"], ["B", "Beside"]], fields: [], written: { Far: "Dear ${A}", Beside: "the parameter" }, profiles: [cib] },
  { name: "output parameters that read what others wrote", copies: [["A", "Far"], ["B", "Beside"]], fields: ["A"], written: { B: "${A}", Far: "Dear ${B}", Beside: "${Far}" }, profiles: [cib] },
  { name: "a list of the entry", copies: [["A", "Far"]], fields: ["B"], written: { Far: "<camunda:list><camunda:value>${A}</camunda:value></camunda:list>", B: "the parameter" }, profiles: [cib] },
  { name: "an input of the name of a field", copies: [["A", "Near"]], fields: ["B"], inputs: ["B"], profiles: [cib] },
  { name: "an output parameter without a value over one of two targets", copies: [["A", "Far"], ["A", "Near"]], fields: ["A"], written: { Far: "${null}" }, profiles: [cib] },
  { name: "an output parameter under the name of the entry", copies: [["A", "Near"]], fields: [], written: { A: "the parameter" }, profiles: [cib] },
  { name: "an output parameter that reads what is no entry", copies: [["A", "Far"]], fields: [], written: { Beside: "${Other}" }, profiles: [standard] },
  { name: "an output parameter under the name of an entry that goes nowhere else", copies: [["A", "Far"], ["B", "Far"]], fields: [], written: { A: "the parameter" }, profiles: [cib] },
];

const flows = (...ids: readonly string[]): string => ids.slice(1).map((target, index) =>
  `<sequenceFlow id="${ids[index]!}_${target}" sourceRef="${ids[index]!}" targetRef="${target}"/>`).join("");

const dataSet = (kind: "Input" | "Output", ids: readonly string[]): string => `<${kind.toLowerCase()}Set>${ids.map((id) => `<data${kind}Refs>${id}</data${kind}Refs>`).join("")}</${kind.toLowerCase()}Set>`;
const association = (kind: "Input" | "Output", from: string, to: string): string =>
  `<data${kind}Association><sourceRef>${from}</sourceRef><targetRef>${to}</targetRef></data${kind}Association>`;

/** `T` with what `shape` copies and the inputs that `own` names. */
function userTask({ copies, fields, inputs = [], written }: Shape, own: readonly string[]): string {
  const outputs = [...new Set(copies.map(([from]) => from))];
  const form = fields.length === 0 ? "" : `<camunda:formData>${fields.map((id) => `<camunda:formField id="${id}" type="string"/>`).join("")}</camunda:formData>`;
  return `<userTask id="T">${extended(form + parameters([...own, ...inputs], (name) => `the input ${name}`, written))}${outputs.length === 0 ? "" : `<ioSpecification>${
    outputs.map((id) => `<dataOutput id="${id}"/>`).join("")}${dataSet("Input", [])}${dataSet("Output", outputs)}</ioSpecification>${
    copies.map(([from, to]) => association("Output", from, to)).join("")}`}</userTask>`;
}

/**
 * The content of an Activity that runs twice, once for each of `Items` under the standard, which counts by a collection alone. A
 * repeated User Task gives the item `Item` to the list `Results`, which the standard asks of it and CIB reads of nobody.
 */
function repeated(profile: AnnouncedModel["profile"], isSequential: boolean, collects: boolean): string {
  const loop = (inside: string): string => `<multiInstanceLoopCharacteristics isSequential="${String(isSequential)}">${inside}</multiInstanceLoopCharacteristics>`;
  if (profile === cib) {
    return loop(`<loopCardinality xsi:type="tFormalExpression">2</loopCardinality>${collects ? `<loopDataOutputRef>Results</loopDataOutputRef><outputDataItem id="Item"/>` : ""}`);
  }
  return `<ioSpecification><dataInput id="AllIn" isCollection="true"/><dataInput id="OneIn"/>${collects ? `<dataOutput id="OneOut"/><dataOutput id="AllOut" isCollection="true"/>` : ""}${
    dataSet("Input", ["AllIn", "OneIn"])}${dataSet("Output", collects ? ["OneOut", "AllOut"] : [])}</ioSpecification>${association("Input", "Items", "AllIn")}${association("Input", "OneItem", "OneIn")}${
    collects ? association("Output", "OneOut", "Item") + association("Output", "AllOut", "Results") : ""}${
    loop(`<loopDataInputRef>AllIn</loopDataInputRef>${collects ? "<loopDataOutputRef>AllOut</loopDataOutputRef>" : ""}<inputDataItem id="OneItem"/>${collects ? `<outputDataItem id="Item"/>` : ""}`)}`;
}

const property = (id: string): string => `<property id="${id}"/>`;
const process = (id: string, content: string): string => `<process id="${id}" isExecutable="true" camunda:historyTimeToLive="P1D">${content}</process>`;
const file = (key: string, ...processes: readonly string[]): AnnouncedModel["files"][number] => ({
  key,
  text: `<?xml version="1.0" encoding="UTF-8"?><definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn"
    xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance" id="Definitions_${key}" targetNamespace="urn:announced-entries">${processes.join("")}</definitions>`,
});

/** The User Task behind `T` in its own scope, and the one behind that scope: while each waits, one sees what the instance still holds. */
const behindTask = "Kept";
export const behindScope = "KeptBehind";
/** `T` between the start and the end of a scope whose elements' identifiers end with `end`. */
const around = (task: string, end = ""): string =>
  `<startEvent id="Start${end}"/>${task}<userTask id="${behindTask}"/><endEvent id="End${end}"/>${flows(`Start${end}`, "T", behindTask, `End${end}`)}`;
const ofProcess = property("Far") + property("Beside");
const both = ofProcess + property("Near");
/** The User Task behind the Call has the identifier of the called one where another file holds that, and needs nothing. */
const caller = (passed: readonly string[], after: string): string => `<startEvent id="Begin"/><callActivity id="Call" calledElement="Called">${
  extended(passed.map((name) => `<camunda:in source="${name}" target="${name}"/>`).join(""))}</callActivity><userTask id="${after}"/><endEvent id="Finish"/>${flows("Begin", "Call", after, "Finish")}`;

type Place = Readonly<{
  name: string;
  /** The files with `T` as `shape` says, whose own inputs or those of the scope around it hold `covering`; `passed` goes into a called process. */
  files: (shape: Shape, covering: readonly string[], passed: readonly string[], profile: AnnouncedModel["profile"]) => AnnouncedModel["files"];
  opening?: number;
}>;

const items = `<dataObject id="Items" isCollection="true"/><dataObject id="Results" isCollection="true"/>`;
const inSubProcess = (task: string, covering: readonly string[], loop = ""): string => {
  const inner = `${extended(parameters(covering, (name) => `the input ${name} of the sub-process`))}${loop}<dataObject id="Near"/>${around(task, "Inside")}`;
  return `${ofProcess}${items}<startEvent id="Start"/><subProcess id="Sub">${inner}</subProcess><userTask id="${behindScope}"/><endEvent id="End"/>${flows("Start", "Sub", behindScope, "End")}`;
};

const places: readonly Place[] = [
  { name: "in the process", files: (shape, covering) => [file("P", process("P", both + around(userTask(shape, covering))))] },
  { name: "in a sub-process", files: (shape, covering) => [file("P", process("P", inSubProcess(userTask(shape, []), covering)))] },
  ...[false, true].map((isSequential): Place => ({
    name: `in a sub-process that runs twice, ${isSequential ? "one after the other" : "at once"}`, opening: isSequential ? 1 : 2,
    files: (shape, covering, _passed, profile) => [file("P", process("P", inSubProcess(userTask(shape, covering), [], repeated(profile, isSequential, false))))],
  })),
  { name: "in a called process of the file", files: (shape, covering, passed) =>
    [file("P", process("P", caller(passed, "After")), process("Called", both + around(userTask(shape, covering))))] },
  { name: "in a called process of another file", files: (shape, covering, passed) =>
    [file("Called", process("Called", both + around(userTask(shape, covering)))), file("P", process("P", caller(passed, "T")))] },
];

const kindOf = (profile: AnnouncedModel["profile"], { copies }: Shape, held: Held): TrialKind => {
  if (copies.length === 0) return "nothingNeeded";
  if (profile === standard) return "alwaysRefused";
  return ({ nothing: "standInMissing", variable: "standInPresent", null: "standInPresent", covered: "standInCovered" } as const)[held];
};

const text = (value: string): JsonValue => ({ kind: "string", value });
const variablesOf = (names: readonly string[], held: Held): readonly JsonValue[] => held === "nothing" ? []
  : names.map((name) => ({ name, value: held === "null" ? { kind: "null" } : text(`the variable ${name}`) }));
const twoItems: JsonValue = { name: "Items", value: { kind: "stringList", value: ["first", "second"] } };

const copying = profileNames.flatMap((profile) => places.flatMap((place) =>
  shapes.filter(({ profiles }) => profiles === undefined || profiles.includes(profile)).flatMap((shape) => holdings.slice(0, shape.copies.length === 0 ? 1 : undefined).map((held): AnnouncedModel => {
    const names = [...new Set(shape.copies.map(([from]) => from))];
    return {
      name: `${profile}: ${shape.name}, ${place.name}, holding ${held}`, profile, variables: [...variablesOf(names, held), twoItems],
      files: place.files(shape, held === "covered" ? names : [], held === "nothing" ? [] : names, profile), kind: kindOf(profile, shape, held), opening: place.opening ?? 1,
    };
  }))));

/** `T` repeated itself, whose one entry is the item of the results. Neither profile admits another copy out of a repeated task. */
const repeating = profileNames.flatMap((profile) => [false, true].flatMap((isSequential) => [false, true].map((isInside): AnnouncedModel => {
  const task = `<userTask id="T">${repeated(profile, isSequential, true)}</userTask>`;
  return {
    name: `${profile}: the item of a task repeated ${isSequential ? "one after the other" : "at once"}, ${isInside ? "in a sub-process" : "in the process"}`,
    profile, variables: [twoItems], files: [file("P", process("P", isInside ? inSubProcess(task, []) : items + around(task)))],
    kind: profile === standard ? "itemOfRepeatedTask" : "nothingNeeded", opening: isSequential ? 1 : 2,
  };
})));

/** A Sub-Process around `inside` with these parameters, or this loop. */
const scoped = (id: string, inside: string, inputs: readonly string[], written: Shape["written"] = {}, loop = ""): string =>
  `<subProcess id="${id}">${extended(parameters(inputs, (name) => `the input ${name} of ${id}`, written))}${loop}${inside}</subProcess>`;
const behindIt = (first: string, id: string): readonly AnnouncedModel["files"][number][] =>
  [file("P", process("P", `${ofProcess}${items}<startEvent id="Start"/>${first}<userTask id="${behindScope}"/><endEvent id="End"/>${flows("Start", id, behindScope, "End")}`))];
const counted = { name: "", copies: [], fields: ["loopCounter"] };
const asked = { name: "", copies: [], fields: ["A"] };
const nested = (inner: Shape["written"], outerInput: string, outer: Shape["written"] = {}) => behindIt(scoped("Outer",
  `<startEvent id="Start2"/>${scoped("Inner", around(userTask(asked, []), "Inside"), ["A"], inner)}<endEvent id="End2"/>${flows("Start2", "Inner", "End2")}`, [outerInput], outer), "Outer");

/** CIB, which alone sets an entry as a variable of its name: what a loop holds under that name, and what passes it on through two scopes. */
const ending: readonly AnnouncedModel[] = [
  ...[false, true].flatMap((isSequential): readonly (readonly [name: string, files: AnnouncedModel["files"], opening: number])[] => {
    const order = isSequential ? "one after the other" : "at once";
    const overItems = `<multiInstanceLoopCharacteristics isSequential="${String(isSequential)}" camunda:collection="Items" camunda:elementVariable="A"/>`;
    const task = userTask(asked, []).replace("</userTask>", `${overItems}</userTask>`);
    return [
      [`the element of the loop of the task, ${order}`, [file("P", process("P", items + around(task)))], isSequential ? 1 : 2],
      [`the element of the loop of the sub-process, ${order}`, behindIt(scoped("Sub", around(userTask(asked, []), "Inside"), [], {}, overItems), "Sub"), isSequential ? 1 : 2],
      [`an input of the name of a counter, ${order}`, behindIt(scoped("Sub", around(userTask(counted, ["loopCounter"]), "Inside"), [], {}, repeated(cib, isSequential, false)), "Sub"), isSequential ? 1 : 2],
    ];
  }),
  ["two sub-processes with an input of the name, the inner passing it on", nested({ A: "${A}" }, "A"), 1] as const,
  ["the inner of two sub-processes passing it on to an input of the outer", nested({ Kept: "${A}" }, "Kept"), 1] as const,
  ["two sub-processes that both pass it on", nested({ A: "${A}" }, "A", { Far: "Dear ${A}" }), 1] as const,
].map(([name, files, opening]) => ({ name: `${cib}: a field under ${name}`, profile: cib, files, variables: [twoItems], kind: "nothingNeeded", opening }));

export const announcedModels: readonly AnnouncedModel[] = [...copying, ...repeating, ...ending];
