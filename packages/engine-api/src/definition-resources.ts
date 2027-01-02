/**
 * The DMN files a definition is deployed with. Which files a deployment may bring is decided here, before anything is read.
 * What a file may hold is the kernel's to say: admission names only the first thing it refuses in all of them, without a
 * place, so the same check is asked again about each part of a file alone, and every refused one is named.
 */
import {
  DecisionLogicTag, elementActivity, programElement, valueSourceLiteral, workReader, type Decision, type DecisionResource, type DecisionRule, type DecisionTable, type Program,
} from "@bpmn-lean/kernel";
import { decisionResource } from "@bpmn-lean/kernel/admission";
import { shortened } from "@bpmn-lean/bpmn-source";

import { ordinal, type EngineFailure, type EngineResourceSelection } from "./common.js";

/** How many files one deployment may bring. A judgement: their bytes count with the source's, which bounds what reading them costs. */
export const engineResourceLimit = 16;

/** The refusal of a file that is no DMN file by its name: the engine would do nothing with it, so it says so. */
export const engineResourceKindCode = "source.resourceKind";

/** The refusal of a file whose name is too long or holds what no file name of a modeller does, since pages and messages show it. */
export const engineResourceNameCode = "source.resourceName";

/** The most characters of a file's name, as many as common file systems take. */
const longestFileName = 255;

/** Control characters, a line's or a paragraph's end among them. */
const unprintable = /[\p{Cc}\p{Zl}\p{Zp}]/gu;

/** The refusal of two files of one name, by which a refusal and the version's page tell them apart. */
export const engineDuplicateResourceNameCode = "source.duplicateResourceName";

/** A little narrower than CIB, which also takes these endings without the dot (`DecisionDefinitionDeployer.java`, `DMN_RESOURCE_SUFFIXES`). */
const decisionFileName = /\.dmn(?:11\.xml)?$/u;

/** Why the files are not read beside a source of `sourceBytes`; `sizeCode` refuses their number and size. */
export function resourcesRefusal(files: readonly EngineResourceSelection[], sourceBytes: number, maxBytes: number, sizeCode: string):
  EngineFailure | null {
  if (files.length === 0) return null;
  const resources = [...files].sort((left, right) => ordinal(left.name, right.name));
  if (resources.length > engineResourceLimit) {
    return { code: sizeCode, evidence: `${String(resources.length)} DMN files, more than the ${String(engineResourceLimit)} a deployment may have.` };
  }
  for (const { name } of resources) {
    const length = [...name].length;
    const why = name.search(unprintable) >= 0 ? "the name holds a control character or a line break"
      : length > longestFileName ? `the name has ${String(length)} characters, more than the ${String(longestFileName)} allowed` : null;
    if (why !== null) return { code: engineResourceNameCode, evidence: `${shortened(name.replace(unprintable, "\ufffd"))}: ${why}.` };
  }
  const other = resources.find(({ name }) => !decisionFileName.test(name));
  if (other !== undefined) {
    return { code: engineResourceKindCode,
      evidence: `${shortened(other.name)}: only DMN files are deployed with a process, and their names end in .dmn or .dmn11.xml, in small letters.` };
  }
  const repeated = resources.find(({ name }, index) => resources[index + 1]?.name === name);
  if (repeated !== undefined) return { code: engineDuplicateResourceNameCode, evidence: `${shortened(repeated.name)}: two files of the deployment have this name.` };
  const bytes = resources.reduce((sum, resource) => sum + resource.bytes.byteLength, sourceBytes);
  return bytes <= maxBytes ? null
    : { code: sizeCode, evidence: `The BPMN file and its DMN files have ${String(bytes)} bytes together, more than the ${String(maxBytes)} allowed.` };
}

/** What helps against the refusal `code` of the task `id` whose cause stands in a DMN file, or `null`. */
export function taskRemedy(program: Program, code: string, id: string | null): string | null {
  switch (code) {
    case "work.rule.outputName":
      return "the decision's only output has no name, and the variable would hold it under one; give the output a name, or store the result as singleEntry or collectEntries";
    case "work.rule.decisionMissing": {
      const element = id === null ? null : programElement(program, id);
      const activity = element === null ? null : elementActivity(element);
      const rule = activity === null ? null : workReader(activity[1].work)?.rule ?? null;
      const decision = rule === null ? null : valueSourceLiteral(rule.decision);
      // Two files hold it, or one of another DMN version might: then that file's own refusal, beside this one, says what to do.
      const elsewhere = program.decisionResources.some(({ decisions }) => decisions.length === 0 || decisions.some((held) => held.id === decision));
      return decision === null || elsewhere ? null
        : `no DMN file sent with the process holds the decision "${shortened(decision)}"; send the file that holds it together with the BPMN file`;
    }
    default:
      return null;
  }
}

/** The kernel's refusals of two decisions with one id, which no file shows alone, and of a rule that does not fill its columns. */
const duplicateDecisionCode = "decision.duplicateId";
const wrongShapeCode = "decision.schema";

/** The most refused places of one kind an answer lists. A file of 1 MiB has room for tens of thousands, and no author reads them. */
export const engineRefusedPlaceLimit = 100;

/** A refused place of a DMN file: the kernel's code, and where in `file` it is. */
export type RefusedPlace = Readonly<{ code: string; file: string; evidence: string }>;

export type RefusedPlaces = Readonly<{ places: readonly RefusedPlace[]; complete: boolean }>;

/** The first places of `found`, which is read no further than to the first one that has no room. */
export function firstPlaces(found: Iterable<RefusedPlace>): RefusedPlaces {
  const places: RefusedPlace[] = [];
  for (const place of found) {
    if (places.length === engineRefusedPlaceLimit) return { places, complete: false };
    places.push(place);
  }
  return { places, complete: true };
}

/**
 * The parts of the program's DMN files the kernel refuses, in the order the kernel checks them, so the first has the code of
 * the kernel's own refusal; none when it refuses none. `files` are their names in the program's order.
 */
export function* decisionRefusals(program: Program, files: readonly string[]): Generator<RefusedPlace> {
  const named = program.decisionResources.map((resource, index) => ({ file: files[index] ?? `DMN file ${String(index + 1)}`, resource }));
  let refused = false;
  for (const { file, resource } of named) {
    for (const { code, evidence } of fileRefusals((part) => decisionResource(program.options.bounds, part), resource)) {
      refused = true;
      yield { code, file, evidence };
    }
  }
  if (refused) return;
  const fileOf = new Map<string, string>();
  for (const { file, resource } of named) {
    for (const { id } of resource.decisions) {
      const earlier = fileOf.get(id);
      fileOf.set(id, file);
      if (earlier === undefined) continue;
      const [first, second] = ordinal(earlier, file) <= 0 ? [earlier, file] : [file, earlier];
      yield { code: duplicateDecisionCode, file: first,
        evidence: `decision "${shortened(id)}" is there twice${first === second ? "" : `, also in ${shortened(second)}`}` };
    }
  }
}

function* fileRefusals(check: (resource: DecisionResource) => string | null, resource: DecisionResource): Generator<EngineFailure> {
  if (check(resource) === null) return;
  const own = check({ ...resource, decisions: [] });
  if (own !== null) {
    const language = resource.expressionLanguage === null ? "" : `, expression language ${shortened(resource.expressionLanguage)}`;
    yield { code: own, evidence: `namespace ${shortened(resource.namespace)}${language}` };
    return;
  }
  for (const decision of resource.decisions) {
    for (const { code, evidence } of decisionPlaces((part) => check({ ...resource, decisions: [part] }), decision)) {
      yield { code, evidence: `decision "${shortened(decision.id)}"${evidence}` };
    }
  }
}

/** How many entries a rule has for `columns` of one kind, or nothing when it has one for each. */
const miscounted = (entries: number, columns: number, what: string): string =>
  entries === columns ? "" : entries < columns ? `, ${String(entries)} of ${String(columns)} ${what}` : `, ${String(entries)} ${what} instead of ${String(columns)}`;

/** The refused parts of one decision, each place as it follows the decision's own; a cell of a refused column is not judged. */
function* decisionPlaces(check: (decision: Decision) => string | null, decision: Decision): Generator<EngineFailure> {
  const whole = check(decision);
  if (whole === null) return;
  if (decision.logic.tag !== DecisionLogicTag.Table) {
    yield { code: whole, evidence: "" };
    return;
  }
  const table = decision.logic.value;
  const refusal = (part: Partial<DecisionTable>): string | null =>
    check({ ...decision, logic: { tag: DecisionLogicTag.Table, value: { ...table, ...part } } });
  const header = refusal({ inputs: [], outputs: [], rules: [] });
  if (header !== null) {
    yield { code: header, evidence: "" };
    return;
  }
  const inputs = [
    ...table.inputs.map((input, at) => ({ place: `input ${String(at + 1)}`, only: { inputs: [input], outputs: [] },
      cell: (rule: DecisionRule) => ({ ...rule, inputs: rule.inputs.slice(at, at + 1), outputs: [] }) })),
  ];
  const outputs = [
    ...table.outputs.map((output, at) => ({ place: `output ${String(at + 1)}`, only: { inputs: [], outputs: [output] },
      cell: (rule: DecisionRule) => ({ ...rule, inputs: [], outputs: rule.outputs.slice(at, at + 1) }) })),
  ];
  const sound: (typeof inputs | typeof outputs)[number][] = [];
  function* refusedColumns(columns: typeof inputs | typeof outputs): Generator<EngineFailure> {
    for (const column of columns) {
      const code = refusal({ ...column.only, rules: [] });
      if (code === null) sound.push(column);
      else yield { code, evidence: `: ${column.place}` };
    }
  }
  yield* refusedColumns(inputs);
  // The kernel judges the names of all outputs before the type of any, so they are asked about without their types.
  const names = refusal({ inputs: [], outputs: table.outputs.map((output) => ({ ...output, typeRef: null })), rules: [] });
  if (names !== null) {
    const unnamed = outputs.filter((_, at) => table.outputs[at]?.name === null);
    for (const place of unnamed.length > 0 ? unnamed.map((column) => `: ${column.place}`) : [""]) yield { code: names, evidence: place };
  }
  yield* refusedColumns(outputs);
  for (const [index, rule] of table.rules.entries()) {
    const place = `: rule ${String(index + 1)} (${shortened(rule.id)})`;
    const count = miscounted(rule.inputs.length, table.inputs.length, "inputs") + miscounted(rule.outputs.length, table.outputs.length, "outputs");
    if (count !== "") {
      yield { code: wrongShapeCode, evidence: `${place}${count}` };
      continue;
    }
    for (const column of sound) {
      const code = refusal({ ...column.only, rules: [column.cell(rule)] });
      if (code !== null) yield { code, evidence: `${place}, ${column.place}` };
    }
  }
}
