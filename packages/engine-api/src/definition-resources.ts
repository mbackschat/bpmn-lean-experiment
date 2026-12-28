/**
 * The DMN files a definition is deployed with. Which files a deployment may bring is decided here, before anything is read.
 * What a file may hold is the kernel's to say: admission names only the first thing it refuses in all of them, without a
 * place, so the same check is asked again about each part of a file alone, and every refused one is named.
 */
import { DecisionLogicTag, type Decision, type DecisionResource, type DecisionRule, type DecisionTable, type Program } from "@bpmn-lean/kernel";
import { decisionResource } from "@bpmn-lean/kernel/admission";

import type { EngineFailure, EngineResourceSelection } from "./common.js";

/** How many files one deployment may bring: each may take the parser's whole deadline of the time a request has. */
export const engineResourceLimit = 16;

/** The refusal of a file that is no DMN file by its name: the engine would do nothing with it, so it says so. */
export const engineResourceKindCode = "source.resourceKind";

/** The refusal of two files of one name, by which a refusal and the version's page tell them apart. */
export const engineResourceNameCode = "source.duplicateResourceName";

/** A little narrower than CIB, which also takes these endings without the dot (`DecisionDefinitionDeployer.java`, `DMN_RESOURCE_SUFFIXES`). */
const decisionFileName = /\.dmn(?:11\.xml)?$/u;

/** Why the files, in the order of their names, are not read beside a source of `sourceBytes`; `sizeCode` refuses their number and size. */
export function resourcesRefusal(resources: readonly EngineResourceSelection[], sourceBytes: number, maxBytes: number, sizeCode: string):
  EngineFailure | null {
  if (resources.length === 0) return null;
  if (resources.length > engineResourceLimit) {
    return { code: sizeCode, evidence: `${String(resources.length)} DMN files, more than the ${String(engineResourceLimit)} a deployment may have.` };
  }
  const other = resources.find(({ name }) => !decisionFileName.test(name));
  if (other !== undefined) {
    return { code: engineResourceKindCode,
      evidence: `${other.name}: only DMN files are deployed with a process, and their names end in .dmn or .dmn11.xml, in small letters.` };
  }
  const repeated = resources.find(({ name }, index) => resources[index + 1]?.name === name);
  if (repeated !== undefined) return { code: engineResourceNameCode, evidence: `${repeated.name}: two files of the deployment have this name.` };
  const bytes = resources.reduce((sum, resource) => sum + resource.bytes.byteLength, sourceBytes);
  return bytes <= maxBytes ? null
    : { code: sizeCode, evidence: `The BPMN file and its DMN files have ${String(bytes)} bytes together, more than the ${String(maxBytes)} allowed.` };
}

/** What helps against a refusal of a task whose cause stands in a DMN file, by the refusal's code. */
export const taskRemedies: ReadonlyMap<string, string> = new Map([
  ["work.rule.outputName", "the decision's only output has no name, and the variable would hold it under one; give the output a name, or store the result as singleEntry or collectEntries"],
]);

/** The kernel's refusal of two decisions with one id, which no file shows alone. */
const duplicateDecisionCode = "decision.duplicateId";

/**
 * Every part of the program's DMN files the kernel refuses, its place as the evidence, in the order the kernel checks them, so
 * the first has the code of the kernel's own refusal; empty when it refuses none. `files` are their names in the program's order.
 */
export function decisionRefusals(program: Program, files: readonly string[]): readonly EngineFailure[] {
  const named = program.decisionResources.map((resource, index) => ({ file: files[index] ?? `DMN file ${String(index + 1)}`, resource }));
  const alone = named.flatMap(({ file, resource }) => fileRefusals((part) => decisionResource(program.options.bounds, part), file, resource));
  if (alone.length > 0) return alone;
  const fileOf = new Map<string, string>();
  return named.flatMap(({ file, resource }) => resource.decisions.flatMap(({ id }) => {
    const earlier = fileOf.get(id);
    fileOf.set(id, file);
    if (earlier === undefined) return [];
    return [{ code: duplicateDecisionCode, evidence: `${earlier === file ? file : `${earlier} and ${file}`}: decision "${id}" is there twice` }];
  }));
}

function fileRefusals(check: (resource: DecisionResource) => string | null, file: string, resource: DecisionResource): EngineFailure[] {
  if (check(resource) === null) return [];
  const own = check({ ...resource, decisions: [] });
  if (own !== null) {
    const language = resource.expressionLanguage === null ? "" : `, expression language ${resource.expressionLanguage}`;
    return [{ code: own, evidence: `${file}: namespace ${resource.namespace}${language}` }];
  }
  return resource.decisions.flatMap((decision) =>
    decisionPlaces((part) => check({ ...resource, decisions: [part] }), decision)
      .map(({ code, evidence }) => ({ code, evidence: `${file}: decision "${decision.id}"${evidence}` })));
}

/** The refused parts of one decision, each place as it follows the decision's own; a cell of a refused column is not judged. */
function decisionPlaces(check: (decision: Decision) => string | null, decision: Decision): EngineFailure[] {
  const whole = check(decision);
  if (whole === null) return [];
  if (decision.logic.tag !== DecisionLogicTag.Table) return [{ code: whole, evidence: "" }];
  const table = decision.logic.value;
  const refusal = (part: Partial<DecisionTable>, evidence: string): EngineFailure[] => {
    const code = check({ ...decision, logic: { tag: DecisionLogicTag.Table, value: { ...table, ...part } } });
    return code === null ? [] : [{ code, evidence }];
  };
  const header = refusal({ inputs: [], outputs: [], rules: [] }, "");
  if (header.length > 0) return header;
  const columns = [
    ...table.inputs.map((input, at) => ({ place: `input ${String(at + 1)}`, only: { inputs: [input], outputs: [] },
      cell: (rule: DecisionRule) => ({ ...rule, inputs: rule.inputs.slice(at, at + 1), outputs: [] }) })),
    ...table.outputs.map((output, at) => ({ place: `output ${String(at + 1)}`, only: { inputs: [], outputs: [output] },
      cell: (rule: DecisionRule) => ({ ...rule, inputs: [], outputs: rule.outputs.slice(at, at + 1) }) })),
  ].map((column) => ({ ...column, refused: refusal({ ...column.only, rules: [] }, `: ${column.place}`) }));
  const refusedColumns = columns.flatMap(({ refused }) => refused);
  const sound = columns.filter(({ refused }) => refused.length === 0);
  const cells = table.rules.flatMap((rule, index) => {
    const place = `: rule ${String(index + 1)} (${rule.id})`;
    const found = sound.flatMap((column) => refusal({ ...column.only, rules: [column.cell(rule)] }, `${place}, ${column.place}`));
    return found.length > 0 || refusedColumns.length > 0 ? found : refusal({ rules: [rule] }, place);
  });
  // Two outputs of one name, and one without a name beside others, are refused only side by side, and every rule beside them.
  const together = refusedColumns.length > 0 ? [] : refusal({ rules: [] }, "");
  return together.length > 0 ? together : [...refusedColumns, ...cells];
}
