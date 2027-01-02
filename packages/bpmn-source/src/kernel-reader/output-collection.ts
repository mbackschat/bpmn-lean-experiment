/**
 * What the author of a loop with a `loopDataOutputRef` is told where the profile fills no output collection
 * (`multiInstanceOutputs = none`, CIB-LIM-0001): the loop's Activity with the list, then the steps of the same process
 * that name the list. The steps are read from the program. Most of its expressions are parsed, so a text that only looks
 * like the name is no reader; those it holds as a text, as a Service Task's `camunda:expression`, are parsed here. A
 * script's code, and an expression outside the grammar, is searched for the name as a word. Naming is not reading: a script
 * may fill the list. A Call that hands over all variables is not found.
 */
import { parseJuel } from "./juel.js";
import { ReadRefusal, requireId } from "./model.js";
import type { ModelNode, ReaderNotice } from "./model.js";
import type { KernelJson, KernelProfileOptions } from "./wire.js";

/** The constructors of the IL's expressions whose `name` is a variable's. */
const variableForms: ReadonlySet<string> = new Set(["variable", "identifier", "isPresent", "isNull"]);

type Fields = Readonly<Record<string, KernelJson>>;

const fieldsOf = (value: KernelJson | undefined): Fields | null =>
  typeof value === "object" && value !== null && !Array.isArray(value) ? value as Fields : null;

type Found = Readonly<{
  /** Each list with the Activity whose loop declares it, in program order. */
  declared: Array<Readonly<{ activity: string; list: string }>>;
  /** The names each step's expressions read and its scripts contain. */
  named: Map<string, Set<string>>;
  /** The decision that each Business Rule Task names by its id. */
  decided: Map<string, string>;
}>;

const wordsOf = (text: string): readonly string[] => text.split(/[^\p{L}\p{N}_$]+/u);

/** The parsed nodes of an expression the program holds as a text, `null` for one outside the grammar or nested too deep for it. */
function parsedText(text: string): readonly KernelJson[] | null {
  try {
    return parseJuel(text);
  } catch (error: unknown) {
    // The program carries the text unparsed, so its depth refuses nothing.
    if (error instanceof ReadRefusal) return null;
    throw error;
  }
}

function collect(value: KernelJson, step: string | null, found: Found, inScript: boolean): void {
  if (Array.isArray(value)) {
    for (const item of value) collect(item, step, found, inScript);
    return;
  }
  const fields = fieldsOf(value);
  if (fields === null) {
    if (typeof value !== "string") return;
    const nodes = !inScript && /[#$]\{/u.test(value) ? parsedText(value) : null;
    if (nodes !== null) for (const node of nodes) collect(node, step, found, false);
    else if (inScript || /[#$]\{/u.test(value)) for (const word of wordsOf(value)) note(found, step, word);
    return;
  }
  const id = fieldsOf(fields.header)?.id;
  const own = typeof id === "string" ? id : step;
  for (const [key, child] of Object.entries(fields)) {
    // A copy of the Event Sub-Process's Start Event, which stands among the elements itself.
    if (key === "eventSubProcess") continue;
    if (key === "boundaries" && Array.isArray(child)) {
      // A boundary Event stands in its host's envelope, without a header.
      for (const boundary of child) {
        const event = fieldsOf(boundary)?.id;
        collect(boundary, typeof event === "string" ? event : own, found, false);
      }
      continue;
    }
    const name = fieldsOf(child)?.name;
    if (variableForms.has(key) && typeof name === "string") note(found, own, name);
    // The one variable whose changes a conditional Event waits for (`camunda:variableName`).
    if (key === "variableName" && typeof child === "string") note(found, own, child);
    const decision = key === "decision" ? fieldsOf(fieldsOf(child)?.literal)?.value : undefined;
    if (typeof decision === "string" && own !== null) found.decided.set(own, decision);
    if (key === "outputCollection" && typeof child === "string" && own !== null) found.declared.push({ activity: own, list: child });
    collect(child, own, found, inScript || key === "script");
  }
}

function note(found: Found, step: string | null, name: string): void {
  if (step === null) return;
  const names = found.named.get(step) ?? new Set<string>();
  found.named.set(step, names.add(name));
}

/** Adds to each Business Rule Task the names its decision reads. One that needs other decisions is refused at deployment (`decision.requirements`). */
function noteDecisions(found: Found, resources: readonly KernelJson[]): void {
  for (const resource of resources) {
    const held = fieldsOf(resource)?.decisions;
    for (const decision of Array.isArray(held) ? held : []) {
      const fields = fieldsOf(decision);
      for (const [step, id] of found.decided) if (fields?.id === id) collect(fields.logic ?? null, step, found, false);
    }
  }
}

export function outputCollectionNotices(nodes: ReadonlyMap<string, ModelNode>, elements: readonly KernelJson[], flows: readonly KernelJson[],
  decisionResources: readonly KernelJson[], options: Pick<KernelProfileOptions, "multiInstanceOutputs">): readonly ReaderNotice[] {
  if (options.multiInstanceOutputs === "aggregates") return [];
  const found: Found = { declared: [], named: new Map(), decided: new Map() };
  for (const element of elements) collect(element, null, found, false);
  // A Sequence Flow's condition is its source's, the step at which the author sees the choice.
  for (const flow of flows) collect(flow, String(fieldsOf(flow)?.source), found, false);
  noteDecisions(found, decisionResources);

  const processOf = (id: string): string | null => {
    const node = nodes.get(id);
    return node === undefined ? null : node.parent === null ? requireId(node.container) : processOf(node.parent);
  };
  const notices: ReaderNotice[] = [];
  const told = new Set<string>();
  for (const { activity, list } of found.declared) {
    notices.push({ code: "reader.outputCollectionIgnored", element: activity, detail: list });
    for (const step of nodes.keys()) {
      const reading = JSON.stringify([step, list]);
      if (told.has(reading) || found.named.get(step)?.has(list) !== true || processOf(step) !== processOf(activity)) continue;
      told.add(reading);
      notices.push({ code: "reader.ignoredCollectionNamed", element: step, detail: list });
    }
  }
  return notices;
}
