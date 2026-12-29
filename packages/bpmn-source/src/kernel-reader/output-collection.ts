/**
 * What the author of a loop with a `loopDataOutputRef` is told where the profile fills no output collection
 * (`multiInstanceOutputs = none`, CIB-LIM-0001): the loop's Activity with the list, then the steps of the same process
 * that name the list. The steps are read from the program, whose expressions are already parsed, so a text that only
 * looks like the name is no reader; a script's code is searched for the name as a word. A list that a decision file
 * reads, or a Call that hands over all variables, is not found.
 */
import { requireId } from "./model.js";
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
}>;

function collect(value: KernelJson, step: string | null, found: Found, inScript: boolean): void {
  if (Array.isArray(value)) {
    for (const item of value) collect(item, step, found, inScript);
    return;
  }
  const fields = fieldsOf(value);
  if (fields === null) {
    if (inScript && typeof value === "string") for (const word of value.split(/[^\p{L}\p{N}_$]+/u)) note(found, step, word);
    return;
  }
  // A boundary Event stands in its host's envelope with a header of its own.
  const id = fieldsOf(fields.header)?.id;
  const own = typeof id === "string" ? id : step;
  for (const [key, child] of Object.entries(fields)) {
    const name = fieldsOf(child)?.name;
    if (variableForms.has(key) && typeof name === "string") note(found, own, name);
    if (key === "outputCollection" && typeof child === "string" && own !== null) found.declared.push({ activity: own, list: child });
    collect(child, own, found, inScript || key === "script");
  }
}

function note(found: Found, step: string | null, name: string): void {
  if (step === null) return;
  const names = found.named.get(step) ?? new Set<string>();
  found.named.set(step, names.add(name));
}

export function outputCollectionNotices(nodes: ReadonlyMap<string, ModelNode>, elements: readonly KernelJson[], flows: readonly KernelJson[],
  options: Pick<KernelProfileOptions, "multiInstanceOutputs">): readonly ReaderNotice[] {
  if (options.multiInstanceOutputs === "aggregates") return [];
  const found: Found = { declared: [], named: new Map() };
  for (const element of elements) collect(element, null, found, false);
  // A Sequence Flow's condition is its source's, the step at which the author sees the choice.
  for (const flow of flows) collect(flow, String(fieldsOf(flow)?.source), found, false);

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
