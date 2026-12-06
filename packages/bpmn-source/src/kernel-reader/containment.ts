/**
 * The containment walk (AD6, A1): every element reachable from `definitions` through containment properties, and every
 * own property it carries, is classified by `classification.ts`; a present property classified refused refuses the
 * source, so the reader drops nothing silently (T43). `bpmn-moddle` keeps reference properties non-enumerable, so the
 * walk enumerates with `Object.getOwnPropertyNames`; a property moddle derives (`isVirtual`) is no source fact, and an
 * own value equal to the schema's declared default carries no information (`present`). Extension content of
 * every walked element goes through the extension tracker (`requireCarried`). Diagram interchange, extension elements
 * and opaque renderings are not walked: the first is inert whole, the others have their own readers.
 */
import { asElement, asElementArray } from "../moddle-graph.js";
import type { ElementRecord } from "../moddle-graph.js";
import { Check, PropertyClassTag, propertyClasses } from "./classification.js";
import type { PropertyClass } from "./classification.js";
import { ReadRefusal, ReadRefusalCode, list, optionalId, requireCarried } from "./model.js";
import { declaredDefault } from "./schema.js";
import { assertNever } from "./wire.js";

interface PropertyDescriptor {
  readonly isReference?: boolean;
  readonly isVirtual?: boolean;
}

interface ElementDescriptor {
  readonly allTypes: ReadonlyArray<{ readonly name: string }>;
  readonly propertiesByName: Readonly<Record<string, PropertyDescriptor | undefined>>;
}

const bpmnPrefix = "bpmn:";
const parserKeys: ReadonlySet<string> = new Set(["$type", "$parent", "$attrs"]);
const unwalked: ReadonlySet<string> = new Set(["bpmn:ExtensionElements", "bpmn:Rendering"]);

/** What the walk needs from the reading: the extension names each element consumed and the inert attribute names. */
export interface Classified {
  readonly definitions: ElementRecord;
  readonly consumedBy: (element: ElementRecord) => ReadonlySet<string>;
  readonly inertAttributes: ReadonlySet<string>;
}

const descriptorOf = (element: ElementRecord): ElementDescriptor => element.$descriptor as ElementDescriptor;

/** The row of the most specific type in `element`'s type chain that classifies `property`; none is refused. */
export function propertyClass(element: ElementRecord, property: string): PropertyClass | undefined {
  const types = descriptorOf(element).allTypes;
  for (let index = types.length - 1; index >= 0; index -= 1) {
    const type = types[index]?.name ?? "";
    const row = propertyClasses.get(`${type.slice(type.indexOf(":") + 1)}.${property}`);
    if (row !== undefined) return row;
  }
  return undefined;
}

/**
 * Whether `element` carries `property` as information: a value other than the default `Semantic.xsd` declares for the
 * attribute. The schema, BPMN 2.0.2's syntax authority, gives the lexeme a source writes; `bpmn-moddle`'s descriptor
 * lacks ten of its defaults and adds one it does not declare (`waitForCompletion`, measured 2026-12-06), and the CMOF
 * spells the enumerated one differently (`metamodel-defaults.ts`), so neither decides.
 */
const present = (element: ElementRecord, property: string): boolean => {
  const value = element[property];
  if (value === undefined || value === null) return false;
  if (Array.isArray(value) && value.length === 0) return false;
  const type = String(element.$type);
  const lexeme = declaredDefault(`t${type.slice(type.indexOf(":") + 1)}`, property);
  return lexeme === undefined || typeof value === "object" || String(value) !== lexeme;
};

/** Refuses the first element, in document order, carrying a property the classification refuses or a check rejects. */
export function requireClassified(classified: Classified): void {
  walk(classified, classified.definitions);
}

function walk(classified: Classified, element: ElementRecord): void {
  requireCarried(element, classified.definitions, classified.consumedBy(element), classified.inertAttributes);
  const descriptor = descriptorOf(element);
  for (const property of Object.getOwnPropertyNames(element)) {
    if (parserKeys.has(property)) continue;
    const declared = descriptor.propertiesByName[property];
    if (declared?.isVirtual === true || !present(element, property)) continue;
    applyClass(element, property, propertyClass(element, property));
    if (declared?.isReference === true) continue;
    const value = element[property];
    for (const child of asElementArray(value) ?? (asElement(value) === undefined ? [] : [asElement(value) as ElementRecord])) {
      const type = String(child.$type);
      if (type.startsWith(bpmnPrefix) && !unwalked.has(type)) walk(classified, child);
    }
  }
}

function applyClass(element: ElementRecord, property: string, row: PropertyClass | undefined): void {
  const where = `${String(element.$type)}.${property}`;
  if (row === undefined) throw new ReadRefusal(ReadRefusalCode.UnknownProperty, optionalId(element), where);
  switch (row.tag) {
    case PropertyClassTag.Consumed:
    case PropertyClassTag.Inert:
    case PropertyClassTag.Typing:
      return;
    case PropertyClassTag.Refused:
      throw new ReadRefusal(ReadRefusalCode.UnknownProperty, optionalId(element), where);
    case PropertyClassTag.Checked:
      check(element, property, row.check);
      return;
  }
  assertNever(row);
}

const sequenceFlows = (container: ElementRecord | undefined): ReadonlyArray<ElementRecord> =>
  list(container ?? {}, "flowElements").filter((element) => element.$type === "bpmn:SequenceFlow");

/** The Sequence Flows entering (`targetRef`) or leaving (`sourceRef`) `node`, as the IL derives them. */
const incident = (node: ElementRecord, end: "sourceRef" | "targetRef"): ReadonlyArray<ElementRecord> =>
  sequenceFlows(asElement(node.$parent)).filter((flow) => flow[end] === node);

const sameElements = (left: ReadonlyArray<unknown>, right: ReadonlyArray<unknown>): boolean =>
  left.length === right.length && new Set(left).size === left.length && left.every((entry) => right.includes(entry));

function check(element: ElementRecord, property: string, which: Check): void {
  const id = optionalId(element);
  switch (which) {
    case Check.Incidence: {
      // BPMN 2.0.2 derives `incoming` and `outgoing` from the Sequence Flows; CIB never reads them, so a list that
      // disagrees is a malformed source the IL cannot carry.
      const derived = incident(element, property === "incoming" ? "targetRef" : "sourceRef");
      if (!sameElements(list(element, property), derived)) throw new ReadRefusal(ReadRefusalCode.SourceFlowIncidence, id, property);
      return;
    }
    case Check.GatewayDirection: {
      // BPMN 2.0.2 contradicts itself on what a direction requires (`MAY` at its attribute table, `MUST` in 10.6); only the
      // prohibitions both readings share are enforced: a Converging gateway has at most one outgoing flow, a Diverging one
      // at most one incoming flow.
      const direction = element[property];
      const outgoing = incident(element, "sourceRef").length;
      const incoming = incident(element, "targetRef").length;
      if ((direction === "Converging" && outgoing > 1) || (direction === "Diverging" && incoming > 1)) {
        throw new ReadRefusal(ReadRefusalCode.SourceGatewayDirection, id, `${String(direction)} with ${incoming} in, ${outgoing} out`);
      }
      return;
    }
    case Check.MultiInstanceBehavior:
      // BPMN 2.0.2 §10.3.8 throws the behavior's events; at `All` with no event reference none is thrown.
      if (element[property] !== "All") throw new ReadRefusal(ReadRefusalCode.UnknownProperty, id, `behavior ${String(element[property])}`);
      return;
    case Check.DataSets:
      requireDataSets(setOwner(element));
      return;
    case Check.ActivityData:
      requireDataSets(asElement(element[property]) ?? {});
      requireBoundData(element);
      return;
  }
  assertNever(which);
}

/** The element holding a set: the `ioSpecification` of an InputSet or OutputSet, otherwise the element itself. */
const setOwner = (element: ElementRecord): ElementRecord =>
  element.$type === "bpmn:InputSet" || element.$type === "bpmn:OutputSet" ? asElement(element.$parent) ?? {} : element;

/**
 * The data reading assumes one InputSet holding every Data Input and one OutputSet holding every Data Output, all
 * required (BPMN 2.0.2 §10.4.4), of an `ioSpecification`, and at most one such OutputSet of a Catch Event; any other set
 * structure selects inputs or outputs the IL cannot express. The schema check guarantees an `ioSpecification` at least
 * one set of each kind, and a set names only sets of the same owner.
 */
function requireDataSets(owner: ElementRecord): void {
  const specification = owner.$type === "bpmn:InputOutputSpecification";
  const inputSets = specification ? list(owner, "inputSets") : [];
  const single = asElement(owner.outputSet);
  const outputSets = specification ? list(owner, "outputSets") : single === undefined ? [] : [single];
  const refuse = (evidence: string): never => { throw new ReadRefusal(ReadRefusalCode.SourceDataSets, optionalId(owner), evidence); };
  // A Receive Task's OutputSets are carried as their count (`ReceiveWork.outputSets`), which admission bounds by BPMN
  // 2.0.2 §10.4.1's Receive Task mapping (`work.receive.outputSets`); their members are checked only where one set stands.
  const receive = asElement(owner.$parent)?.$type === "bpmn:ReceiveTask";
  if (receive && outputSets.length > 1) return;
  if (specification && (inputSets.length !== 1 || outputSets.length !== 1)) refuse(`${inputSets.length} InputSets, ${outputSets.length} OutputSets`);
  for (const set of inputSets) {
    if (!sameElements(list(set, "dataInputRefs"), list(owner, "dataInputs"))) refuse("an InputSet not listing exactly the Data Inputs");
    if (list(set, "optionalInputRefs").length > 0 || list(set, "whileExecutingInputRefs").length > 0) refuse("an optional or while-executing Data Input");
    if (!list(set, "outputSetRefs").every((paired) => outputSets.includes(paired))) refuse("an InputSet paired outside its owner");
  }
  for (const set of outputSets) {
    if (!sameElements(list(set, "dataOutputRefs"), list(owner, "dataOutputs"))) refuse("an OutputSet not listing exactly the Data Outputs");
    if (list(set, "optionalOutputRefs").length > 0 || list(set, "whileExecutingOutputRefs").length > 0) refuse("an optional or while-executing Data Output");
    if (!list(set, "inputSetRefs").every((paired) => inputSets.includes(paired))) refuse("an OutputSet paired outside its owner");
  }
}

/**
 * An Activity reads its Data Inputs and Outputs only through its Data Associations and its Multi-Instance loop references
 * (`work.ts`, `multi-instance.ts`); a Data Input no association targets would start the Activity with an input BPMN 2.0.2
 * §10.4.1 leaves without a value, and a Data Output no association reads would be dropped, so both are refused. A Receive
 * Task's Data Outputs are read whole (`receiveWork`) and its row is consumed.
 */
function requireBoundData(activity: ElementRecord): void {
  const specification = asElement(activity.ioSpecification) ?? {};
  const loop = asElement(activity.loopCharacteristics) ?? {};
  const targets = [...list(activity, "dataInputAssociations").map((association) => association.targetRef), loop.loopDataInputRef];
  const sources = [...list(activity, "dataOutputAssociations").flatMap((association) => list(association, "sourceRef")), loop.loopDataOutputRef];
  const unbound = [...list(specification, "dataInputs").filter((input) => !targets.includes(input)),
    ...list(specification, "dataOutputs").filter((output) => !sources.includes(output))];
  if (unbound.length > 0) {
    throw new ReadRefusal(ReadRefusalCode.UnknownProperty, optionalId(activity), `unbound ${JSON.stringify(unbound.map(optionalId))}`);
  }
}
