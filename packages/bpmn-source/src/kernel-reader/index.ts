/**
 * Emits the kernel IL ([architecture](../../../../docs/kernel/ARCHITECTURE-SPEC.md#il)) directly from the parsed BPMN,
 * one module per mechanism. The reader chooses no semantics: it refuses only what it cannot read faithfully (parse,
 * preservation, unknown or unrepresentable source), and every semantic refusal belongs to `Kernel.Admission`. A profile
 * decides only what counts as readable source: the parser warnings a relation proves safe (`ParserWarningException`),
 * whether the Activiti namespace reads as Camunda's (`ActivitiAlias`), whether an empty Error or Escalation code
 * reads as pinned CIB parses it (`EmptyCodeReading`) and which data arrows drawn at an Activity are ignored as CIB
 * ignores them (`drawn-data.ts`); the reader never reads a profile identifier.
 */
import { asElement, asElementArray } from "../moddle-graph.js";
import type { ElementRecord } from "../moddle-graph.js";
import { requireAssociationEnds } from "./association-ends.js";
import { executionListeners } from "./binding.js";
import { priorities, retryCycleNotices } from "./build.js";
import { indexCompensation } from "./compensation.js";
import { flowCondition, processDeclarations } from "./data.js";
import { drawnData } from "./drawn-data.js";
import type { DrawnData } from "./drawn-data.js";
import { isEventDefinition, readEvent } from "./events.js";
import { readGateway } from "./flow.js";
import {
  EmptyCodeReading,
  FlowElementKind,
  ReadRefusal,
  ReadRefusalCode,
  byId,
  containerItems,
  createExtensionTracker,
  extensionNamespacesOf,
  flowElementKind,
  list,
  namesElement,
  optionalId,
  requireId,
  requireInertRoot,
  shortened,
  targetNamespaceOf,
  text,
} from "./model.js";
import type { Built, ModelNode, ReadContext, ReaderNotice } from "./model.js";
import { requireClassified } from "./containment.js";
import { childIds, readScope } from "./scopes.js";
import { parseKernelSource } from "./source.js";
import type { KernelSource } from "./source.js";
import { outputCollectionNotices } from "./output-collection.js";
import { parseJuel } from "./juel.js";
import { assertNever, compareIds, defaultKernelProfileOptions, DeploymentForm } from "./wire.js";
import type { DeploymentFactJson, KernelJson, KernelProfileOptions } from "./wire.js";
import { calledQName, readActivity } from "./work.js";
import { readDecisionResources } from "./decision.js";
import { historyTimeToLive, type HistoryTimeToLive } from "./history-time-to-live.js";
import { readScriptResources } from "./script-resource.js";

export { defaultKernelProfileOptions, kernelProfileOptions } from "./wire.js";
export type { KernelJson, KernelProfileOptions } from "./wire.js";
export { ReadRefusalCode } from "./model.js";
export type { HistoryTimeToLive } from "./history-time-to-live.js";
export type { ReaderNotice } from "./model.js";
export { declaredSourceEncoding, ParserWarningException } from "./source.js";
export type { KernelSource } from "./source.js";

export type KernelRead =
  | Readonly<{
      kind: "read";
      program: KernelJson;
      notices: readonly ReaderNotice[];
      /** Of the Process that the program runs; the program itself does not carry it, since no instance depends on it. */
      historyTimeToLive: HistoryTimeToLive;
      /**
       * By its file, the decision and the value of each `camunda:historyTimeToLive` CIB refuses. The program holds one fact
       * without an element for them all, which admission judges, since a decision may have the id of a Process.
       */
      refusedTimesToLive: ReadonlyArray<Readonly<{ file: string; evidence: string }>>;
    }>
  | Readonly<{ kind: "refused"; code: ReadRefusalCode; element: string | null; evidence: string }>;

type Scan = Readonly<{
  nodes: Map<string, ModelNode>;
  flows: ElementRecord[];
  containers: ElementRecord[];
}>;

function scanContainer(scan: Scan, container: ElementRecord, parent: string | null): void {
  scan.containers.push(container);
  for (const element of list(container, "flowElements")) {
    const kind = flowElementKind(element);
    if (kind === FlowElementKind.DataDeclaration) continue;
    const id = requireId(element);
    if (kind === FlowElementKind.SequenceFlow) {
      scan.flows.push(element);
    } else {
      scan.nodes.set(id, { element, kind, parent, container });
      if (kind === FlowElementKind.SubProcess || kind === FlowElementKind.Transaction) scanContainer(scan, element, id);
    }
  }
}

const endpoint = (flow: ElementRecord, key: string): string | null => optionalId(asElement(flow[key]) ?? {});

/**
 * A Process is called when some Call Activity's resolved QName is its own (`{targetNamespace, id}`), so a Call into
 * another namespace or through an unbound prefix calls none of these Processes; the root is the first Process nothing
 * calls (PC-SCOPE-03).
 */
function selectRootProcess(definitions: ElementRecord, processes: ReadonlyArray<ElementRecord>,
  nodes: ReadonlyMap<string, ModelNode>): ElementRecord {
  const called = [...nodes.values()].flatMap((node) =>
    node.kind === FlowElementKind.CallActivity ? [calledQName(definitions, node.element)] : []);
  const root = processes.find((process) => !called.some((name) => namesElement(name, definitions, process))) ?? processes[0];
  if (root === undefined) throw new ReadRefusal(ReadRefusalCode.SourceNoProcess, null, "no Process");
  return root;
}

function createContext(definitions: ElementRecord, parsed: Awaited<ReturnType<typeof parseKernelSource>>, scan: Scan,
  processes: ReadonlyArray<ElementRecord>, namespaces: ReadonlySet<string | undefined>,
  deploymentFacts: DeploymentFactJson[], readsEmptyCodes: boolean, scriptResourceNames: Set<string>, drawn: DrawnData,
): ReadContext & { consumedBy: (element: ElementRecord) => ReadonlySet<string>; standardReadBy: (element: ElementRecord) => ReadonlySet<string> } {
  const compensation = indexCompensation(scan.nodes, scan.containers);
  // Flows keep document order, never the identifiers', so every `outgoing` list is declaration order: CIB's branch
  // schedule (CIB-OP-0016) and Exclusive candidate order read it, and a renaming cannot change either (PC-BASIC-03).
  const flows = scan.flows;
  const tracker = createExtensionTracker(definitions, namespaces);
  const standardRead = new Map<ElementRecord, Set<string>>();
  const readStandard = (element: ElementRecord, property: string): void => {
    standardRead.set(element, (standardRead.get(element) ?? new Set<string>()).add(property));
  };
  for (const activity of drawn.dropped) readStandard(activity, "properties");
  return {
    ...tracker,
    readStandard,
    standardReadBy: (element) => standardRead.get(element) ?? new Set<string>(),
    definitions,
    rootProcess: selectRootProcess(definitions, processes, scan.nodes),
    processes,
    nodes: scan.nodes,
    flows,
    incoming: (id) => flows.filter((flow) => endpoint(flow, "targetRef") === id).map((flow) => String(flow.id)),
    outgoing: (id) => flows.filter((flow) => endpoint(flow, "sourceRef") === id).map((flow) => String(flow.id)),
    childrenOf: (container) => [...scan.nodes.values()].filter((node) => node.container === container),
    compensation: compensation.subjects,
    handlers: compensation.handlers,
    bindings: parsed.bindings,
    inertAttributes: parsed.inertAttributes,
    expressionLanguage: Object.hasOwn(definitions, "expressionLanguage") ? text(definitions, "expressionLanguage") : null,
    noteDeploymentFact: (kind, element) => {
      if (!deploymentFacts.some((fact) => fact.kind === kind && fact.element === element)) deploymentFacts.push({ kind, element });
    },
    noteScriptResource: (name) => {
      scriptResourceNames.add(name);
    },
    dataInputAssociations: (activity) => list(activity, "dataInputAssociations").filter((association) => !drawn.ignored.has(association)),
    dataOutputAssociations: (activity) => list(activity, "dataOutputAssociations").filter((association) => !drawn.ignored.has(association)),
    taskProperties: (task) => drawn.properties.get(task) ?? [],
    readsEmptyCodes,
  };
}

const stringAttribute = (element: ElementRecord, key: string): string | null =>
  typeof element[key] === "string" ? element[key] : null;

/** What a Process says of its days of history, and as it is `written`, `null` where it says nothing. `beside` is the same of a name that is not read, where one that is read counts. */
type StatedHistoryDays = Readonly<{ days: HistoryTimeToLive; written: string | null; isNameRead: boolean; beside?: Readonly<{ days: HistoryTimeToLive; written: string }> }>;

/** A text is told shortened, and without half a letter, which a character reference can leave and no store can keep. */
function statedHistoryDays(ctx: ReadContext, process: ElementRecord): StatedHistoryDays {
  const told = (text: string): string => shortened(text).toWellFormed();
  const text = ctx.peekAttribute(process, "historyTimeToLive");
  const unread = ctx.unreadAttribute(process, "historyTimeToLive");
  const writtenUnread = unread === null ? "" : `${told(unread.name)}=${JSON.stringify(told(unread.value))}`;
  // A model of another product may ask to keep its instances so. Taken for a model without days it could lose them to an operator's default.
  if (text === null && unread !== null) return { days: { kind: "notUnderstood", text: told(unread.value) }, written: writtenUnread, isNameRead: false };
  const days = historyTimeToLive(text);
  return { days: days.kind === "notUnderstood" ? { ...days, text: told(days.text) } : days, written: text === null ? null : JSON.stringify(told(text)), isNameRead: true,
    ...unread === null ? {} : { beside: { days: historyTimeToLive(unread.value), written: writtenUnread } } };
}

/** How many other Processes of a file the notice about their days names, so that a file with many says it in one line. */
const namedOtherProcesses = 3;

/**
 * The notices about days of history, and the fact that the CIB profiles refuse for each Process that CIB deploys whose `camunda:historyTimeToLive`
 * its parse refuses (`HistoryTimeToLiveParser.java:75-78,104-117`). One under another name is no such fact: CIB does not read it.
 */
function historyDaysNotices(ctx: ReadContext, processes: ReadonlyArray<ElementRecord>): ReaderNotice[] {
  const stated = processes.filter((process) => process.isExecutable === true).map((process) => ({ process, ...statedHistoryDays(ctx, process) }));
  for (const { process, days, isNameRead } of stated) {
    if (isNameRead && days.kind === "notUnderstood") ctx.noteDeploymentFact(DeploymentForm.HistoryTimeToLiveInvalid, requireId(process));
  }
  const element = requireId(ctx.rootProcess);
  const { days: own } = statedHistoryDays(ctx, ctx.rootProcess);
  const isSame = (days: HistoryTimeToLive): boolean => days.kind === "days" && own.kind === "days" && days.days === own.days;
  const besideOf = ({ beside }: StatedHistoryDays): string | null => beside === undefined || isSame(beside.days) ? null : beside.written;
  const others = stated.flatMap((one) => {
    const written = one.process === ctx.rootProcess ? null : one.written === null || isSame(one.days) ? besideOf(one) : one.written;
    return written === null ? [] : [`${shortened(requireId(one.process))} ${written}`];
  });
  const more = others.length - namedOtherProcesses;
  return [
    ...stated.flatMap(({ process, days, written, isNameRead }): ReaderNotice[] => process !== ctx.rootProcess || days.kind !== "notUnderstood" || written === null ? []
      : [{ code: isNameRead ? "reader.historyDaysNotUnderstood" : "reader.historyDaysNameNotRead", element, detail: written }]),
    ...stated.flatMap((one) => one.process === ctx.rootProcess ? besideOf(one) ?? [] : []).map((detail): ReaderNotice => ({ code: "reader.historyDaysNameNotRead", element, detail })),
    ...others.length === 0 ? [] : [{
      code: "reader.historyDaysOfOtherProcess" as const, element, detail: new Intl.ListFormat("en").format([...others.slice(0, namedOtherProcesses), ...more > 0 ? [`${String(more)} more`] : []]),
    }],
  ];
}

/**
 * The root declarations CIB refuses deploying although BPMN 2.0.2 allows each, whether or not an Event references it
 * (`BpmnParse.java:454-531`, `:584`): a Signal whose name an earlier named Signal with an identifier has, a Signal, Error
 * or Escalation without an identifier, a Signal without a name, a Message or Signal name no JUEL parse reads, which
 * `JuelExpressionManager#createExpression` rejects, and a second Collaboration.
 */
function rootDeploymentFacts(rootElements: ReadonlyArray<ElementRecord>, note: ReadContext["noteDeploymentFact"]): void {
  const signalNames: string[] = [];
  let collaborations = 0;
  for (const element of rootElements) {
    const id = stringAttribute(element, "id");
    const name = stringAttribute(element, "name");
    if (element.$type === "bpmn:Signal") {
      if (name !== null && signalNames.includes(name)) note(DeploymentForm.SignalNameRepeated, id);
      if (id === null) note(DeploymentForm.SignalWithoutId, null);
      else if (name === null) note(DeploymentForm.SignalWithoutName, id);
      else {
        if (parseJuel(name) === null) note(DeploymentForm.SignalNameUnparsed, id);
        signalNames.push(name);
      }
    } else if (element.$type === "bpmn:Message") {
      if (name !== null && parseJuel(name) === null) note(DeploymentForm.MessageNameUnparsed, id);
    } else if (element.$type === "bpmn:Error") {
      if (id === null) note(DeploymentForm.ErrorWithoutId, null);
    } else if (element.$type === "bpmn:Escalation") {
      if (id === null) note(DeploymentForm.EscalationWithoutId, null);
    } else if (element.$type === "bpmn:Collaboration") {
      collaborations += 1;
      if (collaborations > 1) note(DeploymentForm.CollaborationRepeated, id);
    }
  }
}

/**
 * The Diagram Interchange elements CIB refuses deploying although `BPMNDI.xsd` leaves `bpmnElement` optional: a
 * `BPMNPlane`, a `BPMNShape` or a `BPMNEdge` without one (`BpmnParse.java:4528-4654`). The reader reads nothing else of
 * the diagrams (CIB-AGR-0028). A Plane in `unresolved` has one that names no element (CIB-EXT-0064), which the parser
 * left unset.
 */
function diagramDeploymentFacts(definitions: ElementRecord, unresolved: ReadonlySet<ElementRecord>,
  note: ReadContext["noteDeploymentFact"]): void {
  for (const diagram of asElementArray(definitions.diagrams) ?? []) {
    const plane = asElement(diagram.plane);
    if (plane === undefined) continue;
    if (plane.bpmnElement === undefined && !unresolved.has(plane)) note(DeploymentForm.PlaneWithoutElement, stringAttribute(plane, "id"));
    for (const shown of asElementArray(plane.planeElement) ?? []) {
      if (shown.bpmnElement !== undefined) continue;
      if (shown.$type === "bpmndi:BPMNShape") note(DeploymentForm.ShapeWithoutElement, stringAttribute(shown, "id"));
      else if (shown.$type === "bpmndi:BPMNEdge") note(DeploymentForm.EdgeWithoutElement, stringAttribute(shown, "id"));
    }
  }
}

function readNode(ctx: ReadContext, node: ModelNode): Built {
  switch (node.kind) {
    case FlowElementKind.StartEvent:
    case FlowElementKind.EndEvent:
    case FlowElementKind.IntermediateCatchEvent:
    case FlowElementKind.IntermediateThrowEvent:
    case FlowElementKind.BoundaryEvent:
      return readEvent(ctx, node, node.kind);
    case FlowElementKind.Task:
    case FlowElementKind.ManualTask:
    case FlowElementKind.UserTask:
    case FlowElementKind.ServiceTask:
    case FlowElementKind.SendTask:
    case FlowElementKind.ReceiveTask:
    case FlowElementKind.ScriptTask:
    case FlowElementKind.BusinessRuleTask:
    case FlowElementKind.CallActivity:
      return readActivity(ctx, node, node.kind);
    case FlowElementKind.SubProcess:
    case FlowElementKind.Transaction:
      return readScope(ctx, node, node.kind);
    case FlowElementKind.ExclusiveGateway:
    case FlowElementKind.InclusiveGateway:
    case FlowElementKind.ParallelGateway:
    case FlowElementKind.EventBasedGateway:
      return readGateway(ctx, node, node.kind);
    case FlowElementKind.SequenceFlow:
    case FlowElementKind.DataDeclaration:
      throw new TypeError(`${node.kind} is not a flow node`);
  }
  return assertNever(node.kind);
}

/** Every element below a compensation handler follows that handler in the element list. */
function handlerDescendants(ctx: ReadContext, handler: string): ModelNode[] {
  return [...ctx.nodes.values()].filter((node) => {
    for (let parent = node.parent; parent !== null; parent = ctx.nodes.get(parent)?.parent ?? null) {
      if (parent === handler) return true;
    }
    return false;
  });
}

function buildProgramElements(ctx: ReadContext): KernelJson[] {
  const deferredBoundaries = new Set(ctx.compensation.flatMap((entry) => (entry.boundary === null ? [] : [entry.boundary])));
  const inHandler = new Set(ctx.compensation.flatMap((entry) => handlerDescendants(ctx, entry.handler).map((node) => requireId(node.element))));
  const normal = [...ctx.nodes.values()].filter((node) => {
    const id = requireId(node.element);
    return !ctx.handlers.has(id) && !inHandler.has(id) && !deferredBoundaries.has(id);
  });
  const built = normal.map((node) => readNode(ctx, node));
  // A Compensation Event Sub-Process handles the Scope containing it, and a boundary's Association may name it as well: one
  // handler of two subjects, built once, whose place admission then judges (`compensation.handlerPlacement`).
  const builtHandlers = new Set<string>();
  for (const entry of ctx.compensation) {
    // A handler inside another handler is among that handler's descendants, as its subject's boundary is, and is built with
    // them; building it here too would list both twice, which admission refuses as malformed (`il.reference`).
    if (inHandler.has(entry.handler)) continue;
    if (!builtHandlers.has(entry.handler)) {
      builtHandlers.add(entry.handler);
      const handler = ctx.nodes.get(entry.handler);
      if (handler !== undefined) built.push(readNode(ctx, handler));
      built.push(...handlerDescendants(ctx, entry.handler).map((node) => readNode(ctx, node)));
    }
    const boundary = entry.boundary === null ? undefined : ctx.nodes.get(entry.boundary);
    if (boundary !== undefined) built.push(readNode(ctx, boundary));
  }
  // Elements keep document order, the scan's: the kernel breaks a tie between catchers of equal precedence by it
  // (CIB-INT-0010), so identifiers must not pick the catcher (PC-BASIC-03). Deferred compensation boundaries are built
  // after the rest, so a host's boundaries are re-sorted into document order.
  const documentOrder = new Map([...ctx.nodes.keys()].map((id, index) => [id, index]));
  const position = (boundary: KernelJson): number => {
    const id = String((boundary as { [key: string]: KernelJson })["id"]);
    const index = documentOrder.get(id);
    if (index === undefined) throw new TypeError(`boundary ${id} is not a scanned node`);
    return index;
  };
  const boundaries = new Map<string, KernelJson[]>();
  for (const entry of built) {
    if (entry.kind === "boundary") boundaries.set(entry.attachedTo, [...(boundaries.get(entry.attachedTo) ?? []), entry.boundary]);
  }
  for (const list of boundaries.values()) list.sort((left, right) => position(left) - position(right));
  return built.flatMap((entry) => (entry.kind === "element" ? [entry.build(boundaries.get(entry.id) ?? [])] : []));
}

/** A Sequence Flow carries its own condition, whatever its source (BPMN 2.0.2 §13.2.1, §13.3.3). */
function readFlow(ctx: ReadContext, flow: ElementRecord): KernelJson {
  const condition = asElement(flow.conditionExpression);
  return {
    id: requireId(flow),
    source: endpoint(flow, "sourceRef"),
    target: endpoint(flow, "targetRef"),
    condition: condition === undefined ? null : flowCondition(ctx, condition),
    // BPMN 2.0.2 §10.9 (`BPMN-2.0.2.md:9254`): an executable Process reads an absent `isImmediate` as true.
    immediate: flow.isImmediate !== false,
    listeners: executionListeners(ctx, flow),
  };
}

/**
 * The item names a process declares at its instance root (BPMN 2.0.2 §10.4.1): its Properties, the Data Objects among
 * its own flow elements (`containerItems`), and its own Data Inputs and Outputs; a Data Object reference declares none
 * (`itemName`). A Sub-Process's items are its own (`ScopePayload.items`).
 */
function declaredItems(process: ElementRecord): string[] {
  const io = asElement(process.ioSpecification) ?? {};
  const parameters = [...list(io, "dataInputs"), ...list(io, "dataOutputs")].map(requireId);
  return [...containerItems(process), ...parameters].sort(compareIds);
}

/**
 * A process these Definitions carry: its key is its id, its namespace theirs, its version tag its `camunda:versionTag`
 * (CIB `BpmnParse#parseProcess`), and no deployment has bound it yet.
 */
const processDefinition = (key: string, namespace: string | null, versionTag: string | null): KernelJson =>
  ({ key, namespace, version: null, versionTag, deployment: null, tenant: null, sourceSha256: null });

/** A notice for each Business Rule Task whose decision states a list of allowed values, which CIB does not check (`decision.ts`). */
const valueListNotices = (ctx: ReadContext, listed: ReadonlyMap<string, string>): ReaderNotice[] =>
  [...ctx.nodes.values()].flatMap(({ element }) => {
    const clause = element.$type === "bpmn:BusinessRuleTask" ? listed.get(ctx.peekAttribute(element, "decisionRef") ?? "") : undefined;
    return clause === undefined ? [] : [{ code: "reader.valueListIgnored" as const, element: requireId(element), detail: clause }];
  });

/**
 * Reads one BPMN source to the kernel IL; `options` are copied into the Program, and their relations select here only
 * what counts as readable source (the parser-warning exceptions, the extension namespaces, the empty codes and the drawn data arrows).
 */
export async function readKernelProgram(source: KernelSource, options: KernelProfileOptions = defaultKernelProfileOptions): Promise<KernelRead> {
  try {
    const parsed = await parseKernelSource(source, options.relations);
    const rootElements = asElementArray(parsed.definitions.rootElements) ?? [];
    const processes = rootElements.filter((element) => element.$type === "bpmn:Process");
    for (const element of rootElements) {
      if (element.$type !== "bpmn:Process" && !isEventDefinition(element)) requireInertRoot(element);
    }
    const scan: Scan = { nodes: new Map(), flows: [], containers: [] };
    for (const process of processes) scanContainer(scan, process, null);
    const deploymentFacts: DeploymentFactJson[] = [];
    const extensionNamespaces = extensionNamespacesOf(options.relations);
    const scriptResourceNames = new Set<string>();
    const drawn = drawnData({ definitions: parsed.definitions, processes, nodes: scan.nodes }, options.relations);
    const ctx = createContext(parsed.definitions, parsed, scan, processes, extensionNamespaces, deploymentFacts,
      options.relations.includes(EmptyCodeReading), scriptResourceNames, drawn);
    rootDeploymentFacts(rootElements, ctx.noteDeploymentFact);
    const daysNotices = historyDaysNotices(ctx, processes);
    const targetNamespace = targetNamespaceOf(parsed.definitions);
    const elements = buildProgramElements(ctx);
    // Read before the classification check, which refuses what no reading consumed (a condition's `camunda:resource`).
    const flows = ctx.flows.map((flow) => readFlow(ctx, flow));
    const versionTag = ctx.attribute(ctx.rootProcess, "versionTag");
    const rootPriorities = priorities(ctx, ctx.rootProcess, true);
    const rootListeners = executionListeners(ctx, ctx.rootProcess);
    const calledProcesses = processes.filter((process) => process !== ctx.rootProcess)
      .sort((left, right) => compareIds(requireId(left), requireId(right)))
      .map((process) => ({ definition: processDefinition(requireId(process), targetNamespace, ctx.attribute(process, "versionTag")),
        children: childIds(ctx, process), variables: declaredItems(process), executable: process.isExecutable === true,
        declarations: processDeclarations(ctx, process), priorities: priorities(ctx, process, true),
        listeners: executionListeners(ctx, process) }));
    const retainedExtensions = requireClassified({
      definitions: ctx.definitions, consumedBy: ctx.consumedBy, standardReadBy: ctx.standardReadBy, inertAttributes: ctx.inertAttributes,
      extensionNamespaces,
    });
    // After the classification, whose refusal of an Activity's Property says more than that of an association into it.
    requireAssociationEnds(ctx);
    diagramDeploymentFacts(ctx.definitions, parsed.unresolvedNotation, ctx.noteDeploymentFact);
    const decisions = await readDecisionResources(source, options);
    if (decisions.refusedTimesToLive.length > 0) ctx.noteDeploymentFact(DeploymentForm.HistoryTimeToLiveInvalid, null);
    const program: KernelJson = {
      identity: {
        processId: requireId(ctx.rootProcess), namespace: targetNamespace, sourceSha256: parsed.sha256, profile: source.profile,
        deployment: null, version: null, versionTag, tenant: null,
      },
      options,
      elements,
      flows,
      variables: declaredItems(ctx.rootProcess),
      processes: calledProcesses,
      // Table 10.1 `isExecutable`; admission refuses a process not marked executable (`process.notExecutable`).
      executable: ctx.rootProcess.isExecutable === true,
      decisionResources: decisions.resources,
      scriptResources: await readScriptResources(source, scriptResourceNames),
      retainedExtensions: retainedExtensions.map((extension) => ({ ...extension, name: { ...extension.name } })),
      declarations: processDeclarations(ctx, ctx.rootProcess),
      deploymentFacts: deploymentFacts.map((fact) => ({ ...fact })),
      priorities: rootPriorities,
      listeners: rootListeners,
      // No deployment carries an override: CIB sets one only through its job-definition API (CIB-LIM-0173).
      jobPriorityOverrides: [],
    };
    return { kind: "read", program, notices: [...drawn.notices, ...valueListNotices(ctx, decisions.listed), ...retryCycleNotices(ctx),
      ...outputCollectionNotices(ctx.nodes, elements, flows, decisions.resources, options), ...daysNotices],
      historyTimeToLive: statedHistoryDays(ctx, ctx.rootProcess).days,
      refusedTimesToLive: decisions.refusedTimesToLive };
  } catch (error: unknown) {
    if (error instanceof ReadRefusal) return { kind: "refused", code: error.code, element: error.element, evidence: error.evidence };
    throw error;
  }
}
