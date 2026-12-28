/**
 * Shared builders of the admission refusal tables (`admission-refusals-*.test.ts`): kernel IL programs in the wire
 * form `decodeProgram` reads, small enough that each row names the one construct a refusal code applies to.
 *
 * A row is the base program `Start -> Task -> End` with the construct swapped in or added. Every row is checked against
 * its refusal code, and a row's optional `control` is the same construct in its admitted form: it shows the refusal is
 * the construct's, not the program's. Admission refuses a dangling reference (`il.reference`), so before a row is
 * admitted `wired` derives every flow list and Scope membership from the flows and parents the row leaves; only a
 * `raw` row, which tests that refusal, is admitted as written.
 */
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

import { admit, decodeProgram, ThrowTag, UnlistedThrow, UnlistedTrigger } from "./lean-paired.ts";

export type Json = Record<string, unknown>;

/** The wire record of a Terminate End Event's throw, spelled once by the IL that owns it. */
export const terminateThrow: string = ThrowTag.Terminate;

const slice = JSON.parse(readFileSync(new URL("./fixtures/simple-boolean.program.json", import.meta.url), "utf8")) as Json;

// Values, expressions and value sources.

export const bool = (value: boolean): Json => ({ kind: "boolean", value });
/** A `ValueSource` given literally. */
export const text = (value: string): Json => ({ literal: { value } });
/** A `ValueSource` given by an expression. */
export const computed = (body: Json): Json => ({ expression: { body } });
export const variable = (name: string): Json => ({ variable: { name } });
/** A literal value source: a wire value, or the text of a `ValueSource String` such as a retry cycle's. */
export const literalValue = (value: Json | string): Json => ({ literal: { value } });
export const simpleBoolean = (value = true): Json => ({ simpleBoolean: { body: { literal: { value } } } });
export const foreign = (): Json => ({ foreign: { language: "juel", source: "${x}" } });
/** A JUEL node table (`Kernel.IL.Types.Juel`), in its wire form. */
export const juel = (...nodes: Array<Json | string>): Json => ({ juel: { nodes } });
/** A Data Association's `sourceRef` items as the reader carries them: the one item a plain read names. */
const readSources = (source: Json, dialect: string): string[] => {
  const read = dialect === "dataAssociation" && typeof source === "object" && source !== null && "variable" in source ? source.variable : null;
  return typeof read === "object" && read !== null && "name" in read && typeof read.name === "string" ? [read.name] : [];
};

/** A mapping of the expression `source`; `sources` are a Data Association's `sourceRef` items, `[]` for a CIB mapping. */
export const mapping = (target: string, source: Json, dialect = "ioParameter", sources = readSources(source, dialect), scopeLocal = false): Json =>
  ({ target, source: { expression: { body: source } }, dialect, sources, scopeLocal });
/** A mapping whose source is the structured value `nodes` (`Kernel.MappingSource.structured`), root last. */
export const structuredMapping = (target: string, nodes: Json[], dialect = "ioParameter"): Json =>
  ({ target, source: { structured: { nodes } }, dialect, sources: [], scopeLocal: false });
/** A `variables="all"` entry of a copy list (`Kernel.VariableCopy`). */
export const allVariables = (scopeLocal = false): Json => ({ allVariables: { scopeLocal } });
/** A copy list: each mapping as a value copy, each `allVariables` entry as it is. */
export const copies = (entries: Json[]): Json[] => entries.map((entry) => "allVariables" in entry ? entry : { copy: { mapping: entry } });

// Subscriptions.

export const timer = (schedule: Json): Json => ({ timer: { payload: { schedule, exclusive: null } } });
export const duration = (lexeme: string): Json => timer({ duration: { value: text(lexeme) } });
export const date = (lexeme: string): Json => timer({ date: { value: text(lexeme) } });
export const cycle = (lexeme: string, dialect = "iso8601"): Json => timer({ cycle: { value: text(lexeme), dialect } });
export const messageBody = (over: Json = {}): Json =>
  ({ messageRef: null, name: null, correlation: [], interfaceRef: null, operationRef: null, itemRef: null, ...over });
export const message = (over: Json = {}): Json => ({ message: { payload: messageBody(over) } });
/** A QName in its wire form, of the base program's namespace (none) unless `namespace` says otherwise. */
export const qName = (localName: string, namespace: string | null = null): Json => ({ namespace, localName });
export const signal = (): Json => ({ signal: { payload: { signalRef: qName("Sig"), name: text("S") } } });
export const condition = (): Json => ({ condition: { payload: { condition: simpleBoolean(), variableName: null, variableEvents: [] } } });
export const errorTrigger = (over: Json = {}): Json => ({ error: { payload: { code: null, codeVariable: null, messageVariable: null, ...over } } });
export const escalationTrigger = (over: Json = {}): Json => ({ escalation: { payload: { code: null, codeVariable: null, ...over } } });
export const compensationTrigger = "compensation";
export const cancelTrigger = "cancel";
/** A definition the BPMN 2.0.2 tables do not list for its position: an `UnlistedTrigger` or `UnlistedThrow` form. */
export const unlisted = (form: UnlistedTrigger | UnlistedThrow): Json => ({ unlisted: { form } });
/** A reference to the ItemDefinition `id` (`ItemRef`). */
export const itemRef = (id: string, isCollection = false): Json => ({ id, isCollection });
/** An ItemAwareElement's declaration (`ItemDecl`); a `null` `collection` is a Property's, which has no `isCollection`. */
export const itemDecl = (id: string, item: Json | null = null, collection: boolean | null = false, name: string | null = null): Json =>
  ({ id, name, itemRef: item, collection, unboundReference: false, unassociated: false, dataStore: null });
/** `alternatives` are a Multiple Event's definitions after the first; `parallelMultiple` its Parallel Multiple mark. */
export const subscription = (trigger: Json | string, outputs: Json[] = [], alternatives: Array<Json | string> = [], parallelMultiple = false): Json =>
  ({ trigger, outputs, alternatives, parallelMultiple, definitionRefs: [], dataOutputs: [] });
/** A criterion of the key `key`, whose one Correlation Property `P` its binding binds, unless `over` says otherwise. */
export const criterion = (key: string, value: Json, over: Json = {}): Json => ({ key, keyProperties: ["P"], property: "P", value, ...over });
/** A message trigger an Operation carries, the channel a correlated catch needs. */
export const channel = (over: Json = {}): Json => ({ messageRef: "M", name: text("M"), interfaceRef: "I", operationRef: "O", ...over });

// Elements.

const header = (id: string, sourceType: string, parent: string | null): Json =>
  ({ id, origin: { definition: null, sourceId: id }, sourceType, parent });

export const envelope = (over: Json = {}): Json => ({
  incoming: ["f1"], outgoing: ["f2"], inputs: [], outputs: [], boundaries: [], multiInstance: null, compensationHandlers: [], compensationAssociations: [], forCompensation: false,
  defaultFlow: null, asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], standardLoop: null,
  priorities: { job: null, task: null }, listeners: [], ...over,
});

/** An Event's or Gateway's `EventEnvelope` with `over` merged into the empty one. */
export const eventEnvelope = (over: Json = {}): Json => ({
  asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], inputs: [], outputs: [], priorities: { job: null, task: null }, listeners: [], ...over,
});

export const boundary = (id: string, trigger: Json | string, over: Json = {}, outputs: Json[] = []): Json =>
  ({ id, sourceId: id, subscription: subscription(trigger, outputs), interrupting: true, outgoing: [], envelope: eventEnvelope(), ...over });

/** A `FormMetadata` with `over` merged into the empty form. */
export const form = (over: Json = {}): Json => ({ key: null, fields: [], ref: null, ...over });

export const userWork = (over: Json = {}): Json => ({
  user: {
    payload: {
      name: null, assignee: null, candidateUsers: [], candidateGroups: [], form: { key: null, fields: [], ref: null }, dueDate: null,
      followUpDate: null, priority: null, description: null, taskListeners: [], properties: [], ...over,
    },
  },
});
/** A User Task's `bpmn:property`: `write` is the mapping its `camunda:` attributes declare, `null` for a bare one. */
export const taskProperty = (id: string, write: Json | null = null, name: string | null = null): Json => ({ id, name, write });
/** Service work; `taskDefinition` marks a Task's `bpmnLean:taskDefinition` extension. */
export const serviceWork = (protocol = "http", operation = "get", delegateRoot: string | null = null, taskDefinition = false): Json =>
  ({ service: { payload: { protocol, operation, keyed: false, declared: null, delegateRoot, resultVariable: null, fields: [], taskDefinition, properties: [], connector: null } } });
/** Service work bound as `serviceWork()`'s and declared an external task of topic `invoices`, with `errorDefinitions`. */
export const externalWork = (errorDefinitions: Json[] = []): Json => {
  const work = serviceWork() as { service: { payload: Json } };
  const declared = { family: "externalTask", text: "invoices", topic: { literal: { value: "invoices" } }, errorDefinitions };
  return { service: { payload: { ...work.service.payload, declared } } };
};
export const receiveWork = (over: Json = {}, instantiate = false, data: Json = {}): Json =>
  ({ receive: { payload: { message: messageBody(over), instantiate, dataOutputs: [], outputSets: 0, ...data } } });
/**
 * A Call Activity's work; unless `over` sets `calledQName`, a literal `calledElement` resolves to that id in the base
 * program's namespace, as the reader resolves an unprefixed name.
 */
export const callWork = (over: Json = {}): Json => {
  const calledElement = (over.calledElement ?? text("Called")) as Json;
  const literal = (calledElement.literal as Json | undefined)?.value;
  return {
    call: {
      payload: {
        calledElement, calledQName: typeof literal === "string" ? qName(literal) : null, binding: "latest", tenant: null,
        businessKeys: [], ...over, inputs: copies((over.inputs ?? []) as Json[]), outputs: copies((over.outputs ?? []) as Json[]),
      },
    },
  };
};

export const sendWork = (over: Json = {}): Json => ({ send: { payload: { binding: { protocol: "http", operation: "post" }, declared: null, delegateRoot: null, resultVariable: null, fields: [], recipient: null, correlation: [], messageRef: null, operationRef: null, properties: [], connector: null, ...over } } });
export const scriptWork = (over: Json = {}): Json =>
  ({ script: { payload: { format: "js", source: "1", resultVariable: null, resource: null, ...over } } });
export const ruleWork = (over: Json = {}): Json =>
  ({ rule: { payload: { decision: text("d"), resultVariable: null, binding: "latest", resultMapping: "singleEntry", tenant: null, ...over } } });

/** A Multi-Instance loop the kernel runs: one User Task per item of a collection variable, read once on entry. */
export const loop = (over: Json = {}): Json => ({
  mode: "parallel", count: { collection: { items: variable("items") } }, elementVariable: null, completionCondition: null,
  inputDataItem: "item", outputDataItem: "result", outputCollection: null,
  asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], loopDataInputRef: null, inputDataItemName: null, associations: [],
  behavior: "all", oneBehaviorEventRef: null, noneBehaviorEventRef: null, complexBehaviors: [], ...over,
});

/** The definition a called process is bound to; a binding field set here is refused. */
export const definitionRef = (key: string, over: Json = {}): Json =>
  ({ key, namespace: null, version: null, versionTag: null, deployment: null, tenant: null, sourceSha256: null, ...over });

/** An Activity: `work` is a `Work` value, `env` overrides the envelope fields, `parent` its enclosing Scope. */
export const activity = (id: string, work: Json | string, env: Json = {}, parent: string | null = null): Json =>
  ({ activity: { header: header(id, "task", parent), payload: { work, envelope: envelope(env) } } });

export const start = (id: string, trigger: Json | string | null = null, outputs: Json[] = [], parent: string | null = null): Json => ({
  start: {
    header: header(id, "startEvent", parent),
    payload: {
      subscription: trigger === null ? null : subscription(trigger, outputs), outgoing: ["f1"], initiator: null, form: { key: null, fields: [], ref: null },
      envelope: eventEnvelope(),
    },
  },
});

const event = (id: string, sourceType: string, role: Json, placement: string, parent: string | null, incoming: string[],
  alternativeThrows: Array<Json | string> = []): Json =>
  ({ event: { header: header(id, sourceType, parent), payload: { role, placement, incoming, outgoing: [], alternativeThrows, definitionRefs: [], envelope: eventEnvelope() } } });

/** An End Event throwing `record` (a `Throw` value), and `alternativeThrows` besides it as a Multiple End Event. */
export const end = (id: string, record: Json | string = "none", parent: string | null = null, alternativeThrows: Array<Json | string> = []): Json =>
  event(id, "endEvent", { throw: { record } }, "finish", parent, ["f2"], alternativeThrows);

export const catchEvent = (id: string, trigger: Json | string, outputs: Json[] = [], parent: string | null = null): Json =>
  event(id, "intermediateCatchEvent", { catch: { subscription: subscription(trigger, outputs) } }, "intermediate", parent, ["f1"]);

export const link = (id: string, role: "linkCatch" | "linkThrow", name: string, parent: string | null = null): Json =>
  event(id, role === "linkCatch" ? "intermediateCatchEvent" : "intermediateThrowEvent", { [role]: { name } }, "intermediate", parent,
    role === "linkCatch" ? [] : ["f1"]);

/** An Event-Based Gateway's kind; `instantiation` is `none`, `exclusive` or `parallel`. */
export const eventBased = (instantiation = "none"): Json => ({ eventBased: { instantiation } });

export const gateway = (id: string, kind: Json | string, over: Json = {}, parent: string | null = null): Json =>
  ({ gateway: { header: header(id, "gateway", parent), payload: { kind, incoming: ["f1"], outgoing: ["f2"], envelope: eventEnvelope(), ...over } } });

/** A Scope; `kind` is `"embedded"`, a transaction or an Event Sub-Process kind. */
export const scope = (id: string, kind: Json | string, over: Json = {}, env: Json = {}, parent: string | null = null): Json => ({
  scope: {
    header: header(id, "subProcess", parent),
    payload: { kind, children: [], localVariables: [], items: [], envelope: envelope(env), ...over },
  },
});
export const eventSubProcess = (trigger: Json | string, interrupting: boolean): Json =>
  ({ eventSubProcess: { start: subscription(trigger), interrupting } });

/**
 * `program` with the start Event `${id}S` of each Event Sub-Process `id` of `ids`, flowing to an End: its subscription
 * is the kind's start, the second copy of one start that `bpmn-source` writes alike and admission compares
 * (`scope.eventSubProcess.startDiffers`).
 */
export function withEventSubProcessStart(program: Json, ...ids: string[]): Json {
  return ids.reduce(withStartOf, program);
}

function withStartOf(program: Json, id: string): Json {
  const element = (program.elements as Json[]).find((entry) => elementId(entry) === id);
  const kind = ((element?.scope as Json | undefined)?.payload as Json | undefined)?.kind as Json | undefined;
  const started = (kind?.eventSubProcess as Json | undefined)?.start;
  assert.ok(started !== undefined, `the program has no Event Sub-Process ${id}`);
  const opened = start(`${id}S`, null, [], id) as { start: { payload: Json } };
  const startEvent = { start: { ...opened.start, payload: { ...opened.start.payload, subscription: started } } };
  return endAfter(append(program, startEvent), `${id}S`);
}

export const flow = (id: string, source: string, target: string, conditionExpression: Json | null = null): Json =>
  ({ id, source, target, condition: conditionExpression, immediate: true, listeners: [] });

/** The throw record of a Signal `signal()` names, sent to every receiver. */
export const signalThrow: Json = { signal: { payload: { ...(signal() as { signal: { payload: Json } }).signal.payload,
  payload: [], businessKey: null, asynchronous: false } } };

const renamed = (of: Json, name: string): Json => ({ signal: { payload: { ...(of.signal as { payload: Json }).payload, signalRef: qName(name), name: text(name) } } });
/** `signal()` and `signalThrow` of the Signal `name`, for a model that needs more than one. */
export const hears = (name: string): Json => renamed(signal(), name);
export const throws = (name: string): Json => renamed(signalThrow, name);

/** An intermediate throw Event `id` in `parent` throwing `record`. */
export const throwing = (id: string, record: Json | string, parent: string | null = null): Json => ({
  event: {
    header: header(id, "intermediateThrowEvent", parent),
    payload: { role: { throw: { record } }, placement: "intermediate", incoming: [], outgoing: [], alternativeThrows: [], definitionRefs: [], envelope: eventEnvelope() },
  },
});

/** The automatic Sub-Process `id`, `idS → idE`, whose output writes `value` into `name` when it completes. */
export const writer = (id: string, name: string, value: string, parent: string | null = null, env: Json = {}): [Json[], Json[]] => [[
  scope(id, "embedded", {}, { outputs: [mapping(name, literalValue({ kind: "string", value }))], ...env }, parent),
  start(`${id}S`, null, [], id), end(`${id}E`, "none", id),
], [flow(`${id}s`, `${id}S`, `${id}E`)]];

/** `program` with the base elements replaced by `elements` and its flows by `flows`. */
export const model = (elements: Json[], flows: Json[]) => (program: Json): Json => ({ ...program, elements, flows });

// Programs.

/** `Start -> Task -> End`, the admitted base every row mutates. */
export function base(): Json {
  return {
    ...slice,
    variables: [],
    processes: [],
    elements: [start("S"), activity("T", "manual"), end("E")],
    flows: [flow("f1", "S", "T"), flow("f2", "T", "E")],
  };
}

/** The element with its header's `origin` replaced. */
export function withOrigin(element: Json, origin: Json): Json {
  const [tag, body] = Object.entries(element)[0] as [string, Json];
  return { [tag]: { ...body, header: { ...(body.header as Json), origin } } };
}

/** An Event, Gateway or start element with `over` merged into its `EventEnvelope`. */
export function withEventEnvelope(element: Json, over: Json): Json {
  const [tag, body] = Object.entries(element)[0] as [string, Json];
  const payload = body.payload as Json;
  return { [tag]: { ...body, payload: { ...payload, envelope: { ...(payload.envelope as Json), ...over } } } };
}

/** The header identifier of an element. */
export const elementId = (element: Json): string => ((Object.values(element)[0] as Json).header as Json).id as string;

/** The program with the element `id` replaced by `element`. */
export function replace(program: Json, id: string, element: Json): Json {
  const elements = program.elements as Json[];
  assert.ok(elements.some((entry) => elementId(entry) === id), `the base program has no element ${id}`);
  return { ...program, elements: elements.map((entry) => (elementId(entry) === id ? element : entry)) };
}

/** The program with its Sequence Flow `id` carrying `conditionExpression`. */
export const conditionOn = (program: Json, id: string, conditionExpression: Json | null): Json =>
  ({ ...program, flows: (program.flows as Json[]).map((entry) => (entry.id === id ? { ...entry, condition: conditionExpression } : entry)) });

export const append = (program: Json, ...elements: Json[]): Json => ({ ...program, elements: [...(program.elements as Json[]), ...elements] });

/** The program with `flows` added. */
export const withFlows = (program: Json, ...flows: Json[]): Json => ({ ...program, flows: [...(program.flows as Json[]), ...flows] });

/**
 * `program` with an End Event `<id>End` beside the element `id`, entered by a flow from it: a level whose End a row
 * replaced keeps one, as BPMN 2.0.2 requires of a level with a start Event (`start.withoutEnd`).
 */
export function endAfter(program: Json, id: string): Json {
  const element = (program.elements as Json[]).find((entry) => elementId(entry) === id);
  assert.ok(element !== undefined, `the program has no element ${id}`);
  const parent = ((Object.values(element)[0] as Json).header as Json).parent as string | null;
  return withFlows(append(program, end(`${id}End`, "none", parent)), flow(`${id}_toEnd`, id, `${id}End`));
}

/**
 * `shape` with a task in its Scope `id` that the Scope's entry begins: a Scope without a start Event or a child to begin
 * is refused (`scope.implicitStart`).
 */
export const beginning = (shape: (program: Json) => Json, id = "T") => (program: Json): Json =>
  append(shape(program), activity(`${id}Task`, "manual", { incoming: [], outgoing: [] }, id));

/**
 * `T` becomes an Exclusive Gateway choosing among `candidates` with the default `fd`, a second flow to `E`: a sole
 * conditioned candidate without a default is refused (`gateway.exclusive.singleConditionWithoutDefault`).
 */
export const choice = (candidates: string[]) => (program: Json): Json =>
  withFlows(replace(program, "T", gateway("T", { exclusive: { candidates, default: "fd" } })), flow("fd", "T", "E"));

/**
 * `program` with `over` merged into its options. Where `over` selects a value other than the standards reading's, the
 * program runs under the fixed schedule unless `over` names one, since admission refuses such a value beside
 * `orderInvariant` (`profile.branchSchedule.orderInvariant`), `abnormalScopeEnd`'s and `interruptedScopeEnd`'s excepted.
 */
export const withOptions = (program: Json, over: Json): Json => {
  const standards = base().options as Json;
  const selects = Object.entries(over).some(([field, value]) => field !== "abnormalScopeEnd" && field !== "interruptedScopeEnd" && JSON.stringify(value) !== JSON.stringify(standards[field]));
  return { ...program, options: { ...(program.options as Json), ...(selects ? { branchSchedule: "declarationDepthFirst" } : {}), ...over } };
};

/**
 * The base program with its Task replaced by `element`. No Sequence Flow enters or leaves an Event Sub-Process
 * (`flow.eventSubProcess`), so one replacing the Task takes neither of its flows and the start flows straight to the End.
 */
export const task = (element: Json) => (program: Json): Json => {
  const replaced = replace(program, "T", element);
  const kind = ((element.scope as { payload?: { kind?: unknown } } | undefined)?.payload?.kind);
  if (typeof kind !== "object" || kind === null || !("eventSubProcess" in kind)) return replaced;
  const flows = (replaced.flows as Json[]).filter((entry) => entry.id !== "f2");
  return { ...replaced, flows: flows.map((entry) => (entry.id === "f1" ? { ...entry, target: "E" } : entry)) };
};

// Tables.

export type Row = Readonly<{
  code: string;
  description: string;
  mutate: (program: Json) => Json;
  /** The same construct in its admitted form. */
  control?: (program: Json) => Json;
  /** The row is admitted as written, without `wired`. */
  raw?: boolean;
}>;

const payloadOf = (element: Json): Json => (Object.values(element)[0] as Json).payload as Json;

/**
 * `program` with an End Event `<id>End` beside its host for each boundary Event `id` the program gives no flow, entered by
 * a flow from it, as BPMN 2.0.2 requires of every boundary Event but a Compensation one (`event.withoutOutflow`).
 */
export function continuingBoundaries(program: Json): Json {
  const left = new Set((program.flows as Json[]).map((entry) => entry.source));
  const bare = (program.elements as Json[]).flatMap((element) =>
    (((payloadOf(element).envelope as Json | undefined)?.boundaries as Json[] | undefined) ?? [])
      .filter((entry) => !left.has(entry.id) && (entry.subscription as Json).trigger !== compensationTrigger)
      .map((entry) => ({ id: entry.id as string, parent: ((Object.values(element)[0] as Json).header as Json).parent as string | null })));
  return withFlows(append(program, ...bare.map(({ id, parent }) => end(`${id}End`, "none", parent))),
    ...bare.map(({ id }) => flow(`${id}_toEnd`, id, `${id}End`)));
}

/** `row` with both its forms' boundary Events continued (`continuingBoundaries`). */
export const continued = (row: Row): Row => {
  const { control } = row;
  return { ...row, mutate: (program) => continuingBoundaries(row.mutate(program)),
    ...(control === undefined ? {} : { control: (program: Json): Json => continuingBoundaries(control(program)) }) };
};

/**
 * The program with the flows whose endpoints it lacks removed, every element's and boundary's flow lists rebuilt from
 * the remaining flows, and every Scope's children rebuilt from the elements naming it as parent.
 */
export function wired(program: Json): Json {
  const elements = program.elements as Json[];
  const ids = new Set(elements.map(elementId));
  const boundaryIds = new Set(elements.flatMap((element) =>
    (((payloadOf(element).envelope as Json | undefined)?.boundaries as Json[] | undefined) ?? []).map((entry) => entry.id as string)));
  const flows = (program.flows as Json[]).filter((entry) =>
    (ids.has(entry.source as string) || boundaryIds.has(entry.source as string)) && ids.has(entry.target as string));
  const into = (id: string): string[] => flows.filter((entry) => entry.target === id).map((entry) => entry.id as string);
  const from = (id: string): string[] => flows.filter((entry) => entry.source === id).map((entry) => entry.id as string);
  const rewired = elements.map((element) => {
    const [tag, body] = Object.entries(element)[0] as [string, Json];
    const id = elementId(element);
    const payload = body.payload as Json;
    const children = elements.filter((child) => ((Object.values(child)[0] as Json).header as Json).parent === id).map(elementId);
    const lists = (over: Json): Json => {
      const envelope = tag === "activity" || tag === "scope" ? over.envelope as Json : undefined;
      if (envelope === undefined) return tag === "start" ? { ...over, outgoing: from(id) } : { ...over, incoming: into(id), outgoing: from(id) };
      const boundaries = (envelope.boundaries as Json[]).map((entry) => ({ ...entry, outgoing: from(entry.id as string) }));
      return { ...over, envelope: { ...envelope, incoming: into(id), outgoing: from(id), boundaries } };
    };
    const rebuilt = tag === "scope" ? lists({ ...payload, children }) : lists(payload);
    return { [tag]: { ...body, payload: rebuilt } };
  });
  return { ...program, elements: rewired, flows };
}

/**
 * The first refusal of `json` after it decodes, wired unless `raw`: a decode failure is a defect of the row, never a
 * refusal.
 */
export function refusalOf(json: Json, raw = false): string | null {
  const decoded = decodeProgram(raw ? json : wired(json));
  assert.ok(decoded.ok, decoded.ok ? "" : `the row's program does not decode: ${decoded.refusal}`);
  return admit(decoded.value);
}

/** One test per row, plus one that the unmutated base program is admitted. */
export function refusalTests(family: string, rows: readonly Row[]): void {
  test(`${family}: the base program is admitted`, () => assert.equal(refusalOf(base()), null));
  for (const row of rows) {
    test(`${family}: ${row.description} is refused as ${row.code}`, () => {
      assert.equal(refusalOf(row.mutate(base()), row.raw), row.code);
      if (row.control !== undefined) assert.equal(refusalOf(row.control(base()), row.raw), null, "the control form is admitted");
    });
  }
}
