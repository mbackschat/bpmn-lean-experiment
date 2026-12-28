import {
  readOwn,
  requireExactKeys,
  requireNonemptyString,
  requireNonnegativeSafeInteger,
  requireNullableNonemptyString,
  requireObject,
  requirePositiveSafeInteger,
  requireString,
} from "./decoder-primitives.js";
import {
  FlowNodeOccurrencePublicationResultKind,
  FlowNodeOccurrenceRole,
  FlowNodeOccurrenceTerminalKind,
} from "./flow-node-occurrence-publications.js";
import type {
  FlowNodeOccurrenceBatch,
  FlowNodeOccurrenceKey,
  FlowNodeOccurrencePage,
  FlowNodeOccurrencePublicationDecodeContext,
  FlowNodeOccurrencePublicationRequest,
  FlowNodeOccurrencePublicationResult,
  ProcessInstanceRecord,
} from "./flow-node-occurrence-publications.js";
import { isDenseFlowNodeArray, requireGapPublication, requireUnavailablePublication } from "./flow-node-publication-decoder-primitives.js";
import {
  requirePublicationDefinitionIdentity,
  samePublicationDefinition,
} from "./publication-identity.js";

const defaultLimit = 50;
const maximumLimit = 100;
const roles: ReadonlySet<unknown> = new Set(Object.values(FlowNodeOccurrenceRole));
const terminals: ReadonlySet<unknown> = new Set(Object.values(FlowNodeOccurrenceTerminalKind));

export function decodeFlowNodeOccurrencePublicationRequest(
  value: unknown,
): FlowNodeOccurrencePublicationRequest {
  requireObject(value, "flow-node occurrence publication request");
  const hasLimit = Object.hasOwn(value, "limit");
  exact(value, "flow-node occurrence publication request", hasLimit
    ? ["afterRevision", "limit"]
    : ["afterRevision"]);
  return {
    afterRevision: requireNonnegativeSafeInteger(
      readOwn(value, "afterRevision"),
      "flow-node occurrence publication request.afterRevision",
    ),
    ...(hasLimit
      ? { limit: requirePublicationLimit(readOwn(value, "limit")) }
      : {}),
  };
}

export function decodeFlowNodeOccurrencePublicationPage(
  value: unknown,
  context: FlowNodeOccurrencePublicationDecodeContext,
): FlowNodeOccurrencePage {
  requireContext(context);
  requirePage(value, context);
  return value as FlowNodeOccurrencePage;
}

export function decodeFlowNodeOccurrencePublicationResult(
  value: unknown,
  context: FlowNodeOccurrencePublicationDecodeContext,
): FlowNodeOccurrencePublicationResult {
  requireContext(context);
  requireObject(value, "flow-node occurrence publication result");
  switch (readOwn(value, "kind")) {
    case FlowNodeOccurrencePublicationResultKind.Available:
      exact(value, "available flow-node occurrence publication result", ["kind", "page"]);
      requirePage(readOwn(value, "page"), context);
      return value as FlowNodeOccurrencePublicationResult;
    case FlowNodeOccurrencePublicationResultKind.Gap:
      requireGapPublication(value, context.afterRevision, "flow-node occurrence publication result");
      return value as FlowNodeOccurrencePublicationResult;
    case FlowNodeOccurrencePublicationResultKind.NotFound:
    case FlowNodeOccurrencePublicationResultKind.IntegrityFailure:
      exact(value, "flow-node occurrence publication result", ["kind"]);
      return value as FlowNodeOccurrencePublicationResult;
    case FlowNodeOccurrencePublicationResultKind.Unavailable:
      requireUnavailablePublication(value, "flow-node occurrence publication result");
      return value as FlowNodeOccurrencePublicationResult;
    default:
      throw new TypeError("flow-node occurrence publication result has an unknown kind");
  }
}

/** The canonical text of an occurrence key, for comparing keys by value. */
export function flowNodeOccurrenceKeyText(key: FlowNodeOccurrenceKey): string {
  return JSON.stringify([key.processInstanceId, key.elementId, key.activation, key.role]);
}

function requirePage(value: unknown, context: FlowNodeOccurrencePublicationDecodeContext): void {
  requireObject(value, "flow-node occurrence publication page");
  exact(value, "flow-node occurrence publication page", [
    "definition", "processInstanceId", "requestedAfterRevision", "pageThroughRevision", "headRevision", "batches",
  ]);
  const definition = requirePublicationDefinitionIdentity(
    readOwn(value, "definition"),
    "flow-node occurrence publication definition identity",
  );
  if (!samePublicationDefinition(definition, context.definition)) {
    throw new TypeError("flow-node occurrence publication definition identity does not match the expected identity");
  }
  if (requireNonemptyString(readOwn(value, "processInstanceId"), "Process-instance identity") !==
      context.processInstanceId) {
    throw new TypeError("Process-instance identity does not match");
  }
  const requested = requireNonnegativeSafeInteger(
    readOwn(value, "requestedAfterRevision"),
    "flow-node occurrence publication page.requestedAfterRevision",
  );
  if (requested !== context.afterRevision) {
    throw new TypeError("flow-node occurrence publication page cursor does not match the request");
  }
  const through = requireNonnegativeSafeInteger(
    readOwn(value, "pageThroughRevision"),
    "flow-node occurrence publication page.pageThroughRevision",
  );
  const head = requirePositiveSafeInteger(
    readOwn(value, "headRevision"),
    "flow-node occurrence publication page.headRevision",
  );
  if (requested > through || through > head) {
    throw new TypeError("flow-node occurrence publication page range is inconsistent");
  }
  const batches = readOwn(value, "batches");
  if (!isDenseFlowNodeArray(batches)) {
    throw new TypeError("flow-node occurrence publication page.batches must be a dense array");
  }
  const limit = context.limit ?? defaultLimit;
  requirePublicationLimit(limit);
  if (batches.length > limit) {
    throw new TypeError("flow-node occurrence publication page exceeds the requested batch limit");
  }
  if ((batches.length === 0) !== (requested === through)) {
    throw new TypeError("flow-node occurrence publication page batch count contradicts its range");
  }
  const lifecycle = new PageLifecycle(context.processInstanceId);
  let cursor = requested;
  for (const [index, batch] of batches.entries()) {
    cursor = requireBatch(batch, cursor, lifecycle, `flow-node occurrence publication page.batches[${index}]`)
      .throughRevision;
  }
  if (cursor !== through) {
    throw new TypeError("flow-node occurrence publication page batches do not reach pageThroughRevision");
  }
}

function requireBatch(
  value: unknown,
  expectedFrom: number,
  lifecycle: PageLifecycle,
  label: string,
): FlowNodeOccurrenceBatch {
  requireObject(value, label);
  exact(value, label, ["commandId", "fromRevision", "throughRevision", "transitions"]);
  requireNonemptyString(readOwn(value, "commandId"), `${label}.commandId`);
  const from = requireNonnegativeSafeInteger(readOwn(value, "fromRevision"), `${label}.fromRevision`);
  const through = requirePositiveSafeInteger(readOwn(value, "throughRevision"), `${label}.throughRevision`);
  if (from !== expectedFrom) throw new TypeError(`${label}.fromRevision is not contiguous`);
  if (through <= from) throw new TypeError(`${label} range is empty`);
  const transitions = readOwn(value, "transitions");
  if (!isDenseFlowNodeArray(transitions)) throw new TypeError(`${label}.transitions must be a dense array`);
  let prior = from;
  transitions.forEach((transition, index) => {
    const itemLabel = `${label}.transitions[${index}]`;
    requireObject(transition, itemLabel);
    const held = Object.hasOwn(transition, "ready");
    const released = Object.hasOwn(transition, "activated");
    const begun = Object.hasOwn(transition, "instances");
    const overtaken = Object.hasOwn(transition, "dropped");
    exact(transition, itemLabel, [
      "revision", "started", "ended", ...(held ? ["ready"] : []), ...(released ? ["activated"] : []),
      ...(begun ? ["instances"] : []), ...(overtaken ? ["dropped"] : []),
    ]);
    const revision = requirePositiveSafeInteger(readOwn(transition, "revision"), `${itemLabel}.revision`);
    if (revision <= prior || revision > through) {
      throw new TypeError(`${itemLabel}.revision is outside its batch or out of order`);
    }
    prior = revision;
    const started = readOwn(transition, "started");
    const ended = readOwn(transition, "ended");
    if (!isDenseFlowNodeArray(started) || !isDenseFlowNodeArray(ended) ||
        (started.length + ended.length === 0 && !held && !released && !begun && !overtaken)) {
      throw new TypeError(`${itemLabel} must start, end, make Ready or activate an occurrence, begin a process instance or drop a firing`);
    }
    if (begun) {
      const instances = readOwn(transition, "instances");
      // One current representation, as for `ready`: a micro-step that begins no process instance omits the list.
      if (!isDenseFlowNodeArray(instances) || instances.length === 0) {
        throw new TypeError(`${itemLabel}.instances must be a nonempty dense array`);
      }
      instances.forEach((record, recordIndex) => {
        const recordLabel = `${itemLabel}.instances[${recordIndex}]`;
        lifecycle.begin(requireInstanceRecord(record, recordLabel), recordLabel);
      });
    }
    started.forEach((start, startIndex) => {
      const startLabel = `${itemLabel}.started[${startIndex}]`;
      requireObject(start, startLabel);
      exact(start, startLabel, ["occurrence", "parent", "sourceType"]);
      const occurrence = requireKey(readOwn(start, "occurrence"), `${startLabel}.occurrence`);
      const parent = readOwn(start, "parent");
      if (parent !== null) {
        const parentKey = requireKey(parent, `${startLabel}.parent`);
        if (parentKey.processInstanceId !== occurrence.processInstanceId ||
            flowNodeOccurrenceKeyText(parentKey) === flowNodeOccurrenceKeyText(occurrence)) {
          throw new TypeError(`${startLabel}.parent must be another occurrence of its process instance`);
        }
      }
      lifecycle.start(occurrence, startLabel);
      requireNonemptyString(readOwn(start, "sourceType"), `${startLabel}.sourceType`);
    });
    if (released) {
      const activated = readOwn(transition, "activated");
      // One current representation, as for `ready`: a micro-step that releases nothing omits the list.
      if (!isDenseFlowNodeArray(activated) || activated.length === 0) {
        throw new TypeError(`${itemLabel}.activated must be a nonempty dense array`);
      }
      activated.forEach((key, activatedIndex) => {
        const activatedLabel = `${itemLabel}.activated[${activatedIndex}]`;
        lifecycle.activate(requireKey(key, activatedLabel), activatedLabel);
      });
    }
    ended.forEach((end, endIndex) => {
      const endLabel = `${itemLabel}.ended[${endIndex}]`;
      requireObject(end, endLabel);
      exact(end, endLabel, ["occurrence", "terminal"]);
      lifecycle.end(requireKey(readOwn(end, "occurrence"), `${endLabel}.occurrence`), endLabel);
      if (!terminals.has(readOwn(end, "terminal"))) throw new TypeError(`${endLabel}.terminal is unknown`);
    });
    if (held) {
      const ready = readOwn(transition, "ready");
      // One current representation: a micro-step that holds nothing omits the list rather than publishing it empty.
      if (!isDenseFlowNodeArray(ready) || ready.length === 0) throw new TypeError(`${itemLabel}.ready must be a nonempty dense array`);
      ready.forEach((key, readyIndex) => {
        const readyLabel = `${itemLabel}.ready[${readyIndex}]`;
        lifecycle.ready(requireKey(key, readyLabel), readyLabel);
      });
    }
    if (overtaken) {
      const dropped = readOwn(transition, "dropped");
      // One current representation, as for `ready`: a micro-step that drops no firing omits the list.
      if (!isDenseFlowNodeArray(dropped) || dropped.length === 0) {
        throw new TypeError(`${itemLabel}.dropped must be a nonempty dense array`);
      }
      dropped.forEach((fact, droppedIndex) => {
        const droppedLabel = `${itemLabel}.dropped[${droppedIndex}]`;
        requireObject(fact, droppedLabel);
        exact(fact, droppedLabel, ["occurrence", "interruptedBy"]);
        const occurrence = requireKey(readOwn(fact, "occurrence"), `${droppedLabel}.occurrence`);
        const interruptedBy = requireKey(readOwn(fact, "interruptedBy"), `${droppedLabel}.interruptedBy`);
        if (flowNodeOccurrenceKeyText(interruptedBy) === flowNodeOccurrenceKeyText(occurrence)) {
          throw new TypeError(`${droppedLabel}.interruptedBy must be another occurrence`);
        }
        lifecycle.drop(occurrence, droppedLabel);
      });
    }
    lifecycle.closeStep();
  });
  return value as FlowNodeOccurrenceBatch;
}

/**
 * The lifecycle facts one page shows: no occurrence starts, ends, becomes Ready or is activated twice, none becomes
 * Ready or is activated once it ended, none is activated in the step that makes it Ready, and none the page starts is
 * activated without having been made Ready, since only a held occurrence is released. A page may end or activate an
 * occurrence that began or became Ready before it, so neither needs its earlier fact in the page. A dropped firing's
 * occurrence never starts.
 */
class PageLifecycle {
  readonly #processInstanceId: string;
  readonly #begun = new Set<string>();
  readonly #started = new Set<string>();
  readonly #ended = new Set<string>();
  readonly #ready = new Set<string>();
  readonly #activated = new Set<string>();
  readonly #stepActivated = new Map<string, string>();
  readonly #dropped = new Set<string>();

  constructor(processInstanceId: string) {
    this.#processInstanceId = processInstanceId;
  }

  /** A process instance begins once; only the page's own instance begins without a caller. */
  begin(record: ProcessInstanceRecord, label: string): void {
    if (this.#begun.has(record.processInstanceId)) throw new TypeError(`${label} begins a process instance again`);
    if ((record.caller === null) !== (record.processInstanceId === this.#processInstanceId)) {
      throw new TypeError(`${label} has a caller exactly when it is not the page's process instance`);
    }
    this.#begun.add(record.processInstanceId);
  }

  start(key: FlowNodeOccurrenceKey, label: string): void {
    const text = flowNodeOccurrenceKeyText(key);
    if (this.#started.has(text) || this.#ended.has(text)) throw new TypeError(`${label} starts an occurrence again`);
    if (this.#dropped.has(text)) throw new TypeError(`${label} starts an occurrence whose firing was dropped`);
    this.#started.add(text);
  }

  end(key: FlowNodeOccurrenceKey, label: string): void {
    const text = flowNodeOccurrenceKeyText(key);
    if (this.#ended.has(text)) throw new TypeError(`${label} ends an occurrence again`);
    this.#ended.add(text);
  }

  ready(key: FlowNodeOccurrenceKey, label: string): void {
    const text = flowNodeOccurrenceKeyText(key);
    if (this.#ready.has(text) || this.#ended.has(text)) throw new TypeError(`${label} makes an occurrence Ready again`);
    if (this.#stepActivated.has(text)) throw new TypeError(`${label} activates an occurrence in the step that makes it Ready`);
    this.#ready.add(text);
  }

  activate(key: FlowNodeOccurrenceKey, label: string): void {
    const text = flowNodeOccurrenceKeyText(key);
    if (this.#activated.has(text)) throw new TypeError(`${label} activates an occurrence again`);
    if (this.#ended.has(text)) throw new TypeError(`${label} activates an occurrence that ended`);
    this.#activated.add(text);
    this.#stepActivated.set(text, label);
  }

  drop(key: FlowNodeOccurrenceKey, label: string): void {
    const text = flowNodeOccurrenceKeyText(key);
    if (this.#dropped.has(text)) throw new TypeError(`${label} drops a firing again`);
    if (this.#started.has(text) || this.#ended.has(text)) throw new TypeError(`${label} drops a firing whose occurrence started`);
    this.#dropped.add(text);
  }

  /** Ends one step: its Ready list was read after its activations, so a never-Ready activation is told only now. */
  closeStep(): void {
    for (const [text, label] of this.#stepActivated) {
      if (this.#started.has(text) && !this.#ready.has(text)) {
        throw new TypeError(`${label} activates an occurrence the page started without making it Ready`);
      }
    }
    this.#stepActivated.clear();
  }
}

/** A record names a definition exactly when it names a caller: the root instance runs the page's own definition. */
function requireInstanceRecord(value: unknown, label: string): ProcessInstanceRecord {
  requireObject(value, label);
  exact(value, label, ["processInstanceId", "definition", "businessKey", "caller"]);
  requireNonemptyString(readOwn(value, "processInstanceId"), `${label}.processInstanceId`);
  const businessKey = readOwn(value, "businessKey");
  if (businessKey !== null) requireString(businessKey, `${label}.businessKey`);
  const caller = readOwn(value, "caller");
  if (caller !== null) requireKey(caller, `${label}.caller`);
  const definition = readOwn(value, "definition");
  if ((definition === null) !== (caller === null)) {
    throw new TypeError(`${label} must name a definition exactly when it names a caller`);
  }
  if (definition !== null) requireCalledDefinition(definition, `${label}.definition`);
  return value as ProcessInstanceRecord;
}

function requireCalledDefinition(value: unknown, label: string): void {
  requireObject(value, label);
  exact(value, label, ["key", "namespace", "version", "versionTag", "deployment", "tenant", "sourceSha256"]);
  requireNonemptyString(readOwn(value, "key"), `${label}.key`);
  for (const field of ["namespace", "versionTag", "tenant"] as const) {
    const text = readOwn(value, field);
    if (text !== null) requireString(text, `${label}.${field}`);
  }
  const version = readOwn(value, "version");
  if (version !== null) requirePositiveSafeInteger(version, `${label}.version`);
  const deployment = readOwn(value, "deployment");
  if (deployment !== null) requireNonnegativeSafeInteger(deployment, `${label}.deployment`);
  const digest = requireNullableNonemptyString(readOwn(value, "sourceSha256"), `${label}.sourceSha256`);
  if (digest !== null && !/^[0-9a-f]{64}$/u.test(digest)) throw new TypeError(`${label}.sourceSha256 must be a SHA-256 digest`);
}

function requireKey(value: unknown, label: string): FlowNodeOccurrenceKey {
  requireObject(value, label);
  exact(value, label, ["processInstanceId", "elementId", "activation", "role"]);
  requireNonemptyString(readOwn(value, "processInstanceId"), `${label}.processInstanceId`);
  requireNonemptyString(readOwn(value, "elementId"), `${label}.elementId`);
  requirePositiveSafeInteger(readOwn(value, "activation"), `${label}.activation`);
  if (!roles.has(readOwn(value, "role"))) throw new TypeError(`${label}.role is unknown`);
  return value as FlowNodeOccurrenceKey;
}

function requireContext(context: FlowNodeOccurrencePublicationDecodeContext): void {
  requireObject(context, "flow-node occurrence publication decode context");
  const hasLimit = Object.hasOwn(context, "limit");
  exact(context, "flow-node occurrence publication decode context", hasLimit
    ? ["definition", "processInstanceId", "afterRevision", "limit"]
    : ["definition", "processInstanceId", "afterRevision"]);
  requirePublicationDefinitionIdentity(
    readOwn(context, "definition"),
    "flow-node occurrence publication decode context.definition",
  );
  requireNonemptyString(
    readOwn(context, "processInstanceId"),
    "flow-node occurrence publication decode context.processInstanceId",
  );
  requireNonnegativeSafeInteger(
    readOwn(context, "afterRevision"),
    "flow-node occurrence publication decode context.afterRevision",
  );
  if (hasLimit) requirePublicationLimit(readOwn(context, "limit"));
}

function requirePublicationLimit(value: unknown): number {
  const limit = requirePositiveSafeInteger(value, "flow-node occurrence publication limit");
  if (limit > maximumLimit) {
    throw new TypeError("flow-node occurrence publication limit must be from 1 through 100");
  }
  return limit;
}

function exact(value: object, label: string, keys: string[]): void {
  requireExactKeys(value, label, keys);
}
