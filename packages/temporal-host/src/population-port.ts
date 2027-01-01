/**
 * Binds the host's `PopulationPort` to the TypeScript kernel's population layer, beside `kernel-port.ts` the only
 * module of this package that binds the ports' type parameters to the kernel; an operation that needs the hooks record
 * it reaches through the run layer's entry for it (`runMessageReceivers` and its siblings). Kernel values cross the
 * port in the continuation codec's form (`wire-codec.ts`), so the ingress carries them through Updates, Activities and
 * Continue-As-New without reading them.
 *
 * A fan-out machine's work list and entries are persistent stacks; on the wire they are flat arrays, so the depth of an
 * encoded machine never grows with its stack.
 */
import {
  ActivationRole,
  referenceJson,
  CommandTag,
  DefinitionSelectorTag,
  DeliveryTriggerTag,
  FailureTag,
  recorded,
  FanOutEntryTag,
  FanOutNextTag,
  InputTag,
  MessageAddressTag,
  PendingTag,
  PublishMode,
  ReceiverTag,
  ResolutionTag,
  SignalReach,
  StartTriggerTag,
  cascadeBound,
  cascadeStopCode,
  channelToJson,
  criteriaRefusal,
  defaultBounds,
  definitionCapabilities,
  deploymentSummary,
  elementActivity,
  elementHeader,
  elementScope,
  emissionStartedId,
  fanOutBegin,
  fanOutEntryJson,
  fanOutNext,
  fanOutPass,
  fanOutRecord,
  fanOutSnapshot,
  hostView,
  inOrder,
  jobPriorityOverrideCode,
  linearizeReceivers,
  messageStartCandidates,
  populationCommandFromJson,
  publicationFormRefusal,
  broadcastFormRefusal,
  evaluationFormRefusal,
  nameWithinBound,
  orderedEntries,
  publishedNames,
  publishedReferences,
  refusesSignalVariables,
  compactRegistryCurrent,
  compactRegistryCount,
  compactRegistryWith,
  emptyCompactRegistry,
  registerSummary,
  resolutionJson,
  rootStarts,
  runConditionalStartVerdict,
  runMessageReceivers,
  runReachOccurrence,
  runSignalStartReceivers,
  runStep,
  signalAddressToJson,
  signalReceiversOf,
  startCriteriaRefusal,
  startedInstanceId,
  timerInstanceId,
  timerOccurrences,
  timerStartCheck,
  type Binding,
  type BroadcastIntent,
  type Command,
  type DefinitionSelector,
  type DeploymentSummary,
  type CompactRegistry,
  type Emission,
  type FanOutEntry,
  type FanOutMachine,
  type Failure,
  type Issuer,
  type MessageChannel,
  type OccurrenceRef,
  type Outcome,
  type Pending,
  type Program,
  type Publication,
  type Receiver,
  type RecordedFailure,
  type Resolution,
  type SignalAddress,
  type StartInput,
  type StartTrigger,
  type State,
  type Value,
} from "@bpmn-lean/kernel";

import { canonicalBytes, chainCapacity, utf8Bytes } from "./capacity.js";
import { assertNever } from "./host-machine.js";
import { hostRecorded, outcomeWithinHost, programWithinHost } from "./kernel-port.js";
import { isRecord } from "./population-attempt.js";
import { deploymentLostCode } from "./population-lost.js";
import { fanOutCapacityCode, timerOccurrenceClosedCode } from "./population.js";
import { TimerVerdictKind } from "./port.js";
import type {
  CommandView, DerivedBytes, FanOutStep, JsonValue, OccurrenceId, PopulationPort, PopulationStep, ReceiverView, RefusalParts, ResolutionParts, SelectorView, TimerVerdict, Wire,
} from "./port.js";
import { shardOf } from "./shard-spread.js";
import { fromWire, toWire } from "./wire-codec.js";

/** PROBE: above so many variables an instance says "ask me". */
const comparedVariables = 32;
/**
 * PROBE: what an entry holds of a variable's value, and a look of the value it asks for, `null` for a kind that no criterion matches. It is
 * taken of the kind and the value alone, as the kernel compares them, since a Null and an Integer also carry a type.
 */
function fingerprint(value: Value): number | null {
  const { tag } = value;
  return tag === "null" || tag === "bool" || tag === "int" || tag === "string" ? shardOf(`${tag} ${"value" in value ? String(value.value) : ""}`, 2 ** 32) : null;
}
/** PROBE: what a Message asks the parts for (`intake.ts`), `null` where it names no Message. */
export function lookOf(command: Wire): { readonly name: string; readonly key?: string; readonly vars: readonly (readonly [string, number])[] } | null {
  const { message, businessKey, criteria } = publicationOf(command);
  if (message.tag !== MessageAddressTag.Name) return null;
  const keys = [businessKey, ...criteria.map(({ target, expected }) => target.tag === "businessKey" && expected.tag === "string" ? expected.value : null)]
    .filter((key) => key !== null);
  return { name: message.name, ...(keys[0] === undefined ? {} : { key: keys[0] }), vars: criteria.flatMap(({ target, expected }) => {
    const value = fingerprint(expected);
    return value !== null && (target.tag === "processVariable" || target.tag === "localVariable") ? [[target.name, value] as const] : [];
  }) };
}

/**
 * Every identifier the host publishes of the program: each element's own and authored identifier and each boundary's,
 * which an occurrence or a start names; each sequence flow's, which a job wait and an incident name; and the Messages,
 * Interfaces, Operations and Signals a subscription or Signal throw references, which an open wait, a Message scan's
 * receiver and a broadcast name. All are BPMN BaseElement identifiers.
 */
function* elementIdentifiers(program: Program): Generator<string> {
  for (const element of program.elements) {
    const header = elementHeader(element);
    const envelope = elementActivity(element)?.[1].envelope ?? elementScope(element)?.[1].envelope ?? null;
    yield header.id;
    yield header.origin.sourceId;
    for (const boundary of envelope?.boundaries ?? []) yield* [boundary.id, boundary.sourceId];
  }
  for (const flow of program.flows) yield flow.id;
  yield* publishedReferences(program);
}

/** The longest of the program's published identifiers by `measure`. */
function longestIdentifier(program: Program, measure: (identifier: string) => number): number {
  let longest = 0;
  for (const identifier of elementIdentifiers(program)) longest = Math.max(longest, measure(identifier));
  return longest;
}

/** The stop entry of an occurrence and of a start receiver, their identifiers `x`s of the given canonical bytes. */
function stopEntryBytes(instanceIdBytes: number, identifierBytes: number): number {
  const text = (bytes: number): string => "x".repeat(Math.max(0, bytes - canonicalBytes("")));
  const failure: RecordedFailure = { tag: FailureTag.Unsupported, code: fanOutCapacityCode };
  const largest = Number.MAX_SAFE_INTEGER;
  const receivers: Receiver[] = [
    {
      tag: ReceiverTag.Occurrence,
      ref: { processInstanceId: text(instanceIdBytes), element: text(identifierBytes), activation: largest, role: ActivationRole.MultiInstanceBody },
    },
    { tag: ReceiverTag.Start, deploymentId: largest, startEvent: text(identifierBytes) },
  ];
  return Math.max(...receivers.map((target) => canonicalBytes(fanOutEntryJson({ tag: FanOutEntryTag.Failed, target, failure }))));
}

/**
 * A delivery the ingress hands a chain: a Signal's broadcast reach, which carries its emission's issuer, or a
 * publication's Message delivery, which carries the publication and so its issuer.
 */
type Delivery =
  | Readonly<{ signal: Readonly<{ address: SignalAddress; variables: readonly Binding[]; issuer: Issuer | null; target: OccurrenceRef }> }>
  | Readonly<{ message: Readonly<{ target: OccurrenceRef; channel: MessageChannel; publication: Publication }> }>;

/**
 * A start the ingress asks a new chain to make; a Timer start's trigger takes the chain's logical time. `issuer` is the
 * publication's, the emission's or the evaluation's, and `null` for a Timer start, which CIB's job executor fires
 * without a user (`Kernel.Population.Timers.timerStart`).
 */
type StartRequest = Readonly<{
  startEvent: string;
  instanceId: string;
  variables: readonly Binding[];
  businessKey: string | null;
  trigger: StartTrigger | null;
  issuer: Issuer | null;
}>;

/**
 * A pending item on the wire: a receiver names its emission by position in `FlatMachine.emissions`, since the receivers
 * of one snapshot share it, variables included.
 */
type FlatPending =
  | Extract<Pending, { tag: PendingTag.Intent }>
  | Readonly<{ tag: PendingTag.Receiver; emission: number | null; receiver: Receiver }>;

/** A fan-out machine on the wire: its stacks as arrays, top first, and each emission its receivers share once. */
type FlatMachine = Readonly<{
  commandId: string; emissions: readonly Emission[]; pending: readonly FlatPending[]; reversed: readonly FanOutEntry[];
  budget: number; stopped: boolean;
}>;

type Stack<T> = Readonly<{ head: T; tail: Stack<T> }> | null;

function stackOf<T>(items: readonly T[]): Stack<T> {
  let stack: Stack<T> = null;
  for (let index = items.length - 1; index >= 0; index -= 1) stack = { head: items[index] as T, tail: stack };
  return stack;
}

function itemsOf<T>(stack: Stack<T>): T[] {
  const items: T[] = [];
  for (let at = stack; at !== null; at = at.tail) items.push(at.head);
  return items;
}

/** The machine's pending items as the wire writes them, and the emissions they name. */
function flatPending(machine: FanOutMachine): readonly [readonly FlatPending[], readonly Emission[]] {
  const positions = new Map<Emission, number>();
  const pending = itemsOf(machine.pending as Stack<Pending>).map((item): FlatPending => {
    if (item.tag === PendingTag.Intent) return item;
    if (item.emission !== null && !positions.has(item.emission)) positions.set(item.emission, positions.size);
    return { ...item, emission: item.emission === null ? null : positions.get(item.emission)! };
  });
  return [pending, [...positions.keys()]];
}

/** A machine's wire form; `machineFromWire` inverts it. */
export function machineToWire(machine: FanOutMachine): Wire {
  const [pending, emissions] = flatPending(machine);
  const flat: FlatMachine = {
    commandId: machine.commandId,
    emissions,
    pending,
    reversed: itemsOf(machine.reversed as Stack<FanOutEntry>),
    budget: machine.budget,
    stopped: machine.stopped,
  };
  return toWire(flat);
}

export function machineFromWire(wire: Wire): FanOutMachine {
  const { emissions, pending, reversed, ...rest } = fromWire(wire) as FlatMachine;
  const items = pending.map((item): Pending => {
    if (item.tag === PendingTag.Intent) return item;
    const emission = item.emission === null ? null : emissions[item.emission];
    if (emission === undefined) throw new TypeError("a pending receiver names no emission of its machine");
    return { ...item, emission };
  });
  return { ...rest, pending: stackOf(items), reversed: stackOf(reversed) } as FanOutMachine;
}

const decode = <T>(wire: Wire): T => fromWire(wire) as T;

function reference(ref: OccurrenceRef): ReceiverView {
  return { kind: "occurrence", occurrence: referenceJson(ref) as unknown as OccurrenceId };
}

function receiverView(receiver: Receiver): ReceiverView {
  switch (receiver.tag) {
    case ReceiverTag.Occurrence: return reference(receiver.ref);
    case ReceiverTag.Start: return { kind: "start", deploymentId: receiver.deploymentId, startEvent: receiver.startEvent };
  }
  return assertNever(receiver);
}

function selectorView(selector: DefinitionSelector | null): SelectorView | null {
  if (selector === null) return null;
  switch (selector.tag) {
    case DefinitionSelectorTag.ProcessKey: return { processKey: selector.key };
    case DefinitionSelectorTag.Deployment: return { deploymentId: selector.deploymentId };
  }
  return assertNever(selector);
}

function commandView(command: Command): CommandView {
  switch (command.tag) {
    case CommandTag.Publish: {
      const publication = command.publication;
      const message = publication.message;
      return {
        kind: "publish",
        commandId: publication.commandId,
        definition: selectorView(publication.definition),
        executions: publication.mode !== PublishMode.StartOnly,
        starts: publication.mode !== PublishMode.ExecutionsOnly,
        channel: message.tag === MessageAddressTag.Channel ? channelToJson(message.channel) as JsonValue : null,
        name: message.tag === MessageAddressTag.Name ? message.name : null,
      };
    }
    case CommandTag.Broadcast: {
      const sent = command.broadcast;
      return { kind: "broadcast", commandId: sent.commandId, address: signalAddressToJson(sent.address), hasVariables: sent.variables.length > 0 };
    }
    case CommandTag.EvaluateConditions:
      return { kind: "evaluateConditions", commandId: command.evaluation.commandId, definition: selectorView(command.evaluation.definition) };
    case CommandTag.TimerStart: {
      const fired = command.timerStart;
      return { kind: "timerStart", commandId: fired.commandId, deploymentId: fired.deploymentId, startEvent: fired.startEvent, dueMs: fired.dueMs };
    }
    case CommandTag.OverrideJobPriority:
      return { kind: "overrideJobPriority", commandId: command.command.commandId, code: jobPriorityOverrideCode() };
  }
  return assertNever(command);
}

/**
 * `entries` as the host answers them: when the fan-out stopped at its budget and that budget, the host's, is below the
 * kernel's cascade bound, the stop entry's code is the host's `code`, since the kernel would have gone on; a stop at
 * the kernel's own bound keeps the kernel's code.
 */
export function hostCapacityEntries(entries: readonly FanOutEntry[], stopped: boolean, budget: number, code: string): readonly FanOutEntry[] {
  const last = entries.at(-1);
  if (!stopped || budget >= cascadeBound || last === undefined || last.tag !== FanOutEntryTag.Failed) return entries;
  return [...entries.slice(0, -1), { ...last, failure: { tag: FailureTag.Unsupported, code } }];
}

/** Whether a finished fan-out stopped at its bound: its last entry is the stop `machineStop` records. */
function stoppedAtBound(entries: readonly FanOutEntry[]): boolean {
  const last = entries.at(-1);
  return last !== undefined && last.tag === FanOutEntryTag.Failed && last.failure.tag === FailureTag.Unsupported &&
    last.failure.code === cascadeStopCode();
}

/** The instances whose emissions the pending items still carry, first item first, each once. */
function cutEmitters(machine: FanOutMachine): readonly string[] {
  const emitters = new Set<string>();
  for (let rest = machine.pending as Stack<Pending>; rest !== null; rest = rest.tail) {
    const emitter = rest.head.tag === PendingTag.Intent ? rest.head.emitter : rest.head.emission?.emitter ?? null;
    if (emitter !== null) emitters.add(emitter);
  }
  return [...emitters];
}

type SnapshotStep = Extract<FanOutStep, { readonly kind: "snapshot" }>;

/** The step of each pending intent met, which every machine that still holds the intent shares. */
const thrownSteps = new WeakMap<Pending, SnapshotStep>();

/** The snapshot steps of the pending intents before a receiver, and past a first receiver those behind it. */
function thrownAhead(machine: FanOutMachine): readonly SnapshotStep[] {
  const steps: SnapshotStep[] = [];
  let rest = machine.pending as Stack<Pending>;
  if (rest?.head.tag === PendingTag.Receiver) rest = rest.tail;
  for (; rest !== null && rest.head.tag === PendingTag.Intent; rest = rest.tail) {
    const held = thrownSteps.get(rest.head) ?? nextStep({ ...machine, pending: rest });
    if (held.kind !== "snapshot") throw new TypeError("a pending intent asks for its snapshot");
    thrownSteps.set(rest.head, held);
    steps.push(held);
  }
  return steps;
}

function nextStep(machine: FanOutMachine): FanOutStep {
  const next = fanOutNext(machine);
  switch (next.tag) {
    case FanOutNextTag.Reach:
      return {
        kind: "reach", receiver: toWire(next.receiver), view: receiverView(next.receiver),
        emission: next.emission === null ? null : toWire(next.emission),
      };
    case FanOutNextTag.Snapshot:
      return { kind: "snapshot", address: signalAddressToJson(next.emission.address), emission: toWire(next.emission), emitter: next.emission.emitter };
    case FanOutNextTag.Done:
      return { kind: "done", entries: next.entries.map(toWire), stopped: stoppedAtBound(next.entries) };
  }
  return assertNever(next);
}

function populationStep(program: Program, stepped: Outcome): PopulationStep<State> {
  const outcome = outcomeWithinHost(program, stepped);
  return outcome.ok ? { kind: "committed", state: outcome.value } : { kind: "failed", failure: toWire(hostRecorded(outcome.failure)) };
}

function parts(resolution: ResolutionParts): Resolution {
  const entries = (wires: readonly Wire[]): readonly FanOutEntry[] => wires.map((wire) => decode<FanOutEntry>(wire));
  switch (resolution.kind) {
    case "committed":
      return { tag: ResolutionTag.Committed, target: decode<OccurrenceRef>(resolution.target), cascade: entries(resolution.cascade) };
    case "failed":
      return { tag: ResolutionTag.Failed, target: decode<OccurrenceRef>(resolution.target), failure: decode<RecordedFailure>(resolution.failure) };
    case "fanOut": return { tag: ResolutionTag.FanOut, entries: entries(resolution.entries) };
    case "noMatch": return { tag: ResolutionTag.NoMatch };
    case "ambiguous": return { tag: ResolutionTag.Ambiguous };
    case "rejected": return { tag: ResolutionTag.Rejected, code: resolution.code };
    case "unsupported": return { tag: ResolutionTag.Unsupported, code: resolution.code };
  }
  return assertNever(resolution);
}

type CommandPayloads = Readonly<{
  publication: Publication | null;
  broadcast: Extract<Command, { tag: CommandTag.Broadcast }>["broadcast"] | null;
  evaluation: Extract<Command, { tag: CommandTag.EvaluateConditions }>["evaluation"] | null;
}>;

/** A command's payload for the port operations that each take one kind, any other kind there being a host fault; the
 * one match of those operations, so a new command kind is decided here. */
function commandPayloads(command: Wire): CommandPayloads {
  const issued = decode<Command>(command);
  const none: CommandPayloads = { publication: null, broadcast: null, evaluation: null };
  switch (issued.tag) {
    case CommandTag.Publish: return { ...none, publication: issued.publication };
    case CommandTag.Broadcast: return { ...none, broadcast: issued.broadcast };
    case CommandTag.EvaluateConditions: return { ...none, evaluation: issued.evaluation };
    case CommandTag.TimerStart:
    case CommandTag.OverrideJobPriority:
      return none;
  }
  return assertNever(issued);
}

function publicationOf(command: Wire): Publication {
  const { publication } = commandPayloads(command);
  if (publication === null) throw new TypeError("not a publication");
  return publication;
}

function broadcastOf(command: Wire): NonNullable<CommandPayloads["broadcast"]> {
  const { broadcast } = commandPayloads(command);
  if (broadcast === null) throw new TypeError("not a broadcast");
  return broadcast;
}

function evaluationOf(command: Wire): NonNullable<CommandPayloads["evaluation"]> {
  const { evaluation } = commandPayloads(command);
  if (evaluation === null) throw new TypeError("not a Conditional evaluation");
  return evaluation;
}

/** The emission of an API broadcast: its issuer, and no business key, origin or emitter (`Kernel.Population.Signals.broadcast`). */
function broadcastEmission(command: Wire): Emission {
  const sent = broadcastOf(command);
  return { address: sent.address, variables: sent.variables, businessKey: null, origin: null, emitter: null, issuer: sent.issuer };
}

/** What a committed state hands the population. A kind added here has to be measured by `derivedBytes` before it compiles. */
const intentsOf = (program: Program, state: State): ReturnType<typeof hostView>["broadcasts"] => hostView(program, state).broadcasts;
type Intent = ReturnType<typeof intentsOf>[number];

type SentSignal = Pick<Emission, "address" | "variables" | "businessKey" | "issuer">;

function signalDelivery(sent: SentSignal, target: OccurrenceRef): Wire {
  return toWire({ signal: { address: sent.address, variables: sent.variables, issuer: sent.issuer, target } } satisfies Delivery);
}

function signalStart(sent: SentSignal, instanceId: string, startEvent: string): Wire {
  return startRequest({
    startEvent, instanceId, variables: [], businessKey: sent.businessKey,
    trigger: { tag: StartTriggerTag.Signal, address: sent.address, variables: sent.variables }, issuer: sent.issuer,
  });
}

/**
 * The receiver whose identity takes the most canonical bytes: an instance identity may hold control characters, which
 * JSON writes as six bytes each, and an element's identifier is an XML name, of which JSON escapes nothing.
 */
const widestReceiver: OccurrenceRef = {
  processInstanceId: "\u0000".repeat(defaultBounds.instanceIdentityBytes), element: "x".repeat(chainCapacity.elementIdentifierBytes),
  activation: Number.MAX_SAFE_INTEGER, role: ActivationRole.MultiInstanceBody,
};

function derivedBytes(intent: Intent): DerivedBytes {
  const { processInstanceId, element } = widestReceiver;
  return { delivery: canonicalBytes(signalDelivery(intent, widestReceiver)), start: canonicalBytes(signalStart(intent, processInstanceId, element)) };
}

function rootStart(program: Program, publicStart: string) {
  const found = rootStarts(program).find(([named]) => named === publicStart);
  if (found === undefined) throw new TypeError(`no root start Event is published as ${publicStart}`);
  return found[1];
}

function startRequest(request: StartRequest): Wire {
  return toWire(request);
}

/** A command-level refusal, a form's or a publication's criteria's; it only rejects or refuses as unsupported, so another failure is a defect. */
function refusalParts(refusal: Failure): RefusalParts {
  const record = recorded(refusal);
  if (!record.ok) throw new TypeError("publication-request-unanswered");
  const { tag, code } = record.value;
  switch (tag) {
    case FailureTag.Rejected: return { kind: "rejected", code };
    case FailureTag.Unsupported: return { kind: "unsupported", code };
    case FailureTag.RolledBack:
    case FailureTag.SemanticFailure:
      throw new TypeError(`publication refusal ${code} is not command-level`);
  }
  return assertNever(tag);
}

const commandRefusalParts = (refusal: Failure | null): ResolutionParts | null => refusal === null ? null : refusalParts(refusal);

/** The kernel's refusals of a Timer start, and the host's own, that say more of a driver than that one date brought no start. */
const timerRefusals: Readonly<Record<string, TimerVerdictKind.TooEarly | TimerVerdictKind.Superseded | TimerVerdictKind.Used | TimerVerdictKind.Undeployed>> = {
  "timer-not-due": TimerVerdictKind.TooEarly,
  "timer-start-superseded": TimerVerdictKind.Superseded,
  "timer-start-occurrence-consumed": TimerVerdictKind.Used,
  [timerOccurrenceClosedCode]: TimerVerdictKind.Used,
  "definition-not-deployed": TimerVerdictKind.Undeployed,
  "no-start-event": TimerVerdictKind.Undeployed,
  [deploymentLostCode]: TimerVerdictKind.Undeployed,
};

function timerVerdict(resolution: JsonValue): TimerVerdict {
  const answer = resolution as { readonly kind: string; readonly code?: string; readonly entries?: readonly { readonly kind: string; readonly instanceId?: string; readonly code?: string }[] };
  const entry = answer.entries?.[0];
  if (entry?.kind === "started" && entry.instanceId !== undefined) return { kind: TimerVerdictKind.Started, processInstanceId: entry.instanceId };
  const code = answer.code ?? entry?.code;
  if (code === undefined) throw new TypeError(`no answer of a Timer start: ${answer.kind}`);
  // A start that failed is one refused date, whatever its code: the codes above are the population's own of the command.
  const kind = answer.code === undefined ? TimerVerdictKind.Refused : timerRefusals[code] ?? TimerVerdictKind.Refused;
  return kind === TimerVerdictKind.Refused || kind === TimerVerdictKind.Undeployed ? { kind, code } : { kind };
}

/** `value` as a failure that an ingress can record, `null` where this version knows none of that shape; nothing else of it is taken over. */
export function readFailure(value: unknown): Wire | null {
  if (!isRecord(value)) return null;
  const { tag, code } = value;
  const known = Object.values(FailureTag).find((name) => name === tag);
  return known === undefined || typeof code !== "string" ? null : toWire({ tag: known, code } satisfies RecordedFailure);
}

export const populationPort: PopulationPort<Program, State, FanOutMachine> = {
  decodeCommand: (kind, json) => {
    let command: Command | null;
    try {
      command = populationCommandFromJson(kind, json, "population command");
    } catch (error) {
      throw new TypeError(error instanceof Error ? error.message : String(error));
    }
    if (command === null) throw new TypeError(`no population command is named ${kind}`);
    return { view: commandView(command), command: toWire(command) };
  },
  deploymentSummary: (program) => toWire(deploymentSummary(program)),
  identifierBytes: (program) => longestIdentifier(program, canonicalBytes),
  // Identifiers keep the byte measure: the reader admits only ASCII identifiers, so their bytes are the characters CIB's
  // columns count; a name may hold any text, so it is counted in characters (code points) as `EVENT_NAME_` counts them.
  publishedWithinBound: (program) =>
    longestIdentifier(program, utf8Bytes) <= chainCapacity.elementIdentifierBytes && publishedNames(program).every(nameWithinBound),
  identityBytes: (program) => program.options.bounds.instanceIdentityBytes,
  emptyRegistry: toWire(emptyCompactRegistry),
  registerSummary: (registry, deploymentId, candidate, atMs) => {
    const compact = decode<CompactRegistry>(registry);
    const summary = decode<DeploymentSummary>(candidate);
    const registered = registerSummary(compact, deploymentId, summary);
    if (!registered.ok) return { refused: registered.error };
    const { versions } = registered.value;
    const summarized: DeploymentSummary = { ...summary, deploymentId, versions, deployedAtMs: atMs };
    return { summary: toWire(summarized), key: summary.key, versions, registry: toWire(compactRegistryWith(compact, summarized)) };
  },
  registryReads: (candidate) => {
    const summary = decode<DeploymentSummary>(candidate);
    return { keys: [...new Set([summary.key, ...summary.keys])], names: [...new Set(summary.messageStartNames)] };
  },
  summaryVersions: (summary) => decode<DeploymentSummary>(summary).versions,
  summaryKey: (summary) => decode<DeploymentSummary>(summary).key,
  projectedRegistry: (readings, records) => toWire({
    counts: records.flatMap((record) => record.count === 0 ? [] : [[record.key, record.count] as const]),
    current: records.flatMap((record) => record.current === null ? []
      : [{ deploymentId: record.current.deploymentId, key: record.key, messageStartNames: record.current.messageStartNames }]),
    readings: decode<CompactRegistry>(readings).readings,
  } satisfies CompactRegistry),
  registryRecords: (registry) => {
    const compact = decode<CompactRegistry>(registry);
    const keys = [...new Set([...compact.counts.map(([key]) => key), ...compact.current.map((entry) => entry.key)])];
    return keys.map((key) => {
      const current = compactRegistryCurrent(compact, key);
      return { key, count: compactRegistryCount(compact, key),
        current: current === null ? null : { deploymentId: current.deploymentId, messageStartNames: current.messageStartNames } };
    });
  },
  readingsOf: (registry) => toWire({ ...emptyCompactRegistry, readings: decode<CompactRegistry>(registry).readings }),
  currentOf: (registry, key) => compactRegistryCurrent(decode<CompactRegistry>(registry), key)?.deploymentId ?? null,
  publicationRefusal: (registry, command) => {
    const publication = publicationOf(command);
    const readings = decode<CompactRegistry>(registry).readings;
    return commandRefusalParts(publicationFormRefusal(publication)
      ?? criteriaRefusal(readings, publication.mode === PublishMode.StartOnly, publication.criteria));
  },
  broadcastRefusal: (command) => commandRefusalParts(broadcastFormRefusal(broadcastOf(command))),
  evaluationRefusal: (command) => commandRefusalParts(evaluationFormRefusal(evaluationOf(command))),
  startRefusal: (summary, command) =>
    commandRefusalParts(startCriteriaRefusal(decode<DeploymentSummary>(summary).messageCorrelation, publicationOf(command).criteria)),
  timerStartCheck: (registry, deployment, startEvent, dueMs, atMs, consumed) =>
    timerStartCheck(decode<CompactRegistry>(registry), deployment === null ? null : decode<DeploymentSummary>(deployment), startEvent, dueMs, atMs,
      consumed),
  startedInstanceId,
  timerInstanceId,
  timerVerdict,
  nextTimerOccurrence: (summary, startEvent, afterMs) =>
    timerOccurrences(decode<DeploymentSummary>(summary), startEvent, afterMs === null ? 0 : afterMs + 1, 1)?.[0] ?? null,
  timerStartIndex: (summary, startEvent) => {
    const index = decode<DeploymentSummary>(summary).timerStarts.findIndex(([id]) => id === startEvent);
    return index < 0 ? null : index;
  },
  emissionStartedId: (emission, commandId, deploymentId, startEvent) =>
    emissionStartedId(decode<Emission>(emission), commandId, deploymentId, startEvent),
  linearize: (waiting, starts) => linearizeReceivers(
    waiting.map(([instanceId, refs]) => [instanceId, refs.map((ref) => decode<OccurrenceRef>(ref))] as const),
    starts.map(([deploymentId, receivers]) => [deploymentId, receivers.map((receiver) => decode<Receiver>(receiver))] as const),
  ).map(toWire),
  receiverView: (receiver) => receiverView(decode<Receiver>(receiver)),
  broadcastEmission: (command) => toWire(broadcastEmission(command)),
  broadcastBegin: (command, snapshot, budget) => {
    const emission = broadcastEmission(command);
    const sent = decode<Command & { tag: CommandTag.Broadcast }>(command).broadcast;
    const ordered = inOrder((receiver: Receiver) => receiver, snapshot.map((wire) => decode<Receiver>(wire)), sent.order);
    if (ordered === null) return null;
    return fanOutBegin(sent.commandId, ordered.map((receiver): Pending => ({ tag: PendingTag.Receiver, emission, receiver })), budget);
  },
  conditionsBegin: (command, starts, budget) => {
    const evaluation = evaluationOf(command);
    const ordered = inOrder((receiver: Receiver) => receiver, starts.map((wire) => decode<Receiver>(wire)), evaluation.order);
    if (ordered === null) return null;
    return fanOutBegin(evaluation.commandId,
      ordered.map((receiver): Pending => ({ tag: PendingTag.Receiver, emission: null, receiver })), budget);
  },
  fanOutPass,
  cascadeBegin: (commandId, emitter, intents, budget) => fanOutBegin(commandId,
    intents.map((intent): Pending => ({ tag: PendingTag.Intent, emitter, intent: decode<BroadcastIntent>(intent) })), budget),
  fanOutNext: nextStep,
  fanOutSnapshot: (machine, receivers) => {
    const taken = fanOutSnapshot(machine, receivers.map((wire) => decode<Receiver>(wire)), null);
    if (!taken.ok) throw new TypeError(`fan-out snapshot: ${taken.error}`);
    return taken.value;
  },
  fanOutRecord: (machine, entry, intents, emitter) => fanOutRecord(machine, decode<FanOutEntry>(entry),
    intents.map((intent) => decode<BroadcastIntent>(intent)), emitter),
  machineWire: machineToWire,
  machineOf: machineFromWire,
  fanOutAhead: (machine) => {
    const [pending, emissions] = flatPending(machine);
    const shared = emissions.map(toWire);
    return pending.map((item) => ({
      receiver: item.tag === PendingTag.Receiver ? toWire(item.receiver) : null,
      emission: item.tag === PendingTag.Receiver && item.emission !== null ? shared[item.emission]! : null,
      bytes: canonicalBytes(toWire(item)),
    }));
  },
  fanOutThrown: thrownAhead,
  fanOutCut: cutEmitters,
  fanOutSpent: (machine) => ({ ...machine, budget: 0 }),
  fanOutReach: (machine) => machine.budget,
  stopEntryBytes,
  occurrenceReceiver: (target) => toWire({ tag: ReceiverTag.Occurrence, ref: decode<OccurrenceRef>(target) } satisfies Receiver),
  receiverTarget: (receiver) => {
    const decoded = decode<Receiver>(receiver);
    if (decoded.tag !== ReceiverTag.Occurrence) throw new TypeError("a start receiver has no target occurrence");
    return toWire(decoded.ref);
  },
  startReceiver: (deploymentId, startEvent) => toWire({ tag: ReceiverTag.Start, deploymentId, startEvent } satisfies Receiver),
  deliveredEntry: (target) => toWire({ tag: FanOutEntryTag.Delivered, target: decode<OccurrenceRef>(target) } satisfies FanOutEntry),
  skippedEntry: (target) => toWire({ tag: FanOutEntryTag.Skipped, target: decode<OccurrenceRef>(target) } satisfies FanOutEntry),
  failedEntry: (receiver, failure) =>
    toWire({ tag: FanOutEntryTag.Failed, target: decode<Receiver>(receiver), failure: decode<RecordedFailure>(failure) } satisfies FanOutEntry),
  startedEntry: (summary, instanceId, startEvent) => {
    const registered = decode<DeploymentSummary>(summary);
    const version = registered.versions.find(([key]) => key === registered.key)?.[1];
    if (version === undefined) throw new TypeError(`deployment ${String(registered.deploymentId)} has no version of its key`);
    return toWire({ tag: FanOutEntryTag.Started, instanceId, deploymentId: registered.deploymentId, version, startEvent } satisfies FanOutEntry);
  },
  hostCapacityEntries: (entries, stopped, budget, code) =>
    hostCapacityEntries(entries.map((wire) => decode<FanOutEntry>(wire)), stopped, budget, code).map(toWire),
  renderResolution: (resolution) => resolutionJson(parts(resolution)) as JsonValue,
  renderEntries: (entries) => entries.map((wire) => fanOutEntryJson(decode<FanOutEntry>(wire)) as JsonValue),
  messageDelivery: (command, target, channel) => {
    const publication = publicationOf(command);
    return toWire({ message: { target: decode<OccurrenceRef>(target), channel: decode<MessageChannel>(channel), publication } } satisfies Delivery);
  },
  signalDelivery: (emission, target) => signalDelivery(decode<Emission>(emission), decode<OccurrenceRef>(target)),
  signalStart: (emission, instanceId, startEvent) => signalStart(decode<Emission>(emission), instanceId, startEvent),
  messageStart: (command, instanceId, startEvent, channel) => {
    const publication = publicationOf(command);
    return startRequest({
      startEvent, instanceId, variables: publication.variables, businessKey: publication.businessKey,
      trigger: { tag: StartTriggerTag.Message, channel: decode<MessageChannel>(channel), payload: publication.payload },
      issuer: publication.issuer,
    });
  },
  timerStartRequest: (instanceId, startEvent) =>
    startRequest({ startEvent, instanceId, variables: [], businessKey: null, trigger: null, issuer: null }),
  conditionStart: (command, instanceId, startEvent) => {
    const evaluation = evaluationOf(command);
    return startRequest({
      startEvent, instanceId, variables: evaluation.variables, businessKey: evaluation.businessKey, trigger: { tag: StartTriggerTag.Condition },
      issuer: evaluation.issuer,
    });
  },
  publication: (command) => toWire(publicationOf(command)),
  messageAddress: (command) => toWire(publicationOf(command).message),
  signalReceivers: (program, state, address, emitter) =>
    signalReceiversOf(program, state, decode<SignalAddress>(address), emitter).map(toWire),
  messageReceivers: (program, state, publication) => {
    const scanned = runMessageReceivers(program, state, decode<Publication>(publication));
    return scanned.ok
      ? { kind: "receivers", receivers: scanned.value.map(([ref, channel]) => [toWire(ref), toWire(channel)] as const) }
      : { kind: "refused", refusal: refusalParts(scanned.failure) };
  },
  waitEntries: (state, addresses) => {
    const instances = orderedEntries(state.slots.instances);
    if (instances.length > 1) throw new TypeError("the probe has no called Processes");
    const key = instances[0]?.[1].businessKey ?? null;
    const compared = orderedEntries(state.variables).flatMap(([, own]) => orderedEntries(own)).flatMap(([name, held]) => {
      const value = fingerprint(held);
      return value === null ? [] : [[name, value] as const];
    });
    return addresses.flatMap(({ occurrence: { elementId, activation, role }, message }) => message?.name === undefined ? []
      : [{ wait: `${elementId} ${String(activation)} ${role ?? ""}`, name: message.name, key, vars: compared.length > comparedVariables ? null : compared }]);
  },
  waitOf: (target) => {
    const { element, activation, role } = decode<OccurrenceRef>(target);
    return `${element} ${String(activation)} ${role ?? ""}`;
  },
  populationReach: (program, state, delivery, atMs) => {
    const sent = decode<Delivery>(delivery);
    if ("signal" in sent) {
      const { address, variables, issuer, target } = sent.signal;
      const reached = runReachOccurrence(programWithinHost(program), state, address, variables, issuer, target, atMs);
      return reached.skipped ? { kind: "skipped" } : populationStep(program, reached.outcome);
    }
    const { target, channel, publication } = sent.message;
    return populationStep(program, runStep(programWithinHost(program), state, {
      tag: InputTag.Deliver,
      payload: {
        occurrence: target, trigger: { tag: DeliveryTriggerTag.Message, channel }, correlation: publication.criteria,
        payload: publication.payload as Value | null, variables: publication.variables, localVariables: publication.localVariables,
        triggeredScopeVariables: publication.triggeredScopeVariables, atMs, conditionChoices: [], issuer: publication.issuer, answers: [],
      },
    }, null));
  },
  populationStart: (program, request, atMs) => {
    const asked = decode<StartRequest>(request);
    const input: StartInput = {
      instanceId: asked.instanceId, startEvent: rootStart(program, asked.startEvent), variables: asked.variables,
      trigger: asked.trigger ?? { tag: StartTriggerTag.Timer, logicalTimeMs: atMs }, businessKey: asked.businessKey, atMs,
      conditionChoices: [], issuer: asked.issuer, answers: [],
    };
    // A Conditional start's predicate is asked over the exact input it then starts with (CIB-EXT-0044).
    if (input.trigger.tag === StartTriggerTag.Condition) {
      const verdict = runConditionalStartVerdict(program, input);
      if (!verdict.ok) return { kind: "failed", failure: toWire(hostRecorded(verdict.failure)) };
      if (!verdict.value) return { kind: "passed" };
    }
    return populationStep(program, runStep(programWithinHost(program), null, { tag: InputTag.Start, payload: input }, null));
  },
  hostRefusal: (code) => toWire({ tag: FailureTag.Rejected, code } satisfies RecordedFailure),
  capacityFailure: (code) => toWire({ tag: FailureTag.Unsupported, code } satisfies RecordedFailure),
  intentsOf: (program, state) => intentsOf(program, state).map(toWire),
  derivedBytes: (intent) => derivedBytes(decode<Intent>(intent)),
  instanceIdOf: (state) => state.instanceId,
  failureCode: (failure) => decode<RecordedFailure>(failure).code,
  signalStartReceivers: (program, deploymentId, address, variables) =>
    runSignalStartReceivers(deploymentId, program, decode<SignalAddress>(address), decode<readonly Binding[]>(variables)).map(toWire),
  emissionAddress: (emission) => toWire(decode<Emission>(emission).address),
  emissionVariables: (emission) => toWire(decode<Emission>(emission).variables),
  emissionThrower: (emission) => decode<Emission>(emission).emitter,
  messageStartCandidates: (program, message) => {
    const starts = rootStarts(program);
    return messageStartCandidates(program, decode<Parameters<typeof messageStartCandidates>[1]>(message)).map(([startEvent, channel]) => {
      const named = starts.find(([, own]) => own === startEvent);
      if (named === undefined) throw new TypeError(`Message start ${startEvent} is no root start`);
      return [named[0], toWire(channel)] as const;
    });
  },
  refusesSignalVariables,
  conditionalStarts: (program) => {
    const starts = rootStarts(program);
    return definitionCapabilities(program).starts.filter((start) => start.condition).map((start) => {
      const named = starts.find(([, own]) => own === start.startEventId);
      if (named === undefined) throw new TypeError(`Conditional start ${start.startEventId} is no root start`);
      return named[0];
    });
  },
};
