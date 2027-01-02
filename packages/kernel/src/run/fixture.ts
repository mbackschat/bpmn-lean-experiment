/**
 * Kernel fixtures of the population functions, transcribed from `Kernel/Run/Fixture.lean`: the population functions a
 * host shares with the population runner (ARCHITECTURE-SPEC "Population ingress"), each answered over a kernel
 * fixture's admitted programs and input, so the unit cases of these functions are held to the Lean kernel
 * (`kernelRun --fixture`, `kernelRun --batch`). `run.ts` dispatches to them and passes the registry's hooks and the
 * instance state a fixture's stimuli commit, since only it may import the registries. Each reads its input in the
 * runner's wire forms: occurrences, Signal addresses and bindings as stimuli state them, receivers and publications as
 * population scenarios do.
 */
import { assertNever, type Program } from "../il/types.js";
import { bindingsToJson, isObject, type JsonValue } from "../il/codec.js";
import {
  channelToJson, decodeBindings, decodeOptionalIssuer, decodeSignalAddress, issuerToJson, occurrenceFromJson, signalAddressToJson,
} from "../il/codec/stimulus.js";
import { kindTable } from "../il/codec/value.js";
import { markingHooks, type Hooks } from "../hooks.js";
import {
  FailureTag, StartTriggerTag, type Binding, type BroadcastIntent, type Issuer, type OccurrenceRef, type Outcome, type RecordedFailure, type SignalAddress, type State, itemList, nameRef, ownVariables, root,
  writeFacts,
} from "../state.js";
import {
  ActivationRole, childScope, freshIssueOf, type InstanceName, type Issue, issuerLead, ListenerEvent, type ListenerHolder, ListenerHolderTag, listenerKey,
  occurrenceId, type OccurrenceName, pushUnit, roleMember, rootScope, type UnitKey, unitRoot, type UnitRoot, UnitRootTag, type UnitStep, UnitStepTag,
} from "../state.js";
import { FanOutEntryTag, cascadeInstanceId, startedInstanceId, type Deployment, type FanOutEntry } from "../population/contract.js";
import { sha256 } from "../population/instance-names.js";
import {
  FanOutNextTag, PendingTag, fanOutBegin, fanOutNext, fanOutPass, fanOutRecord, fanOutSnapshot, linearizeReceivers, reachOccurrence,
  signalReceiversOf, type Emission, type FanOutMachine, type FanOutNext, type Pending,
} from "../population/signals.js";
import { messageReceivers, messageStartCandidates, publish } from "../population/messages.js";
import { conditionalStartVerdict } from "../population/conditions.js";
import {
  compactRegistryOf, compactRegistryProject, deploymentSummary, type CompactRegistry, type DeploymentSummary,
} from "../population/deploy.js";
import { timerStartCheck } from "../population/timers.js";
import {
  decoded, fanOutEntryJson, failureFields, harnessRecorded, natural, publicationFromJson, receiverFromJson, receiverJson, resolutionJson,
} from "./population.js";
import { arrayField, field, nullable, referenceJson, requiredString } from "./wire.js";

const where = "fixture";

/** `key`'s member decoded by `decode`, or `null` when it is JSON null; Lean's `getObjValD` reads an absent key as null. */
export function nullableAt<T>(json: unknown, key: string, decode: (json: unknown) => T): T | null {
  const value = isObject(json) && Object.hasOwn(json, key) ? json[key] : null;
  return value === null ? null : decode(value);
}

const stringValue = (json: unknown): string => {
  if (typeof json !== "string") throw new Error(`${where}: String expected`);
  return json;
};
const address = (json: unknown): SignalAddress => decoded(decodeSignalAddress(json), where);
const occurrenceRef = (json: unknown): OccurrenceRef => decoded(occurrenceFromJson(json), where);
const bindingsOf = (json: unknown, key: string) => decoded(decodeBindings(json, key), where);

export function signalAddressJson(signal: SignalAddress): JsonValue {
  return signalAddressToJson(signal);
}

const fixtureIssuer = (json: unknown): Issuer | null => decoded(decodeOptionalIssuer(json), where);

/** An `issuer` member when there is one: absent for an unauthenticated call, so a fixture without one reads as before. */
function issuerMember(issuer: Issuer | null): Readonly<Record<string, JsonValue>> {
  return issuer === null ? {} : { issuer: issuerToJson(issuer) };
}

/**
 * A Signal emission: `{address, variables, businessKey, origin, emitter, issuer?}`, `businessKey`, `origin` and `emitter`
 * nullable, an absent `issuer` an unauthenticated one.
 */
export function emissionFromJson(json: unknown): Emission {
  return {
    address: address(field(json, "address", where)), variables: bindingsOf(json, "variables"),
    businessKey: nullableAt(json, "businessKey", stringValue), origin: nullableAt(json, "origin", occurrenceRef), emitter: nullableAt(json, "emitter", stringValue),
    issuer: fixtureIssuer(json),
  };
}

export function emissionJson(emission: Emission): JsonValue {
  return {
    address: signalAddressJson(emission.address), variables: bindingsToJson(emission.variables),
    businessKey: emission.businessKey, origin: nullable(emission.origin, referenceJson), emitter: emission.emitter,
    ...issuerMember(emission.issuer),
  };
}

/**
 * A Signal an instance threw: `{address, variables, businessKey, origin, issuer?}`, `businessKey` nullable, an absent
 * `issuer` an unauthenticated one.
 */
export function intentFromJson(json: unknown): BroadcastIntent {
  return {
    address: address(field(json, "address", where)), variables: bindingsOf(json, "variables"),
    businessKey: nullableAt(json, "businessKey", stringValue), origin: occurrenceRef(field(json, "origin", where)),
    issuer: fixtureIssuer(json),
  };
}

export function intentJson(intent: BroadcastIntent): JsonValue {
  return {
    address: signalAddressJson(intent.address), variables: bindingsToJson(intent.variables), businessKey: intent.businessKey,
    origin: referenceJson(nameRef(intent.origin)), ...issuerMember(intent.issuer),
  };
}

/** Work a fan-out still has: `{receiver, emission}` (`emission` nullable for a root receiver) or `{intent, emitter}`. */
export function pendingFromJson(json: unknown): Pending {
  const intent = nullableAt(json, "intent", intentFromJson);
  return intent === null
    ? { tag: PendingTag.Receiver, emission: nullableAt(json, "emission", emissionFromJson), receiver: receiverFromJson(field(json, "receiver", where), where) }
    : { tag: PendingTag.Intent, emitter: requiredString(json, "emitter", where), intent };
}

const failures = kindTable<FailureTag, (code: string) => RecordedFailure>({
  [FailureTag.Rejected]: (code) => ({ tag: FailureTag.Rejected, code }),
  [FailureTag.RolledBack]: (code) => ({ tag: FailureTag.RolledBack, code }),
  [FailureTag.SemanticFailure]: (code) => ({ tag: FailureTag.SemanticFailure, code }),
  [FailureTag.Unsupported]: (code) => ({ tag: FailureTag.Unsupported, code }),
});

/** A failure by the outcome name and code `failureFields` writes, which carry no cause. */
export function failureFromJson(json: unknown): RecordedFailure {
  const code = requiredString(json, "code", where);
  const outcome = requiredString(json, "outcome", where);
  const failure = failures(outcome);
  if (failure === undefined) throw new Error(`unknown failure outcome ${outcome}`);
  return failure(code);
}

const fanOutEntries = kindTable<FanOutEntryTag, (json: unknown) => FanOutEntry>({
  [FanOutEntryTag.Delivered]: (json) => ({ tag: FanOutEntryTag.Delivered, target: occurrenceRef(field(json, "target", where)) }),
  [FanOutEntryTag.Skipped]: (json) => ({ tag: FanOutEntryTag.Skipped, target: occurrenceRef(field(json, "target", where)) }),
  [FanOutEntryTag.Started]: (json) => ({
    tag: FanOutEntryTag.Started, instanceId: requiredString(json, "instanceId", where), deploymentId: natural(json, "deploymentId", where),
    version: natural(json, "version", where), startEvent: requiredString(json, "startEvent", where),
  }),
  [FanOutEntryTag.Failed]: (json) => ({ tag: FanOutEntryTag.Failed, target: receiverFromJson(field(json, "target", where), where), failure: failureFromJson(json) }),
});

/** A fan-out entry in the form `fanOutEntryJson` writes. */
export function fanOutEntryFromJson(json: unknown): FanOutEntry {
  const kind = requiredString(json, "kind", where);
  const entry = fanOutEntries(kind);
  if (entry === undefined) throw new Error(`unknown fan-out entry kind ${kind}`);
  return entry(json);
}

export function fanOutNextJson(next: FanOutNext): JsonValue {
  switch (next.tag) {
    case FanOutNextTag.Reach:
      return { kind: "reach", receiver: receiverJson(next.receiver), emission: nullable(next.emission, emissionJson) };
    case FanOutNextTag.Snapshot:
      return { kind: "snapshot", intent: intentJson(next.intent), emission: emissionJson(next.emission) };
    case FanOutNextTag.Done:
      return { kind: "done", entries: next.entries.map(fanOutEntryJson) };
  }
  return assertNever(next);
}

const receiversAt = (json: unknown, key: string) => arrayField(json, key, where).map((entry) => receiverFromJson(entry, where));

const fanOutOps: Readonly<Record<string, (machine: FanOutMachine, op: unknown) => readonly [FanOutMachine, JsonValue]>> = {
  next: (machine) => [machine, fanOutNextJson(fanOutNext(machine))],
  pass: (machine) => [fanOutPass(machine), null],
  record: (machine, op) => [fanOutRecord(machine, fanOutEntryFromJson(field(op, "entry", where)),
    arrayField(op, "intents", where).map(intentFromJson), requiredString(op, "emitter", where)), null],
  snapshot: (machine, op) => {
    const order = nullableAt(op, "order", (json) => {
      if (!Array.isArray(json)) throw new Error(`${where}: expected JSON array`);
      return json.map((entry) => receiverFromJson(entry, where));
    });
    const taken = fanOutSnapshot(machine, receiversAt(op, "receivers"), order);
    return taken.ok ? [taken.value, { ok: true }] : [machine, { error: taken.error }];
  },
};

/** One step of a fan-out script over `machine`: the machine after it and the step's answer. */
export function fanOutOp(machine: FanOutMachine, op: unknown): readonly [FanOutMachine, JsonValue] {
  const kind = requiredString(op, "op", where);
  const step = Object.hasOwn(fanOutOps, kind) ? fanOutOps[kind] : undefined;
  if (step === undefined) throw new Error(`fixture-fan-out-op-unknown: ${kind}`);
  return step(machine, op);
}

/** The answers of a fan-out script: a machine begun as `input` states, then each of its `ops` in turn. */
export function fanOutScript(input: unknown): JsonValue {
  const root = arrayField(input, "root", where).map(pendingFromJson);
  let machine = fanOutBegin(requiredString(input, "commandId", where), root, natural(input, "budget", where));
  return arrayField(input, "ops", where).map((op) => {
    const [next, answer] = fanOutOp(machine, op);
    machine = next;
    return answer;
  });
}

/** `linearizeReceivers` over `{waiting: [{processInstanceId, occurrences}], starts: [{deploymentId, receivers}]}`. */
export function linearizedAnswer(input: unknown): JsonValue {
  const waiting = arrayField(input, "waiting", where).map((entry) =>
    [requiredString(entry, "processInstanceId", where), arrayField(entry, "occurrences", where).map(occurrenceRef)] as const);
  const starts = arrayField(input, "starts", where).map((entry) =>
    [natural(entry, "deploymentId", where), receiversAt(entry, "receivers")] as const);
  return linearizeReceivers(waiting, starts).map(receiverJson);
}

/** `signalReceiversOf` an instance's state for `{address, emitter}`, `emitter` nullable. */
export function signalReceiversAnswer(program: Program, state: State, input: unknown): JsonValue {
  return signalReceiversOf(program, state, address(field(input, "address", where)), nullableAt(input, "emitter", stringValue)).map(referenceJson);
}

/**
 * Each of `targets` reached in turn with the broadcast `{address, variables, atMs, issuer?}`, a committed reach advancing the
 * state: `{skipped: true}`, `{outcome: "committed"}` or the failure's `{outcome, code}`.
 */
export function reachAnswers(hooks: Hooks, program: Program, state: State, input: unknown): JsonValue {
  const signal = address(field(input, "address", where));
  const variables = bindingsOf(input, "variables");
  const atMs = natural(input, "atMs", where);
  const issuer = fixtureIssuer(input);
  let current = state;
  return arrayField(input, "targets", where).map((json): JsonValue => {
    const reached = reachOccurrence(hooks, program, current, signal, variables, issuer, occurrenceRef(json), atMs);
    if (reached.skipped) return { skipped: true };
    if (!reached.outcome.ok) return failureFields(harnessRecorded(reached.outcome.failure));
    current = reached.outcome.value;
    return { outcome: "committed" };
  });
}

/**
 * `hooks` with a writer that holds the bindings `transients` for the transaction alone (`Writer.transients`), which no input
 * reaches yet (R-41).
 */
export function transientHooks(hooks: Hooks, input: unknown): Hooks {
  const textOf = (binding: Binding): string => JSON.stringify(bindingsToJson([binding]));
  const marked = new Set(bindingsOf(input, "transients").map(textOf));
  return markingHooks(hooks, (writes, writer) =>
    ({ ...writer, transients: writes.filter((binding) => marked.has(textOf(binding))).map(([name]) => name) }));
}

/**
 * What a step left, one under `transientHooks` too: the instance root's variables, the names the journal's writes set and the open
 * elements, or the failure's `{outcome, code}`.
 */
export function transientWritesAnswer(outcome: Outcome): JsonValue {
  if (!outcome.ok) return failureFields(harnessRecorded(outcome.failure));
  const next = outcome.value;
  return {
    variables: bindingsToJson(ownVariables(next, root)),
    writes: next.journal.flatMap((transition) => writeFacts(transition).map((fact) => fact.name)),
    open: itemList(next.openItems).map((item) => item.element),
  };
}

/**
 * `messageReceivers` of an instance's state for a `publication`: each reached occurrence with its channel, or the
 * refusal's `{outcome, code}`.
 */
export function messageReceiversAnswer(hooks: Hooks, program: Program, state: State, input: unknown): JsonValue {
  const receivers = messageReceivers(hooks, program, state, publicationFromJson(field(input, "publication", where), where));
  return receivers.ok
    ? receivers.value.map(([ref, channel]) => ({ occurrence: referenceJson(ref), channel: channelToJson(channel) }))
    : failureFields(harnessRecorded(receivers.failure));
}

/** `publish` of a `publication` at time 0 over instances in `states`, all of the one deployment of `program`: its resolution. */
export function publishAnswer(hooks: Hooks, program: Program, states: readonly State[], input: unknown): JsonValue {
  const { key } = deploymentSummary(program);
  const deployment: Deployment = {
    deploymentId: 1, definitionRef: key, key, versions: [[key, 1]], deployedAtMs: 0, program,
    ref: { sourceId: key, sourceSha256: key, overlay: null, profile: key },
  };
  const published = publish(hooks, [deployment], states.map((state) => ({ deployment, state })), 0,
    publicationFromJson(field(input, "publication", where), where));
  if (!published.ok) throw new Error(`${where}: ${published.error}`);
  return resolutionJson(published.value[1]);
}

/** `messageStartCandidates` of a program for the address of a `publication`: each start with its channel. */
export function startCandidatesAnswer(program: Program, input: unknown): JsonValue {
  return messageStartCandidates(program, publicationFromJson(field(input, "publication", where), where).message)
    .map(([startEvent, channel]) => ({ startEvent, channel: channelToJson(channel) }));
}

/**
 * `conditionalStartVerdict` over a Conditional start input `{instanceId, startEvent, variables, businessKey, atMs}`:
 * `{holds}` or the failure's `{outcome, code}`.
 */
export function conditionalVerdictAnswer(hooks: Hooks, program: Program, input: unknown): JsonValue {
  const verdict = conditionalStartVerdict(hooks, program, {
    instanceId: requiredString(input, "instanceId", where), startEvent: requiredString(input, "startEvent", where),
    variables: bindingsOf(input, "variables"), trigger: { tag: StartTriggerTag.Condition },
    businessKey: nullableAt(input, "businessKey", stringValue), atMs: natural(input, "atMs", where), conditionChoices: [], issuer: null,
    answers: [],
  });
  return verdict.ok ? { holds: verdict.value } : failureFields(harnessRecorded(verdict.failure));
}

/**
 * The part of `registry` a host that keeps its keys apart reads for `keys` and the Message start `names`
 * (`compactRegistryProject`), its lists reversed, since such a host assembles it in no particular order.
 */
export function projectedPart(registry: CompactRegistry, keys: readonly string[], names: readonly string[]): CompactRegistry {
  const part = compactRegistryProject(registry, keys, names);
  return { ...part, counts: [...part.counts].reverse(), current: [...part.current].reverse() };
}

/** `json` as a Bool, for an optional fixture flag. */
export function boolFlag(json: unknown): boolean {
  if (typeof json !== "boolean") throw new Error(`${where}: Bool expected`);
  return json;
}

/**
 * `timerStartCheck` over the compact registry of each program's summary registered as `registry` states it (`{deploymentId, versions,
 * deployedAtMs}`, in program order), for each of `checks` (`{deploymentId, startEvent, dueMs, atMs, consumed}`); when
 * `projected`, over only the part a host keeping its keys apart reads for the named deployment's key (`projectedPart`).
 */
export function timerChecks(programs: readonly Program[], input: unknown): JsonValue {
  const projected = nullableAt(input, "projected", boolFlag) ?? false;
  const entries = arrayField(input, "registry", where);
  if (entries.length !== programs.length) throw new Error("fixture-deployment-count");
  const registry = programs.map((program, index): DeploymentSummary => {
    const entry = entries[index];
    const versions = arrayField(entry, "versions", where).map((pair) => {
      if (!Array.isArray(pair) || pair.length !== 2 || typeof pair[0] !== "string") throw new Error(`${where}: versions: pair expected`);
      return [pair[0], natural({ version: pair[1] }, "version", where)] as const;
    });
    return { ...deploymentSummary(program), deploymentId: natural(entry, "deploymentId", where), versions, deployedAtMs: natural(entry, "deployedAtMs", where) };
  });
  return arrayField(input, "checks", where).map((check) => {
    const consumed = field(check, "consumed", where);
    if (typeof consumed !== "boolean") throw new Error(`${where}: consumed: Bool expected`);
    const deploymentId = natural(check, "deploymentId", where);
    const named = registry.find((summary) => summary.deploymentId === deploymentId) ?? null;
    const full = compactRegistryOf(registry);
    return timerStartCheck(projected ? projectedPart(full, named === null ? [] : [named.key], []) : full, named,
      requiredString(check, "startEvent", where),
      natural(check, "dueMs", where), natural(check, "atMs", where), consumed);
  });
}

/**
 * The identity of an instance a population start creates, `startedInstanceId`, or `cascadeInstanceId` when `emitter`,
 * the throw's occurrence, is not null.
 */
export function instanceIdAnswer(input: unknown): JsonValue {
  const commandId = requiredString(input, "commandId", where);
  const deploymentId = natural(input, "deploymentId", where);
  const startEvent = requiredString(input, "startEvent", where);
  const emitter = nullableAt(input, "emitter", occurrenceRef);
  return emitter === null ? startedInstanceId(commandId, deploymentId, startEvent) : cascadeInstanceId(commandId, deploymentId, startEvent, emitter);
}

/** The digest a long started instance's name carries, of the text `text` (`sha256`). */
export function nameDigestAnswer(input: unknown): JsonValue {
  return sha256(requiredString(input, "text", where));
}

/**
 * The keys of fixed listener holders that cover every form a key writes (Lean's `listenerKeysAnswer`, which builds the
 * same holders in the same order), each fresh issue's unit given by a table of the units built here.
 */
export function listenerKeysAnswer(): JsonValue {
  const scope = childScope(rootScope, "Sub", 1);
  const committed = occurrenceId(scope, "T", 3);
  const roots: UnitRoot[] = [
    { tag: UnitRootTag.Seed }, { tag: UnitRootTag.Input }, { tag: UnitRootTag.Idle, scope },
    { tag: UnitRootTag.Offer, occurrence: committed, round: 2 }, { tag: UnitRootTag.Finish, scope, element: "MI", ordinal: 4 },
    { tag: UnitRootTag.Ready, scope, trigger: null, ordinal: 5 }, { tag: UnitRootTag.Ready, scope: rootScope, trigger: committed, ordinal: 6 },
  ];
  const input = unitRoot({ tag: UnitRootTag.Input });
  const steps: UnitStep[] = [
    { tag: UnitStepTag.Signal, index: 1 }, { tag: UnitStepTag.Token, index: 2 }, { tag: UnitStepTag.Idle, index: 3 },
    { tag: UnitStepTag.Offer, index: 4, round: 5 }, { tag: UnitStepTag.Finish, index: 6, ordinal: 7 }, { tag: UnitStepTag.Ready, index: 8, ordinal: 9 },
  ];
  const deep = pushUnit(pushUnit(input, { tag: UnitStepTag.Signal, index: 0 }), { tag: UnitStepTag.Token, index: 2 });
  const units = [...roots.map(unitRoot), ...steps.map((unitStep) => pushUnit(input, unitStep)), deep];
  const issuers = new Map<string, UnitKey>();
  const fresh = (unit: UnitKey, index: number): Issue => {
    const lead = issuerLead(unit, issuers.size);
    issuers.set(lead.issuer, unit);
    return freshIssueOf(lead, index);
  };
  const name = (process: InstanceName, element: string, activation: Issue, role: ActivationRole): OccurrenceName =>
    ({ processInstanceId: process, element, activation, ...roleMember(role) });
  const occurrence = (named: OccurrenceName): ListenerHolder => ({ tag: ListenerHolderTag.Occurrence, name: named });
  const called: InstanceName = { caller: "I", call: "Call", activation: fresh(deep, 1) };
  const plain = occurrence(name("I", "T", 3, ActivationRole.Element));
  const holders: ListenerHolder[] = [
    plain, occurrence(name("I", "T", 3, ActivationRole.MultiInstanceBody)), occurrence(name("I", "T", 3, ActivationRole.Job)),
    occurrence(name("I", "T;1", 3, ActivationRole.Element)), occurrence(name("I", "T", 13, ActivationRole.Element)),
    occurrence(name("I1:T", "", 3, ActivationRole.Element)), occurrence(name("é", "𝔘", 3, ActivationRole.Element)),
    occurrence(name(called, "T", fresh(deep, 2), ActivationRole.Element)), { tag: ListenerHolderTag.Process, name: "I" },
    { tag: ListenerHolderTag.Process, name: called },
    { tag: ListenerHolderTag.Taken, source: name("I", "T", 3, ActivationRole.Element), flow: "F" },
    { tag: ListenerHolderTag.Taken, source: name("I", "T", 3, ActivationRole.Element), flow: "F;1" },
    ...units.map((unit) => occurrence(name("I", "T", fresh(unit, 0), ActivationRole.Element))),
  ];
  const unitOf = (issue: { readonly issuer: string }): UnitKey => {
    const unit = issuers.get(issue.issuer);
    if (unit === undefined) throw new Error("fixture: a fresh issue no unit issued");
    return unit;
  };
  return [
    listenerKey(unitOf, plain, ListenerEvent.End, 0), listenerKey(unitOf, plain, ListenerEvent.CancelledEnd, 0),
    listenerKey(unitOf, plain, ListenerEvent.Take, 0), listenerKey(unitOf, plain, ListenerEvent.Start, 12),
    ...holders.map((holder) => listenerKey(unitOf, holder, ListenerEvent.Start, 0)),
  ];
}
