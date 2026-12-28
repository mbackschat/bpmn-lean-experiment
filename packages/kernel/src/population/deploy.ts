/**
 * Population: deployments, transcribed from `Kernel/Population/Deploy.lean`: deploy ordinals, versions per process key
 * and the copies of other deployments' processes a deployment may carry
 * ([specification](../../../../docs/kernel/semantics/POPULATION-SEMANTICS-SPEC.md#deployments)).
 */
import {
  MessageNames,
  elementHeader,
  elementStart,
  programChildren,
  programProcessOf,
  programPublicId,
  triggerMessage,
  triggerTimer,
  valueSourceLiteral,
  type CalledProcess,
  type Header,
  type MessageCorrelation,
  type MessageTrigger,
  type Program,
} from "../il/types.js";
import { resolve, type Resolved } from "../il/timer.js";

// `Kernel/Population/Deploy.lean` imports `Kernel.IL.Timer` publicly, so `Timers` reads it through Deploy.
export { dueInstants, occurs, type Resolved } from "../il/timer.js";
import {
  DeploymentOutcomeTag,
  type Deployment,
  type DeploymentRef,
  type DeploymentResult,
  type Refusable,
} from "./contract.js";

// `Kernel/Population/Deploy.lean` imports `Contract` publicly, so its importers read the contract through it.
export {
  cascadeInstanceId,
  commandIdOf,
  CommandTag,
  DefinitionSelectorTag,
  DeploymentOutcomeTag,
  FanOutEntryTag,
  MessageAddressTag,
  PublicationCardinality,
  PublishMode,
  ReceiverTag,
  ResolutionTag,
  startedInstanceId,
  StimulusTag,
  WithdrawalOutcomeTag,
  type Broadcast,
  type Command,
  type ConditionEvaluation,
  type DefinitionSelector,
  type Deployment,
  type DeploymentRef,
  type DeploymentResult,
  type FanOutEntry,
  type Instance,
  type LedgerEntry,
  type MessageAddress,
  type Publication,
  type Receiver,
  type Refusable,
  type Resolution,
  type Result,
  type StepResult,
  type Stimulus,
  type TimerOccurrence,
  type TimerStart,
  type WithdrawalOutcome,
  type WithdrawalResult,
} from "./contract.js";

/**
 * Whether a carried process is the deploying document's own: unstamped, or stamped with `deploymentId` itself; any other
 * stamp is a copy `bpmn-source`'s assembly made from that deployment.
 */
function ownProcess(deploymentId: number, process: CalledProcess): boolean {
  return process.definition.deployment === null || process.definition.deployment === deploymentId;
}

/** The process keys a deployment contains: its root and its own document's processes. */
function ownKeys(deploymentId: number, program: Program): readonly string[] {
  return [program.identity.processId,
    ...program.processes.filter((process) => ownProcess(deploymentId, process)).map((process) => process.definition.key)];
}

/** The version a registered deployment gave `key`. */
export function versionOf(deployment: Deployment, key: string): number | null {
  return deployment.versions.find(([known]) => known === key)?.[1] ?? null;
}

/** The namespace a registered deployment declares `key` in: its root's, or its own process's; `undefined` for none. */
function namespaceOf(deployment: Deployment, key: string): string | null | undefined {
  if (deployment.key === key) return deployment.program.identity.namespace;
  return deployment.program.processes.find((process) => ownProcess(deployment.deploymentId, process) && process.definition.key === key)
    ?.definition.namespace;
}

/**
 * The current deployment of `key`: the last registered deployment whose root it is; redeploying a key supersedes its
 * earlier versions' start subscriptions (`BpmnDeployer.java:232-292`).
 */
export function current(registry: readonly Deployment[], key: string): Deployment | null {
  return registry.filter((deployment) => deployment.key === key).at(-1) ?? null;
}

/** The current deployment of every key, in deploy order. */
export function currentDeployments(registry: readonly Deployment[]): readonly Deployment[] {
  return registry.filter((deployment) => current(registry, deployment.key)?.deploymentId === deployment.deploymentId);
}

/**
 * The program without the carried processes `drop` refuses: each process, every element whose top-level ancestor it
 * lists, and every flow touching one of them.
 */
function withoutCarried(program: Program, drop: (process: CalledProcess) => boolean): Program {
  const removed = program.elements.map(elementHeader).filter((header) => {
    const process = programProcessOf(program, header);
    return process !== null && drop(process);
  }).map((header) => header.id);
  return {
    ...program,
    processes: program.processes.filter((process) => !drop(process)),
    elements: program.elements.filter((element) => !removed.includes(elementHeader(element).id)),
    flows: program.flows.filter((flow) => !removed.includes(flow.source) && !removed.includes(flow.target)),
  };
}

/**
 * Stamp a carried process with its version, or refuse its stamp. The deploying document's own process takes this
 * deployment and `versions`; a copy must name a registered deployment that contains its key in its namespace from its
 * source (`population.callee.stamp` otherwise), whose version it takes.
 */
function stampCarried(
  registry: readonly Deployment[],
  deploymentId: number,
  versions: readonly (readonly [string, number])[],
  process: CalledProcess,
): Refusable<CalledProcess> {
  const definition = process.definition;
  if (ownProcess(deploymentId, process)) {
    const version = versions.find(([key]) => key === definition.key)?.[1] ?? null;
    return { ok: true, value: { ...process, definition: { ...definition, deployment: deploymentId, version } } };
  }
  const source = registry.find((deployment) => definition.deployment === deployment.deploymentId);
  const version = source === undefined ? null : versionOf(source, definition.key);
  if (source === undefined || version === null || namespaceOf(source, definition.key) !== definition.namespace ||
    (definition.sourceSha256 !== null && definition.sourceSha256 !== source.program.identity.sourceSha256)) {
    return { ok: false, error: "population.callee.stamp" };
  }
  return { ok: true, value: { ...process, definition: { ...definition, version } } };
}

/** A program's root Message starts with their triggers, in document order. */
export function messageStarts(program: Program): readonly (readonly [Header, MessageTrigger])[] {
  return programChildren(program, null).flatMap((element) => {
    const started = elementStart(element);
    const trigger = started?.[1].subscription?.trigger;
    const sent = trigger === undefined ? null : triggerMessage(trigger);
    return started === null || sent === null ? [] : [[started[0], sent] as const];
  });
}

/** The literal names of a program's root Message starts. */
function messageStartNames(program: Program): readonly string[] {
  return messageStarts(program).flatMap(([, trigger]) => {
    const literal = trigger.name === null ? null : valueSourceLiteral(trigger.name);
    return literal === null ? [] : [literal];
  });
}

/** A program's root Timer starts whose schedule resolves to what a host arms, in document order. */
export function timerStarts(program: Program): readonly (readonly [Header, Resolved])[] {
  return programChildren(program, null).flatMap((element) => {
    const started = elementStart(element);
    const trigger = started?.[1].subscription?.trigger;
    const timer = trigger === undefined ? null : triggerTimer(trigger);
    const resolved = timer === null ? null : resolve(timer.schedule);
    return started === null || resolved === null || !resolved.ok ? [] : [[started[0], resolved.value] as const];
  });
}

/**
 * What registering a deployment and firing its Timer starts read of it, as plain data a host keeps without the program:
 * its deploy ordinal, root key and own keys with their versions, its deploy time, whether Message names address its
 * starts (CIB-LIM-0022), its Message correlation reading, which a publication's criteria must pass (`criteriaRefusal`),
 * its root Message start names and its root Timer starts by public identifier.
 */
export interface DeploymentSummary {
  readonly deploymentId: number;
  readonly key: string;
  readonly keys: readonly string[];
  readonly versions: readonly (readonly [string, number])[];
  readonly deployedAtMs: number;
  readonly namesAddress: boolean;
  readonly messageCorrelation: MessageCorrelation;
  readonly messageStartNames: readonly string[];
  readonly timerStarts: readonly (readonly [string, Resolved])[];
}

/**
 * The summary of `program`, not yet registered: its ordinal is the deployment its identity names, 0 for none, and it has
 * no versions and the deploy time 0 until it is registered.
 */
export function deploymentSummary(program: Program): DeploymentSummary {
  const deploymentId = program.identity.deployment ?? 0;
  return {
    deploymentId, key: program.identity.processId, keys: ownKeys(deploymentId, program), versions: [], deployedAtMs: 0,
    namesAddress: program.options.messageNames === MessageNames.Addresses, messageCorrelation: program.options.messageCorrelation,
    messageStartNames: messageStartNames(program),
    timerStarts: timerStarts(program).map(([header, resolved]) => [programPublicId(program, header.id), resolved] as const),
  };
}

/** A registered deployment's summary. */
export function deploymentSummaryOf(deployment: Deployment): DeploymentSummary {
  return {
    ...deploymentSummary(deployment.program),
    deploymentId: deployment.deploymentId, versions: deployment.versions, deployedAtMs: deployment.deployedAtMs,
  };
}

/**
 * What the compact registry keeps of a current deployment: its ordinal, its root key and its root Message start names,
 * which registering another deployment and checking a Timer start read; the rest of its summary stays with the host's
 * copy of the deployment.
 */
export interface CurrentEntry {
  readonly deploymentId: number;
  readonly key: string;
  readonly messageStartNames: readonly string[];
}

/** A summary's current entry. */
export function currentEntry(summary: DeploymentSummary): CurrentEntry {
  return { deploymentId: summary.deploymentId, key: summary.key, messageStartNames: summary.messageStartNames };
}

/**
 * The compact registry (HD2): what a host keeps of its registered deployments in place of their summaries, which grow
 * with every redeploy and with every key. Registering a deployment reads each key's count and the current deployments' Message start
 * names, a Timer start reads its key's current deployment, and a publication's criteria read every reading registered;
 * `Kernel.Laws.Population.Deploy` proves each equal to its reading of the summaries in registration order.
 */
export interface CompactRegistry {
  /** Each key with the number of registered deployments containing it, in the order the keys were first registered. */
  readonly counts: readonly (readonly [string, number])[];
  /** The current deployment of each root key, its last registered one, in registration order. */
  readonly current: readonly CurrentEntry[];
  /** The Message correlation reading of every registered deployment, each once, in the order first registered. */
  readonly readings: readonly MessageCorrelation[];
}

export const emptyCompactRegistry: CompactRegistry = { counts: [], current: [], readings: [] };

/** The number of registered deployments containing `key`. */
export function compactRegistryCount(registry: CompactRegistry, key: string): number {
  return registry.counts.find(([held]) => held === key)?.[1] ?? 0;
}

/**
 * The current deployment of `key`: its last registered deployment; redeploying a key supersedes its earlier versions'
 * start subscriptions (`BpmnDeployer.java:232-292`).
 */
export function compactRegistryCurrent(registry: CompactRegistry, key: string): CurrentEntry | null {
  return registry.current.find((summary) => summary.key === key) ?? null;
}

/**
 * `counts` with one more deployment containing each of `keys`: a held key counts once more, however often `keys` lists
 * it, and a new key starts at one.
 */
function bump(counts: readonly (readonly [string, number])[], keys: readonly string[]): readonly (readonly [string, number])[] {
  return [
    ...counts.map(([held, count]) => [held, keys.includes(held) ? count + 1 : count] as const),
    ...[...new Set(keys)].filter((key) => !counts.some(([held]) => held === key)).map((key) => [key, 1] as const),
  ];
}

/** The registry once `summary` is registered after every deployment it holds. */
export function compactRegistryWith(registry: CompactRegistry, summary: DeploymentSummary): CompactRegistry {
  return {
    counts: bump(registry.counts, summary.versions.map(([key]) => key)),
    current: [...registry.current.filter((held) => held.key !== summary.key), currentEntry(summary)],
    readings: registry.readings.includes(summary.messageCorrelation) ? registry.readings : [...registry.readings, summary.messageCorrelation],
  };
}

/** The registry of `summaries`, registered in order. */
export function compactRegistryOf(summaries: readonly DeploymentSummary[]): CompactRegistry {
  return summaries.reduce(compactRegistryWith, emptyCompactRegistry);
}

/**
 * The part of `registry` a host reads to register a deployment of `keys` subscribing the Message start `names`, or to
 * check a Timer start of a key in `keys`: the counts of `keys`, the current entries of `keys` and of every key whose
 * current entry subscribes one of `names`, and every reading. A host that keeps its keys apart reads only this part;
 * every registry reading the ingress makes answers alike over it (`Kernel.Laws.Population.Deploy.registerSummary_agrees`,
 * `Kernel.Laws.Population.timerStartCheck_agrees`).
 */
export function compactRegistryProject(registry: CompactRegistry, keys: readonly string[], names: readonly string[]): CompactRegistry {
  return {
    counts: registry.counts.filter(([key]) => keys.includes(key)),
    current: registry.current.filter((entry) => keys.includes(entry.key) || entry.messageStartNames.some((name) => names.includes(name))),
    readings: registry.readings,
  };
}

/** The version each key of `candidate` takes: 1 + the number of registered deployments containing that key. */
function summaryVersions(registry: CompactRegistry, candidate: DeploymentSummary): readonly (readonly [string, number])[] {
  return candidate.keys.map((key) => [key, 1 + compactRegistryCount(registry, key)] as const);
}

/**
 * Under `MessageNames.addresses` a root Message start name is unique across the current deployments of other keys: CIB
 * refuses deploying one another key's current deployment already subscribes (`BpmnDeployer.java:328-363`,
 * CIB-LIM-0028).
 */
function summaryClash(registry: CompactRegistry, candidate: DeploymentSummary): string | null {
  const taken = registry.current.filter((summary) => summary.key !== candidate.key).flatMap((summary) => summary.messageStartNames);
  return candidate.namesAddress && candidate.messageStartNames.some((name) => taken.includes(name)) ? "deployment.messageStartName" : null;
}

/**
 * Register `candidate` as `deploymentId` in `registry`: its versions, or the refusal of a Message start name another
 * key's current deployment subscribes.
 */
export function registerSummary(
  registry: CompactRegistry,
  deploymentId: number,
  candidate: DeploymentSummary,
): Refusable<{ readonly deploymentId: number; readonly versions: readonly (readonly [string, number])[] }> {
  const code = summaryClash(registry, candidate);
  return code === null ? { ok: true, value: { deploymentId, versions: summaryVersions(registry, candidate) } } : { ok: false, error: code };
}

/**
 * Deploy `program` as `deploymentId` at `atMs` (docs/kernel/semantics/POPULATION-SEMANTICS-SPEC.md#deployments,
 * PC-SCOPE-03). Each key it contains takes 1 + the number of registered deployments containing that key, so a refused
 * deployment numbers nothing, as CIB registers none. A copy of another deployment's process stays only if that
 * deployment is registered and no later than this one: a copy of a later or a refused deployment is removed, so no Call
 * binds a callee deployed after its caller or never deployed. The rest are stamped (`stampCarried`), and so is every DMN
 * file, which is always this deployment's own (CIB-LIM-0036), so that a decision bound by deployment is found; then
 * admission runs, then the Message start names are checked.
 */
export function deploy(
  admission: (program: Program) => string | null,
  registry: readonly Deployment[],
  refused: readonly number[],
  deploymentId: number,
  definitionRef: string,
  ref: DeploymentRef,
  program: Program,
  atMs: number,
): readonly [DeploymentResult, Deployment | null] {
  const refusal = (code: string): readonly [DeploymentResult, Deployment | null] =>
    [{ deploymentId, definitionRef, versions: [], outcome: { tag: DeploymentOutcomeTag.Refused, code } }, null];
  const summaries = compactRegistryOf(registry.map(deploymentSummaryOf));
  const candidate = deploymentSummary({ ...program, identity: { ...program.identity, deployment: deploymentId } });
  const versions = summaryVersions(summaries, candidate);
  const unreachable = (process: CalledProcess): boolean => {
    const source = process.definition.deployment;
    return source !== null && (source > deploymentId || refused.includes(source));
  };
  const carried = withoutCarried(program, unreachable);
  const processes: CalledProcess[] = [];
  for (const process of carried.processes) {
    const stamped = stampCarried(registry, deploymentId, versions, process);
    if (!stamped.ok) return refusal(stamped.error);
    processes.push(stamped.value);
  }
  const decisionResources = carried.decisionResources.map((entry) => ({ ...entry, deployment: deploymentId }));
  const stamped: Program = { ...carried, processes, decisionResources, identity: { ...carried.identity, deployment: deploymentId } };
  const code = admission(stamped) ?? summaryClash(summaries, candidate);
  if (code !== null) return refusal(code);
  const deployment: Deployment = {
    deploymentId, definitionRef, ref, key: program.identity.processId, versions, deployedAtMs: atMs, program: stamped,
  };
  return [{ deploymentId, definitionRef, versions, outcome: { tag: DeploymentOutcomeTag.Deployed } }, deployment];
}
