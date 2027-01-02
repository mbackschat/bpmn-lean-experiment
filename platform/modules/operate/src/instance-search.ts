import {
  EnginePopulationLook, UnrecordedVersionState, maximumUnrecordedVersions, publicationDefinition, requirePublicationDefinitionIdentity, samePublicationDefinition,
} from "@bpmn-lean/platform-contracts";
import type { DeployedDefinitionVersion, DiagnosedFailure, PublicInstanceSearch, PublicProcessInstanceIdentity, PublicationDefinitionIdentity } from "@bpmn-lean/platform-contracts";

import type { EnginePopulationService } from "./engine-population.js";
import { compareCanonicalStrings } from "./incident-values.js";

/** How often a round begins, and how far it looks back behind the one before, since Temporal's list may lack what began just now. */
export const instanceSearchEveryMs = 600_000;

/** How often what the engine began by itself is looked for, and how far back: a list that lags and clocks that differ stay within it. Nothing else tells of such a start, and who it is for waits so long. */
export const shortInstanceSearchEveryMs = 5_000;
const shortBackMs = 120_000;

/** Once in this time a round looks back further, and so late the engine is asked again for an instance that is told. */
const dailyMs = 86_400_000;

/**
 * How far that round looks back behind where the search stands, for a list that was behind and for clocks that differ. Twice the
 * time between two of them, or what is listed late and began shortly before one of them would be left out by it and by the next.
 */
const dailyBackMs = 2 * dailyMs;

/** After this time without a completed round the search is behind, as after the store was restored or while nobody searches. */
const behindMs = 3 * instanceSearchEveryMs;

/**
 * How far everything is certain behind the last round, and behind the time the first instance not asked for is due: that one began
 * up to ten minutes before a round and is due ten minutes after it.
 */
const certainAfterMs = 2 * instanceSearchEveryMs;

/** How many instances one step asks for, and how many at a time. */
const askedPerStep = 100;
const askedAtOnce = 10;

/** One pass over the instances that began since a time, or over all with `null`; it goes on page by page over several steps. */
export type InstanceSearchRound = Readonly<{
  beganAtEpochMs: number;
  fromEpochMs: number | null;
  /** Where the engine's list goes on, `null` at its first page. */
  page: string | null;
  foreign: number;
}>;

/** How far the search is. The times belong to one engine and mean nothing for another one. All are the store's. */
export type InstanceSearchState = Readonly<{
  firstRunId: string | null;
  /** The beginning of the last round that came through. */
  searchedToEpochMs: number | null;
  dailyAtEpochMs: number | null;
  /** Of the last round that looked back two days or further. */
  foreign: number;
  /** No round came through since the search began, or since the engine was not the known one or gave no answer. */
  away: boolean;
  round: InstanceSearchRound | null;
  /** When the next step is due. */
  restsUntilEpochMs: number;
}>;

/** An instance the platform has no record of. One that a caller started tells its definition, one the engine began by itself its deployment. */
export type UnrecordedInstance = Readonly<{
  processInstanceId: string;
  definition: PublicationDefinitionIdentity | null;
  deploymentId: number | null;
  /** When the engine is to be asked for its start; nobody is told of it before it was. */
  asksAtEpochMs: number;
}>;

/** An instance without a record whose start committed and whose version the platform has, as it is to be recorded. */
export type InstanceToTakeUp = Readonly<{
  instance: PublicProcessInstanceIdentity;
  /** What its chain retained of a direct start, `null` for another. */
  directIntent: Readonly<{ protocol: string; intentSha256: string }> | null;
  ended: boolean;
  /** Whether no caller started it, so that the platform learns of it only so and lost nothing. */
  startedByEngine: boolean;
}>;

/** What the engine tells of a deployment that the platform has no version for. */
export type UnrecordedDeployment = Readonly<{ deploymentId: number; processId: string; sourceSha256: string }>;

/** What one step changes, all of it or nothing. */
export type InstanceSearchChange = Readonly<{
  state: InstanceSearchState;
  /** Whether what is stored of another engine's instances goes. */
  anew?: boolean;
  /** Instances to be added; one that is there stays as it is. */
  found?: readonly UnrecordedInstance[];
  /** When each is to be asked for again; `committed` is `null` for one that was put off without a question, which leaves what is known of it. */
  answered?: readonly Readonly<{ processInstanceId: string; committed: boolean | null; asksAtEpochMs: number }>[];
  /** Instances that are recorded, never began or are gone. */
  settled?: readonly string[];
  /** Versions and deployments that arrived: their instances whose start committed are due at the time given. */
  arrived?: Readonly<{ definitions: readonly PublicationDefinitionIdentity[]; deploymentIds: readonly number[]; asksAtEpochMs: number }>;
  /** What the engine told of deployments the platform has no version for. */
  deployed?: readonly UnrecordedDeployment[];
}>;

export type UnrecordedInstancesReading = Readonly<{
  /** When the first of all those not asked yet is due, `null` where each was asked. */
  firstUnaskedAtEpochMs: number | null;
  /** Those that were to be asked by the time given and were not. */
  unasked: number;
  undecided: number;
  /** Those that were taken up whole, over all time. */
  takenUp: number;
  /** One more than are told, in the order of process and number. */
  versions: readonly Readonly<{ definition: PublicationDefinitionIdentity; instances: number }>[];
  /** The same of those the engine began by itself, by the number of their deployment. */
  deployments: readonly Readonly<{ deploymentId: number; source: Readonly<{ processId: string; sourceSha256: string }> | null; instances: number }>[];
}>;

/** An instance found, as the engine is to be asked for it. */
export type DueInstance = Readonly<{
  processInstanceId: string; committed: boolean; definition: PublicationDefinitionIdentity | null; deploymentId: number | null;
  /** Whether its taking up began, so that a part of it may be recorded. */
  begun: boolean;
}>;

export interface InstanceSearchRepository {
  /** `revision` counts the writes, 0 before the first. The short round rests until its own time, 0 before the first one. */
  read(): Promise<Readonly<{ revision: number; state: InstanceSearchState | null; shortRestsUntilEpochMs: number; nowEpochMs: number }>>;
  /** Writes `change` unless another step wrote since `revision`; says whether it did. */
  write(revision: number, change: InstanceSearchChange): Promise<boolean>;
  /** Lets the short round rest and removes the instances that it recorded, which a round may have found as well. */
  endShortRound(restsUntilEpochMs: number, settled: readonly string[]): Promise<void>;
  /** The instances the engine is to be asked for by `nowEpochMs`, those due longest first. One whose row cannot be read goes to `passOver` and stays found; without it all fail. */
  due(nowEpochMs: number, limit: number, passOver?: (damaged: DiagnosedFailure) => void): Promise<readonly DueInstance[]>;
  /** The versions and deployments of the instances whose start committed and that are due only after `nowEpochMs`. */
  waiting(nowEpochMs: number): Promise<Readonly<{ definitions: readonly PublicationDefinitionIdentity[]; deploymentIds: readonly number[] }>>;
  /** Whether an instance is there that `tell` tells of, other than one whose start is undecided. */
  hasUnrecorded(): Promise<boolean>;
  /** The instances found, without those that Operate holds by now other than from a taking up, which ends only with the start's record. A version or deployment that cannot be read goes to `passOver`; without it all fail. */
  tell(unaskedSinceEpochMs: number, versions: number, passOver?: (damaged: DiagnosedFailure) => void): Promise<UnrecordedInstancesReading>;
}

/** What the search asks of the engine; both are given up at `sendBeforeEpochMs`, a time of this process. */
export interface InstanceSearchEngine {
  instancesSince(sinceEpochMs: number | null, page: string | null, sendBeforeEpochMs: number, running?: boolean): Promise<Readonly<{
    instances: readonly Readonly<{ processInstanceId: string; startedAtEpochMs: number; definition: unknown; deploymentId: number | null }>[];
    foreign: number;
    next: string | null;
  }>>;
  instanceStart(processInstanceId: string, committed: boolean, sendBeforeEpochMs: number): Promise<
    | Readonly<{ status: "committed"; directIntent: InstanceToTakeUp["directIntent"]; ended: boolean }>
    | Readonly<{ status: "notCommitted" | "undecided" | "missing" | "otherInstance" }>
  >;
  /** The version registered under a number, `null` where nobody can tell it any more. */
  deployedVersion(deploymentId: number, sendBeforeEpochMs: number): Promise<Readonly<{ processId: string; sourceSha256: string }> | null>;
}

/** Which stored version an engine, named by its first Run, holds under a deployment's number. */
export interface DeploymentVersions {
  /** As far as the store tells it, which no engine confirmed since. */
  known(engineRunId: string, deploymentId: number): Promise<Readonly<{ processId: string; version: number }> | null>;
  /**
   * The versions that the engine confirms now, each only if `isShown` says after the answer that Temporal still shows it. A number left
   * out belongs to no stored version, unless a `failure` says that not every answer came.
   */
  of(engine: Readonly<{ firstRunId: string; isShown: () => Promise<boolean> }>, deploymentIds: readonly number[], sendBeforeEpochMs: number): Promise<Readonly<{
    versions: ReadonlyMap<number, Readonly<{ processId: string; version: number }>>; failure: InstanceSearchStep["failure"];
  }>>;
  /** A stored version with this file that the engine did not register, one it may still answer for before one it refused. */
  unregistered(processId: string, sourceSha256: string): Promise<Readonly<{ processId: string; version: number; registration: "pending" | "refused" }> | null>;
}

export type RecordedInstances = Readonly<{
  /** Those that the platform has a record of. */
  recorded: ReadonlySet<string>;
  /** Those with a start here whose end is open: it may turn out to have begun the instance, or to have met the one of another start. */
  open: ReadonlySet<string>;
}>;

type InstanceSearchServiceOptions = Readonly<{
  repository: InstanceSearchRepository;
  engine: InstanceSearchEngine;
  population: Pick<EnginePopulationService, "look" | "known">;
  recordedInstances(processInstanceIds: readonly string[]): Promise<RecordedInstances>;
  /** The version of this process and number, `null` where there is none, and what the engine answered to its registration. */
  version(processId: string, version: number): Promise<Readonly<{ definition: DeployedDefinitionVersion; registration: "registered" | "refused" | "pending" }> | null>;
  deployments: DeploymentVersions;
  /** Records the instance as one that the platform found and says whether it is recorded; it may be asked again after a part was done. */
  takeUp(found: InstanceToTakeUp): Promise<boolean>;
  /** Told at every step of each instance found that is not taken up, since its row cannot be read. */
  reportDamaged(failure: DiagnosedFailure): void;
  /** Looks for the released instances (`InstanceReleaseService`), each time a round came to its rest. */
  askSetAside?(sendBeforeEpochMs: number): Promise<InstanceSearchStep["failure"]>;
}>;

/** What came of one step: whether another one is due at once, and what kept the engine from answering or an instance from being recorded. */
export type InstanceSearchStep = Readonly<{ again: boolean; failure: Readonly<{ error: unknown }> | null }>;

/**
 * Finds the instances of the engine that the platform has no record of, as after its database was restored from a backup. How far
 * it searched lies in that same database, so a restored one searches again from its own time on. A round reads the engine's list
 * page by page and stores each instance without a record; then the engine is asked for the start of each, and one that committed is
 * taken up as soon as the platform has its version. Every step asks before and after whether Temporal shows the engine the store
 * belongs to and writes only if it does, so that neither a wrong server nor a silent one moves the time, records an instance or
 * removes one.
 *
 * What the engine begins by itself, by a Signal, a condition, a Message or a Timer, nobody records before. A short round looks for
 * the running ones of the last minutes in between and takes them up at once. It keeps nothing of what it cannot take up, which the
 * other rounds find. A step makes what is due of both kinds, so neither waits for the other, nor for one that fails each time.
 */
export class InstanceSearchService {
  constructor(private readonly options: InstanceSearchServiceOptions) {}

  /** Does one part of the search in about the time until `deadlineEpochMs`, a time of this process. */
  async step(deadlineEpochMs: number): Promise<InstanceSearchStep> {
    const { revision, state, shortRestsUntilEpochMs, nowEpochMs } = await this.options.repository.read();
    const resting = state !== null && rests(state.restsUntilEpochMs, nowEpochMs, instanceSearchEveryMs);
    // Until a first round came through it finds every instance anyway.
    const failure = state === null || state.searchedToEpochMs === null || rests(shortRestsUntilEpochMs, nowEpochMs, shortInstanceSearchEveryMs) ? null
      : await this.#shortRound(state, shortRestsUntilEpochMs, nowEpochMs, resting ? deadlineEpochMs : halfwayTo(deadlineEpochMs));
    if (resting) return { again: false, failure };
    const step = await this.#longStep(revision, state, nowEpochMs, deadlineEpochMs);
    const told = step.again ? null : await this.options.askSetAside?.(halfwayTo(deadlineEpochMs)) ?? null;
    return { ...step, failure: step.failure ?? failure ?? told };
  }

  async #longStep(revision: number, stored: InstanceSearchState | null, nowEpochMs: number, deadlineEpochMs: number): Promise<InstanceSearchStep> {
    const { repository } = this.options;
    const before = await this.#engine();
    if (before.firstRunId === null) return await this.#notSame(revision, stored, nowEpochMs, before.failure);
    const known = stored !== null && stored.firstRunId === before.firstRunId;
    const state = known ? stored : { ...nothingSearched, firstRunId: before.firstRunId };
    const sendBeforeEpochMs = halfwayTo(deadlineEpochMs);
    let change: InstanceSearchChange;
    let committed: readonly InstanceToTakeUp[] = [];
    let unresolved: InstanceSearchStep["failure"] = null;
    try {
      if (roundIsDue(state, nowEpochMs)) change = await this.#readPage(state, nowEpochMs, sendBeforeEpochMs);
      else ({ change, committed, unresolved } = await this.#ask(state, nowEpochMs, sendBeforeEpochMs));
    } catch (error: unknown) {
      // The page of the list may be what the engine refuses, so the round does not go on at it.
      return await this.#interrupted(revision, stored, nowEpochMs, { error }, null);
    }
    const after = await this.#engine();
    if (after.firstRunId !== before.firstRunId) return await this.#notSame(revision, stored, nowEpochMs, after.failure);
    const { change: whole, failure } = await this.#takeUp(change, committed, nowEpochMs, halfwayTo(deadlineEpochMs));
    const written = await repository.write(revision, { ...whole, anew: !known });
    return { again: !written || whole.state.restsUntilEpochMs <= nowEpochMs, failure: failure ?? unresolved };
  }

  /** Takes up what the time allows, and leaves the others due at once and one that could not be recorded due at the next round. */
  async #takeUp(change: InstanceSearchChange, committed: readonly InstanceToTakeUp[], nowEpochMs: number, beginBeforeEpochMs: number,
  ): Promise<Readonly<{ change: InstanceSearchChange; failure: InstanceSearchStep["failure"] }>> {
    const { answered = [], settled = [], state } = change;
    const { recorded, open, left, failure } = await this.#record(committed, beginBeforeEpochMs);
    const due = (asksAtEpochMs: number) => (processInstanceId: string) => ({ processInstanceId, committed: true, asksAtEpochMs });
    return { change: { ...change, answered: [...answered, ...open.map(due(nextRoundAt(state, nowEpochMs))), ...left.map(due(nowEpochMs))], settled: [...settled, ...recorded],
      state: left.length > 0 ? { ...state, restsUntilEpochMs: nowEpochMs } : state }, failure };
  }

  /** Records each instance that is begun in time: `open` are those that could not be recorded, `left` those nobody began to. */
  async #record(committed: readonly InstanceToTakeUp[], beginBeforeEpochMs: number,
  ): Promise<Readonly<{ recorded: readonly string[]; open: readonly string[]; left: readonly string[]; failure: InstanceSearchStep["failure"] }>> {
    const recorded: string[] = [];
    const open: string[] = [];
    const left: string[] = [];
    let failure: InstanceSearchStep["failure"] = null;
    await severalAtOnce(committed, async (found) => {
      const { processInstanceId } = found.instance;
      if (Date.now() >= beginBeforeEpochMs) {
        left.push(processInstanceId);
        return;
      }
      try {
        (await this.options.takeUp(found) ? recorded : open).push(processInstanceId);
      } catch (error: unknown) {
        failure ??= { error };
        open.push(processInstanceId);
      }
    });
    return { recorded, open, left, failure };
  }

  /** Takes up the running instances that the engine began by itself in the last minutes, or since the last such round if that is longer ago. */
  async #shortRound(state: InstanceSearchState, restedUntilEpochMs: number, nowEpochMs: number, deadlineEpochMs: number): Promise<InstanceSearchStep["failure"]> {
    const { repository, engine, recordedInstances } = this.options;
    const sendBeforeEpochMs = halfwayTo(deadlineEpochMs);
    // After a failure the next step can come minutes later.
    const sinceEpochMs = Math.max(0, nowEpochMs - instanceSearchEveryMs, Math.min(nowEpochMs, restedUntilEpochMs) - shortBackMs);
    let failure: InstanceSearchStep["failure"] = null;
    let recorded: readonly string[] = [];
    try {
      const { instances } = await engine.instancesSince(sinceEpochMs, null, sendBeforeEpochMs, true);
      const own = instances.flatMap(({ processInstanceId, definition, deploymentId }) =>
        definition === null && isDeploymentNumber(deploymentId) ? [{ processInstanceId, deploymentId }] : []);
      const held = await recordedInstances(own.map(({ processInstanceId }) => processInstanceId));
      const found = own.filter(({ processInstanceId }) => !held.recorded.has(processInstanceId) && !held.open.has(processInstanceId));
      // Most rounds find none, and then nobody has to look which engine this is.
      if (found.length > 0) ({ recorded, failure } = await this.#takeUpBegun(state, found, sendBeforeEpochMs, deadlineEpochMs));
    } catch (error: unknown) {
      failure = { error };
    }
    await repository.endShortRound(nowEpochMs + shortInstanceSearchEveryMs, recorded);
    return failure;
  }

  async #takeUpBegun(state: InstanceSearchState, found: readonly Readonly<{ processInstanceId: string; deploymentId: number }>[], sendBeforeEpochMs: number, deadlineEpochMs: number,
  ): Promise<Readonly<{ recorded: readonly string[]; failure: InstanceSearchStep["failure"] }>> {
    const { engine } = this.options;
    const nobody = { recorded: [], failure: null };
    if ((await this.#engine()).firstRunId !== state.firstRunId) return nobody;
    const { versions, failure: untold } = await this.#versionsOf(state, [...new Set(found.map(({ deploymentId }) => deploymentId))], sendBeforeEpochMs);
    const committed: InstanceToTakeUp[] = [];
    await severalAtOnce(found, async ({ processInstanceId, deploymentId }) => {
      const version = await this.#heldVersion(versions.get(deploymentId));
      if (version === null || Date.now() >= sendBeforeEpochMs) return;
      const start = await engine.instanceStart(processInstanceId, false, sendBeforeEpochMs);
      if (start.status === "committed") committed.push({ instance: { processInstanceId, definition: version }, directIntent: start.directIntent, ended: start.ended, startedByEngine: true });
    });
    if ((await this.#engine()).firstRunId !== state.firstRunId) return nobody;
    const { recorded, failure } = await this.#record(committed, halfwayTo(deadlineEpochMs));
    return { recorded, failure: failure ?? untold };
  }

  /** What the page of the operators tells. */
  async tell(): Promise<PublicInstanceSearch> {
    const { repository, population } = this.options;
    const { state, nowEpochMs } = await repository.read();
    // The store follows another engine before the search does, and what was found at the former one is none of its instances.
    if (state === null || state.firstRunId === null || state.firstRunId !== ((await population.known())?.firstRunId ?? null)) {
      return { looking: true, searchedAt: null, versions: [], deployments: [], moreVersions: false, undecided: 0, takenUp: 0, foreign: 0 };
    }
    const { searchedToEpochMs, away, foreign, restsUntilEpochMs } = state;
    // One that was young at a round is due a round later, so what the engine begins by itself is asked before it is missed here.
    let hasUnreadable = false;
    const { firstUnaskedAtEpochMs, unasked, undecided, takenUp, versions, deployments } = await repository.tell((searchedToEpochMs ?? 0) - instanceSearchEveryMs, maximumUnrecordedVersions + 1, (damaged) => {
      hasUnreadable = true;
      this.options.reportDamaged(damaged);
    });
    const told = await this.#versionsAndDeployments(state.firstRunId, versions, deployments);
    // While the search rests, those not asked were left out because nobody runs the instances.
    const leftOut = nowEpochMs < restsUntilEpochMs ? unasked : 0;
    const behind = searchedToEpochMs === null || nowEpochMs - searchedToEpochMs > behindMs;
    return {
      looking: away || behind || unasked > leftOut,
      searchedAt: searchedToEpochMs === null ? null : new Date(Math.max(0, Math.min(searchedToEpochMs, firstUnaskedAtEpochMs ?? Infinity) - certainAfterMs)).toISOString(),
      ...told, ...hasUnreadable ? { hasUnreadable: true } as const : {}, undecided: undecided + leftOut, takenUp, foreign,
    };
  }

  /** What is told of the versions, with the deployments whose version is known among them and the others by their number. */
  async #versionsAndDeployments(engineRunId: string, versions: UnrecordedInstancesReading["versions"], deployments: UnrecordedInstancesReading["deployments"],
  ): Promise<Pick<PublicInstanceSearch, "versions" | "deployments" | "moreVersions">> {
    const told: PublicInstanceSearch["versions"][number][] = await Promise.all(versions.map(async ({ definition, instances }) => {
      const { definitionKey: processId, version, sha256: sourceSha256 } = definition.ref;
      return { processId, version, sourceSha256, state: (await this.#held(definition)).state, instances };
    }));
    const unknown: PublicInstanceSearch["deployments"][number][] = [];
    for (const { deploymentId: number, source, instances } of deployments) {
      const added = await this.#toldVersion(engineRunId, number, source);
      if (added === null) {
        unknown.push({ number, processId: source?.processId ?? null, sourceSha256: source?.sourceSha256 ?? null, instances });
        continue;
      }
      const same = told.findIndex(({ processId, version, sourceSha256, state }) =>
        processId === added.processId && version === added.version && sourceSha256 === added.sourceSha256 && state === added.state);
      if (same === -1) told.push({ ...added, instances });
      else told[same] = { ...added, instances: instances + told[same]!.instances };
    }
    return {
      versions: told.toSorted((left, right) => compareCanonicalStrings(left.processId, right.processId) || left.version - right.version).slice(0, maximumUnrecordedVersions),
      deployments: unknown.slice(0, maximumUnrecordedVersions),
      moreVersions: told.length > maximumUnrecordedVersions || deployments.length > maximumUnrecordedVersions,
    };
  }

  /** The version here behind a deployment's number, or one with its file that the engine did not register, for which no file is missing. */
  async #toldVersion(engineRunId: string, deploymentId: number, source: UnrecordedInstancesReading["deployments"][number]["source"],
  ): Promise<Omit<PublicInstanceSearch["versions"][number], "instances"> | null> {
    const { deployments } = this.options;
    const held = await this.#heldVersion(await deployments.known(engineRunId, deploymentId) ?? undefined);
    if (held !== null) return { processId: held.processId, version: held.version, sourceSha256: held.source.sha256, state: UnrecordedVersionState.Present };
    const stored = source === null ? null : await deployments.unregistered(source.processId, source.sourceSha256);
    return stored === null ? null : { processId: stored.processId, version: stored.version, sourceSha256: source!.sourceSha256,
      state: stored.registration === "pending" ? UnrecordedVersionState.Unconfirmed : UnrecordedVersionState.Replaced };
  }

  /**
   * Whether the platform found instances that it has not taken up. Those not asked yet count, since they may run; one whose start
   * is undecided does not. It is asked with every reading of the task list, so the common answer takes one query.
   */
  async hasUnrecorded(): Promise<boolean> {
    const { repository, population } = this.options;
    if (!await repository.hasUnrecorded()) return false;
    const { state } = await repository.read();
    return state !== null && state.firstRunId === ((await population.known())?.firstRunId ?? null);
  }

  /** What the platform has of the version, and the version itself where it is that one. */
  async #held(definition: PublicationDefinitionIdentity): Promise<
    | Readonly<{ state: "present"; version: DeployedDefinitionVersion }> | Readonly<{ state: "missing" | "replaced" | "unconfirmed" }>
  > {
    const held = await this.options.version(definition.ref.definitionKey, definition.ref.version);
    // An instance does not tell its DMN files. The engine refuses to register the version with others, so its answer is needed
    // before an instance is taken for one of the version.
    if (held === null) return { state: UnrecordedVersionState.Missing };
    if (!samePublicationDefinition(publicationDefinition(held.definition), definition)) return { state: UnrecordedVersionState.Replaced };
    switch (held.registration) {
      case "registered": return { state: UnrecordedVersionState.Present, version: held.definition };
      case "pending": return { state: UnrecordedVersionState.Unconfirmed };
      case "refused": return { state: UnrecordedVersionState.Replaced };
    }
  }

  /** The stored version, `null` where there is none or the engine did not confirm it. */
  async #heldVersion(version: Readonly<{ processId: string; version: number }> | undefined): Promise<DeployedDefinitionVersion | null> {
    const held = version === undefined ? null : await this.options.version(version.processId, version.version);
    return held?.registration === "registered" ? held.definition : null;
  }

  /** The versions that the platform has by now of instances that wait for theirs. */
  async #arrived(state: InstanceSearchState, nowEpochMs: number, sendBeforeEpochMs: number): Promise<NonNullable<InstanceSearchChange["arrived"]>> {
    const waiting = await this.options.repository.waiting(nowEpochMs);
    const definitions: PublicationDefinitionIdentity[] = [];
    for (const definition of waiting.definitions) {
      if ((await this.#held(definition)).state === UnrecordedVersionState.Present) definitions.push(definition);
    }
    if (waiting.deploymentIds.length === 0) return { definitions, deploymentIds: [], asksAtEpochMs: nowEpochMs };
    // Where the engine gives no number the round is through all the same, and the next one asks again.
    const { versions } = await this.#versionsOf(state, waiting.deploymentIds, sendBeforeEpochMs);
    return { definitions, deploymentIds: [...versions.keys()], asksAtEpochMs: nowEpochMs };
  }

  async #readPage(state: InstanceSearchState, nowEpochMs: number, sendBeforeEpochMs: number): Promise<InstanceSearchChange> {
    const round = state.round ?? begunRound(state, nowEpochMs);
    const { instances, foreign: others, next } = await this.options.engine.instancesSince(round.fromEpochMs, round.page, sendBeforeEpochMs);
    // The list comes first: a start is recorded before it is sent, so whatever is listed and recorded is found so.
    // One whose start here is open is kept as found, since no later round would list an old one again; #ask puts it off.
    const { recorded } = await this.options.recordedInstances(instances.map(({ processInstanceId }) => processInstanceId));
    let foreign = round.foreign + others;
    const found: UnrecordedInstance[] = [];
    for (const { processInstanceId, startedAtEpochMs, definition: told, deploymentId } of instances) {
      if (recorded.has(processInstanceId)) continue;
      const definition = told === null ? null : readableDefinition(told);
      if (definition === null && !isDeploymentNumber(deploymentId)) {
        foreign += 1;
        continue;
      }
      // One that a caller began just now rests until the next round, by when it may be recorded; every other is due since it began.
      const young = definition !== null && startedAtEpochMs > round.beganAtEpochMs - instanceSearchEveryMs;
      found.push({ processInstanceId, definition, deploymentId, asksAtEpochMs: young ? round.beganAtEpochMs + instanceSearchEveryMs : startedAtEpochMs });
    }
    if (next !== null) return { found, state: { ...state, round: { ...round, page: next, foreign }, restsUntilEpochMs: nowEpochMs } };
    const daily = round.fromEpochMs === null || round.fromEpochMs <= round.beganAtEpochMs - dailyBackMs;
    return { found, arrived: await this.#arrived(state, nowEpochMs, sendBeforeEpochMs), state: {
      ...state, searchedToEpochMs: round.beganAtEpochMs, away: false, round: null, restsUntilEpochMs: nowEpochMs,
      ...daily ? { dailyAtEpochMs: round.beganAtEpochMs, foreign } : {},
    } };
  }

  async #ask(state: InstanceSearchState, nowEpochMs: number, sendBeforeEpochMs: number,
  ): Promise<Readonly<{ change: InstanceSearchChange; committed: readonly InstanceToTakeUp[]; unresolved: InstanceSearchStep["failure"] }>> {
    const { repository, engine, recordedInstances } = this.options;
    const nextRound = nextRoundAt(state, nowEpochMs);
    const due = await repository.due(nowEpochMs, askedPerStep, this.options.reportDamaged);
    const { recorded, open } = await recordedInstances(due.map(({ processInstanceId }) => processInstanceId));
    const settled = [...recorded];
    const putOff = [...open].map((processInstanceId) => ({ processInstanceId, committed: null, asksAtEpochMs: nextRound }));
    const toTakeUp: InstanceToTakeUp[] = [];
    const answered: { processInstanceId: string; committed: boolean; asksAtEpochMs: number }[] = [];
    const unasked = due.filter(({ processInstanceId }) => !recorded.has(processInstanceId) && !open.has(processInstanceId));
    const numbers = [...new Set(unasked.flatMap(({ deploymentId }) => deploymentId === null ? [] : [deploymentId]))];
    const { versions, failure: untold } = numbers.length === 0 ? { versions: new Map<number, never>(), failure: null } : await this.#versionsOf(state, numbers, sendBeforeEpochMs);
    let unresolved = untold;
    const sources = new Map<number, Promise<UnrecordedDeployment | null>>();
    /** What the engine tells of a deployment without a version here, asked once in a step. */
    const sourceOf = async (deploymentId: number): Promise<UnrecordedDeployment | null> => {
      const asked = sources.get(deploymentId) ?? engine.deployedVersion(deploymentId, sendBeforeEpochMs).then((version) =>
        version === null ? null : { deploymentId, processId: version.processId, sourceSha256: version.sourceSha256 });
      sources.set(deploymentId, asked);
      return await asked;
    };
    const versionOf = async (definition: PublicationDefinitionIdentity | null, deploymentId: number | null): Promise<DeployedDefinitionVersion | null> => {
      if (definition === null) return await this.#heldVersion(deploymentId === null ? undefined : versions.get(deploymentId));
      const held = await this.#held(definition);
      return held.state === UnrecordedVersionState.Present ? held.version : null;
    };
    const deployed = new Map<number, UnrecordedDeployment>();
    let left = 0;
    await severalAtOnce(unasked, async ({ processInstanceId, committed, definition, deploymentId, begun }) => {
      if (Date.now() >= sendBeforeEpochMs) {
        left += 1;
        return;
      }
      const startedByEngine = definition === null;
      const start = await engine.instanceStart(processInstanceId, committed, sendBeforeEpochMs);
      switch (start.status) {
        case "committed": {
          const version = await versionOf(definition, deploymentId);
          if (version !== null) {
            toTakeUp.push({ instance: { processInstanceId, definition: version }, directIntent: start.directIntent, ended: start.ended, startedByEngine });
            break;
          }
          try {
            const source = deploymentId === null || untold !== null ? null : await sourceOf(deploymentId);
            if (source !== null) deployed.set(source.deploymentId, source);
          } catch (error: unknown) {
            unresolved ??= { error };
          }
          // It is still looked for once a day, or it would stand here after Temporal removed it.
          answered.push({ processInstanceId, committed: true, asksAtEpochMs: startedByEngine && unresolved !== null ? nextRound : nowEpochMs + dailyMs });
          break;
        }
        case "undecided": answered.push({ processInstanceId, committed, asksAtEpochMs: nextRound }); break;
        case "notCommitted": settled.push(processInstanceId); break;
        // The instance that was found is gone from its address either way.
        case "otherInstance":
        case "missing": {
          // What was begun is brought to its end, or an instance would stay in one list and lack its start's record for good.
          const version = begun ? await versionOf(definition, deploymentId) : null;
          if (version !== null) toTakeUp.push({ instance: { processInstanceId, definition: version }, directIntent: null, ended: true, startedByEngine });
          else if (begun && startedByEngine && unresolved !== null) answered.push({ processInstanceId, committed: true, asksAtEpochMs: nextRound });
          else settled.push(processInstanceId);
          break;
        }
      }
    });
    // Where nothing was decided nobody runs the instances now, and the others would only wait as long.
    const silent = settled.length === 0 && toTakeUp.length === 0 && answered.length > 0 && answered.every(({ asksAtEpochMs }) => asksAtEpochMs === nextRound);
    const more = !silent && (left > 0 || due.length === askedPerStep);
    return { committed: toTakeUp, unresolved, change: { answered: [...answered, ...putOff], settled, deployed: [...deployed.values()], state: { ...state, restsUntilEpochMs: more ? nowEpochMs : nextRound } } };
  }

  async #engine(): Promise<Readonly<{ firstRunId: string | null; failure: InstanceSearchStep["failure"] }>> {
    const { look, known, failure } = await this.options.population.look();
    return { firstRunId: look === EnginePopulationLook.Same ? known?.firstRunId ?? null : null, failure };
  }

  /** The versions of an engine's numbers, which has to be the one Temporal shows after the answers too. A number without an answer leaves half of the time to the instances. */
  async #versionsOf({ firstRunId }: InstanceSearchState, deploymentIds: readonly number[], sendBeforeEpochMs: number): ReturnType<DeploymentVersions["of"]> {
    if (firstRunId === null) throw new TypeError("an instance is stored without the engine that has it");
    return await this.options.deployments.of({ firstRunId, isShown: async () => (await this.#engine()).firstRunId === firstRunId }, deploymentIds, halfwayTo(sendBeforeEpochMs));
  }

  /** What a look means that did not find the engine: one without an answer says nothing of the round, which goes on where it is. */
  async #notSame(revision: number, stored: InstanceSearchState | null, nowEpochMs: number, failure: InstanceSearchStep["failure"]): Promise<InstanceSearchStep> {
    return await this.#interrupted(revision, stored, nowEpochMs, failure, failure === null ? null : stored?.round ?? null);
  }

  /** Leaves everything found as it is. The next step is due as soon as the caller likes where no answer came, else after a rest. */
  async #interrupted(
    revision: number, stored: InstanceSearchState | null, nowEpochMs: number, failure: InstanceSearchStep["failure"], round: InstanceSearchRound | null,
  ): Promise<InstanceSearchStep> {
    await this.options.repository.write(revision, { state: {
      ...stored ?? nothingSearched, away: true, round, restsUntilEpochMs: failure === null ? nowEpochMs + instanceSearchEveryMs : nowEpochMs,
    } });
    return { again: false, failure };
  }
}

const nothingSearched: InstanceSearchState = {
  firstRunId: null, searchedToEpochMs: null, dailyAtEpochMs: null, foreign: 0, away: true, round: null, restsUntilEpochMs: 0,
};

/** Does `work` for each of `all`, for ten of them at a time. */
async function severalAtOnce<Item>(all: readonly Item[], work: (item: Item) => Promise<void>): Promise<void> {
  const waiting = all.values();
  await Promise.all(Array.from({ length: askedAtOnce }, async () => { for (const item of waiting) await work(item); }));
}

/** Whether something rests until then; a rest that ends later than the longest one counts as none, or a clock put back would stop it. */
function rests(untilEpochMs: number, nowEpochMs: number, longestMs: number): boolean {
  return untilEpochMs > nowEpochMs && untilEpochMs <= nowEpochMs + longestMs;
}

function isDeploymentNumber(value: number | null): value is number {
  return value !== null && Number.isSafeInteger(value) && value >= 0;
}

function halfwayTo(deadlineEpochMs: number): number {
  return Date.now() + Math.max(0, (deadlineEpochMs - Date.now()) / 2);
}

function nextRoundAt({ searchedToEpochMs }: InstanceSearchState, nowEpochMs: number): number {
  return (searchedToEpochMs ?? nowEpochMs) + instanceSearchEveryMs;
}

function roundIsDue({ round, away, searchedToEpochMs }: InstanceSearchState, nowEpochMs: number): boolean {
  // A time ahead of the clock counts as none, or a clock put back would stop the search.
  return round !== null || away || searchedToEpochMs === null || nowEpochMs - searchedToEpochMs >= instanceSearchEveryMs || searchedToEpochMs > nowEpochMs;
}

function begunRound({ searchedToEpochMs, dailyAtEpochMs }: InstanceSearchState, nowEpochMs: number): InstanceSearchRound {
  const from = searchedToEpochMs === null ? null : Math.min(searchedToEpochMs, nowEpochMs) - instanceSearchEveryMs;
  const daily = dailyAtEpochMs === null || nowEpochMs - dailyAtEpochMs >= dailyMs;
  return { beganAtEpochMs: nowEpochMs, fromEpochMs: from === null ? null : Math.max(0, daily ? from - dailyBackMs : from), page: null, foreign: 0 };
}

/** The definition a start retains, `null` for one of another form, which another client's Workflow may have. */
function readableDefinition(value: unknown): PublicationDefinitionIdentity | null {
  try {
    return requirePublicationDefinitionIdentity(value, "the definition of an instance");
  } catch {
    return null;
  }
}
