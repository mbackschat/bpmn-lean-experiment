import {
  EnginePopulationLook, UnrecordedVersionState, maximumUnrecordedVersions, publicationDefinition, requirePublicationDefinitionIdentity, samePublicationDefinition,
} from "@bpmn-lean/platform-contracts";
import type { DeployedDefinitionVersion, PublicInstanceSearch, PublicProcessInstanceIdentity, PublicationDefinitionIdentity } from "@bpmn-lean/platform-contracts";

import type { EnginePopulationService } from "./engine-population.js";

/** How often a round begins, and how far it looks back behind the one before, since Temporal's list may lack what began just now. */
export const instanceSearchEveryMs = 600_000;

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
}>;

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
  /** Versions that arrived: their instances whose start committed are due at the time given. */
  arrived?: Readonly<{ definitions: readonly PublicationDefinitionIdentity[]; asksAtEpochMs: number }>;
}>;

export type UnrecordedInstancesReading = Readonly<{
  /** When the first of all those not asked yet is due, `null` where each was asked. */
  firstUnaskedAtEpochMs: number | null;
  /** Those that were to be asked by the time given and were not. */
  unasked: number;
  undecided: number;
  startedByEngine: number;
  /** Those that were taken up whole, over all time. */
  takenUp: number;
  /** One more than are told, in the order of process and number. */
  versions: readonly Readonly<{ definition: PublicationDefinitionIdentity; instances: number }>[];
}>;

export interface InstanceSearchRepository {
  /** `revision` counts the writes, 0 before the first. */
  read(): Promise<Readonly<{ revision: number; state: InstanceSearchState | null; nowEpochMs: number }>>;
  /** Writes `change` unless another step wrote since `revision`; says whether it did. */
  write(revision: number, change: InstanceSearchChange): Promise<boolean>;
  /** The instances the engine is to be asked for by `nowEpochMs`, those due longest first. */
  due(nowEpochMs: number, limit: number): Promise<readonly Readonly<{
    processInstanceId: string; committed: boolean; definition: PublicationDefinitionIdentity | null;
    /** Whether its taking up began, so that a part of it may be recorded. */
    begun: boolean;
  }>[]>;
  /** The versions of the instances whose start committed and that are due only after `nowEpochMs`. */
  waiting(nowEpochMs: number): Promise<readonly PublicationDefinitionIdentity[]>;
  /** Whether an instance is there that `tell` tells of, other than one whose start is undecided. */
  hasUnrecorded(): Promise<boolean>;
  /** The instances found, without those that Operate holds by now other than from a taking up, which ends only with the start's record. */
  tell(unaskedSinceEpochMs: number, versions: number): Promise<UnrecordedInstancesReading>;
}

/** What the search asks of the engine; both are given up at `sendBeforeEpochMs`, a time of this process. */
export interface InstanceSearchEngine {
  instancesSince(sinceEpochMs: number | null, page: string | null, sendBeforeEpochMs: number): Promise<Readonly<{
    instances: readonly Readonly<{ processInstanceId: string; startedAtEpochMs: number; definition: unknown; deploymentId: number | null }>[];
    foreign: number;
    next: string | null;
  }>>;
  instanceStart(processInstanceId: string, committed: boolean, sendBeforeEpochMs: number): Promise<
    | Readonly<{ status: "committed"; directIntent: InstanceToTakeUp["directIntent"]; ended: boolean }>
    | Readonly<{ status: "notCommitted" | "undecided" | "missing" }>
  >;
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
  /** Records the instance as one that the platform found and says whether it is recorded; it may be asked again after a part was done. */
  takeUp(found: InstanceToTakeUp): Promise<boolean>;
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
 */
export class InstanceSearchService {
  constructor(private readonly options: InstanceSearchServiceOptions) {}

  /** Does one part of the search in about the time until `deadlineEpochMs`, a time of this process. */
  async step(deadlineEpochMs: number): Promise<InstanceSearchStep> {
    const { repository } = this.options;
    const { revision, state: stored, nowEpochMs } = await repository.read();
    const before = await this.#engine();
    if (before.firstRunId === null) return await this.#notSame(revision, stored, nowEpochMs, before.failure);
    const known = stored !== null && stored.firstRunId === before.firstRunId;
    const state = known ? stored : { ...nothingSearched, firstRunId: before.firstRunId };
    const sendBeforeEpochMs = halfwayTo(deadlineEpochMs);
    let change: InstanceSearchChange;
    let committed: readonly InstanceToTakeUp[] = [];
    try {
      if (roundIsDue(state, nowEpochMs)) change = await this.#readPage(state, nowEpochMs, sendBeforeEpochMs);
      else ({ change, committed } = await this.#ask(state, nowEpochMs, sendBeforeEpochMs));
    } catch (error: unknown) {
      // The page of the list may be what the engine refuses, so the round does not go on at it.
      return await this.#interrupted(revision, stored, nowEpochMs, { error }, null);
    }
    const after = await this.#engine();
    if (after.firstRunId !== before.firstRunId) return await this.#notSame(revision, stored, nowEpochMs, after.failure);
    const { change: whole, failure } = await this.#takeUp(change, committed, nowEpochMs, halfwayTo(deadlineEpochMs));
    const written = await repository.write(revision, { ...whole, anew: !known });
    return { again: !written || whole.state.restsUntilEpochMs <= nowEpochMs, failure };
  }

  /** Takes up what the time allows, and leaves the others due at once and one that could not be recorded due at the next round. */
  async #takeUp(change: InstanceSearchChange, committed: readonly InstanceToTakeUp[], nowEpochMs: number, beginBeforeEpochMs: number,
  ): Promise<Readonly<{ change: InstanceSearchChange; failure: InstanceSearchStep["failure"] }>> {
    const { answered = [], settled = [], state } = change;
    const later = [...answered];
    const taken = [...settled];
    let failure: InstanceSearchStep["failure"] = null;
    let left = false;
    const waiting = committed.values();
    await Promise.all(Array.from({ length: askedAtOnce }, async () => {
      for (const found of waiting) {
        const { processInstanceId } = found.instance;
        if (Date.now() >= beginBeforeEpochMs) {
          left = true;
          later.push({ processInstanceId, committed: true, asksAtEpochMs: nowEpochMs });
          continue;
        }
        try {
          if (await this.options.takeUp(found)) taken.push(processInstanceId);
          else later.push({ processInstanceId, committed: true, asksAtEpochMs: nextRoundAt(state, nowEpochMs) });
        } catch (error: unknown) {
          failure ??= { error };
          later.push({ processInstanceId, committed: true, asksAtEpochMs: nextRoundAt(state, nowEpochMs) });
        }
      }
    }));
    return { change: { ...change, answered: later, settled: taken, state: left ? { ...state, restsUntilEpochMs: nowEpochMs } : state }, failure };
  }

  /** What the page of the operators tells. */
  async tell(): Promise<PublicInstanceSearch> {
    const { repository, population } = this.options;
    const { state, nowEpochMs } = await repository.read();
    // The store follows another engine before the search does, and what was found at the former one is none of its instances.
    if (state === null || state.firstRunId !== ((await population.known())?.firstRunId ?? null)) {
      return { looking: true, searchedAt: null, versions: [], moreVersions: false, startedByEngine: 0, undecided: 0, takenUp: 0, foreign: 0 };
    }
    const { searchedToEpochMs, away, foreign, restsUntilEpochMs } = state;
    // One that was young at a round is due a round later, so what the engine begins by itself is asked before it is missed here.
    const { firstUnaskedAtEpochMs, unasked, undecided, startedByEngine, takenUp, versions } = await repository.tell((searchedToEpochMs ?? 0) - instanceSearchEveryMs, maximumUnrecordedVersions + 1);
    // While the search rests, those not asked were left out because nobody runs the instances.
    const leftOut = nowEpochMs < restsUntilEpochMs ? unasked : 0;
    const behind = searchedToEpochMs === null || nowEpochMs - searchedToEpochMs > behindMs;
    return {
      looking: away || behind || unasked > leftOut,
      searchedAt: searchedToEpochMs === null ? null : new Date(Math.max(0, Math.min(searchedToEpochMs, firstUnaskedAtEpochMs ?? Infinity) - certainAfterMs)).toISOString(),
      versions: await Promise.all(versions.slice(0, maximumUnrecordedVersions).map(async ({ definition, instances }) => {
        const { definitionKey: processId, version: number, sha256: sourceSha256 } = definition.ref;
        return { processId, version: number, sourceSha256, state: (await this.#held(definition)).state, instances };
      })),
      moreVersions: versions.length > maximumUnrecordedVersions, startedByEngine, undecided: undecided + leftOut, takenUp, foreign,
    };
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

  /** The versions that the platform has by now of instances that wait for theirs. */
  async #arrived(nowEpochMs: number): Promise<readonly PublicationDefinitionIdentity[]> {
    const arrived: PublicationDefinitionIdentity[] = [];
    for (const definition of await this.options.repository.waiting(nowEpochMs)) {
      if ((await this.#held(definition)).state === UnrecordedVersionState.Present) arrived.push(definition);
    }
    return arrived;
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
      if (definition === null && !(Number.isSafeInteger(deploymentId) && deploymentId! >= 0)) {
        foreign += 1;
        continue;
      }
      // One that began just now rests until the next round, by when whoever started it may have recorded it; an older one is due since it began.
      const young = startedAtEpochMs > round.beganAtEpochMs - instanceSearchEveryMs;
      found.push({ processInstanceId, definition, deploymentId, asksAtEpochMs: young ? round.beganAtEpochMs + instanceSearchEveryMs : startedAtEpochMs });
    }
    if (next !== null) return { found, state: { ...state, round: { ...round, page: next, foreign }, restsUntilEpochMs: nowEpochMs } };
    const daily = round.fromEpochMs === null || round.fromEpochMs <= round.beganAtEpochMs - dailyBackMs;
    return { found, arrived: { definitions: await this.#arrived(nowEpochMs), asksAtEpochMs: nowEpochMs }, state: {
      ...state, searchedToEpochMs: round.beganAtEpochMs, away: false, round: null, restsUntilEpochMs: nowEpochMs,
      ...daily ? { dailyAtEpochMs: round.beganAtEpochMs, foreign } : {},
    } };
  }

  async #ask(state: InstanceSearchState, nowEpochMs: number, sendBeforeEpochMs: number,
  ): Promise<Readonly<{ change: InstanceSearchChange; committed: readonly InstanceToTakeUp[] }>> {
    const { repository, engine, recordedInstances } = this.options;
    const nextRound = nextRoundAt(state, nowEpochMs);
    const due = await repository.due(nowEpochMs, askedPerStep);
    const { recorded, open } = await recordedInstances(due.map(({ processInstanceId }) => processInstanceId));
    const settled = [...recorded];
    const putOff = [...open].map((processInstanceId) => ({ processInstanceId, committed: null, asksAtEpochMs: nextRound }));
    const toTakeUp: InstanceToTakeUp[] = [];
    const answered: { processInstanceId: string; committed: boolean; asksAtEpochMs: number }[] = [];
    const unasked = due.filter(({ processInstanceId }) => !recorded.has(processInstanceId) && !open.has(processInstanceId)).values();
    let left = 0;
    await Promise.all(Array.from({ length: askedAtOnce }, async () => {
      for (const { processInstanceId, committed, definition, begun } of unasked) {
        if (Date.now() >= sendBeforeEpochMs) {
          left += 1;
          continue;
        }
        const start = await engine.instanceStart(processInstanceId, committed, sendBeforeEpochMs);
        switch (start.status) {
          case "committed": {
            const held = definition === null ? null : await this.#held(definition);
            if (held?.state === UnrecordedVersionState.Present) {
              toTakeUp.push({ instance: { processInstanceId, definition: held.version }, directIntent: start.directIntent, ended: start.ended });
            } else {
              // It is still looked for once a day, or it would stand here after Temporal removed it.
              answered.push({ processInstanceId, committed: true, asksAtEpochMs: nowEpochMs + dailyMs });
            }
            break;
          }
          case "undecided": answered.push({ processInstanceId, committed, asksAtEpochMs: nextRound }); break;
          case "notCommitted": settled.push(processInstanceId); break;
          case "missing": {
            // What was begun is brought to its end, or an instance would stay in one list and lack its start's record for good.
            const held = begun && definition !== null ? await this.#held(definition) : null;
            if (held?.state === UnrecordedVersionState.Present) toTakeUp.push({ instance: { processInstanceId, definition: held.version }, directIntent: null, ended: true });
            else settled.push(processInstanceId);
            break;
          }
        }
      }
    }));
    // Where nothing was decided nobody runs the instances now, and the others would only wait as long.
    const silent = settled.length === 0 && toTakeUp.length === 0 && answered.length > 0 && answered.every(({ asksAtEpochMs }) => asksAtEpochMs === nextRound);
    const more = !silent && (left > 0 || due.length === askedPerStep);
    return { committed: toTakeUp, change: { answered: [...answered, ...putOff], settled, state: { ...state, restsUntilEpochMs: more ? nowEpochMs : nextRound } } };
  }

  async #engine(): Promise<Readonly<{ firstRunId: string | null; failure: InstanceSearchStep["failure"] }>> {
    const { look, known, failure } = await this.options.population.look();
    return { firstRunId: look === EnginePopulationLook.Same ? known?.firstRunId ?? null : null, failure };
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
