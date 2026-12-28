import {
  EnginePopulationLook, UnrecordedVersionState, maximumUnrecordedVersions, publicationDefinition, requirePublicationDefinitionIdentity, samePublicationDefinition,
} from "@bpmn-lean/platform-contracts";
import type { DeployedDefinitionVersion, PublicInstanceSearch, PublicationDefinitionIdentity } from "@bpmn-lean/platform-contracts";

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
}>;

export type UnrecordedInstancesReading = Readonly<{
  /** When the first of all those not asked yet is due, `null` where each was asked. */
  firstUnaskedAtEpochMs: number | null;
  /** Those that were to be asked by the time given and were not. */
  unasked: number;
  undecided: number;
  startedByEngine: number;
  /** One more than are told, in the order of process and number. */
  versions: readonly Readonly<{ definition: PublicationDefinitionIdentity; instances: number }>[];
}>;

export interface InstanceSearchRepository {
  /** `revision` counts the writes, 0 before the first. */
  read(): Promise<Readonly<{ revision: number; state: InstanceSearchState | null; nowEpochMs: number }>>;
  /** Writes `change` unless another step wrote since `revision`; says whether it did. */
  write(revision: number, change: InstanceSearchChange): Promise<boolean>;
  /** The instances the engine is to be asked for by `nowEpochMs`, those due longest first. */
  due(nowEpochMs: number, limit: number): Promise<readonly Readonly<{ processInstanceId: string; committed: boolean }>[]>;
  /** The instances found, without those that Operate holds by now. */
  tell(unaskedSinceEpochMs: number, versions: number): Promise<UnrecordedInstancesReading>;
}

/** What the search asks of the engine; both are given up at `sendBeforeEpochMs`, a time of this process. */
export interface InstanceSearchEngine {
  instancesSince(sinceEpochMs: number | null, page: string | null, sendBeforeEpochMs: number): Promise<Readonly<{
    instances: readonly Readonly<{ processInstanceId: string; startedAtEpochMs: number; definition: unknown; deploymentId: number | null }>[];
    foreign: number;
    next: string | null;
  }>>;
  instanceStart(processInstanceId: string, committed: boolean, sendBeforeEpochMs: number): Promise<"committed" | "notCommitted" | "undecided" | "missing">;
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
  /** The version of this process and number, `null` where there is none. */
  version(processId: string, version: number): Promise<DeployedDefinitionVersion | null>;
}>;

/** What came of one step: whether another one is due at once, and what kept the engine from answering. */
export type InstanceSearchStep = Readonly<{ again: boolean; failure: Readonly<{ error: unknown }> | null }>;

/**
 * Finds the instances of the engine that the platform has no record of, as after its database was restored from a backup. How far
 * it searched lies in that same database, so a restored one searches again from its own time on. A round reads the engine's list
 * page by page and stores each instance without a record; then the engine is asked for the start of each. Every step asks before
 * and after whether Temporal shows the engine the store belongs to and writes only if it does, so that neither a wrong server nor
 * a silent one moves the time or removes an instance.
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
    const sendBeforeEpochMs = Date.now() + Math.max(0, (deadlineEpochMs - Date.now()) / 2);
    let change: InstanceSearchChange;
    try {
      change = roundIsDue(state, nowEpochMs)
        ? await this.#readPage(state, nowEpochMs, sendBeforeEpochMs) : await this.#ask(state, nowEpochMs, sendBeforeEpochMs);
    } catch (error: unknown) {
      // The page of the list may be what the engine refuses, so the round does not go on at it.
      return await this.#interrupted(revision, stored, nowEpochMs, { error }, null);
    }
    const after = await this.#engine();
    if (after.firstRunId !== before.firstRunId) return await this.#notSame(revision, stored, nowEpochMs, after.failure);
    const written = await repository.write(revision, { ...change, anew: !known });
    return { again: !written || change.state.restsUntilEpochMs <= nowEpochMs, failure: null };
  }

  /** What the page of the operators tells. */
  async tell(): Promise<PublicInstanceSearch> {
    const { repository, population, version } = this.options;
    const { state, nowEpochMs } = await repository.read();
    // The store follows another engine before the search does, and what was found at the former one is none of its instances.
    if (state === null || state.firstRunId !== ((await population.known())?.firstRunId ?? null)) {
      return { looking: true, searchedAt: null, versions: [], moreVersions: false, startedByEngine: 0, undecided: 0, foreign: 0 };
    }
    const { searchedToEpochMs, away, foreign, restsUntilEpochMs } = state;
    // One that was young at a round is due a round later, so what the engine begins by itself is asked before it is missed here.
    const { firstUnaskedAtEpochMs, unasked, undecided, startedByEngine, versions } = await repository.tell((searchedToEpochMs ?? 0) - instanceSearchEveryMs, maximumUnrecordedVersions + 1);
    // While the search rests, those not asked were left out because nobody runs the instances.
    const leftOut = nowEpochMs < restsUntilEpochMs ? unasked : 0;
    const behind = searchedToEpochMs === null || nowEpochMs - searchedToEpochMs > behindMs;
    return {
      looking: away || behind || unasked > leftOut,
      searchedAt: searchedToEpochMs === null ? null : new Date(Math.max(0, Math.min(searchedToEpochMs, firstUnaskedAtEpochMs ?? Infinity) - certainAfterMs)).toISOString(),
      versions: await Promise.all(versions.slice(0, maximumUnrecordedVersions).map(async ({ definition, instances }) => {
        const { definitionKey: processId, version: number, sha256: sourceSha256 } = definition.ref;
        const held = await version(processId, number);
        const state = held === null ? UnrecordedVersionState.Missing
          : samePublicationDefinition(publicationDefinition(held), definition) ? UnrecordedVersionState.Present : UnrecordedVersionState.Replaced;
        return { processId, version: number, sourceSha256, state, instances };
      })),
      moreVersions: versions.length > maximumUnrecordedVersions, startedByEngine, undecided: undecided + leftOut, foreign,
    };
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
    return { found, state: {
      ...state, searchedToEpochMs: round.beganAtEpochMs, away: false, round: null, restsUntilEpochMs: nowEpochMs,
      ...daily ? { dailyAtEpochMs: round.beganAtEpochMs, foreign } : {},
    } };
  }

  async #ask(state: InstanceSearchState, nowEpochMs: number, sendBeforeEpochMs: number): Promise<InstanceSearchChange> {
    const { repository, engine, recordedInstances } = this.options;
    const nextRound = (state.searchedToEpochMs ?? nowEpochMs) + instanceSearchEveryMs;
    const due = await repository.due(nowEpochMs, askedPerStep);
    const { recorded, open } = await recordedInstances(due.map(({ processInstanceId }) => processInstanceId));
    const settled = [...recorded];
    const putOff = [...open].map((processInstanceId) => ({ processInstanceId, committed: null, asksAtEpochMs: nextRound }));
    const answered: { processInstanceId: string; committed: boolean; asksAtEpochMs: number }[] = [];
    const unasked = due.filter(({ processInstanceId }) => !recorded.has(processInstanceId) && !open.has(processInstanceId)).values();
    let left = 0;
    await Promise.all(Array.from({ length: askedAtOnce }, async () => {
      for (const { processInstanceId, committed } of unasked) {
        if (Date.now() >= sendBeforeEpochMs) {
          left += 1;
          continue;
        }
        const start = await engine.instanceStart(processInstanceId, committed, sendBeforeEpochMs);
        switch (start) {
          // It is still looked for once a day, or it would stand here after Temporal removed it.
          case "committed": answered.push({ processInstanceId, committed: true, asksAtEpochMs: nowEpochMs + dailyMs }); break;
          case "undecided": answered.push({ processInstanceId, committed, asksAtEpochMs: nextRound }); break;
          case "notCommitted": case "missing": settled.push(processInstanceId); break;
        }
      }
    }));
    // Where nothing was decided nobody runs the instances now, and the others would only wait as long.
    const silent = settled.length === 0 && answered.length > 0 && answered.every(({ asksAtEpochMs }) => asksAtEpochMs === nextRound);
    const more = !silent && (left > 0 || due.length === askedPerStep);
    return { answered: [...answered, ...putOff], settled, state: { ...state, restsUntilEpochMs: more ? nowEpochMs : nextRound } };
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
