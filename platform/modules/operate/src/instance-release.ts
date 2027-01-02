import { EnginePopulationLook, InstanceReleaseRefusalReason, UnknownInstanceCause, UnknownInstanceChange } from "@bpmn-lean/platform-contracts";
import type {
  ChangedUnknownInstance, DiagnosedFailure, InstanceReleaseAudit, InstanceReleaseRefusal, InstanceReleaseRequest, PublicInstanceRelease, PublicProcessInstanceIdentity,
} from "@bpmn-lean/platform-contracts";

import { goneAfterMs } from "./engine-population.js";
import type { EnginePopulationFinding, EnginePopulationService, KnownEnginePopulation } from "./engine-population.js";
import { EngineRetention } from "./engine-retention.js";
import type { HistoryInstancesReading } from "./history-instances.js";
import type { InstanceSearchEngine } from "./instance-search.js";

/** An answer to the daily question that did not come is asked for again after this time, so that such ones do not stand before the others. */
export const releasedAskedAgainMs = 3_600_000;

/** How often some of the instances whose history was given up are asked for. */
const givenUpAskedEveryMs = 600_000;

/** For how long, and how often, a released instance is looked for: a server that comes back later than that is no accident of the release. */
export const releasedAskedForMs = 30 * 86_400_000;
export const releasedAskedEveryMs = 86_400_000;

/** How far the noted time of the last reading may lie behind it (`noteHistoryRead`). */
export const readingNotedWithinMs = 600_000;

const askedAtOnce = 10;
const askedPerStep = 100;

/** How long one release asks the engine, which is less than a request may take. */
const answersWithinMs = 15_000;

/** What the store holds of an instance that is to be released. */
export type InstanceEndReading =
  | Readonly<{ kind: "unknown"; unknownSinceEpochMs: number; lastReadAtEpochMs: number | null }>
  | Readonly<{ kind: Exclude<UnknownInstanceChange, "tooRecent"> }>;

export type UnknownInstanceReading = Readonly<{
  instance: PublicProcessInstanceIdentity; unknownSinceEpochMs: number; lastReadAtEpochMs: number | null;
}>;

/** Counts stop at `maximumCountedHistories`. */
export type UnknownInstancesReading = Readonly<{
  withoutEnd: number;
  unknown: number;
  tooEarly: number;
  /** At most `maximumReleasedInstances`, those missing too early first and then those missing longest. */
  instances: readonly UnknownInstanceReading[];
  /** One failure for each that would stand before the last of them, or behind it where they are fewer, and whose stored record a release could not read. */
  unreadable: readonly DiagnosedFailure[];
  releases: readonly PublicInstanceRelease[];
  /** One failure for each that would stand among them and whose record cannot be read. */
  unreadableReleases: readonly DiagnosedFailure[];
  runningAgain: HistoryInstancesReading;
}>;

export type StoredInstanceRelease = Readonly<{ releaseId: string; actorId: string; recordedAtEpochMs: number; temporalPutBack: boolean; processInstanceIds: readonly string[] }>;

export type InstanceReleaseWrite = Readonly<{
  releaseId: string;
  actorId: string;
  request: InstanceReleaseRequest;
  /** The engine that did not know the instances. */
  firstRunId: string;
  /** For how long Temporal keeps an ended Run, `null` where it does not tell. */
  retentionMs: number | null;
}>;

/** `damagedCounts` has one failure for each instance whose step counts could not be read. No sum held them, so nothing is wrong or lost by it. */
export type ReleasedInstances = Readonly<{ kind: "released"; recordedAtEpochMs: number; damagedCounts?: readonly DiagnosedFailure[] }>;

/** `stored` is the release that another request with the same ID wrote meanwhile. */
export type InstanceReleaseWritten =
  | ReleasedInstances
  | Readonly<{ kind: "refused"; refused: InstanceReleaseRefusal }>
  | Readonly<{ kind: "stored"; release: StoredInstanceRelease }>
  | Readonly<{ kind: "unconfirmed" }>;

export interface InstanceReleaseRepository {
  read(retentionMs: number | null): Promise<UnknownInstancesReading>;
  stored(releaseId: string): Promise<StoredInstanceRelease | null>;
  /** What is held of each, in no order; one without a record is left out. */
  held(processInstanceIds: readonly string[]): Promise<Readonly<{ nowEpochMs: number; readings: ReadonlyMap<string, InstanceEndReading> }>>;
  /** Notes that the engine knows these instances again. */
  noteKnown(processInstanceIds: readonly string[]): Promise<void>;
  /**
   * Releases every named instance or none, in one transaction that keeps the row of the engine from changing and judges that row
   * and the locked instances by `refusedRelease`. `unconfirmed` says that the store no longer belongs to that engine or did not find it last.
   */
  release(write: InstanceReleaseWrite): Promise<InstanceReleaseWritten>;
  /** Who released the instance, `null` where nobody did. */
  audit(processInstanceId: string): Promise<InstanceReleaseAudit | null>;
  /**
   * The released instances that are to be looked for, those due longest first. One is looked for until `releasedAskedForMs` after its release, and
   * longer where it ran at the last question. In shared mode it is also looked for until one answer has come after that time, since it is deleted only then.
   */
  dueReleased(limit: number): Promise<readonly string[]>;
  /**
   * Writes what the engine answered to them, so that one that ran again and ended is told no more. They are due again after
   * `releasedAskedEveryMs`, and those `undecided`, of which nothing else is written, after `releasedAskedAgainMs`.
   */
  noteReleased(asked: readonly string[], runningAgain: readonly string[], undecided: readonly string[]): Promise<void>;
  /** Instances whose history nobody reads any more because it was given up and whose end is not stored, chosen at random where there are more. */
  givenUp(limit: number): Promise<readonly string[]>;
  /** Notes that the engine does not know these instances, from now on where nobody noted it before. */
  noteUnknown(processInstanceIds: readonly string[]): Promise<void>;
}

/** An instance has to be missing, and the engine to be found without another finding between, for `goneAfterMs`. */
export function releasableFromEpochMs(unknownSinceEpochMs: number, sameSinceEpochMs: number): number {
  return Math.max(unknownSinceEpochMs, sameSinceEpochMs) + goneAfterMs;
}

/**
 * An instance that ended right after its last reading is kept for the retention period from then on, so only a longer time explains
 * that it is gone. One that was never read has no such time.
 */
export function unknownInstanceCause(unknownSinceEpochMs: number, lastReadAtEpochMs: number | null, retentionMs: number | null): UnknownInstanceCause {
  return lastReadAtEpochMs !== null && retentionMs !== null && unknownSinceEpochMs - lastReadAtEpochMs > retentionMs + readingNotedWithinMs
    ? UnknownInstanceCause.Expected : UnknownInstanceCause.TooEarly;
}

/** Why nothing may be released by what the store holds, `null` where nothing speaks against it. */
export function refusedRelease(
  { processInstanceIds, temporalPutBack }: InstanceReleaseRequest,
  { sameSinceEpochMs, olderSinceEpochMs }: Readonly<{ sameSinceEpochMs: number; olderSinceEpochMs: number | null }>,
  { nowEpochMs, readings }: Awaited<ReturnType<InstanceReleaseRepository["held"]>>,
): InstanceReleaseRefusal | null {
  if (olderSinceEpochMs !== null && temporalPutBack !== true) {
    return { reason: InstanceReleaseRefusalReason.TemporalStateOlder, olderSince: new Date(olderSinceEpochMs).toISOString() };
  }
  const changed = processInstanceIds.flatMap((processInstanceId): ChangedUnknownInstance[] => {
    const held = readings.get(processInstanceId);
    if (held === undefined) return [{ processInstanceId, why: UnknownInstanceChange.Unrecorded }];
    if (held.kind !== "unknown") return [{ processInstanceId, why: held.kind }];
    return nowEpochMs < releasableFromEpochMs(held.unknownSinceEpochMs, sameSinceEpochMs) ? [{ processInstanceId, why: UnknownInstanceChange.TooRecent }] : [];
  });
  return changed.length === 0 ? null : { reason: InstanceReleaseRefusalReason.UnknownInstancesChanged, changed };
}

export type InstanceReleaseAnswer =
  | ReleasedInstances
  | Readonly<{ kind: "refused"; refused: InstanceReleaseRefusal }>
  /** The release ID belongs to another request, or to another actor. */
  | Readonly<{ kind: "conflict" | "forbidden" }>
  | Readonly<{ kind: "unanswered"; cause: unknown }>;

type InstanceReleaseServiceOptions = Readonly<{
  repository: InstanceReleaseRepository;
  population: Pick<EnginePopulationService, "look">;
  engine: Pick<InstanceSearchEngine, "instanceStart"> & Readonly<{ historyRetentionMs(): Promise<number | null> }>;
}>;

/**
 * Releases instances that the engine does not know, by an operator's decision and for good: the platform then takes them for over and
 * asks for them no more. The engine is asked for each once more with the release, between two looks that must both find the engine the
 * store belongs to, since a wrong address and an emptied server give the same answer as a deleted instance. Nothing is sent to the engine.
 */
export class InstanceReleaseService {
  readonly #retention: EngineRetention;
  #givenUpFromEpochMs = 0;
  /** The damaged instances of the last list, which the page asks for again and again. */
  #toldUnreadable: ReadonlySet<string | undefined> = new Set();

  constructor(private readonly options: InstanceReleaseServiceOptions) {
    this.#retention = new EngineRetention(options.engine);
  }

  /** `failures` are the errors that left the engine or its retention period untold, and one for each damaged instance that the list before did not have. */
  async list(): Promise<Readonly<{ finding: EnginePopulationFinding; reading: UnknownInstancesReading; retentionMs: number | null; failures: readonly unknown[] }>> {
    const { repository, population } = this.options;
    const finding = await population.look();
    const { retentionMs, failure } = await this.#retention.read();
    const reading = await repository.read(retentionMs);
    const told = this.#toldUnreadable;
    this.#toldUnreadable = new Set(reading.unreadable.map(({ processInstanceId }) => processInstanceId));
    return {
      finding, reading, retentionMs,
      failures: [...[finding.failure, failure].flatMap((failed) => failed === null ? [] : [failed.error]), ...reading.unreadable.filter(({ processInstanceId }) => !told.has(processInstanceId))],
    };
  }

  async release(actorId: string, releaseId: string, request: InstanceReleaseRequest): Promise<InstanceReleaseAnswer> {
    const { repository } = this.options;
    const stored = await repository.stored(releaseId);
    if (stored !== null) return repeated(stored, actorId, request);
    const before = await this.#confirmed();
    if ("answer" in before) return before.answer;
    const refused = refusedRelease(request, before.known, await repository.held(request.processInstanceIds));
    if (refused !== null) {
      // The same request may have released them since this one looked for it.
      const meanwhile = await repository.stored(releaseId);
      return meanwhile === null ? { kind: "refused", refused } : repeated(meanwhile, actorId, request);
    }
    const { known, unanswered } = await this.#ask(request.processInstanceIds, Date.now() + answersWithinMs);
    const after = await this.#confirmed();
    if ("answer" in after) return after.answer;
    // The answers are those of the engine that both looks found, and without a gap between them.
    if (after.known.firstRunId !== before.known.firstRunId || after.known.sameSinceEpochMs !== before.known.sameSinceEpochMs) return unconfirmed;
    if (known.length > 0) {
      await repository.noteKnown(known);
      return { kind: "refused", refused: { reason: InstanceReleaseRefusalReason.UnknownInstancesChanged, changed: known.map((processInstanceId) => ({ processInstanceId, why: UnknownInstanceChange.Known })) } };
    }
    if (unanswered) return { kind: "unanswered", cause: undefined };
    const written = await repository.release({ releaseId, actorId, request, firstRunId: after.known.firstRunId, retentionMs: (await this.#retention.read()).retentionMs });
    switch (written.kind) {
      case "released":
      case "refused": return written;
      case "stored": return repeated(written.release, actorId, request);
      case "unconfirmed": return unconfirmed;
    }
  }

  /**
   * Looks for the instances that no other reading asks for: released ones that are due, and ones whose history was given up. A released
   * one that runs again is noted and nothing else changes: its tasks and incidents stay out of the lists, as whoever released it was
   * told. One that was given up is noted as unknown or known, since it could never be released otherwise. A look that fails leaves them due.
   */
  async askSetAside(sendBeforeEpochMs: number): Promise<Readonly<{ error: unknown }> | null> {
    const { repository, engine } = this.options;
    const due = await repository.dueReleased(askedPerStep);
    // Nothing is stored of when each was asked, so this process counts for all of them.
    const givenUp = Date.now() < this.#givenUpFromEpochMs ? [] : await repository.givenUp(askedPerStep);
    if (due.length + givenUp.length === 0) return null;
    const before = await this.#confirmed();
    if ("answer" in before) return before.failure;
    const [asked, runningAgain, undecided, unknown, known]: [string[], string[], string[], string[], string[]] = [[], [], [], [], []];
    await inTurns([...due, ...givenUp], async (processInstanceId, index) => {
      // One that nobody comes to is due still.
      if (Date.now() >= sendBeforeEpochMs) return;
      const start = await engine.instanceStart(processInstanceId, true, sendBeforeEpochMs);
      const isAnswer = start.status !== "undecided" && start.status !== "otherInstance";
      if (index >= due.length) {
        if (isAnswer) (start.status === "missing" ? unknown : known).push(processInstanceId);
        return;
      }
      (isAnswer ? asked : undecided).push(processInstanceId);
      if (start.status === "committed" && !start.ended) runningAgain.push(processInstanceId);
    });
    const after = await this.#confirmed();
    if ("answer" in after) return after.failure;
    if (after.known.firstRunId !== before.known.firstRunId) return null;
    await repository.noteReleased(asked, runningAgain, undecided);
    await repository.noteUnknown(unknown);
    await repository.noteKnown(known);
    if (givenUp.length > 0) this.#givenUpFromEpochMs = Date.now() + givenUpAskedEveryMs;
    return null;
  }

  /** The engine as a look finds it now, or the answer where it is not the one the store belongs to. */
  async #confirmed(): Promise<
    | Readonly<{ known: KnownEnginePopulation & Readonly<{ sameSinceEpochMs: number }> }>
    | Readonly<{ answer: InstanceReleaseAnswer; failure: Readonly<{ error: unknown }> | null }>
  > {
    const { look, known, failure } = await this.options.population.look();
    if (look === EnginePopulationLook.Unanswered) return { answer: { kind: "unanswered", cause: failure?.error }, failure };
    if (look !== EnginePopulationLook.Same) return { answer: { kind: "refused", refused: { reason: InstanceReleaseRefusalReason.PopulationNotConfirmed, population: look } }, failure: null };
    if (known === null || known.sameSinceEpochMs === null) return { answer: unconfirmed, failure: null };
    return { known: { ...known, sameSinceEpochMs: known.sameSinceEpochMs } };
  }

  async #ask(processInstanceIds: readonly string[], sendBeforeEpochMs: number): Promise<Readonly<{ known: readonly string[]; unanswered: boolean }>> {
    const known = new Set<string>();
    let unanswered = false;
    await inTurns(processInstanceIds, async (processInstanceId) => {
      const { status } = await this.options.engine.instanceStart(processInstanceId, true, sendBeforeEpochMs);
      if (status === "undecided" || status === "otherInstance") unanswered = true;
      else if (status !== "missing") known.add(processInstanceId);
    });
    return { known: processInstanceIds.filter((id) => known.has(id)), unanswered };
  }
}

/** Another look has written that the engine is lost, or found again, while this release asked. */
const unconfirmed = { kind: "unanswered", cause: undefined } as const;

function repeated(stored: StoredInstanceRelease, actorId: string, { processInstanceIds, temporalPutBack }: InstanceReleaseRequest): InstanceReleaseAnswer {
  if (stored.actorId !== actorId) return { kind: "forbidden" };
  const same = new Set(stored.processInstanceIds);
  return stored.temporalPutBack === (temporalPutBack ?? false) && same.size === processInstanceIds.length && processInstanceIds.every((id) => same.has(id))
    ? { kind: "released", recordedAtEpochMs: stored.recordedAtEpochMs } : { kind: "conflict" };
}

async function inTurns(ids: readonly string[], ask: (id: string, index: number) => Promise<void>): Promise<void> {
  const left = ids.entries();
  await Promise.all(Array.from({ length: Math.min(askedAtOnce, ids.length) }, async () => {
    for (const [index, id] of left) await ask(id, index);
  }));
}

/** The order in which a release changes the statistics, which two releases of several versions must share. */
export function byVersion(left: PublicProcessInstanceIdentity, right: PublicProcessInstanceIdentity): number {
  const key = ({ definition: { processId, version, source }, processInstanceId }: PublicProcessInstanceIdentity) =>
    [processId, String(version).padStart(16, "0"), source.sha256, processInstanceId];
  const [before, after] = [key(left), key(right)];
  for (const [index, part] of before.entries()) {
    if (part !== after[index]) return part < after[index]! ? -1 : 1;
  }
  return 0;
}
