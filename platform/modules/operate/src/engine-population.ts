import { EnginePopulationLook } from "@bpmn-lean/platform-contracts";

/** The engine the store belongs to, as the looks at Temporal left it. All times are the store's. */
export type KnownEnginePopulation = Readonly<{
  /** The first Run of the engine's ingress. */
  firstRunId: string;
  recordedAtEpochMs: number;
  /** `null` where the last look that was answered found another engine, none or an ended one. */
  sameSinceEpochMs: number | null;
  /** The furthest the ingress was seen, by the start of its present Run and that Run's Events, and when. */
  seenRunStartedAtEpochMs: number;
  seenHistoryLength: number;
  seenAtEpochMs: number;
  /** Since when Temporal shows less than that, `null` while it does not. */
  olderSinceEpochMs: number | null;
}>;

/** For how long the engine must have been found before the platform gives up what Temporal does not know. */
export const goneAfterMs = 3_600_000;

/**
 * Whether the engine `firstRunId` is the known one and has been found for `goneAfterMs` without showing an older state, so that an
 * instance it does not know is gone. A shorter time could be a wrong address or a server that was only just put right.
 */
export function tellsWhatIsGone(known: KnownEnginePopulation | null, firstRunId: string, nowEpochMs: number): boolean {
  return known !== null && known.firstRunId === firstRunId && known.olderSinceEpochMs === null &&
    known.sameSinceEpochMs !== null && nowEpochMs - known.sameSinceEpochMs >= goneAfterMs;
}

/** Whether nothing but the time that the known engine has been found for keeps the platform from giving up what Temporal does not know. */
export function willTellWhatIsGone(known: KnownEnginePopulation): boolean {
  return known.olderSinceEpochMs === null && known.sameSinceEpochMs !== null && known.seenAtEpochMs - known.sameSinceEpochMs < goneAfterMs;
}

/** What Temporal tells of the ingress at the engine's address. */
export type EngineSightingReading =
  | Readonly<{ kind: "running"; firstRunId: string; runStartedMs: number; historyLength: number }>
  | Readonly<{ kind: "absent" | "ended" }>;

/** One row for the installation, which counts its writes in `revision`, 0 before the first. */
export interface EnginePopulationRepository {
  read(): Promise<Readonly<{ revision: number; known: KnownEnginePopulation | null; nowEpochMs: number }>>;
  /** Writes what a look that began at `lookedAtEpochMs` found, unless another one wrote since `revision`; says whether it did. */
  replace(revision: number, known: KnownEnginePopulation | null, lookedAtEpochMs: number): Promise<boolean>;
}

export type EnginePopulationFinding = Readonly<{
  look: EnginePopulationLook;
  /** Whether the engine has answered for any version that the store holds. */
  bound: boolean;
  known: KnownEnginePopulation | null;
  /** The error that left the question unanswered, `null` for every other look. */
  failure: Readonly<{ error: unknown }> | null;
}>;

type EnginePopulationServiceOptions = Readonly<{
  repository: EnginePopulationRepository;
  engine: Readonly<{ sighting(): Promise<EngineSightingReading> }>;
  /** Whether the engine has answered for any version that the store holds. */
  hasRegisteredVersion(): Promise<boolean>;
  /** Told each engine the store comes to belong to. */
  recorded?: (known: KnownEnginePopulation) => void;
  /** Told the first Run of another engine than the known one, once until the known one or a third one is found. */
  other?: (known: KnownEnginePopulation, metFirstRunId: string) => void;
}>;

/**
 * The lines of the log that name what no page does: where the engine was looked for, the engine the store came to belong to
 * and another one that is met. An operator compares them where the page says that the address may be wrong.
 */
export function enginePopulationLines(
  { temporalNamespace, temporalTaskQueue }: Readonly<{ temporalNamespace: string; temporalTaskQueue: string }>,
  write: (line: string) => void,
): Required<Pick<EnginePopulationServiceOptions, "recorded" | "other">> {
  const line = (event: string, named: Readonly<Record<string, string>>): void => {
    write(`${JSON.stringify({ event, temporalNamespace, temporalTaskQueue, ...named })}\n`);
  };
  return {
    recorded: ({ firstRunId, seenRunStartedAtEpochMs }) => {
      line("engineRecorded", { firstRunId, runStartedAt: new Date(seenRunStartedAtEpochMs).toISOString() });
    },
    other: ({ firstRunId }, metFirstRunId) => { line("engineOther", { knownFirstRunId: firstRunId, metFirstRunId }); },
  };
}

/** How often one question looks again because another one wrote meanwhile. */
const looksAtMost = 3;

/**
 * Tells whether Temporal still shows the engine that the store belongs to. That is the first one met once the engine has
 * registered a version of the store; until then the store follows the engine it meets, so that a first start with a wrong
 * address is mended by correcting it. A copy of Temporal's database shows the same engine and cannot be told from it, except
 * where it is seen to be older.
 */
export class EnginePopulationService {
  /** The first Run of the other engine that was told last, `null` once the known one was found again. */
  #otherTold: string | null = null;

  constructor(private readonly options: EnginePopulationServiceOptions) {}

  /** The engine the store belongs to by the last look, without another one. */
  async known(): Promise<KnownEnginePopulation | null> {
    return (await this.options.repository.read()).known;
  }

  look(): Promise<EnginePopulationFinding> {
    return this.#look(false);
  }

  /**
   * To be called between the engine's registration of a version and its record in the store: the first record ties the store
   * to the engine it holds, which must be the one that took the version and not one met before the address was corrected. If
   * that engine cannot be asked, none is held and the next look takes the one it meets. `null` where the store is tied already.
   */
  async follow(): Promise<EnginePopulationFinding | null> {
    return await this.options.hasRegisteredVersion() ? null : await this.#look(true);
  }

  async #look(forgetsUnanswered: boolean): Promise<EnginePopulationFinding> {
    const { repository, engine, hasRegisteredVersion, recorded } = this.options;
    for (let looks = 1; ; looks += 1) {
      // The store is read before Temporal is asked and written only if it did not change since: of two looks at the same
      // time, the slower one could else take the state the faster one saw for a newer one than its own, and a sound Temporal for an older.
      const { revision, known, nowEpochMs } = await repository.read();
      const bound = await hasRegisteredVersion();
      let sighting: EngineSightingReading;
      try {
        sighting = await engine.sighting();
      } catch (error: unknown) {
        // The time 0 leaves a look due at once.
        if (forgetsUnanswered && !bound && !await repository.replace(revision, null, 0) && looks < looksAtMost) continue;
        return { look: EnginePopulationLook.Unanswered, bound, known: forgetsUnanswered && !bound ? null : known, failure: { error } };
      }
      const found = judged(known, sighting, bound, nowEpochMs);
      const written = await repository.replace(revision, found.known, nowEpochMs);
      if (written && found.known !== null && found.known.firstRunId !== known?.firstRunId) recorded?.(found.known);
      // After the last look the others wrote what they saw, and this answer is as true as theirs.
      if (written || looks === looksAtMost) {
        this.#tellOther(found, sighting);
        return { ...found, bound, failure: null };
      }
    }
  }

  #tellOther({ look, known }: Pick<EnginePopulationFinding, "look" | "known">, sighting: EngineSightingReading): void {
    if (look === EnginePopulationLook.Same) this.#otherTold = null;
    if (look !== EnginePopulationLook.Other || known === null || sighting.kind !== "running" || sighting.firstRunId === this.#otherTold) return;
    this.#otherTold = sighting.firstRunId;
    this.options.other?.(known, sighting.firstRunId);
  }
}

function judged(
  known: KnownEnginePopulation | null, sighting: EngineSightingReading, bound: boolean, nowEpochMs: number,
): Readonly<{ look: EnginePopulationLook; known: KnownEnginePopulation | null }> {
  // Where nothing depends on the engine met before, an address without one is a new beginning and no loss.
  const lost = known === null || !bound ? null : { ...known, sameSinceEpochMs: null };
  switch (sighting.kind) {
    case "absent": return { look: EnginePopulationLook.Absent, known: lost };
    case "ended": return { look: EnginePopulationLook.Ended, known: lost };
    case "running": {
      const seen = { seenRunStartedAtEpochMs: sighting.runStartedMs, seenHistoryLength: sighting.historyLength, seenAtEpochMs: nowEpochMs, olderSinceEpochMs: null };
      if (known?.firstRunId !== sighting.firstRunId) {
        return known !== null && bound
          ? { look: EnginePopulationLook.Other, known: lost }
          : { look: EnginePopulationLook.Same, known: { firstRunId: sighting.firstRunId, recordedAtEpochMs: nowEpochMs, sameSinceEpochMs: nowEpochMs, ...seen } };
      }
      const same = { ...known, sameSinceEpochMs: known.sameSinceEpochMs ?? nowEpochMs };
      const older = sighting.runStartedMs < known.seenRunStartedAtEpochMs ||
        (sighting.runStartedMs === known.seenRunStartedAtEpochMs && sighting.historyLength < known.seenHistoryLength);
      return { look: EnginePopulationLook.Same, known: older ? { ...same, olderSinceEpochMs: known.olderSinceEpochMs ?? nowEpochMs } : { ...same, ...seen } };
    }
  }
}
