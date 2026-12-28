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
}>;

/** How often one question looks again because another one wrote meanwhile. */
const looksAtMost = 3;

/**
 * Tells whether Temporal still shows the engine that the store belongs to. That is the first one met once the engine has
 * registered a version of the store; until then the store follows the engine it meets, so that a first start with a wrong
 * address is mended by correcting it. A copy of Temporal's database shows the same engine and cannot be told from it, except
 * where it is seen to be older.
 */
export class EnginePopulationService {
  constructor(private readonly options: EnginePopulationServiceOptions) {}

  async look(): Promise<EnginePopulationFinding> {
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
        return { look: EnginePopulationLook.Unanswered, known, failure: { error } };
      }
      const found = judged(known, sighting, bound, nowEpochMs);
      if (await repository.replace(revision, found.known, nowEpochMs)) {
        if (found.known !== null && found.known.firstRunId !== known?.firstRunId) recorded?.(found.known);
        return { ...found, failure: null };
      }
      // The others wrote what they saw, and this answer is as true as theirs.
      if (looks === looksAtMost) return { ...found, failure: null };
    }
  }
}

function judged(
  known: KnownEnginePopulation | null, sighting: EngineSightingReading, bound: boolean, nowEpochMs: number,
): Readonly<{ look: EnginePopulationLook; known: KnownEnginePopulation | null }> {
  const lost = known === null ? null : { ...known, sameSinceEpochMs: null };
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
