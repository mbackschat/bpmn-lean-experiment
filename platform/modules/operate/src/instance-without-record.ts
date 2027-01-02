import { EnginePopulationLook } from "@bpmn-lean/platform-contracts";
import { SharedReading } from "@bpmn-lean/platform-postgresql-runtime/shared-reading";
import { answerOrSilence, silenceLimitMs } from "@bpmn-lean/platform-recovery-runtime";

import { tellsWhatIsGone, willTellWhatIsGone } from "./engine-population.js";
import type { EnginePopulationFinding, EnginePopulationService } from "./engine-population.js";
import type { InstanceSearchEngine } from "./instance-search.js";

/**
 * What the engine tells of an instance that the platform has no record of: `none` where nothing can be open in it, as it never began, is over
 * or is gone, and `running` for one that recovery will take up. `unknown` where nobody can tell, and `tooEarly` where only the hour is missing
 * for which the engine must have been found before the platform believes it.
 */
export type InstanceWithoutRecordAnswer = "none" | "running" | "unknown" | "tooEarly";

/** How many are asked for at a time, as many as one look for lost instances asks (`InstanceSearchService`). */
const askedAtOnce = 10;
/** How many answers are shared at a time. Whoever types addresses gets no more questions out of the platform than these. */
const maximumAnswers = 100;

export type InstanceWithoutRecordOptions = Readonly<{
  engine: Pick<InstanceSearchEngine, "instanceStart">;
  population: Pick<EnginePopulationService, "look">;
  /** Throws `InstanceDeletedError` where the instance ended and its data was deleted. Temporal may still know it, or nobody could tell. */
  refuseDeleted(processInstanceId: string): Promise<void>;
  /** For how long one answer serves all who ask for the same instance. */
  sharedForMs: number;
}>;

/**
 * Asks the engine for an instance that somebody names and that the platform has no record of, since an address may be mistyped as well as
 * newer than the record. That Temporal does not know it says so only where it shows the engine the store belongs to and has for a while,
 * as for an instance with a record (`tellsWhatIsGone`): a wrong address and an emptied server say the same of every instance.
 */
export class InstanceWithoutRecord {
  readonly #options: InstanceWithoutRecordOptions;
  readonly #population: SharedReading<EnginePopulationFinding>;
  readonly #answers = new Map<string, Promise<InstanceWithoutRecordAnswer>>();
  #asking = 0;

  constructor(options: InstanceWithoutRecordOptions) {
    this.#options = options;
    this.#population = new SharedReading(async () => await options.population.look(), options.sharedForMs);
  }

  async ask(processInstanceId: string): Promise<InstanceWithoutRecordAnswer> {
    await this.#options.refuseDeleted(processInstanceId);
    const shared = this.#answers.get(processInstanceId);
    if (shared !== undefined) return await shared;
    if (this.#asking >= askedAtOnce || this.#answers.size >= maximumAnswers) return "unknown";
    const answer = this.#answer(processInstanceId);
    this.#answers.set(processInstanceId, answer);
    this.#asking += 1;
    try {
      const told = await answer;
      setTimeout(() => { this.#answers.delete(processInstanceId); }, this.#options.sharedForMs).unref();
      return told;
    } catch (error: unknown) {
      this.#answers.delete(processInstanceId);
      throw error;
    } finally {
      this.#asking -= 1;
    }
  }

  async #answer(processInstanceId: string): Promise<InstanceWithoutRecordAnswer> {
    const start = await answerOrSilence(async () => await this.#options.engine.instanceStart(processInstanceId, false, Date.now() + silenceLimitMs));
    switch (start?.status) {
      case "committed":
        return start.ended ? "none" : "running";
      case "notCommitted":
        return "none";
      case "missing": {
        // Looked at after that answer, for all who wait for one at a time, since a look writes a row.
        const found = await answerOrSilence(async () => await this.#population.renew());
        if (found === null || found.look !== EnginePopulationLook.Same || found.known === null) return "unknown";
        if (tellsWhatIsGone(found.known, found.known.firstRunId, found.known.seenAtEpochMs)) return "none";
        return willTellWhatIsGone(found.known) ? "tooEarly" : "unknown";
      }
      case "undecided":
      case "otherInstance":
      case undefined:
        return "unknown";
    }
  }
}
