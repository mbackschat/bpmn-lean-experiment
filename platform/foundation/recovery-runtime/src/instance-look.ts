import type { RecoveryCause } from "./recovery-contracts.js";

/** Stands for the mark of an instance that one look found with two different ones, as of two Runs. Nobody can tell which is the newer. */
export const severalMarks = "several";

/** One instance as the engine's list showed it: its mark, `null` where the list shows none, and when that page was asked for. */
export type ListedInstance = Readonly<{ processInstanceId: string; mark: string | null; listedAtEpochMs: number }>;

/** The whole list of the running instances. An instance is in it once, and no other look is due before `restsUntilEpochMs`. */
export type WholeLook = Readonly<{ beganAtEpochMs: number; endedAtEpochMs: number; restsUntilEpochMs: number; listed: readonly ListedInstance[] }>;

export interface InstanceLookRepository {
  /** When the last whole look began, `null` before the first, and what time it is, both by the clock of the store. */
  read(): Promise<Readonly<{ beganAtEpochMs: number | null; nowEpochMs: number }>>;
  /** Stores a whole look, unless another one was stored since the one that began at `after`; says whether it did. */
  write(after: number | null, look: WholeLook): Promise<boolean>;
}

export type InstanceLookOptions = Readonly<{
  repository: InstanceLookRepository;
  /** One page of the engine's list of running instances, the first with `null`. A failure is thrown, and nothing is sent from `sendBeforeEpochMs` on. */
  listRunning: (page: string | null, sendBeforeEpochMs: number) => Promise<Readonly<{
    instances: readonly Readonly<{ processInstanceId: string; mark: string | null }>[]; next: string | null;
  }>>;
  /** The shortest pause between two looks. */
  everyMs: number;
  /** Told after each whole look so slow that instances at rest grow older than permitted before the next one is stored. */
  reportSlowLook?: () => void;
  /** A clock that nobody sets, by default the one of the process. */
  monotonicMs?: () => number;
}>;

/** After a look the list is left alone for four times as long as its pages took, so that looks never fill more than a fifth of the time. */
const restForEachMs = 4;

/**
 * From the beginning of a look until the next one is stored it takes the pages of both and the pause between them, six times the pages of one.
 * So this is a sixth of the 30 seconds that a server permits unless it is set otherwise; this Worker does not know that setting.
 */
const slowLookMs = 5_000;

/** How often in a row one page may fail before the look begins anew: the place in the list may be one that Temporal no longer knows. */
const maximumPageFailures = 5;

type LookUnderWay = {
  /** The last whole look when this one began. Once there is another, this one is of no use. */
  readonly after: number | null;
  readonly beganAtEpochMs: number;
  readonly beganAtMonotonicMs: number;
  readonly listed: Map<string, ListedInstance>;
  /** The page to be asked for next, as an object of its own: an answer counts only for the place it was asked for. */
  place: Readonly<{ page: string | null }>;
  pagesTookMs: number;
  failures: number;
};

/**
 * Reads the engine's list of running instances again and again, a whole one each time, which says of thousands of instances at
 * once whether they moved on. It takes no Worker of the engine.
 *
 * A look may take longer than one attempt, so its pages wait here for the next one, and another recovery Worker begins a look of its
 * own. The one that is through first is stored. A page that fails is asked for again, so that a list which Temporal refuses now and then
 * comes to its end all the same.
 */
export class InstanceLookService {
  #underWay: LookUnderWay | null = null;

  constructor(private readonly options: InstanceLookOptions) {}

  /** Goes on with the look until half of the attempt's time is over, and stores it once it is whole. */
  async step(deadlineEpochMs: number): Promise<RecoveryCause> {
    const { repository, listRunning, monotonicMs = () => performance.now() } = this.options;
    const { beganAtEpochMs: after, nowEpochMs } = await repository.read();
    if (this.#underWay === null || this.#underWay.after !== after) {
      this.#underWay = {
        after, beganAtEpochMs: nowEpochMs, beganAtMonotonicMs: monotonicMs(), listed: new Map(), place: { page: null }, pagesTookMs: 0, failures: 0,
      };
    }
    const look = this.#underWay;
    const sendBeforeEpochMs = Date.now() + Math.max(0, (deadlineEpochMs - Date.now()) / 2);
    while (Date.now() < sendBeforeEpochMs) {
      const { place } = look;
      const askedAtMs = monotonicMs();
      const listedAtEpochMs = look.beganAtEpochMs + Math.floor(askedAtMs - look.beganAtMonotonicMs);
      let page;
      try {
        page = await listRunning(place.page, sendBeforeEpochMs);
      } catch (error: unknown) {
        if (this.#underWay === look && look.place === place) this.#countFailure(look, monotonicMs() - askedAtMs);
        return { error };
      }
      // An attempt that ran out may have gone on beside this one and been faster with the page.
      if (this.#underWay !== look || look.place !== place) return null;
      look.pagesTookMs += monotonicMs() - askedAtMs;
      look.failures = 0;
      // An instance may come twice, as when it shifts to a later page, or goes into another Run and the list still has the one before.
      for (const { processInstanceId, mark } of page.instances) {
        const other = look.listed.get(processInstanceId);
        look.listed.set(processInstanceId, { processInstanceId, mark: other === undefined || other.mark === mark ? mark : severalMarks, listedAtEpochMs });
      }
      if (page.next === null) {
        this.#underWay = null;
        await repository.write(after, this.#whole(look, monotonicMs()));
        if (look.pagesTookMs > slowLookMs) this.options.reportSlowLook?.();
        return null;
      }
      look.place = { page: page.next };
    }
    return null;
  }

  #whole({ beganAtEpochMs, beganAtMonotonicMs, pagesTookMs, listed }: LookUnderWay, endedAtMonotonicMs: number): WholeLook {
    const endedAtEpochMs = beganAtEpochMs + Math.ceil(endedAtMonotonicMs - beganAtMonotonicMs);
    const restMs = Math.max(this.options.everyMs, Math.ceil(pagesTookMs * restForEachMs));
    return { beganAtEpochMs, endedAtEpochMs, restsUntilEpochMs: endedAtEpochMs + restMs, listed: [...listed.values()] };
  }

  #countFailure(look: LookUnderWay, tookMs: number): void {
    look.pagesTookMs += tookMs;
    look.failures += 1;
    if (look.failures >= maximumPageFailures) this.#underWay = null;
  }
}
