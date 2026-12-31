import type { RecoveryCause } from "./recovery-contracts.js";
import { pause } from "./request-pace.js";

/** Stands for the mark of an instance that one look found with two different ones, as of two Runs. Nobody can tell which is the newer. */
export const severalMarks = "several";

/** One instance as the engine's list showed it: its mark, `null` where the list shows none, and when that page was asked for. */
export type ListedInstance = Readonly<{ processInstanceId: string; mark: string | null; listedAtEpochMs: number }>;

/** The whole list of the running instances. An instance is in it once, and no other look is due before `restsUntilEpochMs`. */
export type WholeLook = Readonly<{ beganAtEpochMs: number; endedAtEpochMs: number; restsUntilEpochMs: number; listed: readonly ListedInstance[] }>;

/** One page of a look that began at `beganAtEpochMs`, as it was there at `endedAtEpochMs`. */
export type ListedPage = Readonly<{ beganAtEpochMs: number; endedAtEpochMs: number; listed: readonly ListedInstance[] }>;

export interface InstanceLookRepository {
  /** When the last whole look began, `null` before the first, and what time it is, both by the clock of the store. */
  read(): Promise<Readonly<{ beganAtEpochMs: number | null; nowEpochMs: number }>>;
  /** Stores what one page tells of its own instances; `after` is when the last whole look had begun. */
  writePage(after: number | null, page: ListedPage): Promise<void>;
  /** Stores a whole look, unless another one was stored since the one that began at `after`; says whether it did. */
  write(after: number | null, look: WholeLook): Promise<boolean>;
}

export type InstanceLookOptions = Readonly<{
  repository: InstanceLookRepository;
  /**
   * One page of the engine's list of running instances, the first with `null`. A failure is thrown, and nothing is sent from
   * `sendBeforeEpochMs` on. It sends one request and repeats none, or the time of its repeats would count as that of the page.
   */
  listRunning: (page: string | null, sendBeforeEpochMs: number) => Promise<Readonly<{
    instances: readonly Readonly<{ processInstanceId: string; mark: string | null }>[]; next: string | null;
  }>>;
  /** Waits until this process may send another such request; `false` where that would be at `beforeEpochMs` or later. */
  turn?: (beforeEpochMs: number) => Promise<boolean>;
  /** Whether Temporal only had no room for the request at that moment, as beyond its limit of list requests a second. */
  isRefusal?: (error: unknown) => boolean;
  /** The shortest pause between two looks. */
  everyMs: number;
  /** Told after each whole look so slow that instances at rest grow older than permitted before their page comes again. */
  reportSlowLook?: () => void;
  /** A clock that nobody sets, by default the one of the process. */
  monotonicMs?: () => number;
  delay?: (ms: number) => Promise<void>;
}>;

/** After a look the list is left alone for four times as long as its pages took, so that looks never fill more than a fifth of the time. */
const restForEachMs = 4;

/** The age that a server permits unless it is set otherwise; this Worker does not know that setting. */
const permittedAgeMs = 30_000;

/** The pauses after requests in a row that Temporal had no room for; the last one holds on. Its limits are for one second each. */
const refusalPausesMs = [1_000, 2_000, 4_000] as const;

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
  /** Only of the pages that came: a page that Temporal refuses is no reason to leave its list alone for longer. */
  pagesTookMs: number;
  failures: number;
  refusals: number;
};

/**
 * Reads the engine's list of running instances again and again, a whole one each time, which says of thousands of instances at
 * once whether they moved on. It takes no Worker of the engine.
 *
 * Each page is stored as soon as it is there, so what is new in it is known at once, and one that fails takes nothing from those before it.
 * Those behind it wait for it, since Temporal tells the place of a page only with the one before. That an instance is gone only a whole look tells.
 *
 * A look may take longer than one attempt, so its place waits here for the next one, and another recovery Worker begins a look of its
 * own. The one that is through first is stored as a whole. A page that fails is asked for again, so that a list which Temporal refuses now
 * and then comes to its end all the same.
 */
export class InstanceLookService {
  #underWay: LookUnderWay | null = null;

  constructor(private readonly options: InstanceLookOptions) {}

  /** Goes on with the look until half of the attempt's time is over, and stores it once it is whole. */
  async step(deadlineEpochMs: number): Promise<RecoveryCause> {
    const { repository, listRunning, turn = async () => true, isRefusal = () => false, monotonicMs = () => performance.now(), delay = pause } = this.options;
    const { beganAtEpochMs: after, nowEpochMs } = await repository.read();
    if (this.#underWay === null || this.#underWay.after !== after) {
      this.#underWay = {
        after, beganAtEpochMs: nowEpochMs, beganAtMonotonicMs: monotonicMs(), listed: new Map(), place: { page: null }, pagesTookMs: 0, failures: 0, refusals: 0,
      };
    }
    const look = this.#underWay;
    const sendBeforeEpochMs = Date.now() + Math.max(0, (deadlineEpochMs - Date.now()) / 2);
    while (Date.now() < sendBeforeEpochMs) {
      const { place } = look;
      // An attempt that ran out may have gone on beside this one and been faster with the page.
      const isPassed = (): boolean => this.#underWay !== look || look.place !== place;
      if (!await turn(sendBeforeEpochMs) || isPassed()) return null;
      const askedAtMs = monotonicMs();
      const listedAtEpochMs = look.beganAtEpochMs + Math.floor(askedAtMs - look.beganAtMonotonicMs);
      let page;
      try {
        page = await listRunning(place.page, sendBeforeEpochMs);
      } catch (error: unknown) {
        if (isPassed()) return { error };
        if (!isRefusal(error)) {
          this.#countFailure(look);
          return { error };
        }
        const pauseMs = refusalPausesMs[Math.min(look.refusals++, refusalPausesMs.length - 1)]!;
        if (Date.now() + pauseMs >= sendBeforeEpochMs) return { error };
        await delay(pauseMs);
        continue;
      }
      if (isPassed()) return null;
      const cameAtMs = monotonicMs();
      // An instance may come twice, as when it shifts to a later page, or goes into another Run and the list still has the one before.
      for (const { processInstanceId, mark } of page.instances) {
        const other = look.listed.get(processInstanceId);
        look.listed.set(processInstanceId, { processInstanceId, mark: other === undefined || other.mark === mark ? mark : severalMarks, listedAtEpochMs });
      }
      const told: ListedPage = {
        beganAtEpochMs: look.beganAtEpochMs, endedAtEpochMs: look.beganAtEpochMs + Math.ceil(cameAtMs - look.beganAtMonotonicMs),
        listed: [...new Set(page.instances.map(({ processInstanceId }) => processInstanceId))].map((id) => look.listed.get(id)!),
      };
      if (page.next !== null) {
        await repository.writePage(after, told);
        if (isPassed()) return null;
      }
      look.pagesTookMs += cameAtMs - askedAtMs;
      [look.failures, look.refusals] = [0, 0];
      if (page.next === null) {
        this.#underWay = null;
        if (!await repository.write(after, { ...told, restsUntilEpochMs: told.endedAtEpochMs + this.#restMs(look), listed: [...look.listed.values()] })) await repository.writePage(after, told);
        if (told.endedAtEpochMs + this.#restMs(look) - look.beganAtEpochMs > permittedAgeMs) this.options.reportSlowLook?.();
        return null;
      }
      look.place = { page: page.next };
    }
    return null;
  }

  #restMs({ pagesTookMs }: LookUnderWay): number {
    return Math.max(this.options.everyMs, Math.ceil(pagesTookMs * restForEachMs));
  }

  #countFailure(look: LookUnderWay): void {
    look.failures += 1;
    if (look.failures >= maximumPageFailures) this.#underWay = null;
  }
}
