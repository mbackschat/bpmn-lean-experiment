import type { RecoveryCause } from "./recovery-contracts.js";
import { pause } from "./request-pace.js";

/** Stands for the mark of an instance that one look found with two different ones, as of two Runs. Nobody can tell which is the newer. */
export const severalMarks = "several";

/** One instance as the engine's list showed it: its mark, `null` where the list shows none, and when that page was asked for. */
export type ListedInstance = Readonly<{ processInstanceId: string; mark: string | null; listedAtEpochMs: number }>;

/** The whole list of the running instances by their identities. No other look is due before `restsUntilEpochMs`. */
export type WholeLook = Readonly<{ beganAtEpochMs: number; endedAtEpochMs: number; restsUntilEpochMs: number; listed: ReadonlyMap<string, ListedInstance> }>;

/** One page of a look that began at `beganAtEpochMs`, as it was there at `endedAtEpochMs`. */
export type ListedPage = Readonly<{ beganAtEpochMs: number; endedAtEpochMs: number; listed: readonly ListedInstance[] }>;

/** A whole look that is being stored, in parts of which each is short, however many instances there are. */
export interface LookBeingStored {
  /** Stores the next part and says whether that was the last one. After a failure the next call stores the same part. */
  next(): Promise<boolean>;
  /** Whether the look counts by now. It never will if another one was stored since the one it came after. */
  readonly isStored: boolean;
}

export interface InstanceLookRepository {
  /** When the last whole look began, `null` before the first, and what time it is, both by the clock of the store. */
  read(): Promise<Readonly<{ beganAtEpochMs: number | null; nowEpochMs: number }>>;
  /** Stores what one page tells of its own instances; `after` is when the last whole look had begun. */
  writePage(after: number | null, page: ListedPage): Promise<void>;
  /** Begins to store a whole look, which came after the one that began at `after`; `sinceMs` tells how long ago its last page came. */
  store(after: number | null, look: WholeLook, sinceMs: () => number): LookBeingStored;
}

export type InstanceLookOptions = Readonly<{
  repository: InstanceLookRepository;
  /**
   * One page of the engine's list of running instances, the first with `null`. A failure is thrown, also where no answer came by
   * `endsEpochMs`. It sends one request and repeats none, or the time of its repeats would count as that of the page.
   */
  listRunning: (page: string | null, endsEpochMs: number) => Promise<Readonly<{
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

/** The age that a server permits unless it is set otherwise; this Worker does not know that setting. */
const permittedAgeMs = 30_000;

/**
 * After a look the list is left alone for four times as long as its pages took, so that looks fill a fifth of the time. Where a look and
 * its rest would then take longer than half of the permitted age, the rest ends there, but it is never shorter than its pages took: looks fill half of the
 * time at most. What moves on shows only with the next look at its page, and the engine writes its steps into the same store.
 */
const [restForEachMs, cycleMs] = [4, permittedAgeMs / 2];

/** So long before its attempt ends a page is given up, or it would be there and no time left to store it. */
const storesWithinMs = 1_000;

/** The pauses after requests in a row that Temporal had no room for; the last one holds on. Its limits are for one second each. */
const refusalPausesMs = [1_000, 2_000, 4_000] as const;

/**
 * How often in a row one page, or one part of storing the look, may fail before the look begins anew: the place in the list may be one that
 * Temporal no longer knows, and while a look cannot be stored the pages of the next one tell at least what is new.
 */
const maximumPageFailures = 5;

type LookUnderWay = {
  /** The last whole look when this one began. Once there is another, this one is of no use. */
  readonly after: number | null;
  /** When the first page that counts was asked for, so that a list which Temporal refuses for long does not make a look old; until then, when the look was made. */
  began: Readonly<{ atEpochMs: number; atMonotonicMs: number }>;
  readonly listed: Map<string, ListedInstance>;
  /** The page to be asked for next, as an object of its own: an answer counts only for the place it was asked for. */
  place: Readonly<{ page: string | null }>;
  /** Only of the pages that came: a page that Temporal refuses is no reason to leave its list alone for longer. */
  pagesTookMs: number;
  slowestPageMs: number;
  failures: number;
  refusals: number;
  /** Once all pages are there. They are kept until the look is stored, or one failure would cost all of them. */
  whole: Readonly<{ stored: LookBeingStored; cameAtMs: number; tookMs: number; restMs: number }> | null;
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
 *
 * With very many instances a look is stored over several attempts, too. However old it is by then, it says only what was so when its pages
 * were asked for, and the next one is due at once. What waits here is lost with the process, and another look begins; what the
 * pages and the parts of it told stays.
 */
export class InstanceLookService {
  #underWay: LookUnderWay | null = null;

  constructor(private readonly options: InstanceLookOptions) {}

  /** Begins pages of the look, and parts of storing it once it is whole, until half of the attempt's time is over. */
  async step(deadlineEpochMs: number): Promise<RecoveryCause> {
    const { repository, listRunning, turn = async () => true, isRefusal = () => false, monotonicMs = () => performance.now(), delay = pause } = this.options;
    const { beganAtEpochMs: after, nowEpochMs } = await repository.read();
    // Once the look counts it is itself the last whole one, and what is left to do for it goes on.
    if (this.#underWay === null || (this.#underWay.after !== after && this.#underWay.whole?.stored.isStored !== true)) {
      this.#underWay = {
        after, began: { atEpochMs: nowEpochMs, atMonotonicMs: monotonicMs() }, listed: new Map(), place: { page: null }, pagesTookMs: 0, slowestPageMs: 0, failures: 0, refusals: 0, whole: null,
      };
    }
    const look = this.#underWay;
    const sendBeforeEpochMs = Date.now() + Math.max(0, (deadlineEpochMs - Date.now()) / 2);
    // A slow page that was begun in time is worth more than one that is cut off and asked for anew.
    const endsEpochMs = Math.max(sendBeforeEpochMs, deadlineEpochMs - storesWithinMs);
    while (Date.now() < sendBeforeEpochMs) {
      if (look.whole !== null) {
        const { stored, cameAtMs, tookMs, restMs } = look.whole;
        const counted = stored.isStored;
        let isOver;
        try {
          isOver = await stored.next();
        } catch (error: unknown) {
          if (this.#underWay === look) this.#countFailure(look);
          return { error };
        }
        if (this.#underWay !== look) return null;
        look.failures = 0;
        // Until the next one counts an instance at rest is as fresh as its page of this look, whatever is left to do for it.
        if (!counted && (stored.isStored || isOver) && tookMs + Math.max(restMs, monotonicMs() - cameAtMs) + look.slowestPageMs > permittedAgeMs) this.options.reportSlowLook?.();
        if (!isOver) continue;
        this.#underWay = null;
        return null;
      }
      const { place } = look;
      // An attempt that ran out may have gone on beside this one and been faster with the page.
      const isPassed = (): boolean => this.#underWay !== look || look.place !== place || look.whole !== null;
      if (!await turn(sendBeforeEpochMs) || isPassed()) return null;
      const askedAtMs = monotonicMs();
      // The look itself changes only once the page is stored: an attempt that ran out, or one whose page cannot be stored, leaves nothing in it.
      const askedAt = { atEpochMs: look.began.atEpochMs + Math.floor(askedAtMs - look.began.atMonotonicMs), atMonotonicMs: askedAtMs };
      const began = place.page === null ? askedAt : look.began;
      let page;
      try {
        page = await listRunning(place.page, endsEpochMs);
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
      const shown = new Map<string, ListedInstance>();
      for (const { processInstanceId, mark } of page.instances) {
        const other = shown.get(processInstanceId) ?? look.listed.get(processInstanceId);
        shown.set(processInstanceId, { processInstanceId, mark: other === undefined || other.mark === mark ? mark : severalMarks, listedAtEpochMs: askedAt.atEpochMs });
      }
      const told: ListedPage = { beganAtEpochMs: began.atEpochMs, endedAtEpochMs: began.atEpochMs + Math.ceil(cameAtMs - began.atMonotonicMs), listed: [...shown.values()] };
      await repository.writePage(after, told);
      if (isPassed()) return null;
      look.began = began;
      for (const [id, instance] of shown) look.listed.set(id, instance);
      look.pagesTookMs += cameAtMs - askedAtMs;
      look.slowestPageMs = Math.max(look.slowestPageMs, cameAtMs - askedAtMs);
      [look.failures, look.refusals] = [0, 0];
      if (page.next === null) {
        const tookMs = told.endedAtEpochMs - told.beganAtEpochMs;
        const restMs = this.#restMs(look, tookMs);
        const whole = { ...told, restsUntilEpochMs: told.endedAtEpochMs + restMs, listed: look.listed };
        look.whole = { stored: repository.store(after, whole, () => Math.ceil(monotonicMs() - cameAtMs)), cameAtMs, tookMs, restMs };
        continue;
      }
      look.place = { page: page.next };
    }
    return null;
  }

  #restMs({ pagesTookMs }: LookUnderWay, tookMs: number): number {
    return Math.max(this.options.everyMs, Math.ceil(pagesTookMs), Math.ceil(Math.min(pagesTookMs * restForEachMs, cycleMs - tookMs)));
  }

  #countFailure(look: LookUnderWay): void {
    look.failures += 1;
    if (look.failures >= maximumPageFailures) this.#underWay = null;
  }
}
