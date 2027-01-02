import { longestFamilyPauseMs, recoveryBackoffMs } from "./recovery-backoff.js";
import type { RecoveryCause, RecoveryLease, RecoveryLeaseStore, RecoveryShares } from "./recovery-contracts.js";
import { RecoveryPlaces } from "./recovery-places.js";
import type { AttemptUnderWay, PlaceGroup } from "./recovery-places.js";
import { RecoveryQueue } from "./recovery-queue.js";
import type { RecoveryQueueOptions } from "./recovery-queue.js";
import { keyText } from "./recovery-values.js";

/** Of so many claims one is for an item that somebody asks for and one for the lists beside the news, as either kind alone could fill all places for good. */
const claimsInRound = 4;
const turns = { ofWished: 0, ofOthers: 2 };

/** How old a page that was the whole list may get before it is asked for again although some of it is left: what is new is not in it. */
const refreshAfterMs = 500;

/** How long a claim waits for a list. One by its indexes takes a few milliseconds; while one takes longer the other lists go on. */
const patienceMs = 100;

/** One of so many attempts that are allowed may be for an item that had no answer last time, or such items would fill a small number for good. */
const attemptsForEachUnsettled = 4;

export type ShareClaimOptions = RecoveryQueueOptions & Readonly<{
  concurrency: number;
  pollingDelayMs: number;
  retryDelayMs: number;
  reportFailure: (error: unknown) => void;
  /** Called after each failure of a list or of a claim from it. */
  onFailure: () => Promise<void>;
}>;

/** An item that was leased, with what its attempt holds until it ends. */
export type ShareClaim = Readonly<{ lease: RecoveryLease; attempt: AttemptUnderWay }>;

/** Why no item was leased: all places are taken, or none was due. */
export enum NoClaim {
  NoRoom = "noRoom",
  NothingDue = "nothingDue",
}

/**
 * Takes the next item for a loop that shares its places (`RecoveryShares`). Each list has its own page and its own pause after a failure, so
 * that one that fails holds up no other.
 */
export class RecoveryShareClaims {
  readonly places: RecoveryPlaces;
  readonly #store: RecoveryLeaseStore;
  readonly #options: ShareClaimOptions;
  readonly #shares: RecoveryShares;
  readonly #ordinary: PlaceGroup;
  readonly #beside: PlaceGroup = { places: 1 };
  readonly #news: SharedList;
  readonly #unsettled: SharedList;
  readonly #others: readonly Readonly<{ list: SharedList; places: number }>[];
  readonly #wished: ListLook<readonly Uint8Array[]>;
  readonly #atRest: ListLook<readonly Uint8Array[]>;
  /** How many claims were made in the ordinary places. */
  #claims = 0;
  #turnOfOthers = 0;
  /** The items still asked for after a reading, as text, with the time of it, the one read last at the end. */
  #askedAgain: ReadonlyMap<string, number> = new Map();
  #lastTaken = "";

  constructor(store: RecoveryLeaseStore, options: ShareClaimOptions, shares: RecoveryShares) {
    this.#store = store;
    this.#options = options;
    this.#shares = shares;
    this.places = new RecoveryPlaces(shares.attemptsAtMost);
    this.#ordinary = { places: options.concurrency };
    const listOf = (list: RecoveryShares["listNews"]) => new SharedList(store, options, list, shares.pageSize);
    this.#news = listOf(shares.listNews);
    this.#unsettled = listOf(shares.listUnsettled);
    this.#others = shares.listOthers.map(({ list, places }) => ({ list: listOf(list), places }));
    this.#wished = new ListLook(options);
    this.#atRest = new ListLook(options);
  }

  /** Why a list cannot be read or taken from at the moment, `null` where all can. A failed look for what is asked for or at rest is reported only. */
  get failure(): RecoveryCause {
    return [this.#news, this.#unsettled, ...this.#others.map(({ list }) => list)].map(({ failure }) => failure).find((failure) => failure !== null) ?? null;
  }

  /** Leases the next item. */
  async next(): Promise<ShareClaim | NoClaim> {
    const allowed = Math.max(1, Math.floor(this.#shares.attemptsAtMost / attemptsForEachUnsettled));
    if (this.places.underWayOf(this.#unsettled) < allowed && this.places.hasRoom(this.#beside, performance.now())) {
      const claimed = this.#begin(this.#beside, this.#unsettled, await this.#unsettled.claim());
      if (claimed !== null) return claimed;
    }
    if (!this.places.hasRoom(this.#ordinary, performance.now())) return NoClaim.NoRoom;
    const turn = this.#claims % claimsInRound;
    const claimed = (turn === turns.ofWished ? await this.#claimWished(true) : null)
      ?? (turn === turns.ofOthers ? await this.#claimOther(true) : null)
      ?? await this.#claimNews()
      ?? (turn === turns.ofWished ? null : await this.#claimWished(false))
      ?? await this.#claimOther(true)
      ?? await this.#claimOther(false)
      ?? await this.#claimAtRest();
    if (claimed === null) return NoClaim.NothingDue;
    this.#claims += 1;
    this.#lastTaken = keyText(claimed.lease.itemKey);
    return claimed;
  }

  async #claimNews(): Promise<ShareClaim | null> {
    const isLatest = this.places.inPlace(latest, performance.now()) < Math.floor(this.#options.concurrency / 2);
    return this.#begin(this.#ordinary, isLatest ? latest : this.#news, await this.#news.claim(isLatest));
  }

  /** From the lists beside the news in turns, from each only as many as it has places for if `isBounded`. */
  async #claimOther(isBounded: boolean): Promise<ShareClaim | null> {
    for (let index = 0; index < this.#others.length; index += 1) {
      const place = (this.#turnOfOthers + index) % this.#others.length;
      const { list, places } = this.#others[place]!;
      if (isBounded && this.places.inPlace(list, performance.now()) >= places) continue;
      const claimed = this.#begin(this.#ordinary, list, await list.claim());
      if (claimed === null) continue;
      this.#turnOfOthers = (place + 1) % this.#others.length;
      return claimed;
    }
    return null;
  }

  /**
   * Leases an item that is asked for now, as whoever asks waits for the answer.
   *
   * One reading may not be all that an item asked for needs, as a long history is read in parts. So it may have several turns, but never two
   * claims in a row. Out of its turn it comes only after a pause: where nothing else is due, an instance that moves on faster than it is
   * read would otherwise be asked without one. A reading that was not enough leaves no trace in the lease, so the loop itself remembers
   * whose turn it was, or the item asked for first would take every turn for as long as it is asked for.
   */
  async #claimWished(isTurn: boolean): Promise<ShareClaim | null> {
    const lease = await this.#claimNamed(this.#wished, this.#shares.listWished, async (keys) => {
      const wished = new Set(keys.map(keyText));
      this.#askedAgain = new Map([...this.#askedAgain].filter(([key]) => wished.has(key)));
      const readBefore = [...this.#askedAgain.keys()];
      const turn = (key: Uint8Array) => readBefore.indexOf(keyText(key));
      const mayCome = (key: string) => performance.now() - (this.#askedAgain.get(key) ?? -Infinity) >= this.#options.pollingDelayMs || (isTurn && key !== this.#lastTaken);
      const next = keys.filter((key) => mayCome(keyText(key))).toSorted((left, right) => turn(left) - turn(right));
      return next.length === 0 ? null : await (await RecoveryQueue.openAsked(this.#store, this.#options, next)).claimUntried();
    });
    if (lease === null) return null;
    const key = keyText(lease.itemKey);
    this.#askedAgain = new Map([...[...this.#askedAgain].filter(([other]) => other !== key), [key, performance.now()]]);
    return this.#begin(this.#ordinary, this.#wished, lease);
  }

  async #claimAtRest(): Promise<ShareClaim | null> {
    return this.#begin(this.#ordinary, this.#atRest, await this.#claimNamed(this.#atRest, this.#shares.listAtRest, async (keys) => {
      if (keys.length === 0) return null;
      const queue = await RecoveryQueue.openAsked(this.#store, this.#options, keys);
      return await queue.claimUntried() ?? await queue.claim();
    }));
  }

  /** Takes one of the items that a list names, which is then asked anew for the next one. */
  async #claimNamed(look: ListLook<readonly Uint8Array[]>, list: RecoveryShares["listWished"], claim: (keys: readonly Uint8Array[]) => Promise<RecoveryLease | null>): Promise<RecoveryLease | null> {
    const found = await look.find(list);
    if (found === null) return null;
    try {
      const lease = await claim(found.value);
      look.worked();
      return lease;
    } catch (error: unknown) {
      await look.failed(error);
      return null;
    }
  }

  /** Waits for the looks that are under way, so that none goes on once the loop has ended. */
  async ended(): Promise<void> {
    for (const list of [this.#news, this.#unsettled, ...this.#others.map(({ list: other }) => other), this.#wished, this.#atRest]) await list.ended();
  }

  #begin(group: PlaceGroup, kind: unknown, lease: RecoveryLease | null): ShareClaim | null {
    return lease === null ? null : { lease, attempt: this.places.begin(group, kind, performance.now()) };
  }
}

/** What the claims for the news that became due last are counted under. */
const latest = Symbol("the latest news");

/**
 * One list as it is looked at. A look that is slow or fails keeps only its own list waiting: whoever takes items waits for it briefly and then goes on, and
 * what it found is there for a later call. After a failure comes a pause, which grows while the list goes on to fail.
 */
class ListLook<Found> {
  failure: RecoveryCause = null;
  #inARow = 0;
  #againAtMs = -Infinity;
  #underWay: Promise<void> | null = null;
  #found: { value: Found } | null = null;

  constructor(private readonly options: Pick<ShareClaimOptions, "retryDelayMs" | "reportFailure" | "onFailure">) {}

  /** Whether a look was begun whose result nobody has taken. */
  get isOpen(): boolean {
    return this.#underWay !== null || this.#found !== null;
  }

  /** What the list has now, `null` where nobody knows yet. */
  async find(look: () => Promise<Found>): Promise<{ value: Found } | null> {
    if (!this.isOpen) {
      if (performance.now() < this.#againAtMs) return null;
      this.#underWay = look().then((value) => { this.#found = { value }; }, async (error: unknown) => { await this.failed(error); }).finally(() => { this.#underWay = null; });
      await atMost(this.#underWay, patienceMs);
    }
    const found = this.#found;
    this.#found = null;
    return found;
  }

  /** Notes that the list was read and an item taken from it, or that it had none. */
  worked(): void {
    [this.failure, this.#inARow] = [null, 0];
  }

  async failed(error: unknown): Promise<void> {
    this.#inARow += 1;
    this.failure = { error };
    this.#againAtMs = performance.now() + recoveryBackoffMs(this.options.retryDelayMs, this.#inARow, longestFamilyPauseMs);
    this.options.reportFailure(error);
    await this.options.onFailure();
  }

  async ended(): Promise<void> {
    await this.#underWay;
  }
}

async function atMost(work: Promise<void>, ms: number): Promise<void> {
  let timer: ReturnType<typeof setTimeout> | undefined;
  await Promise.race([work, new Promise<void>((resolve) => { timer = setTimeout(resolve, ms); })]);
  clearTimeout(timer);
}

type Page = Readonly<{ queue: RecoveryQueue | null; isFull: boolean }>;

/** The items of one list: a page of it, which is asked for again once it is used up or old. */
class SharedList {
  readonly #look: ListLook<Page>;
  #page: Page = { queue: null, isFull: false };
  #listedAtMs = -Infinity;
  /** Whether any item of the page was taken. */
  #gave = false;

  constructor(
    private readonly store: RecoveryLeaseStore,
    private readonly options: ShareClaimOptions,
    private readonly list: RecoveryShares["listNews"],
    private readonly pageSize: number,
  ) {
    this.#look = new ListLook(options);
  }

  get failure(): RecoveryCause {
    return this.#look.failure;
  }

  async claim(isLatest = false): Promise<RecoveryLease | null> {
    // A full page that is used up is followed by the next one at once.
    return await this.#claimFromPage(isLatest) ?? (this.#isToBeAskedFor() ? await this.#claimFromPage(isLatest) : null);
  }

  async #claimFromPage(isLatest: boolean): Promise<RecoveryLease | null> {
    if (this.#look.isOpen || this.#isToBeAskedFor()) {
      const found = await this.#look.find(async () => await this.#read());
      if (found !== null) [this.#page, this.#gave] = [found.value, false];
    }
    const { queue } = this.#page;
    if (queue === null) return null;
    try {
      const lease = await (isLatest ? queue.claimLatest() : queue.claim());
      this.#look.worked();
      if (lease === null) this.#page = { ...this.#page, queue: null };
      else this.#gave = true;
      return lease;
    } catch (error: unknown) {
      this.#page = { queue: null, isFull: false };
      await this.#look.failed(error);
      return null;
    }
  }

  async ended(): Promise<void> {
    await this.#look.ended();
  }

  async #read(): Promise<Page> {
    this.#listedAtMs = performance.now();
    const keys = await this.list();
    if (keys.length === 0) this.#look.worked();
    return { queue: keys.length === 0 ? null : await RecoveryQueue.open(this.store, this.options, keys), isFull: keys.length >= this.pageSize };
  }

  /** A full page is used up first, as the next one goes on behind it. One that gave nothing is no reason to ask again at once. */
  #isToBeAskedFor(): boolean {
    const ageMs = performance.now() - this.#listedAtMs;
    const { queue, isFull } = this.#page;
    return queue === null ? (isFull && this.#gave) || ageMs >= this.options.pollingDelayMs : !isFull && ageMs >= refreshAfterMs;
  }
}
