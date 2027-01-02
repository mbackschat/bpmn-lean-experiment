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

/**
 * How long a claim waits for a list of which nothing is left: one by its indexes takes a few milliseconds, and while one takes longer the
 * others go on. Where another list has items at hand the wait is shorter, or six lists that are all slow, as beside a backup, would leave no
 * time for the claims.
 */
const patienceMs = { atRest: 100, whileOthersWait: 20 };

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
  #wasLatest = false;
  #wasUnsettled = false;
  /** The items under way, as text. */
  readonly #underWay = new Set<string>();
  /** The items still asked for after a reading, as text, with the time of it, the one read last at the end. */
  #askedAgain: ReadonlyMap<string, number> = new Map();
  #lastTaken = "";

  constructor(store: RecoveryLeaseStore, options: ShareClaimOptions, shares: RecoveryShares) {
    this.#store = store;
    this.#options = options;
    this.#shares = shares;
    this.places = new RecoveryPlaces(shares.attemptsAtMost);
    this.#ordinary = { places: options.concurrency };
    const looks: LookOptions = { ...options, underWay: this.#underWay, patienceMs: () => this.#pages().some(({ hasItems }) => hasItems) ? patienceMs.whileOthersWait : patienceMs.atRest };
    const listOf = (list: RecoveryShares["listNews"]) => new SharedList(store, { ...options, ...looks }, list, shares.pageSize, this.places);
    this.#news = listOf(shares.listNews);
    this.#unsettled = listOf(shares.listUnsettled);
    this.#others = shares.listOthers.map(({ list, places }) => ({ list: listOf(list), places }));
    this.#wished = new ListLook(looks);
    this.#atRest = new ListLook(looks);
  }

  /** Why a list cannot be read or taken from at the moment, `null` where all can. A failed look for what is asked for or at rest is reported only. */
  get failure(): RecoveryCause {
    return this.#pages().map(({ failure }) => failure).find((failure) => failure !== null) ?? null;
  }

  /** Leases the next item. */
  async next(): Promise<ShareClaim | NoClaim> {
    const beside = await this.#claimBeside();
    if (beside !== null) return beside;
    if (!this.places.hasRoom(this.#ordinary, performance.now())) return NoClaim.NoRoom;
    const turn = this.#claims % claimsInRound;
    const claimed = (turn === turns.ofWished ? await this.#claimWished(true) : null)
      ?? (turn === turns.ofOthers ? await this.#claimOther(true) : null)
      ?? await this.#claimNews()
      ?? (turn === turns.ofWished ? null : await this.#claimWished(false))
      ?? await this.#claimOther(true)
      ?? await this.#claimOther(false)
      // After an outage of the engine most of what is due can be items that had no answer, and one at a time would take far longer than all places.
      ?? (this.places.isAnswered(this.#unsettled, performance.now()) === true ? await this.#claimUnsettled(this.#ordinary) : null)
      ?? await this.#claimAtRest();
    if (claimed === null) return NoClaim.NothingDue;
    this.#claims += 1;
    this.#lastTaken = keyText(claimed.lease.itemKey);
    return claimed;
  }

  /**
   * Notes the end of the attempt of `claim`, and says whether an item may come next although nothing else is due: one that had no answer, as one of
   * them was answered, or one of the news that waited for this answer.
   */
  end({ lease, attempt }: ShareClaim, isAnswered: boolean): boolean {
    this.places.end(attempt, isAnswered);
    if (isAnswered) this.#pages().find((list) => list === attempt.kind || (attempt.kind === latest && list === this.#news))?.answered(performance.now() - attempt.beganAtMs);
    this.#underWay.delete(keyText(lease.itemKey));
    return isAnswered && (attempt.kind === this.#unsettled || this.#news.isFreed);
  }

  /** From the items that had no answer, and in turns with them from the news that are due longest while those get none either. */
  async #claimBeside(): Promise<ShareClaim | null> {
    const ofLongest = async () => this.#isLongestSilent() ? await this.#claimSilent(this.#beside, this.#news) : null;
    const ofUnsettled = async () => await this.#claimUnsettled(this.#beside);
    const [first, second] = this.#wasUnsettled ? [ofLongest, ofUnsettled] : [ofUnsettled, ofLongest];
    const claimed = await first() ?? await second();
    if (claimed !== null) this.#wasUnsettled = claimed.attempt.kind === this.#unsettled;
    return claimed;
  }

  async #claimUnsettled(group: PlaceGroup): Promise<ShareClaim | null> {
    return await this.#claimSilent(group, this.#unsettled);
  }

  async #claimSilent(group: PlaceGroup, list: SharedList): Promise<ShareClaim | null> {
    const allowed = Math.max(1, Math.floor(this.#shares.attemptsAtMost / attemptsForEachUnsettled));
    if (this.places.underWayOf(list) >= allowed || !this.places.hasRoom(group, performance.now())) return null;
    return this.#begin(group, list, await list.claim());
  }

  /** While the latest get answers, and not where the engine is slow or silent for all. */
  #isLongestSilent(): boolean {
    const nowMs = performance.now();
    return this.places.isAnswered(this.#news, nowMs) === false && this.places.isAnswered(latest, nowMs) === true;
  }

  /**
   * The latest and the longest due take turns, and neither holds more than its half of the places. By the places alone every claim would go to
   * the latest where an attempt is over before the next claim. Where many fell silent together, those are soon the longest due and would hold
   * their half until each was tried, and all that the other half has no time for would wait behind them. So they leave the places to the others then.
   */
  async #claimNews(): Promise<ShareClaim | null> {
    const { concurrency } = this.#options;
    const ofLatest = Math.floor(concurrency / 2);
    const nowMs = performance.now();
    const isLatest = this.#isLongestSilent()
      || (this.places.inPlace(latest, nowMs) < ofLatest && (!this.#wasLatest || this.places.inPlace(this.#news, nowMs) >= concurrency - ofLatest));
    const claimed = this.#begin(this.#ordinary, isLatest ? latest : this.#news, await this.#news.claim(isLatest));
    if (claimed !== null) this.#wasLatest = isLatest;
    return claimed;
  }

  /**
   * From the lists beside the news in turns, from each only as many as it has places for if `isBounded`. While the item of a list that was tried last gets no
   * answer, the one that became due last is next: silent items are soon the longest due of every page, and would hide the others of it.
   */
  async #claimOther(isBounded: boolean): Promise<ShareClaim | null> {
    for (let index = 0; index < this.#others.length; index += 1) {
      const place = (this.#turnOfOthers + index) % this.#others.length;
      const { list, places } = this.#others[place]!;
      const nowMs = performance.now();
      if (isBounded && this.places.inPlace(list, nowMs) >= places) continue;
      const claimed = this.#begin(this.#ordinary, list, await list.claim(this.places.isAnswered(list, nowMs) === false));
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
    const lease = await this.#claimNamed(this.#wished, this.#shares.listWished, async (keys, taken) => {
      const wished = new Set(keys.map(keyText));
      this.#askedAgain = new Map([...this.#askedAgain].filter(([key]) => wished.has(key)));
      const readBefore = [...this.#askedAgain.keys()];
      const turn = (key: Uint8Array) => readBefore.indexOf(keyText(key));
      const mayCome = (key: string) => performance.now() - (this.#askedAgain.get(key) ?? -Infinity) >= this.#options.pollingDelayMs || (isTurn && key !== this.#lastTaken);
      const next = keys.filter((key) => !taken.has(keyText(key)) && mayCome(keyText(key))).toSorted((left, right) => turn(left) - turn(right));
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
  async #claimNamed(look: ListLook<readonly Uint8Array[]>, list: RecoveryShares["listWished"], claim: (keys: readonly Uint8Array[], taken: ReadonlySet<string>) => Promise<RecoveryLease | null>): Promise<RecoveryLease | null> {
    const found = await look.find(list);
    if (found === null) return null;
    try {
      const lease = await claim(found.value, found.taken);
      look.worked();
      return lease;
    } catch (error: unknown) {
      await look.failed(error);
      return null;
    }
  }

  /** Waits for the looks that are under way, so that none goes on once the loop has ended. */
  async ended(): Promise<void> {
    for (const look of this.#looks()) await look.ended();
  }

  #begin(group: PlaceGroup, kind: unknown, lease: RecoveryLease | null): ShareClaim | null {
    if (lease === null) return null;
    const key = keyText(lease.itemKey);
    this.#underWay.add(key);
    for (const look of this.#looks()) look.took(key);
    return { lease, attempt: this.places.begin(group, kind, performance.now()) };
  }

  #pages(): readonly SharedList[] {
    return [this.#news, this.#unsettled, ...this.#others.map(({ list }) => list)];
  }

  #looks(): readonly Pick<ListLook<unknown>, "took" | "ended">[] {
    return [...this.#pages(), this.#wished, this.#atRest];
  }
}

/** What the claims for the news that became due last are counted under. */
const latest = Symbol("the latest news");

type LookOptions = Pick<ShareClaimOptions, "retryDelayMs" | "reportFailure" | "onFailure"> & Readonly<{
  underWay: ReadonlySet<string>;
  /** How long a caller waits for a look that it began. */
  patienceMs: () => number;
}>;

/** What a look found, and the items that were under way when it began or taken since, which it may still name though they were read meanwhile. */
type Found<Value> = Readonly<{ value: Value; taken: ReadonlySet<string> }>;

/**
 * One list as it is looked at. A look that is slow or fails keeps only its own list waiting: whoever takes items waits for it briefly and then goes on, and
 * what it found is there for a later call. After a failure comes a pause, which grows while the list goes on to fail.
 */
class ListLook<Value> {
  failure: RecoveryCause = null;
  #inARow = 0;
  #againAtMs = -Infinity;
  #underWay: Promise<void> | null = null;
  #found: Found<Value> | null = null;
  #taken = new Set<string>();

  constructor(private readonly options: LookOptions) {}

  /** Whether a look was begun whose result nobody has taken. */
  get isOpen(): boolean {
    return this.#underWay !== null || this.#found !== null;
  }

  took(key: string): void {
    if (this.isOpen) this.#taken.add(key);
  }

  /** What the list has now, `null` where nobody knows yet. Whoever still has items of it does not wait. */
  async find(look: (taken: ReadonlySet<string>) => Promise<Value>, waits = true): Promise<Found<Value> | null> {
    if (!this.isOpen) {
      if (performance.now() < this.#againAtMs) return null;
      const taken = this.#taken = new Set(this.options.underWay);
      this.#underWay = look(taken).then((value) => { this.#found = { value, taken }; }, async (error: unknown) => { await this.failed(error); }).finally(() => { this.#underWay = null; });
      if (waits) await atMost(this.#underWay, this.options.patienceMs());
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

type Page = Readonly<{ queue: RecoveryQueue | null; isFull: boolean; holdsBack: boolean }>;
const emptyPage: Page = { queue: null, isFull: false, holdsBack: false };

/** The items of one list: a page of it, which is asked for again once it is used up or old. */
class SharedList {
  readonly #look: ListLook<Page>;
  #page = emptyPage;
  /** When the last look ended. Counted from its beginning, a slow one would be followed by the next at once. */
  #listedAtMs = -Infinity;
  /** Whether any item of the page was taken. */
  #gave = false;
  /** When an item of the list was answered last, how long that took, and how many pages were given up since. */
  #lastAnswer = { atMs: -Infinity, tookMs: 0, pagesSince: 0 };
  /** Whether an item was answered since the last look began. */
  #hasNewAnswer = false;

  constructor(
    private readonly store: RecoveryLeaseStore,
    private readonly options: ShareClaimOptions & LookOptions,
    private readonly list: RecoveryShares["listNews"],
    private readonly pageSize: number,
    private readonly places: RecoveryPlaces,
  ) {
    this.#look = new ListLook(options);
  }

  get failure(): RecoveryCause {
    return this.#look.failure;
  }

  /** Whether items of the page are left. */
  get hasItems(): boolean {
    return this.#page.queue !== null;
  }

  /** Whether the list held items back and may name one of them now, as another one was answered since. */
  get isFreed(): boolean {
    return this.#page.holdsBack && this.#hasNewAnswer;
  }

  took(key: string): void {
    this.#look.took(key);
  }

  /** Notes an answer of one of its items, whichever claim took it. */
  answered(tookMs: number): void {
    this.#lastAnswer = { atMs: performance.now(), tookMs, pagesSince: 0 };
    this.#hasNewAnswer = true;
  }

  async claim(isLatest = false): Promise<RecoveryLease | null> {
    if (this.#isGivenUp()) {
      this.#page = { ...this.#page, queue: null };
      this.#lastAnswer = { ...this.#lastAnswer, pagesSince: this.#lastAnswer.pagesSince + 1 };
    }
    // A full page that is used up is followed by the next one at once.
    return await this.#claimFromPage(isLatest) ?? (this.#isToBeAskedFor() ? await this.#claimFromPage(isLatest) : null);
  }

  async #claimFromPage(isLatest: boolean): Promise<RecoveryLease | null> {
    if (this.#look.isOpen || this.#isToBeAskedFor()) {
      const found = await this.#look.find(async (taken) => await this.#read(taken), !this.hasItems);
      if (found !== null) {
        found.value.queue?.leaveOut(found.taken);
        [this.#page, this.#gave] = [found.value, false];
      }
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
      this.#page = emptyPage;
      await this.#look.failed(error);
      return null;
    }
  }

  async ended(): Promise<void> {
    await this.#look.ended();
  }

  async #read(taken: ReadonlySet<string>): Promise<Page> {
    this.#hasNewAnswer = false;
    try {
      const listed = await this.list();
      const keys = listed.filter((key) => !taken.has(keyText(key)));
      if (keys.length === 0) this.#look.worked();
      return { queue: keys.length === 0 ? null : await RecoveryQueue.open(this.store, this.options, keys), isFull: listed.length >= this.pageSize, holdsBack: listed.holdsBack === true };
    } finally {
      this.#listedAtMs = performance.now();
    }
  }

  /**
   * Whether a full page is left for the next one although items of it are due: the one that was tried last gets no answer, and for a while no
   * other one did. Silent items can be all that is left of it. Each of them would then be waited for, while the many behind the page would
   * get their answers. What is left stays due, and its turn comes again with the pages.
   *
   * Where the engine is slow for all, answers come as late as it is slow, so the while is longer than the last one took. Where it answers nobody,
   * no page is better than another, so the pages follow one another ever more slowly.
   */
  #isGivenUp(): boolean {
    const nowMs = performance.now();
    if (!this.hasItems || !this.#page.isFull || this.places.isAnswered(this, nowMs) !== false) return false;
    const { atMs, tookMs, pagesSince } = this.#lastAnswer;
    return nowMs - Math.max(atMs, this.#listedAtMs) >= recoveryBackoffMs(Math.max(refreshAfterMs, 2 * tookMs), pagesSince + 1, longestFamilyPauseMs);
  }

  /** A full page is used up first, as the next one goes on behind it. One that gave nothing is no reason to ask again at once, and one that holds others back is once an answer came. */
  #isToBeAskedFor(): boolean {
    const ageMs = performance.now() - this.#listedAtMs;
    const { queue, isFull } = this.#page;
    return queue === null ? (isFull && this.#gave) || this.isFreed || ageMs >= this.options.pollingDelayMs : !isFull && ageMs >= refreshAfterMs;
  }
}
