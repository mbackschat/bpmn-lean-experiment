/** From when on an attempt is late, and so leaves its place to another one. An engine that works answers far sooner. */
const lateAfterMs = 500;
/** How many attempts may count for each place, those in the places among them. */
const countedForEachPlace = 2;
/** After how many answers to later attempts one counts no longer: the engine answers then, and only this one it does not. */
const overtakenBy = 2;
/** How long after the last one another attempt may begin though as many count as may. Once that one is answered it is no wait, as then no more are under way. */
const oneMoreAfterMs = 1_000;

/** Attempts that share places. */
export type PlaceGroup = Readonly<{ places: number }>;

export type AttemptUnderWay = Readonly<{ group: PlaceGroup; kind: unknown; beganAtMs: number }>;

/**
 * Says when another attempt may begin, so that one that gets no answer holds up no other and an engine that is slow is not asked more and more.
 *
 * A late attempt leaves its place and goes on, as to end it would spare the engine nothing and lose the answer. So that questions do not
 * pile up on an engine that is slow for all, only so many count for each place, and while they do no other one begins. By the order of the
 * answers alone it tells that engine from one that is silent about some items: the answers of a slow one come about in the order of the
 * questions, while a silent item is overtaken, and then counts no longer. Without the one more that may begin each second, a
 * few silent items taken together would keep the engine from showing that it answers others.
 *
 * It keeps no time that an answer took earlier, which would be wrong just when the engine gets slow, and needs none after a restart.
 */
export class RecoveryPlaces {
  /** In the order in which they began, with the number of answers to later ones. */
  readonly #underWay = new Map<AttemptUnderWay, number>();
  /** When the attempt of each group began that began last, or `-Infinity` once that one was answered. */
  readonly #lastBeganAtMs = new Map<PlaceGroup, number>();
  /** When the attempt of each kind began that began last of those that were answered, and of those that ended without an answer. */
  readonly #answered = new Map<unknown, number>();
  readonly #unanswered = new Map<unknown, number>();
  readonly #atMost: number;

  /** `atMost` holds for the attempts of all groups together. */
  constructor(atMost: number) {
    this.#atMost = atMost;
  }

  hasRoom(group: PlaceGroup, nowMs: number): boolean {
    return this.#underWay.size < this.#atMost
      && this.#count((one) => one.group === group && !isLate(one, nowMs)) < group.places
      && (!this.#isFull(group) || nowMs - (this.#lastBeganAtMs.get(group) ?? -Infinity) >= oneMoreAfterMs);
  }

  begin(group: PlaceGroup, kind: unknown, nowMs: number): AttemptUnderWay {
    const one: AttemptUnderWay = { group, kind, beganAtMs: nowMs };
    this.#underWay.set(one, 0);
    this.#lastBeganAtMs.set(group, nowMs);
    return one;
  }

  end(ended: AttemptUnderWay, isAnswered: boolean): void {
    if (isAnswered) {
      for (const [one, answers] of this.#underWay) {
        if (one === ended) break;
        this.#underWay.set(one, answers + 1);
      }
      if ([...this.#underWay.keys()].findLast(({ group }) => group === ended.group) === ended) this.#lastBeganAtMs.set(ended.group, -Infinity);
    }
    this.#underWay.delete(ended);
    const last = isAnswered ? this.#answered : this.#unanswered;
    last.set(ended.kind, Math.max(ended.beganAtMs, last.get(ended.kind) ?? -Infinity));
  }

  /**
   * Whether the items of `kind` get answers by now, `null` where none was tried. The attempt that began last tells it, once it has ended or is late: one that
   * began before it tells nothing newer when it ends.
   */
  isAnswered(kind: unknown, nowMs: number): boolean | null {
    const answered = this.#answered.get(kind) ?? -Infinity;
    const late = [...this.#underWay.keys()].filter((one) => one.kind === kind && isLate(one, nowMs)).map(({ beganAtMs }) => beganAtMs);
    const unanswered = Math.max(this.#unanswered.get(kind) ?? -Infinity, ...late);
    return answered === -Infinity && unanswered === -Infinity ? null : answered >= unanswered;
  }

  /** How many of `kind` are under way, late ones too. */
  underWayOf(kind: unknown): number {
    return this.#count((one) => one.kind === kind);
  }

  /** How many of `kind` hold a place, late ones left out. */
  inPlace(kind: unknown, nowMs: number): number {
    return this.#count((one) => one.kind === kind && !isLate(one, nowMs));
  }

  /** In how many milliseconds time alone may make room, `Infinity` where only the end of an attempt can. */
  nextChangeInMs(nowMs: number): number {
    const moments = [
      ...[...this.#underWay.keys()].map((one) => one.beganAtMs + lateAfterMs),
      ...[...this.#lastBeganAtMs].filter(([group]) => this.#isFull(group)).map(([, beganAtMs]) => beganAtMs + oneMoreAfterMs),
    ];
    return Math.min(...moments.filter((moment) => moment > nowMs).map((moment) => moment - nowMs));
  }

  #isFull(group: PlaceGroup): boolean {
    return this.#count((one, answers) => one.group === group && answers < overtakenBy) >= group.places * countedForEachPlace;
  }

  #count(isCounted: (one: AttemptUnderWay, answers: number) => boolean): number {
    let count = 0;
    for (const [one, answers] of this.#underWay) if (isCounted(one, answers)) count += 1;
    return count;
  }
}

function isLate({ beganAtMs }: AttemptUnderWay, nowMs: number): boolean {
  return nowMs - beganAtMs >= lateAfterMs;
}
