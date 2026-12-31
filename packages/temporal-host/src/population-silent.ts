/**
 * When an instance that is asked for its receivers counts as one that does not answer
 * ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)). Whether it waits for a Message or a
 * Signal only its Workflow tells, so a command cannot go on past one whose Worker cannot run it: the command that asks is
 * refused, as long as it reached nobody, and those behind it go on. A Signal that an instance threw nobody can refuse, so its
 * look asks everybody and passes over those that stay silent (`Rounds`), which the ingress remembers (`signal-notices.ts`).
 *
 * The first one costs `silenceLimit`. A release that breaks one instance mostly breaks many, so from then on, and until each
 * instance it ended a wait for has answered, shown otherwise that it runs or lapsed (`silenceKeptMs`), the ingress's Run ends
 * the wait for any instance that fails twice in a row within it. One failure alone never does. An instance that runs, but whose
 * Worker had too much to do both times, or spent the time on broken ones, is taken for a silent one then: nothing tells the
 * two apart. After a restart many instances that run are silent at once, though, since a Worker rebuilds one after the other
 * (`rebuild-gate.ts`). So a thrown Signal's look, which would pass them over, ends the wait early only while no more are silent
 * than one ended for lately. Of an instance that its own process knows to stand in that line, a look knows that it only waits: a
 * command is refused for it after the whole time alone, since its sender hears of it and may send it again, and a Signal, which nobody
 * sends again, waits for its turn, but for `awaitedLimitMs` in all and with the Signals behind it, since every later Message and
 * Signal waits with it.
 *
 * Only attempts of the asking Activity count in which the instance's registry shard answered, and no time in which nobody
 * could ask (`silenceGapMs`), so that a Worker or a server that is away ends no wait. Time is the server's, the instant it
 * scheduled an attempt (`currentAttemptScheduledTimestampMs`): a silence begins with the attempt after the first that found
 * it, since that one may have waited for a Worker before it asked, and never counts more than has passed.
 */
import { canonicalBytes } from "./capacity.js";

/** A command whose scan met an instance that did not answer, and a thrown Signal that passed one over; the instance stays registered. */
export const receiverUnansweredCode = "host.population.receiverUnanswered";

/** How long an instance is silent before the wait for it ends, while the ingress's Run knows of no other. */
export const silenceLimit = { ms: 600_000 };

/**
 * For how long in all the looks of thrown Signals wait for instances that stand in the line of their Worker, whatever `silenceLimit`
 * says, after the first round of each, which finds them. A look that passed nobody over takes its own part off again. It lapses as what a wait ended for does (`silenceKeptMs`), so that it counts
 * once for the line of one restart: each Signal anew, a hundred of which none can be rebuilt would hold up the population for an hour.
 * Healthy ones alone never come to it, since a round goes on while each group has an answer: 300 at 5.6 s each take 29 minutes (simulated, 2026-12-31).
 */
export const awaitedLimitMs = 1_800_000;

/**
 * How far apart two attempts of a look may be scheduled for its silences to go on: an attempt and the pause behind it take
 * at most a minute each, so in a longer time nobody asked. It says nothing of how often one instance is asked: a look with
 * many silent ones asks each of them once a round, and a round of a hundred that never answer takes longer than this.
 */
export const silenceGapMs = 180_000;

/** Whether a silence last found at `seenMs` goes on at `nowMs`; not once the clock was set back, or it would last until the clock comes there again. */
const goesOn = (seenMs: number, nowMs: number): boolean => seenMs <= nowMs && nowMs - seenMs <= silenceGapMs;

/**
 * How long the ingress does the same before an operator hears which instance it waits for: two minutes of the ten. A Worker
 * that restarts or has much to do for a moment leaves an instance silent for less.
 */
export const silenceToldAfterMs = (): number => silenceLimit.ms / 5;

/** How many instances it ended a wait for an ingress Run remembers, the newest. */
export const silencesKept = 16;

/** An instance that did not answer one command: since when, `null` after a first attempt, and the last attempt that found it so. */
export interface Silence {
  readonly workflowId: string;
  readonly sinceMs: number | null;
  readonly seenMs: number;
}

/**
 * How long after the last wait that ended for it an instance is remembered: one that was repaired or ended is not asked again,
 * and would end the waits for others for as long as the ingress's Run lasts.
 */
export const silenceKeptMs = 3_600_000;

/** An instance for which a wait ended at `atMs`, by the ingress's clock; `null` for `count` others, one without it, of which nobody tells the names. */
export interface EndedFor {
  readonly workflowId: string | null;
  readonly atMs: number;
  readonly count?: number;
}

/** `kept` with `ended` as its newest. A larger number of others stays for its own hour, since those may still be silent. */
export const remembered = (kept: readonly EndedFor[], ended: EndedFor): readonly EndedFor[] =>
  [ended, ...kept.filter(({ workflowId, count = 1 }) => workflowId !== ended.workflowId || (workflowId === null && count > (ended.count ?? 1)))].slice(0, silencesKept);

/** What a look is told of the instances for which a wait ended. */
export interface Silent {
  /** Their Workflow IDs. */
  readonly silent: readonly string[];
  /** How many others there were besides, which nobody named; left out for none. */
  readonly lately?: number;
  /** For how long thrown Signals' looks have waited by now for instances in their Worker's line (`awaitedLimitMs`); left out for not at all. */
  readonly awaitedMs?: number;
}

/** `kept` at `nowMs` without what has lapsed, and a time to come cut to now: a clock that ran ahead would keep it until it comes there again. */
export const heldAt = (kept: readonly EndedFor[], nowMs: number): readonly EndedFor[] =>
  kept.map((ended) => ({ ...ended, atMs: Math.min(ended.atMs, nowMs) })).filter(({ atMs }) => nowMs - atMs < silenceKeptMs);

/** What `held` tells a look. */
export function stillSilent(held: readonly EndedFor[]): Silent {
  const silent = held.flatMap(({ workflowId }) => workflowId === null ? [] : [workflowId]);
  const lately = held.reduce((most, { workflowId, count = 1 }) => workflowId === null ? Math.max(most, count) : most, 0);
  return lately === 0 ? { silent } : { silent, lately };
}

/** For how many instances a wait ended, as `silent` tells it. */
export const endedForOf = ({ silent, lately = 0 }: Silent): number => silent.length + lately;

/** For how long thrown Signals' looks waited for instances in a Worker's line, and when they last did, by the ingress's clock. */
export interface LineWait {
  readonly ms: number;
  readonly atMs: number;
}

/** `lineWait` at `nowMs`, by the rule of `heldAt`: `null` once it lapsed. */
export const lineWaitAt = (lineWait: LineWait | null, nowMs: number): LineWait | null =>
  lineWait === null || nowMs - lineWait.atMs >= silenceKeptMs ? null : { ms: lineWait.ms, atMs: Math.min(lineWait.atMs, nowMs) };

/** For how many instances a wait ended that is not older than `atMs`. */
export type SilentSince = Readonly<Required<Omit<EndedFor, "workflowId">>>;

/** What an ingress Run tells the next one of the waits that ended for silent instances: for how many, each number with its own time by the ingress's clock, the newest first, and no name; and of those for a line. */
export interface CarriedSilence {
  readonly silences?: readonly SilentSince[];
  readonly lineWait?: LineWait;
}

/** How many such numbers go along: each takes 50 bytes of what the ingress must be able to carry, of which little is left (`population-capacity.test.ts`). */
const silencesCarried = 4;

/** For each time of `held` what is left of it once all before that time lapsed: the largest number that has not lapsed counts, as in `held` itself. */
function silentSince(held: readonly EndedFor[]): readonly SilentSince[] {
  const since = [...new Set(held.map(({ atMs }) => atMs))].sort((one, other) => other - one)
    .map((from) => ({ atMs: from, count: endedForOf(stillSilent(held.filter(({ atMs }) => atMs >= from))) }));
  // Of more, those between are left out: for a time the next Run then counts too few and waits longer, and passes over nobody too many.
  return since.length <= silencesCarried ? since : [since[0]!, ...since.slice(1 - silencesCarried)];
}

/** What goes along of `held` and `lineWait`. */
export const carriedSilence = (held: readonly EndedFor[], lineWait: LineWait | null): CarriedSilence => ({
  ...held.length === 0 ? {} : { silences: silentSince(held) },
  ...lineWait === null ? {} : { lineWait },
});

/** The widest of them. */
export const widestSilences: readonly SilentSince[] = Array.from({ length: silencesCarried }, () => ({ atMs: Number.MAX_SAFE_INTEGER, count: Number.MAX_SAFE_INTEGER }));

/** What a Run knows at its beginning: with a number alone it ends the wait for any instance that fails twice, until an hour after its time. */
export const silencesOf = ({ silences = [] }: CarriedSilence): readonly EndedFor[] => silences.map((ended) => ({ workflowId: null, ...ended }));

/** The instances that a thrown Signal's look passed over: how many, and the last of them, by its chain and the instance the chain was started as. */
export interface PassedOver {
  readonly count: number;
  readonly workflowId: string;
  readonly instanceId: string;
}

/** What a look's answer holds of them; without the member everybody answered. */
export interface AskedInstances {
  readonly passedOver?: PassedOver;
}

/** What two parts of one look hold together, `other` the later. */
export function bothPassed({ passedOver: one }: AskedInstances, { passedOver: other }: AskedInstances): AskedInstances {
  if (other === undefined) return one === undefined ? {} : { passedOver: one };
  return { passedOver: { ...other, count: (one?.count ?? 0) + other.count } };
}

/** The most bytes of that member beside its two names. */
export const passedOverBytes = canonicalBytes({ passedOver: { count: Number.MAX_SAFE_INTEGER, workflowId: "", instanceId: "" } satisfies PassedOver });

/** Whether the wait ends for an instance that is silent since `sinceMs` and still at `nowMs`; `lately` once it did for another one. */
const isOver = (sinceMs: number | null, nowMs: number, lately: boolean): boolean => sinceMs !== null && (lately || nowMs - sinceMs >= silenceLimit.ms);

/** What a look was told of silent instances, without the ones that it `heard` from since, by their places in `silent`. */
class Known {
  private readonly known: Set<string>;
  private readonly answers: Set<number>;

  constructor(private readonly told: Silent, heard: readonly number[]) {
    this.answers = new Set(heard);
    this.known = new Set(told.silent.filter((_workflowId, place) => !this.answers.has(place)));
  }

  /** The places in `silent` of those that answered this look. */
  get heard(): readonly number[] {
    return [...this.answers];
  }

  /** For how many instances a wait ended lately, as far as the look knows. */
  get count(): number {
    return this.known.size + (this.told.lately ?? 0);
  }

  has(workflowId: string): boolean {
    return this.known.has(workflowId);
  }

  answered(workflowId: string): void {
    if (this.known.delete(workflowId)) this.answers.add(this.told.silent.indexOf(workflowId));
  }
}

/**
 * What one attempt of a command's look, scheduled at `nowMs`, knows of silent instances: those it was `told` of, without
 * the ones this command `heard` from, and the one the last attempt ended at, `left`.
 */
export class Silences {
  private readonly known: Known;

  /** `awaits` tells of an instance that it only waits for its turn to be rebuilt, for which a command waits the whole time. */
  constructor(told: Silent, heard: readonly number[], private left: Silence | null, private readonly nowMs: number, private readonly awaits: (workflowId: string) => boolean = () => false) {
    this.known = new Known(told, heard);
  }

  get heard(): readonly number[] {
    return this.known.heard;
  }

  /** The first of `workflows` to ask side by side: a silent one alone, since it may take the time that the others need. */
  together(workflows: readonly string[]): readonly string[] {
    const first = workflows.findIndex((workflowId) => this.known.has(workflowId) || this.left?.workflowId === workflowId);
    return first < 0 ? workflows : workflows.slice(0, Math.max(1, first));
  }

  /** That `workflowId` did not answer, however often this attempt asked it. */
  found(workflowId: string): Silence {
    const before = this.left?.workflowId === workflowId && goesOn(this.left.seenMs, this.nowMs) ? this.left : null;
    if (before?.seenMs === this.nowMs) return before;
    this.left = { workflowId, sinceMs: before === null ? null : before.sinceMs ?? this.nowMs, seenMs: this.nowMs };
    return this.left;
  }

  /** Whether the command is refused for `silence`. */
  refuses({ workflowId, sinceMs, seenMs }: Silence): boolean {
    return isOver(sinceMs, seenMs, this.known.count > 0 && !this.awaits(workflowId));
  }

  answered(workflowId: string): void {
    if (this.left?.workflowId === workflowId) this.left = null;
    this.known.answered(workflowId);
  }
}

/** What a thrown Signal's look leaves of its rounds for its next attempt. */
export interface RoundsLeft {
  /** When the second round of those that gave no answer yet began, `null` before. */
  readonly sinceMs: number | null;
  /** The last attempt that asked anybody. */
  readonly seenMs: number;
  /** The places in `Silent.silent` of those that answered. */
  readonly heard: readonly number[];
  /** For how long the look has waited by now for instances in its Worker's line, and whether its last round ended with that. */
  readonly awaitedMs: number;
  readonly awaits: boolean;
}

/**
 * The rounds in which a thrown Signal's look asks the instances that gave no answer yet, all of them once in each. Each round
 * has an attempt of its own, with the server's pause before it. The first finds the silent ones and may have waited for a
 * Worker itself, so a silence counts from the attempt that begins the second, and the wait ends for all at a round's end.
 */
export class Rounds {
  private readonly known: Known;
  private sinceMs: number | null;
  private seenMs: number;
  private awaitedMs: number;
  private awaits: boolean;

  constructor(told: Silent, private readonly nowMs: number, left: RoundsLeft | null) {
    this.known = new Known(told, left?.heard ?? []);
    [this.sinceMs, this.seenMs] = [left?.sinceMs ?? null, left?.seenMs ?? nowMs];
    [this.awaitedMs, this.awaits] = [left?.awaitedMs ?? told.awaitedMs ?? 0, left?.awaits ?? false];
  }

  get left(): RoundsLeft {
    return { sinceMs: this.sinceMs, seenMs: this.seenMs, heard: this.known.heard, awaitedMs: this.awaitedMs, awaits: this.awaits };
  }

  /** Whether nobody asked for so long before this attempt, or the clock was set back, that the first round has to be made again. */
  get interrupted(): boolean {
    return !goesOn(this.seenMs, this.nowMs);
  }

  isKnown(workflowId: string): boolean {
    return this.known.has(workflowId);
  }

  answered(workflowId: string): void {
    this.known.answered(workflowId);
  }

  /** That this attempt asks in the round `round`, counted from 0. */
  asks(round: number): void {
    // A time in which nobody asked, as while the Worker was away, uses up none of it: all wait to be rebuilt after that.
    if (this.awaits && !this.interrupted) this.awaitedMs += this.nowMs - this.seenMs;
    this.seenMs = this.nowMs;
    this.sinceMs = round === 0 ? null : this.sinceMs ?? this.nowMs;
  }

  /**
   * Whether the wait ends for the `silent` that gave no answer in the round that is over; `passed` others this look passed over
   * before. More than a wait ended for lately are no longer those alone: healthy ones may stand among them until they are rebuilt.
   * While one of them `awaits` its turn the wait goes on, for `awaitedLimitMs` in all, those of the looks before it with it.
   */
  over(silent: number, passed: number, awaits: boolean): boolean {
    this.awaits = awaits && this.awaitedMs < awaitedLimitMs;
    if (this.awaits) return false;
    const endedFor = this.known.count + passed;
    return isOver(this.sinceMs, this.nowMs, endedFor > 0 && silent <= endedFor);
  }
}
