/**
 * Where the Runs that a Worker must rebuild from their first Event pass one at a time. All Workflows of a Worker share one thread, so
 * several rebuilds at once each take as many times as long, and none of them may end within the time of its Workflow Task: of twelve at
 * once none did in 150 s, and one after the other all were done in 47 s (hosted run 53009814220, 2026-12-31). New starts and Runs in
 * memory do not come here. A limit on the Worker's places cannot do it, since the server may hand it Tasks beside its own polls.
 *
 * **A Task's time runs while its Run stands in the line.** So the server is asked as the Run joins the line and again as its turn comes.
 * When another attempt is under way by then, or too little time is left, the Task is given back without any work, and the core goes on
 * with the next one. Nothing waits long for these questions. Where the server does not answer them, the gate's own clock counts from
 * when the Task came here.
 *
 * **The order.** Whoever waited `longestWaitMs` since its last turn goes first, then whoever had the fewest turns in vain, then whoever
 * came first. Turns alone would let newcomers pass one that lost a turn again and again: with twelve Runs of 5.6 s and a new one every
 * 7 s the last of the twelve was home after 319 s, so after 196 s (`rebuild-gate.test.ts`, simulated). Waiting alone would give a Run
 * that cannot be rebuilt in its time more turns among good ones. For the same Run the gate opens once a turn lasted as long as a Task
 * may, and it works on beside the next.
 */
import { ApplicationFailure } from "@temporalio/client";

/** By what the history tells a `GivenBack` from every other failure. */
const givenBackType = "GivenBack";

/**
 * The Task of a Run is not worth its turn any more, since its time is over at the server or about to be or the Worker stops, so this
 * fails it there and in the core alone. It says nothing against the Run. Of an error of any other class the SDK writes no type into the
 * history (`@temporalio/common` 1.27.0, `converter/failure-converter.ts`, `errorToFailure`).
 */
export class GivenBack extends ApplicationFailure {
  constructor(message: string) { super(message, givenBackType); }
}

/** Whether a Task failed in the history by a `GivenBack`, by the failure that its Event holds. */
export const wasGivenBack = (failure: Readonly<{ applicationFailureInfo?: Readonly<{ type?: string | null }> | null }> | null | undefined): boolean =>
  failure?.applicationFailureInfo?.type === givenBackType;

/** The attempt at a Run's Workflow Task that the server has under way. */
export interface Attempt {
  readonly number: number;
  /** When it began, by the server's clock. */
  readonly startedMs: number;
}

/** A Run that wants to be rebuilt. */
export interface Rebuild {
  readonly workflowId: string;
  readonly runId: string;
  /** How long a Workflow Task of the Run may take, and so a turn. */
  readonly taskMs: number;
  /** Asks the server; `null` where it has no attempt under way, as for a Query alone. */
  readonly attempt: () => Promise<Attempt | null>;
}

export enum GateEvent {
  Passed = "passed",
  Waits = "waits",
  /** The Task is not worth a turn any more. */
  GivenBack = "given back",
  /** The Run answered what its history does not hold, failed, or was dropped. */
  Left = "left",
  OpenedOverIt = "opened over it",
  TurnedAway = "turned away",
  /** The server did not answer the first question that failed, so from then on Tasks that are over may get a turn. */
  Unanswered = "unanswered",
}

export type Hearer = (event: GateEvent, rebuild: Rebuild, cause?: unknown) => void;

/** How long a turn may wait for the server's word. */
const questionMs = 2_000;

/**
 * After how long since its last turn a Run goes before all others. By the same simulation (2026-12-31), two minutes keep six Runs of
 * 17 s with a new one every 20 s from starving, and give one of 40 s no more turns while eleven good ones wait than turns alone do.
 */
const longestWaitMs = 120_000;

/**
 * Up to this attempt a Workflow Task has the Run's own time. The server gives later ones more, which it does not tell: an eighth attempt
 * that took 41 s of 30 was in time (Server 1.31.2, hosted run 53009814220, 2026-12-31). Nor does the core tell it of a later one that
 * is given back, so the Run would be gone until that time is over.
 */
const attemptsOfOneLength = 3;

/** For how long a Run that went away keeps its rank. */
const rankMs = 600_000;

/** After so many turns in vain a Run is no longer one that only waits for its turn. */
const vainTurns = 2;

/** A Run's place in the order. It outlives a turn in vain, since the Run comes again. */
interface Rank {
  readonly workflowId: string;
  readonly taskMs: number;
  readonly came: number;
  /** When it came first, or its last turn ended. */
  sinceMs: number;
  seenMs: number;
  vain: number;
  /** That the gate was opened over a turn of it, which may never end. */
  opened: boolean;
  /** That its last Task was given back for want of time. The next one gets its turn whatever its time, so that no error about the time keeps a Run out. */
  short: boolean;
  /** That it stands in the line or has its turn. */
  here: boolean;
}

const unknown = "unknown";
type Word = Attempt | null | typeof unknown;

interface Waiting {
  readonly rebuild: Rebuild;
  readonly rank: Rank;
  readonly joinedMs: number;
  readonly joined: Promise<Word>;
  readonly pass: (leave: Leave) => void;
  readonly refuse: (error: Error) => void;
}

/** Ends a turn: `answered` once the Run is rebuilt and answered, not when it failed or was dropped. Only the first call counts. */
export type Leave = (answered: boolean) => void;

export class RebuildGate {
  readonly #line = new Set<Waiting>();
  readonly #ranks = new Map<string, Rank>();
  readonly #hear: Hearer;
  readonly #stopping: AbortSignal;
  /** The turn under way, or being given; `null` for an open gate. */
  #turn: object | null = null;
  #came = 0;
  #asksInVain = false;
  /** How long the last Run took that was rebuilt in time, so never one that takes longer than its Task may. */
  #lastMs = 0;
  /** This computer's clock less the server's, at most; an attempt was never younger than this makes it. */
  #aheadMs = Infinity;

  constructor(stopping: AbortSignal, hear: Hearer) {
    this.#hear = hear;
    this.#stopping = stopping;
    if (!stopping.aborted) gates.add(this);
    stopping.addEventListener("abort", () => {
      gates.delete(this);
      const line = [...this.#line];
      this.#line.clear();
      line.forEach((waiting) => { this.#turnAway(waiting); });
    }, { once: true });
  }

  /**
   * Resolves as the turn of `rebuild` comes, with what ends that turn. Rejects with `GivenBack`, also once the Worker stops, which
   * fails the Task so that another Worker gets it.
   */
  enter(rebuild: Rebuild): Promise<Leave> {
    const now = performance.now();
    const rank: Rank = this.#ranks.get(rebuild.runId) ??
      { workflowId: rebuild.workflowId, taskMs: rebuild.taskMs, came: this.#came += 1, sinceMs: now, seenMs: now, vain: 0, opened: false, short: false, here: true };
    rank.here = true;
    this.#ranks.set(rebuild.runId, rank);
    return new Promise((pass, refuse) => {
      // A Run that need not wait has the time of its Task before it, so nobody asks.
      const free = this.#turn === null && this.#line.size === 0;
      const waiting: Waiting = { rebuild, rank, joinedMs: now, pass, refuse, joined: free || this.#stopping.aborted ? Promise.resolve(null) : this.#asked(rebuild) };
      if (this.#stopping.aborted) this.#turnAway(waiting);
      else if (free) this.#begin(waiting, rebuild.taskMs);
      else {
        this.#line.add(waiting);
        this.#hear(GateEvent.Waits, rebuild);
        this.#next();
      }
    });
  }

  /**
   * Whether an instance of this Worker only waits for its turn, or for the end of the turn it has. One whose turns were in vain, or over
   * which the gate was opened, does not. One whose Task or Query was given back still does for as long as its rank is kept: a look
   * asks it again only after all others, which take half a minute for each sixteen. After a turn in vain it does only for the time of
   * one Task, in which a healthy one comes again, since a broken one would otherwise pass for a waiting one again after each start of the Worker.
   */
  awaits(workflowId: string): boolean {
    const now = performance.now();
    return [...this.#ranks.values()].some((rank) => rank.workflowId === workflowId && rank.vain < vainTurns && !rank.opened && (rank.here || now - rank.seenMs <= (rank.vain === 0 ? rankMs : rank.taskMs)));
  }

  async #asked(rebuild: Rebuild): Promise<Word> {
    let late: NodeJS.Timeout | undefined;
    try {
      const attempt = await Promise.race([rebuild.attempt(), new Promise<never>((_, reject) => {
        late = setTimeout(() => { reject(new Error(`no answer within ${String(questionMs)} ms`)); }, questionMs);
      })]);
      if (attempt !== null) this.#aheadMs = Math.min(this.#aheadMs, performance.now() - attempt.startedMs);
      return attempt;
    } catch (cause) {
      if (!this.#asksInVain && !this.#stopping.aborted) this.#hear(GateEvent.Unanswered, rebuild, cause);
      this.#asksInVain = true;
      return unknown;
    } finally {
      clearTimeout(late);
    }
  }

  #turnAway(waiting: Waiting): void {
    this.#refuse(waiting, GateEvent.TurnedAway, new GivenBack("the Worker stops before the instance is rebuilt; another one takes the Workflow Task"));
  }

  #refuse({ rebuild, rank, refuse }: Waiting, event: GateEvent, error: Error): void {
    rank.here = false;
    rank.seenMs = performance.now();
    this.#hear(event, rebuild);
    refuse(error);
  }

  /** Gives `waiting` its turn, whose Task has `leftMs` left, as far as anybody knows. */
  #begin({ rebuild, rank, pass }: Waiting, leftMs: number): void {
    const { runId, taskMs } = rebuild;
    const begunMs = performance.now();
    const turn = {};
    this.#turn = turn;
    rank.short = false;
    /** The turn is over, and the next one's begins. */
    const over = (vain: boolean): void => {
      if (vain) rank.vain += 1;
      rank.sinceMs = performance.now();
      if (this.#turn !== turn) return;
      this.#turn = null;
      this.#next();
    };
    let opened = false;
    const tooLong = setTimeout(() => {
      opened = true;
      rank.opened = true;
      this.#hear(GateEvent.OpenedOverIt, rebuild);
      over(true);
    }, taskMs);
    this.#hear(GateEvent.Passed, rebuild);
    let left = false;
    pass((answered) => {
      if (left) return;
      left = true;
      clearTimeout(tooLong);
      rank.here = false;
      rank.seenMs = performance.now();
      const tookMs = rank.seenMs - begunMs;
      this.#hear(GateEvent.Left, rebuild);
      const inTime = answered && tookMs <= leftMs;
      if (inTime) {
        this.#ranks.delete(runId);
        this.#lastMs = tookMs;
      }
      if (!opened) over(!inTime);
    });
  }

  #next(): void {
    if (this.#turn !== null) return;
    const now = performance.now();
    for (const [runId, { here, seenMs }] of this.#ranks) if (!here && now - seenMs > rankMs) this.#ranks.delete(runId);
    // A server whose clock was set back would make every attempt look old for as long as the Worker runs.
    if (this.#line.size === 0) { this.#aheadMs = Infinity; return; }
    const first = [...this.#line].reduce((one, other) => before(other.rank, one.rank, now) ? other : one);
    // Nobody else passes while the server is asked.
    const asking = {};
    this.#turn = asking;
    void this.#leftMs(first).then((leftMs) => {
      this.#turn = null;
      // The Worker was told to stop meanwhile, which turned the line away.
      if (!this.#line.delete(first)) return;
      if (leftMs !== null) { this.#begin(first, leftMs); return; }
      this.#refuse(first, GateEvent.GivenBack, new GivenBack("the time of this Workflow Task or Query ran out while others were rebuilt"));
      this.#next();
    });
  }

  /** How much time the Task of `waiting` has left for its turn, as far as anybody knows; `null` when it is to be given back. */
  async #leftMs({ rebuild, rank, joined, joinedMs }: Waiting): Promise<number | null> {
    const { taskMs } = rebuild;
    const word = await joined;
    const now = word === null || word === unknown ? word : await this.#asked(rebuild);
    let leftMs = taskMs - (performance.now() - joinedMs);
    // Whoever asked by a Query alone is gone after the time of a Task.
    if (word === null) return leftMs < 0 ? null : taskMs;
    let late = false;
    if (word === unknown || now === unknown) {
      // Given its whole time instead, a Task long over would be rebuilt as well, for nobody, and those behind it would wait for that.
      if (leftMs < 0) return null;
    } else {
      if (now === null || now.number !== word.number || now.startedMs !== word.startedMs) return null;
      // Of a late attempt this may be too little, and then a turn counts as in vain that was not.
      leftMs = taskMs - (performance.now() - this.#aheadMs - now.startedMs);
      late = now.number > attemptsOfOneLength;
    }
    if (late || rank.short || leftMs >= this.#lastMs) return leftMs;
    rank.short = true;
    return null;
  }
}

/** The gates of the Workers in this process that were not told to stop. */
const gates = new Set<RebuildGate>();

/**
 * Whether the instance `workflowId` only waits to be rebuilt by a Worker of this process. Another process's line nobody can ask for: the
 * server shows a Task that waits there as it shows one of a broken instance.
 */
export const awaitsRebuild = (workflowId: string): boolean => [...gates].some((gate) => gate.awaits(workflowId));

/** Whether `one` gets its turn before `other`. */
function before(one: Rank, other: Rank, now: number): boolean {
  const [waited, otherWaited] = [now - one.sinceMs >= longestWaitMs, now - other.sinceMs >= longestWaitMs];
  if (waited !== otherWaited) return waited;
  if (waited && one.sinceMs !== other.sinceMs) return one.sinceMs < other.sinceMs;
  return one.vain !== other.vain ? one.vain < other.vain : one.came < other.came;
}
