/**
 * Where the Runs that a Worker must rebuild from their first Event pass one at a time. All Workflows of a Worker share one thread,
 * so several rebuilds at once each take as many times as long, and none of them may end within the time of its Workflow Task. New
 * starts and Runs in memory do not come here. A limit on the Worker's places cannot do it, since the server hands Tasks of the shared
 * queue also to polls of a Worker's own queue (`matching.priorityBacklogForwarding`, Server 1.31.2).
 *
 * A Task's time runs while its Run stands in the line. The server is asked as the Run joins the line and again as its turn comes: when
 * another attempt is under way by then, the Task is given back without any work, and sdk-core goes on with the newer one it holds
 * (1.27.0, `managed_run.rs`, `buffer_wft_if_outstanding_work`). No clock is read for that, since the server gives late attempts more time.
 *
 * Whoever had the fewest turns goes first, then whoever came first. Otherwise a Run that cannot be rebuilt in its time would take
 * the turn again and again while the others' time runs out. For the same reason the gate opens once a turn lasted as long as a Task may.
 */

/** The Task of a Run whose turn came is over at the server, so this fails it there and in the core alone. */
export class GivenBack extends Error {
  override readonly name = "GivenBack";
}

/** A Run that wants to be rebuilt. */
export interface Rebuild {
  readonly runId: string;
  /** How long a turn keeps others out. */
  readonly turnMs: number;
  /** Names the attempt at the Run's Workflow Task that the server has under way; `null` where it has none, as for a Query alone. */
  readonly attempt: () => Promise<string | null>;
}

export type GateEvent = "passed" | "waits" | "given back" | "left" | "opened over it" | "turned away";

interface Waiting extends Rebuild {
  readonly joined: Promise<string | null>;
  readonly pass: (leave: () => void) => void;
  readonly refuse: (error: Error) => void;
}

/** A Run's place in the order. It outlives the turn, since a Run whose turn was in vain comes again. */
interface Rank { turns: number; readonly came: number; seenMs: number }

/** For how long a Run that went away keeps its rank. */
const rankMs = 600_000;

/** A server that does not say which attempt is under way takes nobody's turn. */
const unknown = "unknown";
const asked = ({ attempt }: Rebuild): Promise<string | null> => attempt().catch(() => unknown);

export class RebuildGate {
  readonly #line = new Set<Waiting>();
  readonly #ranks = new Map<string, Rank>();
  readonly #tell: (event: GateEvent, runId: string, waiting: number) => void;
  readonly #stopping: AbortSignal;
  /** The turn under way, `null` for an open gate. */
  #turn: object | null = null;
  #came = 0;

  constructor(stopping: AbortSignal, tell: (event: GateEvent, runId: string, waiting: number) => void = () => undefined) {
    this.#tell = tell;
    this.#stopping = stopping;
    stopping.addEventListener("abort", () => {
      for (const waiting of this.#line) this.#turnAway(waiting);
      this.#line.clear();
    }, { once: true });
  }

  /**
   * Resolves as the turn of `rebuild` comes, with what ends that turn, which may be called more than once. Rejects with `GivenBack`,
   * or once the Worker stops, which fails the Task so that another Worker gets it at once.
   */
  enter(rebuild: Rebuild): Promise<() => void> {
    const now = performance.now();
    const known = this.#ranks.get(rebuild.runId);
    if (known === undefined) this.#ranks.set(rebuild.runId, { turns: 0, came: this.#came += 1, seenMs: now });
    else known.seenMs = now;
    return new Promise((pass, refuse) => {
      // A Task that need not wait is not asked for.
      const free = this.#turn === null && this.#line.size === 0;
      const waiting: Waiting = { ...rebuild, pass, refuse, joined: free ? Promise.resolve(null) : asked(rebuild) };
      if (this.#stopping.aborted) { this.#turnAway(waiting); return; }
      if (free) { this.#begin(waiting); return; }
      this.#line.add(waiting);
      this.#tell("waits", rebuild.runId, this.#line.size);
      this.#next();
    });
  }

  #turnAway({ runId, refuse }: Waiting): void {
    this.#tell("turned away", runId, this.#line.size);
    refuse(new Error("the Worker stops before the instance is rebuilt; another one takes the Workflow Task"));
  }

  #begin({ runId, turnMs, pass }: Waiting): void {
    const turn = {};
    this.#turn = turn;
    this.#ranks.get(runId)!.turns += 1;
    let left = false;
    const over = setTimeout(() => { this.#open(turn, "opened over it", runId); }, turnMs);
    this.#tell("passed", runId, this.#line.size);
    pass(() => {
      if (left) return;
      left = true;
      clearTimeout(over);
      const rank = this.#ranks.get(runId);
      if (rank !== undefined) rank.seenMs = performance.now();
      this.#open(turn, "left", runId);
    });
  }

  #open(turn: object, event: GateEvent, runId: string): void {
    this.#tell(event, runId, this.#line.size);
    if (this.#turn !== turn) return;
    this.#turn = null;
    this.#next();
  }

  #next(): void {
    if (this.#turn !== null) return;
    const [first] = [...this.#line].sort((left, right) => {
      const [one, other] = [this.#ranks.get(left.runId)!, this.#ranks.get(right.runId)!];
      return one.turns - other.turns || one.came - other.came;
    });
    if (first === undefined) { this.#forget(); return; }
    this.#line.delete(first);
    // Nobody else passes while the server is asked.
    const asking = {};
    this.#turn = asking;
    void (async () => {
      const joined = await first.joined;
      const now = joined === null || joined === unknown ? joined : await asked(first);
      if (this.#stopping.aborted) this.#turnAway(first);
      else if (joined === now || now === unknown) { this.#begin(first); return; }
      else {
        this.#tell("given back", first.runId, this.#line.size);
        first.refuse(new GivenBack("the time of this Workflow Task ran out while others were rebuilt; the next attempt is under way"));
      }
      this.#turn = null;
      this.#next();
    })();
  }

  #forget(): void {
    const now = performance.now();
    for (const [runId, { seenMs }] of this.#ranks) if (now - seenMs > rankMs) this.#ranks.delete(runId);
  }
}
