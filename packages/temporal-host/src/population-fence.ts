/**
 * What a Run of the population ingress has left, and the one judge of everything it takes
 * ([places for Updates](../../../docs/kernel/ARCHITECTURE-SPEC.md#places-for-updates)). Temporal takes 2,000 Updates in
 * one Run and refuses every later one, a registration a delivery under way waits for included; it ends a Run whose Event
 * History passes a limit; and a Run can continue as new only between two receivers of a fan-out, once its whole carry fits.
 *
 * The invariant: while a fan-out is in flight, the Run has left what every receiver may use that must still be reached
 * before the carry fits (`needed`). The scan establishes it or the command is refused before its first receiver. Then
 * only two things change either side of it. A receiver reached uses at most its own share and lowers the need by one,
 * since `fanOutWalk` counted what it frees. And an input taken uses an Update and some history, and may lengthen the
 * carry, so the need: a command, an emit, a deployment, and not a registration, whose shard's count is held at its widest.
 * Each is judged here with the state it would leave, and turned away when the invariant would not hold there. So a
 * broadcast whose receivers throw nothing reaches them all or is refused first. What may break it: receivers that throw,
 * since the need grows by what they threw, and a chain that commits about `margin` further inputs during one delivery.
 */
import { canonicalBytes } from "./capacity.js";
import { besideFanOutBytes, fanOutWalk, widestCounts, type FanOutWalk, type IngressFrame } from "./population-carry.js";
import { historyRoom, type HistoryUsage } from "./population-history.js";
import { fanOutCapacityCode, historyBudgetCode, populationCapacity, type InFlight, type IngressState } from "./population.js";
import type { PopulationPort } from "./port.js";

export const updateBudget = {
  /** `history.maxTotalUpdates`, refused as FAILED_PRECONDITION past it (Temporal Server 1.31.2). */
  perRun: 2_000,
  /**
   * What a reached chain may bring the ingress at most: the registration it had under way when the delivery came, and the
   * one for the waits it holds then, or its removal.
   */
  receiver: 2,
  /**
   * Kept beside the fan-out's own: the ten the server may hold unfinished, and what one reached chain brings beyond
   * `receiver` while its delivery waits, an emit it had to offer first or an input it commits meanwhile.
   */
  margin: 100,
  /**
   * What a Run that begins with an item in flight takes of others before its first action answered, so that the scan it
   * rolled over to repeat finds the Run as good as fresh: it then holds a fan-out that can be carried after 945 receivers.
   */
  resumed: 10,
} as const;

/** What an Update adds to the Run's Event History, with the Activities its handler runs. */
export interface Load {
  readonly bytes: number;
  readonly events: number;
}

/** An Update's own two events and the Workflow Task that takes it, or an Activity's three and the Workflow Task it wakes. */
const step: Load = { bytes: 1_024, events: 6 };

/**
 * What recording the command's answer writes once its last receiver was reached, an Activity whose request holds the
 * answer and whose result the record that stands (`population-record.ts`): an answer fits the Query bound, and a
 * hand-off, which writes less, counts as much.
 */
const recordLoad = (frame: IngressFrame): Load => ({ bytes: 2 * frame.queryBytes + step.bytes, events: step.events });

/** An address key as a shard takes it at its widest, a Message's channel and name, and its comma. */
const addressKeyBytes = 102;

export const receiverLoad = {
  /** The delivery beside its own bytes, and two registrations, an Update and an Activity each, beside their addresses. */
  each: { bytes: 5 * step.bytes, events: 5 * step.events } satisfies Load,
  /**
   * The addresses of those registrations, for all receivers together: the population holds at most
   * `populationCapacity.addressKeys`, before the deliveries and after them, and each stands in an Update and an Activity.
   */
  addresses: 2 * 2 * populationCapacity.addressKeys * addressKeyBytes,
} as const;

/** What the handler of each of the ingress's Updates may write. */
export const loads = {
  command: (request: unknown): Load => ({ bytes: canonicalBytes(request) + step.bytes, events: step.events }),
  emit: (request: unknown): Load => ({ bytes: canonicalBytes(request) + step.bytes, events: step.events }),
  /** Its addresses stand in the Update and in its shard's Activity. */
  register: (request: unknown): Load => ({ bytes: 2 * (canonicalBytes(request) + step.bytes), events: 2 * step.events }),
  /**
   * The program stands in the Update, in the Activity that starts its Workflow and, read into its summary, there again.
   * Its key records are read, measured and written, each at most `deploymentKeyRecordBytes`, by an Activity for each
   * shard they spread to, at most one a record.
   */
  registerDeployment: (request: unknown): Load => ({ bytes: 3 * canonicalBytes(request) + 3 * deploymentKeyRecordBytes, events: 80 * step.events }),
} as const;

/** The widest key records one deployment leaves: 4 Message start names, each with 64 subscribing keys of 255 bytes, and 16 keys. */
const deploymentKeyRecordBytes = 96 * 1_024;

/** Who sends an Update: a chain the fan-out has still to reach, or anyone else. */
export type Sender = "receiver" | "other";

/**
 * The Updates each needed receiver keeps from a sender. From others one more than its share, so that a receiver not yet
 * reached can still register what it commits meanwhile: refused, its Activity would back off for up to a minute, and the
 * fan-out would wait that long for it.
 */
const keeps: Readonly<Record<Sender, number>> = { receiver: updateBudget.receiver, other: updateBudget.receiver + 1 };

export class RunFence<P, S, M> {
  private accepted = 0;
  private owed: Load = { bytes: 0, events: 0 };
  /** The walk of the item in flight it was made for, and how many of its receivers were reached since. */
  private walked: { readonly current: InFlight<M>; readonly walk: FanOutWalk; readonly reached: number } | null = null;
  private readonly registered: ReturnType<typeof widestCounts>;

  /** Begins with the state the Run begins with, whose shards' counts bound those of the whole Run. */
  constructor(private readonly port: PopulationPort<P, S, M>, private readonly frame: IngressFrame, state: IngressState<M>,
    private readonly history: () => HistoryUsage) {
    this.registered = widestCounts(state, updateBudget.perRun);
  }

  get acceptedUpdates(): number {
    return this.accepted;
  }

  /** Counts an Update the Run accepted, and its load until `handled` settles. */
  async accept<R>(load: Load, handled: () => Promise<R> | R): Promise<R> {
    this.accepted += 1;
    this.owe(load, 1);
    try {
      return await handled();
    } finally {
      this.owe(load, -1);
    }
  }

  private owe(load: Load, sign: 1 | -1): void {
    this.owed = { bytes: this.owed.bytes + sign * load.bytes, events: this.owed.events + sign * load.events };
  }

  /**
   * The receivers the item in flight must still reach before the ingress could carry `state` within `frame`: 0 when it
   * could now. An item that is no fan-out yet, or whose answer has room for no further receiver, counts one until it moves on.
   */
  needed(state: IngressState<M>, frame = this.frame): number {
    const { current } = state;
    if (current === null) return 0;
    if (this.walked?.current !== current) this.walked = { current, walk: fanOutWalk(this.port, this.frame, state, current), reached: 0 };
    const { walk: { bytes, freed }, reached } = this.walked;
    const excess = besideFanOutBytes(frame, state, this.registered) + bytes + countedDigits - frame.continuationBytes;
    if (excess <= (freed[reached - 1] ?? 0)) return 0;
    // A cascade's starts may lengthen the carry before what is behind them shortens it, so only what is ahead counts.
    const last = freed.findIndex((sum, index) => index >= reached && sum >= excess);
    return Math.max(1, (last < 0 ? freed.length : last + 1) - reached);
  }

  /** Goes on with the walk in `state`, in which the next receiver committed and threw nothing. */
  reachedNext(before: IngressState<M>, state: IngressState<M>): void {
    if (this.walked === null || this.walked.current !== before.current || state.current === null) return;
    this.walked = { ...this.walked, current: state.current, reached: this.walked.reached + 1 };
  }

  /**
   * The code of what the Run lacks to hold `state` and `updates` more Updates of `sender` with `load`, `null` when the
   * invariant holds there.
   */
  lacks(state: IngressState<M>, updates: number, load: Load, sender: Sender, frame = this.frame): string | null {
    const receivers = this.needed(state, frame);
    if (this.accepted + updates + keeps[sender] * receivers > updateBudget.perRun - updateBudget.margin) return fanOutCapacityCode;
    if (receivers === 0) return null;
    const delivery = canonicalBytes(state.current?.item);
    const record = recordLoad(this.frame);
    return this.historyHolds(load.bytes + record.bytes + receiverLoad.addresses + receivers * (delivery + receiverLoad.each.bytes),
      load.events + record.events + receivers * receiverLoad.each.events) ? null : historyBudgetCode;
  }

  /** Whether the Run's history has room for `bytes` and `events` beside what the Updates being handled may write. */
  historyHolds(bytes: number, events: number): boolean {
    return historyRoom(this.frame.historyBytes, this.history(), this.owed.bytes + bytes, this.owed.events + events);
  }

  /** Whether the Run takes no Update any more, though it needs none for a fan-out. */
  get spent(): boolean {
    return this.accepted >= updateBudget.perRun - updateBudget.margin;
  }

  /** The code of what the Run lacks for the next receiver, handed `delivery`, whatever comes after it. */
  lacksNext(delivery: unknown): string | null {
    if (this.accepted > updateBudget.perRun - updateBudget.margin) return fanOutCapacityCode;
    const record = recordLoad(this.frame);
    return this.historyHolds(canonicalBytes(delivery) + receiverLoad.each.bytes + record.bytes, receiverLoad.each.events + record.events) ? null : historyBudgetCode;
  }
}

/**
 * The digits the counts of an item in flight may gain while its receivers are reached: `reached` and the answer's entries,
 * at most 1,000 each, and the answer's growth, from two digits to the six of the Query bound.
 */
export const countedDigits = 3 + 3 + 4;
