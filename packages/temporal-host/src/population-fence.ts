/**
 * What a Run of the population ingress has left, and the one judge of everything it takes
 * ([places for Updates](../../../docs/kernel/ARCHITECTURE-SPEC.md#places-for-updates)). Temporal takes 2,000 Updates in
 * one Run and refuses every later one, one a receiver of the fan-out brings included; it ends a Run whose Event
 * History passes a limit; and a Run can continue as new only between two receivers of a fan-out, once its whole carry fits.
 *
 * The carry of a fan-out shrinks with each instance reached, and may grow with each start, whose entry holds its
 * identity: it may fit at the scan, not fit for some receivers and fit again (`Stretches`).
 *
 * The invariant: the Run has left what every receiver may use that must still be reached before the carry fits, or fits
 * again (`lacks`), and a fresh Run holds as much for each such stretch further on. The scan establishes it or the
 * command is refused before its first receiver. Then three things change either side of it. A receiver that commits and
 * throws nothing uses at most its own share and lowers the need by one, since `fanOutWalk` counted what it frees; one
 * that fails may free less, so the need may stay. A receiver that leads into a stretch begins its need: where this Run
 * lacks it, the next Run begins first (`rollsBefore`). And an input taken uses an Update and some history, and may
 * lengthen the carry, so the need: a command, an emit, a deployment, and not a registration, whose shard's count is held
 * at its widest, as is what the ingress remembers of receivers that fail. Each is judged here with the state it would leave, and turned away when the invariant would not hold
 * there. So a broadcast whose receivers all commit and throw nothing reaches them all or is refused first. What may break
 * it: receivers that throw, since the need grows by what they threw, or that fail, one halted because its registration was
 * refused included, which takes a notice and its removal more; an evaluation whose starts pass, since
 * a stretch is judged as if all of them committed and ends with the answer's room for that, so it may be longer; and a
 * chain that commits about `margin` further inputs during one delivery.
 *
 * What a hand-off interrupts (`InFlight.resumes`) goes on in the same Run where it cannot be carried, so the walk leads
 * from the last receiver of one item to the first that the item behind it has still to reach. Whom the hand-off reaches is
 * known only once it is under way, like what a receiver throws: it may take what others were refused, one Update for each
 * receiver still needed. What a longer one takes beyond that, the items behind it lack, and it may stop part way itself.
 *
 * What receivers threw is looked up beside that, and where the Run's history ends first, the cascade ends with one read of
 * all it has still to look up (`population-closing.ts`). The Run holds the room for that read from the scan to the last
 * receiver: a page is read, and a receiver reached, only where the read's requests still fit after it (`scanHolds`,
 * `lacksNext`). So past the budget come once a Run what its last receiver threw, that again, and one answer.
 *
 * An Update is taken only where the history holds it beside all that is under way, whether or not a fan-out needs
 * receivers (`admits`): what the handlers may still write, what the driver's action may (`holding`) and that closing read.
 * An action may take minutes, and the Run cannot end meanwhile. Whoever is refused makes its Update again and reaches the
 * next Run, since a history that has no room for an Update is far past what the server suggests to end a Run at, a tenth
 * of the budget: the Run ends after the action, which waits for no Update refused here, as the chain it reaches registers,
 * asks and offers without this judgement. An idle Run sees the suggestion only as an Update that it takes
 * begins or ends, for no condition reads what a refused one refreshes (`workflow-host.ts`, `mustEnd`): a budget within one
 * such step of the suggestion could refuse everybody for good.
 */
import { canonicalBytes } from "./capacity.js";
import { closingBytes } from "./population-closing.js";
import { besideFanOutBytes, carriedItem, fanOutWalk, widestCounts, type FanOutWalk, type IngressFrame } from "./population-carry.js";
import { historyRoom, type HistoryUsage } from "./population-history.js";
import { allInFlight, fanOutCapacityCode, historyBudgetCode, itemsInFlight, populationCapacity, thrownAhead, type InFlight, type IngressState } from "./population.js";
import { closedRegistryShards } from "./population-shards.js";
import type { PopulationPort } from "./port.js";

export const updateBudget = {
  /** `history.maxTotalUpdates`, refused as FAILED_PRECONDITION past it (Temporal Server 1.31.2). */
  perRun: 2_000,
  /**
   * What a reached chain may bring the ingress at most: the registration it had under way when the delivery came, and its
   * question for the verdict on the one its answer handed over, for the waits it holds then or its removal.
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

export const noLoad: Load = { bytes: 0, events: 0 };

/** An Update's own two events and the Workflow Task that takes it, or an Activity's three and the Workflow Task it wakes. */
const step: Load = { bytes: 1_024, events: 6 };

/**
 * What recording the command's answer writes once its last receiver was reached, an Activity whose request holds the
 * answer and whose result the record that stands (`population-record.ts`): an answer fits the Query bound, and a
 * hand-off, which writes less, counts as much.
 */
const recordLoad = (frame: IngressFrame): Load => ({ bytes: 2 * frame.queryBytes + step.bytes, events: step.events });

/** An address key as a shard takes it at its widest, a Message's channel and name, and its comma. */
export const addressKeyBytes = 102;

export const receiverLoad = {
  /**
   * The delivery beside its own bytes; the registration under way, an Update and an Activity; and the one its answer hands
   * over, an Activity, with the Update by which the chain asks for the verdict on it. Each beside its addresses.
   */
  each: { bytes: 5 * step.bytes, events: 5 * step.events } satisfies Load,
  /**
   * The addresses of those registrations, for all receivers together: the population holds at most
   * `populationCapacity.addressKeys`, before the deliveries and after them. Before, each stands in an Update and in the
   * request of its shard's Activity, and after in the delivery's result and in that request: the chain that registers
   * them once more names what it handed over (`registrationVerdict`) instead of repeating it. A name this Run does not
   * know is refused, which writes nothing, and is one of a reach before, whose registration follows whole as one under way.
   */
  addresses: 2 * 2 * populationCapacity.addressKeys * addressKeyBytes,
  /** The Activities that start and open the registry shard of its registrations, unless it is open. */
  opening: { bytes: 2 * step.bytes, events: 2 * step.events } satisfies Load,
} as const;

/** What opening the registry shards of `receivers` chains may write. */
function opening<M>({ shards }: IngressState<M>, receivers: number): Load {
  const opened = Math.min(receivers, closedRegistryShards(shards));
  return { bytes: opened * receiverLoad.opening.bytes, events: opened * receiverLoad.opening.events };
}

/** What the handler of each of the ingress's Updates may write. */
export const loads = {
  command: (request: unknown): Load => ({ bytes: canonicalBytes(request) + step.bytes, events: step.events }),
  emit: (request: unknown): Load => ({ bytes: canonicalBytes(request) + step.bytes, events: step.events }),
  registrationVerdict: (request: unknown): Load => ({ bytes: canonicalBytes(request) + step.bytes, events: step.events }),
  /** Its addresses stand in the Update and in its shard's Activity, before which two others may open the shard. */
  register: (request: unknown): Load => ({ bytes: 2 * (canonicalBytes(request) + step.bytes) + receiverLoad.opening.bytes, events: 2 * step.events + receiverLoad.opening.events }),
  /**
   * The program stands in the Update, in the Activity that judges it, in the one that starts its Workflow and, read into its summary, there again.
   * What it was assembled for stands in the Update alone, and its keys and their newest versions, no longer together than that is
   * three times, in one more Activity. Its request's record is looked for twice. Its key records are read, measured and written, each at most `deploymentKeyRecordBytes`, by an Activity for each
   * shard they spread to, at most one a record, and two more Activities open each shard that a record is the first of.
   */
  registerDeployment: (request: unknown): Load => ({ bytes: 4 * canonicalBytes(request) + 3 * deploymentKeyRecordBytes + (3 + 2 * writtenShards) * step.bytes, events: (83 + 2 * writtenShards) * step.events }),
} as const;

/** The widest key records one deployment leaves: 4 Message start names, each with 64 subscribing keys of 255 bytes, and 16 keys. */
export const deploymentKeyRecordBytes = 96 * 1_024;

/** The most key shards one deployment writes: for its keys, the names its version before and it subscribe, and its request. */
const writtenShards = populationCapacity.deploymentKeys + 2 * populationCapacity.deploymentMessageStarts + 1;

/** Who sends an Update: a chain the fan-out has still to reach, or anyone else. */
export type Sender = "receiver" | "other";

/**
 * The Updates each needed receiver keeps from a sender. From others one more than its share, so that a receiver not yet
 * reached can still register what it commits meanwhile: refused, its Activity would back off for up to a minute, and the
 * fan-out would wait that long for it.
 */
const keeps: Readonly<Record<Sender, number>> = { receiver: updateBudget.receiver, other: updateBudget.receiver + 1 };

/**
 * The stretches of a fan-out's receivers over which the ingress cannot carry it, each the receivers from the last state
 * it can to the next: `now` the one the fan-out is in, or its next receiver leads into, and `later` the longest of the
 * others; 0 without one.
 */
interface Stretches {
  readonly now: number;
  readonly later: number;
}

/** The stretches of a walk that has freed `freed` bytes, and `ahead` after each further receiver, where the ingress can carry it once `excess` are. */
function stretches(freed: number, ahead: readonly number[], excess: number): Stretches {
  let carried = excess <= freed;
  let [now, later, receivers] = [0, 0, 0];
  for (const [index, sum] of ahead.entries()) {
    const carries = excess <= sum;
    receivers += 1;
    // After its last receiver the item settles, whatever it weighs.
    if (carries || index === ahead.length - 1) {
      if (!carried || !carries) {
        if (receivers === index + 1) now = receivers;
        else later = Math.max(later, receivers);
      }
      [carried, receivers] = [true, 0];
    } else carried = false;
  }
  return { now, later };
}

/**
 * Where the item in flight stands on the walk made of it, which goes on through what it interrupts. The walk takes every
 * receiver for one that commits, so it may end where the answer has no more room for such entries, while the fan-out goes
 * on because some passed or failed: past the item's last receiver the walk tells nothing and is made anew.
 */
interface Walked<M> {
  readonly current: InFlight<M>;
  /** The bytes of the item the walk was made of. */
  readonly bytes: number;
  /** The bytes gone since, as the walk told, and those gone after each receiver it still tells of. */
  readonly freed: number;
  readonly ahead: readonly number[];
  /** How many of those ahead are the item's own; the others are of what it interrupts. */
  readonly own: number;
  /** What the item weighs beyond that, `null` until measured. */
  readonly beyond: number | null;
}

export class RunFence<P, S, M> {
  private accepted = 0;
  private owed: Load = { bytes: 0, events: 0 };
  private walked: Walked<M> | null = null;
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
    return this.holding(load, handled);
  }

  /** `work`, an Update's handler or an action of the driver, which may write `load` until it settles. */
  async holding<R>(load: Load, work: () => Promise<R> | R): Promise<R> {
    this.owe(load, 1);
    try {
      return await work();
    } finally {
      this.owe(load, -1);
    }
  }

  private owe(load: Load, sign: 1 | -1): void {
    this.owed = { bytes: this.owed.bytes + sign * load.bytes, events: this.owed.events + sign * load.events };
  }

  private walkOf(current: InFlight<M>): Walked<M> {
    if (this.walked?.current !== current) {
      const { bytes, freed } = fanOutWalk(this.port, this.frame, current);
      this.walked = { current, bytes, freed: 0, ahead: this.walkOn(current, bytes, freed), own: freed.length, beyond: 0 };
    }
    return this.walked;
  }

  /** `freed`, the walk of `current`, whose carry has `bytes`, and what is gone after each receiver of what it interrupts. An item that tells of none counts as one. */
  private walkOn(current: InFlight<M>, bytes: number, freed: readonly number[]): readonly number[] {
    const ahead = freed.length === 0 ? [0] : [...freed];
    for (let { resumes } = current; resumes !== null; { resumes } = resumes) {
      const behind = fanOutWalk(this.port, this.frame, resumes);
      // After its last receiver the item settles, which leaves the one it interrupted.
      const settled = bytes - behind.bytes;
      ahead[ahead.length - 1] = settled;
      ahead.push(...(behind.freed.length === 0 ? [0] : behind.freed).map((sum) => settled + sum));
    }
    return ahead;
  }

  /** The bytes the item in flight must have freed on its walk before the ingress could carry `state`. */
  private excess(state: IngressState<M>, walked: Walked<M>, frame: IngressFrame): number {
    const { current, bytes, freed } = walked;
    const beyond = walked.beyond ?? canonicalBytes(carriedItem(this.port, current)) - (bytes - freed);
    this.walked = { ...walked, beyond };
    return besideFanOutBytes(frame, state, this.registered) + bytes + beyond + countedDigits - frame.continuationBytes;
  }

  private stretches(state: IngressState<M>, frame: IngressFrame): Stretches {
    if (state.current === null) return { now: 0, later: 0 };
    const walked = this.walkOf(state.current);
    return stretches(walked.freed, walked.ahead, this.excess(state, walked, frame));
  }

  /** Whether the ingress can carry `state` within `frame` now. */
  fits(state: IngressState<M>, frame = this.frame): boolean {
    if (state.current === null) return true;
    const walked = this.walkOf(state.current);
    return this.excess(state, walked, frame) <= walked.freed;
  }

  /**
   * Whether the next Run should begin before the next receiver: the ingress can carry `state` within `frame` now and not
   * once that receiver was reached, and a fresh Run holds the receivers until it can again, which this one does not.
   */
  rollsBefore(state: IngressState<M>, frame = this.frame): boolean {
    if (state.current === null) return false;
    const { freed, ahead: [next] } = this.walkOf(state.current);
    // Only a receiver that lengthens the carry does, which spares every other the measure.
    if (next === undefined || next >= freed || !this.fits(state, frame)) return false;
    const { now } = this.stretches(state, frame);
    return now > 0 && this.lacksFor(state, now, 0, noLoad, "receiver") !== null && this.freshLacks(state, now) === null;
  }

  /** Goes on with the walk in `state`, in which the next receiver threw nothing; `committed` as the walk told, or else measured when it is asked. */
  reachedNext(before: IngressState<M>, state: IngressState<M>, committed: boolean): void {
    const { walked } = this;
    const current = state.current;
    if (walked === null || walked.current !== before.current || current?.phase.kind !== "fanOut") return;
    const [[freed], ahead] = [walked.ahead, walked.ahead.slice(1)];
    const own = walked.own - 1;
    // Nor does the walk tell of a fan-out that stopped here, which reaches none of those ahead.
    this.walked = freed === undefined || own <= 0 || current.phase.stop !== null ? null
      : { ...walked, current, freed, ahead, own, beyond: committed ? walked.beyond : null };
  }

  /**
   * The code of what the Run lacks to hold `state` and `updates` more Updates of `sender` with `load`, `null` when the
   * invariant holds there.
   */
  lacks(state: IngressState<M>, updates: number, load: Load, sender: Sender, frame = this.frame): string | null {
    const { now, later } = this.stretches(state, frame);
    return this.lacksFor(state, now, updates, load, sender) ?? (later === 0 ? null : this.freshLacks(state, later));
  }

  /**
   * Whether the Run takes an Update of `sender` with `load` that leaves `state`. It leaves the walk as it was: validators ask,
   * a rebuild of the Run runs none, and what one measured may differ by a few bytes from what the Run goes on with.
   */
  admits(state: IngressState<M>, load: Load, sender: Sender, frame = this.frame): boolean {
    const { walked } = this;
    try {
      return this.lacks(state, 1, load, sender, frame) === null && this.historyHolds(load.bytes + this.closing(state), load.events);
    } finally {
      this.walked = walked;
    }
  }

  /** The code of what this Run lacks to reach `receivers` of `state`'s fan-out beside those `updates`. */
  private lacksFor(state: IngressState<M>, receivers: number, updates: number, load: Load, sender: Sender): string | null {
    if (this.accepted + updates + keeps[sender] * receivers > updateBudget.perRun - updateBudget.margin) return fanOutCapacityCode;
    if (receivers === 0) return null;
    const fanOut = this.fanOutLoad(state, receivers);
    return this.historyHolds(load.bytes + fanOut.bytes, load.events + fanOut.events) ? null : historyBudgetCode;
  }

  /** The code of what a Run that begins with `state` lacks to reach `receivers` of its fan-out. */
  private freshLacks(state: IngressState<M>, receivers: number): string | null {
    if (updateBudget.resumed + updateBudget.receiver * receivers > updateBudget.perRun - updateBudget.margin) return fanOutCapacityCode;
    const fanOut = this.fanOutLoad(state, receivers);
    // Its history begins with the carry, at most at its bound.
    return historyRoom(this.frame.historyBytes, { bytes: this.frame.continuationBytes + step.bytes, events: step.events }, fanOut.bytes, fanOut.events)
      ? null : historyBudgetCode;
  }

  /** What reaching `receivers` of `state`'s fan-out may write, each as much as the widest item in flight takes, and the record after them. */
  private fanOutLoad(state: IngressState<M>, receivers: number): Load {
    const record = recordLoad(this.frame);
    const opened = opening(state, receivers);
    return { bytes: record.bytes + receiverLoad.addresses + receivers * (Math.max(0, ...itemsInFlight(state).map(canonicalBytes)) + receiverLoad.each.bytes) + opened.bytes,
      events: record.events + receivers * receiverLoad.each.events + opened.events };
  }

  /** Whether the Run's history has room for `bytes` and `events` beside what the Updates being handled and the driver's action may write. */
  historyHolds(bytes: number, events: number): boolean {
    return historyRoom(this.frame.historyBytes, this.history(), this.owed.bytes + bytes, this.owed.events + events);
  }

  /** Whether the history has room for a scan's `bytes` and `events` beside the reads that would close `state`'s cascades. */
  scanHolds(state: IngressState<M>, bytes: number, events: number): boolean {
    return this.historyHolds(bytes + this.closing(state), events);
  }

  /** One read for each cascade in flight, since one that is interrupted may have Signals to look up as well. */
  private closing(state: IngressState<M>): number {
    return allInFlight(state).reduce((bytes, current) => bytes + closingBytes(this.frame.population, state.currentIds, thrownAhead(this.port, { current })), 0);
  }

  /** Whether the Run takes no Update any more, though it needs none for a fan-out. */
  get spent(): boolean {
    return this.accepted >= updateBudget.perRun - updateBudget.margin;
  }

  /** The code of what the Run lacks for the next receiver of `state`, handed `delivery`, and the read that closes the cascade behind it. */
  lacksNext(delivery: unknown, state: IngressState<M>): string | null {
    if (this.accepted > updateBudget.perRun - updateBudget.margin) return fanOutCapacityCode;
    const { bytes, events } = this.actionLoad(delivery, state);
    return this.historyHolds(bytes + this.closing(state), events) ? null : historyBudgetCode;
  }

  /** What the driver's `action` that is no scan may write, and the record after it; what a receiver throws may pass it once a Run. */
  actionLoad(action: unknown, state: IngressState<M>): Load {
    const record = recordLoad(this.frame);
    const opened = opening(state, 1);
    return { bytes: canonicalBytes(action) + receiverLoad.each.bytes + opened.bytes + record.bytes,
      events: receiverLoad.each.events + opened.events + record.events };
  }
}

/**
 * The digits the counts of an item in flight may gain while its receivers are reached: `reached` and the answer's entries,
 * at most 1,000 each, and the answer's growth, from two digits to the six of the Query bound.
 */
export const countedDigits = 3 + 3 + 4;
