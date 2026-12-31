/**
 * What a nearly full Run of a process chain answers to each way in: the one place that says so. The marks and why each stands
 * where it does are in `capacity.ts`; what a Run past one still takes is an input that frees it (`frees`). An Activity's answer, which
 * the Run waits for itself, and the Signal `emitSettled`, which the server records without asking, have no line, since nothing refuses them.
 */
import { CapacityBound, deliveryFence, fullRun, historyFence, historySpent, placeFence, populationFence, timerFence, updateFence, type RunUsage } from "./capacity.js";
import { awaited, hasEnded } from "./host-machine.js";
import type { HostView } from "./port.js";

/** The ways into a Run that it may refuse, and the one that it holds back itself. */
export enum WayIn {
  /** A caller's new input. */
  CallersInput = "callersInput",
  /** A caller's input or release that the Run remembers, which only asks for its answer again. */
  Repeated = "repeated",
  /** A caller's wait for the answer to its start. */
  Settle = "settle",
  /** A person's new release of a held step. */
  HoldRelease = "holdRelease",
  /** A Message or Signal of the population. */
  Delivery = "delivery",
  /** The population's question what its start did. */
  StartQuestion = "startQuestion",
  /** The ingress hands deferred emits back. */
  Wake = "wake",
  /** The firing of a model's Timer or automatic step that the Run set before it passed its first mark. */
  EarlyTimer = "earlyTimer",
  /** The firing of one that it set later. */
  LateTimer = "lateTimer",
  /** The Run's own Timer, which offers a deferred emit again. */
  OwnOffer = "ownOffer",
}

export enum Room {
  Take = "take",
  /** Taken only if that ends the instance or withdraws an Activity under way. Else a sender is refused, and a Timer waits for the next Run (`waiting-timers.ts`). */
  TakeIfItFrees = "takeIfItFrees",
  /** Whoever sent it may send the same again once the Run went on. The Run does the same as at `RefuseForGood`; only the sender's part differs. */
  RefuseForNow = "refuseForNow",
  /** Nobody sends it again. */
  RefuseForGood = "refuseForGood",
  /** It comes later by itself. */
  Wait = "wait",
}

/** An answer other than `Take`, with the mark that the Run has passed. */
export interface Past<R extends Room, M extends CapacityBound = CapacityBound> {
  readonly room: R;
  readonly mark: M;
}
interface Taken {
  readonly room: Room.Take;
}
/** An answer that asks for no look at what the way in would do. */
export type Outright = Taken | Past<Room.RefuseForNow> | Past<Room.RefuseForGood>;
/** An answer that asks for that look past the mark. */
export type Judging<M extends CapacityBound = CapacityBound> = Taken | Past<Room.TakeIfItFrees, M>;
export type RoomAnswer = Outright | Judging | Past<Room.Wait>;

/** What the present Run used and took from outside, and how many Updates of callers are under way. */
export interface RoomUse extends RunUsage {
  /** As `chainRolloverDue` counts it: a Run that took nothing yet is not past its history's mark. */
  readonly taken: number;
  readonly inFlight: number;
}

const taken: Taken = { room: Room.Take };
const past = <R extends Exclude<Room, Room.Take>, M extends CapacityBound>(mark: M | null, room: R): Taken | Past<R, M> => mark === null ? taken : { room, mark };

/** The mark past which the Run takes the way in only if it frees the Run, `null` where the Run takes it as it is. */
export const freeingMark = <M extends CapacityBound>(answer: Judging<M>): M | null => answer.room === Room.Take ? null : answer.mark;

/**
 * What a Run answers to each way in. The marks are read at each call. The compiler asks for a line for each `WayIn`, for a
 * validator for each Update of the population (`populationValidators`), and, where a line changes between an answer that
 * refuses outright, one that is judged and one that waits, for what its reader does then. It does not ask a new Update of
 * callers for a way in: only a test sees that every Update has a validator (`run-room.test.ts`), and none that it asks here.
 */
export const runRoom = {
  // The places first: they are asked before the input is judged, which is what makes one that frees the Run.
  [WayIn.CallersInput]: (use: RoomUse) => {
    const place = past(placeFence(use.inFlight), Room.RefuseForNow);
    return place.room === Room.Take ? past(fullRun(use.taken, use), Room.TakeIfItFrees) : place;
  },
  // Not at the history's mark: Temporal records each remembered input at most once in a Run, so the ledger bounds the repeats.
  [WayIn.Repeated]: ({ updates, inFlight }: RoomUse) => past(updateFence(updates, inFlight), Room.RefuseForNow),
  [WayIn.Settle]: ({ updates, inFlight }: RoomUse) => past(updateFence(updates, inFlight), Room.RefuseForNow),
  // Not judged for whether it frees the Run: a service step let go on is one more Activity that the Run waits for.
  [WayIn.HoldRelease]: (use: RoomUse) => past(updateFence(use.updates, use.inFlight) ?? historyFence(use.taken, use), Room.RefuseForNow),
  [WayIn.Delivery]: (use: RoomUse) => past(deliveryFence(use.taken, use), Room.TakeIfItFrees),
  // It takes a place that is left past the population's mark, since it is asked once, by an identifier of its own.
  [WayIn.StartQuestion]: (_use: RoomUse) => taken,
  // At the number of Updates alone. The Run offers again by itself, but in a spent history only once a day (`offerPauseMs`),
  // so a wake refused at the history's mark would delay the Signals of the instance by up to a day.
  [WayIn.Wake]: ({ updates }: RoomUse) => past(populationFence(updates), Room.RefuseForGood),
  [WayIn.EarlyTimer]: (use: RoomUse) => past(timerFence(use.taken, use, false), Room.TakeIfItFrees),
  [WayIn.LateTimer]: (use: RoomUse) => past(timerFence(use.taken, use, true), Room.TakeIfItFrees),
  [WayIn.OwnOffer]: (use: RoomUse) => past(historySpent(use) ? CapacityBound.History : null, Room.Wait),
} satisfies Readonly<Record<WayIn, (use: RoomUse) => RoomAnswer>>;

/**
 * Whether the step from `before` to `after` brings a full Run nearer to its end: the instance has ended, or an Activity under way
 * that it still waits for now is wanted no more. One Activity is enough, since several services may hang side by side, each
 * with a way out of its own. A full Run begins no further one (`workflow-host.ts`, `reconcile`), but for the steps a person
 * released before, so it takes at most as many such steps as Activities are under way, 32 (`pendingActivities`), also where a step leads
 * back to its service.
 */
export function frees(before: HostView | null, after: HostView, underWay: Iterable<string>): boolean {
  return hasEnded(after) || before !== null && [...underWay].some((key) => awaited(before, { key }) !== null && awaited(after, { key }) === null);
}
