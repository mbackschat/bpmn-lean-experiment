/**
 * What a nearly full Run of a process chain answers to each way in: the one place that says so. The marks and why each stands
 * where it does are in `capacity.ts`; what a Run past one still takes, an input that frees it, is judged in `workflow-host.ts`
 * (`freesRun`). What the Run waits for itself, an Activity's answer or a Timer, and the Signal `emitSettled`, which the server
 * records without asking, have no line, since nothing refuses them.
 */
import { CapacityBound, fullRun, historyFence, historySpent, placeFence, populationFence, updateFence, type RunUsage } from "./capacity.js";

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
  /** That the ingress was refused a registration that this Run handed over. */
  RefusedRegistration = "refusedRegistration",
  /** The ingress hands deferred emits back. */
  Wake = "wake",
  /** The Run's own Timer, which offers a deferred emit again. */
  OwnOffer = "ownOffer",
}

export enum Room {
  Take = "take",
  /** Taken only if that ends the instance or withdraws an Activity under way. */
  TakeIfItFrees = "takeIfItFrees",
  /** Whoever sent it may send the same again once the Run went on. */
  RefuseForNow = "refuseForNow",
  /** Nobody sends it again. */
  RefuseForGood = "refuseForGood",
  /** It comes later by itself. */
  Wait = "wait",
}

/** An answer other than `Take`, with the mark that the Run has passed. */
export interface Past<R extends Room> {
  readonly room: R;
  readonly mark: CapacityBound;
}
interface Taken {
  readonly room: Room.Take;
}
/** An answer that asks for no look at what the way in would do. */
export type Outright = Taken | Past<Room.RefuseForNow> | Past<Room.RefuseForGood>;
/** An answer that asks for that look past the mark. */
export type Judging = Taken | Past<Room.TakeIfItFrees>;
export type RoomAnswer = Outright | Judging | Past<Room.Wait>;

/** What the present Run used and took from outside, and how many Updates of callers are under way. */
export interface RoomUse extends RunUsage {
  /** As `chainRolloverDue` counts it: a Run that took nothing yet is not past its history's mark. */
  readonly taken: number;
  readonly inFlight: number;
}

const taken: Taken = { room: Room.Take };
const past = <R extends Exclude<Room, Room.Take>>(mark: CapacityBound | null, room: R): Taken | Past<R> => mark === null ? taken : { room, mark };

/** The mark past which the Run takes the way in only if it frees the Run, `null` where the Run takes it as it is. */
export const freeingMark = (answer: Judging): CapacityBound | null => answer.room === Room.Take ? null : answer.mark;

/**
 * What a Run answers to each way in. No line is left out, and each line's type says which answers it may give, so that whoever
 * adds a way in, or has one answered otherwise, is asked by the compiler what becomes of it. The marks are read at each call.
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
  [WayIn.Delivery]: ({ updates }: RoomUse) => past(populationFence(updates), Room.TakeIfItFrees),
  // Both take the places that are left past the population's mark: the one is asked once by an identifier of its own, the
  // other comes once at most for each delivery that the Run took.
  [WayIn.StartQuestion]: (_use: RoomUse) => taken,
  [WayIn.RefusedRegistration]: (_use: RoomUse) => taken,
  // At the number of Updates alone. The Run offers again by itself, but in a spent history only once a day (`offerPauseMs`),
  // so a wake refused at the history's mark would delay the Signals of the instance by up to a day.
  [WayIn.Wake]: ({ updates }: RoomUse) => past(populationFence(updates), Room.RefuseForGood),
  [WayIn.OwnOffer]: (use: RoomUse) => past(historySpent(use) ? CapacityBound.History : null, Room.Wait),
} satisfies Readonly<Record<WayIn, (use: RoomUse) => RoomAnswer>>;
