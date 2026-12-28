/**
 * The port through which a caller orders and reads the drivers of a population's Timer starts. It names nothing of the
 * Temporal SDK (`timer-client.ts` realizes it).
 */
import type { TimerDriverView, TimerName, TimerOrder } from "./timer-driver.js";

/** `taken` is whether the driver is as the order wants it by this order or an earlier sending of it; `view` is how it stands. */
export interface TimerOrdered {
  readonly taken: boolean;
  readonly view: TimerDriverView;
}

export interface TimerHost {
  /**
   * Orders the driver of the Timer start, which an order on revision 0 begins, without a Worker. `null` when there is no driver
   * and the order begins none: Temporal forgets one that ended once its retention period is over, and one that runs never.
   * One that somebody ended in Temporal is none either, and an order on revision 0 begins another; what the first one started
   * stands in the population's ledger, so the second starts none of it again.
   */
  order(name: TimerName, order: TimerOrder): Promise<TimerOrdered | null>;
  /**
   * How the driver stands, `null` when there is none (`order`). One that is held names the date a release at that moment
   * would go on with. One that ended is read without a Worker.
   */
  read(name: TimerName): Promise<TimerDriverView | null>;
}
