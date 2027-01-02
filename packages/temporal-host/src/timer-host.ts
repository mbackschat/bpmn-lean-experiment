/**
 * The port through which a caller orders and reads the drivers of a population's Timer starts. It names nothing of the
 * Temporal SDK (`timer-client.ts` realizes it).
 */
import type { TimerDriverView, TimerName, TimerOrder } from "./timer-driver.js";

/**
 * `taken` is whether the driver is as the order wants it: by this order, by an earlier sending of it, or, for `replaced`, because it
 * ended so by itself. `view` is how it stands. An order that is not taken may have been before, when its driver ended since.
 */
export interface TimerOrdered {
  readonly taken: boolean;
  readonly view: TimerDriverView;
}

export interface TimerHost {
  /**
   * Orders the driver of the Timer start, which an order on revision 0 begins, without a Worker. `null` when there is no driver
   * and the order begins none: Temporal forgets one that ended once its retention period is over, and one that runs never.
   * One that somebody ended in Temporal is none either, and an order on revision 0 begins another, which starts nothing again that
   * the first one started. It knows nothing else of the first: begun `active` it takes every date since the deployment for its own,
   * so it may start one of long ago that was refused then, and count as skipped what was started. So it is begun `held` and then
   * made `active` on revision 1, which goes on with the first date after that.
   */
  order(name: TimerName, order: TimerOrder): Promise<TimerOrdered | null>;
  /**
   * How the driver stands, `null` when there is none (`order`). One that is held names the date a release at that moment
   * would go on with. One that ended is read without a Worker.
   */
  read(name: TimerName): Promise<TimerDriverView | null>;
}
