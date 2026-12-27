/**
 * The Updates a Run of the population ingress has left, and who may still use them
 * ([places for Updates](../../../docs/kernel/ARCHITECTURE-SPEC.md#places-for-updates)). Temporal takes 2,000 Updates in
 * one Run and refuses every later one, a registration a delivery under way waits for included, and a Run can end only
 * between two receivers and only once its whole carry fits. So the ingress keeps, of the Updates left, those the fan-out
 * in flight may still wait for until then: past that fence it turns every other Update away in its validator, where a
 * refused one counts nothing, and its sender makes it again until the next Run takes it.
 */
import { fanOutCapacityCode, historyBudgetCode } from "./population.js";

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
  /**
   * The history a reached receiver adds beside its delivery: the delivery's Activity, two registrations with their
   * Activities, and the Workflow Tasks between them.
   */
  receiverBytes: 4_096,
  receiverEvents: 30,
} as const;

/**
 * Whether a Run that accepted `accepted` Updates takes one the item in flight does not wait for, when that item must
 * reach `receivers` more receivers before the Run can end, and `resuming` while such a Run has not acted.
 */
export function takesOthers(accepted: number, receivers: number, resuming: boolean): boolean {
  return accepted < (resuming ? updateBudget.resumed : updateBudget.perRun - updateBudget.margin - updateBudget.receiver * receivers);
}

/**
 * The code of what a Run that accepted `accepted` Updates lacks to reach `receivers` receivers, each handed a delivery of
 * `deliveryBytes`, before it can end: Updates, or Event History, which `historyHolds` measures. `null` when it holds them.
 */
export function runLacks(accepted: number, receivers: number, deliveryBytes: number,
  historyHolds: (bytes: number, events: number) => boolean): string | null {
  if (accepted + updateBudget.receiver * receivers > updateBudget.perRun - updateBudget.margin) return fanOutCapacityCode;
  return historyHolds(receivers * (deliveryBytes + updateBudget.receiverBytes), receivers * updateBudget.receiverEvents)
    ? null : historyBudgetCode;
}
