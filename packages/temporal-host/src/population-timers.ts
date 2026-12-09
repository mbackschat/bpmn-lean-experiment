/**
 * The population ingress's ledger of consumed Timer start occurrences, kept as one watermark per Timer start (HD2 of
 * the [rewrite proposal](../../../docs/REWRITE-2-PROPOSAL.md)): the occurrences a start consumed form a prefix of its
 * due instants up to the watermark, and the occurrences consumed past that prefix are listed. An hourly cycle fired in
 * order keeps one entry however long it runs, where a list of occurrences reached the continuation bound at its 3,829th
 * firing (T48). What the ledger answers consumed is exactly the kernel's list of consumed occurrences
 * (`Kernel.Population.timerStart`): every due instant up to the watermark was consumed, and an instant that is no due
 * instant is refused by the kernel as `timer-occurrence-unknown` before consumption is read (`timerStartCheck`).
 */

/** The consumed occurrences of one root Timer start of one deployment. */
export interface TimerWatermark {
  readonly deploymentId: number;
  readonly startEvent: string;
  /** The last due instant of the consumed prefix of the start's occurrences, `null` while its first is unconsumed. */
  readonly watermark: number | null;
  /** The occurrences consumed past the prefix, ascending. */
  readonly above: readonly number[];
}

export type TimerLedger = readonly TimerWatermark[];

export const emptyTimerLedger: TimerLedger = [];

/**
 * The start's next due instant strictly after `afterMs`, or its first when `afterMs` is `null`; `null` when it has no
 * further occurrence. The kernel's `timerOccurrences` answers it over the deployment's summary.
 */
export type NextOccurrence = (afterMs: number | null) => number | null;

function held(ledger: TimerLedger, deploymentId: number, startEvent: string): TimerWatermark | undefined {
  return ledger.find((entry) => entry.deploymentId === deploymentId && entry.startEvent === startEvent);
}

/** Whether the occurrence `dueMs`, a due instant of the start, already started an instance. */
export function timerConsumed(ledger: TimerLedger, deploymentId: number, startEvent: string, dueMs: number): boolean {
  const entry = held(ledger, deploymentId, startEvent);
  if (entry === undefined) return false;
  return (entry.watermark !== null && dueMs <= entry.watermark) || entry.above.includes(dueMs);
}

/**
 * The ledger once the unconsumed occurrence `dueMs` is consumed: the next due instant moves the watermark, which then
 * absorbs every listed occurrence that continues the prefix; any other is listed.
 */
export function consumeTimer(ledger: TimerLedger, deploymentId: number, startEvent: string, dueMs: number, next: NextOccurrence): TimerLedger {
  const entry = held(ledger, deploymentId, startEvent) ?? { deploymentId, startEvent, watermark: null, above: [] };
  let watermark = entry.watermark;
  let above = [...entry.above, dueMs].sort((left, right) => left - right);
  for (let following = next(watermark); following !== null && above[0] === following; following = next(watermark)) {
    watermark = following;
    above = above.slice(1);
  }
  const updated: TimerWatermark = { deploymentId, startEvent, watermark, above };
  return [...ledger.filter((other) => other !== entry), updated];
}

/** The ledger's entries, which its capacity counts: one per start, and one per occurrence consumed past its prefix. */
export function timerLedgerEntries(ledger: TimerLedger): number {
  return ledger.reduce((count, entry) => count + 1 + entry.above.length, 0);
}

/**
 * The ledger without the starts of `superseded` deployments: once a later deployment of the same key registers, the
 * kernel checks `superseded` before `spent`, and a deployment never becomes current again, so those entries can never
 * decide a verdict.
 */
export function withoutDeployments(ledger: TimerLedger, superseded: ReadonlySet<number>): TimerLedger {
  return ledger.filter((entry) => !superseded.has(entry.deploymentId));
}
