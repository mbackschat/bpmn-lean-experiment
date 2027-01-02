/**
 * The population ingress's ledger of consumed Timer start occurrences (HD2 of the
 * [rewrite proposal](../../../docs/REWRITE-2-PROPOSAL.md)): for each Timer start, the ranges of its due instants that
 * were consumed without a gap. The first range, from the start's first due instant on, is kept as its end alone, the
 * watermark; each further range lies behind one gap, dates that did not start. So a start costs entries for its gaps
 * and never for its firings: when the occurrences after a gap were listed one by one, one skipped date of a cycle of
 * five seconds filled the whole population's ledger within 5.7 hours (measured 2026-12-28).
 *
 * No occurrence ever starts twice, in whatever order the occurrences of a start arrive: what was consumed is never
 * `Unconsumed` again. While a start has at most `timerGapsPerStart` gaps, the ledger answers consumed for exactly the
 * kernel's list of consumed occurrences (`Kernel.Population.timerStart`). A further gap closes the oldest one: the
 * watermark moves to the end of the range behind it, and from then on the ledger cannot tell which dates up to the
 * watermark started, so it refuses them all as `Closed`. The host is then stricter than the kernel, which would still
 * start a date of the closed gap.
 *
 * Two ranges meet when the kernel's next due instant after the one is the first of the other. That is one step from a
 * known instant, so consuming an occurrence takes at most two steps, however old the start is and however many dates a
 * gap holds; a step of a Cron expression looks at each day at most once within the calendar's repeat (`cronNext`).
 * An instant that is no due instant lies in no range by right, but the kernel refuses it as `timer-occurrence-unknown`
 * before consumption is read (`timerStartCheck`).
 *
 * An entry holds numbers only: a start is named by its position among its deployment's Timer starts, never by its
 * identifier, so the ledger's bytes stay within a fixed width per entry whatever the identifiers' length, and its count
 * (`host.population.timerLedgerCapacity`) is reached before the continuation bound. When an entry held the identifier,
 * 255-character identifiers reached the continuation bound at the 798th start (measured 2026-12-09).
 */

/** Consumed due instants of one start that follow each other without a gap: the first and the last. */
export type TimerRange = readonly [from: number, to: number];

/**
 * The consumed occurrences of one root Timer start of one deployment: the deployment's ordinal, the start's position
 * among its Timer starts (`PopulationPort.timerStartIndex`), the last due instant of the range from its first
 * occurrence on (`null` while that one is unconsumed), `1` once a gap was closed below that watermark, and the ranges
 * behind the open gaps, ascending.
 */
export type TimerWatermark = readonly [deploymentId: number, start: number, watermark: number | null, closed: 0 | 1, ranges: readonly TimerRange[]];

export type TimerLedger = readonly TimerWatermark[];

export const emptyTimerLedger: TimerLedger = [];

/**
 * The gaps of one start that stay open, so that a date in them may still start; a further one closes the oldest. The
 * newest dates of a start, up to this many, may arrive in any order and all start, since each opens at most one gap and
 * older gaps close first. Of more dates that arrive out of order some can be lost: they are refused as `Closed` though
 * they never started. After an outage of all Workers the dates due meanwhile can arrive so, each fired by a Workflow of
 * its own: of 720 dates in one random order 366 were lost, and none when each came at most 60 places away (measured
 * 2026-12-28).
 */
export const timerGapsPerStart = 64;

/**
 * The start's next due instant strictly after `afterMs`, or its first when `afterMs` is `null`; `null` when it has no
 * further occurrence. The kernel's `timerOccurrences` answers it over the deployment's summary.
 */
export type NextOccurrence = (afterMs: number | null) => number | null;

/** What the ledger knows of one occurrence. `Closed`: it was consumed or lies in a closed gap, which are not told apart. */
export enum OccurrenceStanding {
  Unconsumed = "unconsumed",
  Consumed = "consumed",
  Closed = "closed",
}

function held(ledger: TimerLedger, deploymentId: number, start: number): TimerWatermark | undefined {
  return ledger.find(([heldDeployment, heldStart]) => heldDeployment === deploymentId && heldStart === start);
}

/** The standing of the occurrence `dueMs`, a due instant of the start at position `start`. */
export function occurrenceStanding(ledger: TimerLedger, deploymentId: number, start: number, dueMs: number): OccurrenceStanding {
  const entry = held(ledger, deploymentId, start);
  if (entry === undefined) return OccurrenceStanding.Unconsumed;
  const [, , watermark, closed, ranges] = entry;
  if (watermark !== null && dueMs <= watermark) return closed === 1 ? OccurrenceStanding.Closed : OccurrenceStanding.Consumed;
  return ranges.some(([from, to]) => from <= dueMs && dueMs <= to) ? OccurrenceStanding.Consumed : OccurrenceStanding.Unconsumed;
}

/** The ledger once the unconsumed occurrence `dueMs` is consumed: it joins the ranges it meets, or is one of its own. */
export function consumeTimer(ledger: TimerLedger, deploymentId: number, start: number, dueMs: number, next: NextOccurrence): TimerLedger {
  const entry = held(ledger, deploymentId, start);
  const [, , watermark, closed, ranges] = entry ?? [deploymentId, start, null, 0, []];
  const below = ranges.filter(([from]) => from < dueMs);
  const above = ranges.slice(below.length);
  const [following] = above;
  const meetsFollowing = following !== undefined && next(dueMs) === following[0];
  const to = meetsFollowing ? following[1] : dueMs;
  const behind = meetsFollowing ? above.slice(1) : above;
  const preceding = below.at(-1);
  const meetsPreceding = next(preceding?.[1] ?? watermark) === dueMs;
  const updated: TimerWatermark = meetsPreceding && preceding === undefined
    ? [deploymentId, start, to, closed, behind]
    : withinGaps([deploymentId, start, watermark, closed, meetsPreceding && preceding !== undefined
      ? [...below.slice(0, -1), [preceding[0], to], ...behind]
      : [...below, [dueMs, to], ...behind]]);
  return [...ledger.filter((other) => other !== entry), updated];
}

/** `entry` with its oldest gaps closed until at most `timerGapsPerStart` are open. */
function withinGaps(entry: TimerWatermark): TimerWatermark {
  const [deploymentId, start, , , ranges] = entry;
  const last = ranges[ranges.length - timerGapsPerStart - 1];
  return last === undefined ? entry : [deploymentId, start, last[1], 1, ranges.slice(-timerGapsPerStart)];
}

/** The ledger's entries, which its capacity counts: one per start, and one per range behind an open gap. */
export function timerLedgerEntries(ledger: TimerLedger): number {
  return ledger.reduce((count, [, , , , ranges]) => count + 1 + ranges.length, 0);
}

/**
 * The ledger without the starts of `superseded` deployments: once a later deployment of the same key registers, the
 * kernel checks `superseded` before `spent`, and a deployment never becomes current again, so those entries can never
 * decide a verdict.
 */
export function withoutDeployments(ledger: TimerLedger, superseded: ReadonlySet<number>): TimerLedger {
  return ledger.filter(([deploymentId]) => !superseded.has(deploymentId));
}
