/**
 * The population ingress's Event History budget ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress),
 * CIB-LIM-0158). Each page a scan reads is an Activity result in the ingress's Event History, and a scan is one driver
 * action, which no Continue-As-New can split, so a scan alone could take a Run past the limits at which Temporal ends
 * it. The ingress therefore reads each page only while the Run's actual history leaves room for it under this budget,
 * and rolls over before a scan, where it can carry the item in flight, once the room left is less than a capped scan's
 * widest answer.
 */
import { canonicalBytes } from "./capacity.js";
import type { ScanRequest } from "./population-contract.js";
import { populationCapacity, type Answer, type SignalScan } from "./population.js";
import { scanPageBytes, scanPageEnvelopeBytes, scanPages, type ScanCursor, type ScanPage } from "./population-scan.js";

const MiB = 1_048_576;

/**
 * The budget is 80% of Temporal's `limit.historySize.error` (50 MiB) and `limit.historyCount.error` (51,200 events),
 * past which the server terminates the Workflow Execution (temporalio/documentation at
 * 16c1899a0380eaf3457a0b163b2b2b2232c39a5d, `docs/references/dynamic-configuration.mdx` lines 212 and 214); the rest
 * holds what the room check does not count: each event's own attributes and the one least scan a stopped cascade reads
 * (`leastScanPages`).
 */
export const historyBudget = {
  bytes: 40 * MiB,
  events: 40_960,
  /**
   * The room a scan needs before it starts: the widest answer a capped scan records, 1,000 receivers of 12,796 bytes
   * each (one receiver a chain, its identity and element identifier at their bounds; measured 2026-12-09) and the page
   * that passes the cap, about 13.8 MB.
   */
  scanHeadroomBytes: 14 * MiB,
  /** A page's Activity scheduled, started and completed, and the Workflow Task its result wakes, scheduled, started and completed. */
  pageEvents: 6,
} as const;

/** The events of `scanHeadroomBytes` in whole pages. */
export const scanHeadroomEvents = Math.ceil(historyBudget.scanHeadroomBytes / scanPageBytes) * historyBudget.pageEvents;

/** A Run's Event History so far, as `workflowInfo()` reads it after the last activation. */
export interface HistoryUsage {
  readonly bytes: number;
  readonly events: number;
}

/** Whether a Run at `usage` stays within `budgetBytes` and the event budget once it records `bytes` and `events` more. */
export function historyRoom(budgetBytes: number, usage: HistoryUsage, bytes: number, events: number): boolean {
  return usage.bytes + bytes <= budgetBytes && usage.events + events <= historyBudget.events;
}

/** The most one scan page adds to the history: its request, recorded when scheduled, and its result. */
export function scanPageCost(request: unknown): number {
  return canonicalBytes(request) + scanPageBytes + scanPageEnvelopeBytes;
}

/**
 * The byte budget under `lowered`, the test-only override of `PopulationIngressArgs.historyBytes`, which may only lower
 * `historyBudget.bytes`.
 */
export function historyBound(lowered: number | null): number {
  return lowered === null ? historyBudget.bytes : Math.min(lowered, historyBudget.bytes);
}

/** The override the ingress's argument carries for the byte budget `bytes`: `null` unless a test lowered it. */
export function loweredHistory(bytes: number): number | null {
  return bytes < historyBudget.bytes ? bytes : null;
}

/** What a scan needs of its Run: the room its history leaves, and whether rolling over would give it more. */
export interface ScanRun {
  /** Whether the Run's history stays within its budget once it records `bytes` and `events` more. */
  readonly room: (bytes: number, events: number) => boolean;
  /** Whether a rollover first gives the scan more room: the Run acted already and can carry the item in flight. */
  readonly mayRoll: () => boolean;
}

export type ScanAction = ScanRequest["action"];
export type SignalScanAction = Extract<ScanAction, { readonly kind: "scanSignal" }>;

/** The scan Activities: a page of the scan's answer, and a page of a cascade snapshot's least answer (`scanLeastSignal`). */
export interface ScanReaders {
  readonly page: (from: ScanCursor | null) => Promise<ScanPage>;
  readonly least: (action: SignalScanAction, from: ScanCursor | null) => Promise<ScanPage>;
}

/**
 * A scan's answer, its pages joined inside one action, so the driver decides over the whole answer as before; a capped
 * scan stops past the receivers one command may reach, which the driver refuses (`scanPages`). It reads each page only
 * within the Run's budget. `null` asks the ingress to roll over and scan again in its next Run: before the scan when
 * the room left is less than a capped scan's widest answer, and after its next page would have passed the budget.
 * Where a rollover gives no more room, a scan the budget cut short answers `historyBudget`, with a cascade snapshot's
 * least answer (`leastScan`).
 */
export async function budgetedScan(population: string, action: ScanAction, run: ScanRun, readers: ScanReaders): Promise<Answer | null> {
  if (!run.room(historyBudget.scanHeadroomBytes, scanHeadroomEvents) && run.mayRoll()) return null;
  const capped = (action.kind === "scanSignal" || action.kind === "scanConditionalStarts") && action.capped;
  const scanned = await scanPages(readers.page, capped ? populationCapacity.receivers : null,
    (from) => run.room(scanPageCost({ population, action, from }), historyBudget.pageEvents));
  if (scanned !== null) return scanned.answer;
  if (run.mayRoll()) return null;
  return { kind: "historyBudget", least: action.kind === "scanSignal" && !action.capped ? await leastScan(action, readers) : null };
}

/**
 * A cascade snapshot's least answer, its pages joined, which linearizes to the receiver the snapshot would reach first.
 * Each page holds at most one chain and one deployment, four pages at the registration count, so it is read without the
 * room check, within the margin the budget leaves under Temporal's limits.
 */
async function leastScan(action: SignalScanAction, readers: ScanReaders): Promise<SignalScan> {
  const least = await scanPages((from) => readers.least(action, from), null, () => true);
  if (least === null || least.answer.kind !== "signalScan") throw new TypeError("a least scan answers a Signal scan");
  return least.answer;
}
