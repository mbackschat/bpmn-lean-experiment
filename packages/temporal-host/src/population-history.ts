/**
 * The population ingress's Event History budget ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress),
 * CIB-LIM-0158). Each page a scan reads is an Activity result in the ingress's Event History, and a scan is one driver
 * action, which no Continue-As-New can split, so a scan alone could take a Run past the limits at which Temporal ends
 * it. The ingress therefore reads each page only while the Run's actual history leaves room for it under this budget,
 * and rolls over before a scan, where it can carry the item in flight, once the room left is less than a capped scan's
 * widest answer. A cascade's snapshot records only the receivers of its reach (`population-snapshot.ts`), so the
 * budget answers a cascade only for what its own reach and emissions record.
 */
import { canonicalBytes } from "./capacity.js";
import type { ScanRequest, SnapshotRequest } from "./population-contract.js";
import { populationCapacity, type Answer } from "./population.js";
import {
  scanPageBytes, scanPageEnvelopeBytes, scanPageWorkflows, scanPages, scanReceivers, unpackScanAnswer, type ScanCursor, type ScanPage,
} from "./population-scan.js";
import type { SnapshotCursor, SnapshotPage } from "./population-snapshot.js";

const MiB = 1_048_576;

/**
 * The budget is 80% of Temporal's `limit.historySize.error` (50 MiB) and `limit.historyCount.error` (51,200 events),
 * past which the server terminates the Workflow Execution (temporalio/documentation at
 * 16c1899a0380eaf3457a0b163b2b2b2232c39a5d, `docs/references/dynamic-configuration.mdx` lines 212 and 214); the rest
 * holds what the room check does not count: each event's own attributes and the snapshot a stopped cascade reads for its
 * first receiver (`firstReceiver`), with every page before it empty and a Signal as wide as a chain carries about 8 MB
 * and 294 events (measured 2026-12-27).
 */
export const historyBudget = {
  bytes: 40 * MiB,
  events: 40_960,
  /**
   * The room a scan needs before it starts, for Workflow IDs that are digests (`processInstanceWorkflowId`): the widest
   * answer a capped scan then records, 1,000 receivers of 12,796 bytes each (one receiver a chain, its identity and
   * element identifier at their bounds; measured 2026-12-09) and the page that passes the cap, about 13.8 MB, and beside
   * each page its cursor, twice, in its answer's envelope and in the next request, together at most about 14.6 MB with the
   * pages that end by their count (`scanHeadroomEvents`). It is no bound: a Workflow ID a caller chose at Temporal's limit
   * widens a receiver's entry to about 18.7 KB and the scan to about 20 MB, which `historyRoom` holds within the budget
   * page by page. A Message chain's receiver adds its channel's three identifiers, each within the same bound, but names
   * no identity beside its receivers, so its entry stays narrower (about 7.5 KB, measured 2026-12-10); no receiver carries
   * a flow.
   */
  scanHeadroomBytes: 14 * MiB,
  /** A page's Activity scheduled, started and completed, and the Workflow Task its result wakes, scheduled, started and completed. */
  pageEvents: 6,
} as const;

/** The pages of a scan of everything a population holds that end by the Workflows they asked, however little these answered. */
const countedPages = (): number => Math.ceil((populationCapacity.registrations + populationCapacity.deployments) / scanPageWorkflows);

/**
 * The events of `scanHeadroomBytes` in whole pages, and of the pages that end by their count; read when asked, since
 * `population.ts` and this module import each other.
 */
export const scanHeadroomEvents = (): number =>
  (Math.ceil(historyBudget.scanHeadroomBytes / scanPageBytes) + countedPages()) * historyBudget.pageEvents;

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

export type ScanAction = ScanRequest["action"] | SnapshotRequest["action"];

/** The scan Activities: a page of a scan's answer, and a page of a cascade's snapshot holding up to `want` receivers. */
export interface ScanReaders {
  readonly page: (action: ScanRequest["action"], from: ScanCursor | null) => Promise<ScanPage>;
  readonly snapshot: (action: SnapshotRequest["action"], from: SnapshotCursor | null, want: number) => Promise<SnapshotPage>;
}

/**
 * A scan's answer, its pages joined inside one action, so the driver decides over the whole answer as before; a
 * broadcast's or a Conditional evaluation's scan stops past the receivers one command may reach, which the driver
 * refuses (`scanPages`), and a cascade's snapshot once it holds one receiver past the cascade's reach. It reads each page
 * only within the Run's budget. `null` asks the ingress to roll over and scan again in its next Run: before the scan
 * when the room left is less than a capped scan's widest answer, and after its next page would have passed the budget.
 * Where a rollover gives no more room, a scan the budget cut short answers `historyBudget`, a snapshot with its first
 * chain or start, which holds the receiver the cascade would reach first.
 */
export async function budgetedScan(population: string, action: ScanAction, run: ScanRun, readers: ScanReaders): Promise<Answer | null> {
  if (!run.room(historyBudget.scanHeadroomBytes, scanHeadroomEvents()) && run.mayRoll()) return null;
  const room = <C>(from: C | null, want: number | null) =>
    run.room(scanPageCost(want === null ? { population, action, from } : { population, action, from, want }), historyBudget.pageEvents);
  const scanned = action.kind === "scanSnapshot"
    ? await snapshotPages(readers, action, action.reach + 1, room)
    : await scanPages((from) => readers.page(action, from),
      action.kind === "scanSignal" || action.kind === "scanConditionalStarts" ? populationCapacity.receivers : null, (from) => room(from, null));
  if (scanned !== null) return scanned.answer;
  if (run.mayRoll()) return null;
  if (action.kind !== "scanSnapshot") return { kind: "historyBudget", least: null };
  return { kind: "historyBudget", least: await firstReceiver(readers, action) };
}

/**
 * The first chain or start of a snapshot, read past the budget. The pages before it may hold nothing and are as many as
 * the population's Workflows need, so those of the chains, which read neither the Signal's variables nor the deployments,
 * record neither.
 */
async function firstReceiver(readers: ScanReaders, action: SnapshotRequest["action"]) {
  const first = async (asks: SnapshotRequest["action"], begin: SnapshotCursor | null) => {
    const read = await snapshotPages({ ...readers, snapshot: (asked, from, want) => readers.snapshot(asked, from ?? begin, want) }, asks, 1, () => true);
    if (read === null || read.answer.kind !== "signalScan") throw new TypeError("a snapshot answers a Signal scan");
    return read.answer;
  };
  const chains = await first({ ...action, deployments: [], variables: [] }, null);
  return scanReceivers(chains) > 0 ? chains : first(action, { kind: "starts", index: 0 });
}

/** A snapshot's pages until they hold `want` receivers, each asking for those the pages before it left. */
function snapshotPages(readers: ScanReaders, action: SnapshotRequest["action"], want: number,
  room: (from: SnapshotCursor | null, want: number) => boolean) {
  let held = 0;
  return scanPages<SnapshotCursor>(async (from) => {
    const page = await readers.snapshot(action, from, want - held);
    held += scanReceivers(unpackScanAnswer(page.answer));
    return page;
  }, null, (from) => room(from, want - held));
}
