/**
 * A population scan's answer in pages ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)).
 * A scan lists the answers of every chain a registry lookup finds and of every deployment it names; at the registration
 * count with identities at the kernel's bound that is about 20 MB, past Temporal's 2 MB payload limit for one Activity
 * result. The scan Activity answers a page at a time from a cursor, and the ingress joins the pages before its driver
 * reads the answer, so the driver decides over the whole answer as before.
 */
import { canonicalBytes } from "./capacity.js";
import type { Answer } from "./population.js";

/**
 * The bytes of entries one page holds: entries join a page while it stays within this, and a page holds at least one,
 * so an entry is never split. One entry is one chain's or one deployment's Query answer.
 */
export const scanPageBytes = 1_048_576;

/** The most a page adds around its entries: the answer's kind and lists, and the cursor. */
export const scanPageEnvelopeBytes = 512;

/**
 * Where a scan's next page starts: the chains of registry shard `shard` from `sequence` on, which a shard keeps for each
 * chain from its first registration (`ShardRegistration.sequence`), then the later shards, then the named deployments
 * from index `deployment` on. A chain registering or leaving between two pages moves no other chain past the cursor.
 */
export interface ScanCursor {
  readonly shard: number;
  readonly sequence: number;
  readonly deployment: number;
}

export type ScanAnswer = Extract<Answer, { readonly kind: "signalScan" | "messageScan" | "messageStarts" | "conditionalStarts" }>;

export interface ScanPage {
  readonly answer: ScanAnswer;
  readonly next: ScanCursor | null;
}

/** One page's entries so far, counted as they join it. */
export class PageFill {
  private entries = 0;
  private bytes = 0;

  /**
   * Whether `entry` joins the page within `scanPageBytes`, or as its first entry; a joining entry is counted with the
   * comma that separates it from the one before.
   */
  take(entry: unknown): boolean {
    const bytes = canonicalBytes(entry) + (this.entries > 0 ? 1 : 0);
    if (this.entries > 0 && this.bytes + bytes > scanPageBytes) return false;
    this.entries += 1;
    this.bytes += bytes;
    return true;
  }
}

/** The answer `pages` give together, their lists joined in page order. */
export function joinScanAnswers(pages: readonly ScanAnswer[]): ScanAnswer {
  const [first, ...rest] = pages;
  if (first === undefined) throw new TypeError("a scan answers at least one page");
  return rest.reduce<ScanAnswer>(joinedPair, first);
}

function joinedPair(left: ScanAnswer, right: ScanAnswer): ScanAnswer {
  const mismatch = (): never => { throw new TypeError(`a ${left.kind} scan answered a ${right.kind} page`); };
  switch (left.kind) {
    case "signalScan":
      return right.kind === "signalScan" ? { kind: left.kind, chains: [...left.chains, ...right.chains], starts: [...left.starts, ...right.starts] } : mismatch();
    case "messageScan":
      return right.kind === "messageScan" ? { kind: left.kind, chains: [...left.chains, ...right.chains] } : mismatch();
    case "messageStarts":
      return right.kind === "messageStarts" ? { kind: left.kind, starts: [...left.starts, ...right.starts] } : mismatch();
    case "conditionalStarts":
      return right.kind === "conditionalStarts" ? { kind: left.kind, starts: [...left.starts, ...right.starts] } : mismatch();
  }
}
