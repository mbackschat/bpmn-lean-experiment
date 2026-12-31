/**
 * A population scan's answer in pages ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)).
 * A scan lists the answers of every chain a registry lookup finds and of every deployment it names; at the registration
 * count with identities at the kernel's bound that is about 20 MB, past Temporal's 2 MB payload limit for one Activity
 * result. The scan Activity answers a page at a time from a cursor, and the ingress joins the pages before its driver
 * reads the answer, so the driver decides over the whole answer as before.
 */
import { defaultBounds } from "@bpmn-lean/kernel";

import { canonicalBytes } from "./capacity.js";
import { answeredFirst, askedTogether } from "./population-attempt.js";
import type { Answer, ChainSignals } from "./population.js";
import { bothLost, type AskedDeployments } from "./population-lost.js";
import { bothPassed, passedOverBytes, type AskedInstances } from "./population-silent.js";
import type { JsonValue, MessageScan, Wire } from "./port.js";
import { expandStrings, internStrings } from "./wire-codec.js";

/**
 * The bytes of entries one page holds: entries join a page while it stays within this, and its first joins whatever it
 * weighs, so an entry is never split. One entry is one chain's or one deployment's Query answer.
 */
export const scanPageBytes = 1_048_576;

/**
 * The Workflows one page asks at most, chains and deployments together, whether they answer an entry or nothing, so that
 * a page's work is bounded where nothing answers. A Worker that no longer caches an instance took 43 ms to answer for it
 * (measured 2026-12-27, instances of ten inputs), so 256 of them take 11 s; a page that takes longer than an attempt goes
 * on in the next (`population-attempt.ts`). A smaller count would only add pages, each recorded in the ingress's history
 * (`population-history.ts`).
 */
export const scanPageWorkflows = 256;

/** The most canonical JSON writes for a string of `bytes` UTF-8 bytes: six for a control character, and its quotes. */
const widestString = (bytes: number): number => 6 * bytes + 2;

/** An instance identity and a Workflow ID, each at its bound. */
const widestName = widestString(defaultBounds.instanceIdentityBytes) + widestString(1_000);

/** The most an answer adds that names an instance it passed over. */
export const widestPassedOver = passedOverBytes + widestName;

/**
 * The most a page adds around its entries: the answer's kind, lists and lost deployments, the silent instances heard, for how long it waited for instances in the Worker's line, and the cursor. The wider cursor is a snapshot's,
 * an instance identity at the kernel's bound and a Workflow ID at Temporal's (`limit.maxIDLength`, 1,000 bytes); a whole
 * read's (`ScanCursor`) names the Workflow ID alone. A snapshot also names the last instance it passed over.
 */
export const scanPageEnvelopeBytes = 360 + widestName + widestPassedOver;

/**
 * Where a scan's next page starts: the chains of registry shard `shard` past the Workflow ID `after`, or from its first
 * when `null`, then the later shards, then the named deployments from index `deployment` on. A page that asked its count
 * of Workflows names the last it asked, and a full one the last chain before the one it had no room for, which the next
 * page asks again with those after it; so a scan keeps at most one answer of a chain, whether the chain registers, leaves
 * or returns between two pages (`LookupPage`).
 */
export interface ScanCursor {
  readonly shard: number;
  readonly after: string | null;
  readonly deployment: number;
}

export type ScanAnswer = Extract<Answer, { readonly kind: "signalScan" | "messageScan" | "messageStarts" | "conditionalStarts" }>;

/**
 * A chain's receivers as they travel from its Query to the ingress: `internStrings` of the list, so the instance
 * identity and the element identifiers its receivers repeat travel once each, and `count`, the list's length. The
 * ingress restores the list before its driver reads it (`unpackScanAnswer`).
 */
export interface PackedReceivers {
  readonly count: number;
  readonly packed: JsonValue;
}

export function packReceivers(receivers: readonly JsonValue[]): PackedReceivers {
  return { count: receivers.length, packed: internStrings([...receivers]) };
}

function unpackReceivers<R extends Wire>(receivers: PackedReceivers): readonly R[] {
  const list = expandStrings(receivers.packed);
  if (!Array.isArray(list) || list.length !== receivers.count) throw new TypeError("malformed packed receivers");
  return list as readonly R[];
}

/** A chain's Signal answer as its Query gives it. */
export type PackedChainSignals = Omit<ChainSignals, "receivers"> & { readonly receivers: PackedReceivers };

/** A chain's Message answer as its Query gives it. */
export type PackedMessageScan = Exclude<MessageScan, { readonly kind: "receivers" }> | { readonly kind: "receivers"; readonly receivers: PackedReceivers };

/** A scan page's answer as it travels: each chain's receivers packed. */
export type PackedScanAnswer =
  | Exclude<ScanAnswer, { readonly kind: "signalScan" | "messageScan" }>
  | AskedDeployments & AskedInstances & { readonly kind: "signalScan"; readonly chains: readonly PackedChainSignals[]; readonly starts: Extract<ScanAnswer, { kind: "signalScan" }>["starts"] }
  | { readonly kind: "messageScan"; readonly chains: readonly { readonly workflowId: string; readonly scan: PackedMessageScan }[] };

export function packMessageScan(scan: MessageScan): PackedMessageScan {
  return scan.kind === "receivers" ? { kind: "receivers", receivers: packReceivers(scan.receivers as readonly JsonValue[]) } : scan;
}

/** `answer` with every chain's receivers restored. */
export function unpackScanAnswer(answer: PackedScanAnswer): ScanAnswer {
  switch (answer.kind) {
    case "signalScan":
      return { ...answer, chains: answer.chains.map((chain) => ({ ...chain, receivers: unpackReceivers(chain.receivers) })) };
    case "messageScan":
      return { kind: answer.kind, chains: answer.chains.map(({ workflowId, scan }) => ({ workflowId,
        scan: scan.kind === "receivers" ? { kind: "receivers", receivers: unpackReceivers<readonly [Wire, Wire]>(scan.receivers) } : scan })) };
    case "messageStarts":
    case "conditionalStarts":
      return answer;
  }
}

export interface ScanPage {
  readonly answer: PackedScanAnswer;
  readonly next: ScanCursor | null;
  /** The places in the request's `silent` of the instances that answered after all; left out for none. */
  readonly heard?: readonly number[];
}

/** The answers a page gathered so far, an attempt's place among them. */
export interface Gathered {
  /** The Workflows asked for them. */
  readonly asked: number;
  readonly chains: readonly unknown[];
  readonly starts: readonly unknown[];
}

/** What one page holds and asked so far; it may end without an entry, once it asked `scanPageWorkflows` that answer none. */
export class PageFill {
  private entries = 0;
  private bytes = 0;
  asked = 0;

  /** The fill of a page that goes on from what an earlier attempt gathered. */
  constructor(gathered: Gathered | null = null) {
    if (gathered === null) return;
    for (const entry of [...gathered.chains, ...gathered.starts]) this.take(entry);
    this.asked = gathered.asked;
  }

  /** The Workflows the page may still ask. */
  get left(): number {
    return scanPageWorkflows - this.asked;
  }

  /** Whether the page asks no further Workflow. */
  get spent(): boolean {
    return this.asked >= scanPageWorkflows;
  }

  /** How many of `entries`, `null` for one that adds nothing, would join the page one after the other. */
  joining(entries: readonly unknown[]): number {
    let [held, bytes] = [this.entries, this.bytes];
    const refused = entries.findIndex((entry) => {
      if (entry === null) return false;
      bytes += canonicalBytes(entry) + (held > 0 ? 1 : 0);
      held += 1;
      return held > 1 && bytes > scanPageBytes;
    });
    return refused < 0 ? entries.length : refused;
  }

  /** The first of `workflows` with what `question` answers for each, one step's and no more than the page may still ask; only those answered count as asked. */
  async ask<W, A>(workflows: readonly W[], question: (workflow: W) => Promise<A>, failed?: (workflow: W) => void): Promise<readonly (readonly [W, A])[]> {
    const answered = await answeredFirst(workflows.slice(0, Math.min(askedTogether, this.left)), question, failed);
    this.asked += answered.length;
    return answered;
  }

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

/**
 * The receivers a Signal or Conditional start scan's answer holds, as the driver counts them against the cap: each live
 * chain's and each deployment's. A Message scan has no cap, so it counts none.
 */
export function scanReceivers(answer: ScanAnswer): number {
  switch (answer.kind) {
    case "signalScan":
      return answer.chains.reduce((total, chain) => total + (chain.instanceId === null ? 0 : chain.receivers.length), 0) +
        answer.starts.reduce((total, start) => total + start.receivers.length, 0);
    case "conditionalStarts":
      return answer.starts.reduce((total, start) => total + start.startEvents.length, 0);
    case "messageScan":
    case "messageStarts":
      return 0;
  }
}

/** A scan's answer and the bytes its pages recorded in the reader's Event History, one Activity result each. */
export interface ScannedPages {
  readonly answer: ScanAnswer;
  readonly recordedBytes: number;
}

/**
 * The answer the pages `read` returns join to, read from the first; with a `cap`, the reading stops at the first page
 * after which the answer holds more receivers than it, since such an answer is refused for the cap whatever the pages
 * left would add (`answered`), and each page read enters the Event History. A page is read only while `room` admits
 * the page from its cursor; `null` when it did not, the pages read so far being of no use (`population-history.ts`).
 */
export async function scanPages<C = ScanCursor>(read: (from: C | null) => Promise<Readonly<{ answer: PackedScanAnswer; next: C | null }>>,
  cap: number | null, room: (from: C | null) => boolean): Promise<ScannedPages | null> {
  const pages: ScanAnswer[] = [];
  let recordedBytes = 0;
  let from: C | null = null;
  do {
    if (!room(from)) return null;
    const page = await read(from);
    recordedBytes += canonicalBytes(page);
    pages.push(unpackScanAnswer(page.answer));
    from = page.next;
  } while (from !== null && (cap === null || scanReceivers(joinScanAnswers(pages)) <= cap));
  return { answer: joinScanAnswers(pages), recordedBytes };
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
      return right.kind === "signalScan" ? { kind: left.kind, chains: [...left.chains, ...right.chains], starts: [...left.starts, ...right.starts], ...bothLost(left, right), ...bothPassed(left, right) } : mismatch();
    case "messageScan":
      return right.kind === "messageScan" ? { kind: left.kind, chains: [...left.chains, ...right.chains] } : mismatch();
    case "messageStarts":
      return right.kind === "messageStarts" ? { kind: left.kind, starts: [...left.starts, ...right.starts], ...bothLost(left, right) } : mismatch();
    case "conditionalStarts":
      return right.kind === "conditionalStarts" ? { kind: left.kind, starts: [...left.starts, ...right.starts], ...bothLost(left, right) } : mismatch();
  }
}
