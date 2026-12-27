/**
 * How a cascade ends whose snapshot its Run's Event History cannot hold and which no next Run can take over
 * ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress), CIB-LIM-0158). It stops at the
 * receiver it would reach first, and that receiver may be one of any Signal thrown and not yet looked up: a Signal nobody
 * waits for gives way to the next. Reading each of them page by page would record every page, as often as there are
 * Signals, past every bound of the Run.
 *
 * So one read closes the cascade, over all Signals ahead of the next receiver the machine already holds. Each part of it
 * is one Activity, which goes from page to page by itself and records its request once and one answer. The Run keeps room
 * for those requests beside everything else a cascade records (`closingBytes`), so past the budget come only the last
 * receiver's outcome, which may have thrown up to a chain's carry, that much once more in a request, and the one answer
 * that holds a receiver.
 */
import { canonicalBytes } from "./capacity.js";
import type { Action } from "./population.js";
import { bothLost, mostLost, type AskedDeployments, type LostDeployments } from "./population-lost.js";
import { scanPageBytes, scanReceivers, unpackScanAnswer } from "./population-scan.js";
import type { SnapshotCursor, SnapshotPage } from "./population-snapshot.js";

type SnapshotAction = Extract<Action, { readonly kind: "scanSnapshot" }>;

/** A Signal a receiver threw, whose own receivers nobody looked up yet. */
export type ThrownSignal = Pick<SnapshotAction, "lookup" | "address" | "variables" | "emitter">;

/** Which of `signals`, in the order the cascade takes them, reaches a receiver first, and which one. */
export interface ClosingRequest {
  readonly population: string;
  readonly deployments: readonly number[];
  readonly signals: readonly ThrownSignal[];
}

export interface ClosingAnswer {
  /** The Signals before the one that reaches a receiver, every one asked for without one. */
  readonly passed: number;
  /** A page that holds the receiver, its chain's or deployment's others with it; `null` when no Signal reaches one. */
  readonly first: SnapshotPage["answer"] | null;
  /** The deployments of the Signal that could not ask the most of them (`mostLost`). */
  readonly lost: LostDeployments | null;
}

/** How far a closing read came: the next page of the Signal `passed`, and the lost deployments of its pages so far. */
export interface ClosingPosition {
  readonly passed: number;
  readonly from: SnapshotCursor | null;
  readonly asked: AskedDeployments;
  readonly lost: LostDeployments | null;
}

/**
 * The first receiver of `request`'s Signals, read page by page with `page`, a snapshot that wants one receiver, from
 * `begin` on, the first Signal when `null`. `reached` is told the position after each page, so an attempt that was cut off
 * is taken up there by the next.
 */
export async function firstReceiver(request: ClosingRequest, page: (action: SnapshotAction, from: SnapshotCursor | null) => Promise<SnapshotPage>,
  begin: ClosingPosition | null, reached: (position: ClosingPosition) => void): Promise<ClosingAnswer> {
  let { passed, from, asked, lost }: ClosingPosition = begin ?? { passed: 0, from: null, asked: {}, lost: null };
  while (passed < request.signals.length) {
    const { answer, next } = await page({ kind: "scanSnapshot", ...request.signals[passed]!, deployments: request.deployments, reach: 0 }, from);
    asked = bothLost(asked, answer);
    if (scanReceivers(unpackScanAnswer(answer)) > 0) return { passed, first: answer, lost: mostLost(lost, asked) };
    if (next === null) [passed, from, asked, lost] = [passed + 1, null, {}, mostLost(lost, asked)];
    else from = next;
    reached({ passed, from, asked, lost });
  }
  return { passed, first: null, lost };
}

/** The bytes of Signals one part holds: with a chain's carry more, which the widest Signal takes, below the 2 MB of a payload. */
const partBytes = scanPageBytes;

/** What was measured once of a value that stands while its fan-out does. */
const measured = new WeakMap<object, number>();
function bytesOf(value: object): number {
  const held = measured.get(value);
  if (held !== undefined) return held;
  const bytes = canonicalBytes(value);
  measured.set(value, bytes);
  return bytes;
}

/** `signals` in the parts one Activity reads each: a part takes Signals until it holds `partBytes`. */
export function closingParts(signals: readonly ThrownSignal[]): readonly (readonly ThrownSignal[])[] {
  const parts: ThrownSignal[][] = [];
  let bytes = partBytes;
  for (const signal of signals) {
    if (bytes >= partBytes) [bytes] = [0, parts.push([])];
    parts.at(-1)!.push(signal);
    bytes += bytesOf(signal) + 1;
  }
  return parts;
}

/** What the requests of a closing read of `signals` record, and the answers of its parts that hold no receiver. */
export function closingBytes(population: string, deployments: readonly number[], signals: readonly ThrownSignal[]): number {
  if (signals.length === 0) return 0;
  const shell = canonicalBytes({ population, deployments: [], signals: [] }) + bytesOf(deployments) + emptyAnswerBytes();
  return closingParts(signals).length * shell + signals.reduce((total, signal) => total + bytesOf(signal) + 1, 0);
}

const emptyAnswerBytes = (): number => canonicalBytes({ passed: Number.MAX_SAFE_INTEGER, first: null,
  lost: { count: Number.MAX_SAFE_INTEGER, first: Number.MAX_SAFE_INTEGER } } satisfies ClosingAnswer);

/** The closing read of `signals`, part after part until one holds a receiver. */
export async function closed(population: string, deployments: readonly number[], signals: readonly ThrownSignal[],
  read: (request: ClosingRequest) => Promise<ClosingAnswer>): Promise<ClosingAnswer> {
  let [passed, lost]: [number, LostDeployments | null] = [0, null];
  for (const part of closingParts(signals)) {
    const answer = await read({ population, deployments, signals: part });
    passed += answer.passed;
    lost = mostLost(lost, answer.lost === null ? {} : { lost: answer.lost });
    if (answer.first !== null) return { passed, first: answer.first, lost };
  }
  return { passed, first: null, lost };
}
