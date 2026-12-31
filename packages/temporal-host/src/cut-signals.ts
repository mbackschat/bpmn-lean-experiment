/**
 * The Signals that a step threw and the population did not bring to everybody who waited, since one command reaches at
 * most so many (CIB-LIM-0144), pure. Nobody can refuse such a Signal, because its step committed, and its thrower gets no
 * answer, so the ingress remembers the newest ones for whoever asks what it stands with.
 */
import { canonicalBytes } from "./capacity.js";
import type { JsonValue } from "./port.js";

/** The Signals of one instance that a fan-out stopped before: whose they were, how many receivers the fan-out reached and the code that ended it. */
export interface CutSignal {
  /** The started instance whose step threw it, which stays known here when the instance is gone; `null` for an identity longer than its room. */
  readonly processInstanceId: string | null;
  readonly atMs: number;
  /** By the whole fan-out, so with those that the Signals before this one reached. How many were left out, nobody counted. */
  readonly reached: number;
  readonly code: string;
}

/** How many the ingress remembers: enough to show that it happened repeatedly, and little beside the answers it remembers. */
export const cutSignalsKept = 8;

/**
 * The canonical bytes the remembered identities take together at most: more than one of the default bound takes, which is
 * 1,024 bytes, unless it holds hundreds of control characters. The oldest give way.
 */
export const cutSignalNameBytes = 4_096;

const nameBytes = ({ processInstanceId }: CutSignal): number => canonicalBytes(processInstanceId);

/**
 * As many as the ingress remembers at their widest: all of the names' room, and a code no shorter than each that ends a
 * fan-out. The measure at rest counts these from the start, so a Signal that is cut while a fan-out settles takes no room
 * its answer was promised.
 */
export const widestCutSignals: readonly CutSignal[] = Array.from({ length: cutSignalsKept }, (_, index) =>
  ({ processInstanceId: index === 0 ? "x".repeat(cutSignalNameBytes - (cutSignalsKept - 1) * canonicalBytes(null) - canonicalBytes("")) : null,
    atMs: Number.MAX_SAFE_INTEGER, reached: Number.MAX_SAFE_INTEGER, code: "x".repeat(64) }));

/**
 * `held` with the Signals of the instances `throwers`, the one at which their fan-out stopped first, beside the newest ones
 * before them; `rendered` is what the fan-out did, its stop last.
 */
export function withCutSignals(held: readonly CutSignal[], throwers: readonly string[], atMs: number, rendered: JsonValue): readonly CutSignal[] {
  const entries = rendered as readonly { readonly kind: string; readonly code?: string }[];
  const reached = entries.filter(({ kind }) => kind === "delivered" || kind === "started").length;
  const cut = throwers.map((thrower): CutSignal =>
    ({ processInstanceId: canonicalBytes(thrower) > cutSignalNameBytes - (cutSignalsKept - 1) * canonicalBytes(null) ? null : thrower, atMs, reached, code: entries.at(-1)?.code ?? "" }));
  const kept = [...held, ...cut.reverse()].slice(-cutSignalsKept);
  while (kept.reduce((bytes, signal) => bytes + nameBytes(signal), 0) > cutSignalNameBytes) kept.shift();
  return kept;
}
