/**
 * The Signals that a step threw and the population did not bring to everybody who waited, since one command reaches at
 * most so many (CIB-LIM-0144), pure. Nobody can refuse such a Signal, because its step committed, and its thrower gets no
 * answer, so the ingress remembers the newest ones for whoever asks what it stands with.
 */
import type { JsonValue } from "./port.js";

/** One such Signal, or the Signals of one step together: which chain threw it, how many receivers it reached and the code that ended it. */
export interface CutSignal {
  /** `null` where the ingress does not know the chain, as when an instance threw it that the same command started. */
  readonly workflowId: string | null;
  readonly atMs: number;
  /** One receiver more was found waiting at least; how many more, nobody counted. */
  readonly reached: number;
  readonly code: string;
}

/** How many the ingress remembers: enough to show that it happened repeatedly, and little beside the answers it remembers. */
export const cutSignalsKept = 8;

/**
 * As many as the ingress remembers, each at its widest: a chain's Workflow ID (`processInstanceWorkflowId`), and a code no
 * shorter than each that ends a fan-out. The measure at rest counts these from the start, so a Signal that is cut while a
 * fan-out settles takes no room its answer was promised.
 */
export const widestCutSignals: readonly CutSignal[] = Array.from({ length: cutSignalsKept }, () =>
  ({ workflowId: "x".repeat(96), atMs: Number.MAX_SAFE_INTEGER, reached: Number.MAX_SAFE_INTEGER, code: "x".repeat(64) }));

/** `held` with the Signal whose fan-out stopped at its last entry `rendered`, beside the newest ones before it. */
export function withCutSignal(held: readonly CutSignal[], workflowId: string | null, atMs: number, rendered: JsonValue): readonly CutSignal[] {
  const entries = rendered as readonly { readonly kind: string; readonly code?: string }[];
  const reached = entries.filter(({ kind }) => kind === "delivered" || kind === "started").length;
  return [...held, { workflowId, atMs, reached, code: entries.at(-1)?.code ?? "" }].slice(-cutSignalsKept);
}

