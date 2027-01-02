/**
 * What a step that a Run judged adds to its weight (`runWeightBytes`, `capacity.ts`): the time a replay spends on it, as the
 * bytes of an ordinary step that takes as long. A step that is refused publishes nothing, but a replay runs it as far again.
 * No clock is asked, since all Workers of a Run must count alike.
 */
import { CapacityBound, capacityCode, stepWeightBytes } from "./capacity.js";

/** The kernel's code for a step that passed its own limits, 100,000 units or 10 million looks at an entry of the state. */
export const closureBoundCode = "closure-bound";
const batchCode = capacityCode(CapacityBound.PublicationBatch);
const KiB = 1024;

/** The present state's bytes and open waits. */
export interface Present {
  readonly stateBytes: number;
  readonly openWaits: number;
}
/** `candidate` measures the state and the batches of a step that the kernel took and the host refused; without it the kernel refused. */
export interface RefusedStep {
  readonly committed: false;
  readonly code: string;
  readonly candidate?: { readonly stateBytes: number; readonly batchBytes: number };
}
type TakenStep = { readonly committed: true; readonly stateBytes: number; readonly batchBytes: number };

/**
 * The bytes that `judged` weighs beside `present`, `null` for a delivery that found nobody.
 *
 * Measured 2026-12-31 on a development computer, where a replay takes 0.35 to 0.39 s for each MiB: the kernel gives a step up at
 * `closureUnits` after 0.11 s beside one wait, 0.19 s beside 20 and 0.31 s beside 100 or 200, and at its own limits after 0.9 to
 * 1.3 s. So each kind weighs a little more than it takes, and none so much that some dozen refused Messages fill a Run which
 * is replayed soon, as one figure for all would, chosen for the slowest kind.
 */
export function judgedWeightBytes({ stateBytes, openWaits }: Present, judged: TakenStep | RefusedStep | null): number {
  if (judged === null) return stepWeightBytes(stateBytes, 0);
  if (judged.committed) return stepWeightBytes(judged.stateBytes, judged.batchBytes);
  const { code, candidate } = judged;
  // What it would have added to the state stands for its length: 1,000 instances of a task add 870 KiB and take 0.24 s.
  if (candidate !== undefined) return stepWeightBytes(stateBytes, candidate.batchBytes) + Math.max(0, candidate.stateBytes - stateBytes);
  if (code === closureBoundCode) return 3 * 1024 * KiB;
  return code === batchCode ? (256 + 10 * Math.min(openWaits, 50)) * KiB : stepWeightBytes(stateBytes, 0);
}
