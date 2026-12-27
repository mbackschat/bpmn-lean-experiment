/**
 * What a chain remembers of its callers' inputs, so that one sent again is answered as the first time instead of being
 * judged against the state it left. Within a Run Temporal joins a repeat to its first Update by the Update ID; the next
 * Run knows no Update of the last, so the chain carries the names of the inputs that committed. An input has a name only
 * when its Update ID is the digest of its content (`inputUpdateId`): other content is another input, and one without such
 * an ID is judged each time. Only commits enter, since a refused input changed nothing and may commit later.
 *
 * No input is refused for the ledger's sake. Admission keeps room for the newest entries (`inputLedgerReserveBytes`), the
 * rest are carried as far as the Continue-As-New argument has room left, and the oldest yield first. A repeat of one that
 * yielded is judged as any other input.
 */
import { canonicalBytes } from "./capacity.js";
import type { CommandResult } from "./host-contract.js";

/** A committed input: its Update ID and the publication revision it was answered with. */
export type RecordedInput = readonly [updateId: string, revision: number];

/** What the Update ID of an input named by its content begins with. */
export const inputIdPrefix = "input-sha256:";
/** How many inputs a chain remembers at most. */
export const inputLedgerCapacity = 1_024;
/** How many of them every admission keeps room for. */
export const inputLedgerReserve = 64;
/** The bytes admission counts for the ledger whatever it holds: the reserved entries at their widest, each with its comma. */
export const inputLedgerReserveBytes = inputLedgerReserve * entryBytes([inputIdPrefix + "0".repeat(64), Number.MAX_SAFE_INTEGER]);

function entryBytes(entry: RecordedInput): number {
  return canonicalBytes(entry) + 1;
}

/** `inputs` with the commit that reached `revision`, when its Update has a content's name. */
export function remembered(inputs: readonly RecordedInput[], updateId: string | undefined, revision: number): readonly RecordedInput[] {
  if (updateId === undefined || !updateId.startsWith(inputIdPrefix)) return inputs;
  return [...inputs, [updateId, revision] as const].slice(-inputLedgerCapacity);
}

/** The first answer of the committed input `updateId`, `null` when `inputs` does not hold it. */
export function answeredInput(inputs: readonly RecordedInput[], updateId: string | undefined): CommandResult | null {
  const entry = inputs.find(([held]) => held === updateId);
  return entry === undefined ? null : { outcome: "committed", code: null, revision: entry[1] };
}

/** The newest of `inputs` that `roomBytes` hold. */
export function carriedInputs(inputs: readonly RecordedInput[], roomBytes: number): readonly RecordedInput[] {
  let room = roomBytes;
  let from = inputs.length;
  for (; from > 0; from -= 1) {
    room -= entryBytes(inputs[from - 1]!);
    if (room < 0) break;
  }
  return inputs.slice(from);
}
