/** Counts what `judgeCommitted` shows of every candidate, and appends one line for this process to `HOLD_PROBE_FILE`. */
import { appendFileSync } from "node:fs";

interface Seen { commandId: string; works: number; before: number; after: number; refusedBefore: string | null; refusedAfter: string | null }

const total = { states: 0, withWork: 0, mostWorks: 0, largestBefore: 0, largestAfterWithWork: 0, refusedBefore: 0, newlyRefused: [] as Seen[] };
(globalThis as { holdProbe?: (seen: Seen) => void }).holdProbe = (seen) => {
  total.states += 1;
  if (seen.works > 0) {
    total.withWork += 1;
    if (seen.refusedAfter === null) total.largestAfterWithWork = Math.max(total.largestAfterWithWork, seen.after);
  }
  total.mostWorks = Math.max(total.mostWorks, seen.works);
  if (seen.refusedBefore === null) total.largestBefore = Math.max(total.largestBefore, seen.before);
  else total.refusedBefore += 1;
  if (seen.refusedBefore === null && seen.refusedAfter !== null) total.newlyRefused.push(seen);
};
process.on("exit", () => {
  const file = process.env["HOLD_PROBE_FILE"];
  if (file !== undefined && total.states > 0) appendFileSync(file, `${process.argv.at(-1) ?? ""} ${JSON.stringify(total)}\n`);
});
