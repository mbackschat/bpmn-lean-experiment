import type { RecoveryWorkerFamily } from "./family-loops.js";
import type { RecoveryRunReporter } from "./runtime.js";

/** The least time between two lines. Families with open instances have work in every round, several a second, for as long as one is open. */
const intervalMs = 5 * 60_000;

/** Without `errors`: the loop counts one only where the store is unsound, and that ends the Worker, which then says so itself. */
const counts = ["claimed", "completed", "retried", "permanentlyFailed", "leaseLost"] as const;

type Sum = Partial<Record<(typeof counts)[number], number>>;

/**
 * Tells what the families did as one JSON line in five minutes, counts only, and nothing where nobody had work. Failures
 * do not wait for it: `createRecoveryFailureReporter` tells them when they happen.
 *
 * The loops report every round, also one without work, so a line that is due is written without a timer of its own. What
 * was done since the last line is not told when the Worker ends.
 */
export function createRecoveryRunSummary({
  writeLine = (line: string): void => { process.stdout.write(line); },
  now = () => performance.now(),
}: Readonly<{ writeLine?: (line: string) => void; now?: () => number }> = {}): RecoveryRunReporter {
  const families = new Map<RecoveryWorkerFamily, Sum>();
  let sinceMs = now();
  return ({ family, run }) => {
    for (const count of counts) {
      if (run[count] === 0) continue;
      const sum = families.get(family) ?? {};
      sum[count] = (sum[count] ?? 0) + run[count];
      families.set(family, sum);
    }
    const nowMs = now();
    if (families.size === 0 || nowMs - sinceMs < intervalMs) return;
    writeLine(`${JSON.stringify({ event: "recoverySummary", seconds: Math.round((nowMs - sinceMs) / 1_000), families: Object.fromEntries(families) })}\n`);
    families.clear();
    sinceMs = nowMs;
  };
}
