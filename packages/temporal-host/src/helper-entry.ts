/** The inside of a process that `helper-process.ts` starts. */
import { writeFileSync } from "node:fs";

/** Makes this process the first to end where memory is short, and ends it with its owner. */
export function beginHelper(): void {
  // Where the machine runs short of memory, Linux is to end this process before its owner: typed arrays count toward no heap limit.
  if (process.platform === "linux") {
    try {
      writeFileSync("/proc/self/oom_score_adj", "1000");
    } catch {
      // A container may keep this file from its processes, and the work is to run there as well.
    }
  }
  // Sent to the whole group of an owner that is told to stop, which gives the work under way its time.
  for (const signal of ["SIGINT", "SIGTERM"] as const) process.on(signal, () => undefined);
  // The owner is gone without having ended this process. A busy one hears it once its work has ended, at its limit at the latest.
  process.on("disconnect", () => { process.exit(); });
}

export function tellOwner(reply: object): void {
  process.send?.(reply, undefined, undefined, (error) => { if (error !== null) process.exit(); });
}
