/** What a test asks of the processes it started. */
import { execFile } from "node:child_process";
import { promisify } from "node:util";

export const lives = (pid: number): boolean => {
  try {
    return process.kill(pid, 0);
  } catch {
    return false;
  }
};

/** Whether the process `pid` ends within `withinMs`. */
export async function ends(pid: number, withinMs: number): Promise<boolean> {
  for (const until = performance.now() + withinMs; performance.now() < until;) {
    if (!lives(pid)) return true;
    await new Promise((resolve) => setTimeout(resolve, 20));
  }
  return !lives(pid);
}

/** The processes that `pid` started. */
export async function childrenOf(pid: number): Promise<readonly number[]> {
  const { stdout } = await promisify(execFile)("pgrep", ["-P", String(pid)]).catch(() => ({ stdout: "" }));
  return stdout.trim().split("\n").filter((line) => line !== "").map(Number);
}
