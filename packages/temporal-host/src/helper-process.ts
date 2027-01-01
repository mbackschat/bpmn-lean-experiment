/**
 * Processes of their own for work that may end whatever runs it. A thread would not do: Node ends a thread at its heap limit
 * only where the heap grows bit by bit, and one allocation past the limit, such as a growing `Set`'s, ends the whole process
 * (Node 26.14.0, 2026-12-31). What such a process runs begins with `helper-entry.ts`.
 */
import { fork, type ChildProcess } from "node:child_process";
import { fileURLToPath } from "node:url";

/** Every such process that has not ended yet. They end with this one: one that is busy would hear only later that it is gone. */
const living = new Set<ChildProcess>();
process.on("exit", () => { for (const child of living) child.kill("SIGKILL"); });

/**
 * Their process IDs, for a thread that ends this process while its main thread hangs (`hang-watch-thread.ts`); 0 is a free place.
 * There are more places than helpers: four for Scripts and three for admissions. One without a place ends by itself, once its work has.
 */
export const helperPids = new Int32Array(new SharedArrayBuffer(16 * Int32Array.BYTES_PER_ELEMENT));

/** Notes the process `pid` in place of `noted`. */
function note(noted: number, pid: number): void {
  const at = helperPids.indexOf(noted);
  if (at >= 0) Atomics.store(helperPids, at, pid);
}

/** The signals by which a process ends itself, V8's own end at the heap limit (`SIGABRT`) among them. */
const ownEnds: ReadonlySet<string | null> = new Set([null, "SIGABRT", "SIGTRAP", "SIGILL", "SIGSEGV", "SIGBUS", "SIGFPE"]);

/** What the work reads of this process's environment through `Date` and `Intl`: the time zone and the language. */
const localeVariables = ["TZ", "LC_ALL", "LC_MESSAGES", "LANG"] as const;

/** How a helper ended: from outside, as by an operating system short of memory, at its heap limit, by a failed check of V8's own or by itself in another way. */
export enum HelperEnd {
  Outside = "outside",
  Memory = "memory",
  /**
   * It says nothing of the work. Node 26.14.0 on Linux ended 6 of 7,746 processes at a heap limit of 8 MB with
   * `Check failed: GetTimerForCollectionRequest(kind).IsStarted()` and no word of memory (hosted run 53157288880, 2027-01-01): in V8's
   * `heap/collection-barrier.cc`, `AwaitCollectionBackground` waits for a collection whose timer the main thread has just stopped.
   * Nothing there shows that this race needs a full heap, so it is never told as a lack of memory.
   */
  V8Check = "v8Check",
  Itself = "itself",
}

/** The end of a helper that nobody here ended. A log that leaves out every message may name its two facts, which quote nothing. */
export class HelperEnded extends Error {
  readonly exitCode?: number;
  readonly signal?: NodeJS.Signals;

  constructor(code: number | null, signal: NodeJS.Signals | null) {
    super(`a helper process ended ${signal === null ? `with code ${String(code)}` : `by ${signal}`}`);
    if (signal !== null) this.signal = signal;
    else if (code !== null) this.exitCode = code;
  }
}

export class HelperProcess {
  readonly child: ChildProcess;
  /** The end of what it wrote to its error output, of which only the words of V8 are read: the rest may quote its work. */
  #told = "";

  constructor(entry: URL, heapMb: number, options: readonly string[] = []) {
    const child = fork(fileURLToPath(entry), [], {
      // Without this process's own: its `--max-old-space-size`, here or in `NODE_OPTIONS`, would take the place of this limit.
      execArgv: [`--max-old-space-size=${String(heapMb)}`, ...options],
      env: Object.fromEntries(localeVariables.flatMap((name) => process.env[name] === undefined ? [] : [[name, process.env[name]]])),
      stdio: ["ignore", "ignore", "pipe", "ipc"],
    });
    this.child = child;
    living.add(child);
    if (child.pid !== undefined) note(0, child.pid);
    child.stderr?.on("data", (text: Buffer) => { this.#told = (this.#told + text.toString()).slice(-65_536); });
    child.on("error", () => { if (child.pid === undefined) living.delete(child); });
    child.on("exit", () => {
      living.delete(child);
      note(child.pid!, 0);
    });
  }

  /** What its `close` event, which comes once its error output is read as well, says with `signal`. */
  endBy(signal: NodeJS.Signals | null): HelperEnd {
    if (!ownEnds.has(signal)) return HelperEnd.Outside;
    // First, since V8 may write both: one thread fails its check while another reports the full heap.
    if (this.#told.includes("JavaScript heap out of memory")) return HelperEnd.Memory;
    return signal !== null && this.#told.includes("# Fatal error in") ? HelperEnd.V8Check : HelperEnd.Itself;
  }

  /** Whether it keeps this process running, which only one at work may. */
  hold(held: boolean): void {
    const how = held ? "ref" : "unref";
    this.child[how]();
    this.child.channel?.[how]();
    (this.child.stderr as { ref?: () => void; unref?: () => void } | null)?.[how]?.();
  }

  kill(): void {
    this.child.kill("SIGKILL");
  }
}
