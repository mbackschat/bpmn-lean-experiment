/**
 * Ends a process whose main thread hangs. The SDK's core lives in threads of its own, so a Worker that hangs goes on taking
 * work from Temporal, each piece of which is lost for a minute, and holds up every other Worker of the engine as well (hosted
 * run 53047596100, 2026-12-31). A thread (`hang-watch-thread.ts`) sees that the main thread stands, says so and ends the process.
 *
 * It sees the main thread alone. The Workflows' code runs in the SDK's own thread, which stops it after 5 s.
 */
import { url as inspectorUrl } from "node:inspector";
import { Worker } from "node:worker_threads";

import { helperPids } from "./helper-process.js";

export type HangLimits = Readonly<{
  tickMs: number;
  /**
   * For how many ticks of the watching thread the main thread may stand. Ticks and no difference of clocks: a computer that sleeps
   * or a paused container stops both threads.
   */
  ticks: number;
}>;

/**
 * The longest known stand without a fault is a full garbage collection, 0.23 s for 1 GB (Apple M1, 2026-12-31), so about 1 s
 * for 4 GB. A Worker with a tenth of a processor and deployments to check was not ended in 150 s (hosted run 53051268072,
 * 2026-12-31). A shorter limit gains little, since Temporal repeats an Activity that a Worker lost after 60 s.
 */
export const hangLimits: HangLimits = { tickMs: 1_000, ticks: 60 };

/** What the log says of the process that ends itself. */
export type WatchedProgram = Readonly<{
  /** Its name at the beginning of each line. */
  name: string;
  /** A sentence on what becomes of the work it had taken. */
  repeated: string;
}>;

/** What the two threads share. */
export type HangShared = Readonly<{
  /** Changes as long as the main thread runs. */
  beats: Int32Array;
  /** Whether a debugger may hold the main thread: 1 while an inspector is open, else 0. */
  inspected: Int32Array;
  /** When the main thread last ran, by the clock, for the log alone. */
  ranAtMs: Float64Array;
  /** The processes to end with this one. */
  children: Int32Array;
}>;

const sharedNumber = (): Int32Array => new Int32Array(new SharedArrayBuffer(Int32Array.BYTES_PER_ELEMENT));

/**
 * Watches this process's main thread from now on, without keeping the process alive. Only a program of its own calls this, never a
 * library, which would end its caller. The log says if the watch did not begin or ended, after which nothing ends a hung process.
 */
export function endWhenHung(program: WatchedProgram, { tickMs, ticks }: HangLimits = hangLimits, entry = new URL("./hang-watch-thread.js", import.meta.url)): void {
  // The SDK runs the Workflows' code in the main thread then, without a limit, so that a debugger can hold it (1.27.0, `worker-options.ts`, `isSet`).
  if (/^(?:1|t|true)$/iu.test(process.env["TEMPORAL_DEBUG"] ?? "")) return;
  const shared: HangShared = {
    beats: sharedNumber(),
    inspected: sharedNumber(),
    ranAtMs: new Float64Array(new SharedArrayBuffer(Float64Array.BYTES_PER_ELEMENT)),
    children: helperPids,
  };
  const told = (error: unknown): void => {
    process.stderr.write(`${program.name} is no longer watched, so it does not end itself if it hangs: ${error instanceof Error ? error.message : String(error)}\n`);
  };
  const beat = (): void => {
    shared.ranAtMs[0] = Date.now();
    Atomics.store(shared.inspected, 0, inspectorUrl() === undefined ? 0 : 1);
    Atomics.add(shared.beats, 0, 1);
  };
  beat();
  setInterval(beat, tickMs / 2).unref();
  // Without this process's own options and environment: an `--import` there would run in the thread as well.
  try {
    const thread = new Worker(entry, { workerData: { program, shared, limits: { tickMs, ticks } }, execArgv: [], env: {} });
    thread.on("error", told);
    thread.unref();
  } catch (error) {
    // Where a thread cannot even be made, the Worker still serves.
    told(error);
  }
}
