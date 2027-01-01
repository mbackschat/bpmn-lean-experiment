/** The end of a process in which V8 fails a check of its own: its words as Node 26.14.0 wrote them on Linux, and the signal it ends by. */
import { writeSync } from "node:fs";

export const words = [
  "", "", "#", "# Fatal error in , line 0", "# Check failed: GetTimerForCollectionRequest(kind).IsStarted().", "#", "#", "#",
  "#FailureMessage Object: 0x7fac715fa380", "----- Native stack trace -----", "",
  " 2: 0x56180711d258 V8_Fatal(char const*, ...) [/opt/hostedtoolcache/node/26.14.0/x64/bin/node]", "",
].join("\n");
const memoryWords = "FATAL ERROR: Reached heap limit Allocation failed - JavaScript heap out of memory\n";

/** With `stays` a process is not gone after its words, as where Linux hands its memory to a crash reporter before it ends. One that is `tracing` writes on meanwhile. */
export interface Staying {
  readonly stays?: "silent" | "tracing" | undefined;
}

function stay({ stays }: Staying, signal: NodeJS.Signals): void {
  if (stays === undefined) process.kill(process.pid, signal);
  if (stays === "tracing") setInterval(() => { writeSync(2, " 3: 0x56180560fec5  [node]\n"); }, 100);
}

/** Another of V8's ends, here over what its work asked of it, in V8's words and by its signal. */
export function failOtherwise(staying: Staying = {}): void {
  writeSync(2, "\n\n#\n# Fatal error with no security impact: 0\n# Fatal JavaScript invalid size error 268435456\n#\n");
  stay(staying, "SIGTRAP");
}

/** The end at a full heap, in V8's words and by its signal, without a heap that fills: there V8 may fail its own check instead. */
export function fillHeap(staying: Staying = {}): void {
  writeSync(2, memoryWords);
  stay(staying, "SIGABRT");
}

/** With `memory` another thread of the same process says meanwhile that the heap is full, as some of these processes did. */
export function failV8Check({ memory = false, stays }: Staying & { readonly memory?: boolean } = {}): void {
  writeSync(2, words);
  if (memory && stays !== undefined) setTimeout(() => { writeSync(2, memoryWords); }, 100);
  else if (memory) writeSync(2, memoryWords);
  stay({ stays }, "SIGTRAP");
}
