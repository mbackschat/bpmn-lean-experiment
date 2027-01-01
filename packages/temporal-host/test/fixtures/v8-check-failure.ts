/** The end of a process in which V8 fails a check of its own: its words as Node 26.14.0 wrote them on Linux, and the signal it ends by. */
import { writeSync } from "node:fs";

export const words = [
  "", "", "#", "# Fatal error in , line 0", "# Check failed: GetTimerForCollectionRequest(kind).IsStarted().", "#", "#", "#",
  "#FailureMessage Object: 0x7fac715fa380", "----- Native stack trace -----", "",
  " 2: 0x56180711d258 V8_Fatal(char const*, ...) [/opt/hostedtoolcache/node/26.14.0/x64/bin/node]", "",
].join("\n");
const memoryWords = "FATAL ERROR: Reached heap limit Allocation failed - JavaScript heap out of memory\n";

/** The end at a full heap, in V8's words and by its signal, without a heap that fills: there V8 may fail its own check instead. */
export function fillHeap(): void {
  writeSync(2, memoryWords);
  process.kill(process.pid, "SIGABRT");
}

/** With `memory` another thread of the same process says meanwhile that the heap is full, as some of these processes did. */
export function failV8Check({ memory = false } = {}): void {
  writeSync(2, memory ? words + memoryWords : words);
  process.kill(process.pid, "SIGTRAP");
}
