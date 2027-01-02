/** The thread that `hang-watch.ts` starts. It uses nothing that needs the main thread, as a thread's `process.stderr` and `console` do. */
import { write } from "node:fs";
import { workerData } from "node:worker_threads";

import type { HangLimits, HangShared, WatchedProgram } from "./hang-watch.js";

const { program: { name, repeated }, shared: { beats, inspected, ranAtMs, children }, limits: { tickMs, ticks } } =
  workerData as { readonly program: WatchedProgram; readonly shared: HangShared; readonly limits: HangLimits };

/** How long a line may take to be written: a log that nobody takes may be what the main thread hangs at. */
const writtenWithinMs = 2_000;
/** By when a process that was ended is gone. */
const goneWithinMs = 5_000;

/** Calls `then` once `line` is written, or could not be in time. */
function tell(line: string, then: () => void): void {
  let over = false;
  const goOn = (): void => {
    if (over) return;
    over = true;
    then();
  };
  setTimeout(goOn, writtenWithinMs);
  write(2, `${line}\n`, goOn);
}

function end(pid: number): void {
  try {
    process.kill(pid, "SIGKILL");
  } catch {
    // It is gone already.
  }
}

let seen = Atomics.load(beats, 0);
let stood = 0;
setInterval(() => {
  const now = Atomics.load(beats, 0);
  stood = now === seen && Atomics.load(inspected, 0) === 0 ? stood + 1 : 0;
  seen = now;
  // Once for each stand: a process that this could not end may run again and hang anew.
  if (stood !== ticks) return;
  tell(`${name} hangs and ends itself: its main thread has not run for ${String(ticks * tickMs / 1_000)} s, since ${new Date(ranAtMs[0]!).toISOString()}. ` +
    `${repeated} If nothing starts it again, as Compose does, start it yourself.`, () => {
    // Zero is a free place. A dead one's number is nobody else's yet, since only the main thread collects it.
    for (const pid of children) if (pid > 0) end(pid);
    end(process.pid);
    // The first process of a container gets no such signal from inside it.
    setTimeout(() => {
      if (Atomics.load(beats, 0) !== now) return;
      tell(`${name} still hangs: it is the first process of its container and cannot end itself. Restart the container. With an init process, as \`init: true\` gives it in Compose, it can.`, () => undefined);
    }, goneWithinMs);
  });
}, tickMs);
