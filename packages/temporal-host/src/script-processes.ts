/**
 * Evaluates Scripts in processes of their own, each of which takes one at a time, so that a mistake in a model ends at
 * most the step it belongs to. A thread would not do: Node ends a thread at its heap limit only where the heap grows
 * bit by bit, and one allocation past the limit, such as a large array's, ends the whole process (Node 26.14.0, 2026-12-31).
 *
 * As a process has one Script at a time, its end names the Script that caused it. A lost or ended one is replaced when the
 * next Script needs it.
 */
import { fork, type ChildProcess } from "node:child_process";
import { fileURLToPath } from "node:url";

import { scriptNotBegunType } from "./activity-retry.js";
import type { ScriptRequest } from "./host-machine.js";
import { ScriptFailure, type ScriptResult } from "./port.js";
import type { ScriptOrder, ScriptReply } from "./script-process.js";

export type ScriptProcessLimits = Readonly<{
  /** How many processes there are at most, and so how many Scripts at once; the others wait in the order they came. */
  places: number;
  /** The old generation of one process's heap. The memory of typed arrays is outside it. */
  heapMb: number;
  /** How long a process without a Script is kept for the next one. */
  idleMs: number;
  /** The pause after a start that failed. */
  startAgainMs: number;
  /**
   * How long a Script waits here at least while no further process can be started. Refused at once, one after the other would
   * go through the places and into pauses of up to a minute, though a process here or at another Worker is soon free.
   */
  giveUpMs: number;
}>;

/** A new process takes about 0.1 s to begin, a standing one answers a small Script within about 1 ms (2026-12-31). */
export const scriptProcessLimits: ScriptProcessLimits = { places: 4, heapMb: 64, idleMs: 60_000, startAgainMs: 1_000, giveUpMs: 10_000 };

/** No process could take the Script in time: none was free or none could be started. That says nothing about the Script. */
export class ScriptNotBegun extends Error {
  override readonly name = scriptNotBegunType;
}

/** The Script's process was ended from outside, as by an operating system short of memory. */
export class ScriptProcessLost extends Error {
  override readonly name = "ScriptProcessLost";
}

/** The Script ended its process or did not come to an end in it, and would again. */
export class ScriptBroken extends Error {
  override readonly name = "ScriptBroken";

  readonly failure: ScriptFailure;

  constructor(failure: ScriptFailure, message: string) {
    super(message);
    this.failure = failure;
  }
}

/** Every process of this Worker that has not ended yet. They end with it: one that is busy would hear only later that it is gone. */
const living = new Set<ChildProcess>();
process.on("exit", () => { for (const child of living) child.kill("SIGKILL"); });

/** The signals by which a process ends itself, V8's own end at the heap limit (`SIGABRT`) among them. */
const ownEnds: ReadonlySet<string | null> = new Set([null, "SIGABRT", "SIGTRAP", "SIGILL", "SIGSEGV", "SIGBUS", "SIGFPE"]);

/** Far longer than a process takes to begin on a loaded machine. */
const startMs = 30_000;

/** What a Script reads of the Worker's environment through `Date` and `Intl`: the time zone and the language. */
const localeVariables = ["TZ", "LC_ALL", "LC_MESSAGES", "LANG"] as const;

export type ScriptTimes = Readonly<{
  /** The limit of the Script's own evaluation. */
  timeoutMs: number;
  /** How long it may wait for a process, a new one's start included. */
  beginWithinMs: number;
  /** How much longer than its limit it may take to answer before its process is ended. */
  overrunMs: number;
  /** Ends the Script, whether it waits or runs. */
  signal: AbortSignal;
  /** Ends it only while it waits. */
  waitSignal: AbortSignal;
}>;

interface Place {
  readonly child: ChildProcess;
  run: { readonly settle: (reply: ScriptReply | Error) => void } | null;
  /** Ends a process that does not begin, and one that has been without a Script for long enough. */
  timer?: ReturnType<typeof setTimeout>;
  /** The end of what the process wrote to its error output, of which only the words of V8 are read: the rest may quote the Script. */
  told: string;
}

export class ScriptProcesses {
  readonly #limits: ScriptProcessLimits;
  readonly #entry: string;
  /** Every process that has not ended yet. */
  readonly #places = new Set<Place>();
  readonly #idle: Place[] = [];
  readonly #line: { readonly sinceMs: number; readonly take: (place: Place | Error) => void }[] = [];
  #starting = 0;
  /** Why the last start failed, `null` once one succeeded. */
  #refused: ScriptNotBegun | null = null;
  /** Set during the pause after a start that failed, in which nothing else starts one. */
  #again: ReturnType<typeof setTimeout> | undefined;

  /** Starts no process before the first Script or `begin`. */
  constructor(limits: ScriptProcessLimits = scriptProcessLimits, entry = new URL("./script-process.js", import.meta.url)) {
    this.#limits = limits;
    this.#entry = fileURLToPath(entry);
  }

  /** The Script's result. Fails with one of the errors above, with the reason of a signal, or as the evaluation itself did. */
  async evaluate(request: ScriptRequest, { timeoutMs, beginWithinMs, overrunMs, signal, waitSignal }: ScriptTimes): Promise<ScriptResult> {
    const place = await this.#place(beginWithinMs, AbortSignal.any([signal, waitSignal]));
    let over: ReturnType<typeof setTimeout> | undefined;
    const reply = await new Promise<ScriptReply | Error>((resolve) => {
      const settle = (end: ScriptReply | Error): void => {
        clearTimeout(over);
        signal.removeEventListener("abort", stop);
        place.run = null;
        resolve(end);
      };
      const end = (reason: Error): void => {
        settle(reason);
        place.child.kill("SIGKILL");
      };
      const stop = (): void => { end(signal.reason as Error); };
      place.run = { settle };
      if (signal.aborted) return stop();
      signal.addEventListener("abort", stop, { once: true });
      // An answer that came while this thread was held is read first.
      over = setTimeout(() => setImmediate(() => {
        if (place.run?.settle === settle) end(new ScriptBroken(ScriptFailure.Time, `the Script did not end at its limit of ${String(timeoutMs)} ms, so its process was ended`));
      }), timeoutMs + overrunMs);
      place.child.send({ request, timeoutMs } satisfies ScriptOrder, () => undefined);
    });
    if (reply instanceof Error) throw reply;
    if ("result" in reply) return reply.result;
    const { name, message } = "fault" in reply ? reply.fault : { name: "Error", message: "the Script's process gave no answer" };
    throw Object.assign(new Error(message), { name });
  }

  /** Settles once a process stands ready, which is kept for the next Script, and fails with why none could be started for `giveUpMs`. */
  async begin(): Promise<void> {
    if (this.#places.size > this.#starting) return;
    // Longer than a start may take, so its own end tells why it failed.
    this.#free(await this.#place(2 * startMs, new AbortController().signal));
  }

  /** Throws while no further process can be started, as the last start showed, and tries another one, whose success the next call sees. */
  assertStarts(): void {
    if (this.#refused === null) return;
    const refused = this.#refused;
    if (this.#starting === 0 && this.#again === undefined) this.#start();
    throw refused;
  }

  /** A process that is free, which the caller has from then on. */
  #place(withinMs: number, signal: AbortSignal): Promise<Place> {
    return new Promise((resolve, reject) => {
      const waiter = { sinceMs: performance.now(), take: (place: Place | Error): void => {
        clearTimeout(late);
        signal.removeEventListener("abort", stop);
        const at = this.#line.indexOf(waiter);
        if (at >= 0) this.#line.splice(at, 1);
        if (place instanceof Error) reject(place);
        else resolve(place);
      } };
      const stop = (): void => { waiter.take(signal.reason as Error); };
      const late = setTimeout(() => {
        waiter.take(this.#refused ?? new ScriptNotBegun(`no process for Scripts was free within ${String(withinMs)} ms, of ${String(this.#limits.places)} at most`));
      }, withinMs);
      this.#line.push(waiter);
      if (signal.aborted) return stop();
      signal.addEventListener("abort", stop, { once: true });
      this.#goOn();
    });
  }

  /** Gives the free processes to the Scripts that wait, and starts one for each that is still without. */
  #goOn(): void {
    while (this.#line.length > 0 && this.#idle.length > 0) {
      const place = this.#idle.pop()!;
      clearTimeout(place.timer);
      hold(place, true);
      this.#line[0]!.take(place);
    }
    // One at a time while the last one failed, since each costs what may be short.
    while (this.#again === undefined && this.#starting < (this.#refused === null ? this.#line.length : Math.min(1, this.#line.length)) && this.#places.size < this.#limits.places) {
      this.#start();
    }
  }

  /** Notes a start that failed with `cause`, by the system's code where there is one, since its message may hold a path. */
  #failed(cause: unknown): void {
    const { code, message } = cause as NodeJS.ErrnoException;
    const refused = new ScriptNotBegun(`no process for Scripts can be started here: ${code ?? message}`, { cause });
    this.#refused = refused;
    for (const waiter of [...this.#line]) {
      if (performance.now() - waiter.sinceMs >= this.#limits.giveUpMs) waiter.take(refused);
    }
    this.#again ??= setTimeout(() => {
      this.#again = undefined;
      this.#goOn();
    }, this.#limits.startAgainMs).unref();
  }

  /** Starts a process, or notes why that failed. */
  #start(): void {
    try {
      this.#fork();
    } catch (cause) {
      this.#failed(cause);
    }
  }

  #fork(): void {
    const child = fork(this.#entry, [], {
      // Without the Worker's own: its `--max-old-space-size`, here or in `NODE_OPTIONS`, would take the place of this limit.
      execArgv: [`--max-old-space-size=${String(this.#limits.heapMb)}`],
      env: Object.fromEntries(localeVariables.flatMap((name) => process.env[name] === undefined ? [] : [[name, process.env[name]]])),
      stdio: ["ignore", "ignore", "pipe", "ipc"],
    });
    let late = false;
    const place: Place = { child, run: null, told: "", timer: setTimeout(() => {
      late = true;
      child.kill("SIGKILL");
    }, startMs) };
    let starting = true;
    const started = (): void => {
      if (!starting) return;
      starting = false;
      this.#starting -= 1;
      clearTimeout(place.timer);
    };
    this.#places.add(place);
    living.add(child);
    this.#starting += 1;
    child.stderr?.on("data", (text: Buffer) => { place.told = (place.told + text.toString()).slice(-65_536); });
    child.on("message", (reply: ScriptReply) => {
      if ("ready" in reply) {
        this.#refused = null;
        started();
      } else place.run?.settle(reply);
      if (child.connected && !child.killed) this.#free(place);
    });
    const ended = (reason: Error): void => {
      if (!this.#places.delete(place)) return;
      living.delete(child);
      clearTimeout(place.timer);
      const at = this.#idle.indexOf(place);
      if (at >= 0) this.#idle.splice(at, 1);
      if (starting) this.#failed(reason);
      started();
      place.run?.settle(reason);
      this.#goOn();
    };
    // A process that never began has no other end; an error of one that runs, as of a message it can no longer take, comes before its end.
    child.on("error", (error) => { if (child.pid === undefined) ended(error); });
    // Once its error output is read as well.
    child.on("close", (code, signal) => {
      if (!starting) return ended(this.#endOf(place, code, signal));
      ended(new Error(late ? `it was not ready within ${String(startMs / 1_000)} s` : `it ended ${signal === null ? `with code ${String(code)}` : `by ${signal}`} before it was ready`));
    });
  }

  #endOf({ told }: Place, code: number | null, signal: NodeJS.Signals | null): Error {
    if (!ownEnds.has(signal)) return new ScriptProcessLost(`the process of a Script was ended from outside by ${String(signal)}`);
    return told.includes("JavaScript heap out of memory")
      ? new ScriptBroken(ScriptFailure.Memory, `the Script needed more than the ${String(this.#limits.heapMb)} MB of memory it may use`)
      : new ScriptBroken(ScriptFailure.Ended, `the Script ended its process (${signal ?? `code ${String(code)}`})`);
  }

  #free(place: Place): void {
    this.#idle.push(place);
    hold(place, false);
    place.timer = setTimeout(() => {
      this.#idle.splice(this.#idle.indexOf(place), 1);
      place.child.kill("SIGKILL");
    }, this.#limits.idleMs).unref();
    this.#goOn();
  }
}

/** Whether `place` keeps the Worker's process running, which only one with a Script may. */
function hold({ child }: Place, held: boolean): void {
  const how = held ? "ref" : "unref";
  child[how]();
  child.channel?.[how]();
  (child.stderr as { ref?: () => void; unref?: () => void } | null)?.[how]?.();
}

/** The Script processes of this Worker process, whichever of its queues a Script comes from. */
export const scriptProcesses = new ScriptProcesses();
