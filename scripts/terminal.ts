import { spawn, type ChildProcess } from "node:child_process";
import { createWriteStream } from "node:fs";
import path from "node:path";
import { setTimeout as delay } from "node:timers/promises";

const lookEveryMs = 200;

/** A shell with programs in it, as a person has one: its output can be read while it runs, and Ctrl-C reaches all of them. */
export class Terminal {
  readonly #name: string;
  readonly #child: ChildProcess;
  readonly #closed: Promise<void>;
  #output = "";
  #end: string | undefined;

  /** Runs `script` in `directory`; what it prints is also in the file `<name>.log` of `logs`. */
  constructor(name: string, script: string, directory: string, logs: string, environment: NodeJS.ProcessEnv) {
    this.#name = name;
    const log = createWriteStream(path.join(logs, `${name}.log`));
    // A process group of its own, which is what a real terminal signals.
    this.#child = spawn("bash", ["-euo", "pipefail", "-c", script], { cwd: directory, env: environment, detached: true, stdio: ["ignore", "pipe", "pipe"] });
    for (const stream of [this.#child.stdout!, this.#child.stderr!]) {
      stream.setEncoding("utf8").on("data", (text: string) => {
        this.#output += text;
        log.write(text);
      });
    }
    this.#closed = new Promise((resolve) => {
      const ended = (how: string): void => {
        this.#end ??= how;
        log.end(resolve);
      };
      this.#child.once("error", (error) => { ended(error.message); });
      this.#child.once("close", (code, signal) => { ended(signal ?? String(code)); });
    });
  }

  get output(): string {
    return this.#output;
  }

  /** Waits until `sign` was printed; fails when the programs end before or `withinMs` is over. */
  async shows(sign: RegExp, withinMs: number): Promise<void> {
    const until = Date.now() + withinMs;
    while (!sign.test(this.#output)) {
      if (this.#end !== undefined) throw new Error(`${this.#name} ended with ${this.#end} and never printed ${String(sign)}`);
      if (Date.now() >= until) throw new Error(`${this.#name} did not print ${String(sign)} within ${String(withinMs)} ms`);
      await delay(lookEveryMs);
    }
  }

  /** Waits for the end and tells the exit code, or the signal that ended it. */
  async ended(withinMs: number): Promise<string> {
    const waiting = new AbortController();
    await Promise.race([this.#closed, delay(withinMs, undefined, { signal: waiting.signal }).catch(() => undefined)]);
    waiting.abort();
    if (this.#end === undefined) throw new Error(`${this.#name} did not end within ${String(withinMs)} ms`);
    return this.#end;
  }

  /** Presses Ctrl-C and waits until the prompt is back. A program that had ended by itself is a failure. */
  async interrupt(withinMs: number): Promise<void> {
    if (this.#end !== undefined) throw new Error(`${this.#name} had ended with ${this.#end} before it was stopped`);
    this.#signal("SIGINT");
    await this.ended(withinMs);
  }

  /** Ends whatever still runs in it, at once. */
  kill(): void {
    this.#signal("SIGKILL");
  }

  #signal(signal: "SIGINT" | "SIGKILL"): void {
    if (this.#child.pid === undefined) return;
    try {
      process.kill(-this.#child.pid, signal);
    } catch (error) {
      if ((error as NodeJS.ErrnoException).code !== "ESRCH") throw error;
    }
  }
}
