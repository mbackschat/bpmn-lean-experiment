/**
 * Kernel admission outside the caller's thread, under a time limit. No bound of a program bounds the cost of its
 * admission: 28 Parallel Gateways with a Sequence Flow to every later one, 69 KiB, took 40 s of processor time
 * (2026-12-28). So admission runs in a thread that can be ended, and a program whose admission is ended has no verdict,
 * which is never a refusal of the program.
 *
 * An admission begins in the quick place, which takes one after the other. One still running after `quickMs` moves on
 * with its thread to the slow place, and the quick place goes on with a new thread; while the slow place is taken it is
 * ended instead and begins again there in its turn. So a program costs the ones behind it `quickMs` at most, and never
 * more than two threads run.
 */
import { createHash } from "node:crypto";
import { Worker } from "node:worker_threads";

import type { AdmissionAnswer } from "./admission-thread.js";
import type { JsonValue } from "./port.js";

export type AdmissionLimits = Readonly<{
  /** How long an admission may keep the ones behind it waiting. */
  quickMs: number;
  /** How long an admission may run in the place that ends it. */
  runMs: number;
  /** How long a program without a verdict gets that answer again before its admission is tried anew. */
  repeatMs: number;
  /** The old generation of one thread's heap; a process started with `--max-old-space-size` gives its threads that instead. */
  heapMb: number;
}>;

/**
 * The slowest realistic program known, 125 Tasks at the byte bound, takes 1.5 to 2.6 s of processor time, so `runMs`
 * leaves it four times that. The largest heap seen, of 20 Parallel Gateways, was 102 MB, and `heapMb` is five times that
 * (both 2026-12-28). Node ends the thread there and leaves the process alone (`admission-service.test.ts`).
 */
export const admissionLimits: AdmissionLimits = { quickMs: 2_000, runMs: 10_000, repeatMs: 600_000, heapMb: 512 };

/** Why an admission gave no verdict; `evidence` is what the author of the program is told. The log names only the class. */
export abstract class AdmissionUnfinished extends Error {
  abstract readonly evidence: string;
}

const noJudgement = "That is no judgement of the model.";

/** It ran for as long as it may. */
export class AdmissionTookTooLong extends AdmissionUnfinished {
  override readonly evidence: string;

  constructor({ runMs, repeatMs }: AdmissionLimits) {
    super("an admission ran for as long as it may");
    this.evidence = `The engine did not finish checking the model within ${String(runMs / 1_000)} seconds, so it did not accept it. ` +
      `${noJudgement} The check takes long when many Sequence Flows run between the Gateways or Sub-Processes are nested deeply. ` +
      `Simplify the model, or send the same one again after ${String(repeatMs / 60_000)} minutes; until then it gets this answer.`;
  }
}

/** Its thread reached the heap limit. */
export class AdmissionOutOfMemory extends AdmissionUnfinished {
  override readonly evidence: string;

  constructor({ repeatMs }: AdmissionLimits, cause: unknown) {
    super("an admission needed more memory than its thread may take", { cause });
    this.evidence = `Checking the model needs more memory than the engine gives it, so the engine did not accept it. ${noJudgement} ` +
      `Simplify the model, or send the same one again after ${String(repeatMs / 60_000)} minutes; until then it gets this answer.`;
  }
}

/** Others were checked for as long as the caller waits. */
export class AdmissionNotReached extends AdmissionUnfinished {
  override readonly evidence = `The engine was still checking this or other models when the request had to be answered. ${noJudgement} Send it again.`;
}

/** Its thread did not start or ended by a failure. */
export class AdmissionThreadFailed extends AdmissionUnfinished {
  override readonly evidence = `The check of the model failed inside the engine, whose log says why, so the engine did not accept the model. ${noJudgement} Send it again.`;
}

/** Admission's answer, or that it gave none in time. */
export type AdmissionVerdict = AdmissionAnswer | Readonly<{ unfinished: AdmissionUnfinished }>;

const admitted: AdmissionAnswer = Object.freeze({ refusals: [], skipped: [] });

/** How many admitted programs are remembered by their digest: as many as a population holds deployments. */
const rememberedPrograms = 4_096;

/** One program's admission, which every caller that asks for the same program meanwhile shares. */
class Job {
  readonly settled: Promise<AdmissionVerdict>;
  settle!: (verdict: AdmissionVerdict) => void;
  /** How many still wait for it. */
  callers = 0;

  constructor(readonly digest: string, readonly program: string, readonly report: AdmissionReporter) {
    this.settled = new Promise((resolve) => { this.settle = resolve; });
  }
}

/** Told why an admission did not finish. */
export type AdmissionReporter = (error: AdmissionUnfinished) => void;

/** An admission in its thread; `timer` ends its stay in its place. */
type Run = Readonly<{ job: Job; thread: Worker; timer: ReturnType<typeof setTimeout> }>;

export class AdmissionService {
  readonly #limits: AdmissionLimits;
  readonly #threadUrl: URL;
  readonly #jobs = new Map<string, Job>();
  readonly #admitted = new Set<string>();
  readonly #unfinished = new Map<string, Readonly<{ error: AdmissionUnfinished; untilMs: number }>>();
  readonly #quickLine: Job[] = [];
  readonly #slowLine: Job[] = [];
  #quick: Run | null = null;
  #slow: Run | null = null;
  /** The thread the last quick admission left, kept because a new one takes about 0.2 s to begin. */
  #idle: Worker | null = null;

  /** Starts no thread before the first admission. */
  constructor(limits: AdmissionLimits = admissionLimits, threadUrl = new URL("./admission-thread.js", import.meta.url)) {
    this.#limits = limits;
    this.#threadUrl = threadUrl;
  }

  /**
   * What admission says of `program`, or no verdict after `waitMs`, whatever keeps it. `report` is told once why an
   * admission this call began did not finish, and that this call could not wait longer; a remembered answer is told nobody.
   */
  async admit(program: JsonValue, waitMs: number, report: AdmissionReporter): Promise<AdmissionVerdict> {
    const text = JSON.stringify(program);
    const digest = createHash("sha256").update(text).digest("hex");
    if (this.#admitted.has(digest)) return admitted;
    const unfinished = this.#unfinished.get(digest);
    if (unfinished !== undefined && performance.now() < unfinished.untilMs) return { unfinished: unfinished.error };
    const known = this.#jobs.get(digest);
    const job = known ?? new Job(digest, text, report);
    job.callers += 1;
    if (known === undefined) {
      this.#jobs.set(digest, job);
      this.#quickLine.push(job);
      this.#runQuick();
    }
    let timer: ReturnType<typeof setTimeout> | undefined;
    const late = new Promise<"late">((resolve) => { timer = setTimeout(() => { resolve("late"); }, waitMs); });
    const verdict = await Promise.race([job.settled, late]);
    clearTimeout(timer);
    job.callers -= 1;
    if (verdict !== "late") return verdict;
    const error = new AdmissionNotReached("a caller could not wait longer for an admission");
    report(error);
    return { unfinished: error };
  }

  #runQuick(): void {
    while (this.#quick === null) {
      const job = this.#next(this.#quickLine);
      if (job === null) return;
      const idle = this.#idle;
      this.#idle = null;
      this.#quick = this.#begin(job, idle, this.#limits.quickMs, () => { this.#setAside(); });
    }
  }

  #runSlow(): void {
    while (this.#slow === null) {
      const job = this.#next(this.#slowLine);
      if (job === null) return;
      this.#slow = this.#begin(job, null, this.#limits.runMs, () => { this.#expire(); });
    }
  }

  /** The next of `line` that somebody still waits for; the ones before it are forgotten. */
  #next(line: Job[]): Job | null {
    for (let job = line.shift(); job !== undefined; job = line.shift()) {
      if (job.callers > 0) return job;
      this.#jobs.delete(job.digest);
    }
    return null;
  }

  /** Hands `job` to `idle` or a new thread; `null` when no thread could be made, which has settled the job. */
  #begin(job: Job, idle: Worker | null, stayMs: number, over: () => void): Run | null {
    let thread;
    try {
      thread = idle ?? this.#newThread();
    } catch (cause) {
      this.#unanswered(job, new AdmissionThreadFailed("no thread for an admission could be made", { cause }));
      return null;
    }
    // Only a thread at work may keep the process running.
    thread.ref();
    thread.postMessage(job.program);
    return { job, thread, timer: setTimeout(over, stayMs) };
  }

  #newThread(): Worker {
    const thread = new Worker(this.#threadUrl, { resourceLimits: { maxOldGenerationSizeMb: this.#limits.heapMb } });
    thread.on("message", (answer: AdmissionAnswer) => { this.#answered(thread, answer); });
    thread.on("error", (cause: unknown) => { this.#lost(thread, cause); });
    // An error comes before the exit it causes, so only an exit without one still finds the thread here.
    thread.on("exit", (code) => { this.#lost(thread, new Error(`the admission thread ended with code ${String(code)}`)); });
    return thread;
  }

  /** Takes the run of `thread` out of its place; `null` when the thread is at no admission any more. */
  #leave(thread: Worker): (Run & Readonly<{ slow: boolean }>) | null {
    const slow = this.#slow?.thread === thread;
    const run = slow ? this.#slow : this.#quick?.thread === thread ? this.#quick : null;
    if (run === null) return null;
    clearTimeout(run.timer);
    if (slow) this.#slow = null;
    else this.#quick = null;
    return { ...run, slow };
  }

  #answered(thread: Worker, answer: AdmissionAnswer): void {
    const run = this.#leave(thread);
    if (run === null) return;
    if (run.slow) {
      void thread.terminate();
    } else {
      thread.unref();
      this.#idle = thread;
    }
    this.#jobs.delete(run.job.digest);
    if (answer !== "undecodable" && answer.refusals.length === 0) this.#remember(run.job.digest);
    run.job.settle(answer);
    this.#goOn();
  }

  #remember(digest: string): void {
    this.#admitted.add(digest);
    if (this.#admitted.size <= rememberedPrograms) return;
    for (const oldest of this.#admitted) {
      this.#admitted.delete(oldest);
      return;
    }
  }

  /** `thread` failed or ended by itself. */
  #lost(thread: Worker, cause: unknown): void {
    if (this.#idle === thread) this.#idle = null;
    const run = this.#leave(thread);
    if (run === null) return;
    const outOfMemory = cause instanceof Error && (cause as NodeJS.ErrnoException).code === "ERR_WORKER_OUT_OF_MEMORY";
    if (outOfMemory) this.#unfinishedFor(run.job, new AdmissionOutOfMemory(this.#limits, cause));
    else this.#unanswered(run.job, new AdmissionThreadFailed("the thread of an admission failed", { cause }));
    this.#goOn();
  }

  /** The quick admission has kept the others waiting long enough. */
  #setAside(): void {
    const run = this.#quick;
    if (run === null) return;
    this.#quick = null;
    if (this.#slow === null) {
      this.#slow = { ...run, timer: setTimeout(() => { this.#expire(); }, this.#limits.runMs - this.#limits.quickMs) };
    } else {
      void run.thread.terminate();
      this.#slowLine.push(run.job);
    }
    this.#runQuick();
  }

  /** The slow admission has run for as long as it may. */
  #expire(): void {
    const run = this.#slow;
    if (run === null) return;
    this.#slow = null;
    void run.thread.terminate();
    this.#unfinishedFor(run.job, new AdmissionTookTooLong(this.#limits));
    this.#runSlow();
  }

  #goOn(): void {
    this.#runQuick();
    this.#runSlow();
  }

  /** The program itself is why its admission does not finish, so a repeat gets the same answer without a new one. */
  #unfinishedFor(job: Job, error: AdmissionUnfinished): void {
    const now = performance.now();
    for (const [digest, { untilMs }] of this.#unfinished) if (untilMs <= now) this.#unfinished.delete(digest);
    this.#unfinished.set(job.digest, { error, untilMs: now + this.#limits.repeatMs });
    this.#unanswered(job, error);
  }

  #unanswered(job: Job, error: AdmissionUnfinished): void {
    this.#jobs.delete(job.digest);
    job.report(error);
    job.settle({ unfinished: error });
  }
}

/** The one admission of this process, in the server and in the Worker alike. No Workflow reaches it, since it needs a thread. */
export const programAdmission = new AdmissionService();
