/**
 * Kernel admission outside the caller's process, under limits of time and memory. No bound of a program bounds the cost of its
 * admission: 28 Parallel Gateways with a Sequence Flow to every later one, 69 KiB, took 40 s of processor time
 * (2026-12-28). So admission runs in a process that can be ended, and a program whose admission is ended has no verdict,
 * which is never a refusal of the program.
 *
 * An admission begins in the quick place, which takes one after the other. One still running after `quickMs` moves on
 * with its process to the slow place, and the quick place goes on with a new one; while the slow place is taken it is
 * ended instead and begins again there in its turn. So a program costs the ones behind it `quickMs` at most, and never
 * more than two processes are at work. An admission whose process V8 ended by a failed check of its own
 * (`HelperEnd.V8Check`) is run once more, at the end of its line, so that this holds for its repeat too.
 */
import { createHash } from "node:crypto";

import type { AdmissionAnswer, AdmissionOrder, AdmissionReply } from "./admission-process.js";
import { HelperEnd, HelperEnded, HelperProcess } from "./helper-process.js";
import type { JsonValue } from "./port.js";

export type AdmissionLimits = Readonly<{
  /** How long an admission may keep the ones behind it waiting. */
  quickMs: number;
  /** How long an admission may run in the place that ends it. */
  runMs: number;
  /** How long a program without a verdict gets that answer again before its admission is tried anew. */
  repeatMs: number;
  /** The old generation of one process's heap. */
  heapMb: number;
  /** How long a process without an admission is kept for the next one. */
  idleMs: number;
}>;

/**
 * The slowest realistic program known, 125 Tasks at the byte bound, takes 1.5 to 2.6 s of processor time, so `runMs`
 * leaves it four times that. The largest heap seen, of 20 Parallel Gateways, was 102 MB, and `heapMb` is five times that
 * (both 2026-12-28).
 */
export const admissionLimits: AdmissionLimits = { quickMs: 2_000, runMs: 10_000, repeatMs: 600_000, heapMb: 512, idleMs: 60_000 };

/** The stack that V8 may use in a thread, in KB, and so what an admission had there; a process has a quarter of it by default. */
const stackKb = 3_904;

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

/** Its process reached the heap limit. */
export class AdmissionOutOfMemory extends AdmissionUnfinished {
  override readonly evidence: string;

  constructor({ repeatMs }: AdmissionLimits, cause: unknown) {
    super("an admission needed more memory than its process may take", { cause });
    this.evidence = `Checking the model needs more memory than the engine gives it, so the engine did not accept it. ${noJudgement} ` +
      `Simplify the model, or send the same one again after ${String(repeatMs / 60_000)} minutes; until then it gets this answer.`;
  }
}

/** Others were checked for as long as the caller waits. */
export class AdmissionNotReached extends AdmissionUnfinished {
  override readonly evidence = `The engine was still checking this or other models when the request had to be answered. ${noJudgement} Send it again.`;
}

/** Its process did not start or ended by a failure, which `cause` names by facts that the log may write. */
export class AdmissionProcessFailed extends AdmissionUnfinished {
  override readonly evidence = `The check of the model failed inside the engine, whose log says why, so the engine did not accept the model. ${noJudgement} Send it again.`;
}

/** V8 ended its first process by a failed check of its own (`HelperEnd.V8Check`) and its repeat answered: told once for such an admission, so that its frequency is seen. */
export class AdmissionRepeated extends Error {
  override readonly cause: Error;

  constructor(cause: Error) {
    super("V8 ended the process of an admission by a failed check of its own, and the repeat answered");
    this.cause = cause;
  }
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
  /** The end that its one repeat follows, `null` before that. */
  repeatedAfter: Error | null = null;

  constructor(readonly digest: string, readonly program: string, readonly report: AdmissionReporter) {
    this.settled = new Promise((resolve) => { this.settle = resolve; });
  }
}

const builtInErrors: ReadonlyMap<string, ErrorConstructor> = new Map([EvalError, RangeError, ReferenceError, SyntaxError, TypeError, URIError].map((type) => [type.name, type]));

/** The error that an admission process told, of its own class where that is one of the language's: the log names the class alone. */
function toldError({ name, message, stack }: Extract<AdmissionReply, { fault: unknown }>["fault"]): Error {
  return Object.assign(new (builtInErrors.get(name) ?? Error)(message), { name, stack });
}

/** Told why an admission did not finish, or that it needed its repeat. */
export type AdmissionReporter = (error: AdmissionUnfinished | AdmissionRepeated) => void;

/** An admission in its process; `timer` ends its stay in its place. */
type Run = Readonly<{ job: Job; helper: HelperProcess; timer: ReturnType<typeof setTimeout> }>;

export class AdmissionService {
  readonly #limits: AdmissionLimits;
  readonly #entry: URL;
  readonly #jobs = new Map<string, Job>();
  readonly #admitted = new Set<string>();
  readonly #unfinished = new Map<string, Readonly<{ error: AdmissionUnfinished; untilMs: number }>>();
  readonly #quickLine: Job[] = [];
  readonly #slowLine: Job[] = [];
  #quick: Run | null = null;
  #slow: Run | null = null;
  /** The process the last quick admission left, kept because a new one takes about 0.1 s to begin; `timer` ends it. */
  #idle: Readonly<{ helper: HelperProcess; timer: ReturnType<typeof setTimeout> }> | null = null;

  /** Starts no process before the first admission. */
  constructor(limits: AdmissionLimits = admissionLimits, entry = new URL("./admission-process.js", import.meta.url)) {
    this.#limits = limits;
    this.#entry = entry;
  }

  /**
   * What admission says of `program`, or no verdict after `waitMs`, whatever keeps it. `report` is told once why an
   * admission this call began did not finish or needed its repeat, and that this call could not wait longer; a remembered answer is told nobody.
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
      clearTimeout(idle?.timer);
      this.#quick = this.#begin(job, idle?.helper ?? null, this.#limits.quickMs, () => { this.#setAside(); });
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

  /** Calls `over` once a run that holds this timer has been in its place for `stayMs`. What came while this thread was held is read first. */
  #limit(stayMs: number, over: () => void): ReturnType<typeof setTimeout> {
    const timer = setTimeout(() => setImmediate(() => { if (this.#quick?.timer === timer || this.#slow?.timer === timer) over(); }), stayMs);
    return timer;
  }

  /** Hands `job` to `idle` or a new process; `null` when none could be made, which has settled the job. */
  #begin(job: Job, idle: HelperProcess | null, stayMs: number, over: () => void): Run | null {
    try {
      const helper = idle ?? this.#newProcess();
      helper.hold(true);
      // A process that cannot take it has ended, or never began, and says so by itself. One that never began may have no `send`.
      if (helper.child.pid !== undefined) {
        helper.child.send({ program: job.program, limitMs: 2 * this.#limits.runMs } satisfies AdmissionOrder, () => undefined);
      }
      return { job, helper, timer: this.#limit(stayMs, over) };
    } catch (cause) {
      this.#unanswered(job, new AdmissionProcessFailed("no process for an admission could be started", { cause }));
      return null;
    }
  }

  #newProcess(): HelperProcess {
    const helper = new HelperProcess(this.#entry, this.#limits.heapMb, [`--stack-size=${String(stackKb)}`]);
    helper.child.on("message", (reply: AdmissionReply) => {
      if ("answer" in reply) this.#answered(helper, reply.answer);
      else {
        this.#lost(helper, toldError(reply.fault), HelperEnd.Itself);
        helper.kill();
      }
    });
    helper.child.on("error", (cause) => { if (helper.child.pid === undefined) this.#lost(helper, cause, HelperEnd.Itself); });
    helper.child.on("close", (code, signal) => {
      this.#lost(helper, new HelperEnded(code, signal, helper.endedForWords), helper.endBy(signal));
    });
    return helper;
  }

  /** Takes the run of `helper` out of its place; `null` when the process is at no admission any more. */
  #leave(helper: HelperProcess): (Run & Readonly<{ slow: boolean }>) | null {
    const slow = this.#slow?.helper === helper;
    const run = slow ? this.#slow : this.#quick?.helper === helper ? this.#quick : null;
    if (run === null) return null;
    clearTimeout(run.timer);
    if (slow) this.#slow = null;
    else this.#quick = null;
    return { ...run, slow };
  }

  #answered(helper: HelperProcess, answer: AdmissionAnswer): void {
    const run = this.#leave(helper);
    if (run === null) return;
    if (run.slow) helper.kill();
    else this.#keep(helper);
    this.#jobs.delete(run.job.digest);
    if (answer !== "undecodable" && answer.refusals.length === 0) this.#remember(run.job.digest);
    if (run.job.repeatedAfter !== null) run.job.report(new AdmissionRepeated(run.job.repeatedAfter));
    run.job.settle(answer);
    this.#goOn();
  }

  #keep(helper: HelperProcess): void {
    helper.hold(false);
    this.#idle = { helper, timer: setTimeout(() => {
      this.#idle = null;
      helper.kill();
    }, this.#limits.idleMs).unref() };
  }

  #remember(digest: string): void {
    this.#admitted.add(digest);
    if (this.#admitted.size <= rememberedPrograms) return;
    for (const oldest of this.#admitted) {
      this.#admitted.delete(oldest);
      return;
    }
  }

  /** `helper` failed or ended, though no limit here ended it. */
  #lost(helper: HelperProcess, cause: Error, end: HelperEnd): void {
    if (this.#idle?.helper === helper) {
      clearTimeout(this.#idle.timer);
      this.#idle = null;
    }
    const run = this.#leave(helper);
    if (run === null) return;
    const { job, slow } = run;
    if (end === HelperEnd.V8Check && job.repeatedAfter === null && job.callers > 0) {
      job.repeatedAfter = cause;
      (slow ? this.#slowLine : this.#quickLine).push(job);
    } else if (end === HelperEnd.Memory) this.#unfinishedFor(job, new AdmissionOutOfMemory(this.#limits, cause));
    else this.#unanswered(job, new AdmissionProcessFailed("the process of an admission failed", { cause }));
    this.#goOn();
  }

  /** Whether V8 wrote its last words in `helper` before a limit came: then they say what became of the admission, and not the limit. */
  #endedForWords(helper: HelperProcess): boolean {
    const end = helper.endForWords();
    if (end !== null) this.#lost(helper, new HelperEnded(null, "SIGKILL", true), end);
    return end !== null;
  }

  /** The quick admission has kept the others waiting long enough. */
  #setAside(): void {
    const run = this.#quick;
    if (run === null || this.#endedForWords(run.helper)) return;
    this.#quick = null;
    if (this.#slow === null) {
      this.#slow = { ...run, timer: this.#limit(this.#limits.runMs - this.#limits.quickMs, () => { this.#expire(); }) };
    } else {
      run.helper.kill();
      this.#slowLine.push(run.job);
    }
    this.#runQuick();
  }

  /** The slow admission has run for as long as it may. */
  #expire(): void {
    const run = this.#slow;
    if (run === null || this.#endedForWords(run.helper)) return;
    this.#slow = null;
    run.helper.kill();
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

/** The one admission of this process, in the server and in the Worker alike. No Workflow reaches it, since it needs a process. */
export const programAdmission = new AdmissionService();
