/**
 * PROBE, never merged: Workers that hold steps, as the SDK's core (1.27.0) and the server (1.31.2) do, for the yardstick. `Farm` there ends one step before it takes the next,
 * and no step of it ever runs out of time. Here each of a Worker's two Workflow threads holds up to a hundred steps, a step goes through its thread's line several times, the
 * server's time for it runs from the moment the Worker took it, and a Run whose step ended too late is built again from its history behind the real `RebuildGate`.
 */
import type { Leave, RebuildGate } from "../../src/rebuild-gate.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const { RebuildGate: Gate } = await load("rebuild-gate") as typeof import("../../src/rebuild-gate.ts");

export const number = (name: string, usual: number): number => Number(process.env[name] ?? usual);
export const sizes = {
  /** `worker.ts`, `workflowPolls`. */
  places: number("PLACES", 100), polls: 16,
  /** SDK: for how long a step waits in the queue of the Worker that holds its Run. */
  stickyMs: 10_000,
  /** `capacity.ts`, `instanceTaskTimeout`; the server's own for every other Workflow. */
  instanceMs: number("INSTANCE_MS", 30_000), otherMs: number("OTHER_MS", 10_000),
  /** From a place that is free to the step in it, and from the answer to the server's word on it: two calls of some milliseconds. */
  callMs: 5,
  /** Without the gate every Run is rebuilt at once. */
  hasGate: process.env["GATE"] !== "off",
  /** Whether the core tells the server of each attempt that is given back; 1.27.0 tells of the first alone. */
  tellsAll: process.env["TELLS"] === "all",
  /** The main thread's part of each pass; both Workers of a process share that thread. Not measured. */
  mainPart: number("MAIN", 0),
  refuses: process.env["REFUSES"] !== "off",
  /** Rebuilds wait outside of the places. */
  outside: process.env["OUTSIDE"] === "1",
};

interface Price { readonly stepMs: number; readonly rebuildMs: number;
  /** Turns to the Workflow for one step: one more for each local Activity whose answer it awaits. */
  readonly activations: number }
interface Course { readonly stoodMs: (p: number) => number | null; readonly awake: (p: number) => Promise<void>; readonly isThere: (p: number) => boolean; readonly nowMs: () => number;
  readonly price: (of: string, isTask: boolean) => Price;
  /** The Run of a Workflow that is open now, and how much has come for it that no step has taken. */
  readonly comes: (of: string) => { readonly runId: string; readonly waiting: number } }

/** What the server holds for one Run. */
interface Run { readonly of: string; sticky: number | null; attempt: number; steps: number; isNew: boolean;
  /** The attempt that a Worker has, as the server tells of it. */
  under: Step | null; runId: string;
  /** Whether something came while the Worker had its last step. */
  wasDisturbed: boolean }
interface Step { readonly run: Run; readonly isTask: boolean; readonly atMs: number; readonly go: () => void; isOver: boolean; isLeft: boolean; startedMs: number | null; waiting: number;
  /** The step with which the Run begins anew, once more: the server refuses it for as long as something comes while a Worker has it (`respondWorkflowTaskCompleted`, buffered events). */
  readonly ends: (() => void) | null; readonly attempt: number; queuedMs: number }

const rest = (ms: number): Promise<void> => new Promise((resolve) => { setTimeout(resolve, ms); });
const isInstance = (of: string): boolean => /^(?:instance|rival|silent)/u.test(of);
const threads = ["instances", "intake"] as const;
type Thread = typeof threads[number];

/** One minute of one thread, as the trial should record it. */
interface Minute { took: number; ended: number; tooLate: number; rebuilt: number; rebuildMs: number; givenBack: number; unsaid: number; waitedMs: number; heldMs: number; most: number; rebuilding: number; looks: number; long: number; refused: number; readonly kinds: Record<string, number> }
const empty = (): Minute => ({ took: 0, ended: 0, tooLate: 0, rebuilt: 0, rebuildMs: 0, givenBack: 0, unsaid: 0, waitedMs: 0, heldMs: 0, most: 0, rebuilding: 0, looks: 0, long: 0, refused: 0, kinds: {} });

interface Line { spentMs: number; readonly waiting: { readonly ms: number; readonly go: () => void }[] }
/** A processor that several threads share: whoever has work and had the least of it goes on, as the system's scheduler does. */
class Processor {
  usedMs = 0;
  readonly #lines = new Map<string, Line>();
  #isBusy = false;
  #owedMs = 0;
  #nowMs = 0;
  readonly #awake: () => Promise<void>;
  constructor(awake: () => Promise<void>) { this.#awake = awake; }
  /** One pass of a thread, and before it the main thread's part of it. */
  async pass(thread: string, ms: number): Promise<void> {
    if (sizes.mainPart > 0) await this.#turn("main", ms * sizes.mainPart);
    await this.#turn(thread, ms * (1 - sizes.mainPart));
  }
  #turn(name: string, ms: number): Promise<void> {
    return new Promise((go) => {
      const line = this.#lines.get(name) ?? { spentMs: 0, waiting: [] };
      this.#lines.set(name, line);
      // One that had nothing to do saved no time for later.
      if (line.waiting.length === 0) line.spentMs = Math.max(line.spentMs, this.#nowMs);
      line.waiting.push({ ms, go });
      void this.#work();
    });
  }
  async #work(): Promise<void> {
    if (this.#isBusy) return;
    this.#isBusy = true;
    for (;;) {
      const line = [...this.#lines.values()].filter(({ waiting }) => waiting.length > 0).reduce<Line | null>((least, one) => least === null || one.spentMs < least.spentMs ? one : least, null);
      if (line === null) break;
      await this.#awake();
      const { ms, go } = line.waiting.shift()!;
      this.#nowMs = line.spentMs;
      line.spentMs += ms;
      this.#owedMs += ms;
      this.usedMs += ms;
      // The stand-in's clock has no less than a millisecond.
      const whole = Math.floor(this.#owedMs);
      if (whole >= 1) { this.#owedMs -= whole; await rest(whole); }
      go();
    }
    this.#isBusy = false;
  }
}

/** One of the two Workers of a process, each with its own thread, places and gate. */
class Side {
  held = 0;
  readonly sticky: Step[] = [];
  readonly cached = new Set<Run>();
  /** The Runs with a step in the core; one more step of each waits behind it and has a place as well. */
  readonly busy = new Map<Run, Step[]>();
  readonly gate: RebuildGate;
  readonly minutes: Minute[] = [];
  grabbed = 0;
  prefersSticky = true;
  waiting = 0;
  constructor(gate: RebuildGate) { this.gate = gate; }
}

export class HeldSteps {
  readonly tasks: Record<string, number> = {};
  readonly questions: Record<string, number> = {};
  readonly counts = { dropped: 0, forNobody: 0, moved: 0, rebuilt: 0, blockedMs: 0, openedOver: 0 };
  done = 0;
  /** The attempts of the Runs whose step the server gives again; the server holds questions back from them. */
  readonly attempts = new Map<string, number>();
  readonly #runs = new Map<string, Run>();
  readonly #shared: Readonly<Record<Thread, Step[]>> = { instances: [], intake: [] };
  readonly #processors: readonly Processor[];
  readonly #sides: readonly Readonly<Record<Thread, Side>>[];
  readonly #course: Course;
  constructor(course: Course, all: number) {
    this.#course = course;
    performance.now = () => Date.now();
    const side = () => new Side(new Gate(new AbortController().signal, (event) => { if (event === "opened over it") this.counts.openedOver += 1; }));
    this.#processors = Array.from({ length: all }, (_, p) => new Processor(() => course.awake(p)));
    this.#sides = Array.from({ length: all }, () => ({ instances: side(), intake: side() }));
  }
  get all(): number { return this.#processors.length; }
  get usedMs(): readonly number[] { return this.#processors.map(({ usedMs }) => Math.round(usedMs)); }
  isThere(p: number): boolean { return this.#course.isThere(p); }
  stoodMs(p: number): number | null { return this.#course.stoodMs(p); }
  awake(p: number): Promise<void> { return this.#course.awake(p); }

  turn(of: string, isTask: boolean, left?: AbortSignal): Promise<void> {
    return new Promise((go) => {
      const { runId } = this.#course.comes(of);
      const run = this.#runs.get(of) ?? { of, sticky: null, attempt: 1, steps: 0, isNew: true, under: null, runId, wasDisturbed: false };
      this.#runs.set(of, run);
      const offers = (): void => {
        const step = this.#offers(run, isTask, go, this.#course.nowMs());
        left?.addEventListener("abort", () => { step.isLeft = true; });
      };
      if (run.runId === runId) { offers(); return; }
      // The Workflow began anew: its next Run has no history, and no Worker of its own.
      const begins = (): void => {
        [run.runId, run.steps, run.isNew, run.sticky, run.attempt] = [runId, 0, true, null, 1];
        this.#lets(run);
        offers();
      };
      if (!run.wasDisturbed || !sizes.refuses) { begins(); return; }
      // The step after a refused one takes up what came, which also has the Run rebuilt; the next one then ends the Run.
      const refused = (): void => {
        this.#minute(run.sticky ?? 0, this.#thread(run)).refused += 1;
        run.sticky = null;
        this.#lets(run);
        this.#offers(run, true, () => { void rest(2 * sizes.callMs).then(() => { this.#offers(run, true, begins, this.#course.nowMs(), refused); }); }, this.#course.nowMs());
      };
      refused();
    });
  }
  #lets(run: Run): void { for (const sides of this.#sides) sides[this.#thread(run)].cached.delete(run); }

  #thread(run: Run): Thread { return isInstance(run.of) ? "instances" : "intake"; }

  #offers(run: Run, isTask: boolean, go: () => void, atMs: number, ends: (() => void) | null = null): Step {
    const step: Step = { run, isTask, atMs, go, isOver: false, isLeft: false, startedMs: null, waiting: 0, ends, attempt: run.attempt, queuedMs: this.#course.nowMs() };
    const thread = this.#thread(run);
    if (run.sticky === null || (this.stoodMs(run.sticky) ?? 0) > sizes.stickyMs) this.#toAll(thread, step);
    else {
      const home = run.sticky;
      this.#sides[home]![thread].sticky.push(step);
      void rest(sizes.stickyMs).then(() => {
        const own = this.#sides[home]![thread].sticky;
        const at = own.indexOf(step);
        if (at < 0) return;
        own.splice(at, 1);
        this.counts.moved += 1;
        if (isTask) run.sticky = null;
        this.#toAll(thread, step);
      });
      this.#takes(home, thread);
    }
    return step;
  }
  #toAll(thread: Thread, step: Step): void {
    this.#shared[thread].push(step);
    for (let p = 0; p < this.all; p += 1) this.#takes(p, thread);
  }

  /** A Worker takes steps for as long as it has places; one that stands still, as many as its polls had asked for. */
  #takes(p: number, thread: Thread): void {
    if (!this.isThere(p)) return;
    const side = this.#sides[p]![thread];
    const shared = this.#shared[thread];
    for (;;) {
      if (side.held - (sizes.outside ? side.waiting : 0) >= sizes.places || (side.sticky.length === 0 && shared.length === 0)) return;
      const stood = this.stoodMs(p);
      if (stood === null) side.grabbed = 0;
      else if ((side.grabbed += 1) > sizes.polls) return;
      const from = side.sticky.length > 0 && (side.prefersSticky || shared.length === 0) ? side.sticky : shared;
      side.prefersSticky = from !== side.sticky;
      const step = from.shift()!;
      if (!step.isTask && this.#course.nowMs() - step.atMs > 10_000) { this.counts.dropped += 1; continue; }
      this.#begins(p, thread, step);
    }
  }

  #minute(p: number, thread: Thread): Minute {
    const { minutes } = this.#sides[p]![thread];
    return minutes[Math.max(0, Math.floor(this.#course.nowMs() / 60_000) + 1)] ??= empty();
  }

  /** Each minute of a Worker from the first on, the first before second 0. */
  minutesOf(p: number, thread: Thread): readonly Readonly<Record<string, number | Readonly<Record<string, number>>>>[] {
    return this.#sides[p]![thread].minutes.map(({ waitedMs, heldMs, rebuildMs, ...all }) => ({ ...all, waited: Math.round(waitedMs / Math.max(1, all.took)), held: Math.round(heldMs / Math.max(1, all.took)), forARebuild: Math.round(rebuildMs / Math.max(1, all.rebuilt)) }));
  }

  #begins(p: number, thread: Thread, step: Step): void {
    const side = this.#sides[p]![thread];
    const { run, isTask } = step;
    side.held += 1;
    const minute = this.#minute(p, thread);
    minute.took += 1;
    minute.most = Math.max(minute.most, side.held);
    minute.waitedMs += this.#course.nowMs() - step.queuedMs;
    step.startedMs = this.#course.nowMs();
    step.waiting = this.#course.comes(run.of).waiting;
    if (isTask) {
      run.under = step;
      const ms = (isInstance(run.of) ? sizes.instanceMs : sizes.otherMs) + (run.attempt > 3 ? Math.min(600_000, 5_000 * 2 ** (run.attempt - 4)) : 0);
      void rest(ms).then(() => { if (!step.isOver) this.#again(step); });
    }
    const line = side.busy.get(run);
    if (line === undefined) { side.busy.set(run, []); void this.#runsOn(p, thread, step); } else line.push(step);
  }

  /** The server ends this attempt and gives the next one to all; only one that did not come from the Worker's own queue counts (`failWorkflowTask`). */
  #again(step: Step): void {
    step.isOver = true;
    const { run } = step;
    run.under = null;
    if (run.sticky !== null) { run.sticky = null; run.attempt = 1; } else run.attempt += 1;
    if (run.attempt > 1) this.attempts.set(run.of, run.attempt - 1);
    this.#offers(run, true, step.go, step.atMs, step.ends);
  }

  async #runsOn(p: number, thread: Thread, first: Step): Promise<void> {
    const side = this.#sides[p]![thread];
    for (let step: Step | undefined = first; step !== undefined; step = side.busy.get(first.run)!.shift()) {
      const answered = await this.#does(p, thread, step);
      const minute = this.#minute(p, thread);
      const heldMs = this.#course.nowMs() - step.startedMs!;
      minute.heldMs += heldMs;
      // What the core warns of, without the time behind another step of the same Run.
      if (heldMs > 5_000) minute.long += 1;
      if (!answered) side.cached.delete(step.run);
      side.held -= 1;
      void rest(sizes.callMs).then(() => { this.#takes(p, thread); });
    }
    side.busy.delete(first.run);
  }

  /** Whether the Worker may go on with the Run that it holds. */
  async #does(p: number, thread: Thread, step: Step): Promise<boolean> {
    const side = this.#sides[p]![thread];
    const processor = this.#processors[p]!;
    const { run, isTask } = step;
    const { stepMs, rebuildMs, activations } = this.#course.price(run.of, isTask);
    let leave: Leave = () => undefined;
    // Each activation goes to the thread twice, with what it is to do and for what it told; the building goes there once more (`threaded-vm.ts`).
    if (!side.cached.has(run)) {
      if (!run.isNew) {
        side.waiting += 1;
        const minute = this.#minute(p, thread);
        minute.rebuilding = Math.max(minute.rebuilding, side.waiting);
        if (sizes.outside) this.#takes(p, thread);
        try {
          if (sizes.hasGate) leave = await side.gate.enter({ workflowId: run.of, runId: run.of, taskMs: isInstance(run.of) ? sizes.instanceMs : sizes.otherMs,
            attempt: async () => {
              this.#minute(p, thread).looks += 1;
              await processor.pass("main", 1);
              await rest(sizes.callMs);
              return run.under === null ? null : { number: run.under.attempt, startedMs: run.under.startedMs! };
            } });
        } catch {
          side.waiting -= 1;
          this.#minute(p, thread).givenBack += 1;
          if (isTask && !step.isOver) {
            if (step.attempt === 1 || sizes.tellsAll) { await rest(sizes.callMs); if (!step.isOver) this.#again(step); } else this.#minute(p, thread).unsaid += 1;
          }
          return false;
        }
        const begunMs = this.#course.nowMs();
        const passes = 1 + 2 * Math.max(1, run.steps);
        for (let at = 0; at < passes; at += 1) await processor.pass(thread, rebuildMs / passes);
        side.waiting -= 1;
        this.counts.rebuilt += 1;
        const now = this.#minute(p, thread);
        now.rebuilt += 1;
        now.rebuildMs += this.#course.nowMs() - begunMs;
      }
      side.cached.add(run);
    }
    for (let at = 0; at < 2 * activations; at += 1) {
      await processor.pass(thread, stepMs / 2 / activations);
      // The main thread runs the local Activity between two of them.
      if (at % 2 === 1 && at < 2 * activations - 1) await processor.pass("main", 0.2);
    }
    leave(true);
    await rest(sizes.callMs);
    this.done += 1;
    const by = isTask ? this.tasks : this.questions;
    const kind = /^(?:intake-)?([a-z]+)/u.exec(run.of)?.[1] ?? run.of;
    by[kind] = (by[kind] ?? 0) + 1;
    if (step.isLeft) this.counts.forNobody += 1;
    if (isTask && step.isOver) { this.#minute(p, thread).tooLate += 1; return false; }
    if (isTask) {
      run.wasDisturbed = this.#course.comes(run.of).waiting > step.waiting;
      // `UnhandledCommand`: the core lets go of the Run and says so at DEBUG alone (1.27.0, `worker/workflow/mod.rs`).
      if (step.ends !== null && run.wasDisturbed) { [step.isOver, run.under, run.attempt] = [true, null, 1]; step.ends(); return false; }
    }
    const ended = this.#minute(p, thread);
    ended.ended += 1;
    ended.kinds[isTask ? kind : `asked ${kind}`] = (ended.kinds[isTask ? kind : `asked ${kind}`] ?? 0) + 1;
    step.isOver = true;
    if (isTask) {
      [run.sticky, run.attempt, run.isNew, run.under] = [p, 1, false, null];
      run.steps += 1;
      this.attempts.delete(run.of);
    }
    step.go();
    return true;
  }
}
