/**
 * The load of the throughput measurement: instances that start, the people who do their User Tasks and the senders of their
 * Messages. It goes through the engine's published clients alone, so it runs unchanged against another version.
 *
 * A call that fails is made again with the same content after the pause that the platform's answer asks for, and counted.
 */
import type { JsonValue } from "../../src/port.ts";
import type { ProcessHost } from "../../src/process-port.ts";
import type { CommandOutcome } from "../../src/intake.ts";
import { came, completionOf, confirmed, keyOf, keyedPublicationOf, paid, publicationOf, startOf, type Kind } from "./throughput-model.ts";

export interface Engine {
  readonly processes: Pick<ProcessHost, "start" | "command" | "hostView">;
  /** Sends a Message as a command Workflow of its own. */
  readonly send: (command: ReturnType<typeof publicationOf>) => Promise<CommandOutcome>;
  readonly workflowIdOf: (instanceId: string) => string;
  readonly updateIdOf: (stimulus: JsonValue) => string;
}

export interface Deployed {
  readonly program: JsonValue;
  readonly population: string;
  readonly deploymentId: number;
  /** What its Message names have behind those of the model. */
  readonly suffix?: string;
  readonly config: Parameters<ProcessHost["start"]>[0]["config"];
}

/** What a caller waits for; `seen` is the time until a person finds the task, which the pauses between two looks make longer. */
export type Step = "start" | "completion" | "seen" | "message by key" | "message by variable";

export interface Journey {
  readonly plannedMs: number;
  startedMs: number | null;
  finishedMs: number | null;
  /** It was given up, not by the end of the phase but by an answer that no repeat changes. */
  lostMs: number | null;
}

export class Book {
  readonly journeys: Journey[] = [];
  readonly answers: { step: Step; fromMs: number; tookMs: number }[] = [];
  /** The calls that wait for an answer now. */
  readonly open = new Map<object, { step: Step; fromMs: number }>();
  readonly troubles: { atMs: number; what: string }[] = [];
  looks = 0;
  /** What each Message that had an outcome took, by the way it found its instance. */
  readonly efforts: { readonly atMs: number; readonly way: "key" | "variable"; readonly outcome: CommandOutcome }[] = [];

  trouble(what: string): void { this.troubles.push({ atMs: Date.now(), what }); }
}

/** As the platform: after a failed call 5 s, after an engine that had no room for the input at that moment half a second. */
export const pauses = { failedMs: 5_000, notTakenMs: 500, nobodyMs: 1_000, thinkingMs: 500, betweenMs: 500 };

/** What is looked at again after so long; a person who finds nothing looks less often. */
const looks = { usual: [300, 600, 1_200, 2_000], patient: [300, 600, 1_200, 2_400, 4_800, 10_000] };
export type People = keyof typeof looks;

export const sleep = (ms: number): Promise<void> => new Promise((resolve) => { setTimeout(resolve, ms); });

/** The end of a phase reached a journey that had not finished. */
class Over extends Error {}

/** The kind of a failure, without what names one instance. */
export function kindOf(error: unknown): string {
  const words: string[] = [];
  for (let cause: unknown = error; cause instanceof Error && words.length < 3; cause = cause.cause) words.push(`${cause.name}: ${cause.message}`);
  const told = words.length === 0 ? String(error) : words.join(" < ");
  return told.replaceAll(/[0-9a-f]{8,}[0-9a-f-]*/gu, "#").replaceAll(/\d+/gu, "#").replaceAll(/\s+/gu, " ").slice(0, 200);
}

/** One population under load until `over` says that the phase has ended. */
export class Load {
  readonly book = new Book();
  readonly #engine: Engine;
  readonly #deployed: readonly Deployed[];
  readonly #looks: readonly number[];
  readonly #kind: Kind | "short";
  readonly #over: () => boolean;
  readonly #name: string;
  #count = 0;

  /** The instances take turns over `deployed`. */
  constructor(engine: Engine, deployed: Deployed | readonly Deployed[], kind: Kind | "short", name: string, over: () => boolean, people: People = "usual") {
    [this.#engine, this.#deployed, this.#kind, this.#name, this.#over] = [engine, [deployed].flat(), kind, name, over];
    this.#looks = looks[people];
  }

  async #pause(ms: number): Promise<void> {
    await sleep(ms);
    if (this.#over()) throw new Over();
  }

  /** The answer to `call`, which is made again until there is one; its time counts from `fromMs`, all repeats included. */
  async #answered<T>(step: Step, fromMs: number, call: () => Promise<T>): Promise<T> {
    const waiting = {};
    this.book.open.set(waiting, { step, fromMs });
    try {
      for (;;) {
        if (this.#over()) throw new Over();
        const sentMs = Date.now();
        try {
          const answer = await call();
          const endedMs = Date.now();
          if (endedMs - sentMs > 30_000) this.book.trouble(`${step}: one call took over 30 s, for which the platform answers 503`);
          this.book.answers.push({ step, fromMs, tookMs: endedMs - fromMs });
          return answer;
        } catch (error) {
          if (this.#over()) throw new Over();
          this.book.trouble(`${step} sent again after ${kindOf(error)}`);
          await this.#pause(error instanceof Error && error.name === "NotTakenError" ? pauses.notTakenMs : pauses.failedMs);
        }
      }
    } finally {
      this.book.open.delete(waiting);
    }
  }

  /** The person's look at the instance until it stands at `task`. */
  async #seen(workflowId: string, task: string, fromMs: number): Promise<void> {
    for (let look = 0; ; look += 1) {
      await this.#pause(this.#looks[Math.min(look, this.#looks.length - 1)]!);
      this.book.looks += 1;
      try {
        const { view, halt } = await this.#engine.processes.hostView(workflowId);
        if (view?.openWaits.some(({ id }) => id.elementId === task) === true) {
          this.book.answers.push({ step: "seen", fromMs, tookMs: Date.now() - fromMs });
          return;
        }
        if (halt !== null) throw new Lost(`halted before ${task}`);
      } catch (error) {
        if (error instanceof Lost) throw error;
        if (this.#over()) throw new Over();
        this.book.trouble(`look repeated after ${kindOf(error)}`);
      }
    }
  }

  async #done(workflowId: string, instanceId: string, task: string, fromMs: number): Promise<void> {
    await this.#seen(workflowId, task, fromMs);
    await this.#pause(pauses.thinkingMs);
    const stimulus = completionOf(instanceId, task, 1, [{ name: `by${task}`, value: { kind: "string", value: "a person" } }]);
    const { outcome, code } = await this.#answered("completion", Date.now(),
      () => this.#engine.processes.command(workflowId, stimulus, this.#engine.updateIdOf(stimulus)));
    if (outcome !== "committed") throw new Lost(`completion of ${task} ${outcome} ${String(code)}`);
  }

  async #told(instanceId: string, way: "key" | "variable", suffix: string): Promise<void> {
    await this.#pause(pauses.betweenMs);
    const fromMs = Date.now();
    for (let attempt = 1; ; attempt += 1) {
      const id = `${way}-${instanceId}-${String(attempt)}`;
      const command = way === "key" ? keyedPublicationOf(id, paid + suffix, keyOf(instanceId)) : publicationOf(id, confirmed + suffix, instanceId);
      const outcome = await this.#answered(`message by ${way}`, fromMs, () => this.#engine.send(command));
      this.book.efforts.push({ atMs: Date.now(), way, outcome });
      if (outcome.kind === "committed") return;
      this.book.trouble(`message by ${way} sent anew: ${outcome.kind} ${outcome.code ?? ""}`.trim());
      await this.#pause(pauses.nobodyMs);
    }
  }

  /** Its Messages in the order in which the instance awaits them. */
  async #messages(instanceId: string, suffix: string): Promise<void> {
    if (this.#kind === "message" || this.#kind === "key") await this.#told(instanceId, "key", suffix);
    if (this.#kind === "message" || this.#kind === "variable") await this.#told(instanceId, "variable", suffix);
  }

  /** One instance from its start to its end; it never fails, and the book tells how it went. */
  async journey(plannedMs: number): Promise<void> {
    const { processes, workflowIdOf } = this.#engine;
    const instanceId = `${this.#name}-${String(this.#count += 1).padStart(6, "0")}`;
    const { program, config, population, deploymentId, suffix = "" } = this.#deployed[this.#count % this.#deployed.length]!;
    const workflowId = workflowIdOf(instanceId);
    const journey: Journey = { plannedMs, startedMs: null, finishedMs: null, lostMs: null };
    this.book.journeys.push(journey);
    try {
      // A Process that a Message begins: the search of that Message, which finds nobody who waits. The prototype does not begin the Process from it, so the start stands behind it.
      if (this.#kind === "short") await this.#answered("message by variable", plannedMs, () => this.#engine.send(publicationOf(`came-${instanceId}`, came, instanceId)));
      const { outcome, code } = await this.#answered("start", plannedMs,
        () => processes.start({ workflowId, program, config, population: { population, deploymentId }, start: startOf(instanceId) }));
      // The repeat of a start whose answer was lost finds its own instance.
      if (outcome !== "committed" && code !== "workflow-already-started") throw new Lost(`start ${outcome} ${String(code)}`);
      journey.startedMs = Date.now();
      await this.#done(workflowId, instanceId, "Approve", journey.startedMs);
      const approvedMs = Date.now();
      if (this.#kind === "short") {
        await this.#told(instanceId, "key", suffix);
        journey.finishedMs = Date.now();
        return;
      }
      const [told, shipped] = await Promise.allSettled([this.#messages(instanceId, suffix), this.#done(workflowId, instanceId, "Ship", approvedMs)]);
      for (const part of [shipped, told]) if (part.status === "rejected") throw part.reason;
      journey.finishedMs = Date.now();
    } catch (error) {
      if (error instanceof Over) return;
      journey.lostMs = Date.now();
      this.book.trouble(`LOST: ${error instanceof Lost ? error.message : kindOf(error)}`);
    }
  }
}

class Lost extends Error {}

/** Starts of a steady rate, each at its own time whatever became of those before. */
export const steadily = (load: Load, perMinute: number, over: () => boolean): Promise<void> => paced(load, () => perMinute, over);

/** The same at a rate that may change on the way. */
export async function paced(load: Load, perMinute: () => number, over: () => boolean): Promise<void> {
  for (let plannedMs = Date.now(); !over(); plannedMs += 60_000 / perMinute()) {
    while (Date.now() < plannedMs && !over()) await sleep(Math.min(200, plannedMs - Date.now()));
    if (!over()) void load.journey(plannedMs);
  }
}

/** As many instances under way as `wanted` says at each time: one that ends is followed by the next at once. */
export async function crowding(load: Load, wanted: () => number, over: () => boolean): Promise<void> {
  let active = 0;
  while (!over()) {
    while (active < wanted()) {
      active += 1;
      void load.journey(Date.now()).then(() => sleep(50)).then(() => { active -= 1; });
    }
    await sleep(20);
  }
}

/** The data that an instance carries to its largest state: three variables of `bytes` in all, whose Strings repeat nothing. */
export const bulk = (prefix: string, bytes: number): JsonValue[] => Array.from({ length: 3 }, (_, at) => {
  const name = `${prefix}${String(at + 1)}`;
  return { name, value: { kind: "list", value: Array.from({ length: 16 }, (_entry, line) => ({ kind: "string", value: `${name}~${String(line)}~`.padEnd(Math.floor(bytes / 48), "x") })) } };
});
