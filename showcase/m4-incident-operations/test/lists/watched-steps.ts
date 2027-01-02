/** Steps that the platform learns of from Temporal's list alone, and when each of them shows where a person looks. */
import { setTimeout as delay } from "node:timers/promises";

import { completeWork, engineInstancesSince, engineProcessLocatorForCanonicalProcess } from "@bpmn-lean/engine-api";
import type { EngineHost } from "@bpmn-lean/engine-api";
import { decodePublicExecutionPublicationPage, decodePublicIncidentSnapshot, decodeWorkTaskSnapshot, executionPublicationPath, incidentsPath, workTasksPath } from "@bpmn-lean/platform-contracts";
import type { DeployedDefinitionVersion, ExecutionPublicationDecodeContext } from "@bpmn-lean/platform-contracts";

import type { Answer, Platform } from "../restore/restore-support.ts";

/** The user task that comes again with each step, and the value that says whether it does. */
export const taskElement = "Look";
export const againField = "again";

const observedAfter = "bpmn-projection-observed-after-epoch-ms";
/** A page asks the server for one instance, so only some of the steps are followed there. */
const stepsForOnePage = 20;
/** No more steps under way than this, so that a slow machine gets fewer steps and no pile of them. */
const underWayAtMost = 100;
/** Its looks at Temporal's list are two pages at most, so four questions a second: beside the three of the platform the server's limit of 10 holds. */
const lookPauseMs = 500;

type Watched = {
  readonly id: string; readonly activation: number; readonly answeredMs: number;
  /** What Temporal's list showed before. */
  readonly mark: string | null | undefined; readonly isOnPage: boolean;
  listedMs?: number; shownMs?: number; pageMs?: number;
};

/** All in milliseconds. */
export type SeenSteps = Readonly<{
  wanted: number; taken: number; failed: readonly string[];
  /** From the request until the engine's answer: what waits for a Worker of the engine is in it. */
  answered: readonly number[];
  /** From the answer until Temporal's list shows another mark. */
  listed: readonly number[];
  /** From there until the list of tasks shows it: the pause between two looks, and what waits for a recovery Worker. */
  afterListed: readonly number[];
  shown: readonly number[]; page: readonly number[]; unseen: readonly string[];
}>;

/** What the lists said of themselves. */
export type ListAnswers = {
  asked: number; refused: number;
  /** Answers that said that some of it is older than permitted. */
  aged: number;
  oldestMs: number;
  /** By how much an answer claimed to be newer than a step that it lacked. */
  longestHiddenMs: number;
};

export class WatchedSteps {
  readonly lists: ListAnswers = { asked: 0, refused: 0, aged: 0, oldestMs: 0, longestHiddenMs: 0 };
  readonly #platform: Platform;
  readonly #host: EngineHost;
  readonly #taskQueue: string;
  readonly #definition: ExecutionPublicationDecodeContext["definition"];
  /** How often the task of each instance has come. */
  readonly #activations = new Map<string, number>();
  readonly #marks = new Map<string, string | null>();
  readonly #waiting = new Map<string, Watched>();
  /** The instances with a step under way. */
  readonly #taken = new Set<string>();
  #next = 0;

  /** The instances that are added are all of the one definition version. */
  constructor(
    platform: Platform, host: EngineHost, taskQueue: string,
    { processId: definitionKey, version, source: { sha256 }, semanticProfile: profile, sourceOverlay }: DeployedDefinitionVersion,
  ) {
    this.#platform = platform;
    this.#host = host;
    this.#taskQueue = taskQueue;
    this.#definition = { ref: { definitionKey, version, sha256 }, profile, sourceOverlay };
  }

  /** Takes up an instance whose task stands open for the first time. */
  add(id: string): void {
    this.#activations.set(id, 1);
  }

  /** Completes the task of `id` at the engine itself, so that the platform is told nothing. */
  async complete(id: string, again: boolean): Promise<void> {
    const activation = this.#activations.get(id) ?? 1;
    const result = await completeWork({
      host: this.#host, locator: engineProcessLocatorForCanonicalProcess(this.#taskQueue, id), hostingProcessInstanceId: id,
      completion: {
        commandId: `watched-${String(activation)}`, taskId: { processInstanceId: id, elementId: taskElement, activation },
        values: [{ name: againField, value: { kind: "boolean", value: again } }],
      },
    }, Date.now() + 30_000);
    if (result.kind !== "semantic" || result.outcome !== "committed") throw new Error(JSON.stringify(result));
    this.#activations.set(id, activation + 1);
  }

  /** Takes `count` steps, one every `everyMs`, each at an instance whose last one was seen, and waits up to `waitMs` until all are. */
  async take(count: number, everyMs: number, waitMs: number): Promise<SeenSteps> {
    await this.#look();
    const seen: Watched[] = [];
    const [failed, answered] = [[] as string[], [] as number[]];
    const underWay = new Set<Promise<void>>();
    const begunMs = performance.now();
    let isOver = false;
    const broken: unknown[] = [];
    const looks = ([[lookPauseMs, async () => { await this.#look(); }], [500, async () => { await this.#askLists(); }], [500, async () => { await this.#askPages(); }]] as const)
      .map(async ([pauseMs, look]) => { await this.#every(pauseMs, () => isOver, look).catch((error: unknown) => { broken.push(error); isOver = true; }); });
    for (let index = 0; index < count && !isOver; index += 1) {
      await delay(Math.max(0, begunMs + index * everyMs - performance.now()));
      const id = underWay.size < underWayAtMost ? this.#free() : undefined;
      if (id === undefined) continue;
      const mark = this.#marks.get(id);
      const askedMs = performance.now();
      const step: Promise<void> = this.complete(id, true).then(() => {
        const answeredMs = performance.now();
        answered.push(answeredMs - askedMs);
        const watched: Watched = { id, activation: this.#activations.get(id)!, answeredMs, mark, isOnPage: index % stepsForOnePage === 0 };
        seen.push(watched);
        this.#waiting.set(id, watched);
      }, (error: unknown) => { failed.push(String(error)); this.#activations.delete(id); }).finally(() => { underWay.delete(step); this.#taken.delete(id); });
      underWay.add(step);
    }
    await Promise.all(underWay);
    for (const endsMs = performance.now() + waitMs; this.#waiting.size > 0 && !isOver && performance.now() < endsMs;) await delay(100);
    isOver = true;
    await Promise.all(looks);
    if (broken.length > 0) throw broken[0];
    const unseen = [...this.#waiting.values()].map(({ id, activation, listedMs, shownMs, pageMs }) => JSON.stringify({ id, activation, listedMs, shownMs, pageMs }));
    this.#waiting.clear();
    const since = (from: (step: Watched) => number | undefined, to: (step: Watched) => number | undefined) => seen.flatMap((step) => {
      const [begins, ends] = [from(step), to(step)];
      return begins === undefined || ends === undefined ? [] : [Math.max(0, ends - begins)];
    });
    const answeredAt = ({ answeredMs }: Watched) => answeredMs;
    return {
      wanted: count, taken: seen.length, failed, answered, unseen, listed: since(answeredAt, ({ listedMs }) => listedMs),
      afterListed: since(({ listedMs }) => listedMs, ({ shownMs }) => shownMs), shown: since(answeredAt, ({ shownMs }) => shownMs), page: since(answeredAt, ({ pageMs }) => pageMs),
    };
  }

  /** The next instance in turn with no step that is still to be seen. */
  #free(): string | undefined {
    const ids = [...this.#activations.keys()];
    for (let tries = 0; tries < ids.length; tries += 1) {
      const id = ids[this.#next++ % ids.length]!;
      if (!this.#marks.has(id) || this.#waiting.has(id) || this.#taken.has(id)) continue;
      this.#taken.add(id);
      return id;
    }
    return undefined;
  }

  /** One look of its own at Temporal's list of running instances. */
  async #look(): Promise<void> {
    let page: string | null = null;
    do {
      const { instances, next } = await engineInstancesSince(this.#host, null, page, Date.now() + 10_000, true);
      const nowMs = performance.now();
      for (const { processInstanceId, mark } of instances) {
        this.#marks.set(processInstanceId, mark);
        const step = this.#waiting.get(processInstanceId);
        if (step !== undefined && step.listedMs === undefined && mark !== step.mark) this.#see(step, { listedMs: nowMs });
      }
      page = next;
    } while (page !== null);
  }

  async #askLists(): Promise<void> {
    const waiting = [...this.#waiting.values()];
    const tasks = await this.#platform.ask("GET", workTasksPath());
    const nowMs = performance.now();
    const claimedMs = this.#note(tasks);
    if (tasks.status === 200) {
      const activations = new Map(decodeWorkTaskSnapshot(tasks.body).tasks.map(({ task }) => [task.id.processInstanceId, task.id.activation]));
      for (const step of waiting) {
        if ((activations.get(step.id) ?? 0) >= step.activation) this.#see(step, { shownMs: step.shownMs ?? nowMs });
        else if (claimedMs !== null) this.lists.longestHiddenMs = Math.max(this.lists.longestHiddenMs, claimedMs - step.answeredMs);
      }
    }
    const incidents = await this.#platform.ask("GET", incidentsPath());
    if (this.#note(incidents) !== null) decodePublicIncidentSnapshot(incidents.body);
  }

  /** Notes what an answer says of itself, and returns the moment that it claims to be from. */
  #note({ status, body, headers }: Answer): number | null {
    this.lists.asked += 1;
    if (status !== 200) {
      this.lists.refused += 1;
      return null;
    }
    // The database of the test runs on the same machine, so its clock is this one.
    const ageMs = Date.now() - Number(headers.get(observedAfter));
    this.lists.oldestMs = Math.max(this.lists.oldestMs, ageMs);
    if ("aged" in (body as object)) this.lists.aged += 1;
    return performance.now() - ageMs;
  }

  async #askPages(): Promise<void> {
    await allOf([...this.#waiting.values()].filter(({ isOnPage, pageMs }) => isOnPage && pageMs === undefined).map(async (step) => {
      const { status, body } = await this.#platform.ask("GET", executionPublicationPath({ processInstanceId: step.id, afterRevision: 0 }));
      if (status !== 200) return;
      const { current } = decodePublicExecutionPublicationPage(body, { definition: this.#definition, processInstanceId: step.id, afterRevision: 0 });
      if (current?.state.openWaits.some(({ id }) => id.elementId === taskElement && id.activation >= step.activation)) this.#see(step, { pageMs: performance.now() });
    }));
  }

  #see(step: Watched, when: Partial<Watched>): void {
    Object.assign(step, when);
    // Once a list shows a step, Temporal's own list must have; a look of the test's own may only come later.
    if (step.listedMs !== undefined && step.shownMs !== undefined && (step.pageMs !== undefined || !step.isOnPage)) this.#waiting.delete(step.id);
  }

  async #every(pauseMs: number, isOver: () => boolean, look: () => Promise<void>): Promise<void> {
    while (!isOver()) {
      await look();
      await delay(pauseMs);
    }
  }
}

/** As `Promise.all`, but only once each has ended, so that nothing goes on behind a failure. */
export async function allOf<Promises extends readonly unknown[] | []>(all: Promises): Promise<{ -readonly [At in keyof Promises]: Awaited<Promises[At]> }> {
  await Promise.allSettled(all);
  return await Promise.all(all);
}

/** The median, 95 % and the longest of `times`, as the test prints them. */
export function spreadOf(times: readonly number[]): Readonly<{ count: number; median: number; p95: number; longest: number }> | null {
  if (times.length === 0) return null;
  const sorted = times.toSorted((left, right) => left - right);
  const at = (share: number) => Math.round(sorted[Math.ceil(share * sorted.length) - 1]!);
  return { count: times.length, median: at(0.5), p95: at(0.95), longest: at(1) };
}
