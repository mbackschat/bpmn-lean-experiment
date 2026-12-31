/**
 * Part of a measurement, never merged: which Runs a Worker had under way at a time, by which kind of poll each came and how long
 * it kept its place. The SDK tells a slot supplier no Run, so a place is matched to a Run by its time: the SDK marks a place as
 * used just before it hands over the first activation of the Task (`@temporalio/worker` 1.27.0).
 */
import type { Place } from "./places.ts";

interface Activation { readonly runId: string; readonly isReplaying: boolean; readonly historyLength: number; readonly jobs: readonly Readonly<Record<string, unknown>>[] }
interface Built { readonly workflow: { activate(activation: unknown): Promise<unknown> } }
/** What the SDK's Worker calls on itself for each activation (1.27.0, `src/worker.ts`); both methods are protected. */
interface Insides {
  handleActivation(workflow: unknown, input: { readonly activation: Activation; readonly synthetic: boolean }): Promise<unknown>;
  createWorkflow(...given: unknown[]): Promise<Built>;
}

/** One Workflow Task in the Worker: from the first activation it brought to the answer to its last one. */
export interface Stretch {
  readonly runId: string;
  /** Whether the Worker had nothing of the Run and built it from its first Event. */
  cold: boolean;
  /** Whether that meant to replay what the Run did before, so no new start. */
  readonly replays: boolean;
  /** When the gate let it pass (`src/rebuild-gate.ts`), `null` without a gate. */
  passedAt: number | null;
  readonly beganAt: number;
  endedAt: number | null;
  activations: number;
  fromEvent: number;
  toEvent: number;
  /** The time that the one Workflow thread worked on it. */
  threadMs: number;
  threadFrom: number | null;
  threadTo: number | null;
  failed: string | null;
}

/** What the gate did, by the time. */
export interface GateRecord { readonly at: number; readonly event: string; readonly runId: string; readonly waiting: number }

export class Watch {
  readonly stretches: Stretch[] = [];
  readonly gate: GateRecord[] = [];
  readonly #open = new Map<string, Stretch>();
  /** Until when the Workflow thread has work: it takes one message after the other. */
  #threadBusyUntil = 0;
  /** Every Run that the SDK took out of the Worker's memory: how often. */
  evictions = 0;

  /** Hears the gate of `worker`, which stands open for good where `gated` is false. */
  hear(worker: object, gated: boolean): void {
    if (!("onGate" in worker)) throw new Error("the engine's Worker has no gate");
    const line = new Set<string>();
    worker.onGate = !gated ? null : (event: string, runId: string) => {
      if (event === "waits") line.add(runId); else line.delete(runId);
      const waiting = line.size;
      const at = performance.now();
      this.gate.push({ at, event, runId, waiting });
      const stretch = this.#open.get(runId);
      if (event === "passed" && stretch !== undefined) stretch.passedAt = at;
    };
  }

  /** Watches `worker`, which does not run yet, or every Worker whose prototype it is. */
  attach(worker: object): void {
    const insides = worker as Insides;
    const handle = insides.handleActivation;
    const create = insides.createWorkflow;
    if (typeof handle !== "function" || typeof create !== "function") throw new Error("the SDK's Worker has other insides than those watched");
    const watch = this;
    insides.handleActivation = async function (workflow, input) {
      // The SDK empties the list of jobs while it handles them.
      const { runId, isReplaying, historyLength } = input.activation;
      const evicts = input.activation.jobs.some((job) => job["removeFromCache"] != null);
      const works = input.activation.jobs.some((job) => job["removeFromCache"] == null);
      const begins = input.activation.jobs.some((job) => job["initializeWorkflow"] != null);
      if (evicts) watch.evictions += 1;
      if (works) watch.#began(runId, historyLength, begins, isReplaying);
      try {
        return await handle.call(this, workflow, input);
      } finally {
        const stretch = watch.#open.get(runId);
        if (stretch !== undefined && (evicts || !isReplaying)) {
          stretch.endedAt = performance.now();
          if (evicts) stretch.failed ??= "taken out of memory";
          watch.#open.delete(runId);
        }
      }
    };
    insides.createWorkflow = async function (...given) {
      const runId = (given[0] as Activation).runId;
      const sent = performance.now();
      const built = await create.apply(this, given).catch((error: unknown) => {
        const stretch = watch.#open.get(runId);
        if (stretch !== undefined) stretch.failed = error instanceof Error && error.name === "GivenBack" ? "given back" : `not built: ${String(error).slice(0, 60)}`;
        throw error;
      });
      watch.#worked(runId, watch.#open.get(runId)?.passedAt ?? sent);
      const activate = built.workflow.activate.bind(built.workflow);
      built.workflow.activate = async (activation) => {
        const from = performance.now();
        try { return await activate(activation); } finally { watch.#worked(runId, from); }
      };
      return built;
    };
  }

  #began(runId: string, historyLength: number, cold: boolean, replays: boolean): void {
    let stretch = this.#open.get(runId);
    if (stretch === undefined) {
      stretch = { runId, cold, replays: cold && replays, passedAt: null, beganAt: performance.now(), endedAt: null, activations: 0, fromEvent: historyLength, toEvent: historyLength,
        threadMs: 0, threadFrom: null, threadTo: null, failed: null };
      this.#open.set(runId, stretch);
      this.stretches.push(stretch);
    }
    stretch.activations += 1;
    stretch.toEvent = Math.max(stretch.toEvent, historyLength);
  }

  /** A message sent to the thread at `sent` has just been answered. */
  #worked(runId: string, sent: number): void {
    const [now, stretch] = [performance.now(), this.#open.get(runId)];
    const from = Math.max(sent, this.#threadBusyUntil);
    this.#threadBusyUntil = Math.max(this.#threadBusyUntil, now);
    if (stretch === undefined) return;
    stretch.threadMs += Math.max(0, now - from);
    stretch.threadFrom ??= from;
    stretch.threadTo = now;
  }
}

/** How far before a Task's first activation its place may have been marked, and after it, since both tell the main thread apart. */
const [markedBeforeMs, markedAfterMs] = [2_000, 100] as const;

/** The place of each stretch, and among how many it was chosen: the places marked in time that no earlier stretch has. */
export function placesOf(stretches: readonly Stretch[], record: readonly Place[]): ReadonlyMap<Stretch, Readonly<{ place: Place; among: number }>> {
  const free = record.filter((place) => place.usedAt !== null).sort((left, right) => left.usedAt! - right.usedAt!);
  const found = new Map<Stretch, Readonly<{ place: Place; among: number }>>();
  for (const stretch of [...stretches].sort((left, right) => left.beganAt - right.beganAt)) {
    const near = free.filter(({ usedAt }) => usedAt! >= stretch.beganAt - markedBeforeMs && usedAt! <= stretch.beganAt + markedAfterMs);
    const [place] = near;
    if (place === undefined) continue;
    free.splice(free.indexOf(place), 1);
    found.set(stretch, { place, among: near.length });
  }
  return found;
}

const during = (at: number, from: number | null, to: number | null): boolean => from !== null && from <= at && (to === null || to > at);

/** What was under way at `at`: cold Runs, all Runs, and the places in use of both kinds of poll. */
export interface Moment { readonly at: number; readonly cold: number; readonly runs: number; readonly shared: number; readonly own: number }
export const momentAt = (at: number, stretches: readonly Stretch[], record: readonly Place[]): Moment => {
  const [runs, used] = [stretches.filter(({ beganAt, endedAt }) => during(at, beganAt, endedAt)), record.filter(({ usedAt, releasedAt }) => during(at, usedAt, releasedAt))];
  return { at, cold: runs.filter(({ cold }) => cold).length, runs: runs.length, shared: used.filter(({ shared }) => shared).length, own: used.filter(({ shared }) => !shared).length };
};

/**
 * The moment with the most cold Runs under way, the most places in use at any moment, and for how long more Runs were under way
 * than places in use, counting only spans of more than 50 ms, since the SDK tells the two apart from one another.
 */
export function account(stretches: readonly Stretch[], record: readonly Place[], until: number): Readonly<{ most: Moment; mostShared: number; mostOwn: number; withoutMs: number }> {
  const times = [...stretches.flatMap(({ beganAt, endedAt }) => [beganAt, endedAt ?? until]), ...record.flatMap(({ usedAt, releasedAt }) => usedAt === null ? [] : [usedAt, releasedAt ?? until])]
    .sort((left, right) => left - right);
  let most: Moment = { at: 0, cold: 0, runs: 0, shared: 0, own: 0 };
  let [mostShared, mostOwn, withoutMs, since] = [0, 0, 0, null as number | null];
  for (const at of times) {
    const now = momentAt(at, stretches, record);
    if (now.cold > most.cold) most = now;
    mostShared = Math.max(mostShared, now.shared);
    mostOwn = Math.max(mostOwn, now.own);
    if (now.runs > now.shared + now.own) since ??= at;
    else if (since !== null) {
      if (at - since > 50) withoutMs += at - since;
      since = null;
    }
  }
  if (since !== null) withoutMs += until - since;
  return { most, mostShared, mostOwn, withoutMs };
}

/** The most Runs whose history was replayed at a time, by the time the Workflow thread first and last worked on each. */
export function mostReplayed(stretches: readonly Stretch[]): number {
  const spans = stretches.filter(({ replays, threadFrom, threadTo }) => replays && threadFrom !== null && threadTo !== null);
  // The last answer of one and the first message of the next may meet.
  return Math.max(0, ...spans.map(({ threadFrom }) => spans.filter((other) => other.threadFrom! <= threadFrom! && other.threadTo! > threadFrom! + 5).length));
}

/** Each time a Run was given back: when, and when the core came with its next Task and what became of that, `null` for none. */
export function givenBack(stretches: readonly Stretch[]): readonly Readonly<{ runId: string; at: number; next: Stretch | null }>[] {
  return stretches.filter(({ failed }) => failed === "given back").map((stretch) => ({ runId: stretch.runId, at: stretch.endedAt ?? stretch.beganAt,
    next: stretches.find((other) => other.runId === stretch.runId && other.beganAt > stretch.beganAt) ?? null }));
}
