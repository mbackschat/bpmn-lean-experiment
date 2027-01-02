/**
 * What the earlier Runs of a chain published. A Run answers for its own batches only (`publication.ts`), so a reader that
 * stands before the current Run's first revision is led back from it, Run by Run, to the one that holds its place. Each
 * Run's first Event names the one before it and the revision it began after, and takes no Worker to read.
 *
 * A Query of a closed Run replays the whole Run, for each page anew, since the Worker does not keep a Run that continued as
 * new: 2.7 to 4.4 s for 3,510 Events (measured 2026-12-28). So one Query asks for as many batches as an answer may hold, and
 * the pages of all readers are cut from what is kept of it. One such Query runs at a time, so that catching up leaves the
 * Workers to the instances that go on; whoever asks meanwhile is told to ask again.
 *
 * No Run ID leaves this module but to Temporal, and nothing is kept beyond the process: a new one reads again.
 */
import type { Client } from "@temporalio/client";

import { RunKind, type RunProcessArgs } from "./host-contract.js";
import type { PublicationReading } from "./process-port.js";
import { publicationQuery } from "./protocol.js";
import { PageKind, type PublicationPage } from "./publication.js";
import { firstRunEvent, workflowInput } from "./run-history.js";
import { sendingForAll, sendingOnce } from "./send-limit.js";

type AvailablePage = Extract<PublicationPage, { readonly kind: PageKind.Available }>;

/** How a Run began, by its first Event, which never changes. */
export interface RunBeginning {
  /** The revision it began after. */
  readonly base: number;
  /** The Run it continued, `null` for one that continued none. */
  readonly predecessor: string | null;
  /** `null` when Temporal does not say. */
  readonly startedAtMs: number | null;
}

/** What is asked of Temporal here. */
export interface RunReads {
  /** The chain's latest Run. */
  readonly current: (workflowId: string) => Promise<string>;
  /** `null` once Temporal says that it holds no such Run. */
  readonly beginning: (workflowId: string, runId: string) => Promise<RunBeginning | null>;
  /** The page of that Run alone; `withinMs` bounds a Query that no Worker may answer. */
  readonly page: (workflowId: string, runId: string, afterRevision: number, limit: number, withinMs?: number) => Promise<PublicationPage>;
  /** How long the Namespace keeps a closed Run, `null` when it does not say. */
  readonly retentionMs: () => Promise<number | null>;
}

export interface EarlierRunTerms {
  /** How long a reader waits for a part that is being read before it is told to ask again. */
  readonly waitMs: number;
  /**
   * The longest one Query of a closed Run may take, for which it holds up the others. A Run of 14,500 Events took up to
   * 13.4 s (measured 2026-12-28).
   */
  readonly partMs: number;
  /** The parts kept, of at most `chainCapacity.queryBytes` each. */
  readonly partsKept: number;
  /** How long a part is held for its reader at first, and the longest that readers who come back later can make it. */
  readonly partHeldMs: number;
  readonly longestHeldMs: number;
  /** The dropped parts of which it is kept that nobody had come for them. */
  readonly lostKept: number;
  /** The parts that wait to be read. */
  readonly partsWaiting: number;
  /** The Runs whose beginning is kept, a few hundred bytes each. */
  readonly runsKept: number;
  /** The first Events read for one reader, who asks again when they do not lead far enough. */
  readonly beginningsPerReading: number;
  /** The pause after a Run could not be read, which doubles each time up to `longestPauseMs`. */
  readonly shortestPauseMs: number;
  readonly longestPauseMs: number;
  /** The rest of a pause from which on a reader is told of it, and not to ask again as for a part that is being read. */
  readonly toldPauseMs: number;
  /** The Runs whose last failure is kept. */
  readonly failuresKept: number;
  /** How long after Temporal first said that it holds no such Run it is asked again before that is believed. */
  readonly secondLookMs: number;
  /** How long a Run is still looked for that is gone though the retention period since its end has not passed. */
  readonly goneEarlyMs: number;
}

export const earlierRunTerms: EarlierRunTerms = {
  waitMs: 0, partMs: 30_000, partsKept: 64, partHeldMs: 900_000, longestHeldMs: 14_400_000, lostKept: 1_000, partsWaiting: 32,
  runsKept: 50_000, beginningsPerReading: 100, shortestPauseMs: 1_000, longestPauseMs: 300_000, toldPauseMs: 60_000, failuresKept: 1_000, secondLookMs: 60_000, goneEarlyMs: 86_400_000,
};

/** One Query's answer from a closed Run: the batches after `after`, through the revision `through`. */
interface Part {
  readonly workflowId: string;
  readonly runId: string;
  readonly after: number;
  readonly through: number;
  readonly page: AvailablePage;
  /** Since when it is held for its reader, `null` once a reader was told its end or stands there. */
  readonly heldSinceMs: number | null;
}

/** A part of the Run `runId`, which ends at the revision `end`, that a reader asked for. */
interface Wanted {
  readonly workflowId: string;
  readonly runId: string;
  readonly after: number;
  readonly end: number;
  readonly read: Promise<void>;
  readonly settle: () => void;
}

/** A part that was dropped before its reader came back: how long it was held, and until when nobody missing it shows that to be too long. */
interface Lost {
  readonly heldMs: number;
  readonly untilMs: number;
}

/** Why the last reading of a Run failed, until a reader was told, and when the next one may begin. */
interface Failure {
  readonly times: number;
  readonly untilMs: number;
  readonly untold: { readonly error: unknown } | null;
}

interface Neighbour extends RunBeginning {
  readonly runId: string;
}

/** That a Run is gone can then be told by the time alone that it was looked for. */
export class RetentionUnreadableError extends Error {
  override readonly name = "RetentionUnreadableError";

  constructor(cause: unknown) {
    super("Temporal does not tell how long the Namespace keeps closed Runs; the connection needs the right to call DescribeNamespace", { cause });
  }
}

const unread = (paused: boolean): PublicationReading => ({ kind: "pending", paused });

export class EarlierRuns {
  readonly #reads: RunReads;
  readonly #terms: EarlierRunTerms;
  readonly #now: () => number;
  readonly #beginnings = new Map<string, RunBeginning>();
  /** By Run and first revision; the first one was not used for the longest time. */
  readonly #parts = new Map<string, Part>();
  readonly #wanted = new Map<string, Wanted>();
  readonly #failures = new Map<string, Failure>();
  /** When Temporal first said of a Run that it holds none such. */
  readonly #missing = new Map<string, number>();
  /** By their names, the parts that were dropped before their reader came back. */
  readonly #lost = new Map<string, Lost>();
  #heldMs: number;
  #reading = false;
  #toldRetention = false;

  constructor(reads: RunReads, terms: Partial<EarlierRunTerms> = {}, now: () => number = Date.now) {
    this.#reads = reads;
    this.#terms = { ...earlierRunTerms, ...terms };
    this.#heldMs = this.#terms.partHeldMs;
    this.#now = now;
  }

  /**
   * What the chain published after `afterRevision`, cut to `limit` pairs of batches. The chain's latest Run is asked first each time
   * and named by its ID from there on: its head is the chain's, which every answer carries, since a reader that knows a
   * later revision takes the end of an earlier Run for a head that moved back.
   */
  async read(workflowId: string, afterRevision: number, limit: number): Promise<PublicationReading> {
    this.#release(workflowId, afterRevision);
    const runId = await this.#reads.current(workflowId);
    const beginning = await this.#beginning(workflowId, runId);
    if (beginning === null) throw new Error(`Temporal removed the latest Run of ${workflowId} while its publication was read`);
    const held = afterRevision >= beginning.base;
    const latest = await this.#reads.page(workflowId, runId, held ? afterRevision : beginning.base, held ? limit : 1);
    if (latest.kind !== PageKind.Available) throw new Error(`the latest Run of ${workflowId} does not hold what it published itself`);
    if (held) return latest;
    const { headRevision } = latest;
    let successor: Neighbour = { runId, ...beginning };
    for (let read = 0; ;) {
      if (successor.predecessor === null) throw new Error(`the first Run of ${workflowId} began after the revision ${String(successor.base)}`);
      if (!this.#beginnings.has(successor.predecessor) && (read += 1) > this.#terms.beginningsPerReading) return unread(false);
      const earlier = await this.#beginning(workflowId, successor.predecessor);
      if (earlier === null) {
        const gone = await this.#isGone(workflowId, successor, successor.predecessor);
        return gone === null ? unread(true) : { kind: PageKind.Gap, retainedAfterRevision: successor.base, headRevision, early: gone === "early" };
      }
      if (earlier.base <= afterRevision) {
        return await this.#fromRun(workflowId, successor.predecessor, successor.base, afterRevision, limit, headRevision);
      }
      if (earlier.base > successor.base) throw new Error(`a Run of ${workflowId} began after the revision its successor began after`);
      successor = { runId: successor.predecessor, ...earlier };
    }
  }

  async #beginning(workflowId: string, runId: string): Promise<RunBeginning | null> {
    const known = this.#beginnings.get(runId);
    const beginning = known ?? await this.#reads.beginning(workflowId, runId);
    if (beginning !== null) {
      this.#missing.delete(runId);
      keep(this.#beginnings, runId, beginning, this.#terms.runsKept);
    }
    return beginning;
  }

  /**
   * Whether the Run `runId`, which `successor` names and Temporal did not find, is gone for good: a reader is told so once
   * and then gives the steps up. So it is looked for again some time later, with the successor read anew in between. One
   * that is gone before the retention period since its end has passed was deleted by somebody, or this server is not the
   * one that held it, so it is looked for much longer; and so is one whose retention period nobody can tell. Such a one is
   * `"early"`, and `null` is one that may still be found.
   */
  async #isGone(workflowId: string, successor: Neighbour, runId: string): Promise<"expected" | "early" | null> {
    const sinceMs = this.#missing.get(runId);
    if (sinceMs === undefined) keep(this.#missing, runId, this.#now(), this.#terms.runsKept);
    if (sinceMs === undefined || this.#now() - sinceMs < this.#terms.secondLookMs) return null;
    const again = await this.#reads.beginning(workflowId, successor.runId);
    if (again?.predecessor !== runId) {
      this.#beginnings.delete(successor.runId);
      return null;
    }
    if (await this.#beginning(workflowId, runId) !== null) return null;
    // A Run begins when the one before it closes.
    const retentionMs = await this.#retentionMs();
    if (retentionMs !== null && successor.startedAtMs !== null && this.#now() - successor.startedAtMs >= retentionMs) return "expected";
    return this.#now() - sinceMs >= this.#terms.goneEarlyMs ? "early" : null;
  }

  /** `null` too where Temporal refuses to tell it, as without the right to; the first reader is told why. */
  async #retentionMs(): Promise<number | null> {
    try {
      return await this.#reads.retentionMs();
    } catch (error) {
      if (this.#toldRetention) return null;
      this.#toldRetention = true;
      throw new RetentionUnreadableError(error);
    }
  }

  /** The page after `after` of the closed Run `runId`, which ends where its successor begins, at `end`. */
  async #fromRun(workflowId: string, runId: string, end: number, after: number, limit: number, headRevision: number): Promise<PublicationReading> {
    for (let waited = false; ; waited = true) {
      const part = this.#partWith(runId, after);
      if (part !== null) {
        const page = cut(part.page, after, limit, headRevision);
        this.#release(workflowId, page.execution.at(-1)!.throughRevision);
        return page;
      }
      const failure = this.#failures.get(runId);
      if (failure?.untold != null) {
        this.#failures.set(runId, { ...failure, untold: null });
        throw failure.untold.error;
      }
      const pauseMs = failure === undefined ? 0 : failure.untilMs - this.#now();
      if (pauseMs > 0) return unread(pauseMs >= this.#terms.toldPauseMs);
      const wanted = this.#want(workflowId, runId, end, after);
      if (waited || wanted === null || this.#terms.waitMs === 0) return unread(false);
      await within(this.#terms.waitMs, wanted.read);
    }
  }

  #partWith(runId: string, after: number): Part | null {
    for (const [name, part] of this.#parts) {
      if (part.runId !== runId || after < part.after || after >= part.through) continue;
      keep(this.#parts, name, part, this.#terms.partsKept);
      return part;
    }
    return null;
  }

  /**
   * Holds no part any longer that ends at or before `revision`, where a reader of the chain stands, whichever process told it
   * so far. Only one that is itself led back to an earlier Run says so: the reader of the executions that has caught up asks
   * again and again, and would take the parts from the reader of the occurrences that is still behind.
   */
  #release(workflowId: string, revision: number): void {
    for (const [name, part] of this.#parts) {
      if (part.workflowId === workflowId && part.through <= revision && part.heldSinceMs !== null) this.#parts.set(name, { ...part, heldSinceMs: null });
    }
  }

  /**
   * Puts the part in the line, where it stands once however many ask for it; `null` when the line is full. The line goes on
   * with every reader that asks, since it stands still while there is no place for another part.
   */
  #want(workflowId: string, runId: string, end: number, after: number): Wanted | null {
    const name = partName(runId, after);
    const lost = this.#lost.get(name);
    if (lost !== undefined) {
      this.#lost.delete(name);
      this.#heldMs = Math.max(this.#heldMs, Math.min(this.#terms.longestHeldMs, 2 * lost.heldMs));
    }
    if (!this.#wanted.has(name) && this.#wanted.size < this.#terms.partsWaiting) {
      const { promise: read, resolve: settle } = Promise.withResolvers<void>();
      this.#wanted.set(name, { workflowId, runId, after, end, read, settle });
    }
    // Whoever asks next gets the part, so it does not end with this reader, whose attempt may be shorter than one Query takes. The
    // pause after a failure is kept here (`#failures`); a repeat of the connection's would outlive its close (TD-010).
    void sendingForAll(() => sendingOnce(() => this.#readWanted()));
    return this.#wanted.get(name) ?? null;
  }

  /**
   * Whether there is a place for another part. One that is held for its reader is not dropped for a newer one: with more
   * readers than places each would find its part gone and have it read again, all of them without end. Who does not come
   * back would stop the line, so a part is held for a time only, which runs out for all places together. That time cannot be
   * right for every number of readers, whose turn comes the later the more they are. So one that comes back for a part it
   * lost doubles the time that part was held, until its like are in time; how long it was away says nothing, since a person
   * may come back after days. A part that nobody has come for as long again halves the time, if that is still the present one.
   */
  #hasPlace(): boolean {
    if (this.#parts.size < this.#terms.partsKept) return true;
    for (const [name, lost] of this.#lost) {
      if (this.#now() < lost.untilMs) continue;
      if (lost.heldMs >= this.#heldMs) this.#heldMs = Math.max(this.#terms.partHeldMs, lost.heldMs / 2);
      // Its reader may still come, and then shows the opposite.
      this.#lost.set(name, { ...lost, untilMs: Infinity });
    }
    const longestUnused = [...this.#parts];
    const [name, part] = longestUnused.find(([, { heldSinceMs }]) => heldSinceMs === null)
      ?? longestUnused.find(([, { heldSinceMs }]) => this.#now() - heldSinceMs! >= this.#heldMs) ?? [];
    if (name === undefined) return false;
    if (part!.heldSinceMs !== null) keep(this.#lost, name, { heldMs: this.#heldMs, untilMs: this.#now() + this.#heldMs }, this.#terms.lostKept);
    this.#parts.delete(name);
    return true;
  }

  /**
   * Reads the parts of the line, one at a time and in their order, as long as there is a place for them. It never rejects: a
   * failure is kept for the reader.
   */
  async #readWanted(): Promise<void> {
    if (this.#reading) return;
    this.#reading = true;
    for (;;) {
      const [next] = this.#wanted;
      if (next === undefined || !this.#hasPlace()) break;
      const [name, wanted] = next;
      try {
        keep(this.#parts, name, await this.#part(wanted), this.#terms.partsKept);
        this.#failures.delete(wanted.runId);
      } catch (error) {
        const times = (this.#failures.get(wanted.runId)?.times ?? 0) + 1;
        const pauseMs = Math.min(this.#terms.longestPauseMs, this.#terms.shortestPauseMs * 2 ** Math.min(times - 1, 30));
        keep(this.#failures, wanted.runId, { times, untilMs: this.#now() + pauseMs, untold: { error } }, this.#terms.failuresKept);
        // Temporal may have removed the Run, which only its first Event tells: a Query says the same of other failures.
        this.#beginnings.delete(wanted.runId);
      }
      this.#wanted.delete(name);
      wanted.settle();
    }
    this.#reading = false;
  }

  async #part({ workflowId, runId, after, end }: Wanted): Promise<Part> {
    // The count of batches is the reader's; what an answer may hold is bounded by its bytes, whatever the count (`readPage`).
    const page = await this.#reads.page(workflowId, runId, after, Number.MAX_SAFE_INTEGER, this.#terms.partMs);
    const through = page.kind === PageKind.Available ? page.execution.at(-1)?.throughRevision : undefined;
    if (page.kind !== PageKind.Available || page.headRevision !== end || through === undefined || through <= after) {
      throw new Error(`an earlier Run of ${workflowId} does not publish the revisions after ${String(after)} to ${String(end)}, where the next one begins`);
    }
    return { workflowId, runId, after, through, page, heldSinceMs: this.#now() };
  }
}

const partName = (runId: string, after: number): string => `${runId} ${String(after)}`;

/** The first `limit` pairs of batches of `page` after `after`, in the form `readPage` gives them. */
function cut({ kind, execution, occurrences }: AvailablePage, after: number, limit: number, headRevision: number): AvailablePage {
  const first = execution.findIndex(({ throughRevision }) => throughRevision > after);
  return { kind, headRevision, execution: execution.slice(first, first + limit), occurrences: occurrences.slice(first, first + limit) };
}

/** Sets `key` as the latest of `kept` and drops the ones beyond `most` that were used longest ago. */
function keep<V>(kept: Map<string, V>, key: string, value: V, most: number): void {
  kept.delete(key);
  kept.set(key, value);
  for (const oldest of kept.keys()) {
    if (kept.size <= most) break;
    kept.delete(oldest);
  }
}

/** Waits for `read`, for at most `ms`. */
async function within(ms: number, read: Promise<void>): Promise<void> {
  let timer: NodeJS.Timeout | undefined;
  await Promise.race([read, new Promise<void>((resolve) => { timer = setTimeout(resolve, ms); })]);
  clearTimeout(timer);
}

/**
 * `RunReads` of the Namespace `client` serves. Once `closing` is aborted no closed Run is asked any more, and the Query of one that is
 * under way ends: nobody waits for it there, and closing the connection does not end it.
 */
export function runReads(client: Client, closing: AbortSignal): RunReads {
  return {
    current: async (workflowId) => (await client.workflow.getHandle(workflowId).describe()).runId,
    beginning: async (workflowId, runId) => {
      const event = await firstRunEvent(client, workflowId, runId);
      if (event === null) return null;
      const args = await workflowInput<RunProcessArgs>(client, workflowId, event);
      if (args === undefined) throw new TypeError(`a Run of ${workflowId} holds no argument`);
      const seconds = event.eventTime?.seconds;
      const startedAtMs = seconds == null ? null : seconds.toNumber() * 1_000;
      if (args.kind !== RunKind.Continue) return { base: 0, predecessor: null, startedAtMs };
      const predecessor = event.workflowExecutionStartedEventAttributes?.continuedExecutionRunId;
      return { base: args.cursor.revision, predecessor: predecessor ? predecessor : null, startedAtMs };
    },
    page: async (workflowId, runId, afterRevision, limit, withinMs) => {
      const query = () => client.workflow.getHandle(workflowId, runId).query(publicationQuery, afterRevision, limit);
      if (withinMs === undefined) return await query();
      closing.throwIfAborted();
      // A signal of its own: the SDK adds a listener for each call and never removes it, and `closing` lasts as long as the process.
      const own = new AbortController();
      const end = (): void => { own.abort(); };
      closing.addEventListener("abort", end);
      try {
        return await client.withAbortSignal(own.signal, () => client.withDeadline(Date.now() + withinMs, query));
      } finally {
        closing.removeEventListener("abort", end);
      }
    },
    retentionMs: () => namespaceRetentionMs(client),
  };
}

/** For how long the Namespace of `client` keeps a Run that ended, `null` where the server does not say. */
export async function namespaceRetentionMs(client: Client): Promise<number | null> {
  const { config } = await client.workflowService.describeNamespace({ namespace: client.options.namespace });
  const seconds = config?.workflowExecutionRetentionTtl?.seconds;
  return seconds == null ? null : seconds.toNumber() * 1_000;
}
