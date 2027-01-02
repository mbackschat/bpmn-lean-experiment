/** PROBE, never merged: the Activities of the scalable intake (version 5), and what a Worker process remembers of the way to the parts. */
import { Context } from "@temporalio/activity";
import { QueryNotRegisteredError, QueryRejectedError, WorkflowClient, WorkflowExecutionAlreadyStartedError, WorkflowNotFoundError, type Client } from "@temporalio/client";

import { closedForGood } from "./closed-chain.js";
import {
  Asked, askQuery, asksQuery, bitOf, enterSignal, entriesSignal, entryKey, isLater, keyWorkflowId, lookQuery, looksQuery, looksSignal, noEffort, partId, patience, renewSignal, roomWorkflowId, sidesOf, wantSignal, wayQuery,
  type AskAnswer, type Children, type Effort, type Found, type HeldEntry, type IntakeActivities, type IntakeLocalActivities, type Look, type LookAnswer, type Moment, type PartLimits, type Removal,
} from "./intake.js";
import type { runIntakeKey, runIntakePart, runIntakeRoom } from "./intake-workflows.js";
import type { Wire } from "./port.js";
import { populationPort } from "./population-port.js";
import { wasGivenBack } from "./rebuild-gate.js";
import { runHistoryBackwards } from "./run-history.js";

const setting = (name: string, otherwise: number): number => Number(process.env[name] ?? otherwise);
/** Rule 19, lowered by a trial that has to see a division. */
const limits: PartLimits = { most: setting("INTAKE_MOST", 700), rest: setting("INTAKE_REST", 500), perSecond: setting("INTAKE_PER_SECOND", 10), brakeMs: setting("INTAKE_BRAKE_MS", 0),
  runEvents: setting("INTAKE_RUN_EVENTS", 0), carries: process.env["INTAKE_CARRIES"] === "1",
  ...setting("INTAKE_BYTES_AN_EVENT", 0) === 0 ? {} : { bytesAnEvent: setting("INTAKE_BYTES_AN_EVENT", 0) }, ...setting("INTAKE_SETTLE_MS", 0) === 0 ? {} : { settleMs: setting("INTAKE_SETTLE_MS", 0) } };

/** Rule 11, shortened by a trial. */
const ofRooms = { silenceMs: setting("INTAKE_SILENCE_MS", patience.silenceMs), waitsMs: setting("INTAKE_WAITS_MS", patience.waitsMs) };

/** The signposts that this process met; one never becomes a part that holds entries again. */
const signposts = new Map<string, Children>();
/** When this process last asked a part whether it became a signpost. */
const askedAt = new Map<string, number>();
const wayMs = 60_000;
/** A part hears of the looks with a key from each Worker, this many at a time, since a Query leaves no trace in it (rule 19). */
const looksTold = 50;
const keyedLooks = new Map<string, number>();

/** When this process last had an entry removed that stood behind its removal, by part, entry and revision. */
const removedAt = new Map<string, number>();
/** When it last told an instance that a part holds an entry of it that it never made. */
const renewedAt = new Map<string, number>();

const sleep = (ms: number): Promise<void> => new Promise((resolve) => { setTimeout(resolve, ms); });
const openOnly = new WeakMap<Client, WorkflowClient>();
function openChains(client: Client): WorkflowClient {
  const made = openOnly.get(client) ?? new WorkflowClient({ ...client.workflow.options, connection: client.workflow.connection, queryRejectCondition: "NOT_OPEN" });
  openOnly.set(client, made);
  return made;
}
/** A Run that continued as new or that was paused is rejected too and has not ended: whoever asked it asks again (`closed-chain.ts`, `closedForGood`). */
const isGone = (error: unknown): boolean => error instanceof WorkflowNotFoundError || (error instanceof QueryRejectedError && closedForGood[error.status]);

/** At most `places` at a time. */
async function each<T, R>(items: readonly T[], places: number, work: (item: T) => Promise<R>): Promise<R[]> {
  const results: R[] = [];
  let next = 0;
  await Promise.all(Array.from({ length: Math.min(places, items.length) }, async () => {
    while (next < items.length) { const at = next; next += 1; results[at] = await work(items[at] as T); }
  }));
  return results;
}

/** Nothing was heard for so long, so the search ends and its command's Workflow asks for another one later. */
const quietMs = 5_000;
/** An Activity has a minute; a search that hears answers all the time ends before it. */
const searchMs = 50_000;
class Later extends Error {
  /** The instance that did not answer. */
  readonly silent: string | undefined;
  /** There was no place to ask from, so nobody was asked. */
  readonly isUnasked: boolean;
  constructor(silent?: string, isUnasked = false) { super("later"); [this.silent, this.isUnasked] = [silent, isUnasked]; }
}
const spreadOver = (ms: number): number => ms * (1 + Math.random());
/** The library waits 1, 2, 4, 8 and 10 s behind such a refusal (`retry.rs`, SDK 1.27.0), far longer than a Workflow takes to change its Run. */
const isRefused = (error: unknown): boolean => [error, (error as Error | undefined)?.cause].some((each) => (each as { readonly code?: unknown } | undefined)?.code === 8);
/** The answer to `waiting`, or `Later` once `untilMs` has passed. */
async function orLater<T>(untilMs: number, waiting: Promise<T>): Promise<T> {
  let timer: NodeJS.Timeout | undefined;
  try {
    return await Promise.race([waiting, new Promise<never>((_, reject) => { timer = setTimeout(() => { reject(new Later()); }, Math.max(0, untilMs - Date.now())); })]);
  } finally {
    clearTimeout(timer);
  }
}

/** The places of one Worker process for questions of one kind under way: 16, of which one part or one instance has at most four. */
export class Places {
  readonly #under = new Map<string, number>();
  readonly #waiting: { readonly to: string; readonly go: () => void }[] = [];
  #free: number;
  readonly #most: number;
  constructor(free = 16, most = 4) { [this.#free, this.#most] = [free, most]; }

  async with<T>(to: string, untilMs: number, work: () => Promise<T>): Promise<T> {
    const waits = { to, go: (): void => undefined };
    const place = new Promise<void>((resolve) => { waits.go = resolve; });
    this.#waiting.push(waits);
    this.#give();
    try {
      await orLater(untilMs, place);
    } catch (error) {
      const at = this.#waiting.indexOf(waits);
      // Not in the line any more: the place was given in the moment in which the time ran out.
      if (at >= 0) this.#waiting.splice(at, 1); else this.#back(to);
      throw error;
    }
    try { return await work(); } finally { this.#back(to); }
  }
  #back(to: string): void {
    const left = (this.#under.get(to) ?? 1) - 1;
    if (left === 0) this.#under.delete(to); else this.#under.set(to, left);
    this.#free += 1;
    this.#give();
  }
  #give(): void {
    for (let at = 0; this.#free > 0 && at < this.#waiting.length;) {
      const { to, go } = this.#waiting[at]!;
      const under = this.#under.get(to) ?? 0;
      if (under >= this.#most) { at += 1; continue; }
      this.#waiting.splice(at, 1);
      this.#under.set(to, under + 1);
      this.#free -= 1;
      go();
    }
  }
}
/**
 * The looks into the parts, the questions of the commands to the instances and those of the rooms have places of their own: a question to an instance
 * that waits for its rebuild may hold its place for all of its five seconds, and 150 of them once kept every look waiting. With fewer for the
 * rooms than for the others a room would have its turn too seldom: 150 that hang need one each every three minutes, or none of them ever says "over".
 */
const [partPlaces, askPlaces, roomPlaces] = [new Places(), new Places(), new Places()];

type Counts = { refused: number; unanswered: number };
type Shared = LookAnswer | null;
/** A request that the server refuses while its Workflow changes the Run is made again at once; the library's own pauses are switched off in `client`. */
async function soonAgain<T>(work: () => Promise<T>): Promise<T> {
  for (let [pauseMs, endMs] = [50, Date.now() + searchMs]; ; pauseMs = Math.min(500, pauseMs * 2)) {
    try { return await work(); } catch (error) { if (!isRefused(error) || Date.now() + pauseMs >= endMs) throw error; }
    await sleep(pauseMs);
  }
}

/** So recently a Worker must have asked for the Tasks of a queue to count as there; one that waits asks again within a minute. */
const polledMs = 90_000;
/** `temporal.api.enums.v1`: TIMEOUT_TYPE_SCHEDULE_TO_START. */
const scheduleToStart = 2;
/** What the server shows of an instance that did not answer: whether anybody serves it, and whether its own step fails or it only waits for its turn. */
export async function whySilent(client: Client, instance: string): Promise<Asked> {
  const { namespace } = client.options;
  const { taskQueue, runId, raw: { pendingWorkflowTask: task } } = await client.workflow.getHandle(instance).describe();
  const { pollers } = await client.workflowService.describeTaskQueue({ namespace, taskQueue: { name: taskQueue, kind: 1 }, taskQueueType: 1 });
  if (!(pollers ?? []).some(({ lastAccessTime: at }) => Number(at?.seconds ?? 0) * 1_000 > Date.now() - polledMs)) return Asked.Away;
  if (task == null) return Asked.Waits;
  let read = 0;
  for await (const event of runHistoryBackwards(client, instance, runId, { left: null, leave: () => undefined })) {
    if (event.workflowTaskCompletedEventAttributes != null || (read += 1) > 40) break;
    // One that no Worker took within ten seconds because the one that held the Run is gone says nothing of the step itself.
    const late = event.workflowTaskTimedOutEventAttributes;
    if ((late != null && late.timeoutType !== scheduleToStart) || (event.workflowTaskFailedEventAttributes != null && !wasGivenBack(event.workflowTaskFailedEventAttributes.failure))) return Asked.Silent;
  }
  return Asked.Waits;
}
type LooksAnswer = { readonly children: Children } | { readonly entries: readonly (readonly HeldEntry[])[]; readonly puts: number } | null;
interface Heard<One> extends Readonly<Counts> { readonly answer: One; readonly together: number }
interface Waiting<Item, One> { readonly look: Item; readonly heard: (told: Heard<One>) => void; readonly fail: (error: unknown) => void }

/** What one Worker process asks one Workflow: one question at a time, and who comes joins only a question that is not sent yet. */
export class Turns<Item, All, One> {
  readonly #waiting: Waiting<Item, One>[] = [];
  #isAsking = false;
  /** Whether the question under way was sent at least once. */
  #wasSent = false;
  readonly #question: (looks: readonly Item[], counts: Counts, sent: () => void) => Promise<All>;
  readonly #own: (answer: All, at: number) => One;
  constructor(question: (looks: readonly Item[], counts: Counts, sent: () => void) => Promise<All>, own: (answer: All, at: number) => One) { [this.#question, this.#own] = [question, own]; }
  get isAsking(): boolean { return this.#isAsking; }

  look(look: Item, untilMs: number): Promise<Heard<One>> {
    let own: Waiting<Item, One> | undefined;
    const answer = new Promise<Heard<One>>((heard, fail) => { own = { look, heard, fail }; this.#waiting.push(own); });
    if (!this.#isAsking) void this.#ask();
    return orLater(untilMs, answer).catch((error: unknown) => {
      answer.catch(() => undefined);
      const at = own === undefined ? -1 : this.#waiting.indexOf(own);
      if (at >= 0) this.#waiting.splice(at, 1);
      throw error instanceof Later && error.silent === undefined && !this.#wasSent ? new Later(undefined, true) : error;
    });
  }

  async #ask(): Promise<void> {
    this.#isAsking = true;
    while (this.#waiting.length > 0) {
      // From here on nobody joins it, its repeats included.
      const asking = this.#waiting.splice(0, 50);
      const counts = { refused: 0, unanswered: 0 };
      this.#wasSent = false;
      try {
        const answer = await this.#question(asking.map(({ look }) => look), counts, () => { this.#wasSent = true; });
        for (const [at, { heard }] of asking.entries()) {
          heard({ answer: this.#own(answer, at), together: asking.length, ...at === 0 ? counts : { refused: 0, unanswered: 0 } });
        }
      } catch (error) {
        for (const { fail } of asking) fail(error);
      }
    }
    this.#isAsking = false;
  }
}
/** The looks into one part. */
export class Line extends Turns<Look, LooksAnswer, Shared> {
  constructor(question: (looks: readonly Look[], counts: Counts, sent: () => void) => Promise<LooksAnswer>) {
    super(question, (answer, at) => answer === null || "children" in answer ? answer : { entries: answer.entries[at] ?? [], puts: answer.puts });
  }
}
const linesTo = new Map<string, Line>();

type Ask = readonly [name: string, publication: Wire];
type Asks = Turns<Ask, readonly AskAnswer[] | null, AskAnswer | null>;
/** The questions to one instance, kept only while one is under way. */
const asksTo = new Map<string, Asks>();
/**
 * The instances that answered nothing for `quietMs`, each with the time up to which this process asks it no more unless its room says that it is
 * back: whoever meets one goes to the room, which alone asks (rule 32). It never counts as "no".
 */
const silences = new Map<string, number>();
const silenceKeptMs = 600_000;

/** One question with its own repeats, which hold no place while they wait; `null` for a chain that is not open. */
async function asked<T>(places: Places, client: Client, to: string, until: () => number, counts: Counts, what: (chains: WorkflowClient) => Promise<T>, sent: () => void = () => undefined): Promise<T | null> {
  const untilMs = until();
  let wasSent = false;
  for (let pauseMs = 50; ; pauseMs = Math.min(500, pauseMs * 2)) {
    try {
      return await places.with(to, untilMs, () => { wasSent = true; sent(); return openChains(client).withDeadline(untilMs, () => what(openChains(client))); });
    } catch (error) {
      if (error instanceof Later) throw wasSent ? error : new Later(undefined, true);
      if (isGone(error)) return null;
      if (isRefused(error)) counts.refused += 1; else counts.unanswered += 1;
      const wait = spreadOver(pauseMs);
      if (Date.now() + wait >= untilMs) throw new Later();
      await sleep(wait);
    }
  }
}

class Search {
  effort: Effort = noEffort;
  readonly #client: Client;
  /** Whether it follows the rules for a busy part. */
  readonly #isCured: boolean;
  /** Whether the commands of this process share their questions to an instance. */
  readonly #sharesAsks: boolean;
  readonly #endMs = Date.now() + searchMs;
  #heardMs = Date.now();
  constructor(client: Client, isCured: boolean, sharesAsks: boolean) { [this.#client, this.#isCured, this.#sharesAsks] = [client, isCured, isCured && sharesAsks]; }
  readonly #until = (): number => Math.min(this.#endMs, this.#heardMs + quietMs);
  add(more: Partial<Effort>): void {
    this.effort = Object.fromEntries(Object.entries(this.effort).map(([name, value]) => [name, value + (more[name as keyof Effort] ?? 0)])) as unknown as Effort;
  }

  /** The answer, `null` for a chain that is not open; one that does not come is counted and asked for again (TD-001). */
  async ask<T>(what: () => Promise<T>): Promise<T | null> {
    for (let attempt = 1; ; attempt += 1) {
      try {
        return await what();
      } catch (error) {
        if (isGone(error)) return null;
        this.add({ unanswered: 1 });
        console.log(`INTAKE a Query without an answer, attempt ${String(attempt)}: ${String(error).slice(0, 200)} ${String((error as Error).cause ?? "").slice(0, 200)}`);
        if (attempt >= 20) throw error;
        await sleep(Math.min(5_000, 100 * 2 ** attempt));
      }
    }
  }

  /** One look into a part together with others of this process. */
  async #together(id: string, look: Look): Promise<Shared> {
    const line = linesTo.get(id) ?? new Line((looks, counts, sent) => asked(partPlaces, this.#client, id, () => Date.now() + quietMs, counts, (chains) => chains.getHandle(id).query(looksQuery, looks), sent));
    linesTo.set(id, line);
    const { answer, ...counts } = await line.look(look, this.#until());
    this.#heardMs = Date.now();
    this.add(counts);
    return answer;
  }
  /** One question to an instance together with those of the other commands of this process. */
  async #besides(instance: string, ask: Ask): Promise<AskAnswer | null> {
    const line = asksTo.get(instance) ?? new Turns<Ask, readonly AskAnswer[] | null, AskAnswer | null>(async (asks, counts, sent) => {
      const silence = silences.get(instance);
      // Those that waited behind the question that found it silent.
      if (silence !== undefined && Date.now() < silence) throw new Later(instance);
      const untilMs = Date.now() + quietMs;
      try {
        const answer = await asked(askPlaces, this.#client, instance, () => untilMs, counts, (chains) => chains.getHandle(instance).query(asksQuery, asks), sent);
        silences.delete(instance);
        return answer;
      } catch (error) {
        // What was refused meanwhile the server's own counter tells.
        if (!(error instanceof Later) || error.isUnasked) throw error;
        console.log(`INTAKE ${instance} did not answer a command, ${String(Date.now())}`);
        if (silences.size > 10_000) silences.clear();
        silences.set(instance, Date.now() + silenceKeptMs);
        throw new Later(instance);
      }
    }, (answer, at) => answer === null ? null : answer[at] ?? { kind: "again" });
    const silence = silences.get(instance);
    if (silence !== undefined && (Date.now() < silence || line.isAsking)) {
      this.add({ metSilent: 1 });
      throw new Later(instance);
    }
    asksTo.set(instance, line);
    try {
      // The question itself ends after `quietMs`; a command waits for the one before it and for its own.
      const { answer, together, ...counts } = await line.look(ask, Math.min(this.#endMs, Date.now() + 2 * quietMs + 500));
      this.#heardMs = Date.now();
      this.add({ ...counts, beside: together });
      return answer;
    } finally {
      if (!line.isAsking) asksTo.delete(instance);
    }
  }
  async #asks<T>(to: string, what: (chains: WorkflowClient) => Promise<T>): Promise<T | null> {
    if (!this.#isCured) return this.ask(() => what(openChains(this.#client)));
    const counts = { refused: 0, unanswered: 0 };
    try {
      const answer = await asked(askPlaces, this.#client, to, this.#until, counts, what);
      this.#heardMs = Date.now();
      return answer;
    } finally {
      this.add(counts);
    }
  }

  /** `null` where nobody ever opened the part; one that was closed is opened again by the watch, so until then nobody knows what it held (rule 17). */
  async #part(id: string, look: Look): Promise<Shared> {
    const answer = this.#isCured ? await this.#together(id, look) : await this.ask(() => openChains(this.#client).getHandle(id).query(lookQuery, look));
    if (answer !== null || await this.#client.workflow.getHandle(id).describe().then(() => false, (error: unknown) => { if (error instanceof WorkflowNotFoundError) return true; throw error; })) return answer;
    throw new Later();
  }

  /** `seen` learns of each part that answered how many entries had come to it. */
  async look(id: string, look: Look, seen: Map<string, number>): Promise<readonly HeldEntry[]> {
    let children = signposts.get(id);
    if (children === undefined) {
      this.add({ parts: 1 });
      const answer = await this.#part(id, look);
      if (answer === null) return [];
      if ("entries" in answer) {
        seen.set(id, answer.puts);
        if (look.key !== undefined) await this.#counted(id);
        return answer.entries;
      }
      children = answer.children;
      signposts.set(id, children);
    }
    return (await Promise.all(sidesOf(children, look.key).map((side) => this.look(side, look, seen)))).flat();
  }

  async #counted(id: string): Promise<void> {
    const count = (keyedLooks.get(id) ?? 0) + 1;
    keyedLooks.set(id, count % looksTold);
    if (count === looksTold) await this.#client.workflow.getHandle(id).signal(looksSignal, looksTold).catch(() => undefined);
  }

  /** Rule 21: has each of `stale` removed where it stands, as of the moment at which its instance did not know it any more. Nobody waits for it. */
  async remove(root: string, stale: ReadonlyMap<string, readonly [HeldEntry, Moment]>): Promise<void> {
    const removals = new Map<string, Removal[]>();
    for (const [named, [{ vars: _, ...entry }, { life, revision }]] of stale) {
      const told = `${root} ${named} ${String(life)} ${String(revision)}`;
      if (Date.now() - (removedAt.get(told) ?? -Infinity) < wayMs) continue;
      if (removedAt.size > 10_000) removedAt.clear();
      removedAt.set(told, Date.now());
      let id = root;
      for (let children = signposts.get(id); children !== undefined; children = signposts.get(id)) id = children.ids[bitOf(entry, children.bit)];
      removals.set(id, [...removals.get(id) ?? [], { ...entry, life, revision }]);
    }
    await Promise.all([...removals].map(([id, its]) => this.#client.workflow.getHandle(id).signal(entriesSignal, { from: "", puts: [], removals: its }).catch(() => undefined)));
  }
  /** Rule 18: has an instance say all its entries anew, since a part holds one that is later than what it knows. Nobody waits for it. */
  async renew(instance: string, { life, revision }: Moment): Promise<void> {
    if (Date.now() - (renewedAt.get(instance) ?? -Infinity) < wayMs) return;
    if (renewedAt.size > 10_000) renewedAt.clear();
    renewedAt.set(instance, Date.now());
    console.log(`INTAKE ${instance} does not know an entry of its own, so it was reset`);
    await this.#client.workflow.getHandle(instance).signal(renewSignal, { life, revision }).catch(() => undefined);
  }
  /** Before one looks again (rule 8). */
  async pause(ms: number): Promise<void> {
    if (this.#isCured && Date.now() + ms >= this.#endMs) throw new Later();
    await sleep(ms);
  }

  async question(instance: string, name: string, publication: Wire): Promise<AskAnswer> {
    for (let pauseMs = 20; ; pauseMs = Math.min(1_000, pauseMs * 2)) {
      this.add({ questions: 1 });
      const answer = this.#sharesAsks ? await this.#besides(instance, [name, publication]) : await this.#asks(instance, (chains) => chains.getHandle(instance).query(askQuery, name, publication));
      if (answer === null) return { kind: "ended" };
      if (answer.kind !== "again") return answer;
      this.add({ again: 1 });
      if (this.#isCured && Date.now() + pauseMs >= this.#endMs) throw new Later();
      await sleep(pauseMs);
    }
  }
}

/** So often at most a command looks again only to see that nobody began to wait in one part while it asked the other (rule 8): with many parts some entry comes between any two looks. */
const mostLooksMore = (parts: number): number => parts > 50 ? 1 : 5;

/** Rules 7 to 9 up to the delivery. */
async function found(search: Search, population: string, command: Wire, look: Look): Promise<Found> {
  const publication = populationPort.publication(command);
  const root = partId(population, look.name);
  const asked = new Map<string, AskAnswer>();
  /** Entries whose wait is gone, each with the moment from which on it is. */
  const stale = new Map<string, readonly [HeldEntry, Moment]>();
  /** What an ended instance had told as it was asked: a later entry is of another one under its name. */
  const endedAt = new Map<string, HeldEntry>();
  /** How often the instance itself knew less than an entry of it that was the same each time. */
  const unknown = new Map<string, { readonly revision: number; readonly life: number; readonly times: number }>();
  /** Whether the answer under way knows this entry in its present form, or that its wait is gone. */
  const isKnown = (entry: HeldEntry): boolean => {
    const answer = asked.get(entry.instance);
    if (answer === undefined) return false;
    if (answer.kind === "ended") {
      const last = endedAt.get(entry.instance);
      if (last !== undefined && entry.life > last.life) return false;
      stale.set(entryKey(entry), [entry, { life: entry.life, revision: entry.revision + 1 }]);
    }
    if (answer.kind !== "waits") return true;
    const own = answer.waits.find(([named]) => named === entry.wait);
    if (own !== undefined && entry.life === answer.life && own[1] >= entry.revision) return true;
    // A wait that opened again would have a later entry. Where the instance knows less even when it is asked again, it was reset in Temporal: then
    // its own answer decides, or the one entry would hold up everybody who looks for its name.
    if (isLater(entry, answer)) return (unknown.get(entryKey(entry))?.times ?? 0) >= 2;
    if (own !== undefined && entry.life === answer.life) return false;
    // Of an earlier life, though the instance of today has a wait of the same name: its own entry replaces this one.
    if (own === undefined || entry.life < answer.life) stale.set(entryKey(entry), [entry, own === undefined ? { life: answer.life, revision: answer.revision } : { life: entry.life, revision: entry.revision + 1 }]);
    return true;
  };
  // Rule 8.
  let [before, looksMore] = [new Map<string, number>(), 0];
  for (let pauseMs = 0; ; pauseMs = Math.min(1_000, Math.max(20, 2 * pauseMs))) {
    if (pauseMs > 0 && looksMore === 0) await search.pause(pauseMs);
    search.add({ looks: 1, rounds: 1 });
    const seen = new Map<string, number>();
    const entries = await search.look(root, look, seen);
    // Two halves answer at two moments: one may hold nobody any more, and the other nobody yet.
    const isOneMoment = seen.size < 2 || (seen.size === before.size && [...seen].every(([id, puts]) => before.get(id) === puts));
    before = seen;
    const isFirst = asked.size === 0;
    /** Whether nothing is left to look for, as far as the instances said all. "Nobody" is said only of one moment. */
    const isDone = (): boolean => isOneMoment || looksMore >= mostLooksMore(seen.size) || [...asked.values()].some((answer) => answer.kind === "waits" && answer.accepts.length > 0);
    const ask = [...new Set(entries.filter((entry) => !isKnown(entry)).map(({ instance }) => instance))];
    if (ask.length === 0) {
      if (isDone()) break;
      looksMore += 1;
      continue;
    }
    const answers = await each(ask, 16, async (instance) => [instance, await search.question(instance, look.name, publication)] as const);
    for (const [instance, answer] of answers) {
      asked.set(instance, answer);
      if (answer.kind === "waits") {
        for (const entry of entries) {
          if (entry.instance !== instance || !isLater(entry, answer)) continue;
          const before = unknown.get(entryKey(entry));
          const times = before !== undefined && before.life === entry.life && before.revision === entry.revision ? before.times + 1 : 1;
          unknown.set(entryKey(entry), { life: entry.life, revision: entry.revision, times });
          if (times === 2) await search.renew(instance, entry);
        }
      }
      if (answer.kind === "ended") endedAt.set(instance, entries.filter((entry) => entry.instance === instance).reduce((last, entry) => isLater(entry, last) ? entry : last));
    }
    const refused = answers.flatMap(([, answer]) => answer.kind === "refused" ? [answer.code] : [])[0];
    if (refused !== undefined) return { kind: "refused", code: refused, effort: search.effort };
    // A wait that accepts and that the look did not show came after it, or its entry changed since: then look again.
    const shown = new Map(entries.map((entry) => [entryKey(entry), entry.revision]));
    const stands = ask.every((instance) => {
      const answer = asked.get(instance);
      if (answer?.kind !== "waits") return false;
      const own = new Map(answer.waits);
      const same = (wait: string): boolean => own.has(wait) && shown.get(entryKey({ instance, wait, name: look.name })) === own.get(wait);
      return entries.every((entry) => entry.instance !== instance || same(entry.wait)) && answer.accepts.every(([wait]) => same(wait));
    });
    if (isFirst && stands) { if (isDone()) break; looksMore += 1; }
  }
  if (stale.size > 0) await search.remove(root, stale);
  const accepting = [...asked].flatMap(([instance, answer]) => answer.kind === "waits" ? answer.accepts.map((accept) => [instance, accept] as const) : []);
  const [only, second] = accepting;
  if (only === undefined) return { kind: "none", effort: search.effort };
  if (second !== undefined) return { kind: "several", effort: search.effort };
  const [instance, [, target, channel]] = only;
  return { kind: "one", instance, delivery: populationPort.messageDelivery(command, target, channel), effort: search.effort };
}

/** `quick` asks without the library's own repeats, which wait 1, 2, 4, 8 and 10 s (`retry.rs`, SDK 1.27.0); absent over the stand-in. */
export function createIntakeActivities(quick?: Client, sharesAsks = process.env["INTAKE_ASKS"] === "1", ofParts: PartLimits = limits, why = whySilent): IntakeActivities {
  const client = (): Client => quick ?? Context.current().client;
  return {
    openPart: async (id, bit, message) => {
      try {
        await soonAgain(() => client().workflow.signalWithStart("runIntakePart", {
          workflowId: id, taskQueue: Context.current().info.taskQueue, signal: entriesSignal, signalArgs: [message],
          args: [{ limits: ofParts, bit, entries: [], children: null, nextId: 0, cleared: 0 }] satisfies Parameters<typeof runIntakePart>,
          workflowIdReusePolicy: "REJECT_DUPLICATE", workflowIdConflictPolicy: "USE_EXISTING",
        }));
        return true;
      } catch (error) {
        if (error instanceof WorkflowExecutionAlreadyStartedError) return false;
        throw error;
      }
    },
    askForTurn: async (population, key, command) => {
      await soonAgain(() => client().workflow.signalWithStart("runIntakeKey", {
        workflowId: keyWorkflowId(population, key), taskQueue: Context.current().info.taskQueue, signal: wantSignal, signalArgs: [command],
        args: [{ waiting: [] }] satisfies Parameters<typeof runIntakeKey>, workflowIdReusePolicy: "ALLOW_DUPLICATE", workflowIdConflictPolicy: "USE_EXISTING",
      }));
    },
    enterRoom: async (population, instance, message) => {
      await soonAgain(() => client().workflow.signalWithStart("runIntakeRoom", {
        workflowId: roomWorkflowId(population, instance), taskQueue: Context.current().info.taskQueue, signal: enterSignal, signalArgs: [message],
        args: [{ instance, patience: ofRooms, waiting: [], silentMs: 0, waitsMs: 0, askedMs: null, pauseMs: 1_000 }] satisfies Parameters<typeof runIntakeRoom>, workflowIdReusePolicy: "ALLOW_DUPLICATE", workflowIdConflictPolicy: "USE_EXISTING",
      }));
    },
    askSilent: async (instance) => {
      const untilMs = Date.now() + quietMs;
      try {
        await asked(roomPlaces, client(), instance, () => untilMs, { refused: 0, unanswered: 0 }, (chains) => chains.getHandle(instance).query(asksQuery, []));
      } catch (error) {
        // Without an answer in its time. Whatever else says that the instance runs no step is silence as well.
        if (!(error instanceof Later)) return error instanceof QueryNotRegisteredError ? Asked.Back : Asked.Silent;
        if (error.isUnasked) return Asked.Unasked;
        console.log(`INTAKE ${instance} did not answer its room, ${String(Date.now())}`);
        return await why(client(), instance);
      }
      // This question evaluates nothing, so it ends no silence for the others: `back` does.
      return Asked.Back;
    },
    findReceivers: async ({ population, command, look, search: queue, back }) => {
      if (back !== undefined) silences.delete(back);
      const search = new Search(client(), queue !== undefined, sharesAsks);
      try {
        return await found(search, population, command, look);
      } catch (error) {
        if (!(error instanceof Later)) throw error;
        search.add({ givenUp: 1 });
        return { kind: "later", effort: search.effort, ...error.silent === undefined ? {} : { silent: error.silent }, ...error.isUnasked ? { unasked: true } : {} };
      }
    },
    endedOf: async (workflowIds) => (await each(workflowIds, 16, async (workflowId) => {
      try {
        return closedForGood[(await client().workflow.getHandle(workflowId).describe()).status.code] === true ? [workflowId] : [];
      } catch (error) {
        if (error instanceof WorkflowNotFoundError) return [workflowId];
        throw error;
      }
    })).flat(),
  };
}

export function createIntakeLocalActivities(): IntakeLocalActivities {
  /** Asks in the background, so that no Workflow Task waits for a part. */
  const learn = async (client: Client, id: string): Promise<void> => {
    const children = await openChains(client).getHandle(id).query(wayQuery);
    if (children !== null) signposts.set(id, children);
  };
  return {
    wayTo: async (population, entries) => {
      const { client } = Context.current();
      return entries.map((entry) => {
        let id = partId(population, entry.name);
        for (let children = signposts.get(id); children !== undefined; children = signposts.get(id)) id = children.ids[bitOf(entry, children.bit)];
        return id;
      }).map((id) => {
        if (Date.now() - (askedAt.get(id) ?? 0) > wayMs) {
          askedAt.set(id, Date.now());
          learn(client, id).catch(() => undefined);
        }
        return id;
      });
    },
  };
}
