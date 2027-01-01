/** PROBE, never merged: the Activities of the scalable intake (version 5), and what a Worker process remembers of the way to the parts. */
import { Context } from "@temporalio/activity";
import { QueryRejectedError, WorkflowClient, WorkflowNotFoundError, type Client } from "@temporalio/client";

import {
  askQuery, bitOf, entriesSignal, entryKey, keyWorkflowId, lookQuery, looksQuery, looksSignal, noEffort, partId, sidesOf, wantSignal, wayQuery,
  type AskAnswer, type Children, type Effort, type Found, type HeldEntry, type IntakeActivities, type IntakeLocalActivities, type Look, type PartLimits,
} from "./intake.js";
import type { runIntakeKey, runIntakePart } from "./intake-workflows.js";
import type { Wire } from "./port.js";
import { populationPort } from "./population-port.js";

const setting = (name: string, otherwise: number): number => Number(process.env[name] ?? otherwise);
/** Rule 19, lowered by a trial that has to see a division. */
const limits: PartLimits = { most: setting("INTAKE_MOST", 700), rest: setting("INTAKE_REST", 500), perSecond: setting("INTAKE_PER_SECOND", 10), brakeMs: setting("INTAKE_BRAKE_MS", 0) };

/** The signposts that this process met; one never becomes a part that holds entries again. */
const signposts = new Map<string, Children>();
/** When this process last asked a part whether it became a signpost. */
const askedAt = new Map<string, number>();
const wayMs = 60_000;
/** A part hears of the looks with a key from each Worker, this many at a time, since a Query leaves no trace in it (rule 19). */
const looksTold = 50;
const keyedLooks = new Map<string, number>();

const sleep = (ms: number): Promise<void> => new Promise((resolve) => { setTimeout(resolve, ms); });
const openOnly = new WeakMap<Client, WorkflowClient>();
function openChains(client: Client): WorkflowClient {
  const made = openOnly.get(client) ?? new WorkflowClient({ ...client.workflow.options, connection: client.workflow.connection, queryRejectCondition: "NOT_OPEN" });
  openOnly.set(client, made);
  return made;
}
const isGone = (error: unknown): boolean => error instanceof WorkflowNotFoundError || error instanceof QueryRejectedError;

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
class Later extends Error {}
const spreadOver = (ms: number): number => ms * (1 + Math.random());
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

/** The places of one Worker process for questions under way: 16, of which one part or one instance has at most four. */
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
const places = new Places();

type Counts = { refused: number; unanswered: number };
type Shared = { readonly children: Children } | { readonly entries: readonly HeldEntry[] } | null;
type LooksAnswer = { readonly children: Children } | { readonly entries: readonly (readonly HeldEntry[])[] } | null;
interface Waiting { readonly look: Look; readonly heard: (told: { readonly answer: Shared; readonly refused: number; readonly unanswered: number; readonly together: number }) => void; readonly fail: (error: unknown) => void }

/** The looks of one Worker process into one part: one question at a time, and a look joins only a question that is not sent yet. */
export class Line {
  readonly #waiting: Waiting[] = [];
  #isAsking = false;
  readonly #question: (looks: readonly Look[], counts: Counts) => Promise<LooksAnswer>;
  constructor(question: (looks: readonly Look[], counts: Counts) => Promise<LooksAnswer>) { this.#question = question; }

  look(look: Look, untilMs: number): Promise<Parameters<Waiting["heard"]>[0]> {
    let own: Waiting | undefined;
    const answer = new Promise<Parameters<Waiting["heard"]>[0]>((heard, fail) => { own = { look, heard, fail }; this.#waiting.push(own); });
    if (!this.#isAsking) void this.#ask();
    return orLater(untilMs, answer).catch((error: unknown) => {
      answer.catch(() => undefined);
      const at = own === undefined ? -1 : this.#waiting.indexOf(own);
      if (at >= 0) this.#waiting.splice(at, 1);
      throw error;
    });
  }

  async #ask(): Promise<void> {
    this.#isAsking = true;
    while (this.#waiting.length > 0) {
      // From here on nobody joins it, its repeats included.
      const asking = this.#waiting.splice(0, 50);
      const counts = { refused: 0, unanswered: 0 };
      try {
        const answer = await this.#question(asking.map(({ look }) => look), counts);
        for (const [at, { heard }] of asking.entries()) {
          heard({ answer: answer === null || "children" in answer ? answer : { entries: answer.entries[at] ?? [] }, together: asking.length, ...at === 0 ? counts : { refused: 0, unanswered: 0 } });
        }
      } catch (error) {
        for (const { fail } of asking) fail(error);
      }
    }
    this.#isAsking = false;
  }
}
const linesTo = new Map<string, Line>();

/** One question with its own repeats, which hold no place while they wait; `null` for a chain that is not open. */
async function asked<T>(client: Client, to: string, until: () => number, counts: Counts, what: (chains: WorkflowClient) => Promise<T>): Promise<T | null> {
  const untilMs = until();
  for (let pauseMs = 50; ; pauseMs = Math.min(500, pauseMs * 2)) {
    try {
      return await places.with(to, untilMs, () => openChains(client).withDeadline(untilMs, () => what(openChains(client))));
    } catch (error) {
      if (error instanceof Later) throw error;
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
  readonly #endMs = Date.now() + searchMs;
  #heardMs = Date.now();
  constructor(client: Client, isCured: boolean) { [this.#client, this.#isCured] = [client, isCured]; }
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
    const line = linesTo.get(id) ?? new Line((looks, counts) => asked(this.#client, id, () => Date.now() + quietMs, counts, (chains) => chains.getHandle(id).query(looksQuery, looks)));
    linesTo.set(id, line);
    const { answer, ...counts } = await line.look(look, this.#until());
    this.#heardMs = Date.now();
    this.add(counts);
    return answer;
  }
  async #asks<T>(to: string, what: (chains: WorkflowClient) => Promise<T>): Promise<T | null> {
    if (!this.#isCured) return this.ask(() => what(openChains(this.#client)));
    const counts = { refused: 0, unanswered: 0 };
    try {
      const answer = await asked(this.#client, to, this.#until, counts, what);
      this.#heardMs = Date.now();
      return answer;
    } finally {
      this.add(counts);
    }
  }

  async look(id: string, look: Look): Promise<readonly HeldEntry[]> {
    let children = signposts.get(id);
    if (children === undefined) {
      this.add({ parts: 1 });
      const answer = this.#isCured ? await this.#together(id, look) : await this.ask(() => openChains(this.#client).getHandle(id).query(lookQuery, look));
      if (answer === null) return [];
      if ("entries" in answer) {
        if (look.key !== undefined) await this.#counted(id);
        return answer.entries;
      }
      children = answer.children;
      signposts.set(id, children);
    }
    return (await Promise.all(sidesOf(children, look.key).map((side) => this.look(side, look)))).flat();
  }

  async #counted(id: string): Promise<void> {
    const count = (keyedLooks.get(id) ?? 0) + 1;
    keyedLooks.set(id, count % looksTold);
    if (count === looksTold) await this.#client.workflow.getHandle(id).signal(looksSignal, looksTold).catch(() => undefined);
  }

  async question(instance: string, name: string, publication: Wire): Promise<AskAnswer> {
    for (let pauseMs = 20; ; pauseMs = Math.min(1_000, pauseMs * 2)) {
      this.add({ questions: 1 });
      const answer = await this.#asks(instance, (chains) => chains.getHandle(instance).query(askQuery, name, publication));
      if (answer === null) return { kind: "ended" };
      if (answer.kind !== "again") return answer;
      this.add({ again: 1 });
      if (this.#isCured && Date.now() + pauseMs >= this.#endMs) throw new Later();
      await sleep(pauseMs);
    }
  }
}

/** Rules 7 to 9 up to the delivery. */
async function found(search: Search, population: string, command: Wire, look: Look): Promise<Found> {
  const publication = populationPort.publication(command);
  const root = partId(population, look.name);
  const asked = new Map<string, AskAnswer>();
  /** Whether the answer under way knows this entry in its present form. */
  const isKnown = ({ instance, wait, revision }: HeldEntry): boolean => {
    const answer = asked.get(instance);
    if (answer === undefined) return false;
    if (answer.kind !== "waits") return true;
    const own = answer.waits.find(([named]) => named === wait);
    return own !== undefined && own[1] >= revision;
  };
  // Rule 8.
  for (;;) {
    search.add({ looks: 1, rounds: 1 });
    const entries = await search.look(root, look);
    const isFirst = asked.size === 0;
    const ask = [...new Set(entries.filter((entry) => !isKnown(entry)).map(({ instance }) => instance))];
    if (ask.length === 0) break;
    const answers = await each(ask, 16, async (instance) => [instance, await search.question(instance, look.name, publication)] as const);
    for (const [instance, answer] of answers) asked.set(instance, answer);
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
    if (isFirst && stands) break;
  }
  const accepting = [...asked].flatMap(([instance, answer]) => answer.kind === "waits" ? answer.accepts.map((accept) => [instance, accept] as const) : []);
  const [only, second] = accepting;
  if (only === undefined) return { kind: "none", effort: search.effort };
  if (second !== undefined) return { kind: "several", effort: search.effort };
  const [instance, [, target, channel]] = only;
  return { kind: "one", instance, delivery: populationPort.messageDelivery(command, target, channel), effort: search.effort };
}

/** `quick` asks without the library's own repeats, which wait 1, 2, 4, 8 and 10 s (`retry.rs`, SDK 1.27.0); absent over the stand-in. */
export function createIntakeActivities(quick?: Client): IntakeActivities {
  const client = (): Client => Context.current().client;
  return {
    openPart: async (id, bit, message) => {
      await client().workflow.signalWithStart("runIntakePart", {
        workflowId: id, taskQueue: Context.current().info.taskQueue, signal: entriesSignal, signalArgs: [message],
        args: [{ limits, bit, entries: [], children: null, nextId: 0, cleared: 0 }] satisfies Parameters<typeof runIntakePart>,
        workflowIdReusePolicy: "REJECT_DUPLICATE", workflowIdConflictPolicy: "USE_EXISTING",
      });
    },
    askForTurn: async (population, key, command) => {
      await client().workflow.signalWithStart("runIntakeKey", {
        workflowId: keyWorkflowId(population, key), taskQueue: Context.current().info.taskQueue, signal: wantSignal, signalArgs: [command],
        args: [{ waiting: [] }] satisfies Parameters<typeof runIntakeKey>, workflowIdReusePolicy: "ALLOW_DUPLICATE", workflowIdConflictPolicy: "USE_EXISTING",
      });
    },
    findReceivers: async ({ population, command, look, search: queue }) => {
      const search = new Search(queue === undefined ? client() : quick ?? client(), queue !== undefined);
      try {
        return await found(search, population, command, look);
      } catch (error) {
        if (!(error instanceof Later)) throw error;
        search.add({ givenUp: 1 });
        return { kind: "later", effort: search.effort };
      }
    },
    endedOf: async (workflowIds) => (await each(workflowIds, 16, async (workflowId) => {
      try {
        return (await client().workflow.getHandle(workflowId).describe()).status.name === "RUNNING" ? [] : [workflowId];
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
