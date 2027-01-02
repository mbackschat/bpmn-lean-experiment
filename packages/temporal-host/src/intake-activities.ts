/** PROBE, never merged: the Activities of the scalable intake (version 5), and what a Worker process remembers of the way to the parts. */
import { Context } from "@temporalio/activity";
import { QueryNotRegisteredError, QueryRejectedError, WorkflowClient, WorkflowExecutionAlreadyStartedError, WorkflowNotFoundError, defaultPayloadConverter, type Client } from "@temporalio/client";

import { closedForGood } from "./closed-chain.js";
import {
  Asked, AsksBy, askQuery, asksQuery, bitOf, enterSignal, entriesSignal, entryKey, isLater, lookQuery, looksQuery, looksSignal, noEffort, partId, patience, renewSignal, roomWorkflowId, sidesOf, wayQuery,
  type AskAnswer, type Children, type CommandArgs, type Effort, type Found, type Target, type HeldEntry, type IntakeActivities, type IntakeLocalActivities, type RoomLocalActivities, type Look, type LookAnswer, type Moment, type PartLimits, type Removal,
} from "./intake.js";
import { roomQueue } from "./handler-queue.js";
import { askForTurn } from "./intake-client.js";
import type { runIntakePart, runIntakeRoom } from "./intake-workflows.js";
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
  /** Who had to give its place up, and next time is asked where nobody has to. */
  readonly slow: string | undefined;
  constructor(silent?: string, isUnasked = false, slow?: string) { super("later"); [this.silent, this.isUnasked, this.slow] = [silent, isUnasked, slow]; }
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

/** A question had to leave its place to the next one before its time was over. */
class GaveWay extends Error {
  constructor() { super("gave way"); }
}
/** One Worker asks so many questions of one kind at once, of which one part or one instance has at most four. The looks and the questions of the commands have as many again for those who gave way, and the rooms have one such set: 120 in all. Ten Workers whose places are all taken reach the 1,200 that a server of Temporal 1.31.2 takes of one Namespace at once (`frontend.namespaceCount`); it refuses each one above, also those to healthy ones. */
export const questionPlaces = 24;
/** A question keeps its place for so long at least, though others wait. */
const leastAskedMs = { usual: 500, slow: 2_000 } as const;
interface Under { readonly to: string; readonly sinceMs: number; readonly leave: () => void }
/**
 * The places of one Worker process for the questions of one kind. Nobody knows beforehand who will hang. So where all places are taken and others wait,
 * the question that was asked longest gives way, once it had half a second, or twice as long as the last answer took, up to two seconds.
 */
export class Places {
  readonly #under = new Set<Under>();
  readonly #waiting: { readonly to: string; readonly go: () => void }[] = [];
  readonly #places: number;
  readonly #most: number;
  readonly #givesWay: boolean;
  #answerMs = 0;
  #looksAgain: NodeJS.Timeout | undefined;
  constructor(places = questionPlaces, most = 4, givesWay = true) { [this.#places, this.#most, this.#givesWay] = [places, most, givesWay]; }

  async with<T>(to: string, untilMs: number, work: (left: AbortSignal) => Promise<T>): Promise<T> {
    const gone = new AbortController();
    let leave = (): void => undefined;
    const left = new Promise<never>((_, reject) => { leave = () => { reject(new GaveWay()); gone.abort(); }; });
    left.catch(() => undefined);
    let under: Under | undefined;
    const waits = { to, go: (): void => undefined };
    const place = new Promise<void>((resolve) => { waits.go = () => { under = { to, sinceMs: Date.now(), leave }; this.#under.add(under); resolve(); }; });
    this.#waiting.push(waits);
    this.#give();
    try {
      await orLater(untilMs, place);
    } catch (error) {
      const at = this.#waiting.indexOf(waits);
      // Not in the line any more: the place was given in the moment in which the time ran out.
      if (at >= 0) this.#waiting.splice(at, 1); else this.#back(under);
      throw error;
    }
    try {
      const answer = await Promise.race([work(gone.signal), left]);
      this.#answerMs = Date.now() - (under?.sinceMs ?? Date.now());
      return answer;
    } finally { this.#back(under); }
  }
  #back(under: Under | undefined): void {
    if (under !== undefined && this.#under.delete(under)) this.#give();
  }
  #give(): void {
    clearTimeout(this.#looksAgain);
    for (let at = 0; at < this.#waiting.length;) {
      const { to, go } = this.#waiting[at]!;
      if ([...this.#under].filter((each) => each.to === to).length >= this.#most) { at += 1; continue; }
      if (this.#under.size >= this.#places) {
        if (!this.#givesWay) return;
        const longest = [...this.#under].reduce((one, other) => other.sinceMs < one.sinceMs ? other : one);
        const leftMs = longest.sinceMs + Math.min(leastAskedMs.slow, Math.max(leastAskedMs.usual, 2 * this.#answerMs)) - Date.now();
        if (leftMs > 0) { void new Promise<void>((over) => { this.#looksAgain = setTimeout(over, leftMs); }).then(() => { this.#give(); }); return; }
        this.#under.delete(longest);
        longest.leave();
      }
      this.#waiting.splice(at, 1);
      go();
    }
  }
}
/**
 * The looks into the parts and the questions of the commands to the instances have places of their own, and so have those of the rooms: a room
 * knows that its instance is silent, so its question never takes a place from one that may be answered.
 */
/** Whoever had to give its place up is asked from `patient`, where nobody has to: so each target gets its whole time at last. */
interface Kind { readonly quick: Places; readonly patient: Places }
const twoOf = (): Kind => ({ quick: new Places(), patient: new Places(questionPlaces, 4, false) });
const [partPlaces, askPlaces, roomPlaces] = [twoOf(), twoOf(), (({ room }) => ({ quick: room, patient: room }))({ room: new Places(questionPlaces, 4, false) })];
/** Where nobody waits for a place, and where whoever waits longer than `soonMs` leaves a word instead. */
const [free, several] = [new Places(Infinity, Infinity, false), new Places(questionPlaces, 4, false)];
const soonMs = 250;
/** So long the server keeps a question that no Worker took; who listens as long loses no answer, so no Worker works for nobody. */
const keptMs = 10_000;
/** A Task that nobody did for so long: nobody leaves one word more at its instance. */
const troubledMs = 5_000;
/** Who gave way lately, and until when it is asked from the patient places. A command carries its own along, since its next search may run in another process. */
const slowOnes = new Map<string, number>();
const slowMs = 60_000;
const isSlow = (to: string): boolean => (slowOnes.get(to) ?? 0) > Date.now();
const gaveWay = (to: string): void => { if (slowOnes.size > 10_000) slowOnes.clear(); slowOnes.set(to, Date.now() + slowMs); };
/** So long a question waits for its place. Whoever gives up and comes again stands at the end of the line. */
const placeMs = 10_000;

/** So many waiting commands the rooms of one process tell each second at least, and all of them in about so long: each has last steps of its own then, for which the healthy ones would wait. */
const tellsASecond = 8;
const tellsWithinMs = 105_000;
/** When the rooms of one process may tell their commands. */
export class Pace {
  readonly #rooms = new Map<string, { left: number; readonly sinceMs: number; seenMs: number }>();
  #freeMs = 0;
  /** In how many ms `room` may tell the next `count` of the `left` that it has to tell; with a `count` of 0 it only says how much it has. */
  take(room: string, left: number, count: number, nowMs: number): number {
    for (const [name, { seenMs }] of this.#rooms) if (nowMs - seenMs > 2 * tellsWithinMs) this.#rooms.delete(name);
    const mine = this.#rooms.get(room) ?? { left, sinceMs: nowMs, seenMs: nowMs };
    [mine.left, mine.seenMs] = [left, nowMs];
    this.#rooms.set(room, mine);
    const waitMs = Math.max(0, this.#freeMs - nowMs);
    // What is left to tell shares the time that is not given away yet.
    const aSecond = [...this.#rooms.values()].reduce((sum, each) => sum + each.left / Math.max(5, (each.sinceMs + tellsWithinMs - nowMs - waitMs) / 1_000), 0);
    this.#freeMs = nowMs + waitMs + count / Math.max(tellsASecond, aSecond) * 1_000;
    if (left <= count) this.#rooms.delete(room);
    return waitMs;
  }
}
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
/** Whether a Workflow Task of `instance` waits to be done, and for how long at its present attempt: the server knows it without a Worker. A chain that it does not find owes none. */
async function owed(client: Client, instance: string): Promise<{ readonly forMs: number; readonly attempt: number } | null> {
  const { raw: { pendingWorkflowTask: task } } = await client.workflow.getHandle(instance).describe().catch((error: unknown) => { if (error instanceof WorkflowNotFoundError) return { raw: { pendingWorkflowTask: null } }; throw error; });
  return task == null ? null : { forMs: Date.now() - Number(task.scheduledTime?.seconds ?? 0) * 1_000 - Math.floor((task.scheduledTime?.nanos ?? 0) / 1e6), attempt: task.attempt ?? 1 };
}
/** `temporal.api.enums.v1`: PENDING_WORKFLOW_TASK_STATE_STARTED. */
const startedState = 2;
async function isUnderWay(client: Client, instance: string, beganByMs: number): Promise<boolean> {
  const { raw: { pendingWorkflowTask: task } } = await client.workflow.getHandle(instance).describe();
  return task?.state === startedState && Number(task.startedTime?.seconds ?? 0) * 1_000 <= beganByMs;
}
async function targetOf(client: Client, instance: string): Promise<Target> {
  const task = await owed(client, instance);
  return { instance, isTroubled: task !== null && (task.attempt > 1 || task.forMs >= troubledMs) };
}
/** Whether a Workflow Task of `instance` was completed behind the word `id` in its history, which is read from its end: if not, nobody has read the word. */
async function hasRead(client: Client, instance: string, id: string): Promise<boolean> {
  for await (const event of runHistoryBackwards(client, instance, "", { left: null, leave: () => undefined })) {
    if (event.workflowTaskCompletedEventAttributes != null) return true;
    const [word] = event.workflowExecutionSignaledEventAttributes?.input?.payloads ?? [];
    if (word != null && (defaultPayloadConverter.fromPayload(word) as { readonly id?: unknown } | null)?.id === id) return false;
  }
  return true;
}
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

  /** As `look`, but one that is not sent within `soonMs` leaves the line; one that is sent hears whatever comes of it. */
  async lookSoon(look: Item, soonMs: number): Promise<Heard<One>> {
    let own: Waiting<Item, One> | undefined;
    const answer = new Promise<Heard<One>>((heard, fail) => { own = { look, heard, fail }; this.#waiting.push(own); });
    answer.catch(() => undefined);
    if (!this.#isAsking) void this.#ask();
    try { return await orLater(Date.now() + soonMs, answer); } catch (error) {
      const at = own === undefined ? -1 : this.#waiting.indexOf(own);
      if (at < 0) return await answer;
      this.#waiting.splice(at, 1);
      throw error;
    }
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
/** The trial's own: so long every part takes to answer, as the places for the questions see it. */
const slowPartMs = Number(process.env["INTAKE_SLOW_PART_MS"] ?? 0);
const slowPart = async (left: AbortSignal): Promise<void> => { if (slowPartMs > 0) await Promise.race([sleep(slowPartMs), new Promise((resolve) => { left.addEventListener("abort", resolve); })]); };
const linesTo = new Map<string, Line>();
/** The lines of those that leave a look that nobody answers, and their places, where nobody gives way. */
const plainLinesTo = new Map<string, Line>();
const plainPartPlaces = new Places(questionPlaces, 4, false);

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
/** A room's question to an instance that was silent several times, so that many rooms take turns sooner; none of them ends a wait. */
const shortMs = 1_000;

/** One question with its own repeats, which hold no place while they wait; `null` for a chain that is not open. */
async function asked<T>(places: Kind, client: Client, to: string, counts: Counts, what: (chains: WorkflowClient, left: AbortSignal) => Promise<T>, sent: () => void = () => undefined, wholeMs = quietMs): Promise<T | null> {
  const placeUntilMs = Date.now() + placeMs;
  /** Its time begins as it is sent and not as it comes into the line. */
  let untilMs: number | null = null;
  for (let pauseMs = 50; ; pauseMs = Math.min(500, pauseMs * 2)) {
    try {
      let fromMs = 0;
      const answer = await (isSlow(to) ? places.patient : places.quick).with(to, untilMs ?? placeUntilMs, (left) => {
        fromMs = Date.now();
        const endMs = untilMs ??= fromMs + wholeMs;
        sent();
        const chains = openChains(client);
        return chains.withAbortSignal(left, () => chains.withDeadline(endMs, () => what(chains, left)));
      });
      if (Date.now() - fromMs < leastAskedMs.usual) slowOnes.delete(to);
      return answer;
    } catch (error) {
      if (error instanceof Later) throw untilMs === null ? new Later(undefined, true) : error;
      if (error instanceof GaveWay) { gaveWay(to); throw error; }
      if (isGone(error)) return null;
      if (isRefused(error)) counts.refused += 1; else counts.unanswered += 1;
      const wait = spreadOver(pauseMs);
      if (Date.now() + wait >= (untilMs ?? placeUntilMs)) throw new Later();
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
  readonly #places: Kind;
  constructor(client: Client, isCured: boolean, sharesAsks: boolean, asks: AsksBy = AsksBy.Places) {
    [this.#client, this.#isCured, this.#sharesAsks, this.#places] = [client, isCured, isCured && sharesAsks, asks === AsksBy.Places ? askPlaces : { quick: free, patient: free }];
  }
  /** The parts that did not answer a look, and what others answered meanwhile; `null` where looks are made as in version 8. */
  readonly left = new Set<string>();
  readonly answered = new Map<string, LookAnswer | null>();
  leaves: Map<string, LookAnswer | null> | null = null;
  async #plainLook(id: string, look: Look): Promise<Shared> {
    const given = this.leaves!;
    const held = given.get(id);
    if (held !== undefined) { given.delete(id); return held; }
    const line = plainLinesTo.get(id) ?? new Line(async (looks, counts) => {
      const chains = openChains(this.#client);
      try { return await plainPartPlaces.with(id, Date.now() + soonMs, (away) => chains.withAbortSignal(away, () => chains.withDeadline(Date.now() + keptMs, () => chains.getHandle(id).query(looksQuery, looks)))); }
      catch (error) { if (isGone(error)) return null; counts.unanswered += 1; throw error; }
    });
    plainLinesTo.set(id, line);
    try { const { answer, ...counts } = await line.lookSoon(look, soonMs); this.add(counts); this.answered.set(id, answer); return answer; }
    catch { this.add({ unanswered: 1 }); this.left.add(id); return { entries: [], puts: 0 }; }
  }
  target(instance: string): Promise<Target> { return targetOf(this.#client, instance); }
  /** One question, never repeated; `null` where no answer came, whatever the reason, so that a word has to ask. */
  async once(instance: string, name: string, publication: Wire, asks: AsksBy): Promise<AskAnswer | null> {
    this.add({ questions: 1 });
    const [places, wholeMs] = [asks === AsksBy.Question || asks === AsksBy.ListenFree ? free : several, asks === AsksBy.Question ? quietMs : keptMs];
    try {
      const chains = openChains(this.#client);
      const answers = await places.with(instance, Date.now() + soonMs, (left) => chains.withAbortSignal(left, () => chains.withDeadline(Date.now() + wholeMs, () => chains.getHandle(instance).query(asksQuery, [[name, publication]]))));
      const [answer] = answers;
      return answer === undefined || answer.kind === "again" ? null : answer;
    } catch (error) {
      if (isGone(error)) return { kind: "ended" };
      this.add({ unanswered: 1 });
      return null;
    }
  }
  /** The question before its own and then its own, each with its wait for a place. */
  readonly #until = (): number => Math.min(this.#endMs, Date.now() + 2 * (placeMs + quietMs) + 500);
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
    const line = linesTo.get(id) ?? new Line((looks, counts, sent) => asked(partPlaces, this.#client, id, counts, async (chains, left) => { await slowPart(left); return await chains.getHandle(id).query(looksQuery, looks); }, sent)
      // Half a second says nothing of a part: it may have changed its Run.
      .catch((error: unknown) => { throw error instanceof GaveWay ? new Later(undefined, true, id) : error; }));
    linesTo.set(id, line);
    const { answer, ...counts } = await line.look(look, this.#until());
    this.add(counts);
    return answer;
  }
  /** One question to an instance together with those of the other commands of this process. */
  async #besides(instance: string, ask: Ask): Promise<AskAnswer | null> {
    const line = asksTo.get(instance) ?? new Turns<Ask, readonly AskAnswer[] | null, AskAnswer | null>(async (asks, counts, sent) => {
      const silence = silences.get(instance);
      // Those that waited behind the question that found it silent.
      if (silence !== undefined && Date.now() < silence) throw new Later(instance);
      try {
        const answer = await asked(this.#places, this.#client, instance, counts, (chains) => chains.getHandle(instance).query(asksQuery, asks), sent);
        silences.delete(instance);
        return answer;
      } catch (error) {
        // What was refused meanwhile the server's own counter tells.
        // One that gave way goes to the room too, which asks at once and for the whole time, and tells if the instance is well.
        if (!(error instanceof GaveWay) && (!(error instanceof Later) || error.isUnasked)) throw error;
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
      const { answer, together, ...counts } = await line.look(ask, this.#until());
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
      return await asked(askPlaces, this.#client, to, counts, what).catch((error: unknown) => { throw error instanceof GaveWay ? new Later(undefined, true, to) : error; });
    } finally {
      this.add(counts);
    }
  }

  /** `null` where nobody ever opened the part; one that was closed is opened again by the watch, so until then nobody knows what it held (rule 17). */
  async #part(id: string, look: Look): Promise<Shared> {
    const answer = this.leaves !== null ? await this.#plainLook(id, look) : this.#isCured ? await this.#together(id, look) : await this.ask(() => openChains(this.#client).getHandle(id).query(lookQuery, look));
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
async function found(search: Search, population: string, command: Wire, look: Look, asks: AsksBy, heard: NonNullable<CommandArgs["heard"]>, looked?: CommandArgs["looked"]): Promise<Found> {
  const publication = populationPort.publication(command);
  const root = partId(population, look.name);
  const asked = new Map<string, AskAnswer>(heard);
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
  let [before, looksMore] = [new Map<string, number>(looked?.before), 0];
  for (let pauseMs = 0; ; pauseMs = Math.min(1_000, Math.max(20, 2 * pauseMs))) {
    if (pauseMs > 0 && looksMore === 0) await search.pause(pauseMs);
    search.add({ looks: 1, rounds: 1 });
    const seen = new Map<string, number>();
    search.answered.clear();
    const entries = await search.look(root, look, seen);
    if (search.left.size > 0) return { kind: "look", parts: [...search.left], heard: [...asked], looked: { answers: [...search.answered], before: [...before] }, effort: search.effort };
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
    const unknownYet = entries.filter(({ instance }) => instance === ask[0]);
    const [lone] = unknownYet;
    if (asks === AsksBy.Word && ask.length === 1 && lone !== undefined && lone.vars !== null && isOneMoment && ![...asked.values()].some((answer) => answer.kind === "waits" && answer.accepts.length > 0)) {
      if (stale.size > 0) await search.remove(root, stale);
      return { kind: "only", target: await search.target(lone.instance), waits: unknownYet.map(({ wait, revision }) => [wait, revision]), heard: [...asked], effort: search.effort };
    }
    const byWord = asks === AsksBy.Word || asks === AsksBy.Listen || asks === AsksBy.ListenFree || asks === AsksBy.Question;
    const all = await each(ask, 16, async (instance) => [instance, byWord ? await search.once(instance, look.name, publication, asks) : await search.question(instance, look.name, publication)] as const);
    const answers = all.flatMap(([instance, answer]) => answer === null ? [] : [[instance, answer] as const]);
    const left = all.flatMap(([instance, answer]) => answer === null ? [instance] : []);
    if (left.length > 0) return { kind: "leave", targets: await each(left, 16, (instance) => search.target(instance)), heard: [...asked, ...answers], effort: search.effort };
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
  const answer = asked.get(instance);
  return { kind: "one", instance, delivery: populationPort.messageDelivery(command, target, channel), waits: answer?.kind === "waits" ? answer.waits : [], target: await search.target(instance), effort: search.effort };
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
      await soonAgain(() => askForTurn(client(), Context.current().info.taskQueue, population, key, command));
    },
    enterRoom: async (population, instance, message) => {
      await soonAgain(() => client().workflow.signalWithStart("runIntakeRoom", {
        workflowId: roomWorkflowId(population, instance), taskQueue: Context.current().info.taskQueue, signal: enterSignal, signalArgs: [message],
        args: [{ instance, ...message.asks === undefined ? {} : { asks: message.asks }, asksOn: roomQueue(Context.current().info.taskQueue), patience: ofRooms, waiting: [], silentMs: 0, waitsMs: 0, askedMs: null, pauseMs: 1_000 }] satisfies Parameters<typeof runIntakeRoom>, workflowIdReusePolicy: "ALLOW_DUPLICATE", workflowIdConflictPolicy: "USE_EXISTING",
      }));
    },
    askSilent: async (instance, isShort) => {
      let sentMs: number | null = null;
      const says = (what: Asked): { readonly what: Asked; readonly askedForMs: number } => ({ what, askedForMs: sentMs === null ? 0 : Date.now() - sentMs });
      try {
        await asked(roomPlaces, client(), instance, { refused: 0, unanswered: 0 }, (chains) => chains.getHandle(instance).query(asksQuery, []), () => { sentMs ??= Date.now(); }, isShort ? shortMs : quietMs);
      } catch (error) {
        // Without an answer in its time. Whatever else says that the instance runs no step is silence as well.
        if (!(error instanceof Later)) return says(error instanceof QueryNotRegisteredError ? Asked.Back : Asked.Silent);
        if (error.isUnasked) return says(Asked.Unasked);
        console.log(`INTAKE ${instance} did not answer its room, ${String(Date.now())}`);
        return says(await why(client(), instance));
      }
      // This question evaluates nothing, so it ends no silence for the others: `back` does.
      return says(Asked.Back);
    },
    seeSilent: async (instance) => {
      return await owed(client(), instance) === null ? Asked.Back : await why(client(), instance);
    },
    hasRead: async (instance, word, beganByMs) => beganByMs !== undefined && await isUnderWay(client(), instance, beganByMs) ? null : await hasRead(client(), instance, word),
    findReceivers: async ({ population, command, look, search: queue, back, slow, asks = AsksBy.Places, heard = [], leavesLooks, looked }) => {
      if (back !== undefined) silences.delete(back);
      for (const to of slow ?? []) gaveWay(to);
      const search = new Search(client(), queue !== undefined, sharesAsks, asks);
      try {
        if (leavesLooks === true) search.leaves = new Map(looked?.answers);
        return await found(search, population, command, look, asks, heard, looked);
      } catch (error) {
        if (!(error instanceof Later)) throw error;
        search.add({ givenUp: 1 });
        console.log(`INTAKE ${look.name.replaceAll(/\s/gu, "_")} put off, ${error.silent !== undefined ? "silent" : error.isUnasked ? "unasked" : "asked"}, ${String(Date.now())}`);
        return { kind: "later", effort: search.effort, ...error.silent === undefined ? {} : { silent: error.silent }, ...error.isUnasked ? { unasked: true } : {}, ...error.slow === undefined ? {} : { slow: error.slow } };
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

/** A process makes them once, since all its rooms share one pace. */
export function createRoomLocalActivities(): RoomLocalActivities {
  const pace = new Pace();
  return { mayTell: async (room, left, count) => pace.take(room, left, count, Date.now()) };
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
