/** PROBE, never merged: the part by name, the key and the command Workflow of the scalable intake (version 5). None of them holds a kernel. */
import { allHandlersFinished, condition, continueAsNew, getExternalWorkflowHandle, isCancellation, log, proxyActivities, proxyLocalActivities, setHandler, sleep, upsertMemo, workflowInfo, type SignalDefinition } from "@temporalio/workflow";

import { transportRetry } from "./activity-retry.js";
import { canonicalBytes } from "./capacity.js";
import {
  Asked, AsksBy, answerSignal, canAnswerSignal, summonSignal, wordAnswerSignal, wordSignal, bitOf, childAfter, childIds, deliverSignal, dividingBit, doneSignal, enterSignal, entriesSignal, entryKey, inPieces, isLater, leftLookSignal, lookedSignal, lookQuery, looksQuery, looksSignal, mayMatch, noEffort, noTurnSignal, partBytes, provedSignal, roomSignal, standingQuery,
  storedSignal, stuckSignal, turnSignal, wantSignal, wayQuery, wordsHandedOn, keyRunEvents, keyWorkflowId, patience, roomWorkflowId, stillTriedMember, stillTriedMs,
  type AskAnswer, type CommandArgs, type CommandOutcome, type Target, type WordAnswer, type WordMessage, type Found, type DeliveryAnswer, type Effort, type EntriesMessage, type HeldEntry, type IntakeActivities, type KeyArgs, type LookAnswer, type Looked, type PartArgs, type PutId, type RoomArgs, type RoomLocalActivities, type RoomWord,
} from "./intake.js";

const together = (one: Effort, other: Effort): Effort =>
  Object.fromEntries(Object.entries(one).map(([name, value]) => [name, value + other[name as keyof Effort]])) as unknown as Effort;

const activities = proxyActivities<IntakeActivities>({ startToCloseTimeout: "1m", retry: transportRetry });
/** The last look at a silent instance may fail for good, as where its history is gone. Then nobody knows whether it took the Message, and that is an end too. */
const lastLook = proxyActivities<Pick<IntakeActivities, "hasRead">>({ startToCloseTimeout: "1m", scheduleToCloseTimeout: patience.silenceMs, retry: transportRetry });
const { mayTell } = proxyLocalActivities<RoomLocalActivities>({ startToCloseTimeout: "10s" });

/** After so long without a word from another Workflow one asks Temporal whether it is still there (rule 2). */
export const wordMs = 60_000;
/** Two questions further apart leave a time in which nobody asked (`population-silent.ts`, `silenceGapMs`). */
const silenceGapMs = 180_000;
/** What passed between two tries that count, 0 where nobody tried in between. */
export const counted = (fromMs: number | null, toMs: number): number => fromMs === null || toMs < fromMs || toMs - fromMs > silenceGapMs ? 0 : toMs - fromMs;

/** What became of a Signal. Only `Gone` says that the receiver's chain has ended; `Later` was not stored, so it has had no effect and is said again. */
export const Told = { Stored: "stored", Gone: "gone", Later: "later" } as const;
export type Told = (typeof Told)[keyof typeof Told];

/** Sends, and is over once Temporal stored it or refused it (rules 1 to 3). */
export async function told<Args extends unknown[]>(workflowId: string, signal: SignalDefinition<Args>, ...args: Args): Promise<Told> {
  try {
    await getExternalWorkflowHandle(workflowId).signal(signal, ...args);
    return Told.Stored;
  } catch (error) {
    if (isCancellation(error)) throw error;
    // SDK 1.27.0 gives both refusals of the server the same class and tells them apart by these words alone (`signal_external_state_machine.rs`).
    return String((error as Error).message).includes("it was not found") ? Told.Gone : Told.Later;
  }
}

/** The pause before a Signal is said again that the receiver's Run had no room for. */
const laterMs = { first: 1_000, longest: 30_000 } as const;

/** Says it until Temporal stored it; `false` where the receiver's chain has ended, `null` where it had no room for `forMs`, in which a stop of ours does not count. */
export async function toldAtLast<Args extends unknown[]>(forMs: number | null, workflowId: string, signal: SignalDefinition<Args>, ...args: Args): Promise<boolean | null> {
  let [soughtMs, triedMs] = [0, null as number | null];
  for (let pauseMs: number = laterMs.first; ; pauseMs = Math.min(laterMs.longest, pauseMs * 2)) {
    const what = await told(workflowId, signal, ...args);
    if (what !== Told.Later) return what === Told.Stored;
    soughtMs += counted(triedMs, Date.now());
    triedMs = Date.now();
    if (forMs !== null && soughtMs + pauseMs >= forMs) return null;
    await sleep(pauseMs);
  }
}

/** The server takes 2,000 Signals of one Workflow under way at once (`limit.numPendingSignals.error`), and a new Run begins with all that it owes. */
const underWayAtOnce = 500;
/** How many words or messages a line takes at once. */
const inOneSignal = 200;

interface Lines<Item> {
  readonly add: (to: string, items: readonly Item[]) => void;
  /** Sends what waits and may go. */
  readonly go: () => void;
  readonly busy: () => boolean;
  /** Whether something sent is not known to be stored. */
  readonly isUnderWay: () => boolean;
  /** What waits for a receiver that has ended, which hears nothing of it. */
  readonly drop: (to: string) => void;
  /** What is not known to be stored, by receiver and in order, that under way first. */
  readonly owed: () => readonly (readonly [to: string, items: readonly Item[]])[];
}
/** What a line's Signal left unsaid: it goes first again, after a pause where the receiver had no room. */
interface Left<Item> { readonly rest: readonly Item[]; readonly pauses: boolean }

/**
 * One line to each receiver, whose next Signal leaves only after the one before is stored (rule 1); what waits goes together, up to `partBytes.signal`.
 * Nothing leaves while it `holds`.
 */
function lines<Item>(send: (to: string, items: readonly Item[]) => Promise<Left<Item>>, holds: () => boolean): Lines<Item> {
  const [waiting, sent, pauses, paused] = [new Map<string, Item[]>(), new Map<string, readonly Item[]>(), new Map<string, number>(), new Set<string>()];
  const run = async (to: string, items: readonly Item[]): Promise<void> => {
    const left = await send(to, items);
    sent.delete(to);
    if (left.rest.length > 0) waiting.set(to, [...left.rest, ...waiting.get(to) ?? []]);
    if (left.pauses) {
      const pauseMs = pauses.get(to) ?? laterMs.first;
      pauses.set(to, Math.min(laterMs.longest, pauseMs * 2));
      paused.add(to);
      void sleep(pauseMs).then(() => { paused.delete(to); go(); });
    } else pauses.delete(to);
    go();
  };
  const go = (): void => {
    for (const [to, items] of [...waiting]) {
      if (sent.size >= underWayAtOnce || holds()) return;
      if (sent.has(to) || paused.has(to)) continue;
      // Behind the others, so that no receiver with much to hear goes before all.
      waiting.delete(to);
      const now = items.splice(0, within(items, inOneSignal, partBytes.signal));
      if (items.length > 0) waiting.set(to, items);
      sent.set(to, now);
      void run(to, now);
    }
  };
  return {
    add: (to, items) => {
      // An instance that heard nothing for a minute sends the same numbers again; one that is owed already is not owed twice.
      const held = waiting.get(to) ?? [];
      const fresh = items.filter((item) => typeof item === "object" || !held.includes(item));
      if (held.length + fresh.length > 0) waiting.set(to, [...held, ...fresh]);
      go();
    },
    go,
    busy: () => waiting.size + sent.size > 0,
    isUnderWay: () => sent.size > 0,
    drop: (to) => { waiting.delete(to); },
    owed: () => [...new Set([...sent.keys(), ...waiting.keys()])].map((to) => [to, [...new Set([...sent.get(to) ?? [], ...waiting.get(to) ?? []])]] as const),
  };
}

/** How many of `items` are at most `most` and `bytes` together, at least one. */
function within(items: readonly unknown[], most: number, bytes: number): number {
  let [count, sum] = [0, 2];
  for (const item of items) {
    sum += canonicalBytes(item) + 1;
    if (count > 0 && (count >= most || sum > bytes)) break;
    count += 1;
  }
  return count;
}
/** The first of what a Run owes, by receiver, that are at most `most` and `bytes` together (rule 3): the rest is dropped, and who misses it asks again. */
function handedOn<Item>(owed: readonly (readonly [to: string, items: readonly Item[]])[], most: number, bytes: number): readonly (readonly [to: string, items: readonly Item[]])[] {
  const taken: (readonly [string, readonly Item[]])[] = [];
  let [count, left] = [most, bytes - 2];
  for (const [to, items] of owed) {
    left -= canonicalBytes(to) + 5;
    const fits = items.slice(0, within(items, count, left));
    const size = canonicalBytes(fits);
    if (count <= 0 || size > left) break;
    taken.push([to, fits]);
    [count, left] = [count - fits.length, left - size];
  }
  return taken;
}

type Put = EntriesMessage["puts"][number];

/** The entries of a part and their bytes, by which it divides and ends its Run (rules 19 and 30). */
class Entries {
  readonly #held = new Map<string, HeldEntry>();
  bytes = 2;
  constructor(entries: readonly HeldEntry[]) { for (const entry of entries) this.set(entry); }
  get size(): number { return this.#held.size; }
  get(key: string): HeldEntry | undefined { return this.#held.get(key); }
  all(): readonly HeldEntry[] { return [...this.#held.values()]; }
  set(entry: HeldEntry): void { this.delete(entryKey(entry)); this.#held.set(entryKey(entry), entry); this.bytes += canonicalBytes(entry) + 1; }
  delete(key: string): void { const held = this.#held.get(key); if (held !== undefined) { this.#held.delete(key); this.bytes -= canonicalBytes(held) + 1; } }
  /** Only what is later replaces or removes an entry (rule 18). */
  take({ puts, removals }: EntriesMessage): void {
    for (const { entry } of puts) { const held = this.get(entryKey(entry)); if (held === undefined || isLater(entry, held)) this.set(entry); }
    for (const removal of removals) { const held = this.get(entryKey(removal)); if (held !== undefined && isLater(removal, held)) this.delete(entryKey(removal)); }
  }
}

export async function runIntakePart(args: PartArgs): Promise<void> {
  const { limits } = args;
  const id = workflowInfo().workflowId;
  const entries = new Entries(args.entries);
  let { children, nextId, cleared } = args;
  /** A division: what the children have not confirmed, each number with the entry it is for, and which of them are open. */
  interface Dividing { children: NonNullable<PartArgs["children"]>; readonly owed: Map<PutId, string>; readonly opened: Set<string>; readonly closed: Set<string> }
  let dividing = ((was): Dividing | null => was === undefined ? null : { children: was.children, owed: new Map(was.owed), opened: new Set(was.opened), closed: new Set() })(args.dividing);

  /** The rate of entries and of looks with a key, over a minute (rule 19), and of whom the last entries were: a busy part may hold few. */
  let [since, count, isBusy] = [args.counted?.since ?? Date.now(), args.counted?.count ?? 0, false];
  const recent: Pick<HeldEntry, "key" | "instance">[] = [];
  /** From where on it is too full; more after a division that no bit would have helped. */
  let [most, mostBytes] = [limits.most, partBytes.most as number];
  /** What the server suggested as the last Signal came: no condition may read that (`workflow-host.ts`, `mustEnd`). */
  let mustEnd = false;
  /** What the last Run left counts twice for each Signal, as it is sent and as it is stored: it brings the end of this one no nearer. */
  const line = (limits.runEvents ?? 0) + (limits.bytesAnEvent === undefined ? 0 : Math.floor(entries.bytes / limits.bytesAnEvent)) + 2 * ((args.owed?.words.length ?? 0) + (args.owed?.passes.length ?? 0) + (args.dividing === undefined ? 0 : 6));
  let taken = 0;
  const puts = (): number => (args.puts ?? 0) + taken;
  const counts = (more: number): void => {
    const { continueAsNewSuggested, historyLength } = workflowInfo();
    mustEnd = continueAsNewSuggested || (limits.runEvents !== undefined && limits.runEvents > 0 && historyLength >= line);
    const now = Date.now();
    if (now - since >= 60_000) {
      isBusy ||= count / ((now - since) / 1_000) > limits.perSecond;
      [since, count] = [now, 0];
    }
    count += more;
  };

  /** Rule 3: a Run that must end says nothing more, whatever is under way. One that holds too much for the next one divides before. */
  const holds = (): boolean => limits.carries === true && mustEnd && entries.bytes <= partBytes.held;
  let braked: Promise<unknown> = Promise.resolve();
  const acks = lines<PutId>(async (to, ids) => {
    if (limits.brakeMs !== undefined && limits.brakeMs > 0) await (braked = braked.then(() => sleep(limits.brakeMs ?? 0)));
    return await told(to, storedSignal, ids) === Told.Later ? { rest: ids, pauses: true } : { rest: [], pauses: false };
  }, holds);
  /** From a signpost or a dividing part to the children, each message with its sender. */
  const passes = lines<EntriesMessage>(async (to, messages) => {
    const bySender = new Map<string, EntriesMessage>();
    for (const { from, puts, removals } of messages) {
      const before = bySender.get(from);
      bySender.set(from, { from, puts: [...before?.puts ?? [], ...puts], removals: [...before?.removals ?? [], ...removals] });
    }
    for (const rest = [...bySender.values()]; rest.length > 0; rest.shift()) {
      if (holds()) return { rest, pauses: false };
      const [message] = rest as [EntriesMessage];
      if (dividing !== null && !dividing.opened.has(to)) {
        // What a closed child would have heard the parent holds, and hands to the next one.
        if (await activities.openPart(to, dividing.children.bit, message)) dividing?.opened.add(to);
        else { dividing?.closed.add(to); return { rest: [], pauses: false }; }
        continue;
      }
      const what = await told(to, entriesSignal, message);
      if (what === Told.Later) return { rest, pauses: true };
      if (what === Told.Gone) {
        // Who sent it says it again after a minute, and the watch opens a signpost's child again (rule 22).
        if (dividing === null) log.error("A child of a signpost is gone", { to }); else dividing.closed.add(to);
        return { rest: [], pauses: false };
      }
    }
    return { rest: [], pauses: false };
  }, holds);
  const pass = ({ bit, ids }: NonNullable<PartArgs["children"]>, { from, puts, removals }: EntriesMessage): void => {
    for (const side of [0, 1] as const) {
      const its = { from, puts: puts.filter(({ entry }) => bitOf(entry, bit) === side), removals: removals.filter((removal) => bitOf(removal, bit) === side) };
      if (its.puts.length + its.removals.length > 0) passes.add(ids[side], inPieces(its));
    }
  };
  /** Says each entry that a child has not confirmed, as it is now; one that is gone meanwhile nobody misses. */
  const handOver = (to: Dividing, side?: 0 | 1): void => {
    const puts: Put[] = [];
    for (const [put, key] of to.owed) {
      const entry = entries.get(key);
      if (entry === undefined) to.owed.delete(put); else if (side === undefined || bitOf(entry, to.children.bit) === side) puts.push({ id: put, entry });
    }
    pass(to.children, { from: id, puts, removals: [] });
    // A child that no entry went to opens as well, so that looks find it.
    for (const child of to.children.ids) if (!to.opened.has(child)) passes.add(child, [{ from: id, puts: [], removals: [] }]);
  };
  const owe = (to: Dividing, its: readonly HeldEntry[]): void => { for (const entry of its) to.owed.set(nextId += 1, entryKey(entry)); };
  /** Gives each half whose child was ended from outside to another one; nobody else knows the lost one yet (rule 19). */
  const replace = (to: Dividing, lost: readonly string[]): void => {
    for (const side of [0, 1] as const) {
      const old = to.children.ids[side];
      if (!lost.includes(old)) continue;
      const fresh = childAfter(old);
      to.children = { bit: to.children.bit, ids: side === 0 ? [fresh, to.children.ids[1]] : [to.children.ids[0], fresh] };
      to.opened.delete(old);
      passes.drop(old);
      const its = entries.all().filter((entry) => bitOf(entry, to.children.bit) === side);
      const keys = new Set(its.map(entryKey));
      for (const [put, key] of to.owed) if (keys.has(key)) to.owed.delete(put);
      owe(to, its);
      handOver(to, side);
    }
    to.closed.clear();
  };

  for (const [to, ids] of args.owed?.words ?? []) acks.add(to, ids);
  if (dividing !== null) handOver(dividing);
  for (const [to, messages] of args.owed?.passes ?? []) passes.add(to, messages);

  setHandler(lookQuery, (look) => children !== null ? { children } : { entries: entries.all().filter((entry) => mayMatch(entry, look)), puts: puts() });
  setHandler(looksQuery, (looks) => children !== null ? { children } : { entries: looks.map((look) => entries.all().filter((entry) => mayMatch(entry, look))), puts: puts() });
  setHandler(leftLookSignal, async ({ from, id: word, look }) => {
    if (look.key !== undefined) counts(1);
    const pieces: LookAnswer[] = [];
    if (children !== null) pieces.push({ children });
    else for (const rest = entries.all().filter((entry) => mayMatch(entry, look)); rest.length > 0 || pieces.length === 0;) pieces.push({ entries: rest.splice(0, within(rest, Infinity, partBytes.signal)), puts: puts() });
    // Whoever hears nothing since this Run ended first asks again after a minute.
    for (const [at, answer] of pieces.entries()) await told(from, lookedSignal, { id: word, at, of: pieces.length, answer });
  });
  setHandler(wayQuery, () => children);
  setHandler(standingQuery, () => ({ entries: entries.size, children, cleared, taken, isBusy: acks.busy() }));
  setHandler(storedSignal, (ids) => { for (const put of ids) dividing?.owed.delete(put); });
  setHandler(looksSignal, (looked) => { counts(looked); });
  setHandler(entriesSignal, (message) => {
    counts(message.puts.length);
    taken += message.puts.length;
    if (children !== null) { pass(children, message); return; }
    entries.take(message);
    recent.push(...message.puts.slice(-50).map(({ entry: { key, instance } }) => ({ key, instance })));
    recent.splice(0, recent.length - 50);
    // The child says that it holds these, or the division would wait for words that come without end. Looks still come here.
    if (dividing !== null) pass(dividing.children, message);
    else if (message.puts.length > 0) acks.add(message.from, message.puts.map(({ id: put }) => put));
  });

  const tooMany = (): boolean => children === null && (entries.size > most || entries.bytes > mostBytes || isBusy);
  for (;;) {
    await condition(() => tooMany() || (mustEnd && (limits.carries !== true || holds())) || dividing !== null);
    if (dividing === null && !holds() && tooMany()) {
      // Rule 19: first drop what Temporal calls ended, then divide where that did not help.
      const asked = entries.all();
      const instances = [...new Set(asked.map(({ instance }) => instance))];
      for (let at = 0; at < instances.length; at += 200) {
        const ended = new Set(await activities.endedOf(instances.slice(at, at + 200)));
        for (const entry of asked) if (ended.has(entry.instance) && entries.get(entryKey(entry)) === entry) entries.delete(entryKey(entry));
      }
      cleared += 1;
      if (entries.size > limits.rest || entries.bytes > partBytes.rest || isBusy) {
        const bit = dividingBit([...entries.all(), ...isBusy ? recent : []], args.bit);
        if (bit !== null) {
          dividing = { children: { bit, ids: childIds(id, bit) }, owed: new Map(), opened: new Set(), closed: new Set() };
          owe(dividing, entries.all());
          handOver(dividing);
        } else {
          // One instance with very many waits for one name: its entries ask to be asked, and only more of them try again.
          for (const entry of entries.all()) if (entry.vars !== null) entries.set({ ...entry, vars: null });
          [most, mostBytes] = [Math.max(most, 1.5 * entries.size), Math.max(mostBytes, 1.5 * entries.bytes)];
          log.warn("A part can not divide", { part: id, entries: entries.size });
        }
      }
      isBusy = false;
      // What was held back since the Run must end.
      acks.go();
    }
    while (dividing !== null && !holds()) {
      const its: Dividing = dividing;
      const isOver = (): boolean => its.owed.size === 0 && its.opened.size === 2;
      const heard = await condition(() => isOver() || its.closed.size > 0 || holds(), wordMs);
      if (isOver()) {
        children = its.children;
        for (const entry of entries.all()) entries.delete(entryKey(entry));
        dividing = null;
      } else if (its.closed.size > 0) replace(its, [...its.closed]);
      else if (!heard) {
        replace(its, await activities.endedOf([...its.opened]));
        // Whatever is still on its way is not said twice.
        if (!passes.busy()) handOver(its);
      }
    }
    if (holds()) {
      if (limits.settleMs !== undefined && limits.settleMs > 0) {
        await condition(() => !acks.isUnderWay() && !passes.isUnderWay(), limits.settleMs);
        // Entries that came meanwhile may have made it too large to end.
        if (!holds()) { acks.go(); passes.go(); continue; }
      }
      const under = dividing === null ? {} : { dividing: { children: dividing.children, opened: [...dividing.opened], owed: [...dividing.owed] } };
      const begins = { limits, bit: args.bit, entries: entries.all(), children, nextId, puts: puts(), cleared, counted: { since, count }, ...under };
      const words = handedOn(acks.owed(), wordsHandedOn, Math.min(partBytes.words, partBytes.run - canonicalBytes(begins)));
      // The next Run says what it hands over itself.
      const others = passes.owed().map(([to, messages]) => [to, messages.filter(({ from }) => from !== id)] as const).filter(([, messages]) => messages.length > 0);
      const left = Math.min(partBytes.passes, partBytes.run - canonicalBytes(begins) - canonicalBytes(words));
      await continueAsNew<typeof runIntakePart>({ ...begins, owed: { words, passes: left > 0 ? handedOn(others, Infinity, left) : [] } });
    } else if (mustEnd && limits.carries !== true) {
      await condition(() => !acks.busy() && !passes.busy());
      // Nothing may have come since that waits for an answer: the SDK takes a Signal before the code behind this.
      if (!acks.busy() && !passes.busy()) await continueAsNew<typeof runIntakePart>({ limits, bit: args.bit, entries: entries.all(), children, nextId, puts: puts(), cleared, counted: { since, count } });
    }
  }
}

/** Gives the turn to one command after the other and holds nothing else (rules 12 and 13). */
export async function runIntakeKey(args: KeyArgs): Promise<void> {
  const waiting: string[] = [...args.waiting];
  let stuck = args.stuck;
  /** The first one asked again, so the word that it has the turn may be lost. */
  let renewed = false;
  const isLong = (): boolean => workflowInfo().continueAsNewSuggested || workflowInfo().historyLength >= keyRunEvents;
  /** Whether it was so as the last Signal came. */
  let mustEnd = false;
  setHandler(wantSignal, (command) => { mustEnd = isLong(); if (!waiting.includes(command)) waiting.push(command); else if (waiting[0] === command) renewed = true; });
  setHandler(doneSignal, (command) => { const at = waiting.indexOf(command); if (at === 0) stuck = undefined; if (at >= 0) waiting.splice(at, 1); });
  setHandler(stuckSignal, (command, silent) => { if (waiting[0] === command) stuck = silent; });
  while (waiting.length > 0) {
    const [first] = waiting;
    if (first === undefined) break;
    renewed = false;
    if (stuck === undefined && await told(first, turnSignal) === Told.Gone) { if (waiting[0] === first) waiting.shift(); continue; }
    for (;;) {
      const isOver = await condition(() => waiting[0] !== first || renewed || mustEnd || (stuck !== undefined && waiting.length > 1), wordMs);
      // Whoever waits behind a delivery that hangs hears so: their own clocks know nothing of it. One that has gone meanwhile misses nothing.
      if (stuck !== undefined && waiting[0] === first) for (const behind of waiting.splice(1)) await told(behind, noTurnSignal, stuck);
      if (isOver) break;
      if ((await activities.endedOf([first])).length > 0) { if (waiting[0] === first) { waiting.shift(); stuck = undefined; } break; }
      if (isLong()) break;
    }
    // Also in the middle of a turn, which an instance that is silent may hold for hours: the next Run gives it to the same command again.
    if (isLong() && waiting.length > 0) await continueAsNew<typeof runIntakeKey>({ waiting, ...stuck === undefined ? {} : { stuck } });
  }
}

/** The pauses between two questions of a room: the first ones short, for an instance that was away for a moment; the last with nobody in it, below `silenceGapMs`, or the count would begin anew with each. */
const roomPause = { first: 1_000, longest: 30_000, idle: 120_000 } as const;
/** A room with a summons at its instance hears from there when it is back, and reads the server only to count: often enough for `silenceGapMs`, and no more, since a thousand rooms take their steps from the healthy instances' Worker. */
const summonedPauseMs = 60_000;
/** From the third question without an answer in a row on most are short, but each fifth has the whole time, for an instance that is slow and well. One Worker so keeps up with 424 rooms; with more each waits longer, and none stands still: 1,000 hear it within 40 minutes instead of 11. */
const asksShort = { from: 2, whole: 5 } as const;
/** So many commands hear at once what the room has to say; when the next ones may, its Worker tells for all its rooms together (`mayTell`). */
const toldAtOnce = 10;
/** An empty room is kept so long: whoever comes meanwhile need not wait the ten minutes again (`population-silent.ts`, `silenceKeptMs`). */
const roomKeptMs = 3_600_000;
/** So many commands a room takes, whose names go along into each new Run. */
const roomPlaces = 4_000;

/**
 * The room of one instance that does not answer (rule 32). It alone asks the instance, for all commands of all Workers, and they wait here without a
 * step of their own until it says that the instance is back or that the wait is over. Only time in which the instance was silent counts: a stop, a gap
 * and the line of the rebuilds end a count (rule 11).
 */
export async function runIntakeRoom(args: RoomArgs): Promise<void> {
  const { instance } = args;
  const { silenceMs, waitsMs } = args.patience ?? patience;
  const rooms = args.asksOn === undefined ? activities : proxyActivities<IntakeActivities>({ startToCloseTimeout: "1m", retry: transportRetry, taskQueue: args.asksOn });
  /** Rule of the summons: one stored word at the instance, and the time is read from the server. */
  const summons = args.asks !== undefined && args.asks !== AsksBy.Places;
  let [isSummoned, canAnswer] = [args.isSummoned === true, false];
  setHandler(canAnswerSignal, () => { canAnswer = true; });
  interface Waits { sinceMs: number; readonly delivers: boolean; /** It came when the wait was over for all already. */ readonly isLate?: boolean }
  const waiting = new Map<string, Waits>(args.waiting.map(([command, sinceMs, delivers]) => [command, { sinceMs, delivers }]));
  let { silentMs, waitsMs: queuedMs, askedMs, pauseMs, misses = 0 } = args;
  let emptyMs = Date.now();
  let isOverForAll = args.telling?.isForAll ?? false;
  /** The command that asks for real before the others do, with its count, and whether it was answered. */
  let first: { readonly command: string; readonly waits: Waits; isProved: boolean } | null = null;
  setHandler(provedSignal, (command) => { if (first?.command === command) first.isProved = true; });
  setHandler(enterSignal, async ({ command, waitedMs, delivers }) => {
    if (waiting.has(command)) return;
    if (waiting.size >= roomPlaces) { await toldAtLast(wordMs, command, roomSignal, { kind: "full", waitedMs }); return; }
    // The time since it was told goes on by the room's own count.
    waiting.set(command, first?.command === command ? first.waits : { sinceMs: silentMs - waitedMs, delivers: delivers === true, isLate: isOverForAll });
  });
  const line = keyRunEvents + Math.floor(canonicalBytes(args.waiting) / 1_200);
  const goesOn = async (telling?: RoomArgs["telling"]): Promise<never> => {
    await condition(allHandlersFinished);
    const { telling: _, ...rest } = args;
    return await continueAsNew<typeof runIntakeRoom>({ ...rest, waiting: [...waiting].map(([command, { sinceMs, delivers }]) => [command, sinceMs, delivers] as const), silentMs, waitsMs: queuedMs, askedMs, pauseMs, misses, isSummoned, ...telling === undefined ? {} : { telling } });
  };
  const say = async (kind: "back" | "over", commands: readonly string[], isFirst = false): Promise<void> => {
    await Promise.all(commands.map(async (command) => {
      const waitedMs = silentMs - (waiting.get(command)?.sinceMs ?? silentMs);
      waiting.delete(command);
      await toldAtLast(wordMs, command, roomSignal, { kind, waitedMs, ...isFirst ? { first: true } : {} });
    }));
  };
  /** A Run ends between two rounds, and the next one tells the rest. */
  const tell = async ({ kind, commands, isForAll }: NonNullable<RoomArgs["telling"]>, isFirst = true): Promise<void> => {
    const fresh = commands.filter((command) => waiting.get(command)?.isLate === true);
    const left = commands.filter((command) => waiting.get(command)?.isLate !== true);
    const known = new Set(commands);
    // Rooms often have something to say at the same moment. Each says first how much, so that the time is shared among all.
    if (isFirst && commands.length > 0) { await mayTell(workflowInfo().workflowId, commands.length, 0); await sleep(1_000); }
    while (fresh.length + left.length > 0) {
      const waitMs = await mayTell(workflowInfo().workflowId, fresh.length + left.length, Math.min(toldAtOnce, fresh.length + left.length));
      if (waitMs > 0) await sleep(waitMs);
      // Whoever has just come hears it before those who have waited long already.
      if (isForAll) for (const command of waiting.keys()) if (!known.has(command)) { known.add(command); fresh.push(command); }
      const now = fresh.splice(0, toldAtOnce);
      await say(kind, [...now, ...left.splice(0, toldAtOnce - now.length)]);
      if (fresh.length + left.length > 0 && workflowInfo().historyLength >= line) await goesOn({ kind, commands: [...fresh, ...left], isForAll });
    }
  };
  /** Nobody could be asked, or it only waited for its turn: what was counted before says nothing of now. */
  const beginAnew = (): void => { isOverForAll = false; silentMs = 0; for (const waits of waiting.values()) waits.sinceMs = 0; };

  if (args.telling !== undefined) await tell(args.telling, false);
  /** What the last question said that was asked; only what it says ends a wait. */
  let known: Asked | null = null;
  let wasShort = false;
  const isDue = ({ sinceMs }: Waits): boolean => silentMs >= silenceMs || silentMs - sinceMs >= silenceMs;
  /** Whose wait is over. */
  const overdue = (): readonly string[] => [...waiting].filter(([, waits]) => known === Asked.Silent ? !wasShort && isDue(waits) : known === Asked.Waits && queuedMs >= waitsMs).map(([command]) => command);
  for (;;) {
    const fromMs = Date.now();
    // Nobody is refused on the word of a short question.
    const isShort = misses >= asksShort.from && misses % asksShort.whole !== 0 && silentMs < silenceMs && ![...waiting.values()].some(isDue);
    if (summons && !isSummoned) { isSummoned = true; canAnswer = false; if (await toldAtLast(silenceMs, instance, summonSignal, workflowInfo().workflowId) === false) canAnswer = true; }
    const { what, askedForMs } = !summons ? await rooms.askSilent(instance, isShort) : { what: canAnswer ? Asked.Back : await activities.seeSilent(instance), askedForMs: Infinity };
    if (summons && what === Asked.Back) isSummoned = false;
    const now = Date.now();
    // With many rooms a question waits for its place. Nobody asked in that time, so it is no silence, nor is it a gap that ends one.
    if (askedMs !== null) askedMs += Math.max(0, now - fromMs - askedForMs);
    misses = what === Asked.Silent ? misses + 1 : what === Asked.Unasked ? misses : 0;
    if (what === Asked.Unasked) known = null;
    else {
      if (askedMs !== null && counted(askedMs, now) === 0 && now !== askedMs) { beginAnew(); queuedMs = 0; }
      known = what;
      switch (what) {
        case Asked.Silent: silentMs += counted(askedMs, now); askedMs = now; break;
        case Asked.Waits: queuedMs += counted(askedMs, now); beginAnew(); askedMs = now; break;
        case Asked.Away: beginAnew(); [queuedMs, askedMs] = [0, null]; break;
        case Asked.Back: {
          // The room's own question evaluates nothing, so it does not say that a Message's would be answered: one goes first.
          const [goes] = args.asks === AsksBy.Word ? [] : [...waiting].find(([, { delivers }]) => !delivers) ?? [];
          if (goes !== undefined) {
            first = { command: goes, waits: waiting.get(goes)!, isProved: false };
            await say("back", [goes], true);
            await condition(() => first?.isProved === true || waiting.has(goes), wordMs);
          }
          const failed = goes !== undefined && waiting.has(goes);
          first = null;
          if (failed) {
            const failedMs = Date.now();
            silentMs += counted(askedMs ?? fromMs, failedMs);
            [known, askedMs] = [Asked.Silent, failedMs];
            // Another one goes first next time, since it may be the Message itself that gets no answer.
            const waits = waiting.get(goes)!;
            waiting.delete(goes);
            waiting.set(goes, waits);
            break;
          }
          await tell({ kind: "back", commands: [...waiting.keys()], isForAll: false });
          // Temporal refuses this end if somebody has just come, who then waits for the next question.
          await condition(allHandlersFinished);
          if (waiting.size === 0) return;
          // Those who came again keep what they waited; whoever comes now begins anew.
          for (const waits of waiting.values()) waits.sinceMs -= silentMs;
          [silentMs, isOverForAll] = [0, false];
          [askedMs, queuedMs, pauseMs] = [null, 0, roomPause.first];
          break;
        }
      }
    }
    wasShort = isShort && what === Asked.Silent;
    const saidMs = Date.now();
    const nextMs = saidMs + (waiting.size === 0 && overdueFor(known, silentMs, queuedMs) ? roomPause.idle : summons ? summonedPauseMs : pauseMs);
    pauseMs = Math.min(roomPause.longest, 2 * pauseMs);
    for (;;) {
      const over = overdue();
      if (over.length > 0) {
        // After a long pause one asks again before anybody is refused.
        if (Date.now() - saidMs > 2 * roomPause.longest) break;
        isOverForAll = overdueFor(known, silentMs, queuedMs);
        await tell({ kind: "over", commands: over, isForAll: isOverForAll });
        emptyMs = Date.now();
        continue;
      }
      if (waiting.size > 0) emptyMs = Date.now();
      if (Date.now() >= nextMs || !await condition(() => overdue().length > 0 || canAnswer, nextMs - Date.now()) || canAnswer) break;
    }
    if (waiting.size === 0 && Date.now() - emptyMs >= roomKeptMs) return;
    if (workflowInfo().historyLength >= line) await goesOn();
  }

  function overdueFor(kind: Asked | null, silent: number, queued: number): boolean { return kind === Asked.Silent ? silent >= silenceMs : kind === Asked.Waits && queued >= waitsMs; }
}

/** So long a command waits for its turn before it asks for it itself. */
const ownAskMs = 10_000;

/** One Message from its acceptance to its outcome (rules 5 to 9, 11). */
export async function runIntakeCommand(args: CommandArgs): Promise<CommandOutcome> {
  const { population, turn } = args;
  const { silenceMs } = args.patience ?? patience;
  const { workflowId } = workflowInfo();
  const beganMs = Date.now();
  let hasTurn = turn === null;
  /** The instance at which the command before this one hangs. */
  let hangs: string | null = null;
  let word: RoomWord | null = null;
  let answer: DeliveryAnswer | null = null;
  setHandler(noTurnSignal, (silent) => { if (!hasTurn) hangs = silent; });
  setHandler(roomSignal, (told) => { word = told; });
  setHandler(turnSignal, () => { hasTurn = true; });
  setHandler(answerSignal, (told) => { answer ??= told; });
  let [turnMs, findMs, deliverMs] = [0, 0, 0];
  const end = async (kind: string, code: string | null, effort: Effort, silent?: string): Promise<CommandOutcome> => {
    if (turn !== null) await toldAtLast(null, keyWorkflowId(population, turn), doneSignal, workflowId);
    await condition(allHandlersFinished);
    return { kind, code, ...silent === undefined ? {} : { silent }, effort, turnMs, findMs, deliverMs };
  };

  const isHanging = (): string | null => hangs;
  // Whoever accepted it has put it in the line. It asks itself only where that one ended before, and where a word was lost.
  await condition(() => hasTurn || hangs !== null, ownAskMs);
  while (!hasTurn) {
    if (isHanging() === null) await activities.askForTurn(population, turn ?? "", workflowId);
    await condition(() => hasTurn || hangs !== null, 3 * wordMs);
    const silent = isHanging();
    if (!hasTurn && silent !== null) return end("refused", "no-turn", noEffort, silent);
  }
  turnMs = Date.now() - beganMs;
  const search = args.search === undefined ? activities : proxyActivities<IntakeActivities>({ startToCloseTimeout: "1m", retry: transportRetry, taskQueue: args.search });
  /** What all rooms together counted for this command, and how long no part answered it. */
  let [waitedMs, unheardMs, triedMs] = [0, 0, null as number | null];
  /** When the room last sent it back to the instance, and whether the room wants to hear how that went. */
  let [backMs, isFirst] = [null as number | null, false];
  let isInRoom = false;
  /** Waits in the room of `silent` without a step of its own, and whether that is over without an answer. */
  const waitsInVain = async (silent: string, delivers = false, isAnswered = (): boolean => answer !== null): Promise<boolean> => {
    const heard = (): RoomWord | null => word;
    // A room's word does not name it, so a command stands in one room at a time.
    await condition(() => !isInRoom);
    isInRoom = true;
    try {
    for (word = null; heard() === null;) {
      await activities.enterRoom(population, silent, { command: workflowId, waitedMs, ...delivers ? { delivers: true } : {}, ...args.asks === undefined ? {} : { asks: args.asks } });
      // Only where somebody ended the room from outside does it come to a second time.
      await condition(() => heard() !== null || isAnswered(), 11 * wordMs);
      if (isAnswered()) return false;
      if (heard()?.kind === "full") { word = null; await sleep(wordMs); }
    }
    [waitedMs, backMs, isFirst] = [heard()?.waitedMs ?? waitedMs, Date.now(), heard()?.first === true];
    return heard()?.kind === "over";
    } finally { isInRoom = false; }
  };
  /** Who gets the whole time from now on: each gives way once at most, in whichever process. */
  const slow = new Set<string>();
  let isShown = false;
  /** Lists show from now on that it is not delivered yet and still being tried, or no longer. */
  const shows = (isTried: boolean): void => { if (isTried !== isShown) { isShown = isTried; upsertMemo({ [stillTriedMember]: isTried ? { sinceMs: beganMs } : null }); } };
  const byWords = args.asks === AsksBy.Word || args.asks === AsksBy.Listen || args.asks === AsksBy.ListenFree || args.asks === AsksBy.Question;
  const said = new Map<string, WordAnswer>();
  setHandler(wordAnswerSignal, (id, told) => { if (!said.has(id)) said.set(id, told); });
  let words = 0;
  const leave = async ({ instance }: Target, take?: WordMessage["take"]): Promise<string | null> => {
    const id = `${workflowId}/${String(words += 1)}`;
    const isStored = await toldAtLast(silenceMs, instance, wordSignal, { from: workflowId, id, name: args.look.name, publication: args.command, ...take === undefined ? {} : { take } });
    if (isStored === false) said.set(id, { kind: "ended" });
    return isStored === null ? null : id;
  };
  /** The one answer to a word, after whatever wait; `null` where the wait is over and the instance changed nothing. */
  const answerOf = async (target: Target, take?: NonNullable<WordMessage["take"]>["waits"]): Promise<WordAnswer | "over" | "unknown"> => {
    let { isTroubled } = target;
    for (;;) {
      // One that did not do its last Task for five seconds gets no further word: the room has one there already.
      if (isTroubled && await waitsInVain(target.instance)) return "over";
      const sentMs = Date.now();
      const id = await leave(target, take === undefined ? undefined : { waits: take, untilMs: sentMs + silenceMs });
      if (id === null) return "over";
      const isHeard = (): boolean => said.has(id);
      while (!await condition(isHeard, wordMs)) {
        if ((await activities.endedOf([target.instance])).length > 0 && !isHeard()) return "unknown";
        if (await waitsInVain(target.instance, true, isHeard) && !isHeard()) {
          // A Task that began in time may still run for its 30 seconds.
          const leftMs = sentMs + silenceMs + 35_000 - Date.now();
          if (take !== undefined && leftMs > 0) await condition(isHeard, leftMs);
          if (isHeard()) break;
          if (take === undefined) return "over";
          // Where the clocks of two servers differ, a step that began before this moment may still have read that the time is not over.
          const byMs = Date.now();
          const look = async (): Promise<boolean | null> => await lastLook.hasRead(target.instance, id, byMs).catch((error: unknown) => { if (isCancellation(error)) throw error; return true; });
          let isRead = await look();
          while (isRead === null && Date.now() < byMs + silenceMs && !await condition(isHeard, 5_000)) isRead = await look();
          if (isHeard()) break;
          return isRead === false ? "over" : "unknown";
        }
      }
      const answer = said.get(id)!;
      if (answer.kind !== "late") return answer;
      isTroubled = false;
    }
  };
  const lookedFrom = new Map<string, (LookAnswer | undefined)[]>();
  setHandler(lookedSignal, ({ id, at, of, answer }) => { const pieces = lookedFrom.get(id) ?? Array.from<LookAnswer | undefined>({ length: of }); pieces[at] ??= answer; lookedFrom.set(id, pieces); });
  /** The answers of `parts` to the look, left at each once; `gone` where one is not there, whom the watch opens again. */
  const lookedOf = async (parts: readonly string[], before: Looked): Promise<Looked | "gone" | "over"> => {
    const answers = await Promise.all(parts.map(async (part) => {
      for (let silentMs = 0; ;) {
        const id = `${workflowId}/${String(words += 1)}`;
        const isStored = await toldAtLast(silenceMs, part, leftLookSignal, { from: workflowId, id, look: args.look });
        if (isStored !== true) return isStored === null ? "over" as const : "gone" as const;
        const whole = (): boolean => lookedFrom.get(id)?.every((piece) => piece !== undefined) === true;
        for (let isLost = false; !isLost && !await condition(whole, wordMs);) {
          const what = await activities.seeSilent(part);
          if (what === Asked.Back) isLost = !whole(); else if (what === Asked.Silent) silentMs += wordMs; else silentMs = 0;
          if (silentMs >= silenceMs) return "over" as const;
        }
        if (!whole()) continue;
        const pieces = lookedFrom.get(id)! as readonly LookAnswer[];
        const [one] = pieces;
        return [part, one !== undefined && "children" in one ? one : { entries: pieces.flatMap((piece) => "entries" in piece ? piece.entries : []), puts: one?.puts ?? 0 }] as const;
      }
    }));
    const heard: (readonly [string, LookAnswer | null])[] = [...before.answers];
    for (const answer of answers) { if (typeof answer === "string") return answer; heard.push(answer); }
    return { answers: heard, before: before.before };
  };
  /** Goes on while words are the next step; what it returns is an outcome or something to look for again. */
  const settled = async (first: Found): Promise<Found | { readonly kind: "over"; readonly outcome: CommandOutcome }> => {
   let found = first;
   const over = async (...how: Parameters<typeof end>) => ({ kind: "over", outcome: await end(...how) }) as const;
   while (byWords && (found.kind === "only" || found.kind === "leave" || found.kind === "look" || (found.kind === "one" && args.asks === AsksBy.Word))) {
    const { effort } = found;
    if (found.kind === "look") {
      const looked = await lookedOf(found.parts, found.looked);
      if (looked === "gone") return { kind: "later", effort };
      if (looked === "over") return over("refused", "no-part", effort);
      const again = await search.findReceivers({ ...args, heard: found.heard, looked });
      found = { ...again, effort: together(effort, again.effort) };
      continue;
    }
    const heardNow = new Map<string, AskAnswer>(found.kind === "one" ? [] : found.heard);
    if (found.kind === "only" || found.kind === "one") {
      const { target, waits } = found;
      const told = await answerOf(target, waits);
      if (told === "over") return over("refused", "no-answer", effort, target.instance);
      if (told === "unknown") return over("unknown", "may-have-been-delivered", effort);
      if (told.kind === "taken") return over(told.answer.kind, told.answer.code ?? null, effort);
      if (told.kind === "refused") return over("refused", told.code, effort);
      // The look showed exactly this, and nothing accepts: that was true of one moment.
      if (told.kind === "waits" && told.accepts.length === 0 && ![...heardNow.values()].some((each) => each.kind === "waits" && each.accepts.length > 0) &&
        told.waits.length === waits.length && waits.every(([wait, revision]) => told.waits.some(([own, at]) => own === wait && at === revision))) return { kind: "none", effort };
      if (told.kind !== "late") heardNow.set(target.instance, told);
    } else {
      const answers = await Promise.all(found.targets.filter(({ isTroubled }) => !isTroubled).map(async (target) => [target, await answerOf(target)] as const));
      // One room after the other: a word of a room does not name it.
      for (const target of found.targets) if (target.isTroubled) answers.push([target, await answerOf(target)]);
      for (const [{ instance }, told] of answers) {
        if (told === "over" || told === "unknown") return over("refused", "no-answer", effort, instance);
        if (told.kind !== "late" && told.kind !== "taken") heardNow.set(instance, told);
      }
    }
    const again = await search.findReceivers({ ...args, heard: [...heardNow] });
    found = { ...again, effort: together(effort, again.effort) };
   }
   return found;
  };
  const begun = await settled(await search.findReceivers(args));
  if (begun.kind === "over") return begun.outcome;
  let found: Found = begun;
  /** The instance that the last search was sent back to. */
  let [backAt, wasFirst] = [null as string | null, false];
  for (let pauseMs = 1_000; found.kind === "later"; pauseMs = Math.min(30_000, pauseMs * 2)) {
    const back = found.silent;
    shows(found.unasked === true && Date.now() - beganMs - turnMs >= stillTriedMs);
    if (found.silent !== undefined) {
      // It answers its room, but not this Message: that is no answer either, though the room may count for others.
      if (backAt === found.silent && backMs !== null && !wasFirst) waitedMs += Date.now() - backMs;
      if (await waitsInVain(found.silent)) return end("refused", "no-answer", found.effort, found.silent);
      triedMs = null;
    } else {
      // Where it got no place to ask from it does not know whether the part would have answered.
      if (found.unasked !== true) { unheardMs += counted(triedMs, Date.now()); triedMs = Date.now(); }
      if (unheardMs >= silenceMs) return end("refused", "no-part", found.effort);
      await sleep(pauseMs * (0.5 + Math.random() / 2));
    }
    for (const to of [back, found.slow]) if (to !== undefined) slow.add(to);
    const again = await search.findReceivers({ ...args, ...back === undefined ? {} : { back }, ...slow.size === 0 ? {} : { slow: [...slow] } });
    [backAt, wasFirst] = [back ?? null, back !== undefined && isFirst];
    if (wasFirst && back !== undefined && again.kind !== "later") await told(roomWorkflowId(population, back), provedSignal, workflowId);
    const next = await settled({ ...again, effort: together(found.effort, again.effort) });
    if (next.kind === "over") return next.outcome;
    found = next;
  }
  shows(false);
  findMs = Date.now() - beganMs - turnMs;
  if (found.kind === "refused") return end("refused", found.code, found.effort);
  if (found.kind !== "one") return end(found.kind === "none" || found.kind === "only" || found.kind === "leave" ? "noMatch" : "ambiguous", null, found.effort);

  const { instance, delivery, effort } = found;
  const heard = (): DeliveryAnswer | null => answer;
  const isStored = await toldAtLast(silenceMs, instance, deliverSignal, { command: workflowId, deliveryId: workflowId, delivery });
  if (isStored === null) return end("refused", "no-room", effort);
  if (!isStored) return end("failed", "instance-ended", effort);
  while (!await condition(() => heard() !== null, wordMs)) {
    // Its answer would have been stored before it ended by itself (rule 1).
    if ((await activities.endedOf([instance])).length > 0 && heard() === null) return end("unknown", "may-have-been-delivered", effort);
    // Those behind it learn that its turn hangs (rule 11). It keeps the turn until it knows.
    if (turn !== null && await waitsInVain(instance, true)) await toldAtLast(null, keyWorkflowId(population, turn), stuckSignal, workflowId, instance);
  }
  deliverMs = Date.now() - beganMs - turnMs - findMs;
  return end(heard()?.kind ?? "", heard()?.code ?? null, effort);
}
