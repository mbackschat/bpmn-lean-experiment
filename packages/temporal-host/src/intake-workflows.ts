/** PROBE, never merged: the part by name, the key and the command Workflow of the scalable intake (version 5). None of them holds a kernel. */
import { allHandlersFinished, condition, continueAsNew, getExternalWorkflowHandle, isCancellation, log, proxyActivities, setHandler, sleep, workflowInfo, type SignalDefinition } from "@temporalio/workflow";

import { transportRetry } from "./activity-retry.js";
import {
  answerSignal, bitOf, childIds, deliverSignal, dividingBit, doneSignal, entriesSignal, entryKey, lookQuery, looksQuery, looksSignal, mayMatch, noEffort, standingQuery,
  storedSignal, turnSignal, wantSignal, wayQuery, keyWorkflowId,
  type CommandArgs, type CommandOutcome, type Found, type DeliveryAnswer, type Effort, type EntriesMessage, type HeldEntry, type IntakeActivities, type KeyArgs, type PartArgs,
} from "./intake.js";

const together = (one: Effort, other: Effort): Effort =>
  Object.fromEntries(Object.entries(one).map(([name, value]) => [name, value + other[name as keyof Effort]])) as unknown as Effort;

const activities = proxyActivities<IntakeActivities>({ startToCloseTimeout: "1m", retry: transportRetry });

/** After so long without a word from another Workflow one asks Temporal whether it is still there (rule 2). */
export const wordMs = 60_000;
/** Rule 11. */
const commandMs = 600_000;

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

/** Says it until Temporal stored it; `false` where the receiver's chain has ended, `null` where `untilMs` came before either. */
export async function toldAtLast<Args extends unknown[]>(untilMs: number | null, workflowId: string, signal: SignalDefinition<Args>, ...args: Args): Promise<boolean | null> {
  for (let pauseMs: number = laterMs.first; ; pauseMs = Math.min(laterMs.longest, pauseMs * 2)) {
    const what = await told(workflowId, signal, ...args);
    if (what !== Told.Later) return what === Told.Stored;
    if (untilMs !== null && Date.now() + pauseMs >= untilMs) return null;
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
  /** How many Signals are sent and not known to be stored. */
  readonly underWay: () => number;
  /** What is not known to be stored, by receiver and in order, that under way first. */
  readonly owed: () => readonly (readonly [to: string, items: readonly Item[]])[];
}
/** What a line's Signal left unsaid: it goes first again, after a pause where the receiver had no room. */
interface Left<Item> { readonly rest: readonly Item[]; readonly pauses: boolean }

/** One line to each receiver, whose next Signal leaves only after the one before is stored (rule 1); what waits goes together. Nothing leaves while it `holds`. */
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
      const now = items.splice(0, inOneSignal);
      if (items.length > 0) waiting.set(to, items);
      sent.set(to, now);
      void run(to, now);
    }
  };
  return {
    add: (to, items) => {
      // An instance that heard nothing for a minute sends the same numbers again; one that is owed already is not owed twice.
      const held = waiting.get(to) ?? [];
      const fresh = items.filter((item) => typeof item !== "number" || !held.includes(item));
      if (held.length + fresh.length > 0) waiting.set(to, [...held, ...fresh]);
      go();
    },
    go,
    busy: () => waiting.size + sent.size > 0,
    underWay: () => sent.size,
    owed: () => [...new Set([...sent.keys(), ...waiting.keys()])].map((to) => [to, [...new Set([...sent.get(to) ?? [], ...waiting.get(to) ?? []])]] as const),
  };
}

type Put = EntriesMessage["puts"][number];

/** The entries and removals that a signpost may still owe its children as its Run ends. */
const passedAtMost = 500;

export async function runIntakePart(args: PartArgs): Promise<void> {
  const { limits } = args;
  const id = workflowInfo().workflowId;
  const entries = new Map<string, HeldEntry>(args.entries.map((entry) => [entryKey(entry), entry]));
  let { children, nextId, cleared } = args;
  /** What stands in the way of the next Run: the hand-over of a division. */
  let dividing: { readonly children: NonNullable<PartArgs["children"]>; readonly owed: Map<number, readonly [string, HeldEntry]>; readonly opened: Set<string> } | null = null;

  /** The rate of entries and of looks with a key, over a minute (rule 19). */
  let [since, count, isBusy] = [args.counted?.since ?? Date.now(), args.counted?.count ?? 0, false];
  /** What the server suggested as the last Signal came: no condition may read that (`workflow-host.ts`, `mustEnd`). */
  let mustEnd = false;
  /** The words that the last Run left count twice each, as they are sent and as they are stored: they bring the end of this one no nearer. */
  const line = (limits.runEvents ?? 0) + 2 * ((args.owed?.words.length ?? 0) + (args.owed?.passes.length ?? 0));
  let taken = 0;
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

  /** What a signpost may still have to pass on and end its Run: beyond that it would carry too much, and goes on sending. */
  const isHeavy = (): boolean => passes.owed().reduce((sum, [, messages]) => sum + messages.reduce((all, { puts, removals }) => all + puts.length + removals.length, 0), 0) > passedAtMost;
  /** Rule 3, second wording: a Run that must end says nothing more; a division must be over before, so its words go on. */
  const holds = (): boolean => limits.carries === true && mustEnd && dividing === null && !isHeavy();
  let braked: Promise<unknown> = Promise.resolve();
  const acks = lines<number>(async (to, ids) => {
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
        await activities.openPart(to, dividing.children.bit, message);
        dividing.opened.add(to);
        continue;
      }
      const what = await told(to, entriesSignal, message);
      if (what === Told.Later) return { rest, pauses: true };
      if (what === Told.Gone) log.error("A child of a signpost is gone", { to });
    }
    return { rest: [], pauses: false };
  }, holds);
  const pass = ({ bit, ids }: NonNullable<PartArgs["children"]>, { from, puts, removals }: EntriesMessage): void => {
    for (const side of [0, 1] as const) {
      const [its, gone] = [puts.filter(({ entry }) => bitOf(entry, bit) === side), removals.filter((removal) => bitOf(removal, bit) === side)];
      if (its.length + gone.length > 0) passes.add(ids[side], [{ from, puts: its, removals: gone }]);
    }
  };
  const handOver = (given: readonly HeldEntry[]): void => {
    if (dividing === null) return;
    const puts: Put[] = given.map((entry) => ({ id: nextId += 1, entry }));
    for (const { id: put, entry } of puts) dividing.owed.set(put, [entryKey(entry), entry]);
    for (let at = 0; at < puts.length; at += 200) pass(dividing.children, { from: id, puts: puts.slice(at, at + 200), removals: [] });
  };

  for (const [to, ids] of args.owed?.words ?? []) acks.add(to, ids);
  for (const [to, messages] of args.owed?.passes ?? []) passes.add(to, messages);

  setHandler(lookQuery, (look) => children !== null ? { children } : { entries: [...entries.values()].filter((entry) => mayMatch(entry, look)) });
  setHandler(looksQuery, (looks) => children !== null ? { children } : { entries: looks.map((look) => [...entries.values()].filter((entry) => mayMatch(entry, look))) });
  setHandler(wayQuery, () => children);
  setHandler(standingQuery, () => ({ entries: entries.size, children, cleared, taken, isBusy: acks.busy() }));
  setHandler(storedSignal, (ids) => { for (const put of ids) dividing?.owed.delete(put); });
  setHandler(looksSignal, (looked) => { counts(looked); });
  setHandler(entriesSignal, (message) => {
    counts(message.puts.length);
    taken += message.puts.length;
    if (children !== null) { pass(children, message); return; }
    if (dividing !== null && limits.carries === true) {
      // The child says that it holds these, or the division would wait for words that come without end. Looks still come here.
      for (const { entry } of message.puts) if ((entries.get(entryKey(entry))?.revision ?? -1) < entry.revision) entries.set(entryKey(entry), entry);
      for (const removal of message.removals) if ((entries.get(entryKey(removal))?.revision ?? removal.revision) < removal.revision) entries.delete(entryKey(removal));
      pass(dividing.children, message);
      return;
    }
    if (dividing !== null && message.removals.length > 0) pass(dividing.children, { from: message.from, puts: [], removals: message.removals });
    const fresh: HeldEntry[] = [];
    for (const { id: put, entry } of message.puts) {
      const held = entries.get(entryKey(entry));
      if (held === undefined || held.revision < entry.revision) { entries.set(entryKey(entry), entry); fresh.push(entry); }
      acks.add(message.from, [put]);
    }
    handOver(fresh);
    for (const removal of message.removals) {
      const held = entries.get(entryKey(removal));
      if (held !== undefined && held.revision < removal.revision) entries.delete(entryKey(removal));
    }
  });

  const tooMany = (): boolean => children === null && (entries.size > limits.most || isBusy);
  for (;;) {
    await condition(() => tooMany() || mustEnd);
    if (tooMany()) {
      // Rule 19: first drop what Temporal calls ended, then divide where that did not help.
      const asked = [...entries.values()];
      const ended = new Set(await activities.endedOf([...new Set(asked.map(({ instance }) => instance))]));
      for (const entry of asked) if (ended.has(entry.instance) && entries.get(entryKey(entry))?.revision === entry.revision) entries.delete(entryKey(entry));
      cleared += 1;
      const bit = entries.size > limits.rest || isBusy ? dividingBit([...entries.values()], args.bit) : null;
      isBusy = false;
      if (bit !== null) {
        const made = { bit, ids: childIds(id, bit) };
        dividing = { children: made, owed: new Map(), opened: new Set() };
        handOver([...entries.values()]);
        // What was held back since the Run must end.
        acks.go();
        // A child that no entry went to opens as well, so that looks find it.
        for (const side of made.ids) passes.add(side, [{ from: id, puts: [], removals: [] }]);
        await condition(() => dividing?.owed.size === 0 && (limits.carries === true ? dividing.opened.size === 2 : !passes.busy()));
        children = made;
        entries.clear();
        dividing = null;
      }
    }
    if (mustEnd && limits.carries === true) {
      // A word that an entry is stored may be lost with this Run or come twice; what a signpost passes on may not.
      await condition(() => passes.underWay() === 0 && holds());
      await continueAsNew<typeof runIntakePart>({ limits, bit: args.bit, entries: [...entries.values()], children, nextId, cleared, counted: { since, count }, owed: { words: acks.owed(), passes: passes.owed() } });
    } else if (mustEnd) {
      await condition(() => !acks.busy() && !passes.busy());
      // Nothing may have come since that waits for an answer: the SDK takes a Signal before the code behind this.
      if (!acks.busy() && !passes.busy()) await continueAsNew<typeof runIntakePart>({ limits, bit: args.bit, entries: [...entries.values()], children, nextId, cleared, counted: { since, count } });
    }
  }
}

/** Gives the turn to one command after the other and holds nothing else (rules 12 and 13). */
export async function runIntakeKey(args: KeyArgs): Promise<void> {
  const waiting: string[] = [...args.waiting];
  /** The first one asked again, so the word that it has the turn may be lost. */
  let renewed = false;
  /** What the server suggested as the last Signal came. */
  let mustEnd = false;
  setHandler(wantSignal, (command) => { mustEnd = workflowInfo().continueAsNewSuggested; if (!waiting.includes(command)) waiting.push(command); else if (waiting[0] === command) renewed = true; });
  setHandler(doneSignal, (command) => { const at = waiting.indexOf(command); if (at >= 0) waiting.splice(at, 1); });
  while (waiting.length > 0) {
    const [first] = waiting;
    if (first === undefined) break;
    renewed = false;
    if (await told(first, turnSignal) === Told.Gone) { if (waiting[0] === first) waiting.shift(); continue; }
    for (;;) {
      if (await condition(() => waiting[0] !== first || renewed || mustEnd, wordMs)) break;
      if ((await activities.endedOf([first])).length > 0) { if (waiting[0] === first) waiting.shift(); break; }
      if (workflowInfo().continueAsNewSuggested) break;
    }
    // Also in the middle of a turn, which an instance that is silent may hold for hours: the next Run gives it to the same command again.
    if (workflowInfo().continueAsNewSuggested && waiting.length > 0) await continueAsNew<typeof runIntakeKey>({ waiting });
  }
}

/** One Message from its acceptance to its outcome (rules 5 to 9, 11). */
export async function runIntakeCommand(args: CommandArgs): Promise<CommandOutcome> {
  const { population, turn } = args;
  const { workflowId } = workflowInfo();
  const beganMs = Date.now();
  let hasTurn = turn === null;
  let answer: DeliveryAnswer | null = null;
  setHandler(turnSignal, () => { hasTurn = true; });
  setHandler(answerSignal, (told) => { answer ??= told; });
  let [turnMs, findMs, deliverMs] = [0, 0, 0];
  const end = async (kind: string, code: string | null, effort: Effort): Promise<CommandOutcome> => {
    if (turn !== null) await toldAtLast(null, keyWorkflowId(population, turn), doneSignal, workflowId);
    await condition(allHandlersFinished);
    return { kind, code, effort, turnMs, findMs, deliverMs };
  };

  while (!hasTurn) {
    if (Date.now() - beganMs >= commandMs) return end("refused", "no-turn", noEffort);
    await activities.askForTurn(population, turn ?? "", workflowId);
    await condition(() => hasTurn, wordMs);
  }
  turnMs = Date.now() - beganMs;
  const search = args.search === undefined ? activities : proxyActivities<IntakeActivities>({ startToCloseTimeout: "1m", retry: transportRetry, taskQueue: args.search });
  let found: Found = await search.findReceivers(args);
  for (let pauseMs = 1_000; found.kind === "later"; pauseMs = Math.min(30_000, pauseMs * 2)) {
    if (Date.now() - beganMs >= commandMs) return end("refused", "no-answer", found.effort);
    await sleep(pauseMs * (0.5 + Math.random() / 2));
    const again = await search.findReceivers(args);
    found = { ...again, effort: together(found.effort, again.effort) };
  }
  findMs = Date.now() - beganMs - turnMs;
  if (found.kind === "refused") return end("refused", found.code, found.effort);
  if (found.kind !== "one") return end(found.kind === "none" ? "noMatch" : "ambiguous", null, found.effort);

  const { instance, delivery, effort } = found;
  const heard = (): DeliveryAnswer | null => answer;
  const isStored = await toldAtLast(beganMs + commandMs, instance, deliverSignal, { command: workflowId, deliveryId: workflowId, delivery });
  if (isStored === null) return end("refused", "no-room", effort);
  if (!isStored) return end("failed", "instance-ended", effort);
  while (!await condition(() => heard() !== null, wordMs)) {
    // Its answer would have been stored before it ended by itself (rule 1).
    if ((await activities.endedOf([instance])).length > 0 && heard() === null) return end("unknown", "may-have-been-delivered", effort);
  }
  deliverMs = Date.now() - beganMs - turnMs - findMs;
  return end(heard()?.kind ?? "", heard()?.code ?? null, effort);
}
