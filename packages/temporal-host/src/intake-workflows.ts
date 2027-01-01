/** PROBE, never merged: the part by name, the key and the command Workflow of the scalable intake (version 5). None of them holds a kernel. */
import { allHandlersFinished, condition, continueAsNew, getExternalWorkflowHandle, log, proxyActivities, setHandler, sleep, workflowInfo, type SignalDefinition } from "@temporalio/workflow";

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

/** Sends, and is over once Temporal stored it; `false` where the receiver's chain has ended (rules 1 and 2). */
export async function told<Args extends unknown[]>(workflowId: string, signal: SignalDefinition<Args>, ...args: Args): Promise<boolean> {
  try {
    await getExternalWorkflowHandle(workflowId).signal(signal, ...args);
    return true;
  } catch {
    return false;
  }
}

/** One line to each receiver, whose next Signal leaves only after the one before is stored (rule 1); what waits goes together. */
export function lines<Item>(send: (to: string, items: readonly Item[]) => Promise<void>): { readonly add: (to: string, item: Item) => void; readonly busy: () => boolean } {
  const waiting = new Map<string, Item[]>();
  const run = async (to: string): Promise<void> => {
    for (let items = waiting.get(to) ?? []; items.length > 0; items = waiting.get(to) ?? []) await send(to, items.splice(0, 200));
    waiting.delete(to);
  };
  return {
    add: (to, item) => {
      const held = waiting.get(to);
      if (held !== undefined) { held.push(item); return; }
      waiting.set(to, [item]);
      void run(to);
    },
    busy: () => waiting.size > 0,
  };
}

type Put = EntriesMessage["puts"][number];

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
  let taken = 0;
  const counts = (more: number): void => {
    const { continueAsNewSuggested, historyLength } = workflowInfo();
    mustEnd = continueAsNewSuggested || (limits.runEvents !== undefined && limits.runEvents > 0 && historyLength >= limits.runEvents);
    const now = Date.now();
    if (now - since >= 60_000) {
      isBusy ||= count / ((now - since) / 1_000) > limits.perSecond;
      [since, count] = [now, 0];
    }
    count += more;
  };

  let braked: Promise<unknown> = Promise.resolve();
  const acks = lines<number>(async (to, ids) => {
    if (limits.brakeMs !== undefined && limits.brakeMs > 0) await (braked = braked.then(() => sleep(limits.brakeMs ?? 0)));
    await told(to, storedSignal, ids);
  });
  /** From a signpost or a dividing part to the children, each message with its sender. */
  const passes = lines<EntriesMessage>(async (to, messages) => {
    const bySender = new Map<string, EntriesMessage>();
    for (const { from, puts, removals } of messages) {
      const before = bySender.get(from);
      bySender.set(from, { from, puts: [...before?.puts ?? [], ...puts], removals: [...before?.removals ?? [], ...removals] });
    }
    for (const message of bySender.values()) {
      if (dividing !== null && !dividing.opened.has(to)) {
        dividing.opened.add(to);
        await activities.openPart(to, dividing.children.bit, message);
      } else if (!await told(to, entriesSignal, message)) log.error("A child of a signpost is gone", { to });
    }
  });
  const pass = ({ bit, ids }: NonNullable<PartArgs["children"]>, { from, puts, removals }: EntriesMessage): void => {
    for (const side of [0, 1] as const) {
      const [its, gone] = [puts.filter(({ entry }) => bitOf(entry, bit) === side), removals.filter((removal) => bitOf(removal, bit) === side)];
      if (its.length + gone.length > 0) passes.add(ids[side], { from, puts: its, removals: gone });
    }
  };
  const handOver = (given: readonly HeldEntry[]): void => {
    if (dividing === null) return;
    const puts: Put[] = given.map((entry) => ({ id: nextId += 1, entry }));
    for (const { id: put, entry } of puts) dividing.owed.set(put, [entryKey(entry), entry]);
    for (let at = 0; at < puts.length; at += 200) pass(dividing.children, { from: id, puts: puts.slice(at, at + 200), removals: [] });
  };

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
    if (dividing !== null && message.removals.length > 0) pass(dividing.children, { from: message.from, puts: [], removals: message.removals });
    const fresh: HeldEntry[] = [];
    for (const { id: put, entry } of message.puts) {
      const held = entries.get(entryKey(entry));
      if (held === undefined || held.revision < entry.revision) { entries.set(entryKey(entry), entry); fresh.push(entry); }
      acks.add(message.from, put);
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
        // A child that no entry went to opens as well, so that looks find it.
        for (const side of made.ids) passes.add(side, { from: id, puts: [], removals: [] });
        await condition(() => dividing?.owed.size === 0 && !passes.busy());
        children = made;
        entries.clear();
        dividing = null;
      }
    }
    if (mustEnd) {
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
  setHandler(wantSignal, (command) => { if (!waiting.includes(command)) waiting.push(command); else if (waiting[0] === command) renewed = true; });
  setHandler(doneSignal, (command) => { const at = waiting.indexOf(command); if (at >= 0) waiting.splice(at, 1); });
  while (waiting.length > 0) {
    const [first] = waiting;
    if (first === undefined) break;
    renewed = false;
    if (!await told(first, turnSignal)) { if (waiting[0] === first) waiting.shift(); continue; }
    for (;;) {
      if (await condition(() => waiting[0] !== first || renewed, wordMs)) break;
      if ((await activities.endedOf([first])).length > 0) { if (waiting[0] === first) waiting.shift(); break; }
    }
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
    if (turn !== null) await told(keyWorkflowId(population, turn), doneSignal, workflowId);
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
  if (!await told(instance, deliverSignal, { command: workflowId, deliveryId: workflowId, delivery })) return end("failed", "instance-ended", effort);
  while (!await condition(() => heard() !== null, wordMs)) {
    // Its answer would have been stored before it ended by itself (rule 1).
    if ((await activities.endedOf([instance])).length > 0 && heard() === null) return end("unknown", "may-have-been-delivered", effort);
  }
  deliverMs = Date.now() - beganMs - turnMs - findMs;
  return end(heard()?.kind ?? "", heard()?.code ?? null, effort);
}
