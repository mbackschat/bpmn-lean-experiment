/** PROBE, never merged: small Workflows that ask the real server for what the design takes for granted (rules 1, 7 and 17). */
import { condition, continueAsNew, getExternalWorkflowHandle, setHandler, workflowInfo } from "@temporalio/workflow";

import { entriesSignal, trialGoSignal, trialNumberSignal, trialSeenQuery, trialTextSignal, type EntriesMessage, type HeldEntry } from "./intake.js";
import { told, toldAtLast, type Told } from "./intake-workflows.js";

/** Keeps the numbers that reach it, in the order in which they come. */
export async function runTrialReceiver(): Promise<void> {
  const seen: number[] = [];
  let isOver = false;
  setHandler(trialNumberSignal, (number) => { if (number < 0) isOver = true; else seen.push(number); });
  setHandler(trialSeenQuery, () => seen);
  await condition(() => isOver);
}

/** Its step throws from the first number on, in each attempt, as that of an instance whose model or program is broken; the real Worker then answers as it always does. */
export async function runTrialThrows(): Promise<void> {
  let isBroken = false;
  setHandler(trialNumberSignal, () => { isBroken = true; });
  await condition(() => isBroken);
  throw new Error("the step of this trial throws");
}

/** Sends the numbers from 0 on to one receiver, each after the one before was stored or all at once. */
export async function runTrialSender({ to, count, awaits }: { readonly to: string; readonly count: number; readonly awaits: boolean }): Promise<void> {
  const receiver = getExternalWorkflowHandle(to);
  const sent: Promise<void>[] = [];
  for (let number = 0; number < count; number += 1) {
    const one = receiver.signal(trialNumberSignal, number);
    if (awaits) await one; else sent.push(one);
  }
  await Promise.all(sent);
}

/**
 * Notes the length of its history when the word to go comes, computes for a while and ends. A Signal that comes meanwhile has the server
 * refuse that end, and the task that is made again notes another length: then the first one never was.
 */
export async function runTrialUntrue({ rounds }: { readonly rounds: number }): Promise<number> {
  let noted = -1;
  setHandler(trialGoSignal, () => { if (noted < 0) noted = workflowInfo().historyLength; });
  setHandler(trialNumberSignal, () => undefined);
  setHandler(trialSeenQuery, () => [noted]);
  await condition(() => noted >= 0);
  let sum = 0;
  for (let round = 0; round < rounds; round += 1) sum = (sum + round * 7) % 1_000_003;
  return sum < 0 ? sum : noted;
}

/** Sends one Signal, by the protocol's own `told` and once more to see the error itself. */
export async function runTrialTells({ to, bytes }: { readonly to: string; readonly bytes: number }): Promise<{ readonly told: Told; readonly name: string; readonly error: string }> {
  const text = "x".repeat(bytes);
  const what = await told(to, trialTextSignal, text);
  try {
    await getExternalWorkflowHandle(to).signal(trialTextSignal, text);
    return { told: what, name: "", error: "" };
  } catch (error) {
    return { told: what, name: (error as Error).name, error: (error as Error).message };
  }
}

/** The start times that two Runs of one chain are told. */
export async function runTrialLives({ earlier }: { readonly earlier: readonly unknown[] }): Promise<readonly unknown[]> {
  const { startTime, runStartTime } = workflowInfo();
  const all = [...earlier, { startTime: startTime.getTime(), runStartTime: runStartTime.getTime() }];
  if (all.length < 2) { await condition(() => false, 2_000); await continueAsNew<typeof runTrialLives>({ earlier: all }); }
  return all;
}

/** One of `of` that share a steady rate: it takes every `of`th place in the line, from `first` on. */
export interface FeedArgs { readonly part: string; readonly name: string; readonly listener: string; readonly first: number; readonly of: number; readonly perSecond: number; readonly beginsMs: number; /** An entry is taken back after so many further ones of this sender. */ readonly keeps: number }
/** What the sender of a trial puts in its place number `number`, and what takes it back. */
const fed = ({ name, listener }: FeedArgs, number: number): HeldEntry => ({ instance: `order-${String(number).padStart(6, "0")}`, life: 1, revision: 1, wait: "Paid 1 ", name, key: `key-${listener}-${String(number)}`, vars: [["customer", number], ["orderId", number + 1], ["positions", number + 2]] });
/**
 * Puts entries into a part and takes them back as an instance does: from a Workflow, each Signal behind the one before it, and again until it is
 * stored. When each is due the clock says, so the rate stays where the sender's own Worker is slow. Ends when it is told to, and says how many it put.
 */
export async function runTrialFeeds(args: FeedArgs): Promise<number> {
  const { part, listener, first, of, perSecond, beginsMs, keeps } = args;
  let [isOver, puts] = [false, 0];
  setHandler(trialGoSignal, () => { isOver = true; });
  let line: Promise<unknown> = Promise.resolve();
  const say = (message: EntriesMessage): void => { line = line.then(() => toldAtLast(null, part, entriesSignal, message)); };
  const comes = async (place: number): Promise<boolean> => !await condition(() => isOver, Math.max(1, beginsMs + place * 1_000 / perSecond - Date.now()));
  for (let round = 0; await comes(round * of + first); round += 1) {
    const number = round * of + first;
    say({ from: listener, puts: [{ id: number, entry: fed(args, number) }], removals: [] });
    puts += 1;
    // Half-way to the next one of the line, so that the part's Signals never come in pairs.
    if (!await comes(number + of / 2 + 0.5)) break;
    const { vars: _vars, ...gone } = fed(args, number - keeps * of);
    if (round >= keeps) say({ from: listener, puts: [], removals: [{ ...gone, revision: 2 }] });
  }
  await line;
  return puts;
}

/** Keeps the thread of the Workflows busy for one piece of work at each Signal, as the rebuild of another Workflow does; several that come together are one. A Run that is read again does no work twice. */
export async function runTrialFills({ rounds }: { readonly rounds: number }): Promise<void> {
  let [isDue, isOver] = [false, false];
  setHandler(trialNumberSignal, () => { isDue = true; });
  setHandler(trialGoSignal, () => { isOver = true; });
  for (let turn = 0; turn < 100; turn += 1) {
    await condition(() => isDue || isOver);
    if (isOver) return;
    isDue = false;
    if (!workflowInfo().unsafe.isReplaying && worked(rounds) < 0) return;
  }
  await continueAsNew<typeof runTrialFills>({ rounds });
}
/** Work that no compiler leaves out. */
export function worked(rounds: number): number {
  let sum = 0;
  for (let round = 0; round < rounds; round += 1) sum = (sum + round * 7) % 1_000_003;
  return sum;
}
