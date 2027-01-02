/** PROBE, never merged: small Workflows that ask the real server for what the design takes for granted (rules 1, 7 and 17). */
import { condition, continueAsNew, getExternalWorkflowHandle, setHandler, workflowInfo } from "@temporalio/workflow";

import { trialGoSignal, trialNumberSignal, trialSeenQuery, trialTextSignal } from "./intake.js";
import { told, type Told } from "./intake-workflows.js";

/** Keeps the numbers that reach it, in the order in which they come. */
export async function runTrialReceiver(): Promise<void> {
  const seen: number[] = [];
  let isOver = false;
  setHandler(trialNumberSignal, (number) => { if (number < 0) isOver = true; else seen.push(number); });
  setHandler(trialSeenQuery, () => seen);
  await condition(() => isOver);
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
